import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127732__k13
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


def w0 : Nat := 0xaaaa0000aaaa

def w1 : Nat := 0xaaaaaaaaaaaa

def w2 : Nat := 0xcccc0000cccc

def w3 : Nat := 0xeeeeeeeeeeee

def w4 : Nat := 0xf0f0f0f0f0f0

def w5 : Nat := 0xfff00000fff0

def w6 : Nat := 0xa000a000a000a

def w7 : Nat := 0xaa00aa00aa00aa

def w8 : Nat := 0xaa00aaaaaaaaaa

def w9 : Nat := 0xee00eeeeeeeeee

def w10 : Nat := 0xf000f000f000f0

def w11 : Nat := 0xfc00fc00fc00fc

def w12 : Nat := 0xff000000ff0000

def w13 : Nat := 0xff002200ff0022

def w14 : Nat := 0xff00aaaaaaaaaa

def w15 : Nat := 0xff00ff00000000

def w16 : Nat := 0x202020202020202

def w17 : Nat := 0x2aa02aa02aa02aa

def w18 : Nat := 0x300030003000300

def w19 : Nat := 0xa000a000a000a00

def w20 : Nat := 0xa0a0a0a0a0a0a0a

def w21 : Nat := 0xa0aaaaa0a0aaaaa

def w22 : Nat := 0xc0c0c0c0c0c0c0c

def w23 : Nat := 0xf000f000f000f00

def w24 : Nat := 0xf0f00000f0f0000

def w25 : Nat := 0xf0f0a0a0a0a0a0a

def w26 : Nat := 0xf0f0f000f0f0f00

def w27 : Nat := 0xf0f5f5f00000000

def w28 : Nat := 0xf5f0f5f00000000

def w29 : Nat := 0x1010101010101010

def w30 : Nat := 0x1010303010103030

def w31 : Nat := 0x1010f0f01010f0f0

def w32 : Nat := 0x1111000011110000

def w33 : Nat := 0x1111111100000000

def w34 : Nat := 0x1313000013130000

def w35 : Nat := 0x1313131300000000

def w36 : Nat := 0x1f1f1f1f00000000

def w37 : Nat := 0x2020202020202020

def w38 : Nat := 0x2222222200000000

def w39 : Nat := 0x2222222222222222

def w40 : Nat := 0x22ff222222ff2222

def w41 : Nat := 0x2a2a2a2a2a2a2a2a

def w42 : Nat := 0x2f2f22222f2f2222

def w43 : Nat := 0x3020302020202020

def w44 : Nat := 0x3030303000000000

def w45 : Nat := 0x3030303030303030

def w46 : Nat := 0x30ff30ff00000000

def w47 : Nat := 0x3232222232322222

def w48 : Nat := 0x3232323232323232

def w49 : Nat := 0x3322332222222222

def w50 : Nat := 0x3330222033302220

def w51 : Nat := 0x3330333033303330

def w52 : Nat := 0x3333000033330000

def w53 : Nat := 0x3333202020202020

def w54 : Nat := 0x3333222222222222

def w55 : Nat := 0x3333333300000000

def w56 : Nat := 0x4444444444444444

def w57 : Nat := 0x44cc44cc44cc44cc

def w58 : Nat := 0x4c4c4c4c4c4c4c4c

def w59 : Nat := 0x4ccc4ccc4ccc4ccc

def w60 : Nat := 0x5050505050505050

def w61 : Nat := 0x50505050f0f0f0f0

def w62 : Nat := 0x5050f0f05050f0f0

def w63 : Nat := 0x50f050f050f050f0

def w64 : Nat := 0x5454444454544444

def w65 : Nat := 0x5500550055005500

def w66 : Nat := 0x5550555055505550

def w67 : Nat := 0x5555000055550000

def w68 : Nat := 0x5555444444444444

def w69 : Nat := 0x5555555500000000

def w70 : Nat := 0x55ff55ff00000000

def w71 : Nat := 0x5f005f0000000000

def w72 : Nat := 0x5f005f005f005f00

def w73 : Nat := 0x5f5f4c4c4c4c4c4c

def w74 : Nat := 0x5f5f5f5f00000000

def w75 : Nat := 0x7070707070707070

def w76 : Nat := 0x8080808080808080

def w77 : Nat := 0x8800880088008800

def w78 : Nat := 0x8888888888888888

def w79 : Nat := 0x8a8a8a8a8a8a8a8a

def w80 : Nat := 0xa000a000a000a000

def w81 : Nat := 0xa0a0a0a000000000

def w82 : Nat := 0xa0a0a0a0a0a0a0a0

def w83 : Nat := 0xa0a0a0a0f0f0f0f0

def w84 : Nat := 0xa0a0f0f0a0a0f0f0

def w85 : Nat := 0xa0aaa0aaa0aaa0aa

def w86 : Nat := 0xa0f0a0f0a0f0a0f0

def w87 : Nat := 0xa0ffa0ff00000000

def w88 : Nat := 0xa2a2a2a2a2a2a2a2

def w89 : Nat := 0xa8a8a8a8a8a8a8a8

def w90 : Nat := 0xaa00aa00aa00aa00

def w91 : Nat := 0xaaa0aaa0aaa0aaa0

def w92 : Nat := 0xaaa8aaa8aaa8aaa8

def w93 : Nat := 0xaaaa0000aaaa0000

def w94 : Nat := 0xaaaa888888888888

def w95 : Nat := 0xaaaaaaaa00000000

def w96 : Nat := 0xaaaaaaaaaaaaaaaa

def w97 : Nat := 0xaaffaaff00000000

def w98 : Nat := 0xafaaafaaafaaafaa

def w99 : Nat := 0xafafafaf00000000

def w100 : Nat := 0xb0b0b0b0b0b0b0b0

def w101 : Nat := 0xbabababababababa

def w102 : Nat := 0xc0c0c0c0c0c0c0c0

def w103 : Nat := 0xc4c4c4c4c4c4c4c4

def w104 : Nat := 0xc8c0c8c0c8c0c8c0

def w105 : Nat := 0xccc08880ccc08880

def w106 : Nat := 0xccc0ccc0ccc0ccc0

def w107 : Nat := 0xcccccccccccccccc

def w108 : Nat := 0xcccceeeeeeeeeeee

def w109 : Nat := 0xcceecceeeeeeeeee

def w110 : Nat := 0xceceeeeececeeeee

def w111 : Nat := 0xcf00cf00cf00cf00

def w112 : Nat := 0xcfcfcfcf00000000

def w113 : Nat := 0xd0d0c0c0d0d0c0c0

def w114 : Nat := 0xd0d0d0d0c0c0c0c0

def w115 : Nat := 0xd0d0d0d0d0d0d0d0

def w116 : Nat := 0xdcdcdcdcdcdcdcdc

def w117 : Nat := 0xddd0ddd0ddd0ddd0

def w118 : Nat := 0xddddccccddddcccc

def w119 : Nat := 0xdddddddd00000000

def w120 : Nat := 0xddddddddcccccccc

def w121 : Nat := 0xdfdfdfdf00000000

def w122 : Nat := 0xdfdfdfdfcccccccc

def w123 : Nat := 0xe0e0c0c0e0e0c0c0

def w124 : Nat := 0xe0e0e0e000000000

def w125 : Nat := 0xe0e0e0e0c0c0c0c0

def w126 : Nat := 0xe0e0e0e0e0e0e0e0

def w127 : Nat := 0xe0e0e0e0f0f0f0f0

def w128 : Nat := 0xe0e0f0f0e0e0f0f0

def w129 : Nat := 0xeaeaeaeaeaeaeaea

def w130 : Nat := 0xececececcccccccc

def w131 : Nat := 0xecececececececec

def w132 : Nat := 0xeeee0000eeee0000

def w133 : Nat := 0xeeeecccceeeecccc

def w134 : Nat := 0xeeeeeeee00000000

def w135 : Nat := 0xeeeeeeeecccccccc

def w136 : Nat := 0xeeeeeeeeeeeeeeee

def w137 : Nat := 0xef00ef00ef00ef00

def w138 : Nat := 0xefefefefaaaaaaaa

def w139 : Nat := 0xefefefefcccccccc

def w140 : Nat := 0xf000f000f000f000

def w141 : Nat := 0xf0a0f0a0a0a0a0a0

def w142 : Nat := 0xf0f00000f0f00000

def w143 : Nat := 0xf0f0a0a0a0a0a0a0

def w144 : Nat := 0xf0f0c0c0c0c0c0c0

def w145 : Nat := 0xf0f0f0f000000000

def w146 : Nat := 0xf0f0f0f0f0f0f0f0

def w147 : Nat := 0xf0faf0faf0faf0fa

def w148 : Nat := 0xf0fff0f0f0fff0f0

def w149 : Nat := 0xf2f2f2f2f2f2f2f2

def w150 : Nat := 0xf5f0f5f0f5f0f5f0

def w151 : Nat := 0xf8f8f8f8f8f8f8f8

def w152 : Nat := 0xfaf0faf0faf0faf0

def w153 : Nat := 0xfafaaaaafafaaaaa

def w154 : Nat := 0xfafafafafafafafa

def w155 : Nat := 0xfc00fc00fc00fc00

def w156 : Nat := 0xfca8fca8fca8fca8

def w157 : Nat := 0xfcccfcccfcccfccc

def w158 : Nat := 0xfcecfcececececec

def w159 : Nat := 0xfcfcccccfcfccccc

def w160 : Nat := 0xfcfcfcfcfcfcfcfc

def w161 : Nat := 0xff002200ff002200

def w162 : Nat := 0xff00ff0000000000

def w163 : Nat := 0xff00ff00ff00ff00

def w164 : Nat := 0xff0aff0aff0aff0a

def w165 : Nat := 0xff22ff2222222222

def w166 : Nat := 0xff30ff3030303030

def w167 : Nat := 0xffa0ffa0a0a0a0a0

def w168 : Nat := 0xffaaffaaaaaaaaaa

def w169 : Nat := 0xffaaffaaffaaffaa

def w170 : Nat := 0xffccffcccccccccc

def w171 : Nat := 0xfff00000fff00000

def w172 : Nat := 0xfff02220fff02220

def w173 : Nat := 0xfff05550fff05550

def w174 : Nat := 0xfff0aaa0fff0aaa0

def w175 : Nat := 0xfff0ccc0fff0ccc0

def w176 : Nat := 0xfff0f2f0fff0f2f0

def w177 : Nat := 0xfff0fff0fff0fff0

def w178 : Nat := 0xfffcfffcfffcfffc

def w179 : Nat := 0xffff000000000000

def w180 : Nat := 0xffff0000ffff0000

def w181 : Nat := 0xffff222222222222

def w182 : Nat := 0xffff2222ffff2222

def w183 : Nat := 0xffff3330ffff3330

def w184 : Nat := 0xffff5050ffff5050

def w185 : Nat := 0xffff5550ffff5550

def w186 : Nat := 0xffff8880ffff8880

def w187 : Nat := 0xffffa0a0a0a0a0a0

def w188 : Nat := 0xffffaaa0ffffaaa0

def w189 : Nat := 0xffffaaaaaaaaaaaa

def w190 : Nat := 0xffffaaaaffffaaaa

def w191 : Nat := 0xffffcccc00000000

def w192 : Nat := 0xffffcccccccccccc

def w193 : Nat := 0xffffccccffffcccc

def w194 : Nat := 0xffffeeeeeeeeeeee

def w195 : Nat := 0xfffff0f0fffff0f0

def w196 : Nat := 0xffffff00ffffff00

def w197 : Nat := 0xffffffff00000000

def w198 : Nat := 0xffffffffa0a0a0a0

def n4_T : Nat := 0x2e2e2e2e2e2e2e2e
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := []
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by simp [n4_Z]
def n4_C : List (Nat × List (Nat × Nat × Nat)) := []
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t :=
  mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [2,4,8,32]
def n4_QM : List Nat := [1,16,64,0x80]
def n4_C16 := toC16 n4_t.cuts
def n4_K16 := toC16 (n4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 0 0 15 4 4 16 0x1111 0xffff n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_d2_0 : List (List Nat) := [[w96,w107,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l2_0 : LevelN true n4_T 2 n4_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n4_cfg (LevelN_nil true n4_T 1) rfl rfl (by decide +kernel)
def n4_d2 : List (List Nat) := n4_d2_0
theorem n4_l2 : LevelN true n4_T 2 n4_d2 := n4_l2_0
def n4_x2 := toC16 n4_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len2 : 1 = n4_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 3 :=
  lowSearch n4_B n4_l2 (by decide +kernel)

def n6_T : Nat := 0x6e6e6e6e6e6e6e6e
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,4,8,32,64]
def n6_QM : List Nat := [1,16,0x80]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 7 5 3 8 0x1249 0x7fff n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_d1_0 : List (List Nat) := [[w88,w107]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l1_0 : LevelN true n6_T 1 n6_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n6_cfg (LevelN_nil true n6_T 0) rfl rfl (by decide +kernel)
def n6_d1 : List (List Nat) := n6_d1_0
theorem n6_l1 : LevelN true n6_T 1 n6_d1 := n6_l1_0
def n6_x1 := toC16 n6_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len1 : 1 = n6_d1.length := by decide +kernel
def n6_d2_0 : List (List Nat) := [[w82,w96,w107],[w20,w96,w107]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l2_0 : LevelN true n6_T 2 n6_d2_0 :=
  levelStep_fast (nl := 1) (nx := n6_x1) (hintWords 2 64 [1]) n6_cfg n6_l1 n6_len1 rfl (by decide +kernel)
def n6_d2 : List (List Nat) := n6_d2_0
theorem n6_l2 : LevelN true n6_T 2 n6_d2 := n6_l2_0
def n6_x2 := toC16 n6_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len2 : 2 = n6_d2.length := by decide +kernel
def n6_d3_0 : List (List Nat) := [[w96,w107,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3_0 : LevelN true n6_T 3 n6_d3_0 :=
  levelStep_fast (nl := 2) (nx := n6_x2) (hintWords 4 32 [0xe4]) n6_cfg n6_l2 n6_len2 rfl (by decide +kernel)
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

def n8_T : Nat := 0x2c2c2c2c2c2c2c2c
def n8_R : List Nat := [0,1,2]
def n8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := []
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by simp [n8_Z]
def n8_C : List (Nat × List (Nat × Nat × Nat)) := []
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [4,8,32]
def n8_QM : List Nat := [1,2,16,64,0x80]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 0 0 31 3 5 32 0x421 0x7fff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_d1_0 : List (List Nat) := [[w107,w126],[w116,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l1_0 : LevelN true n8_T 1 n8_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n8_cfg (LevelN_nil true n8_T 0) rfl rfl (by decide +kernel)
def n8_d1 : List (List Nat) := n8_d1_0
theorem n8_l1 : LevelN true n8_T 1 n8_d1 := n8_l1_0
def n8_x1 := toC16 n8_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len1 : 2 = n8_d1.length := by decide +kernel
def n8_d2_0 : List (List Nat) := [[w107,w136,w146],[w39,w107,w146],[w82,w107,w146],[w60,w107,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l2_0 : LevelN true n8_T 2 n8_d2_0 :=
  levelStep_fast (nl := 2) (nx := n8_x1) (hintWords 2 64 [2]) n8_cfg n8_l1 n8_len1 rfl (by decide +kernel)
def n8_d2 : List (List Nat) := n8_d2_0
theorem n8_l2 : LevelN true n8_T 2 n8_d2 := n8_l2_0
def n8_x2 := toC16 n8_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len2 : 4 = n8_d2.length := by decide +kernel
def n8_d3_0 : List (List Nat) := [[w96,w107,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3_0 : LevelN true n8_T 3 n8_d3_0 :=
  levelStep_fast (nl := 4) (nx := n8_x2) (hintWords 4 32 [0xe4]) n8_cfg n8_l2 n8_len2 rfl (by decide +kernel)
def n8_d3 : List (List Nat) := n8_d3_0
theorem n8_l3 : LevelN true n8_T 3 n8_d3 := n8_l3_0
def n8_x3 := toC16 n8_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len3 : 1 = n8_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 4 :=
  lowSearch n8_B n8_l3 (by decide +kernel)

def n9_T : Nat := 0x2cfc2cfc2cfc2cfc
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s0 : SliceProp true n9_R n9_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n9_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s1 : SliceProp true n9_R n9_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n9_B n6_B n6_L (by decide +kernel)
def n9_Z : List SliceD := [(0x5555,3,[1,2,3],false),(0xaaaa,4,[1,2,3],false)]
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by
  simp only [n9_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n9_s0
  · exact n9_s1
def n9_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(0,1,2)]),(1,[(2,1,2)])]
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[],[2,3,4,5,6,7,10,11,13],[0,1,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [4,8,16,32,64,0x80,0x400,0x800,0x2000]
def n9_QM : List Nat := [1,2,0x100,0x200,0x1000,0x4000,0x8000]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_d4_0 : List (List Nat) := [[w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l4_0 : LevelN true n9_T 4 n9_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xe114]) n9_cfg (LevelN_nil true n9_T 3) rfl rfl (by decide +kernel)
def n9_d4 : List (List Nat) := n9_d4_0
theorem n9_l4 : LevelN true n9_T 4 n9_d4 := n9_l4_0
def n9_x4 := toC16 n9_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len4 : 1 = n9_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 5 :=
  lowSearch n9_B n9_l4 (by decide +kernel)

def n13_T : Nat := 0xaea0aea0aea0aea
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := []
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by simp [n13_Z]
def n13_C : List (Nat × List (Nat × Nat × Nat)) := []
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [2,8,32,64,0x80,0x200,0x800]
def n13_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_d3_0 : List (List Nat) := [[w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l3_0 : LevelN true n13_T 3 n13_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n13_cfg (LevelN_nil true n13_T 2) rfl rfl (by decide +kernel)
def n13_d3 : List (List Nat) := n13_d3_0
theorem n13_l3 : LevelN true n13_T 3 n13_d3 := n13_l3_0
def n13_x3 := toC16 n13_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len3 : 1 = n13_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 4 :=
  lowSearch n13_B n13_l3 (by decide +kernel)

def n14_T : Nat := 0x2cec2cec2cec2cec
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s0 : SliceProp true n14_R n14_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n14_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s1 : SliceProp true n14_R n14_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n14_B n4_B n4_L (by decide +kernel)
def n14_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xf0f0,3,[0,1,3],false)]
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by
  simp only [n14_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n14_s0
  · exact n14_s1
def n14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,2)]),(0,[(2,0,2)])]
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x2000]
def n14_QM : List Nat := [1,2,16,0x100,0x200,0x1000,0x4000,0x8000]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_d4_0 : List (List Nat) := [[w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l4_0 : LevelN true n14_T 4 n14_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x5e50]) n14_cfg (LevelN_nil true n14_T 3) rfl rfl (by decide +kernel)
def n14_d4 : List (List Nat) := n14_d4_0
theorem n14_l4 : LevelN true n14_T 4 n14_d4 := n14_l4_0
def n14_x4 := toC16 n14_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len4 : 1 = n14_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 5 :=
  lowSearch n14_B n14_l4 (by decide +kernel)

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
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_d3_0 : List (List Nat) := [[w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3_0 : LevelN true n17_T 3 n17_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n17_cfg (LevelN_nil true n17_T 2) rfl rfl (by decide +kernel)
def n17_d3 : List (List Nat) := n17_d3_0
theorem n17_l3 : LevelN true n17_T 3 n17_d3 := n17_l3_0
def n17_x3 := toC16 n17_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len3 : 1 = n17_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 4 :=
  lowSearch n17_B n17_l3 (by decide +kernel)

def n18_T : Nat := 0x8f008f008f008f0
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s0 : SliceProp true n18_R n18_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n18_B n8_B n8_L (by decide +kernel)
def n18_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n18_s0
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[],[4,5,6,7,11],[0,1,2,3,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [16,32,64,0x80,0x800]
def n18_QM : List Nat := [1,2,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_d4_0 : List (List Nat) := [[w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l4_0 : LevelN true n18_T 4 n18_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n18_cfg (LevelN_nil true n18_T 3) rfl rfl (by decide +kernel)
def n18_d4 : List (List Nat) := n18_d4_0
theorem n18_l4 : LevelN true n18_T 4 n18_d4 := n18_l4_0
def n18_x4 := toC16 n18_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len4 : 1 = n18_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 5 :=
  lowSearch n18_B n18_l4 (by decide +kernel)

def n22_T : Nat := 0xacacacacacacacac
def n22_R : List Nat := [0,1,2]
def n22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
def n22_Z : List SliceD := []
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by simp [n22_Z]
def n22_C : List (Nat × List (Nat × Nat × Nat)) := []
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [4,8,32,0x80]
def n22_QM : List Nat := [1,2,16,64]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 0 0 15 4 4 16 0x1111 0xffff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_d2_0 : List (List Nat) := [[w96,w107,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l2_0 : LevelN true n22_T 2 n22_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n22_cfg (LevelN_nil true n22_T 1) rfl rfl (by decide +kernel)
def n22_d2 : List (List Nat) := n22_d2_0
theorem n22_l2 : LevelN true n22_T 2 n22_d2 := n22_l2_0
def n22_x2 := toC16 n22_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len2 : 1 = n22_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 3 :=
  lowSearch n22_B n22_l2 (by decide +kernel)

def n23_T : Nat := 0xeee2eee2eee2eee2
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s0 : SliceProp true n23_R n23_T (0xf0f,3,[3,0,1],false) :=
  mkSlice (w := 0) n23_B n22_B n22_L (by decide +kernel)
def n23_Z : List SliceD := [(0xf0f,3,[3,0,1],false)]
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n23_s0
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [2,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n23_QM : List Nat := [1,4,8,16,0x100,0x1000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_d3_0 : List (List Nat) := [[w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_0 : LevelN true n23_T 3 n23_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n23_cfg (LevelN_nil true n23_T 2) rfl rfl (by decide +kernel)
def n23_d3 : List (List Nat) := n23_d3_0
theorem n23_l3 : LevelN true n23_T 3 n23_d3 := n23_l3_0
def n23_x3 := toC16 n23_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len3 : 1 = n23_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 4 :=
  lowSearch n23_B n23_l3 (by decide +kernel)

def n24_T : Nat := 0xaac0aac0aac0aac0
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s0 : SliceProp true n24_R n24_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n24_B n22_B n22_L (by decide +kernel)
def n24_Z : List SliceD := [(0xcccc,3,[0,2,3],false)]
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n24_s0
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [64,0x80,0x200,0x800,0x2000,0x8000]
def n24_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x4000]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_d3_0 : List (List Nat) := [[w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l3_0 : LevelN true n24_T 3 n24_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n24_cfg (LevelN_nil true n24_T 2) rfl rfl (by decide +kernel)
def n24_d3 : List (List Nat) := n24_d3_0
theorem n24_l3 : LevelN true n24_T 3 n24_d3 := n24_l3_0
def n24_x3 := toC16 n24_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len3 : 1 = n24_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 4 :=
  lowSearch n24_B n24_l3 (by decide +kernel)

def n25_T : Nat := 0xeaeaea40eaeaea40
def n25_R : List Nat := [0,1,2,3,4]
def n25_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s0 : SliceProp true n25_R n25_T (0xcccccccc,4,[2,0,3,4],false) :=
  mkSlice (w := 2) n25_B n23_B n23_L (by decide +kernel)
def n25_Z : List SliceD := [(0xcccccccc,4,[2,0,3,4],false)]
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n25_s0
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,2,3)])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[],[6,9,11,13,14,15,17,19,21,22,23,25,27,29,30,31],[0,1,2,3,4,5,7,8,10,12,16,18,20,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [64,0x200,0x800,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def n25_QM : List Nat := [1,2,4,8,16,32,0x80,0x100,0x400,0x1000,0x10000,0x40000,0x100000,0x1000000,0x4000000,0x10000000]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 2 2 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_d4_0 : List (List Nat) := [[w96,w107,w146,w163,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4_0 : LevelN true n25_T 4 n25_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [2]) n25_cfg (LevelN_nil true n25_T 3) rfl rfl (by decide +kernel)
def n25_d4 : List (List Nat) := n25_d4_0
theorem n25_l4 : LevelN true n25_T 4 n25_d4 := n25_l4_0
def n25_x4 := toC16 n25_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len4 : 1 = n25_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 5 :=
  lowSearch n25_B n25_l4 (by decide +kernel)

def n26_T : Nat := 0x2828282828282828
def n26_R : List Nat := [0,1,2]
def n26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := []
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by simp [n26_Z]
def n26_C : List (Nat × List (Nat × Nat × Nat)) := []
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [8,32]
def n26_QM : List Nat := [1,2,4,16,64,0x80]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 0 0 63 2 6 64 65 0xfff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_d1_0 : List (List Nat) := [[w78,w82],[w20,w39]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l1_0 : LevelN true n26_T 1 n26_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n26_cfg (LevelN_nil true n26_T 0) rfl rfl (by decide +kernel)
def n26_d1 : List (List Nat) := n26_d1_0
theorem n26_l1 : LevelN true n26_T 1 n26_d1 := n26_l1_0
def n26_x1 := toC16 n26_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len1 : 2 = n26_d1.length := by decide +kernel
def n26_d2_0 : List (List Nat) := [[w78,w96,w146],[w20,w96,w107]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l2_0 : LevelN true n26_T 2 n26_d2_0 :=
  levelStep_fast (nl := 2) (nx := n26_x1) (hintWords 2 64 [2]) n26_cfg n26_l1 n26_len1 rfl (by decide +kernel)
def n26_d2 : List (List Nat) := n26_d2_0
theorem n26_l2 : LevelN true n26_T 2 n26_d2 := n26_l2_0
def n26_x2 := toC16 n26_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len2 : 2 = n26_d2.length := by decide +kernel
def n26_d3_0 : List (List Nat) := [[w96,w107,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l3_0 : LevelN true n26_T 3 n26_d3_0 :=
  levelStep_fast (nl := 2) (nx := n26_x2) (hintWords 4 32 [0x6c]) n26_cfg n26_l2 n26_len2 rfl (by decide +kernel)
def n26_d3 : List (List Nat) := n26_d3_0
theorem n26_l3 : LevelN true n26_T 3 n26_d3 := n26_l3_0
def n26_x3 := toC16 n26_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len3 : 1 = n26_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 4 :=
  lowSearch n26_B n26_l3 (by decide +kernel)

def n27_T : Nat := 0x1bb01bb01bb01bb0
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0x3333,4,[2,3,0],false) :=
  mkSlice (w := 0) n27_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s1 : SliceProp true n27_R n27_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n27_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s2 : SliceProp true n27_R n27_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n27_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s3 : SliceProp true n27_R n27_T (0xff00,3,[2,1,0],true) :=
  mkSlice (w := 8) n27_B n22_B n22_L (by decide +kernel)
def n27_Z : List SliceD := [(0x3333,4,[2,3,0],false),(0xcccc,4,[0,2,3],false),(0xf0f0,3,[3,1,0],true),(0xff00,3,[2,1,0],true)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n27_s0
  · exact n27_s1
  · exact n27_s2
  · exact n27_s3
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,2)]),(2,[]),(3,[]),(0,[(2,1,2),(2,0,3)]),(0,[(2,0,2)])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[[],[2]],[4,5,7,8,9,11,12],[0,1,2,3,6,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [16,32,0x80,0x100,0x200,0x800,0x1000]
def n27_QM : List Nat := [1,2,4,8,64,0x400,0x2000,0x4000,0x8000]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 7 7 511 7 9 512 0x40201008040201 0x7fffffffffffffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_d3_0 : List (List Nat) := [[w86,w96,w107,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l3_0 : LevelN true n27_T 3 n27_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [5]) n27_cfg (LevelN_nil true n27_T 2) rfl rfl (by decide +kernel)
def n27_d3 : List (List Nat) := n27_d3_0
theorem n27_l3 : LevelN true n27_T 3 n27_d3 := n27_l3_0
def n27_x3 := toC16 n27_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len3 : 1 = n27_d3.length := by decide +kernel
def n27_d4_0 : List (List Nat) := [[w82,w96,w107,w146,w163],[w60,w96,w107,w146,w163],[w96,w107,w140,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4_0 : LevelN true n27_T 4 n27_d4_0 :=
  levelStep_fast (nl := 1) (nx := n27_x3) (hintWords 16 16 [0x3684201]) n27_cfg n27_l3 n27_len3 rfl (by decide +kernel)
def n27_d4 : List (List Nat) := n27_d4_0
theorem n27_l4 : LevelN true n27_T 4 n27_d4 := n27_l4_0
def n27_x4 := toC16 n27_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len4 : 3 = n27_d4.length := by decide +kernel
def n27_d5_0 : List (List Nat) := [[w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l5_0 : LevelN true n27_T 5 n27_d5_0 :=
  levelStep_fast (nl := 3) (nx := n27_x4) (hintWords 16 16 [0x30b44a8337000100,0x3439044003]) n27_cfg n27_l4 n27_len4 rfl (by decide +kernel)
def n27_d5 : List (List Nat) := n27_d5_0
theorem n27_l5 : LevelN true n27_T 5 n27_d5 := n27_l5_0
def n27_x5 := toC16 n27_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len5 : 1 = n27_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 6 :=
  lowSearch n27_B n27_l5 (by decide +kernel)

def n28_T : Nat := 0x1818181818181818
def n28_R : List Nat := [0,1,2]
def n28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := []
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by simp [n28_Z]
def n28_C : List (Nat × List (Nat × Nat × Nat)) := []
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [8,16]
def n28_QM : List Nat := [1,2,4,32,64,0x80]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 0 0 63 2 6 64 65 0xfff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_d2_0 : List (List Nat) := [[w78,w136,w146],[w96,w107,w149],[w96,w100,w107],[w96,w131,w146],[w41,w107,w146],[w89,w107,w146],[w48,w96,w146],[w20,w60,w107]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l2_0 : LevelN true n28_T 2 n28_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n28_cfg (LevelN_nil true n28_T 1) rfl rfl (by decide +kernel)
def n28_d2 : List (List Nat) := n28_d2_0
theorem n28_l2 : LevelN true n28_T 2 n28_d2 := n28_l2_0
def n28_x2 := toC16 n28_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len2 : 8 = n28_d2.length := by decide +kernel
def n28_d3_0 : List (List Nat) := [[w78,w96,w107,w146],[w96,w107,w136,w146],[w39,w96,w107,w146],[w82,w96,w107,w146],[w96,w107,w146,w154],[w20,w96,w107,w146],[w45,w96,w107,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l3_0 : LevelN true n28_T 3 n28_d3_0 :=
  levelStep_fast (nl := 8) (nx := n28_x2) (hintWords 16 16 [0xf76dc3a100]) n28_cfg n28_l2 n28_len2 rfl (by decide +kernel)
def n28_d3 : List (List Nat) := n28_d3_0
theorem n28_l3 : LevelN true n28_T 3 n28_d3 := n28_l3_0
def n28_x3 := toC16 n28_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len3 : 7 = n28_d3.length := by decide +kernel
def n28_d4_0 : List (List Nat) := [[w96,w107,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l4_0 : LevelN true n28_T 4 n28_d4_0 :=
  levelStep_fast (nl := 7) (nx := n28_x3) (hintWords 16 16 [0x6cbad5439210]) n28_cfg n28_l3 n28_len3 rfl (by decide +kernel)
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

def n29_T : Nat := 0x18b018b018b018b0
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s0 : SliceProp true n29_R n29_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n29_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s1 : SliceProp true n29_R n29_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n29_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s2 : SliceProp true n29_R n29_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n29_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s3 : SliceProp true n29_R n29_T (0xff00,5,[0,1,2],false) :=
  mkSlice (w := 8) n29_B n28_B n28_L (by decide +kernel)
def n29_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f0,3,[3,1,0],true),(0xff00,5,[0,1,2],false)]
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n29_s0
  · exact n29_s1
  · exact n29_s2
  · exact n29_s3
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(3,[(0,0,1)]),(3,[(2,0,1)]),(3,[(3,0,1)]),(3,[(0,0,2)]),(2,[]),(3,[(3,0,2)]),(3,[(0,1,2)]),(3,[(3,1,2)]),(1,[]),(0,[]),(3,[(0,0,2),(2,1,3)]),(1,[(0,0,1)]),(1,[(0,0,2)]),(3,[(0,0,2),(1,1,3)]),(3,[(3,0,1),(2,2,3)]),(1,[(0,0,1),(0,0,2)]),(0,[(2,0,1)]),(1,[(0,0,2),(0,0,1)]),(0,[(3,0,2),(1,1,3)]),(3,[(2,0,2)]),(1,[(2,0,1)]),(0,[(0,0,2)]),(3,[(0,1,2),(2,0,3)]),(3,[(2,1,2)])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[[]],[4,5,7,11,12],[0,1,2,3,6,8,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [16,32,0x80,0x800,0x1000]
def n29_QM : List Nat := [1,2,4,8,64,0x100,0x200,0x400,0x2000,0x4000,0x8000]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 25 25 2047 5 11 2048 0x100200400801 0x7fffffffffffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_d2_0 : List (List Nat) := [[w58,w90,w152],[w58,w63,w90]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l2_0 : LevelN true n29_T 2 n29_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 12 [19]) n29_cfg (LevelN_nil true n29_T 1) rfl rfl (by decide +kernel)
def n29_d2 : List (List Nat) := n29_d2_0
theorem n29_l2 : LevelN true n29_T 2 n29_d2 := n29_l2_0
def n29_x2 := toC16 n29_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len2 : 2 = n29_d2.length := by decide +kernel
def n29_d3_0 : List (List Nat) := [[w76,w90,w107,w146],[w75,w90,w107,w146],[w57,w78,w90,w146],[w78,w90,w102,w146],[w82,w90,w131,w146],[w58,w82,w90,w146],[w58,w90,w107,w146],[w58,w90,w146],[w82,w90,w107,w152],[w63,w82,w90,w107],[w59,w90,w96,w146],[w90,w96,w104,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3_0 : LevelN true n29_T 3 n29_d3_0 :=
  levelStep_fast (nl := 2) (nx := n29_x2) (hintWords 32 12 [0x6a19d663283d6b]) n29_cfg n29_l2 n29_len2 rfl (by decide +kernel)
def n29_d3_1 : List (List Nat) := [[w19,w63,w96,w107],[w88,w90,w107,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3_1 : LevelN true n29_T 3 n29_d3_1 :=
  levelStep_fast (nl := 2) (nx := n29_x2) (hintWords 16 16 [11]) n29_cfg n29_l2 n29_len2 rfl (by decide +kernel)
def n29_d3 : List (List Nat) := (n29_d3_0 ++ n29_d3_1)
theorem n29_l3 : LevelN true n29_T 3 n29_d3 := (LevelN_append n29_l3_0 n29_l3_1)
def n29_x3 := toC16 n29_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len3 : 14 = n29_d3.length := by decide +kernel
def n29_d4_0 : List (List Nat) := [[w76,w96,w107,w146,w163],[w75,w96,w107,w146,w163],[w78,w82,w107,w146,w163],[w78,w90,w107,w146],[w78,w96,w102,w146,w163],[w82,w96,w131,w146,w163],[w58,w82,w96,w146,w163],[w58,w96,w107,w146,w163],[w58,w96,w146,w163],[w82,w90,w107,w146],[w96,w103,w107,w146,w163],[w77,w90,w96,w107,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_0 : LevelN true n29_T 4 n29_d4_0 :=
  levelStep_fast (nl := 14) (nx := n29_x3) (hintWords 64 10 [0x64328000c15a64b,0x39d2dc14d71b35a,0x2e02d144c31f3de,0x18a81f79d64000b,0x160854108a1]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4_1 : List (List Nat) := [[w57,w90,w96,w107,w146],[w80,w90,w96,w107,w146],[w90,w96,w107,w146,w152],[w19,w90,w96,w107,w146],[w63,w90,w96,w107,w146],[w90,w96,w102,w107,w146],[w22,w90,w96,w107,w146],[w41,w96,w107,w146,w163],[w88,w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_1 : LevelN true n29_T 4 n29_d4_1 :=
  levelStep_fast (nl := 14) (nx := n29_x3) (hintWords 64 10 [0x9060218cd51b0c0,0x70a66294602510d,0x98b5d198a]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4 : List (List Nat) := (n29_d4_0 ++ n29_d4_1)
theorem n29_l4 : LevelN true n29_T 4 n29_d4 := (LevelN_append n29_l4_0 n29_l4_1)
def n29_x4 := toC16 n29_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len4 : 21 = n29_d4.length := by decide +kernel
def n29_d5_0 : List (List Nat) := [[w78,w96,w107,w146,w163],[w82,w96,w107,w146,w163],[w20,w96,w107,w146,w163],[w90,w96,w107,w146],[w96,w102,w107,w146,w163],[w22,w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_0 : LevelN true n29_T 5 n29_d5_0 :=
  levelStep_fast (nl := 21) (nx := n29_x4) (hintWords 64 10 [0x16851590ca089,0x4a29b28928a040,0x25e64514974105c,0x1062a181f249,0x88428a14528a6c4,0x8c524510530c104,0x14a145505005145,0x34d90000054550a,0x28a29c2a9a279a5,0xacda8a28a2a228a,0x147a8974ab0a64d,0x1452470001c8245,0x14716d14a1471c9,0x158ad1458140145,0x5245]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5 : List (List Nat) := n29_d5_0
theorem n29_l5 : LevelN true n29_T 5 n29_d5 := n29_l5_0
def n29_x5 := toC16 n29_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len5 : 6 = n29_d5.length := by decide +kernel
def n29_d6_0 : List (List Nat) := [[w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l6_0 : LevelN true n29_T 6 n29_d6_0 :=
  levelStep_fast (nl := 6) (nx := n29_x5) (hintWords 32 12 [0x38056d5a52559,0x13e4f400,0]) n29_cfg n29_l5 n29_len5 rfl (by decide +kernel)
def n29_d6 : List (List Nat) := n29_d6_0
theorem n29_l6 : LevelN true n29_T 6 n29_d6 := n29_l6_0
def n29_x6 := toC16 n29_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len6 : 1 = n29_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 7 :=
  lowSearch n29_B n29_l6 (by decide +kernel)

def n31_T : Nat := 0x7a207a207a207a2
def n31_R : List Nat := [0,1,2,3]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s0 : SliceProp true n31_R n31_T (0xaaaa,3,[3,1,2],true) :=
  mkSlice (w := 1) n31_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s1 : SliceProp true n31_R n31_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n31_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s2 : SliceProp true n31_R n31_T (0xcccc,5,[0,2,3],false) :=
  mkSlice (w := 2) n31_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s3 : SliceProp true n31_R n31_T (0xf0f,3,[3,0,1],false) :=
  mkSlice (w := 0) n31_B n4_B n4_L (by decide +kernel)
def n31_Z : List SliceD := [(0xaaaa,3,[3,1,2],true),(0x3333,3,[0,3,2],false),(0xcccc,5,[0,2,3],false),(0xf0f,3,[3,0,1],false)]
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n31_s0
  · exact n31_s1
  · exact n31_s2
  · exact n31_s3
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[]),(2,[]),(2,[(2,0,1)]),(2,[(0,0,2)]),(2,[(2,0,2)]),(2,[(1,1,2)]),(2,[(3,1,2)])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[],[1,5,7,8,9,10],[0,2,3,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,32,0x80,0x100,0x200,0x400]
def n31_QM : List Nat := [1,4,8,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 9 9 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_d5_0 : List (List Nat) := [[w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l5_0 : LevelN true n31_T 5 n31_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x3206050401033032,0x817132321323]) n31_cfg (LevelN_nil true n31_T 4) rfl rfl (by decide +kernel)
def n31_d5 : List (List Nat) := n31_d5_0
theorem n31_l5 : LevelN true n31_T 5 n31_d5 := n31_l5_0
def n31_x5 := toC16 n31_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len5 : 1 = n31_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 6 :=
  lowSearch n31_B n31_l5 (by decide +kernel)

def n32_T : Nat := 0x7a2f70007a2f700
def n32_R : List Nat := [0,1,2,3,4]
def n32_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,11,15),(3,0,8),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s0 : SliceProp true n32_R n32_T (0xaaaaaaaa,6,[2,1,3,4],false) :=
  mkSlice (w := 1) n32_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s1 : SliceProp true n32_R n32_T (0x33333333,5,[0,3,4,2],false) :=
  mkSlice (w := 0) n32_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s2 : SliceProp true n32_R n32_T (0xcccccccc,7,[2,0,3,4],false) :=
  mkSlice (w := 2) n32_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s3 : SliceProp true n32_R n32_T (0x30303030,4,[0,3,4],false) :=
  mkSlice (w := 4) n32_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s4 : SliceProp true n32_R n32_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n32_B n31_B n31_L (by decide +kernel)
def n32_Z : List SliceD := [(0xaaaaaaaa,6,[2,1,3,4],false),(0x33333333,5,[0,3,4,2],false),(0xcccccccc,7,[2,0,3,4],false),(0x30303030,4,[0,3,4],false),(0xffff0000,6,[0,1,2,3],false)]
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n32_s0
  · exact n32_s1
  · exact n32_s2
  · exact n32_s3
  · exact n32_s4
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(4,[]),(0,[]),(3,[]),(2,[]),(2,[(0,0,2)]),(2,[(2,0,2)])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[],[8,9,10,12,13,14,15,17,21,23,24,25,26],[0,1,2,3,4,5,6,7,11,16,18,19,20,22,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000,0x20000,0x200000,0x800000,0x1000000,0x2000000,0x4000000]
def n32_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x800,0x10000,0x40000,0x80000,0x100000,0x400000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 7 7 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_d7_0 : List (List Nat) := [[w96,w107,w146,w163,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l7_0 : LevelN true n32_T 7 n32_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4609252492482490,0x12492f3a411040e0,9]) n32_cfg (LevelN_nil true n32_T 6) rfl rfl (by decide +kernel)
def n32_d7 : List (List Nat) := n32_d7_0
theorem n32_l7 : LevelN true n32_T 7 n32_d7 := n32_l7_0
def n32_x7 := toC16 n32_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len7 : 1 = n32_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 8 :=
  lowSearch n32_B n32_l7 (by decide +kernel)

def n36_T : Nat := 0xefe0efe0efe0efe
def n36_R : List Nat := [0,1,2,3]
def n36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s0 : SliceProp true n36_R n36_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n36_B n4_B n4_L (by decide +kernel)
def n36_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n36_s0
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800]
def n36_QM : List Nat := [1,0x100,0x1000,0x2000,0x4000,0x8000]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_d3_0 : List (List Nat) := [[w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l3_0 : LevelN true n36_T 3 n36_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n36_cfg (LevelN_nil true n36_T 2) rfl rfl (by decide +kernel)
def n36_d3 : List (List Nat) := n36_d3_0
theorem n36_l3 : LevelN true n36_T 3 n36_d3 := n36_l3_0
def n36_x3 := toC16 n36_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len3 : 1 = n36_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 4 :=
  lowSearch n36_B n36_l3 (by decide +kernel)

def n40_T : Nat := 0x1a1a1a1a1a1a1a1a
def n40_R : List Nat := [0,1,2]
def n40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
def n40_Z : List SliceD := []
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by simp [n40_Z]
def n40_C : List (Nat × List (Nat × Nat × Nat)) := []
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [2,8,16]
def n40_QM : List Nat := [1,4,32,64,0x80]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 0 0 31 3 5 32 0x421 0x7fff n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_d1_0 : List (List Nat) := [[w96,w100],[w129,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l1_0 : LevelN true n40_T 1 n40_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n40_cfg (LevelN_nil true n40_T 0) rfl rfl (by decide +kernel)
def n40_d1 : List (List Nat) := n40_d1_0
theorem n40_l1 : LevelN true n40_T 1 n40_d1 := n40_l1_0
def n40_x1 := toC16 n40_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len1 : 2 = n40_d1.length := by decide +kernel
def n40_d2_0 : List (List Nat) := [[w96,w136,w146],[w56,w96,w146],[w96,w102,w146],[w45,w96,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l2_0 : LevelN true n40_T 2 n40_d2_0 :=
  levelStep_fast (nl := 2) (nx := n40_x1) (hintWords 2 64 [2]) n40_cfg n40_l1 n40_len1 rfl (by decide +kernel)
def n40_d2 : List (List Nat) := n40_d2_0
theorem n40_l2 : LevelN true n40_T 2 n40_d2 := n40_l2_0
def n40_x2 := toC16 n40_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len2 : 4 = n40_d2.length := by decide +kernel
def n40_d3_0 : List (List Nat) := [[w96,w107,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l3_0 : LevelN true n40_T 3 n40_d3_0 :=
  levelStep_fast (nl := 4) (nx := n40_x2) (hintWords 4 32 [0xe4]) n40_cfg n40_l2 n40_len2 rfl (by decide +kernel)
def n40_d3 : List (List Nat) := n40_d3_0
theorem n40_l3 : LevelN true n40_T 3 n40_d3 := n40_l3_0
def n40_x3 := toC16 n40_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len3 : 1 = n40_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 4 :=
  lowSearch n40_B n40_l3 (by decide +kernel)

def n41_T : Nat := 0x1e1e1e1e1e1e1e1e
def n41_R : List Nat := [0,1,2]
def n41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
def n41_Z : List SliceD := []
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by simp [n41_Z]
def n41_C : List (Nat × List (Nat × Nat × Nat)) := []
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [2,4,8,16]
def n41_QM : List Nat := [1,32,64,0x80]
def n41_C16 := toC16 n41_t.cuts
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 0 0 15 4 4 16 0x1111 0xffff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_d1_0 : List (List Nat) := [[w136,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l1_0 : LevelN true n41_T 1 n41_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n41_cfg (LevelN_nil true n41_T 0) rfl rfl (by decide +kernel)
def n41_d1 : List (List Nat) := n41_d1_0
theorem n41_l1 : LevelN true n41_T 1 n41_d1 := n41_l1_0
def n41_x1 := toC16 n41_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len1 : 1 = n41_d1.length := by decide +kernel
def n41_d2_0 : List (List Nat) := [[w96,w136,w146],[w136,w146],[w39,w107,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l2_0 : LevelN true n41_T 2 n41_d2_0 :=
  levelStep_fast (nl := 1) (nx := n41_x1) (hintWords 2 64 [0]) n41_cfg n41_l1 n41_len1 rfl (by decide +kernel)
def n41_d2 : List (List Nat) := n41_d2_0
theorem n41_l2 : LevelN true n41_T 2 n41_d2 := n41_l2_0
def n41_x2 := toC16 n41_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len2 : 3 = n41_d2.length := by decide +kernel
def n41_d3_0 : List (List Nat) := [[w96,w107,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3_0 : LevelN true n41_T 3 n41_d3_0 :=
  levelStep_fast (nl := 3) (nx := n41_x2) (hintWords 8 21 [0x5458]) n41_cfg n41_l2 n41_len2 rfl (by decide +kernel)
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

def n42_T : Nat := 0x606060606060606
def n42_R : List Nat := [0,1,2]
def n42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
def n42_Z : List SliceD := []
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by simp [n42_Z]
def n42_C : List (Nat × List (Nat × Nat × Nat)) := []
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [2,4]
def n42_QM : List Nat := [1,8,16,32,64,0x80]
def n42_C16 := toC16 n42_t.cuts
def n42_K16 := toC16 (n42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 0 0 63 2 6 64 65 0xfff n42_PM n42_QM n42_C16 n42_K16 := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_d1_0 : List (List Nat) := [[w154,w160],[w20,w22]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l1_0 : LevelN true n42_T 1 n42_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n42_cfg (LevelN_nil true n42_T 0) rfl rfl (by decide +kernel)
def n42_d1 : List (List Nat) := n42_d1_0
theorem n42_l1 : LevelN true n42_T 1 n42_d1 := n42_l1_0
def n42_x1 := toC16 n42_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len1 : 2 = n42_d1.length := by decide +kernel
def n42_d2_0 : List (List Nat) := [[w96,w146,w160],[w20,w107,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l2_0 : LevelN true n42_T 2 n42_d2_0 :=
  levelStep_fast (nl := 2) (nx := n42_x1) (hintWords 2 64 [2]) n42_cfg n42_l1 n42_len1 rfl (by decide +kernel)
def n42_d2 : List (List Nat) := n42_d2_0
theorem n42_l2 : LevelN true n42_T 2 n42_d2 := n42_l2_0
def n42_x2 := toC16 n42_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len2 : 2 = n42_d2.length := by decide +kernel
def n42_d3_0 : List (List Nat) := [[w96,w107,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l3_0 : LevelN true n42_T 3 n42_d3_0 :=
  levelStep_fast (nl := 2) (nx := n42_x2) (hintWords 4 32 [0xc6]) n42_cfg n42_l2 n42_len2 rfl (by decide +kernel)
def n42_d3 : List (List Nat) := n42_d3_0
theorem n42_l3 : LevelN true n42_T 3 n42_d3 := n42_l3_0
def n42_x3 := toC16 n42_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len3 : 1 = n42_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 4 :=
  lowSearch n42_B n42_l3 (by decide +kernel)

def n43_T : Nat := 0x35a035a035a035a
def n43_R : List Nat := [0,1,2,3]
def n43_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s0 : SliceProp true n43_R n43_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n43_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s1 : SliceProp true n43_R n43_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n43_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s2 : SliceProp true n43_R n43_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n43_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s3 : SliceProp true n43_R n43_T (0xf0f,3,[0,3,1],false) :=
  mkSlice (w := 0) n43_B n4_B n4_L (by decide +kernel)
def n43_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,3,[0,3,1],false)]
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n43_s0
  · exact n43_s1
  · exact n43_s2
  · exact n43_s3
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[(1,0,2)]),(2,[(2,0,2)]),(3,[]),(2,[]),(0,[]),(1,[(1,0,1)]),(2,[(1,0,2),(1,1,2)]),(1,[]),(2,[(1,1,2)])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[[]],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [2,8,16,64,0x100,0x200]
def n43_QM : List Nat := [1,4,32,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n43_C16 := toC16 n43_t.cuts
def n43_K16 := toC16 (n43_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 9 9 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n43_PM n43_QM n43_C16 n43_K16 := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_d3_0 : List (List Nat) := [[w107,w146,w169,w177],[w23,w107,w146,w169],[w98,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l3_0 : LevelN true n43_T 3 n43_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x16e]) n43_cfg (LevelN_nil true n43_T 2) rfl rfl (by decide +kernel)
def n43_d3 : List (List Nat) := n43_d3_0
theorem n43_l3 : LevelN true n43_T 3 n43_d3 := n43_l3_0
def n43_x3 := toC16 n43_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len3 : 3 = n43_d3.length := by decide +kernel
def n43_d4_0 : List (List Nat) := [[w107,w146,w163,w169],[w96,w107,w146,w163,w177],[w23,w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l4_0 : LevelN true n43_T 4 n43_d4_0 :=
  levelStep_fast (nl := 3) (nx := n43_x3) (hintWords 16 16 [0x78941a9050055050,0xa374b3]) n43_cfg n43_l3 n43_len3 rfl (by decide +kernel)
def n43_d4 : List (List Nat) := n43_d4_0
theorem n43_l4 : LevelN true n43_T 4 n43_d4 := n43_l4_0
def n43_x4 := toC16 n43_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len4 : 3 = n43_d4.length := by decide +kernel
def n43_d5_0 : List (List Nat) := [[w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l5_0 : LevelN true n43_T 5 n43_d5_0 :=
  levelStep_fast (nl := 3) (nx := n43_x4) (hintWords 16 16 [0x3244494424423333,0xb2a23333732733]) n43_cfg n43_l4 n43_len4 rfl (by decide +kernel)
def n43_d5 : List (List Nat) := n43_d5_0
theorem n43_l5 : LevelN true n43_T 5 n43_d5 := n43_l5_0
def n43_x5 := toC16 n43_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len5 : 1 = n43_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 6 :=
  lowSearch n43_B n43_l5 (by decide +kernel)

def n44_T : Nat := 0x3ec03ec03ec03ec
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n44_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s1 : SliceProp true n44_R n44_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n44_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s2 : SliceProp true n44_R n44_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n44_B n8_B n8_L (by decide +kernel)
def n44_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n44_s0
  · exact n44_s1
  · exact n44_s2
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,1,2)]),(0,[(0,1,2),(1,0,3)]),(0,[(3,1,2)])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [4,8,32,64,0x80,0x100,0x200]
def n44_QM : List Nat := [1,2,16,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d3_0 : List (List Nat) := [[w96,w146,w157,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l3_0 : LevelN true n44_T 3 n44_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n44_cfg (LevelN_nil true n44_T 2) rfl rfl (by decide +kernel)
def n44_d3 : List (List Nat) := n44_d3_0
theorem n44_l3 : LevelN true n44_T 3 n44_d3 := n44_l3_0
def n44_x3 := toC16 n44_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len3 : 1 = n44_d3.length := by decide +kernel
def n44_d4_0 : List (List Nat) := [[w96,w107,w140,w146,w163],[w96,w107,w146,w163,w177],[w10,w96,w107,w146,w163],[w23,w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4_0 : LevelN true n44_T 4 n44_d4_0 :=
  levelStep_fast (nl := 1) (nx := n44_x3) (hintWords 8 21 [0xa09042cc1]) n44_cfg n44_l3 n44_len3 rfl (by decide +kernel)
def n44_d4 : List (List Nat) := n44_d4_0
theorem n44_l4 : LevelN true n44_T 4 n44_d4 := n44_l4_0
def n44_x4 := toC16 n44_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len4 : 4 = n44_d4.length := by decide +kernel
def n44_d5_0 : List (List Nat) := [[w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_0 : LevelN true n44_T 5 n44_d5_0 :=
  levelStep_fast (nl := 4) (nx := n44_x4) (hintWords 16 16 [0x100100000000100,0x9876222222222200]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5 : List (List Nat) := n44_d5_0
theorem n44_l5 : LevelN true n44_T 5 n44_d5 := n44_l5_0
def n44_x5 := toC16 n44_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len5 : 1 = n44_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 6 :=
  lowSearch n44_B n44_l5 (by decide +kernel)

def n45_T : Nat := 0x358035803580358
def n45_R : List Nat := [0,1,2,3]
def n45_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n45_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s1 : SliceProp true n45_R n45_T (0xaaaa,4,[1,3,2],false) :=
  mkSlice (w := 1) n45_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s2 : SliceProp true n45_R n45_T (0x3333,4,[3,0,2],false) :=
  mkSlice (w := 0) n45_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s3 : SliceProp true n45_R n45_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n45_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s4 : SliceProp true n45_R n45_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n45_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s5 : SliceProp true n45_R n45_T (0xff,4,[1,2,0],false) :=
  mkSlice (w := 0) n45_B n8_B n8_L (by decide +kernel)
def n45_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0xaaaa,4,[1,3,2],false),(0x3333,4,[3,0,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,3,1],false),(0xff,4,[1,2,0],false)]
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
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(1,[(1,0,2)]),(1,[(2,0,2)]),(0,[]),(3,[]),(2,[]),(4,[]),(0,[(1,0,1)]),(3,[(1,0,2)]),(4,[(1,0,1)]),(5,[(1,0,1)]),(3,[(1,1,2),(1,0,2)]),(1,[(1,1,2),(1,0,2)]),(4,[(1,0,1),(0,2,3)]),(5,[(1,0,1),(0,2,3)]),(3,[(2,0,2)]),(0,[(3,0,1)]),(4,[(2,0,1)]),(3,[(1,1,2)]),(1,[(1,0,2),(1,1,2)]),(3,[(2,1,2)]),(2,[(3,0,1)]),(5,[]),(1,[(1,1,2)])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[[],[0,2]],[3,4,6,8,9],[0,1,2,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [8,16,64,0x100,0x200]
def n45_QM : List Nat := [1,2,4,32,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n45_C16 := toC16 n45_t.cuts
def n45_K16 := toC16 (n45_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 24 24 2047 5 11 2048 0x100200400801 0x7fffffffffffff n45_PM n45_QM n45_C16 n45_K16 := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_d2_0 : List (List Nat) := [[w156,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l2_0 : LevelN true n45_T 2 n45_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n45_cfg (LevelN_nil true n45_T 1) rfl rfl (by decide +kernel)
def n45_d2 : List (List Nat) := n45_d2_0
theorem n45_l2 : LevelN true n45_T 2 n45_d2 := n45_l2_0
def n45_x2 := toC16 n45_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len2 : 1 = n45_d2.length := by decide +kernel
def n45_d3_0 : List (List Nat) := [[w160,w169,w177],[w146,w156,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l3_0 : LevelN true n45_T 3 n45_d3_0 :=
  levelStep_fast (nl := 1) (nx := n45_x2) (hintWords 32 12 [0x1adc39ac6618b]) n45_cfg n45_l2 n45_len2 rfl (by decide +kernel)
def n45_d3 : List (List Nat) := n45_d3_0
theorem n45_l3 : LevelN true n45_T 3 n45_d3 := n45_l3_0
def n45_x3 := toC16 n45_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len3 : 2 = n45_d3.length := by decide +kernel
def n45_d4_0 : List (List Nat) := [[w146,w160,w163,w169],[w7,w146,w160,w163],[w96,w160,w163,w177],[w7,w22,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l4_0 : LevelN true n45_T 4 n45_d4_0 :=
  levelStep_fast (nl := 2) (nx := n45_x3) (hintWords 32 12 [0x87214253852502,0x94a2a7c0217bc2f,0x81a9294a5356153,0x56af78850]) n45_cfg n45_l3 n45_len3 rfl (by decide +kernel)
def n45_d4 : List (List Nat) := n45_d4_0
theorem n45_l4 : LevelN true n45_T 4 n45_d4 := n45_l4_0
def n45_x4 := toC16 n45_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len4 : 4 = n45_d4.length := by decide +kernel
def n45_d5_0 : List (List Nat) := [[w96,w146,w160,w163],[w7,w107,w146,w163],[w96,w107,w146,w163,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l5_0 : LevelN true n45_T 5 n45_d5_0 :=
  levelStep_fast (nl := 4) (nx := n45_x4) (hintWords 32 12 [0x9c812048409c27,0x31b46310a40e4f8,0x18c637bc6421086,0x7d5fbae5f500003,0x1dedeb5ed1b45f5,0x2148591b4690060,0x31ac6b18c6]) n45_cfg n45_l4 n45_len4 rfl (by decide +kernel)
def n45_d5 : List (List Nat) := n45_d5_0
theorem n45_l5 : LevelN true n45_T 5 n45_d5 := n45_l5_0
def n45_x5 := toC16 n45_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len5 : 3 = n45_d5.length := by decide +kernel
def n45_d6_0 : List (List Nat) := [[w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l6_0 : LevelN true n45_T 6 n45_d6_0 :=
  levelStep_fast (nl := 3) (nx := n45_x5) (hintWords 32 12 [0x1ec0300c0301003,0x21485270b821419,0xb1b46]) n45_cfg n45_l5 n45_len5 rfl (by decide +kernel)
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

def n46_T : Nat := 0x7f007f007f007f0
def n46_R : List Nat := [0,1,2,3]
def n46_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s0 : SliceProp true n46_R n46_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n46_B n40_B n40_L (by decide +kernel)
def n46_Z : List SliceD := [(0xaaaa,4,[2,1,3],false)]
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by
  simp only [n46_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n46_s0
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[],[4,5,6,7,8,9,10],[0,1,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x400]
def n46_QM : List Nat := [1,2,4,8,0x800,0x1000,0x2000,0x4000,0x8000]
def n46_C16 := toC16 n46_t.cuts
def n46_K16 := toC16 (n46_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n46_PM n46_QM n46_C16 n46_K16 := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_d4_0 : List (List Nat) := [[w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l4_0 : LevelN true n46_T 4 n46_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n46_cfg (LevelN_nil true n46_T 3) rfl rfl (by decide +kernel)
def n46_d4 : List (List Nat) := n46_d4_0
theorem n46_l4 : LevelN true n46_T 4 n46_d4 := n46_l4_0
def n46_x4 := toC16 n46_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len4 : 1 = n46_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 5 :=
  lowSearch n46_B n46_l4 (by decide +kernel)

def n47_T : Nat := 0x6e006e006e006e
def n47_R : List Nat := [0,1,2,3]
def n47_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s0 : SliceProp true n47_R n47_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n47_B n6_B n6_L (by decide +kernel)
def n47_Z : List SliceD := [(0xff,4,[0,1,2],false)]
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by
  simp only [n47_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n47_s0
def n47_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[],[1,2,3,5,6],[0,4,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [2,4,8,32,64]
def n47_QM : List Nat := [1,16,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n47_C16 := toC16 n47_t.cuts
def n47_K16 := toC16 (n47_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n47_PM n47_QM n47_C16 n47_K16 := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_d4_0 : List (List Nat) := [[w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l4_0 : LevelN true n47_T 4 n47_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x124a3488]) n47_cfg (LevelN_nil true n47_T 3) rfl rfl (by decide +kernel)
def n47_d4 : List (List Nat) := n47_d4_0
theorem n47_l4 : LevelN true n47_T 4 n47_d4 := n47_l4_0
def n47_x4 := toC16 n47_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len4 : 1 = n47_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 5 :=
  lowSearch n47_B n47_l4 (by decide +kernel)

def n49_T : Nat := 0x1afa1afa1afa1afa
def n49_R : List Nat := [0,1,2,3]
def n49_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s0 : SliceProp true n49_R n49_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n49_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s1 : SliceProp true n49_R n49_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n49_B n4_B n4_L (by decide +kernel)
def n49_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,3,[0,2,3],false)]
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by
  simp only [n49_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n49_s0
  · exact n49_s1
def n49_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x800,0x1000]
def n49_QM : List Nat := [1,4,0x100,0x400,0x2000,0x4000,0x8000]
def n49_C16 := toC16 n49_t.cuts
def n49_K16 := toC16 (n49_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n49_PM n49_QM n49_C16 n49_K16 := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_d4_0 : List (List Nat) := [[w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l4_0 : LevelN true n49_T 4 n49_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xe114]) n49_cfg (LevelN_nil true n49_T 3) rfl rfl (by decide +kernel)
def n49_d4 : List (List Nat) := n49_d4_0
theorem n49_l4 : LevelN true n49_T 4 n49_d4 := n49_l4_0
def n49_x4 := toC16 n49_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len4 : 1 = n49_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 5 :=
  lowSearch n49_B n49_l4 (by decide +kernel)

def n50_T : Nat := 0x1efe1efe1efe1efe
def n50_R : List Nat := [0,1,2,3]
def n50_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s0 : SliceProp true n50_R n50_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n50_B n6_B n6_L (by decide +kernel)
def n50_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by
  simp only [n50_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n50_s0
def n50_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000]
def n50_QM : List Nat := [1,0x100,0x2000,0x4000,0x8000]
def n50_C16 := toC16 n50_t.cuts
def n50_K16 := toC16 (n50_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n50_PM n50_QM n50_C16 n50_K16 := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_d4_0 : List (List Nat) := [[w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l4_0 : LevelN true n50_T 4 n50_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x2400]) n50_cfg (LevelN_nil true n50_T 3) rfl rfl (by decide +kernel)
def n50_d4 : List (List Nat) := n50_d4_0
theorem n50_l4 : LevelN true n50_T 4 n50_d4 := n50_l4_0
def n50_x4 := toC16 n50_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len4 : 1 = n50_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 5 :=
  lowSearch n50_B n50_l4 (by decide +kernel)

def n51_T : Nat := 0x3ecffec03ecffec
def n51_R : List Nat := [0,1,2,3,4]
def n51_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,10,26)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s0 : SliceProp true n51_R n51_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n51_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s1 : SliceProp true n51_R n51_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n51_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s2 : SliceProp true n51_R n51_T (0x33333333,5,[0,3,2,4],false) :=
  mkSlice (w := 0) n51_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s3 : SliceProp true n51_R n51_T (0x5050505,4,[1,3,4],false) :=
  mkSlice (w := 0) n51_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s4 : SliceProp true n51_R n51_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n51_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s5 : SliceProp true n51_R n51_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n51_B n44_B n44_L (by decide +kernel)
def n51_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,5,[0,3,2,4],false),(0x5050505,4,[1,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xffff0000,6,[0,1,2,3],false)]
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by
  simp only [n51_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n51_s0
  · exact n51_s1
  · exact n51_s2
  · exact n51_s3
  · exact n51_s4
  · exact n51_s5
def n51_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(4,[]),(1,[]),(2,[]),(3,[]),(5,[])]
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[],[2,3,5,6,7,8,9,10,11,12,13,14,15,18,19,21,22,23,24,25],[0,1,4,16,17,20,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [4,8,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x200000,0x400000,0x800000,0x1000000,0x2000000]
def n51_QM : List Nat := [1,2,16,0x10000,0x20000,0x100000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n51_C16 := toC16 n51_t.cuts
def n51_K16 := toC16 (n51_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 6 6 4095 20 12 4096 0x1001001001001001001001001001001001001001001001001001001001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n51_PM n51_QM n51_C16 n51_K16 := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_d6_0 : List (List Nat) := [[w96,w107,w146,w163,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_0 : LevelN true n51_T 6 n51_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x80409000080,0x18618db6db6d9658,0xb6db4c]) n51_cfg (LevelN_nil true n51_T 5) rfl rfl (by decide +kernel)
def n51_d6 : List (List Nat) := n51_d6_0
theorem n51_l6 : LevelN true n51_T 6 n51_d6 := n51_l6_0
def n51_x6 := toC16 n51_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len6 : 1 = n51_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 7 :=
  lowSearch n51_B n51_l6 (by decide +kernel)

def n52_T : Nat := 0x78a078a078a078a
def n52_R : List Nat := [0,1,2,3]
def n52_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s0 : SliceProp true n52_R n52_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n52_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s1 : SliceProp true n52_R n52_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n52_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s2 : SliceProp true n52_R n52_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n52_B n6_B n6_L (by decide +kernel)
def n52_Z : List SliceD := [(0xaaaa,3,[3,2,1],true),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,3,1],false)]
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by
  simp only [n52_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n52_s0
  · exact n52_s1
  · exact n52_s2
def n52_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,0,2)]),(2,[])]
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[[]],[1,3,7,8,9,10],[0,2,4,5,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [2,8,0x80,0x100,0x200,0x400]
def n52_QM : List Nat := [1,4,16,32,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n52_C16 := toC16 n52_t.cuts
def n52_K16 := toC16 (n52_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n52_PM n52_QM n52_C16 n52_K16 := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_d3_0 : List (List Nat) := [[w78,w96,w151,w163],[w7,w78,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l3_0 : LevelN true n52_T 3 n52_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n52_cfg (LevelN_nil true n52_T 2) rfl rfl (by decide +kernel)
def n52_d3 : List (List Nat) := n52_d3_0
theorem n52_l3 : LevelN true n52_T 3 n52_d3 := n52_l3_0
def n52_x3 := toC16 n52_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len3 : 2 = n52_d3.length := by decide +kernel
def n52_d4_0 : List (List Nat) := [[w78,w96,w146,w163],[w90,w96,w107,w146,w163],[w7,w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l4_0 : LevelN true n52_T 4 n52_d4_0 :=
  levelStep_fast (nl := 2) (nx := n52_x3) (hintWords 8 21 [0x5a10501]) n52_cfg n52_l3 n52_len3 rfl (by decide +kernel)
def n52_d4 : List (List Nat) := n52_d4_0
theorem n52_l4 : LevelN true n52_T 4 n52_d4 := n52_l4_0
def n52_x4 := toC16 n52_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len4 : 3 = n52_d4.length := by decide +kernel
def n52_d5_0 : List (List Nat) := [[w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l5_0 : LevelN true n52_T 5 n52_d5_0 :=
  levelStep_fast (nl := 3) (nx := n52_x4) (hintWords 8 21 [0x125b6c61430c1221,0x36d9]) n52_cfg n52_l4 n52_len4 rfl (by decide +kernel)
def n52_d5 : List (List Nat) := n52_d5_0
theorem n52_l5 : LevelN true n52_T 5 n52_d5 := n52_l5_0
def n52_x5 := toC16 n52_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len5 : 1 = n52_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_L : LowN true n52_R n52_T 6 :=
  lowSearch n52_B n52_l5 (by decide +kernel)

def n53_T : Nat := 0x25c025c025c025c
def n53_R : List Nat := [0,1,2,3]
def n53_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s0 : SliceProp true n53_R n53_T (0xaaaa,4,[1,3,2],false) :=
  mkSlice (w := 1) n53_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s1 : SliceProp true n53_R n53_T (0x3333,5,[0,3,2],false) :=
  mkSlice (w := 0) n53_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s2 : SliceProp true n53_R n53_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n53_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s3 : SliceProp true n53_R n53_T (0xff,3,[1,2,0],false) :=
  mkSlice (w := 0) n53_B n4_B n4_L (by decide +kernel)
def n53_Z : List SliceD := [(0xaaaa,4,[1,3,2],false),(0x3333,5,[0,3,2],false),(0xf0f,4,[0,1,3],false),(0xff,3,[1,2,0],false)]
theorem n53_Z_ok : ∀ s ∈ n53_Z, SliceProp true n53_R n53_T s := by
  simp only [n53_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n53_s0
  · exact n53_s1
  · exact n53_s2
  · exact n53_s3
def n53_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(0,[]),(3,[]),(1,[]),(1,[(1,1,2)]),(1,[(3,1,2)]),(2,[]),(1,[(2,0,2)]),(1,[(1,1,2),(0,0,3)]),(0,[(1,1,2)]),(1,[(0,0,1)]),(2,[(0,0,2)]),(1,[(2,0,1)]),(1,[(2,0,1),(1,2,3)]),(1,[(1,0,2)]),(2,[(2,0,1)]),(0,[(1,0,2),(1,1,2)]),(0,[(1,1,2),(1,0,2)]),(1,[(2,1,2)]),(0,[(2,1,2)])]
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[],[[]],[2,3,4,6,9],[0,1,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t :=
  mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [4,8,16,64,0x200]
def n53_QM : List Nat := [1,2,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n53_C16 := toC16 n53_t.cuts
def n53_K16 := toC16 (n53_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 20 20 2047 5 11 2048 0x100200400801 0x7fffffffffffff n53_PM n53_QM n53_C16 n53_K16 := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_d2_0 : List (List Nat) := [[w91,w155,w160],[w11,w91,w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l2_0 : LevelN true n53_T 2 n53_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 12 [16]) n53_cfg (LevelN_nil true n53_T 1) rfl rfl (by decide +kernel)
def n53_d2 : List (List Nat) := n53_d2_0
theorem n53_l2 : LevelN true n53_T 2 n53_d2 := n53_l2_0
def n53_x2 := toC16 n53_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len2 : 2 = n53_d2.length := by decide +kernel
def n53_d3_0 : List (List Nat) := [[w96,w160,w163,w164],[w6,w96,w160,w163],[w7,w20,w160,w163],[w20,w89,w160,w163],[w96,w152,w160,w163],[w91,w96,w160,w163],[w91,w160,w163,w177],[w91,w160,w163],[w66,w160,w163,w177],[w96,w155,w160,w177],[w11,w96,w160,w177],[w17,w146,w160,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l3_0 : LevelN true n53_T 3 n53_d3_0 :=
  levelStep_fast (nl := 2) (nx := n53_x2) (hintWords 32 12 [0xad208ad20b8c108]) n53_cfg n53_l2 n53_len2 rfl (by decide +kernel)
def n53_d3_1 : List (List Nat) := [[w92,w146,w160,w163],[w11,w18,w96,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l3_1 : LevelN true n53_T 3 n53_d3_1 :=
  levelStep_fast (nl := 2) (nx := n53_x2) (hintWords 2 64 []) n53_cfg n53_l2 n53_len2 rfl (by decide +kernel)
def n53_d3 : List (List Nat) := (n53_d3_0 ++ n53_d3_1)
theorem n53_l3 : LevelN true n53_T 3 n53_d3 := (LevelN_append n53_l3_0 n53_l3_1)
def n53_x3 := toC16 n53_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len3 : 14 = n53_d3.length := by decide +kernel
def n53_d4_0 : List (List Nat) := [[w96,w107,w146,w163,w164],[w6,w96,w107,w146,w163],[w7,w20,w107,w146,w163],[w20,w96,w160,w163],[w20,w96,w107,w163,w177],[w96,w107,w146,w152,w163],[w90,w96,w146,w160,w163],[w96,w107,w146,w147,w163],[w7,w96,w146,w160,w163],[w89,w96,w146,w160,w163],[w16,w96,w146,w160,w163],[w96,w160,w163,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l4_0 : LevelN true n53_T 4 n53_d4_0 :=
  levelStep_fast (nl := 14) (nx := n53_x3) (hintWords 32 12 [0xbd680180d615514,0x33566c610915800,0xdeb3083dd7182d5,0x31463f7795]) n53_cfg n53_l3 n53_len3 rfl (by decide +kernel)
def n53_d4_1 : List (List Nat) := [[w96,w146,w155,w160,w163],[w96,w146,w160,w163,w178],[w11,w96,w146,w160,w163],[w18,w96,w146,w160,w163],[w91,w96,w107,w146,w163],[w91,w107,w146,w163,w177],[w91,w107,w146,w163],[w66,w107,w146,w163,w177],[w85,w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l4_1 : LevelN true n53_T 4 n53_d4_1 :=
  levelStep_fast (nl := 14) (nx := n53_x3) (hintWords 64 10 [0xc548081d1437c0,0x2da05924984485e,0x27082086cb209]) n53_cfg n53_l3 n53_len3 rfl (by decide +kernel)
def n53_d4 : List (List Nat) := (n53_d4_0 ++ n53_d4_1)
theorem n53_l4 : LevelN true n53_T 4 n53_d4 := (LevelN_append n53_l4_0 n53_l4_1)
def n53_x4 := toC16 n53_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len4 : 21 = n53_d4.length := by decide +kernel
def n53_d5_0 : List (List Nat) := [[w20,w96,w107,w146,w163],[w90,w96,w107,w146,w163],[w7,w96,w107,w146,w163],[w96,w146,w160,w163],[w96,w107,w146,w163,w177],[w23,w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l5_0 : LevelN true n53_T 5 n53_d5_0 :=
  levelStep_fast (nl := 21) (nx := n53_x4) (hintWords 64 10 [0x5020410c71c3046,0x187581041046095,0x8a0810866071d7,0x412c2086099083,0x30c0c208a682082,0x4c04104655b183,0x618c702041096,0x7006807807405c6,0x18619f1860c30c0,0x9642496068e2860,0x11f184067055066,0x821821840c40c4,0x920a8081086142,0x921824c2084083,0x2182]) n53_cfg n53_l4 n53_len4 rfl (by decide +kernel)
def n53_d5 : List (List Nat) := n53_d5_0
theorem n53_l5 : LevelN true n53_T 5 n53_d5 := n53_l5_0
def n53_x5 := toC16 n53_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len5 : 6 = n53_d5.length := by decide +kernel
def n53_d6_0 : List (List Nat) := [[w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l6_0 : LevelN true n53_T 6 n53_d6_0 :=
  levelStep_fast (nl := 6) (nx := n53_x5) (hintWords 32 12 [0xd8350d02608c23,0xc186318c631dc63,0x326]) n53_cfg n53_l5 n53_len5 rfl (by decide +kernel)
def n53_d6 : List (List Nat) := n53_d6_0
theorem n53_l6 : LevelN true n53_T 6 n53_d6 := n53_l6_0
def n53_x6 := toC16 n53_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len6 : 1 = n53_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_L : LowN true n53_R n53_T 7 :=
  lowSearch n53_B n53_l6 (by decide +kernel)

def n54_T : Nat := 0x28002800280028
def n54_R : List Nat := [0,1,2,3]
def n54_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n54_B n42_B n42_L (by decide +kernel)
def n54_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n54_s0
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[],[3,5],[0,1,2,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [8,32]
def n54_QM : List Nat := [1,2,4,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 5 5 16383 2 14 16384 0x4001 0xfffffff n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_d4_0 : List (List Nat) := [[w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_0 : LevelN true n54_T 4 n54_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n54_cfg (LevelN_nil true n54_T 3) rfl rfl (by decide +kernel)
def n54_d4 : List (List Nat) := n54_d4_0
theorem n54_l4 : LevelN true n54_T 4 n54_d4 := n54_l4_0
def n54_x4 := toC16 n54_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len4 : 1 = n54_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 5 :=
  lowSearch n54_B n54_l4 (by decide +kernel)

def n57_T : Nat := 0xeacaeacaeacaeaca
def n57_R : List Nat := [0,1,2,3]
def n57_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_B : baseOK n57_T n57_R n57_E = true := by decide +kernel
def n57_Z : List SliceD := []
theorem n57_Z_ok : ∀ s ∈ n57_Z, SliceProp true n57_R n57_T s := by simp [n57_Z]
def n57_C : List (Nat × List (Nat × Nat × Nat)) := []
def n57_t : Tabs := (n57_C.map (mkCut true n57_Z),[],[],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_tp : TabsP true n57_R n57_T n57_t :=
  mkTabsP (cutsGood n57_Z_ok (by decide +kernel)) (by decide +kernel)
def n57_PM : List Nat := [2,8,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n57_QM : List Nat := [1,4,16,32,0x100,0x400,0x1000]
def n57_C16 := toC16 n57_t.cuts
def n57_K16 := toC16 (n57_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_cfg : DagCfg true n57_R n57_T n57_E n57_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n57_PM n57_QM n57_C16 n57_K16 := mkDagCfg n57_B n57_tp (by decide +kernel)
def n57_d3_0 : List (List Nat) := [[w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l3_0 : LevelN true n57_T 3 n57_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n57_cfg (LevelN_nil true n57_T 2) rfl rfl (by decide +kernel)
def n57_d3 : List (List Nat) := n57_d3_0
theorem n57_l3 : LevelN true n57_T 3 n57_d3 := n57_l3_0
def n57_x3 := toC16 n57_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len3 : 1 = n57_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_L : LowN true n57_R n57_T 4 :=
  lowSearch n57_B n57_l3 (by decide +kernel)

def n58_T : Nat := 0x3f6e2e003f6e2e
def n58_R : List Nat := [0,1,2,3,4]
def n58_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,6,14),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_B : baseOK n58_T n58_R n58_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s0 : SliceProp true n58_R n58_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n58_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s1 : SliceProp true n58_R n58_T (0xf0f0f0f0,7,[3,0,4,1],false) :=
  mkSlice (w := 4) n58_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s2 : SliceProp true n58_R n58_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n58_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s3 : SliceProp true n58_R n58_T (0xffff,5,[3,0,1,2],false) :=
  mkSlice (w := 0) n58_B n9_B n9_L (by decide +kernel)
def n58_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0xf0f0f0f0,7,[3,0,4,1],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff,5,[3,0,1,2],false)]
theorem n58_Z_ok : ∀ s ∈ n58_Z, SliceProp true n58_R n58_T s := by
  simp only [n58_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n58_s0
  · exact n58_s1
  · exact n58_s2
  · exact n58_s3
def n58_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[]),(1,[(1,1,2)]),(1,[]),(1,[(0,0,3)]),(1,[(2,0,3)]),(1,[(1,2,3)]),(1,[(3,2,3)]),(1,[(2,0,2)])]
def n58_t : Tabs := (n58_C.map (mkCut true n58_Z),[],[],[1,2,3,5,9,10,11,13,14,16,17,18,19,20,21],[0,4,6,7,8,12,15,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_tp : TabsP true n58_R n58_T n58_t :=
  mkTabsP (cutsGood n58_Z_ok (by decide +kernel)) (by decide +kernel)
def n58_PM : List Nat := [2,4,8,32,0x200,0x400,0x800,0x2000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000]
def n58_QM : List Nat := [1,16,64,0x80,0x100,0x1000,0x8000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n58_C16 := toC16 n58_t.cuts
def n58_K16 := toC16 (n58_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_cfg : DagCfg true n58_R n58_T n58_E n58_t 10 10 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n58_PM n58_QM n58_C16 n58_K16 := mkDagCfg n58_B n58_tp (by decide +kernel)
def n58_d7_0 : List (List Nat) := [[w96,w107,w146,w163,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l7_0 : LevelN true n58_T 7 n58_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x302011000000000,0x2872611544444420,0x191224424114]) n58_cfg (LevelN_nil true n58_T 6) rfl rfl (by decide +kernel)
def n58_d7 : List (List Nat) := n58_d7_0
theorem n58_l7 : LevelN true n58_T 7 n58_d7 := n58_l7_0
def n58_x7 := toC16 n58_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_len7 : 1 = n58_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_L : LowN true n58_R n58_T 8 :=
  lowSearch n58_B n58_l7 (by decide +kernel)

def n59_T : Nat := 0x285f7c00285f7c
def n59_R : List Nat := [0,1,2,3,4]
def n59_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_B : baseOK n59_T n59_R n59_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s0 : SliceProp true n59_R n59_T (0xaaaaaaaa,6,[1,4,2,3],false) :=
  mkSlice (w := 1) n59_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s1 : SliceProp true n59_R n59_T (0x33333333,6,[2,0,4,3],false) :=
  mkSlice (w := 0) n59_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s2 : SliceProp true n59_R n59_T (0xff00ff,6,[0,4,1,2],false) :=
  mkSlice (w := 0) n59_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s3 : SliceProp true n59_R n59_T (0xffff,5,[1,3,2,0],false) :=
  mkSlice (w := 0) n59_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s4 : SliceProp true n59_R n59_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n59_B n54_B n54_L (by decide +kernel)
def n59_Z : List SliceD := [(0xaaaaaaaa,6,[1,4,2,3],false),(0x33333333,6,[2,0,4,3],false),(0xff00ff,6,[0,4,1,2],false),(0xffff,5,[1,3,2,0],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n59_Z_ok : ∀ s ∈ n59_Z, SliceProp true n59_R n59_T s := by
  simp only [n59_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n59_s0
  · exact n59_s1
  · exact n59_s2
  · exact n59_s3
  · exact n59_s4
def n59_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(3,[]),(0,[]),(2,[]),(4,[])]
def n59_t : Tabs := (n59_C.map (mkCut true n59_Z),[],[],[2,3,4,5,6,8,9,10,11,12,14,19,21],[0,1,7,13,15,16,17,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_tp : TabsP true n59_R n59_T n59_t :=
  mkTabsP (cutsGood n59_Z_ok (by decide +kernel)) (by decide +kernel)
def n59_PM : List Nat := [4,8,16,32,64,0x100,0x200,0x400,0x800,0x1000,0x4000,0x80000,0x200000]
def n59_QM : List Nat := [1,2,0x80,0x2000,0x8000,0x10000,0x20000,0x40000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n59_C16 := toC16 n59_t.cuts
def n59_K16 := toC16 (n59_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_cfg : DagCfg true n59_R n59_T n59_E n59_t 5 5 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n59_PM n59_QM n59_C16 n59_K16 := mkDagCfg n59_B n59_tp (by decide +kernel)
def n59_d7_0 : List (List Nat) := [[w96,w107,w146,w163,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l7_0 : LevelN true n59_T 7 n59_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x3216db492000,0x16c990b6d9008018]) n59_cfg (LevelN_nil true n59_T 6) rfl rfl (by decide +kernel)
def n59_d7 : List (List Nat) := n59_d7_0
theorem n59_l7 : LevelN true n59_T 7 n59_d7 := n59_l7_0
def n59_x7 := toC16 n59_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len7 : 1 = n59_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_L : LowN true n59_R n59_T 8 :=
  lowSearch n59_B n59_l7 (by decide +kernel)

def n65_T : Nat := 0x256025602560256
def n65_R : List Nat := [0,1,2,3]
def n65_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_B : baseOK n65_T n65_R n65_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s0 : SliceProp true n65_R n65_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n65_B n40_B n40_L (by decide +kernel)
def n65_Z : List SliceD := [(0x3333,4,[0,3,2],false)]
theorem n65_Z_ok : ∀ s ∈ n65_Z, SliceProp true n65_R n65_T s := by
  simp only [n65_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n65_s0
def n65_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)])]
def n65_t : Tabs := (n65_C.map (mkCut true n65_Z),[],[],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_tp : TabsP true n65_R n65_T n65_t :=
  mkTabsP (cutsGood n65_Z_ok (by decide +kernel)) (by decide +kernel)
def n65_PM : List Nat := [2,4,16,64,0x200]
def n65_QM : List Nat := [1,8,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n65_C16 := toC16 n65_t.cuts
def n65_K16 := toC16 (n65_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_cfg : DagCfg true n65_R n65_T n65_E n65_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n65_PM n65_QM n65_C16 n65_K16 := mkDagCfg n65_B n65_tp (by decide +kernel)
def n65_d4_0 : List (List Nat) := [[w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_0 : LevelN true n65_T 4 n65_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [9]) n65_cfg (LevelN_nil true n65_T 3) rfl rfl (by decide +kernel)
def n65_d4 : List (List Nat) := n65_d4_0
theorem n65_l4 : LevelN true n65_T 4 n65_d4 := n65_l4_0
def n65_x4 := toC16 n65_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len4 : 1 = n65_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_L : LowN true n65_R n65_T 5 :=
  lowSearch n65_B n65_l4 (by decide +kernel)

def n66_T : Nat := 0x246024602460246
def n66_R : List Nat := [0,1,2,3]
def n66_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_B : baseOK n66_T n66_R n66_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s0 : SliceProp true n66_R n66_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n66_B n40_B n40_L (by decide +kernel)
def n66_Z : List SliceD := [(0xf0f,4,[0,3,1],false)]
theorem n66_Z_ok : ∀ s ∈ n66_Z, SliceProp true n66_R n66_T s := by
  simp only [n66_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n66_s0
def n66_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n66_t : Tabs := (n66_C.map (mkCut true n66_Z),[],[],[1,2,6,9],[0,3,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_tp : TabsP true n66_R n66_T n66_t :=
  mkTabsP (cutsGood n66_Z_ok (by decide +kernel)) (by decide +kernel)
def n66_PM : List Nat := [2,4,64,0x200]
def n66_QM : List Nat := [1,8,16,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n66_C16 := toC16 n66_t.cuts
def n66_K16 := toC16 (n66_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_cfg : DagCfg true n66_R n66_T n66_E n66_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n66_PM n66_QM n66_C16 n66_K16 := mkDagCfg n66_B n66_tp (by decide +kernel)
def n66_d4_0 : List (List Nat) := [[w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l4_0 : LevelN true n66_T 4 n66_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8c0440]) n66_cfg (LevelN_nil true n66_T 3) rfl rfl (by decide +kernel)
def n66_d4 : List (List Nat) := n66_d4_0
theorem n66_l4 : LevelN true n66_T 4 n66_d4 := n66_l4_0
def n66_x4 := toC16 n66_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_len4 : 1 = n66_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_L : LowN true n66_R n66_T 5 :=
  lowSearch n66_B n66_l4 (by decide +kernel)

def n67_T : Nat := 0x2cc02cc02cc02cc
def n67_R : List Nat := [0,1,2,3]
def n67_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_B : baseOK n67_T n67_R n67_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_s0 : SliceProp true n67_R n67_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n67_B n40_B n40_L (by decide +kernel)
def n67_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n67_Z_ok : ∀ s ∈ n67_Z, SliceProp true n67_R n67_T s := by
  simp only [n67_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n67_s0
def n67_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n67_t : Tabs := (n67_C.map (mkCut true n67_Z),[],[],[2,3,6,7,9],[0,1,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_tp : TabsP true n67_R n67_T n67_t :=
  mkTabsP (cutsGood n67_Z_ok (by decide +kernel)) (by decide +kernel)
def n67_PM : List Nat := [4,8,64,0x80,0x200]
def n67_QM : List Nat := [1,2,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n67_C16 := toC16 n67_t.cuts
def n67_K16 := toC16 (n67_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_cfg : DagCfg true n67_R n67_T n67_E n67_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n67_PM n67_QM n67_C16 n67_K16 := mkDagCfg n67_B n67_tp (by decide +kernel)
def n67_d4_0 : List (List Nat) := [[w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_l4_0 : LevelN true n67_T 4 n67_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n67_cfg (LevelN_nil true n67_T 3) rfl rfl (by decide +kernel)
def n67_d4 : List (List Nat) := n67_d4_0
theorem n67_l4 : LevelN true n67_T 4 n67_d4 := n67_l4_0
def n67_x4 := toC16 n67_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_len4 : 1 = n67_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_L : LowN true n67_R n67_T 5 :=
  lowSearch n67_B n67_l4 (by decide +kernel)

def n68_T : Nat := 0x2e002e002e002e
def n68_R : List Nat := [0,1,2,3]
def n68_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_B : baseOK n68_T n68_R n68_E = true := by decide +kernel
def n68_Z : List SliceD := []
theorem n68_Z_ok : ∀ s ∈ n68_Z, SliceProp true n68_R n68_T s := by simp [n68_Z]
def n68_C : List (Nat × List (Nat × Nat × Nat)) := []
def n68_t : Tabs := (n68_C.map (mkCut true n68_Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_tp : TabsP true n68_R n68_T n68_t :=
  mkTabsP (cutsGood n68_Z_ok (by decide +kernel)) (by decide +kernel)
def n68_PM : List Nat := [2,4,8,32]
def n68_QM : List Nat := [1,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n68_C16 := toC16 n68_t.cuts
def n68_K16 := toC16 (n68_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_cfg : DagCfg true n68_R n68_T n68_E n68_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n68_PM n68_QM n68_C16 n68_K16 := mkDagCfg n68_B n68_tp (by decide +kernel)
def n68_d3_0 : List (List Nat) := [[w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_l3_0 : LevelN true n68_T 3 n68_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n68_cfg (LevelN_nil true n68_T 2) rfl rfl (by decide +kernel)
def n68_d3 : List (List Nat) := n68_d3_0
theorem n68_l3 : LevelN true n68_T 3 n68_d3 := n68_l3_0
def n68_x3 := toC16 n68_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_len3 : 1 = n68_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_L : LowN true n68_R n68_T 4 :=
  lowSearch n68_B n68_l3 (by decide +kernel)

def n69_T : Nat := 0xf7270000f7270
def n69_R : List Nat := [0,1,2,3,4]
def n69_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,1,9),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_B : baseOK n69_T n69_R n69_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s0 : SliceProp true n69_R n69_T (0x11111111,4,[2,3,4],false) :=
  mkSlice (w := 0) n69_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s1 : SliceProp true n69_R n69_T (0xaaaaaaaa,5,[4,2,3,1],false) :=
  mkSlice (w := 1) n69_B n65_B n65_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s2 : SliceProp true n69_R n69_T (0x33333333,6,[0,2,3,4],false) :=
  mkSlice (w := 0) n69_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s3 : SliceProp true n69_R n69_T (0xcccccccc,5,[2,4,0,3],false) :=
  mkSlice (w := 2) n69_B n66_B n66_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s4 : SliceProp true n69_R n69_T (0xf0f0f0f,5,[0,4,1,3],false) :=
  mkSlice (w := 0) n69_B n67_B n67_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s5 : SliceProp true n69_R n69_T (0xff00ff,5,[0,1,4,2],false) :=
  mkSlice (w := 0) n69_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s6 : SliceProp true n69_R n69_T (0xff00ff00,4,[2,0,1,4],false) :=
  mkSlice (w := 8) n69_B n68_B n68_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s7 : SliceProp true n69_R n69_T (0xffff,4,[2,3,0,1],false) :=
  mkSlice (w := 0) n69_B n13_B n13_L (by decide +kernel)
def n69_Z : List SliceD := [(0x11111111,4,[2,3,4],false),(0xaaaaaaaa,5,[4,2,3,1],false),(0x33333333,6,[0,2,3,4],false),(0xcccccccc,5,[2,4,0,3],false),(0xf0f0f0f,5,[0,4,1,3],false),(0xff00ff,5,[0,1,4,2],false),(0xff00ff00,4,[2,0,1,4],false),(0xffff,4,[2,3,0,1],false)]
theorem n69_Z_ok : ∀ s ∈ n69_Z, SliceProp true n69_R n69_T s := by
  simp only [n69_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n69_s0
  · exact n69_s1
  · exact n69_s2
  · exact n69_s3
  · exact n69_s4
  · exact n69_s5
  · exact n69_s6
  · exact n69_s7
def n69_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(1,[(1,0,3)]),(1,[(3,0,3)]),(6,[]),(1,[(3,1,2)]),(0,[]),(3,[]),(7,[]),(4,[]),(5,[]),(2,[]),(4,[(2,0,2),(1,1,4)]),(1,[(1,1,2),(3,0,3)]),(0,[(1,0,1)]),(0,[(0,1,2),(1,0,3)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(5,[(0,0,1),(3,2,4)]),(0,[(3,1,2)]),(4,[(2,0,2)]),(1,[(1,1,2)]),(5,[(2,0,1)]),(3,[(1,0,3)]),(1,[(1,1,2),(0,3,4)]),(3,[(3,0,3)]),(4,[(1,0,1)]),(3,[(1,1,2)]),(5,[(1,0,2)]),(2,[(1,0,3)]),(2,[(1,0,3),(1,1,2)]),(2,[(1,1,2),(1,0,3)]),(4,[(1,0,1),(0,3,4)]),(4,[(2,0,1)]),(2,[(3,1,2),(1,0,3)]),(3,[(3,1,2)]),(5,[(2,0,2)]),(4,[(1,1,2)]),(5,[(1,1,2)]),(1,[(1,1,2),(1,0,3)]),(4,[(3,1,2)]),(2,[(1,1,2)]),(4,[(0,0,3)]),(5,[(0,0,3)]),(4,[(3,0,3),(1,1,4)]),(2,[(1,1,2),(3,0,4)]),(4,[(3,0,3)]),(4,[(3,1,2),(2,3,4)]),(1,[(1,1,2),(3,3,4)]),(3,[(0,1,3),(1,0,4)]),(4,[(3,2,3)]),(2,[(1,1,2),(1,1,3)]),(2,[(1,1,3),(1,1,2)]),(2,[(3,1,2)]),(2,[(1,1,3)]),(2,[(3,1,3)]),(2,[(1,2,3)]),(2,[(3,2,3)]),(3,[(2,1,3)])]
def n69_t : Tabs := (n69_C.map (mkCut true n69_Z),[],[[]],[4,5,6,9,12,13,14,16,17,18,19],[0,1,2,3,7,8,10,11,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_tp : TabsP true n69_R n69_T n69_t :=
  mkTabsP (cutsGood n69_Z_ok (by decide +kernel)) (by decide +kernel)
def n69_PM : List Nat := [16,32,64,0x200,0x1000,0x2000,0x4000,0x10000,0x20000,0x40000,0x80000]
def n69_QM : List Nat := [1,2,4,8,0x80,0x100,0x400,0x800,0x8000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n69_C16 := toC16 n69_t.cuts
def n69_K16 := toC16 (n69_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_cfg : DagCfg true n69_R n69_T n69_E n69_t 58 58 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n69_PM n69_QM n69_C16 n69_K16 := mkDagCfg n69_B n69_tp (by decide +kernel)
def n69_d1_0 : List (List Nat) := [[w172,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l1_0 : LevelN true n69_T 1 n69_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n69_cfg (LevelN_nil true n69_T 0) rfl rfl (by decide +kernel)
def n69_d1 : List (List Nat) := n69_d1_0
theorem n69_l1 : LevelN true n69_T 1 n69_d1 := n69_l1_0
def n69_x1 := toC16 n69_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_len1 : 1 = n69_d1.length := by decide +kernel
def n69_d2_0 : List (List Nat) := [[w60,w172,w180],[w174,w193,w195],[w146,w174,w186],[w146,w175,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l2_0 : LevelN true n69_T 2 n69_d2_0 :=
  levelStep_fast (nl := 1) (nx := n69_x1) (hintWords 64 10 [0xee8e]) n69_cfg n69_l1 n69_len1 rfl (by decide +kernel)
def n69_d2 : List (List Nat) := n69_d2_0
theorem n69_l2 : LevelN true n69_T 2 n69_d2 := n69_l2_0
def n69_x2 := toC16 n69_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_len2 : 4 = n69_d2.length := by decide +kernel
def n69_d3_0 : List (List Nat) := [[w96,w146,w172,w180],[w96,w176,w180,w182],[w177,w190,w193,w195],[w146,w174,w180,w193],[w51,w146,w174,w180],[w107,w174,w180,w195],[w106,w146,w174,w180],[w105,w146,w174,w180],[w50,w146,w174,w180],[w2,w146,w174,w180],[w51,w146,w173,w180],[w146,w177,w188,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l3_0 : LevelN true n69_T 3 n69_d3_0 :=
  levelStep_fast (nl := 4) (nx := n69_x2) (hintWords 64 10 [0x3d5fcefbed13ba]) n69_cfg n69_l2 n69_len2 rfl (by decide +kernel)
def n69_d3_1 : List (List Nat) := [[w91,w146,w175,w180],[w91,w107,w171,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l3_1 : LevelN true n69_T 3 n69_d3_1 :=
  levelStep_fast (nl := 4) (nx := n69_x2) (hintWords 64 10 [61]) n69_cfg n69_l2 n69_len2 rfl (by decide +kernel)
def n69_d3 : List (List Nat) := (n69_d3_0 ++ n69_d3_1)
theorem n69_l3 : LevelN true n69_T 3 n69_d3 := (LevelN_append n69_l3_0 n69_l3_1)
def n69_x3 := toC16 n69_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_len3 : 14 = n69_d3.length := by decide +kernel
def n69_d4_0 : List (List Nat) := [[w96,w146,w177,w180,w182],[w23,w96,w146,w180,w182],[w96,w146,w161,w180,w182],[w13,w96,w146,w180,w182],[w96,w117,w146,w163,w180],[w96,w117,w146,w177,w180],[w39,w96,w177,w180,w195],[w42,w96,w146,w163,w180],[w40,w96,w146,w163,w180],[w146,w177,w180,w190,w193],[w23,w146,w180,w190,w193],[w146,w163,w190,w193,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l4_0 : LevelN true n69_T 4 n69_d4_0 :=
  levelStep_fast (nl := 14) (nx := n69_x3) (hintWords 64 10 [0x3574bb4503fa34c,0xf3df14]) n69_cfg n69_l3 n69_len3 rfl (by decide +kernel)
def n69_d4_1 : List (List Nat) := [[w146,w163,w190,w193,w196],[w107,w146,w163,w174,w180],[w51,w146,w177,w180,w190],[w107,w177,w180,w190,w195],[w107,w146,w174,w177,w180],[w107,w146,w174,w180],[w0,w146,w177,w180,w193],[w0,w23,w146,w180,w193],[w107,w146,w163,w173,w180],[w107,w146,w173,w177,w180],[w0,w51,w146,w177,w180],[w0,w107,w177,w180,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l4_1 : LevelN true n69_T 4 n69_d4_1 :=
  levelStep_fast (nl := 14) (nx := n69_x3) (hintWords 128 9 [0x437b0a0be80fde3e,0x22443efca14]) n69_cfg n69_l3 n69_len3 rfl (by decide +kernel)
def n69_d4_2 : List (List Nat) := [[w96,w146,w163,w175,w180],[w91,w146,w177,w180,w193],[w66,w146,w177,w180,w193],[w96,w177,w180,w193,w195],[w96,w146,w175,w177,w180],[w107,w146,w177,w180,w188],[w91,w107,w177,w180,w195],[w91,w107,w146,w171,w180],[w107,w146,w177,w180,w185],[w66,w107,w177,w180,w195],[w96,w146,w177,w180,w183],[w51,w96,w177,w180,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l4_2 : LevelN true n69_T 4 n69_d4_2 :=
  levelStep_fast (nl := 14) (nx := n69_x3) (hintWords 128 9 [0x14551ca458cf2345,0x305cae3aa]) n69_cfg n69_l3 n69_len3 rfl (by decide +kernel)
def n69_d4_3 : List (List Nat) := [[w51,w96,w146,w171,w180],[w96,w107,w171,w177,w195],[w5,w96,w107,w177,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l4_3 : LevelN true n69_T 4 n69_d4_3 :=
  levelStep_fast (nl := 14) (nx := n69_x3) (hintWords 128 9 [0x11d82e]) n69_cfg n69_l3 n69_len3 rfl (by decide +kernel)
def n69_d4 : List (List Nat) := ((n69_d4_0 ++ n69_d4_1) ++ (n69_d4_2 ++ n69_d4_3))
theorem n69_l4 : LevelN true n69_T 4 n69_d4 := (LevelN_append (LevelN_append n69_l4_0 n69_l4_1) (LevelN_append n69_l4_2 n69_l4_3))
def n69_x4 := toC16 n69_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_len4 : 39 = n69_d4.length := by decide +kernel
def n69_d5_0 : List (List Nat) := [[w96,w146,w163,w180,w182],[w39,w96,w146,w163,w177,w180],[w39,w96,w146,w177,w180],[w23,w39,w96,w146,w180],[w39,w96,w146,w163,w180,w195],[w24,w39,w96,w146,w163,w180],[w39,w96,w146,w163,w180,w196],[w12,w39,w96,w146,w163,w180],[w146,w163,w180,w190,w193],[w107,w146,w163,w177,w180,w190],[w107,w146,w177,w180,w190],[w23,w107,w146,w180,w190]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_0 : LevelN true n69_T 5 n69_d5_0 :=
  levelStep_fast (nl := 39) (nx := n69_x4) (hintWords 128 9 [0x20414282040810b,0x60c05ebc76e8282,0x162c50b150014a3e,0x142850a132ce9f96,0x42700a841a50a0d,0x42661d843050a95,0x5001a0c00014784,0x460f162430a00342,0x102681010e04087,0x1e8720e808e6cd05,0x4a2850cc93610a14,0x4286ca202852594,0x110040886204]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_1 : List (List Nat) := [[w107,w146,w163,w180,w190,w195],[w107,w146,w163,w180,w190,w196],[w0,w146,w163,w180,w193],[w0,w107,w146,w163,w177,w180],[w0,w107,w146,w177,w180],[w0,w23,w107,w146,w180],[w0,w107,w146,w163,w180,w195],[w0,w107,w146,w163,w180,w196],[w96,w146,w163,w177,w180,w193],[w96,w146,w177,w180,w193],[w23,w96,w146,w180,w193],[w96,w146,w163,w180,w193,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_1 : LevelN true n69_T 5 n69_d5_1 :=
  levelStep_fast (nl := 39) (nx := n69_x4) (hintWords 128 9 [0x4d9888281031a4c5,0xd1a8d1059c15107,0x4ca034a149e3500d,0x4083c7a0a28d00d,0x10b447cd468d023,0x4c87529a64c1a925,0x272d592554a60b0d,0x181f362254a59296,0xab14c27]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5_2 : List (List Nat) := [[w96,w146,w163,w180,w193,w196],[w96,w107,w163,w177,w180,w195],[w5,w96,w107,w146,w163,w180],[w91,w107,w146,w177,w180],[w66,w107,w146,w177,w180],[w51,w96,w146,w177,w180],[w96,w107,w177,w180,w195],[w96,w107,w146,w171,w177,w180],[w5,w96,w107,w146,w177,w180],[w26,w96,w107,w146,w163,w180],[w96,w107,w146,w148,w163,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_2 : LevelN true n69_T 5 n69_d5_2 :=
  levelStep_fast (nl := 39) (nx := n69_x4) (hintWords 128 9 [0x306182800a1c4c6,0x31b5c194283468d,0x3b2a6c035236983,0x329681942850a14,0xd2cb6d8308b2a03,0x48060d7af2d70196,0x40640ef31ba0cc50,0x55bacca14a326dd8,0xd28204091382fb2,0x141b7c409bc34b59,0x306101e01220b0d,4]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5 : List (List Nat) := (n69_d5_0 ++ (n69_d5_1 ++ n69_d5_2))
theorem n69_l5 : LevelN true n69_T 5 n69_d5 := (LevelN_append n69_l5_0 (LevelN_append n69_l5_1 n69_l5_2))
def n69_x5 := toC16 n69_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_len5 : 35 = n69_d5.length := by decide +kernel
def n69_d6_0 : List (List Nat) := [[w39,w96,w146,w163,w180],[w107,w146,w163,w180,w190],[w0,w107,w146,w163,w180],[w96,w146,w163,w180,w193],[w96,w107,w146,w163,w177,w180],[w96,w107,w146,w177,w180],[w23,w96,w107,w146,w180],[w96,w107,w146,w163,w180,w195],[w24,w96,w107,w146,w163,w180],[w96,w107,w146,w163,w180,w196],[w12,w96,w107,w146,w163,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l6_0 : LevelN true n69_T 6 n69_d6_0 :=
  levelStep_fast (nl := 35) (nx := n69_x5) (hintWords 128 9 [0x60c183060c00300,0xc1833a0c18306,19,0x3c764c0050000000,0x402afc9be26f4a93,0x5346cd053466095,0x1ce05846839a,0x1b33121990000000,0x733183c5,0xe6e387,0x544882850014000,0x230a151a00a15005,0x2246882a24000000,0x200e142c8441d105,0x741303cb4682549,0x2502140a40e8e687,0x190161010e04281,0x4f9c900860c04286,0x60c1d2510f412a4,0x60c183a5a41c306,0x92851da80c14306,0x60c2830a50183,0x52c0c189930c003,0x289c18186060c283,0x530620483100c188,0x30e0c483120c188,0x828f0b1450341d4,0x307546942820a14,0x829286c42836b14,0x572c0c1a81a58416,0x91020b281b3cb0d,0x5a07644081160408,0x930604890810483,0x341e244891220488,0xf082020808f4c04,0x181060404963e284,0x81020c341f40c0f,0xa002cc8cf9a88,0x58a6203050c15ad1,0x90e1c3880e20408,0x1c388100c483,0x70c183870a14380,0x9060c3880e14287,0x80e1c3877ed8387,0x4d8f01b87101c388,0x30615bd2000c185,0x7076c1831024186,0x60c189060c183,0x60c0c1850a0c180,0x3100ee030a14183,0x70e0c4c1701c183,0x3060c4830e1dc83,7]) n69_cfg n69_l5 n69_len5 rfl (by decide +kernel)
def n69_d6 : List (List Nat) := n69_d6_0
theorem n69_l6 : LevelN true n69_T 6 n69_d6 := n69_l6_0
def n69_x6 := toC16 n69_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_len6 : 11 = n69_d6.length := by decide +kernel
def n69_d7_0 : List (List Nat) := [[w96,w107,w146,w163,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l7_0 : LevelN true n69_T 7 n69_d7_0 :=
  levelStep_fast (nl := 11) (nx := n69_x6) (hintWords 128 9 [0x5002003a0c00505,0x576002800a00480,0x50c243050c2003c,0x3e10185057a18286,0x98422088802443f,0x1104c3]) n69_cfg n69_l6 n69_len6 rfl (by decide +kernel)
def n69_d7 : List (List Nat) := n69_d7_0
theorem n69_l7 : LevelN true n69_T 7 n69_d7 := n69_l7_0
def n69_x7 := toC16 n69_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_len7 : 1 = n69_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_L : LowN true n69_R n69_T 8 :=
  lowSearch n69_B n69_l7 (by decide +kernel)

def n70_T : Nat := 0x3e3e3e3e3e3e3e3e
def n70_R : List Nat := [0,1,2]
def n70_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_B : baseOK n70_T n70_R n70_E = true := by decide +kernel
def n70_Z : List SliceD := []
theorem n70_Z_ok : ∀ s ∈ n70_Z, SliceProp true n70_R n70_T s := by simp [n70_Z]
def n70_C : List (Nat × List (Nat × Nat × Nat)) := []
def n70_t : Tabs := (n70_C.map (mkCut true n70_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_tp : TabsP true n70_R n70_T n70_t :=
  mkTabsP (cutsGood n70_Z_ok (by decide +kernel)) (by decide +kernel)
def n70_PM : List Nat := [2,4,8,16,32]
def n70_QM : List Nat := [1,64,0x80]
def n70_C16 := toC16 n70_t.cuts
def n70_K16 := toC16 (n70_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_cfg : DagCfg true n70_R n70_T n70_E n70_t 0 0 7 5 3 8 0x1249 0x7fff n70_PM n70_QM n70_C16 n70_K16 := mkDagCfg n70_B n70_tp (by decide +kernel)
def n70_d1_0 : List (List Nat) := [[w107,w149]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_l1_0 : LevelN true n70_T 1 n70_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n70_cfg (LevelN_nil true n70_T 0) rfl rfl (by decide +kernel)
def n70_d1 : List (List Nat) := n70_d1_0
theorem n70_l1 : LevelN true n70_T 1 n70_d1 := n70_l1_0
def n70_x1 := toC16 n70_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_len1 : 1 = n70_d1.length := by decide +kernel
def n70_d2_0 : List (List Nat) := [[w107,w136,w146],[w20,w107,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_l2_0 : LevelN true n70_T 2 n70_d2_0 :=
  levelStep_fast (nl := 1) (nx := n70_x1) (hintWords 2 64 [1]) n70_cfg n70_l1 n70_len1 rfl (by decide +kernel)
def n70_d2 : List (List Nat) := n70_d2_0
theorem n70_l2 : LevelN true n70_T 2 n70_d2 := n70_l2_0
def n70_x2 := toC16 n70_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_len2 : 2 = n70_d2.length := by decide +kernel
def n70_d3_0 : List (List Nat) := [[w96,w107,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_l3_0 : LevelN true n70_T 3 n70_d3_0 :=
  levelStep_fast (nl := 2) (nx := n70_x2) (hintWords 4 32 [0x6c]) n70_cfg n70_l2 n70_len2 rfl (by decide +kernel)
def n70_d3 : List (List Nat) := n70_d3_0
theorem n70_l3 : LevelN true n70_T 3 n70_d3 := n70_l3_0
def n70_x3 := toC16 n70_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_len3 : 1 = n70_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_L : LowN true n70_R n70_T 4 :=
  lowSearch n70_B n70_l3 (by decide +kernel)

def n71_T : Nat := 0xefa0efa0efa0efa
def n71_R : List Nat := [0,1,2,3]
def n71_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_B : baseOK n71_T n71_R n71_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s0 : SliceProp true n71_R n71_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n71_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s1 : SliceProp true n71_R n71_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n71_B n70_B n70_L (by decide +kernel)
def n71_Z : List SliceD := [(0x3333,3,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
theorem n71_Z_ok : ∀ s ∈ n71_Z, SliceProp true n71_R n71_T s := by
  simp only [n71_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n71_s0
  · exact n71_s1
def n71_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(1,0,1)]),(1,[(2,0,1)])]
def n71_t : Tabs := (n71_C.map (mkCut true n71_Z),[],[],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_tp : TabsP true n71_R n71_T n71_t :=
  mkTabsP (cutsGood n71_Z_ok (by decide +kernel)) (by decide +kernel)
def n71_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800]
def n71_QM : List Nat := [1,4,0x100,0x1000,0x2000,0x4000,0x8000]
def n71_C16 := toC16 n71_t.cuts
def n71_K16 := toC16 (n71_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_cfg : DagCfg true n71_R n71_T n71_E n71_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n71_PM n71_QM n71_C16 n71_K16 := mkDagCfg n71_B n71_tp (by decide +kernel)
def n71_d4_0 : List (List Nat) := [[w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l4_0 : LevelN true n71_T 4 n71_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x14e4]) n71_cfg (LevelN_nil true n71_T 3) rfl rfl (by decide +kernel)
def n71_d4 : List (List Nat) := n71_d4_0
theorem n71_l4 : LevelN true n71_T 4 n71_d4 := n71_l4_0
def n71_x4 := toC16 n71_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_len4 : 1 = n71_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_L : LowN true n71_R n71_T 5 :=
  lowSearch n71_B n71_l4 (by decide +kernel)

def n73_T : Nat := 0x1bf01bf01bf01bf0
def n73_R : List Nat := [0,1,2,3]
def n73_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_B : baseOK n73_T n73_R n73_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s0 : SliceProp true n73_R n73_T (0x5555,3,[2,3,1],false) :=
  mkSlice (w := 0) n73_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s1 : SliceProp true n73_R n73_T (0x3333,4,[2,3,0],false) :=
  mkSlice (w := 0) n73_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s2 : SliceProp true n73_R n73_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n73_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s3 : SliceProp true n73_R n73_T (0xff00,3,[2,1,0],true) :=
  mkSlice (w := 8) n73_B n22_B n22_L (by decide +kernel)
def n73_Z : List SliceD := [(0x5555,3,[2,3,1],false),(0x3333,4,[2,3,0],false),(0xcccc,4,[0,2,3],false),(0xff00,3,[2,1,0],true)]
theorem n73_Z_ok : ∀ s ∈ n73_Z, SliceProp true n73_R n73_T s := by
  simp only [n73_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n73_s0
  · exact n73_s1
  · exact n73_s2
  · exact n73_s3
def n73_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[]),(2,[]),(2,[(1,0,1)]),(1,[(2,0,2)]),(2,[(3,0,2),(1,1,3)]),(1,[(2,1,2),(2,0,3)]),(2,[(3,0,2)]),(1,[(2,1,2)])]
def n73_t : Tabs := (n73_C.map (mkCut true n73_Z),[],[[]],[4,5,6,7,8,9,11,12],[0,1,2,3,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_tp : TabsP true n73_R n73_T n73_t :=
  mkTabsP (cutsGood n73_Z_ok (by decide +kernel)) (by decide +kernel)
def n73_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x800,0x1000]
def n73_QM : List Nat := [1,2,4,8,0x400,0x2000,0x4000,0x8000]
def n73_C16 := toC16 n73_t.cuts
def n73_K16 := toC16 (n73_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_cfg : DagCfg true n73_R n73_T n73_E n73_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n73_PM n73_QM n73_C16 n73_K16 := mkDagCfg n73_B n73_tp (by decide +kernel)
def n73_d3_0 : List (List Nat) := [[w96,w107,w150,w163],[w86,w96,w107,w163],[w65,w107,w150,w163],[w65,w86,w107,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l3_0 : LevelN true n73_T 3 n73_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0xfbe]) n73_cfg (LevelN_nil true n73_T 2) rfl rfl (by decide +kernel)
def n73_d3 : List (List Nat) := n73_d3_0
theorem n73_l3 : LevelN true n73_T 3 n73_d3 := n73_l3_0
def n73_x3 := toC16 n73_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len3 : 4 = n73_d3.length := by decide +kernel
def n73_d4_0 : List (List Nat) := [[w96,w107,w146,w154,w163],[w60,w96,w107,w146,w163],[w90,w107,w146,w163],[w65,w96,w107,w146,w163],[w65,w107,w146,w163],[w96,w107,w140,w146,w163],[w23,w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_0 : LevelN true n73_T 4 n73_d4_0 :=
  levelStep_fast (nl := 4) (nx := n73_x3) (hintWords 16 16 [0x9098ba3211100054,0x1100dc8]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4 : List (List Nat) := n73_d4_0
theorem n73_l4 : LevelN true n73_T 4 n73_d4 := n73_l4_0
def n73_x4 := toC16 n73_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len4 : 7 = n73_d4.length := by decide +kernel
def n73_d5_0 : List (List Nat) := [[w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_0 : LevelN true n73_T 5 n73_d5_0 :=
  levelStep_fast (nl := 7) (nx := n73_x4) (hintWords 32 12 [0x601605004200c40,0x84421084273401,0x2010bc62]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5 : List (List Nat) := n73_d5_0
theorem n73_l5 : LevelN true n73_T 5 n73_d5 := n73_l5_0
def n73_x5 := toC16 n73_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len5 : 1 = n73_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_L : LowN true n73_R n73_T 6 :=
  lowSearch n73_B n73_l5 (by decide +kernel)

def n78_T : Nat := 0x28a028a028a028a
def n78_R : List Nat := [0,1,2,3]
def n78_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_B : baseOK n78_T n78_R n78_E = true := by decide +kernel
def n78_Z : List SliceD := []
theorem n78_Z_ok : ∀ s ∈ n78_Z, SliceProp true n78_R n78_T s := by simp [n78_Z]
def n78_C : List (Nat × List (Nat × Nat × Nat)) := []
def n78_t : Tabs := (n78_C.map (mkCut true n78_Z),[],[],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_tp : TabsP true n78_R n78_T n78_t :=
  mkTabsP (cutsGood n78_Z_ok (by decide +kernel)) (by decide +kernel)
def n78_PM : List Nat := [2,8,0x80,0x200]
def n78_QM : List Nat := [1,4,16,32,64,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n78_C16 := toC16 n78_t.cuts
def n78_K16 := toC16 (n78_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_cfg : DagCfg true n78_R n78_T n78_E n78_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n78_PM n78_QM n78_C16 n78_K16 := mkDagCfg n78_B n78_tp (by decide +kernel)
def n78_d3_0 : List (List Nat) := [[w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l3_0 : LevelN true n78_T 3 n78_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n78_cfg (LevelN_nil true n78_T 2) rfl rfl (by decide +kernel)
def n78_d3 : List (List Nat) := n78_d3_0
theorem n78_l3 : LevelN true n78_T 3 n78_d3 := n78_l3_0
def n78_x3 := toC16 n78_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_len3 : 1 = n78_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_L : LowN true n78_R n78_T 4 :=
  lowSearch n78_B n78_l3 (by decide +kernel)

def n79_T : Nat := 0x3aa03aa03aa03aa
def n79_R : List Nat := [0,1,2,3]
def n79_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_B : baseOK n79_T n79_R n79_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_s0 : SliceProp true n79_R n79_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n79_B n4_B n4_L (by decide +kernel)
def n79_Z : List SliceD := [(0x3333,3,[0,3,2],false)]
theorem n79_Z_ok : ∀ s ∈ n79_Z, SliceProp true n79_R n79_T s := by
  simp only [n79_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n79_s0
def n79_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n79_t : Tabs := (n79_C.map (mkCut true n79_Z),[],[],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_tp : TabsP true n79_R n79_T n79_t :=
  mkTabsP (cutsGood n79_Z_ok (by decide +kernel)) (by decide +kernel)
def n79_PM : List Nat := [2,8,32,0x80,0x100,0x200]
def n79_QM : List Nat := [1,4,16,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n79_C16 := toC16 n79_t.cuts
def n79_K16 := toC16 (n79_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_cfg : DagCfg true n79_R n79_T n79_E n79_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n79_PM n79_QM n79_C16 n79_K16 := mkDagCfg n79_B n79_tp (by decide +kernel)
def n79_d3_0 : List (List Nat) := [[w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_l3_0 : LevelN true n79_T 3 n79_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n79_cfg (LevelN_nil true n79_T 2) rfl rfl (by decide +kernel)
def n79_d3 : List (List Nat) := n79_d3_0
theorem n79_l3 : LevelN true n79_T 3 n79_d3 := n79_l3_0
def n79_x3 := toC16 n79_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_len3 : 1 = n79_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_L : LowN true n79_R n79_T 4 :=
  lowSearch n79_B n79_l3 (by decide +kernel)

def n80_T : Nat := 0x257cccc0257cccc
def n80_R : List Nat := [0,1,2,3,4]
def n80_E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,17,21),(3,16,24),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_B : baseOK n80_T n80_R n80_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s0 : SliceProp true n80_R n80_T (0x5050505,3,[1,4,3],false) :=
  mkSlice (w := 0) n80_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s1 : SliceProp true n80_R n80_T (0xaa00aa,4,[1,2,4],false) :=
  mkSlice (w := 1) n80_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s2 : SliceProp true n80_R n80_T (0x33333333,4,[4,0,3,2],false) :=
  mkSlice (w := 0) n80_B n78_B n78_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s3 : SliceProp true n80_R n80_T (0xf0f0f0f,6,[0,3,1,4],false) :=
  mkSlice (w := 0) n80_B n73_B n73_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s4 : SliceProp true n80_R n80_T (0xf0f0f0f0,4,[1,0,3,4],false) :=
  mkSlice (w := 4) n80_B n79_B n79_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s5 : SliceProp true n80_R n80_T (0xff00ff,5,[1,2,4,0],false) :=
  mkSlice (w := 0) n80_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s6 : SliceProp true n80_R n80_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n80_B n67_B n67_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s7 : SliceProp true n80_R n80_T (0xffff0000,4,[3,0,1,2],true) :=
  mkSlice (w := 16) n80_B n23_B n23_L (by decide +kernel)
def n80_Z : List SliceD := [(0x5050505,3,[1,4,3],false),(0xaa00aa,4,[1,2,4],false),(0x33333333,4,[4,0,3,2],false),(0xf0f0f0f,6,[0,3,1,4],false),(0xf0f0f0f0,4,[1,0,3,4],false),(0xff00ff,5,[1,2,4,0],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff0000,4,[3,0,1,2],true)]
theorem n80_Z_ok : ∀ s ∈ n80_Z, SliceProp true n80_R n80_T s := by
  simp only [n80_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n80_s0
  · exact n80_s1
  · exact n80_s2
  · exact n80_s3
  · exact n80_s4
  · exact n80_s5
  · exact n80_s6
  · exact n80_s7
def n80_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(4,[]),(7,[]),(2,[]),(1,[]),(5,[]),(6,[]),(3,[(0,0,3)]),(3,[]),(3,[(3,2,3)])]
def n80_t : Tabs := (n80_C.map (mkCut true n80_Z),[],[],[2,3,6,7,10,11,14,15,16,17,18,20,22,25],[0,1,4,5,8,9,12,13,19,21,23,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_tp : TabsP true n80_R n80_T n80_t :=
  mkTabsP (cutsGood n80_Z_ok (by decide +kernel)) (by decide +kernel)
def n80_PM : List Nat := [4,8,64,0x80,0x400,0x800,0x4000,0x8000,0x10000,0x20000,0x40000,0x100000,0x400000,0x2000000]
def n80_QM : List Nat := [1,2,16,32,0x100,0x200,0x1000,0x2000,0x80000,0x200000,0x800000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n80_C16 := toC16 n80_t.cuts
def n80_K16 := toC16 (n80_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_cfg : DagCfg true n80_R n80_T n80_E n80_t 10 10 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n80_PM n80_QM n80_C16 n80_K16 := mkDagCfg n80_B n80_tp (by decide +kernel)
def n80_d6_0 : List (List Nat) := [[w96,w107,w146,w163,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l6_0 : LevelN true n80_T 6 n80_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x5506500411403043,0x5353803813442270,0x5581218010109323,0x6522]) n80_cfg (LevelN_nil true n80_T 5) rfl rfl (by decide +kernel)
def n80_d6 : List (List Nat) := n80_d6_0
theorem n80_l6 : LevelN true n80_T 6 n80_d6 := n80_l6_0
def n80_x6 := toC16 n80_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_len6 : 1 = n80_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_L : LowN true n80_R n80_T 7 :=
  lowSearch n80_B n80_l6 (by decide +kernel)

def n81_T : Nat := 0x666066606660666
def n81_R : List Nat := [0,1,2,3]
def n81_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_B : baseOK n81_T n81_R n81_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_s0 : SliceProp true n81_R n81_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n81_B n42_B n42_L (by decide +kernel)
def n81_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n81_Z_ok : ∀ s ∈ n81_Z, SliceProp true n81_R n81_T s := by
  simp only [n81_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n81_s0
def n81_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n81_t : Tabs := (n81_C.map (mkCut true n81_Z),[],[],[1,2,5,6,9,10],[0,3,4,7,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_tp : TabsP true n81_R n81_T n81_t :=
  mkTabsP (cutsGood n81_Z_ok (by decide +kernel)) (by decide +kernel)
def n81_PM : List Nat := [2,4,32,64,0x200,0x400]
def n81_QM : List Nat := [1,8,16,0x80,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n81_C16 := toC16 n81_t.cuts
def n81_K16 := toC16 (n81_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_cfg : DagCfg true n81_R n81_T n81_E n81_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n81_PM n81_QM n81_C16 n81_K16 := mkDagCfg n81_B n81_tp (by decide +kernel)
def n81_d4_0 : List (List Nat) := [[w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_l4_0 : LevelN true n81_T 4 n81_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n81_cfg (LevelN_nil true n81_T 3) rfl rfl (by decide +kernel)
def n81_d4 : List (List Nat) := n81_d4_0
theorem n81_l4 : LevelN true n81_T 4 n81_d4 := n81_l4_0
def n81_x4 := toC16 n81_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_len4 : 1 = n81_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_L : LowN true n81_R n81_T 5 :=
  lowSearch n81_B n81_l4 (by decide +kernel)

def n82_T : Nat := 0x676067606760676
def n82_R : List Nat := [0,1,2,3]
def n82_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_B : baseOK n82_T n82_R n82_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_s0 : SliceProp true n82_R n82_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n82_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_s1 : SliceProp true n82_R n82_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n82_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_s2 : SliceProp true n82_R n82_T (0xff,4,[2,0,1],false) :=
  mkSlice (w := 0) n82_B n70_B n70_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_s3 : SliceProp true n82_R n82_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n82_B n42_B n42_L (by decide +kernel)
def n82_Z : List SliceD := [(0x5555,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xff,4,[2,0,1],false),(0xff00,4,[0,1,2],false)]
theorem n82_Z_ok : ∀ s ∈ n82_Z, SliceProp true n82_R n82_T s := by
  simp only [n82_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n82_s0
  · exact n82_s1
  · exact n82_s2
  · exact n82_s3
def n82_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(1,[]),(2,[(1,0,1)]),(2,[]),(2,[(2,0,1),(1,2,3)]),(2,[(2,0,2)])]
def n82_t : Tabs := (n82_C.map (mkCut true n82_Z),[],[[],[0]],[1,2,4,5,6,9,10],[0,3,7,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_tp : TabsP true n82_R n82_T n82_t :=
  mkTabsP (cutsGood n82_Z_ok (by decide +kernel)) (by decide +kernel)
def n82_PM : List Nat := [2,4,16,32,64,0x200,0x400]
def n82_QM : List Nat := [1,8,0x80,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n82_C16 := toC16 n82_t.cuts
def n82_K16 := toC16 (n82_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_cfg : DagCfg true n82_R n82_T n82_E n82_t 7 7 511 7 9 512 0x40201008040201 0x7fffffffffffffff n82_PM n82_QM n82_C16 n82_K16 := mkDagCfg n82_B n82_tp (by decide +kernel)
def n82_d3_0 : List (List Nat) := [[w96,w116,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_l3_0 : LevelN true n82_T 3 n82_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [5]) n82_cfg (LevelN_nil true n82_T 2) rfl rfl (by decide +kernel)
def n82_d3 : List (List Nat) := n82_d3_0
theorem n82_l3 : LevelN true n82_T 3 n82_d3 := n82_l3_0
def n82_x3 := toC16 n82_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_len3 : 1 = n82_d3.length := by decide +kernel
def n82_d4_0 : List (List Nat) := [[w96,w107,w136,w146,w163],[w96,w107,w146,w154,w163],[w45,w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_l4_0 : LevelN true n82_T 4 n82_d4_0 :=
  levelStep_fast (nl := 1) (nx := n82_x3) (hintWords 16 16 [0x6180431]) n82_cfg n82_l3 n82_len3 rfl (by decide +kernel)
def n82_d4 : List (List Nat) := n82_d4_0
theorem n82_l4 : LevelN true n82_T 4 n82_d4 := n82_l4_0
def n82_x4 := toC16 n82_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_len4 : 3 = n82_d4.length := by decide +kernel
def n82_d5_0 : List (List Nat) := [[w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_l5_0 : LevelN true n82_T 5 n82_d5_0 :=
  levelStep_fast (nl := 3) (nx := n82_x4) (hintWords 16 16 [0x92b20101c1812171,0x400202]) n82_cfg n82_l4 n82_len4 rfl (by decide +kernel)
def n82_d5 : List (List Nat) := n82_d5_0
theorem n82_l5 : LevelN true n82_T 5 n82_d5 := n82_l5_0
def n82_x5 := toC16 n82_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_len5 : 1 = n82_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_L : LowN true n82_R n82_T 6 :=
  lowSearch n82_B n82_l5 (by decide +kernel)

def n83_T : Nat := 0x3e003e003e003e
def n83_R : List Nat := [0,1,2,3]
def n83_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_B : baseOK n83_T n83_R n83_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_s0 : SliceProp true n83_R n83_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n83_B n42_B n42_L (by decide +kernel)
def n83_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n83_Z_ok : ∀ s ∈ n83_Z, SliceProp true n83_R n83_T s := by
  simp only [n83_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n83_s0
def n83_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n83_t : Tabs := (n83_C.map (mkCut true n83_Z),[],[],[1,2,3,4,5],[0,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_tp : TabsP true n83_R n83_T n83_t :=
  mkTabsP (cutsGood n83_Z_ok (by decide +kernel)) (by decide +kernel)
def n83_PM : List Nat := [2,4,8,16,32]
def n83_QM : List Nat := [1,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n83_C16 := toC16 n83_t.cuts
def n83_K16 := toC16 (n83_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_cfg : DagCfg true n83_R n83_T n83_E n83_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n83_PM n83_QM n83_C16 n83_K16 := mkDagCfg n83_B n83_tp (by decide +kernel)
def n83_d4_0 : List (List Nat) := [[w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_l4_0 : LevelN true n83_T 4 n83_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n83_cfg (LevelN_nil true n83_T 3) rfl rfl (by decide +kernel)
def n83_d4 : List (List Nat) := n83_d4_0
theorem n83_l4 : LevelN true n83_T 4 n83_d4 := n83_l4_0
def n83_x4 := toC16 n83_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_len4 : 1 = n83_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_L : LowN true n83_R n83_T 5 :=
  lowSearch n83_B n83_l4 (by decide +kernel)

def n84_T : Nat := 0xff80ff80ff80ff8
def n84_R : List Nat := [0,1,2,3]
def n84_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_B : baseOK n84_T n84_R n84_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s0 : SliceProp true n84_R n84_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n84_B n70_B n70_L (by decide +kernel)
def n84_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n84_Z_ok : ∀ s ∈ n84_Z, SliceProp true n84_R n84_T s := by
  simp only [n84_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n84_s0
def n84_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n84_t : Tabs := (n84_C.map (mkCut true n84_Z),[],[],[3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_tp : TabsP true n84_R n84_T n84_t :=
  mkTabsP (cutsGood n84_Z_ok (by decide +kernel)) (by decide +kernel)
def n84_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x400,0x800]
def n84_QM : List Nat := [1,2,4,0x1000,0x2000,0x4000,0x8000]
def n84_C16 := toC16 n84_t.cuts
def n84_K16 := toC16 (n84_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_cfg : DagCfg true n84_R n84_T n84_E n84_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n84_PM n84_QM n84_C16 n84_K16 := mkDagCfg n84_B n84_tp (by decide +kernel)
def n84_d4_0 : List (List Nat) := [[w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l4_0 : LevelN true n84_T 4 n84_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n84_cfg (LevelN_nil true n84_T 3) rfl rfl (by decide +kernel)
def n84_d4 : List (List Nat) := n84_d4_0
theorem n84_l4 : LevelN true n84_T 4 n84_d4 := n84_l4_0
def n84_x4 := toC16 n84_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_len4 : 1 = n84_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_L : LowN true n84_R n84_T 5 :=
  lowSearch n84_B n84_l4 (by decide +kernel)

def n85_T : Nat := 0x3c3e3c003c3e3c
def n85_R : List Nat := [0,1,2,3,4]
def n85_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,9,25)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_B : baseOK n85_T n85_R n85_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_s0 : SliceProp true n85_R n85_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n85_B n81_B n81_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_s1 : SliceProp true n85_R n85_T (0xaaaaaaaa,6,[1,2,3,4],false) :=
  mkSlice (w := 1) n85_B n82_B n82_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_s2 : SliceProp true n85_R n85_T (0x33333333,4,[2,0,3,4],false) :=
  mkSlice (w := 0) n85_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_s3 : SliceProp true n85_R n85_T (0xf0f0f0f,4,[1,0,3,4],false) :=
  mkSlice (w := 0) n85_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_s4 : SliceProp true n85_R n85_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n85_B n83_B n83_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_s5 : SliceProp true n85_R n85_T (0xffff,5,[0,3,1,2],false) :=
  mkSlice (w := 0) n85_B n84_B n84_L (by decide +kernel)
def n85_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,6,[1,2,3,4],false),(0x33333333,4,[2,0,3,4],false),(0xf0f0f0f,4,[1,0,3,4],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff,5,[0,3,1,2],false)]
theorem n85_Z_ok : ∀ s ∈ n85_Z, SliceProp true n85_R n85_T s := by
  simp only [n85_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n85_s0
  · exact n85_s1
  · exact n85_s2
  · exact n85_s3
  · exact n85_s4
  · exact n85_s5
def n85_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(2,[]),(0,[]),(1,[]),(3,[]),(5,[]),(1,[(1,0,1)])]
def n85_t : Tabs := (n85_C.map (mkCut true n85_Z),[],[],[2,3,4,5,9,10,11,12,13,18,19,20,21],[0,1,6,7,8,14,15,16,17,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_tp : TabsP true n85_R n85_T n85_t :=
  mkTabsP (cutsGood n85_Z_ok (by decide +kernel)) (by decide +kernel)
def n85_PM : List Nat := [4,8,16,32,0x200,0x400,0x800,0x1000,0x2000,0x40000,0x80000,0x100000,0x200000]
def n85_QM : List Nat := [1,2,64,0x80,0x100,0x4000,0x8000,0x10000,0x20000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n85_C16 := toC16 n85_t.cuts
def n85_K16 := toC16 (n85_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_cfg : DagCfg true n85_R n85_T n85_E n85_t 7 7 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n85_PM n85_QM n85_C16 n85_K16 := mkDagCfg n85_B n85_tp (by decide +kernel)
def n85_d6_0 : List (List Nat) := [[w96,w107,w146,w163,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_l6_0 : LevelN true n85_T 6 n85_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x548000089350a4d1,0x580014d20010e292,44]) n85_cfg (LevelN_nil true n85_T 5) rfl rfl (by decide +kernel)
def n85_d6 : List (List Nat) := n85_d6_0
theorem n85_l6 : LevelN true n85_T 6 n85_d6 := n85_l6_0
def n85_x6 := toC16 n85_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_len6 : 1 = n85_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_L : LowN true n85_R n85_T 7 :=
  lowSearch n85_B n85_l6 (by decide +kernel)

def n93_T : Nat := 0x7a007a007a007a0
def n93_R : List Nat := [0,1,2,3]
def n93_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_B : baseOK n93_T n93_R n93_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s0 : SliceProp true n93_R n93_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n93_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s1 : SliceProp true n93_R n93_T (0xcccc,5,[0,2,3],false) :=
  mkSlice (w := 2) n93_B n28_B n28_L (by decide +kernel)
def n93_Z : List SliceD := [(0xaaaa,4,[2,1,3],false),(0xcccc,5,[0,2,3],false)]
theorem n93_Z_ok : ∀ s ∈ n93_Z, SliceProp true n93_R n93_T s := by
  simp only [n93_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n93_s0
  · exact n93_s1
def n93_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(0,1,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(1,[(3,1,2)])]
def n93_t : Tabs := (n93_C.map (mkCut true n93_Z),[],[],[5,7,8,9,10],[0,1,2,3,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_tp : TabsP true n93_R n93_T n93_t :=
  mkTabsP (cutsGood n93_Z_ok (by decide +kernel)) (by decide +kernel)
def n93_PM : List Nat := [32,0x80,0x100,0x200,0x400]
def n93_QM : List Nat := [1,2,4,8,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n93_C16 := toC16 n93_t.cuts
def n93_K16 := toC16 (n93_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_cfg : DagCfg true n93_R n93_T n93_E n93_t 6 6 2047 5 11 2048 0x100200400801 0x7fffffffffffff n93_PM n93_QM n93_C16 n93_K16 := mkDagCfg n93_B n93_tp (by decide +kernel)
def n93_d5_0 : List (List Nat) := [[w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l5_0 : LevelN true n93_T 5 n93_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x1249240000000000,0x58d1249]) n93_cfg (LevelN_nil true n93_T 4) rfl rfl (by decide +kernel)
def n93_d5 : List (List Nat) := n93_d5_0
theorem n93_l5 : LevelN true n93_T 5 n93_d5 := n93_l5_0
def n93_x5 := toC16 n93_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_len5 : 1 = n93_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_L : LowN true n93_R n93_T 6 :=
  lowSearch n93_B n93_l5 (by decide +kernel)

def n94_T : Nat := 0x25e025e025e025e
def n94_R : List Nat := [0,1,2,3]
def n94_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_B : baseOK n94_T n94_R n94_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s0 : SliceProp true n94_R n94_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n94_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s1 : SliceProp true n94_R n94_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n94_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s2 : SliceProp true n94_R n94_T (0xff,4,[1,0,2],false) :=
  mkSlice (w := 0) n94_B n70_B n70_L (by decide +kernel)
def n94_Z : List SliceD := [(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false),(0xff,4,[1,0,2],false)]
theorem n94_Z_ok : ∀ s ∈ n94_Z, SliceProp true n94_R n94_T s := by
  simp only [n94_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n94_s0
  · exact n94_s1
  · exact n94_s2
def n94_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(2,[(1,0,2)])]
def n94_t : Tabs := (n94_C.map (mkCut true n94_Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_tp : TabsP true n94_R n94_T n94_t :=
  mkTabsP (cutsGood n94_Z_ok (by decide +kernel)) (by decide +kernel)
def n94_PM : List Nat := [2,4,8,16,64,0x200]
def n94_QM : List Nat := [1,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n94_C16 := toC16 n94_t.cuts
def n94_K16 := toC16 (n94_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_cfg : DagCfg true n94_R n94_T n94_E n94_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n94_PM n94_QM n94_C16 n94_K16 := mkDagCfg n94_B n94_tp (by decide +kernel)
def n94_d3_0 : List (List Nat) := [[w20,w96,w160,w163],[w11,w96,w146,w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l3_0 : LevelN true n94_T 3 n94_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n94_cfg (LevelN_nil true n94_T 2) rfl rfl (by decide +kernel)
def n94_d3 : List (List Nat) := n94_d3_0
theorem n94_l3 : LevelN true n94_T 3 n94_d3 := n94_l3_0
def n94_x3 := toC16 n94_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_len3 : 2 = n94_d3.length := by decide +kernel
def n94_d4_0 : List (List Nat) := [[w96,w107,w146,w154,w163],[w20,w96,w107,w146,w163],[w96,w146,w160,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l4_0 : LevelN true n94_T 4 n94_d4_0 :=
  levelStep_fast (nl := 2) (nx := n94_x3) (hintWords 8 21 [0x5619104]) n94_cfg n94_l3 n94_len3 rfl (by decide +kernel)
def n94_d4 : List (List Nat) := n94_d4_0
theorem n94_l4 : LevelN true n94_T 4 n94_d4 := n94_l4_0
def n94_x4 := toC16 n94_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_len4 : 3 = n94_d4.length := by decide +kernel
def n94_d5_0 : List (List Nat) := [[w96,w107,w146,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l5_0 : LevelN true n94_T 5 n94_d5_0 :=
  levelStep_fast (nl := 3) (nx := n94_x4) (hintWords 8 21 [0x2481388492160249,0x2082]) n94_cfg n94_l4 n94_len4 rfl (by decide +kernel)
def n94_d5 : List (List Nat) := n94_d5_0
theorem n94_l5 : LevelN true n94_T 5 n94_d5 := n94_l5_0
def n94_x5 := toC16 n94_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_len5 : 1 = n94_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_L : LowN true n94_R n94_T 6 :=
  lowSearch n94_B n94_l5 (by decide +kernel)

def n95_T : Nat := 0x3f6e2a003f6e2a
def n95_R : List Nat := [0,1,2,3,4]
def n95_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,2,10),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_B : baseOK n95_T n95_R n95_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_s0 : SliceProp true n95_R n95_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n95_B n93_B n93_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_s1 : SliceProp true n95_R n95_T (0xcccccccc,6,[3,0,4,2],false) :=
  mkSlice (w := 2) n95_B n94_B n94_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_s2 : SliceProp true n95_R n95_T (0xf0f0f0f,5,[0,1,4,3],false) :=
  mkSlice (w := 0) n95_B n71_B n71_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_s3 : SliceProp true n95_R n95_T (0xf0f0f0f0,7,[3,0,4,1],false) :=
  mkSlice (w := 4) n95_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_s4 : SliceProp true n95_R n95_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n95_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_s5 : SliceProp true n95_R n95_T (0xffff,5,[3,0,1,2],false) :=
  mkSlice (w := 0) n95_B n14_B n14_L (by decide +kernel)
def n95_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0xcccccccc,6,[3,0,4,2],false),(0xf0f0f0f,5,[0,1,4,3],false),(0xf0f0f0f0,7,[3,0,4,1],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff,5,[3,0,1,2],false)]
theorem n95_Z_ok : ∀ s ∈ n95_Z, SliceProp true n95_R n95_T s := by
  simp only [n95_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n95_s0
  · exact n95_s1
  · exact n95_s2
  · exact n95_s3
  · exact n95_s4
  · exact n95_s5
def n95_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(4,[]),(5,[]),(3,[(1,1,2)]),(2,[]),(1,[]),(3,[]),(3,[(2,0,2)])]
def n95_t : Tabs := (n95_C.map (mkCut true n95_Z),[],[],[1,3,5,9,10,11,13,14,16,17,18,19,20,21],[0,2,4,6,7,8,12,15,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_tp : TabsP true n95_R n95_T n95_t :=
  mkTabsP (cutsGood n95_Z_ok (by decide +kernel)) (by decide +kernel)
def n95_PM : List Nat := [2,8,32,0x200,0x400,0x800,0x2000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000]
def n95_QM : List Nat := [1,4,16,64,0x80,0x100,0x1000,0x8000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n95_C16 := toC16 n95_t.cuts
def n95_K16 := toC16 (n95_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_cfg : DagCfg true n95_R n95_T n95_E n95_t 8 8 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n95_PM n95_QM n95_C16 n95_K16 := mkDagCfg n95_B n95_tp (by decide +kernel)
def n95_d7_0 : List (List Nat) := [[w96,w107,w146,w163,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_l7_0 : LevelN true n95_T 7 n95_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x5b100c2048000000,0x14a65898ad549b2d,15]) n95_cfg (LevelN_nil true n95_T 6) rfl rfl (by decide +kernel)
def n95_d7 : List (List Nat) := n95_d7_0
theorem n95_l7 : LevelN true n95_T 7 n95_d7 := n95_l7_0
def n95_x7 := toC16 n95_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_len7 : 1 = n95_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_L : LowN true n95_R n95_T 8 :=
  lowSearch n95_B n95_l7 (by decide +kernel)

def n109_T : Nat := 0x105f206e4e4e6e6e
def n109_R : List Nat := [0,1,2,3,4,5]
def n109_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,33,41),(4,5,21),(5,9,41)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_B : baseOK n109_T n109_R n109_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s0 : SliceProp true n109_R n109_T (0xaaaaaaaaaaaaaaaa,5,[2,3,5,1,4],true) :=
  mkSlice (w := 1) n109_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s1 : SliceProp true n109_R n109_T (0x3333333333333333,8,[5,3,2,0,4],false) :=
  mkSlice (w := 0) n109_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s2 : SliceProp true n109_R n109_T (0xff00ff00ff00ff,7,[5,1,4,0,2],false) :=
  mkSlice (w := 0) n109_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s3 : SliceProp true n109_R n109_T (0xffff0000ffff0000,8,[1,5,3,2,0],false) :=
  mkSlice (w := 16) n109_B n58_B n58_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s4 : SliceProp true n109_R n109_T (0xff00ff,5,[1,4,0,2],false) :=
  mkSlice (w := 0) n109_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s5 : SliceProp true n109_R n109_T (0xffffffff00000000,8,[2,4,0,1,3],false) :=
  mkSlice (w := 32) n109_B n59_B n59_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s6 : SliceProp true n109_R n109_T (0x2222222222222222,4,[4,3,5,2],true) :=
  mkSlice (w := 1) n109_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s7 : SliceProp true n109_R n109_T (0xa5a5a5a5a5a5a5a5,8,[5,3,1,4,0],false) :=
  mkEqSlice (src := 0) (dst := 2) n109_B n69_B n69_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s8 : SliceProp true n109_R n109_T (0x505050505050505,4,[1,4,5,3],false) :=
  mkSlice (w := 0) n109_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s9 : SliceProp true n109_R n109_T (0x5050505050505050,5,[4,1,5,3],false) :=
  mkSlice (w := 4) n109_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s10 : SliceProp true n109_R n109_T (0x5500550055005500,5,[2,4,1,5],false) :=
  mkSlice (w := 8) n109_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s11 : SliceProp true n109_R n109_T (0xaa00aa00aa00aa00,4,[5,2,1,4],true) :=
  mkSlice (w := 9) n109_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s12 : SliceProp true n109_R n109_T (0xaaaa0000aaaa,4,[1,3,5,2],true) :=
  mkSlice (w := 1) n109_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s13 : SliceProp true n109_R n109_T (0x5555000055550000,5,[2,1,5,3],false) :=
  mkSlice (w := 16) n109_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s14 : SliceProp true n109_R n109_T (0xaaaaaaaa55555555,7,[2,1,4,3,0],false) :=
  mkEqSlice (src := 0) (dst := 5) n109_B n80_B n80_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s15 : SliceProp true n109_R n109_T (0x5555555500000000,4,[4,2,1,3],false) :=
  mkSlice (w := 32) n109_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s16 : SliceProp true n109_R n109_T (0xaaaaaaaa00000000,4,[3,2,1,4],true) :=
  mkSlice (w := 33) n109_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s17 : SliceProp true n109_R n109_T (0xc3c3c3c3c3c3c3c3,7,[4,0,1,5,3],false) :=
  mkEqSlice (src := 1) (dst := 2) n109_B n85_B n85_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s18 : SliceProp true n109_R n109_T (0x303030303030303,4,[0,4,5,3],false) :=
  mkSlice (w := 0) n109_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s19 : SliceProp true n109_R n109_T (0x30003000300030,4,[5,0,4],false) :=
  mkSlice (w := 4) n109_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s20 : SliceProp true n109_R n109_T (0x33003300330033,5,[5,0,4,2],false) :=
  mkSlice (w := 0) n109_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s21 : SliceProp true n109_R n109_T (0x3300330033003300,7,[2,5,0,4],false) :=
  mkSlice (w := 8) n109_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s22 : SliceProp true n109_R n109_T (0x3333000033330000,6,[5,3,2,0],false) :=
  mkSlice (w := 16) n109_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s23 : SliceProp true n109_R n109_T (0x3333333300000000,6,[2,3,0,4],false) :=
  mkSlice (w := 32) n109_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s24 : SliceProp true n109_R n109_T (0xf000f000f000f0,6,[5,1,4,0],false) :=
  mkSlice (w := 4) n109_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s25 : SliceProp true n109_R n109_T (0xf000f000f000f000,7,[4,5,0,1],false) :=
  mkSlice (w := 12) n109_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s26 : SliceProp true n109_R n109_T (0xf0f00f0ff0f00f0f,8,[1,5,3,2,0],false) :=
  mkEqSlice (src := 2) (dst := 4) n109_B n95_B n95_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s27 : SliceProp true n109_R n109_T (0xf0f00000f0f0,5,[3,5,0,1],false) :=
  mkSlice (w := 4) n109_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s28 : SliceProp true n109_R n109_T (0xf0f00000f0f0000,4,[0,1,5,3],false) :=
  mkSlice (w := 16) n109_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s29 : SliceProp true n109_R n109_T (0xf0f00000f0f00000,5,[1,5,3,0],false) :=
  mkSlice (w := 20) n109_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s30 : SliceProp true n109_R n109_T (0xf000f0,4,[1,4,0],false) :=
  mkSlice (w := 4) n109_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s31 : SliceProp true n109_R n109_T (0xf0f0f0f000000000,6,[4,3,0,1],false) :=
  mkSlice (w := 36) n109_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s32 : SliceProp true n109_R n109_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n109_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s33 : SliceProp true n109_R n109_T (0xff000000ff00,6,[0,2,5,1],false) :=
  mkSlice (w := 8) n109_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s34 : SliceProp true n109_R n109_T (0xff000000ff0000,4,[1,5,0,2],false) :=
  mkSlice (w := 16) n109_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s35 : SliceProp true n109_R n109_T (0xff000000ff000000,7,[2,1,0,5],false) :=
  mkSlice (w := 24) n109_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s36 : SliceProp true n109_R n109_T (0xff00ff00,5,[1,4,0,2],false) :=
  mkSlice (w := 8) n109_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s37 : SliceProp true n109_R n109_T (0xff00ff00000000,5,[1,4,0,2],false) :=
  mkSlice (w := 32) n109_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s38 : SliceProp true n109_R n109_T (0xff00ff0000000000,5,[2,0,4,1],false) :=
  mkSlice (w := 40) n109_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s39 : SliceProp true n109_R n109_T (0xff0000,3,[1,0,2],false) :=
  mkSlice (w := 16) n109_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s40 : SliceProp true n109_R n109_T (0xffff00000000,6,[0,2,3,1],false) :=
  mkSlice (w := 32) n109_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s41 : SliceProp true n109_R n109_T (0xffff000000000000,4,[3,0,2,1],true) :=
  mkSlice (w := 48) n109_B n57_B n57_L (by decide +kernel)
def n109_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[2,3,5,1,4],true),(0x3333333333333333,8,[5,3,2,0,4],false),(0xff00ff00ff00ff,7,[5,1,4,0,2],false),(0xffff0000ffff0000,8,[1,5,3,2,0],false),(0xff00ff,5,[1,4,0,2],false),(0xffffffff00000000,8,[2,4,0,1,3],false),(0x2222222222222222,4,[4,3,5,2],true),(0xa5a5a5a5a5a5a5a5,8,[5,3,1,4,0],false),(0x505050505050505,4,[1,4,5,3],false),(0x5050505050505050,5,[4,1,5,3],false),(0x5500550055005500,5,[2,4,1,5],false),(0xaa00aa00aa00aa00,4,[5,2,1,4],true),(0xaaaa0000aaaa,4,[1,3,5,2],true),(0x5555000055550000,5,[2,1,5,3],false),(0xaaaaaaaa55555555,7,[2,1,4,3,0],false),(0x5555555500000000,4,[4,2,1,3],false),(0xaaaaaaaa00000000,4,[3,2,1,4],true),(0xc3c3c3c3c3c3c3c3,7,[4,0,1,5,3],false),(0x303030303030303,4,[0,4,5,3],false),(0x30003000300030,4,[5,0,4],false),(0x33003300330033,5,[5,0,4,2],false),(0x3300330033003300,7,[2,5,0,4],false),(0x3333000033330000,6,[5,3,2,0],false),(0x3333333300000000,6,[2,3,0,4],false),(0xf000f000f000f0,6,[5,1,4,0],false),(0xf000f000f000f000,7,[4,5,0,1],false),(0xf0f00f0ff0f00f0f,8,[1,5,3,2,0],false),(0xf0f00000f0f0,5,[3,5,0,1],false),(0xf0f00000f0f0000,4,[0,1,5,3],false),(0xf0f00000f0f00000,5,[1,5,3,0],false),(0xf000f0,4,[1,4,0],false),(0xf0f0f0f000000000,6,[4,3,0,1],false),(0xff,4,[0,1,2],false),(0xff000000ff00,6,[0,2,5,1],false),(0xff000000ff0000,4,[1,5,0,2],false),(0xff000000ff000000,7,[2,1,0,5],false),(0xff00ff00,5,[1,4,0,2],false),(0xff00ff00000000,5,[1,4,0,2],false),(0xff00ff0000000000,5,[2,0,4,1],false),(0xff0000,3,[1,0,2],false),(0xffff00000000,6,[0,2,3,1],false),(0xffff000000000000,4,[3,0,2,1],true)]
theorem n109_Z_ok : ∀ s ∈ n109_Z, SliceProp true n109_R n109_T s := by
  simp only [n109_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact n109_s39
  · exact n109_s40
  · exact n109_s41
def n109_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(16,[]),(11,[]),(0,[]),(28,[]),(9,[]),(12,[]),(34,[]),(13,[]),(20,[]),(39,[]),(4,[]),(1,[]),(36,[]),(37,[]),(32,[]),(29,[]),(2,[]),(1,[(2,0,1)]),(25,[]),(24,[]),(7,[]),(33,[]),(22,[]),(5,[]),(40,[]),(26,[]),(31,[]),(10,[]),(9,[(0,2,3)]),(13,[(0,2,3)]),(6,[(0,1,2)]),(0,[(0,1,2)]),(12,[(0,1,2)]),(1,[(0,2,3)]),(1,[(3,2,3)]),(35,[(1,1,2)]),(23,[]),(15,[]),(23,[(0,0,2)]),(20,[(1,0,1)]),(18,[]),(1,[(0,2,3),(2,0,5)]),(25,[(1,2,3)]),(7,[(1,2,4)]),(8,[]),(28,[(1,0,1)]),(10,[(2,0,2)]),(13,[(2,0,1)]),(1,[(0,0,1),(3,2,3)]),(23,[(0,0,2),(1,1,4)]),(2,[(0,3,4)]),(33,[(0,0,1)]),(30,[]),(1,[(0,0,2),(3,2,3)]),(13,[(0,0,2)]),(19,[]),(1,[(2,2,3)]),(21,[(0,0,2)]),(20,[(0,1,3)]),(24,[(1,1,3)]),(23,[(3,0,2)]),(21,[(0,0,2),(1,1,4)]),(19,[(2,0,1)]),(1,[(2,1,2),(3,2,3)]),(13,[(1,0,1)]),(22,[(3,2,3)]),(24,[(2,1,3)]),(38,[(1,1,3),(2,0,3)]),(1,[(0,2,3),(2,0,1)]),(9,[(1,0,1)]),(25,[(1,0,3),(1,2,3)]),(7,[(1,2,3),(1,2,4)]),(24,[(1,1,2),(1,1,3)]),(10,[(1,1,2)]),(16,[(1,2,3)]),(0,[(1,3,4)]),(35,[(0,0,2),(1,1,2)]),(25,[(1,2,3),(1,0,3)]),(24,[(1,1,3),(1,1,2)]),(38,[(1,1,3),(1,2,3)]),(13,[(2,2,3)]),(40,[(0,0,1),(1,0,3)]),(33,[(0,0,1),(1,0,3)]),(38,[(1,1,3)]),(1,[(0,2,3),(0,0,1)]),(11,[(1,2,3)]),(3,[(2,3,4),(1,0,4)]),(3,[(1,0,4),(2,3,4)]),(35,[(1,1,2),(2,0,2)]),(0,[(0,1,2),(1,3,4)]),(35,[(2,0,2),(1,1,2)]),(22,[(2,2,3)]),(1,[(0,0,1),(0,2,3)]),(1,[(2,2,3),(0,0,1)]),(21,[(2,0,2)]),(21,[]),(1,[(0,3,4)]),(3,[(1,0,4)]),(1,[(2,3,4)]),(40,[(1,0,3)]),(33,[(1,0,3)]),(1,[(3,0,3)]),(1,[(0,0,3)]),(0,[(1,3,4),(0,1,2)]),(38,[]),(9,[(0,1,3)]),(22,[(2,1,2)]),(35,[(2,0,1),(1,1,2)]),(29,[(1,0,3)]),(1,[(1,3,4)]),(1,[(1,0,3)]),(1,[(0,0,1),(1,0,3)]),(7,[(1,2,4),(1,2,3)]),(3,[(1,0,4),(0,3,5)]),(35,[(1,1,2),(0,0,4)]),(1,[(1,2,3)]),(35,[(1,1,2),(2,0,4)]),(3,[(1,0,4),(2,3,5)]),(3,[(1,0,4),(0,1,5)]),(3,[(1,0,4),(2,1,5)]),(35,[(1,1,2),(2,3,4)]),(3,[(1,0,4),(0,1,3)]),(31,[(1,0,3),(1,2,3)]),(35,[(1,1,2),(1,2,3)]),(23,[(3,1,2)]),(3,[(1,0,4),(0,1,2)]),(3,[(0,1,2),(1,0,4)]),(1,[(0,0,2),(2,3,5)]),(17,[]),(40,[(1,0,3),(0,1,4)]),(33,[(1,0,3),(0,1,4)]),(4,[(2,2,3)]),(41,[]),(7,[(2,2,4)]),(27,[]),(1,[(2,0,3)]),(1,[(0,0,1),(2,0,3)]),(1,[(2,0,3),(0,0,1)]),(1,[(0,2,4)]),(31,[(1,2,3)]),(1,[(0,0,2)]),(1,[(0,0,1)]),(38,[(2,0,3),(1,1,3)]),(25,[(1,2,3),(1,1,2)]),(22,[(0,0,1)]),(7,[(0,0,1)]),(20,[(0,0,2)]),(1,[(0,0,1),(0,0,4)]),(34,[(1,0,1)]),(29,[(0,1,2)]),(1,[(0,0,4)]),(1,[(0,0,4),(2,3,5)]),(3,[(3,1,3),(1,0,4)]),(24,[(3,1,3)]),(9,[(2,2,3)]),(23,[(2,0,2)]),(38,[(2,1,3)]),(33,[(2,0,3)]),(40,[(2,0,3)]),(35,[(3,1,2)]),(23,[(1,1,2),(0,0,4)]),(25,[(2,2,3),(1,1,2)]),(10,[(0,0,3)]),(23,[(1,1,2)]),(9,[(0,2,3),(0,0,2)]),(9,[(0,0,2)]),(33,[(0,0,1),(1,2,4)]),(35,[(0,0,2),(1,1,4)]),(35,[]),(37,[(3,0,1)]),(9,[(2,0,1)]),(4,[(0,2,3)]),(22,[(0,2,3),(2,1,4)]),(1,[(0,2,3),(1,1,5)]),(24,[(3,1,2)]),(10,[(2,1,2)]),(4,[(3,0,1)]),(25,[(2,1,2)]),(1,[(0,2,3),(1,0,5)]),(25,[(1,1,2)]),(37,[(0,2,3)]),(22,[(0,2,3),(1,0,4)]),(27,[(1,1,2)]),(40,[(0,0,1)]),(36,[(3,0,1)]),(7,[(2,0,4)]),(22,[(0,2,3),(2,0,4)]),(21,[(0,0,2),(2,1,4)]),(35,[(0,0,2),(2,3,4)]),(20,[(2,0,1)]),(36,[(1,0,1)]),(40,[(2,0,1)]),(24,[(1,0,3)]),(2,[(2,3,4)]),(7,[(1,1,4)]),(1,[(0,2,3),(2,1,2)]),(13,[(2,0,1),(2,3,4)]),(32,[(0,0,2)]),(23,[(3,0,1),(0,0,2)]),(1,[(1,0,3),(0,2,5)]),(36,[(0,2,3)]),(1,[(0,2,3),(2,0,2)]),(38,[(2,0,3)]),(35,[(0,0,2)]),(37,[(1,0,1)]),(25,[(1,0,3)]),(24,[(1,1,2)]),(1,[(0,0,1),(2,2,3)]),(40,[(0,0,1),(1,2,4)]),(38,[(1,2,3)]),(22,[(0,2,3)]),(7,[(3,2,3)]),(25,[(2,0,3)]),(32,[(2,0,2)]),(27,[(0,0,1)]),(7,[(3,2,3),(0,0,1)]),(27,[(0,0,1),(1,2,4)]),(38,[(2,2,3)]),(7,[(2,0,2)]),(7,[(2,0,2),(0,0,1)]),(10,[(3,0,3)]),(33,[(2,0,3),(0,0,1)]),(35,[(2,0,2),(1,1,4)]),(3,[(2,3,4)]),(1,[(2,2,3),(2,0,5)]),(35,[(2,0,2)]),(7,[(1,2,3)]),(3,[(0,1,2),(2,3,4)]),(40,[(3,0,1)]),(1,[(2,2,3),(2,0,1)]),(3,[(2,3,4),(0,1,2)]),(2,[(3,3,4)]),(33,[(3,0,1)]),(1,[(0,0,1),(1,2,3)]),(35,[(3,2,3)]),(35,[(0,2,3)]),(3,[(2,2,4)]),(40,[(2,1,3)]),(33,[(2,1,3)]),(40,[(0,1,3)]),(33,[(0,1,3)]),(3,[]),(1,[(3,3,4)]),(30,[(1,0,1)]),(22,[(2,0,3)]),(21,[(2,1,2)]),(22,[(2,0,3),(0,0,1)]),(3,[(2,1,4)]),(14,[]),(40,[(2,1,3),(1,2,4)]),(23,[(1,0,1)]),(27,[(0,0,1),(2,3,4)]),(25,[(2,1,2),(1,0,3)]),(3,[(0,1,2),(2,1,4)]),(3,[(2,1,4),(0,1,2)]),(30,[(3,0,1)]),(14,[(3,3,4)]),(22,[(1,2,3)]),(21,[(1,0,2)]),(1,[(2,1,2)]),(1,[(1,1,2)]),(23,[(3,0,1)]),(1,[(2,0,1),(1,2,5)]),(1,[(2,0,1),(3,2,5)]),(17,[(2,3,4)]),(1,[(2,1,2),(2,0,5)]),(1,[(3,0,2)]),(1,[(2,0,2)]),(35,[(2,0,1)]),(1,[(0,0,1),(1,2,5)]),(22,[(0,0,1),(1,2,4)]),(19,[(0,0,2)]),(1,[(0,0,4),(0,0,1)]),(31,[(1,0,3)]),(3,[(0,1,3)]),(25,[(1,0,3),(1,1,2)]),(35,[(1,2,3),(0,0,4)]),(3,[(0,1,2),(1,4,5)]),(21,[(3,1,2)]),(3,[(0,1,2)]),(31,[(2,0,3)]),(40,[(1,0,2),(0,1,4)]),(40,[(2,0,2)]),(1,[(0,2,4),(2,3,5)]),(21,[(1,1,2)]),(35,[(1,2,3)]),(38,[(1,0,3)]),(3,[(0,1,2),(1,1,4)]),(35,[(2,1,2),(1,3,4)]),(20,[(1,0,1),(0,2,4)]),(20,[(3,0,2)]),(22,[(1,0,3),(0,0,1)]),(3,[(1,1,4),(0,1,2)]),(33,[(0,0,3)]),(21,[(0,1,3)]),(3,[(2,1,2)]),(3,[(1,1,4)]),(22,[(1,0,3)]),(3,[(3,1,3)])]
def n109_t : Tabs := (n109_C.map (mkCut true n109_Z),[],[[]],[1,2,3,5,6,9,10,11,13,14,17,18,19,22,25,26,27,30,33,34,35,37,38,45,48,49,50,51,52,54,60],[0,4,7,8,12,15,16,20,21,23,24,28,29,31,32,36,39,40,41,42,43,44,46,47,53,55,56,57,58,59,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_tp : TabsP true n109_R n109_T n109_t :=
  mkTabsP (cutsGood n109_Z_ok (by decide +kernel)) (by decide +kernel)
def n109_PM : List Nat := [2,4,8,32,64,0x200,0x400,0x800,0x2000,0x4000,0x20000,0x40000,0x80000,0x400000,0x2000000,0x4000000,0x8000000,0x40000000,0x200000000,0x400000000,0x800000000,0x2000000000,0x4000000000,0x200000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x40000000000000,0x1000000000000000]
def n109_QM : List Nat := [1,16,0x80,0x100,0x1000,0x8000,0x10000,0x100000,0x200000,0x800000,0x1000000,0x10000000,0x20000000,0x80000000,0x100000000,0x1000000000,0x8000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x400000000000,0x800000000000,0x20000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n109_C16 := toC16 n109_t.cuts
def n109_K16 := toC16 (n109_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_cfg : DagCfg true n109_R n109_T n109_E n109_t 300 300 8589934591 31 33 8589934592 0x40000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n109_PM n109_QM n109_C16 n109_K16 := mkDagCfg n109_B n109_tp (by decide +kernel)
def n109_d4_0 : List (List Nat) := [[w45,w69,w136,w167,w180],[w45,w74,w136,w167,w180],[w33,w45,w136,w167,w180],[w45,w136,w167,w179,w180],[w45,w82,w162,w180,w194],[w33,w136,w146,w167,w193],[w136,w146,w167,w180,w192],[w28,w136,w141,w162,w193],[w136,w141,w162,w191,w193],[w45,w96,w167,w180,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l4_0 : LevelN true n109_T 4 n109_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 128 9 [80]) n109_cfg (LevelN_nil true n109_T 3) rfl rfl (by decide +kernel)
def n109_d4 : List (List Nat) := n109_d4_0
theorem n109_l4 : LevelN true n109_T 4 n109_d4 := n109_l4_0
def n109_x4 := toC16 n109_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_len4 : 10 = n109_d4.length := by decide +kernel
def n109_d5_0 : List (List Nat) := [[w45,w69,w82,w136,w162,w180],[w69,w107,w136,w146,w167,w180],[w45,w96,w136,w167,w180,w197],[w45,w74,w82,w136,w162,w180],[w74,w107,w136,w146,w167,w180],[w45,w71,w74,w82,w136,w180],[w45,w46,w82,w136,w180,w197],[w33,w45,w82,w136,w162,w180],[w45,w82,w136,w167,w180,w197],[w45,w136,w167,w180,w197],[w45,w82,w136,w162,w179,w180],[w45,w82,w163,w180,w194,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l5_0 : LevelN true n109_T 5 n109_d5_0 :=
  levelStep_fast (nl := 10) (nx := n109_x4) (hintWords 512 7 [0x4b658320f4b04d2c,0x4b87a359687a5a26,0xec1209224b4643b,0x4bc652f178ca5c32,0x4c00b30]) n109_cfg n109_l4 n109_len4 rfl (by decide +kernel)
def n109_d5_1 : List (List Nat) := [[w3,w45,w82,w163,w180,w197],[w33,w82,w136,w146,w162,w193],[w136,w146,w167,w193,w197],[w33,w107,w136,w146,w167,w180],[w107,w136,w146,w167,w179,w180],[w82,w136,w146,w162,w180,w192],[w82,w107,w146,w162,w180,w194],[w45,w96,w146,w162,w180,w194],[w36,w96,w136,w146,w162,w193],[w8,w33,w136,w146,w162,w193],[w9,w33,w96,w146,w162,w193],[w136,w141,w162,w193,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l5_1 : LevelN true n109_T 5 n109_d5_1 :=
  levelStep_fast (nl := 10) (nx := n109_x4) (hintWords 512 7 [0xc87650988ca623d,0x4b84c1e0f1283c32,0x4c043320f4ca5f31,0x168b4281416a6021,0x158ad33258eca05a,0x9734]) n109_cfg n109_l4 n109_len4 rfl (by decide +kernel)
def n109_d5_2 : List (List Nat) := [[w96,w126,w146,w162,w180,w192],[w43,w136,w141,w162,w180,w197],[w136,w141,w162,w180,w193,w197],[w8,w136,w146,w162,w180,w192],[w94,w136,w146,w162,w180,w192],[w39,w107,w141,w162,w179,w180],[w45,w96,w131,w167,w180,w197],[w35,w96,w131,w146,w162,w193],[w96,w131,w146,w162,w180,w192],[w45,w74,w96,w107,w167,w180],[w52,w74,w96,w107,w146,w167],[w74,w96,w107,w141,w167,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l5_2 : LevelN true n109_T 5 n109_d5_2 :=
  levelStep_fast (nl := 10) (nx := n109_x4) (hintWords 512 7 [0x2b25a32108851e21]) n109_cfg n109_l4 n109_len4 rfl (by decide +kernel)
def n109_d5_3 : List (List Nat) := [[w45,w69,w96,w107,w167,w180],[w52,w69,w96,w107,w146,w167],[w45,w96,w107,w167,w179,w180],[w45,w82,w107,w162,w180,w189],[w45,w82,w96,w162,w180,w192],[w96,w107,w146,w167,w180,w192],[w53,w96,w107,w146,w162,w180],[w54,w82,w107,w146,w162,w180],[w73,w96,w107,w146,w162,w180],[w96,w107,w146,w166,w180,w189],[w45,w68,w96,w146,w162,w180],[w45,w96,w144,w162,w180,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l5_3 : LevelN true n109_T 5 n109_d5_3 :=
  levelStep_fast (nl := 10) (nx := n109_x4) (hintWords 512 7 [0x866021564d65f2c,0x3666b32984d442ac,0x3f1bc21]) n109_cfg n109_l4 n109_len4 rfl (by decide +kernel)
def n109_d5_4 : List (List Nat) := [[w49,w96,w146,w162,w180,w192],[w96,w107,w141,w162,w180,w192],[w96,w109,w146,w162,w180,w192],[w54,w96,w146,w162,w170,w180],[w14,w96,w107,w143,w162,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l5_4 : LevelN true n109_T 5 n109_d5_4 :=
  levelStep_fast (nl := 10) (nx := n109_x4) (hintWords 64 10 [0x861821]) n109_cfg n109_l4 n109_len4 rfl (by decide +kernel)
def n109_d5 : List (List Nat) := ((n109_d5_0 ++ n109_d5_1) ++ (n109_d5_2 ++ (n109_d5_3 ++ n109_d5_4)))
theorem n109_l5 : LevelN true n109_T 5 n109_d5 := (LevelN_append (LevelN_append n109_l5_0 n109_l5_1) (LevelN_append n109_l5_2 (LevelN_append n109_l5_3 n109_l5_4)))
def n109_x5 := toC16 n109_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_len5 : 53 = n109_d5.length := by decide +kernel
def n109_d6_0 : List (List Nat) := [[w74,w96,w107,w136,w146,w162,w180],[w71,w74,w96,w107,w136,w146,w180],[w45,w69,w82,w136,w163,w180,w197],[w69,w82,w107,w136,w146,w162,w180],[w45,w82,w96,w136,w162,w180,w197],[w96,w107,w136,w146,w167,w180,w197],[w45,w72,w82,w136,w180,w197],[w45,w82,w136,w163,w180,w198],[w45,w74,w82,w136,w163,w180,w197],[w74,w82,w107,w136,w146,w162,w180],[w71,w74,w82,w107,w136,w146,w180],[w45,w74,w82,w136,w163,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l6_0 : LevelN true n109_T 6 n109_d6_0 :=
  levelStep_fast (nl := 53) (nx := n109_x5) (hintWords 512 7 [0x2850260f0804026,0xc43d2c9689a581e,0x4ba5a320ecb04f2e,0xb85c2e170d44c1e,0xb85e3c170bc5c2e,0xb85c2e170b85c38,0xb87a2e138b85c2e,0x9c4e2e170b87c2f,0x4bc4e2f1e0b84e2f,0x9a601e97cc04c2f,0xb85c2e170b83d31,0xfc5c2f988b84e2e,0x5c2e]) n109_cfg n109_l5 n109_len5 rfl (by decide +kernel)
def n109_d6_1 : List (List Nat) := [[w45,w82,w111,w136,w180,w197],[w45,w82,w132,w136,w163,w180,w197],[w32,w45,w82,w136,w163,w180,w197],[w45,w82,w134,w136,w163,w180,w197],[w33,w45,w82,w136,w163,w180,w197],[w45,w82,w136,w162,w180,w197],[w45,w82,w136,w163,w179,w180,w197],[w82,w134,w136,w146,w163,w193,w197],[w33,w82,w136,w146,w163,w193,w197],[w82,w136,w145,w163,w193,w197],[w82,w136,w146,w162,w193,w197],[w33,w82,w107,w136,w146,w162,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l6_1 : LevelN true n109_T 6 n109_d6_1 :=
  levelStep_fast (nl := 53) (nx := n109_x5) (hintWords 512 7 [0xb85e2e170b85c2e,0xb85c2e1a8f05c2e,0xf05c2e171005c2e,0x4cc7a4217106643c,0x10c78381a8741209,0x9c783c9a8f26831,0x1145f33138f0792f,0x12c97369c4dc4f36,0xb86c2e9c930983d,0xb85c2e170b85c4c,0xb85c2e1d8b8984c,0x12c96310f09c4e46,0x783c1e0f4e89e1e,0xee72272592c3c1e,0x1449427138783c3b,0x4e6673b130f43c1e]) n109_cfg n109_l5 n109_len5 rfl (by decide +kernel)
def n109_d6_2 : List (List Nat) := [[w82,w136,w159,w163,w180,w197],[w82,w107,w136,w146,w167,w180,w197],[w107,w136,w146,w167,w180,w197],[w82,w107,w136,w146,w162,w179,w180],[w82,w136,w146,w163,w180,w192,w197],[w82,w107,w146,w163,w180,w194,w197],[w3,w82,w107,w146,w163,w180,w197],[w60,w136,w146,w162,w193,w197],[w96,w120,w136,w146,w162,w180],[w83,w96,w136,w146,w163,w193,w197],[w45,w69,w96,w136,w146,w162,w180],[w69,w96,w136,w146,w162,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l6_2 : LevelN true n109_T 6 n109_d6_2 :=
  levelStep_fast (nl := 53) (nx := n109_x5) (hintWords 512 7 [0x1040c41209040c41,0x188206208180c41,0x4c0641d20818a652,0xc864320e8743d34,0x4e83c322a0ca6a3c,0x1527632190c8641e,0xca781c190c8643b,0x18433e0f4f66d3c,0x4f80a069b8ba7a2e,0x12c9e1e2592c9738,0x158b45a2592cb24b,0x8040200f92cb656,0xb8401f130804026,0x16a581d261181256,0x78b4680f168b45a,0x783c682d078b45a,0x1683c5a]) n109_cfg n109_l5 n109_len5 rfl (by decide +kernel)
def n109_d6_3 : List (List Nat) := [[w69,w96,w107,w126,w146,w162,w180],[w8,w69,w107,w136,w146,w162,w180],[w45,w46,w96,w136,w146,w180,w197],[w45,w96,w126,w136,w162,w180,w197],[w33,w45,w96,w136,w146,w162,w180],[w45,w96,w136,w146,w162,w179,w180],[w45,w96,w146,w163,w180,w194,w197],[w3,w45,w96,w146,w163,w180,w197],[w96,w124,w136,w146,w163,w193,w197],[w36,w96,w136,w146,w163,w193,w197],[w96,w126,w136,w145,w163,w193,w197],[w96,w126,w136,w146,w162,w193,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l6_3 : LevelN true n109_T 6 n109_d6_3 :=
  levelStep_fast (nl := 53) (nx := n109_x5) (hintWords 512 7 [0x4c86a1e050984026,0x4d83c1e998d4e05d,0x11899389fcdc0b3f,0x12c961e260ba8046,0x9e804b]) n109_cfg n109_l5 n109_len5 rfl (by decide +kernel)
def n109_d6_4 : List (List Nat) := [[w96,w136,w137,w146,w193,w197],[w96,w127,w136,w146,w163,w193,w197],[w33,w96,w136,w146,w162,w193],[w136,w146,w162,w168,w193,w197],[w8,w136,w146,w162,w193,w197],[w9,w96,w136,w146,w162,w193,w197],[w36,w96,w107,w136,w146,w162,w180],[w33,w96,w107,w126,w146,w162,w180],[w36,w96,w107,w126,w146,w162,w180],[w96,w107,w126,w146,w162,w179,w180],[w96,w126,w146,w163,w180,w192,w197],[w8,w33,w107,w136,w146,w162,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l6_4 : LevelN true n109_T 6 n109_d6_4 :=
  levelStep_fast (nl := 53) (nx := n109_x5) (hintWords 512 7 [0x130987117130984c,0x130980f261309875,0x168984c17158964b,0x168d0242d168e05a,0x504d05a9c968b479,0x12cb40fa11a0b479,0x249e5a2d12c964b,0x12c3c4b25d0c964f,0x1f0b45a259f0ac56,0x12c964f0f0243c4b,0x7a827d0f0783c1e,0x12c3c1e0f144121e,0x804c20a112c485a,0x850b44008f68020,0x985144030840e21,0x141]) n109_cfg n109_l5 n109_len5 rfl (by decide +kernel)
def n109_d6_5 : List (List Nat) := [[w9,w33,w96,w107,w146,w162,w180],[w107,w136,w141,w162,w180,w197],[w8,w107,w136,w146,w162,w179,w180],[w96,w136,w146,w162,w180,w192],[w96,w107,w146,w162,w180,w194],[w94,w136,w146,w163,w180,w192,w197],[w96,w107,w115,w146,w162,w179,w180],[w39,w107,w146,w167,w180,w197],[w39,w60,w107,w146,w162,w179,w180],[w39,w96,w107,w141,w162,w180,w197],[w39,w107,w141,w162,w180,w197],[w39,w107,w146,w162,w168,w179,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l6_5 : LevelN true n109_T 6 n109_d6_5 :=
  levelStep_fast (nl := 53) (nx := n109_x5) (hintWords 512 7 [0xec023ba10801428,0x4763ba1d187745,0x240023b2a080403b,0x843d47108840402,0x844347108867a21,0x84429510d104348,0x2444221058844221,0x80413e10a504291,0x7c3f3f0f8804020,0x80402042884401f,0x801c2010880d220,0x74641d1081e9020,0xc84c320f0c83a1d,0x78381d0e8983a9d,0x7c3e010f87c3e1e,0xec763b0f87c0201,0x28c76a2508753a3b,0x5254349]) n109_cfg n109_l5 n109_len5 rfl (by decide +kernel)
def n109_d6_6 : List (List Nat) := [[w96,w107,w146,w162,w180,w181],[w74,w96,w107,w131,w146,w162,w180],[w71,w74,w96,w107,w131,w146,w180],[w45,w82,w96,w131,w162,w180,w197],[w96,w107,w131,w146,w167,w180,w197],[w69,w96,w107,w131,w146,w162,w180],[w35,w96,w131,w146,w163,w193,w197],[w96,w131,w146,w162,w193,w197],[w35,w96,w107,w131,w146,w162,w180],[w96,w107,w131,w146,w162,w179,w180],[w96,w131,w146,w163,w180,w192,w197],[w52,w72,w96,w107,w146,w198]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l6_6 : LevelN true n109_T 6 n109_d6_6 :=
  levelStep_fast (nl := 53) (nx := n109_x5) (hintWords 512 7 [0x803e1f0f8783e1f,0x793c1f1007c3e20,0x7c3e0e0f884381f,0x281c260f0280226,0x7a94320e956941e,0x784026130d44c1d,0x783c1e2792c974b,0x1283c1ea589c3c1e,0x5329601130783c51,0x5300c07108850a1e,0x2a954aa550100804,0x156aa]) n109_cfg n109_l5 n109_len5 rfl (by decide +kernel)
def n109_d6_7 : List (List Nat) := [[w87,w96,w107,w146,w193,w197],[w82,w96,w107,w111,w180,w198],[w45,w74,w82,w96,w107,w162,w180],[w52,w74,w82,w96,w107,w146,w162],[w74,w96,w107,w146,w167,w180],[w45,w71,w74,w82,w96,w107,w180],[w52,w71,w74,w82,w96,w107,w146],[w74,w82,w96,w107,w111,w180],[w96,w107,w122,w146,w162,w180],[w74,w96,w107,w146,w162,w193],[w71,w96,w107,w122,w146,w180],[w71,w74,w96,w107,w146,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l6_7 : LevelN true n109_T 6 n109_d6_7 :=
  levelStep_fast (nl := 53) (nx := n109_x5) (hintWords 512 7 [0x2c4a2510381c140a,0x2d4086a02028140a,0x10d429560100804,0x116ab55aad40829,0x2c69caa97d355827,0x2958ac1a8983a1d,0x76601e0f29c141d,0x743a350e8743a1d,0x743caca7d383d4d,0x2b1554e98d347eac,0x100884022b15804,0x99580414810d429,0x28140b058804026,0x8416260582c1e27,0x28140a1387c3e21,0x283c1e05028140a,0x2c160a05029620a,0x297c28130984c0b,0x2814260783c7e0a,0x28143f05078140a,0x28140a588783c0a]) n109_cfg n109_l5 n109_len5 rfl (by decide +kernel)
def n109_d6_8 : List (List Nat) := [[w45,w69,w82,w96,w107,w162,w180],[w52,w69,w82,w96,w107,w146,w162],[w69,w96,w107,w146,w167,w180],[w45,w46,w82,w96,w107,w180,w197],[w46,w82,w96,w107,w180,w197],[w45,w82,w96,w107,w167,w180,w197],[w45,w96,w107,w167,w180,w197],[w45,w82,w96,w107,w162,w179,w180],[w45,w82,w107,w163,w180,w189,w197],[w45,w82,w96,w163,w180,w192,w197],[w96,w107,w146,w167,w193,w197],[w52,w82,w96,w107,w146,w167,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l6_8 : LevelN true n109_T 6 n109_d6_8 :=
  levelStep_fast (nl := 53) (nx := n109_x5) (hintWords 512 7 [0x545812ca80f55820,0x29c3a35130744cb1,0xd43a1d0ecb43c1e,0x2b0d3510f5403a1d,0x2d664ac5a8e012b5,0x2b16a841aab15802,0x52876326331d8ec7,0x32c3a1d9a5346432,0xca5cac560ec1209,0xc99750190c86535,0x5485e32190c86432,0x54e6d5210ab04232,0x54e6eac1c0195954,0x5526eac030195806,0x783c1e0f4e8641e,0x34864320f3446432,0x28941e050c8643b,0x14e68ac43c1e]) n109_cfg n109_l5 n109_len5 rfl (by decide +kernel)
def n109_d6_9 : List (List Nat) := [[w52,w96,w107,w146,w167,w197],[w55,w82,w96,w107,w146,w167,w180],[w55,w96,w107,w146,w167,w180],[w82,w96,w107,w141,w167,w180,w197],[w96,w107,w146,w167,w179,w180],[w96,w107,w146,w162,w180,w187],[w82,w107,w146,w162,w180,w189],[w82,w96,w107,w146,w162,w180,w192],[w53,w96,w107,w146,w163,w180,w197],[w54,w82,w107,w146,w163,w180,w197],[w73,w96,w107,w146,w163,w180,w197],[w96,w107,w116,w146,w162,w179,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l6_9 : LevelN true n109_T 6 n109_d6_9 :=
  levelStep_fast (nl := 53) (nx := n109_x5) (hintWords 512 7 [0x34464326cb643c1e,0xedb432688c86551,0xc962a768ac58cc6,0x2b04c261a8c81435,0xc864d96ca9c38ac,0x2b15869190c86435,0x783c1e9e3769e69,0x79b355a93654aa5,0x3643c1e6cab0d2d9,0x814aa50f0983cd9,0x85af5642b5c3c20,0x846a1e10a14421e,0x784020528841c85,0x35c3c21528854a1e,0x2b2af3e6b87aa6d7,0xd0421e1a085aeac,0x24e98a56b8d43cd7,0x4f6b0854283c1755,0x55802061a35ea93e,0x1eb00002d5dbc05,33]) n109_cfg n109_l5 n109_len5 rfl (by decide +kernel)
def n109_d6_10 : List (List Nat) := [[w96,w139,w146,w163,w193,w197],[w60,w107,w146,w162,w180,w189],[w60,w96,w107,w146,w162,w180,w192],[w96,w125,w135,w146,w163,w193,w197],[w107,w120,w146,w162,w168,w180],[w8,w107,w120,w146,w162,w180],[w69,w96,w107,w146,w166,w180],[w69,w107,w146,w162,w168,w193],[w8,w69,w107,w146,w162,w193],[w69,w96,w107,w141,w162,w180],[w69,w96,w107,w109,w146,w162,w180],[w96,w107,w146,w166,w179,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l6_10 : LevelN true n109_T 6 n109_d6_10 :=
  levelStep_fast (nl := 53) (nx := n109_x5) (hintWords 512 7 [0x28964b2592c984c,0x78404b0512c9606,0x7c4020108804020,0x8040d71087c401f,0x2144221100806a20,0x7c402010880420f,0x7c161f0f82c6a1f,0x283e1f5f0a17c26,0xd5f6fa7d2f97c0a,0x7c3e1f7dbedf8fc,0x29e8210f87c3e1f,0x78141e0f8283e1f,0x29620a5f07c3e1e,0x2b040c11007c4020,0xd4401f100844020,0x9958690f87d5820,0x3f1f9590f0284028,0x3f1f8fc87bf21f0f,0x7e3f21efc]) n109_cfg n109_l5 n109_len5 rfl (by decide +kernel)
def n109_d6_11 : List (List Nat) := [[w45,w96,w107,w146,w162,w180,w189],[w45,w96,w146,w162,w180,w192],[w45,w68,w96,w146,w163,w180,w197],[w45,w96,w144,w163,w180,w192,w197],[w96,w107,w141,w162,w193,w197],[w96,w109,w146,w162,w193,w197],[w52,w96,w107,w141,w162,w197],[w55,w96,w107,w141,w162,w180],[w49,w96,w107,w146,w162,w179,w180],[w96,w107,w141,w158,w162,w180,w197],[w43,w96,w107,w141,w162,w180,w197],[w96,w107,w141,w162,w179,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l6_11 : LevelN true n109_T 6 n109_d6_11 :=
  levelStep_fast (nl := 53) (nx := n109_x5) (hintWords 512 7 [0x35e7f530f0841759,0xd6209549a4c4221,0x85220f10b5c1695,0x4fd22d76bd501621,0x35eb6d76b8d5af5a,0x15ae941aa45ae91,0x12c77431d92eb75a,0x348763b630ec3e1f,0x2862aa11dc51423b,0x783c1e27878964b,0x144121e0f45cfa1e,0xec42211db183c1e,0xedb43b1d87c3e3b,0x44020630ed8d1a,0x844202562b14201,0x1a4763b562b0763b,0x47eb8071087c3eac,0x5155801561a55801,0x8442201052442cb,0x2d1586910c54435d,0x855802564544221,0x4221]) n109_cfg n109_l5 n109_len5 rfl (by decide +kernel)
def n109_d6_12 : List (List Nat) := [[w96,w107,w146,w162,w168,w180,w192],[w96,w107,w109,w146,w162,w179,w180],[w8,w96,w107,w146,w162,w180,w192],[w96,w107,w146,w162,w170,w180,w189],[w54,w96,w107,w146,w162,w180],[w96,w107,w143,w146,w162,w180,w189],[w96,w107,w143,w162,w180,w189],[w25,w96,w107,w162,w180,w189],[w14,w96,w107,w146,w162,w180,w189],[w94,w96,w107,w146,w162,w180,w192],[w68,w96,w107,w146,w162,w180,w192],[w68,w96,w107,w146,w162,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l6_12 : LevelN true n109_T 6 n109_d6_12 :=
  levelStep_fast (nl := 53) (nx := n109_x5) (hintWords 512 7 [0x3daf5d10d712621,0x850a1eaf0804085,0x2150a0f49d780e21,0x4883820af83e8f21,0x7c381f100804020,0x55c40200f87c1e21,0x7c3e1faf87c3e1f,0x8440341007a489e,0x8068d76ba1442a5,0x7c4020100804220,0x81ae851087c401f,0x80403410086c020,0x35c42850fb5dae20,0x804020100844020,0x846a200f8803e1f,0x806b6010081ae20,0x520400f49884160f,0x80420f498844326,0x1a4401f100803e21,0x7c4021100804020,0x843e1fad07c4020,0xf7]) n109_cfg n109_l5 n109_len5 rfl (by decide +kernel)
def n109_d6_13 : List (List Nat) := [[w96,w107,w144,w146,w162,w180,w192],[w27,w96,w107,w143,w163,w180,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l6_13 : LevelN true n109_T 6 n109_d6_13 :=
  levelStep_fast (nl := 53) (nx := n109_x5) (hintWords 512 7 [0x3181e936bd6c4293]) n109_cfg n109_l5 n109_len5 rfl (by decide +kernel)
def n109_d6 : List (List Nat) := (((n109_d6_0 ++ (n109_d6_1 ++ n109_d6_2)) ++ ((n109_d6_3 ++ n109_d6_4) ++ (n109_d6_5 ++ n109_d6_6))) ++ ((n109_d6_7 ++ (n109_d6_8 ++ n109_d6_9)) ++ ((n109_d6_10 ++ n109_d6_11) ++ (n109_d6_12 ++ n109_d6_13))))
theorem n109_l6 : LevelN true n109_T 6 n109_d6 := (LevelN_append (LevelN_append (LevelN_append n109_l6_0 (LevelN_append n109_l6_1 n109_l6_2)) (LevelN_append (LevelN_append n109_l6_3 n109_l6_4) (LevelN_append n109_l6_5 n109_l6_6))) (LevelN_append (LevelN_append n109_l6_7 (LevelN_append n109_l6_8 n109_l6_9)) (LevelN_append (LevelN_append n109_l6_10 n109_l6_11) (LevelN_append n109_l6_12 n109_l6_13))))
def n109_x6 := toC16 n109_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_len6 : 158 = n109_d6.length := by decide +kernel
def n109_d7_0 : List (List Nat) := [[w39,w96,w136,w146,w162,w180,w197],[w72,w96,w107,w136,w146,w180,w197],[w74,w96,w107,w136,w146,w163,w180,w197],[w74,w96,w107,w136,w146,w163,w180],[w69,w82,w107,w136,w146,w163,w180,w197],[w45,w82,w96,w136,w163,w180,w197],[w82,w96,w107,w136,w145,w163,w180,w197],[w82,w96,w107,w136,w146,w162,w180,w197],[w72,w82,w107,w136,w146,w180,w197],[w82,w107,w136,w146,w163,w180,w198],[w74,w82,w107,w136,w146,w163,w180,w197],[w74,w82,w107,w136,w146,w163,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_0 : LevelN true n109_T 7 n109_d7_0 :=
  levelStep_fast (nl := 158) (nx := n109_x6) (hintWords 512 7 [0x743a0b00874021d,0x7402010f87c3a1e,0x804020100740201,0x240a09108840402,0x701209038240e09,0x141205048140a05,0x201005028140a05,0x100a05020241008,0x381c0a040100808,0xc060a000980a0a,0x981408138081226,0x980a270e4b01426,0x725a26050981426,0x145205148140a05,0x201005028140a05,0x100a05020a81008,0x100808050341a0a,0x40603130984c08,0xb8002d97814112e,0xb45a05028145c2d,0x140a23118140a05,0x145e05148140a05,0x9c0a30170b80a2f,0x14063617cc25c05,0x7406031b80c0605,0x76580104cc4621d,0x7a612f13804021d,0x700a1c1a8980201,0x145c1c1e0147629,0x140a051c014122e,0xb85205170140a05,0x14522e040b81132,0x145205040a40a05,0x47a05148b80a2e,0x140a051f0700a01,0xb85205170140a27,0xa4522e040b81133,0x145201028140227,0x9c3827028a40a08,0x707805018984c08,0x726a05148226827,0x4d80a29130980a27,0xfc0a29170145c1c,0xb80a05028140a05,0x205c089b8b85205,0xa4520502814522e,0x141005]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_1 : List (List Nat) := [[w45,w82,w136,w163,w180,w197],[w82,w136,w146,w163,w193,w197],[w82,w107,w132,w136,w146,w163,w180,w197],[w32,w82,w107,w136,w146,w163,w180,w197],[w82,w107,w134,w136,w146,w163,w180,w197],[w33,w82,w107,w136,w146,w163,w180,w197],[w82,w107,w136,w142,w163,w180,w197],[w82,w107,w136,w145,w163,w180,w197],[w82,w107,w136,w146,w162,w180,w197],[w82,w107,w136,w146,w163,w179,w180,w197],[w60,w96,w136,w146,w163,w193,w197],[w60,w136,w146,w163,w193,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_1 : LevelN true n109_T 7 n109_d7_1 :=
  levelStep_fast (nl := 158) (nx := n109_x6) (hintWords 512 7 [0xb8122e170305c2e,0xbc5c141c0b80a05,0xb85c2e9c0f05c3a,0xe070381709c5c2e,0x4c85e2e1d0bc5c23,0x4cc4e2e170b85c2e,0xf05e2f1e4de682e,0x9c4f3b9d0b85d39,0x4f4782f170b8793c,0x9c5d3e1d0bc4e2f,0xe4102e11820102e,0xb8100817020102e,0x205c08170b85c08,0x11c8c2e040205c08,0x124944a249205c46,0x9c4f3f040b85c08,0x1348c2e231345d40,0xb8102e170b8102e,0xb8104e230b88d41,0x1284e4aa113c102e,0xb80a2e040b8104d,0xc1042148141139,0x67f3b030227403,0x5027803018987a01,0xc1006040b85d43,0x141008030201008,0x200c06a20185206,0x180c03030181006,0x180c3b030180c03,0x18a65203020a406,0xc5236148b85c08,0xa40a05148a45229,0xc522ea08b85229,0x180c3b1d80c5229,0x74121d1389c0a05,0xf28a01008c48609,0x743b35138f07946,0x78ab3d1e154aa55,0x7402552a9543d42,0xee86271e0f0021d,0x114382713948a43b,0x5241029a44f84f47,0x1309947030180d4a,0x1308c4c26130984c,0x1189846261589856,0x130984c25930964c,0x130ac4626130102e,0x12c982e261189856,0x1308c4c26130964c,0x130984c04930ac4b,0x130ac4c040205c0c,0x1605c4c171609856,0x130902e25930964c,0x130ac4c2b1308e46,0x12c984b260b89857,0xb85c462b1585c4c,0x13c8c4b258b85c2e,0x12cad4b279585c56,0x5c4b2595cb656]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_2 : List (List Nat) := [[w60,w107,w136,w146,w162,w180,w197],[w45,w67,w96,w136,w146,w163,w180,w197],[w67,w96,w107,w126,w146,w163,w180,w197],[w96,w120,w136,w146,w163,w180,w197],[w83,w96,w107,w136,w146,w163,w180,w197],[w45,w69,w96,w136,w146,w163,w180,w197],[w69,w96,w136,w146,w163,w193,w197],[w69,w96,w107,w126,w146,w163,w180,w197],[w69,w96,w107,w136,w146,w162,w180],[w45,w96,w111,w136,w146,w180,w197],[w45,w96,w126,w136,w163,w180,w197],[w45,w96,w132,w136,w146,w163,w180,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_2 : LevelN true n109_T 7 n109_d7_2 :=
  levelStep_fast (nl := 158) (nx := n109_x6) (hintWords 512 7 [0x40201048040201,0x74023c2e8041201,0x17a965b2f0f0bc01,0x74020100978025e,0x840402100807801,0xc00a08028201021,0xc0604018200630,0xc0600018181006,0x2c0600018980603,0xc0006168000603,0xa98010100c0601,0xc0604168000a02,0x5345a03028240423,0xb40a05168980603,0x130984c261329d2e,0x158994d26118984c,0x130104c04130ac4c,0x130104c04130984b,0x130980825930984c,0x15a9e4b2b118964c,0xc0604018980656,0x804020a80141401,0x80402010082981f,0x80482005880400e,0x8040200f8804220,0x803f51100825e20,0x7c3f4f1087e9c1f,0x1a4400a100744150,0xb4d420108804220,0xb4d46a1e0b4d42d,0x245a6b048246a3c,0xf05c2d9c0b85a09,0x1a8786a16d48783c,0xb45a05000145a2d,0xb45c05110b80a2d,0x14da3aa98140a29,0x27208]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_3 : List (List Nat) := [[w32,w45,w96,w136,w146,w163,w180,w197],[w45,w96,w134,w136,w146,w163,w180,w197],[w33,w45,w96,w136,w146,w163,w180,w197],[w45,w96,w136,w146,w162,w180,w197],[w45,w96,w136,w146,w163,w179,w180,w197],[w96,w126,w136,w146,w163,w193,w197],[w29,w96,w136,w146,w163,w193,w197],[w96,w134,w136,w146,w163,w193,w197],[w33,w96,w136,w146,w163,w193,w197],[w96,w136,w145,w146,w163,w193,w197],[w96,w136,w146,w162,w193,w197],[w96,w107,w124,w136,w146,w163,w180,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_3 : LevelN true n109_T 7 n109_d7_3 :=
  levelStep_fast (nl := 158) (nx := n109_x6) (hintWords 512 7 [0x20102d029b81005,0x14de2d02cec6b3a,0xe0701daa4f06a2d,0x246a3c1a8743a1d,0x24121e0f0f07009,0xf0783c1e4f47930,0xf03a3c0ed4e9c25,0x48783c1e5504a3c,0x4f8102d1c0204b55,0x130102e23556af56,0xb85229048b89846,0x118e472388b8984c,0x24ac56049309846,0x12c9758391181072,0x1c8e44c231189959,0x568e472399cc4e27,0x130e84c261ceb64e,0x90ac4c26088984c,0x1308c4cae158984c,0x130984b2612c9876,0x130ec4c261c45c4c,0x130987623130984c,0x130964c25958964b,0x130967725cfc964b,0x12c8c4bac12c964c,0x118967725958ac09,0x12c984b07930984b,0x13096772592c984b,0x1308c4c26130de4c,0x20985626158995d,0x500984c25930f04c,0x130984c07930f04c,0x158ad5e25958964c,0xdc9846261185229,0x560f47a170de822e,0x3c1e7bad130f64c,0x1e812562b024964b,0x1e8f446231e81008,0x12c4a252312c9646,0x12c3c4ba10781209,0x12ec01eaf92c3d4b,0x12cfc4b0f12cfc1e,0x12eb74f2592c4a4b,0x1fc9761258249649,0x12c960f258789619,0x13c9e09af12c9625,0x12c4a4f0f078fc09,0x94fc1e0f0244a4b,0x94964b3f0942424,0x202b01e]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_4 : List (List Nat) := [[w36,w96,w107,w136,w146,w163,w180,w197],[w96,w107,w126,w132,w146,w163,w180,w197],[w32,w96,w107,w126,w146,w163,w180,w197],[w96,w107,w126,w134,w146,w163,w180,w197],[w33,w96,w107,w126,w146,w163,w180,w197],[w96,w107,w126,w136,w145,w163,w180,w197],[w96,w107,w126,w136,w146,w162,w180,w197],[w36,w96,w107,w126,w146,w163,w180,w197],[w96,w107,w126,w142,w163,w180,w197],[w96,w107,w126,w145,w163,w180,w197],[w96,w107,w126,w146,w162,w180,w197],[w96,w107,w126,w146,w163,w179,w180,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_4 : LevelN true n109_T 7 n109_d7_4 :=
  levelStep_fast (nl := 158) (nx := n109_x6) (hintWords 512 7 [0xc060a000980a03,0x180b621382ab205,0x100a06040180805,0x1810063900c0610,0x41401050040204,0x56853630180c7a01,0x4025d0180c0605,0x588021dadd4c3a09,0x140601b189c0201,0xc0c06b20100804,0x180c06148180c03,0xc0c08030100c04,0x187606030180c04,0x20d0406022080c06,0xa40603420100806,0x41c04020a40804,0xec0804008040803,0x744e27028100c06,0xf07801008043a01,0x1543a1d2e826a027,0x402552a954aa55,0x1c0e0f038f07807,0x590020e0089c140f,0x9d04821d8ec160a,0xa6cc27b29147827,0x181406030110a06,0x5940c06]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_5 : List (List Nat) := [[w96,w107,w136,w137,w146,w180,w197],[w31,w96,w107,w136,w146,w163,w180,w197],[w96,w107,w128,w136,w146,w163,w180,w197],[w96,w107,w127,w136,w146,w163,w180,w197],[w33,w96,w107,w136,w146,w162,w180],[w33,w96,w107,w146,w162,w180],[w96,w136,w146,w159,w163,w180,w197],[w107,w136,w146,w162,w168,w180,w197],[w8,w96,w107,w136,w146,w162,w180,w197],[w8,w107,w136,w146,w162,w180,w197],[w9,w96,w107,w136,w146,w162,w180,w197],[w96,w107,w136,w146,w162,w179,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_5 : LevelN true n109_T 7 n109_d7_5 :=
  levelStep_fast (nl := 158) (nx := n109_x6) (hintWords 512 7 [0xc06030180c0003,0x6000180c5829,0x80000ae018002d,0xd02040180c0403,0x180606018d4d403,0x802030080c0203,0xa41003018100a00,0xc0a0f0221c0876,0xc0872168200003,0xc06050180c0a03,0xc0604ae8b45a00,0x80e0201000c0605,0x80480e10082981f,0x8040200f8804220,0x803f67100828620,0x7c3f5e1087ea81f,0x5a0400a100d44163,0x2c4020108804220,0x8016204482c3e70,0x28162005828400b,0x7c1e21100841620,0x806a201a8803e20,0x84400b0582c400a,0x2283e8a0f8804220,0x228141f0507c161f,0x28160b0503c421f,0x281421108281421,0x1a886d030180c21,0x180c06031b40c06,0x14da06030180806,0x3c0c06030180c06,0x200c6d031181008,0x18ca64031b40c00,0x4123c04804126d,0x24135f3e0240201,0x40e01008f01201,0x40201058040201,0xf0123c058044020,0x8020900806d201,0x801221108804002,0x383d513e8043a24,0xf0780904824120b,0x243a1d2a1f40201,0x24121eb0078123c,0x1f41407038f07809,0x1f6d41c0482c1567,0x58402241001c0209,0x852621b41f40201,0x5a84221a38844221,0x250421e108844020,0x2504221b58852955,0x258436510884fc21,0x804221348840e21,0x84162110086d821,0x852221108841e21,0x844291012452221,33]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_6 : List (List Nat) := [[w96,w136,w146,w163,w180,w192,w197],[w96,w107,w146,w163,w180,w194,w197],[w3,w96,w107,w146,w163,w180,w197],[w4,w96,w107,w136,w146,w163,w180,w197],[w96,w107,w121,w146,w163,w180],[w37,w96,w107,w146,w162,w180,w197],[w96,w107,w115,w146,w162,w180,w197],[w96,w107,w115,w146,w163,w179,w180,w197],[w39,w96,w107,w119,w146,w162,w180],[w96,w107,w119,w146,w162,w180],[w39,w82,w107,w145,w163,w180,w197],[w39,w82,w107,w146,w162,w180,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_6 : LevelN true n109_T 7 n109_d7_6 :=
  levelStep_fast (nl := 158) (nx := n109_x6) (hintWords 512 7 [0x180c06035200c06,0x181406b30180d6d,0x2c1606030180c06,0x180c06050180c06,0x196d664328b45a17,0x12c00060425c0c65,0xc06030180e9206,0x18060000002ac00,0x1406034080c0885,0xc060b018080a03,0xad801010340602,0x1806030700c0c02,0x40603058040603,0x1800060180c0c03,0x1c0c05030100005,0x180c03030180402,0x2600d4a030040604,0xb40085428190b57,0x140a994380c0604,0x10140b058280a05,0x28160b050100a05,0x2c160a028100805,0x2c140402814080a,0x20080802020140b,0x2c14040502c080f,0x10080a0502c140a,0x10080a0202c080a,0x741404020280804,0x740e1d0e9743a1d,0x7416070e874d29a,0x38021d050780e07,0x2683a1d058283a01,0x1544c550f0743a1d,0x743a1d0f079361c,0x75341d0e8043a01,0x74021d0e8243e1f,0x743a5e2f178bc5e,0x1c0e0f03a683a07,0x26c380a00804141d,0x280c0002801396e,0x7c3e1f0f87edc06,0x283e1d0f8741c1f,0x7c141f0e87c3a1f,0x743e1f0f87c3e1f,0x7c3e1f0f8743e1f,0x7c3e1f0f07c3e1d,0x2c3e1f0707c3e1f,0x2c3e0a0f8743e1d,0x7c141f0e87c160b,0x7c161f0fa243e1f,0x283e0b0fa283e1d,0x7c1e0f0fa28141f,0x7c160a0f82c3e0b,0x283e0a0587c140b,0x281e0a0582c140f,0x14140a050283a0a,0xa2d000a40a05,0x140a05000140a05,0xec76291b8b45205,0x744c26028146e37,0x74aa1d0e874121d,0x743a1d4d0743a1d,0x743a1d048743a1d,0x743a1d0e876de9a,0x747655131543c55,0x79361c0e8983a1e,30]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_7 : List (List Nat) := [[w39,w60,w107,w146,w162,w180,w197],[w39,w60,w107,w146,w163,w179,w180,w197],[w39,w69,w96,w107,w146,w162,w180],[w39,w96,w107,w146,w162,w165,w180,w197],[w39,w96,w107,w146,w162,w168,w180,w197],[w39,w107,w146,w162,w168,w180,w197],[w8,w39,w107,w146,w162,w180,w197],[w39,w96,w107,w146,w162,w179,w180],[w96,w107,w146,w163,w180,w181,w197],[w72,w96,w107,w131,w146,w180,w197],[w96,w107,w131,w146,w163,w180,w198],[w74,w96,w107,w131,w146,w163,w180,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_7 : LevelN true n109_T 7 n109_d7_7 :=
  levelStep_fast (nl := 158) (nx := n109_x6) (hintWords 512 7 [0x2683a1d008043a1d,0x743a1d0487c3e1d,0x70bc5e2f179341d,0x7ee00500272e09b,0x7440200f87ce01f,0x7c3a1f0507c3a1f,0x7c3e1f0f8283e21,0x803e1e0f87c3a1f,0x7c3a1f0f8743e20,0x743e1f038743a1f,0x7c3e090f87c3a09,0x7c3b710f87c3a01,0x1c0e9a4d004021f,0x2c141f0f8281209,0x741209048241209,0x75349ab9275341d,0x292e61f0f870121d,0x743a070e82c3a0b,0x74121d0e874121d,0x740e1d0e8243a1d,0x2c141d0e8280e1d,0x79360904824121e,0x2583c21108783c1e,0x840e1e3481edc1e,0x2c421f0f5d10a1f,0x2440ea50383c42a5,0x5c03c93108843c21,0x2514aa50f87c3d73,0x2783c1e4f2503c94,0x2000000f0993c1e,0xc0003000000000,0x2780000018000000,0xe05000000808,0x2150b7442a780400,0x800000380006,0x1c521c00004000a,0x140a1c1e0a40e34,0x100804028140a05,0x105204040101004,0x200804040100a05,0x140a05050381c0a,0x100804020040a01,0x9c5229020200808,0xa54e0e008140a04,0x4520802010100e,0x9c3827028a46a01,0x981401000984c08,0x284c2605020383c,0x3975]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_8 : List (List Nat) := [[w74,w96,w107,w131,w146,w163,w180],[w45,w82,w96,w131,w163,w180,w197],[w82,w96,w107,w131,w146,w162,w180,w197],[w69,w96,w107,w131,w146,w163,w180,w197],[w96,w131,w146,w163,w193,w197],[w34,w96,w107,w131,w146,w163,w180,w197],[w35,w96,w107,w131,w146,w163,w180,w197],[w96,w107,w131,w146,w162,w180,w197],[w96,w107,w131,w146,w163,w179,w180,w197],[w72,w96,w107,w146,w180,w198],[w72,w74,w96,w107,w146,w180],[w45,w72,w82,w96,w107,w180,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_8 : LevelN true n109_T 7 n109_d7_8 :=
  levelStep_fast (nl := 158) (nx := n109_x6) (hintWords 512 7 [0x5d84c0a130284c26,0x140a05028140a1c,0x200808020100804,0x280805028105204,0x200804040281a0d,0x100804020100804,0x100829020140804,0x140a22148140804,0xf2f0090e8745f77,0x7aee1d2a876ea27,0xc4c261a898021d,0x208d79040980626,0x1188c04040208c08,0x108c08230208c04,0x101046041181004,0x124524a148108c46,0xa41008020101008,0x1180846025e85227,0x101004020101004,0x200804041180846,0x21504a1392af64f,0x181004020101004,0x5f0520abd0044c08,0xf0021d008743a1d,0xf0aa1d0ede44e3c,0x154aa550f5ec3c55,0xf07807008743a5d,0x9c140f0381c1e07,0x70160abe0041c01,0x181029bf09efa45,0x16fa0a030185285,0x381c0e070140a05,0x100808020140a04,0x381c0e070381c08,0x140a04028140a05,0x140a05020100a04,0x200805028100a05,0x381d7f040101004,0x100804020101c0e,0x381005028100a0e,0x28160a040101004,0x2c140b0502c140a,0x28160405828160a,0x2c140a020101404,0x10160a05828160a,0x28080405010140b,0x140a04028140a05,0x140805020100a04,0x200808020200805,0x10080402010080f,0x101204020cd5804,0x140804020140804,0x50082f560100804,0x24080402014082f,0x140b32148140804,0x5204]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_9 : List (List Nat) := [[w52,w72,w82,w96,w107,w146,w197],[w72,w82,w96,w107,w145,w180,w197],[w87,w96,w107,w146,w180,w197],[w72,w96,w107,w146,w193,w197],[w52,w72,w96,w107,w146,w197],[w96,w107,w130,w146,w163,w180,w197],[w45,w82,w96,w107,w163,w180,w198],[w52,w82,w96,w107,w146,w163,w198],[w45,w74,w82,w96,w107,w163,w180,w197],[w52,w74,w82,w96,w107,w146,w163,w197],[w74,w82,w96,w107,w145,w163,w180],[w74,w82,w96,w107,w146,w162,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_9 : LevelN true n109_T 7 n109_d7_9 :=
  levelStep_fast (nl := 158) (nx := n109_x6) (hintWords 512 7 [0xa408045583d5aab,0x2bd563b572ac68ab,0x25562955aad56b0,0x2aefeaa55ac556ab,0x2ad56ab1483d62ab,0x2b1562914aad56ab,0x21008ac562b00804,0x2b00804020380804,0x100805028a40804,0x100829020105204,0x28160a058295804,0x2c140b0502c140b,0x2c160a05028140a,0x26d369b04a6c389b,0x2c145105029369b,0x246a9b4d824140b,0x2c140f0782b000a,0x29360a0503c140b,0x28140a05028160b,0x1c12072301c1007,0x100e04039180809,0x280e0a0481c0e04,0x201046040208d80,0x100846021188c04,0x118080a230201408,0x241408048200846,0x100804040101409,0x10140a021180808,0x2ad620904ac4080a,0xa41008042ac1e0f,0x2c554aa588a556ab,0x2c412b155ac412b1,0x25620958aad6209,0x2ac12ab07ac562b1,0x2a962ab55aad5609,0x2c412ab5582562ab,0x2c554ab58ac41209,0x100605018140a05,0x101004040100804,0x40005020281429,0x100806038080407,0x2c160a000041406,0x4080400acc0804,0x100804028100801,0x104e040201302b5,0xbc0829020100805,0xa40a2702010083e,0xbc4e29020140b33,0x1156b75b2ac0827,0x2ad56b85c2ac5204,0x2ad56ab14aac52ab,0x5fd54ab558f94eab,0x2ad56ab1483d70ab,0xa5562914aad56ab,0x2b054ac01ae170ab,0x60a6827178515804,0x2e468af55801542f,0x60d562955ae162b1,0x1158040201158b0,0x6c08044201158ac,0x140a29020100804,0xa40804148100804,0x383a26020115804,0x7558ac1a8983a1d,0x743a1e0f0d1361d,0x283a1d13876ea1d,0x2c141d0ee106a1d,0x743b350f028141d,0x6083a1d1a8743a1d,0x3a1e562b3061e]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_10 : List (List Nat) := [[w71,w74,w82,w96,w107,w146,w180],[w45,w74,w82,w96,w107,w163,w180],[w52,w74,w82,w96,w107,w146,w163],[w96,w107,w122,w146,w163,w180,w197],[w74,w96,w107,w146,w163,w193,w197],[w74,w96,w107,w146,w162,w180],[w74,w96,w107,w122,w146,w163,w180],[w71,w74,w96,w107,w146,w180],[w74,w96,w107,w146,w163,w193],[w52,w74,w96,w107,w146,w163],[w45,w69,w82,w96,w107,w163,w180,w197],[w52,w69,w82,w96,w107,w146,w163,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_10 : LevelN true n109_T 7 n109_d7_10 :=
  levelStep_fast (nl := 158) (nx := n109_x6) (hintWords 512 7 [0x746b840e8d53635,0x743a0e0e89958ac,0x743c1e562b06a26,0x743a3f0edd83a1d,0x743b360f028141d,0x6183d850e8743a1d,0xa80804560103a1e,0x100804028100804,0x130eac020100805,0x14082fc28104e04,0x140804148100804,0x2ac5204028166e29,0x2ac5204022ac1ebb,0x2c30cab14acd56b8,0x2ac52ab14aad56ab,0x2ad56bc5caad62ab,0x2ad56ab558a41eb1,0x984cab148a556ab,0xa8140a018140605,0x4000a13028160f,0x34040b0382c0805,0x1808040301c1a02,0x1000260082c140b,0x140b05e20160b,0xa150008c00,0x281207050101446,0x10080a03858140a,0x20140804010080a,0xa4540a052c41446,0x28084602028140a,0x28140a05624140a,0x2c14040501014bd,0x620160a0582c140e,0x2c140b0502c160a,0x2c160a05828160a,0x3c140a0502c140a,0x743a1d13876581d,0x28160b0582c141d,0x743a350f028141d,0x281e0a0582c1435,0x2c160a0783c1589,0x28141d050281e0a,0x2c4c0a05828140a,0x98160bc502c1626,0x281426028980a26,0x2c0805028101e2a,0x281a0b0682c160a,0x2c160a13010080f,0x28160b0502c160a,0x2c140b0502c140b,0x38160a05028140a,0x2b140b0502c160a,0x28160a05828160b,0x4b43a0f05028140b,0x743a1d0e8747e1d,0xd43a1d1a878140a,0x3c1e0f0562c140f,0x118140805074140a,0x288c0414828540a,0x297a0a0562c1404,0x20104605010080a,0x108c46020201046,0x10084605118100a,0x2fc1404231180808,0x11808080782014bf,0x100804040101404,0x3d620a020101408,0x21560f07aad620f,0x2c452ab558a41008,0x2ad620f58ac572b9,0x2c556b114ac41eb1,0x2c41eb15883d6229,0x2ad56ab14aac54ab,0x2ac52b155ae562ab,0x2c562b95cac452ab,0x2b0060301ac572ab,0xc0c64b87aac,0x31aab5886562b9]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_11 : List (List Nat) := [[w69,w82,w96,w107,w146,w162,w180],[w45,w82,w96,w107,w111,w180,w197],[w82,w96,w107,w111,w180,w197],[w44,w82,w96,w107,w163,w180,w197],[w82,w96,w107,w112,w163,w180,w197],[w45,w82,w96,w107,w162,w180,w197],[w45,w82,w96,w107,w163,w179,w180,w197],[w82,w96,w107,w145,w163,w193,w197],[w82,w96,w107,w146,w162,w193,w197],[w52,w82,w96,w107,w145,w163,w197],[w52,w82,w96,w107,w146,w162,w197],[w55,w82,w96,w107,w146,w162,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_11 : LevelN true n109_T 7 n109_d7_11 :=
  levelStep_fast (nl := 158) (nx := n109_x6) (hintWords 512 7 [0xd44c1d133043a26,0x743c1e1a0744020,0x80401f0ede43e1d,0x283a1dc70d43a0a,0x765e2105028420b,0x743a35100743a20,0x8442ac566343d8c,0x100804048100804,0xe0d404020b40804,0x10080417810d404,0xb408ac022d40804,0x100804048100804,0x105a2d9c0a45a04,0xd4d58f0a0500829,0xcc083b020a408c2,0x10080419ab008c3,0x61d5804c0ad40804,0x2b076c435311886a,0x3140804352b0d433,0xec76ac561a96aac,0x3118c046201076ac,0xcc08ac560ed6aac,0x2b15833560cd8c04,0x1008b5022b320ac,0xc06040200d9004,0x2b00804020a40804,0x21008ac020180c33,0x105a29020100804,0x2b002841aab15829,0xd94ca5609d58c9,0x31994ac02ab04e03,0x2b15833562b158ca,0x2b158ac020100c06,0xe012010497412c6,0xe1581d0e8e00201,0x2b158c6630cd5814,0x644125dbb8246235,0x4c304270a0532414,0x9c28142a9567a55,0x154aa552a954298c,0x19580613e4c8a2f,0x6540b949f2b00c06,0x1008041b8132629,0x100804000119004,0xa46e04023340804,0x804000dc6f41,0x107604020a40829,0x783c27139180804,0x243c1ebd9743c1e,0x6599e1e03b403c09,0x1c0e1e0481c3c1e,0x783c1966878141e,0x783d422a87b120a,0x783ccf0f0792c1e,0x154aa1e2a954aa1e,0x1284e270f078763b,0x180c04020783c51,0x154c8148a5ac29,0xa452aa550a45229,0xa45200148a40029,0x3d8cc655aac763b,0x3198c1e0f2441e91,0x174ba096bb5daed7,0x6615f9758b41b009,0x2a970b104ac55eaf,0x154aa0f58e0d5419,0x2e15eaf6c35daeaf,0xec76552a954ab8d,0x9c6a0a228d18cc6,0xd44e35058d41425,0x35c6855562b04c26,0x24ba5d048c46ad7,0xd73435cc829a0dc,0x3c140a0782c1435,0xd5b8351a8d4aa55,0x154aa551a954aa35,0x6331958ac]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_12 : List (List Nat) := [[w82,w96,w107,w159,w163,w180,w197],[w82,w96,w107,w146,w167,w180,w197],[w96,w107,w146,w167,w180,w197],[w82,w96,w107,w146,w162,w179,w180],[w96,w107,w146,w163,w180,w187,w197],[w82,w107,w146,w163,w180,w189,w197],[w82,w96,w107,w146,w163,w180,w192,w197],[w96,w107,w116,w146,w162,w180,w197],[w96,w107,w116,w146,w163,w179,w180,w197],[w96,w107,w139,w146,w163,w180,w197],[w96,w99,w107,w146,w163,w193,w197],[w60,w69,w96,w107,w146,w162,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_12 : LevelN true n109_T 7 n109_d7_12 :=
  levelStep_fast (nl := 158) (nx := n109_x6) (hintWords 512 7 [0x1040041209048241,0xa40c41209048241,0xc8210018188344,0xa48206030188241,0x1188206562b06806,0xd1703420ab15806,0x76f01d0e8748234,0x7416330e8743a32,0x1a44c1d0e8783a1e,0x743b45c20983a1d,0x743a1d0a0743a1d,0x66f3226cb87b221d,0x743a1d130743c1d,0x51a621d0f079361c,0x743a1d0e8cade1d,0x743c1d19874281d,0x6384c1d348983a1e,0xcb24140e8503a32,0x7b2c1e689a46469,0xd44c69130d730d1,0xcc3a140e9a4299a,0x74d2350e8783ad1,0x3443c1e688503a26,0x706a1d348981635,0x78d2260f671a20b,0x85261ebe8783c1e,0x783d9c1a8780e21,0x7b3a850f0841607,0x1c1e215282c421e,0x843d4710a440ea5,0x35c3c1e1a8843c96,0x64daea5528783d9e,0x8558ac6b879af9f,0x78421e1a085ae21,0x2994c1e1335c3cd7,0x10e08018140605,0x18100643e800085,0x180c03058d10a04,0xd004070101d58ac,0x390a0642a173a85,0x280804530100c04,0xc0804008140208,0x194c06530201003,0x2c1408040290e08,0x2b34349438232887,0xd00c081a0190eac,0xd158ac02a1c0a05,0x5f94c871a0d33cb8,0x21408850782c1a97,0x16934805a174404,0x133e05020d10f95,0x74021d008740201,0x4021f0f875341d,0x74bc5e2f1783a1d,0x1d341d038743a1d,0x4020a0e81c0e0f,0x14009cd1a6d340a,0xc03a3030280c00,0x384020a008040601,0x1002010782b480a,0x81607008040a01,0x100206008340401,0x40203000040206,0x118964b00118000a,0x691c24b000000046,0x288c0404800960a,0x101407050280e04,0x1014b1000001404,0x80400a050281404,0x803e20100804020,0x28401d10074401f,0x7c4020108804220,0x8440200e8804020,0x803a20100803e20,0x7c3e1d]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_13 : List (List Nat) := [[w60,w96,w107,w146,w162,w193,w197],[w52,w60,w96,w107,w146,w162,w197],[w55,w60,w96,w107,w146,w162,w180],[w60,w96,w107,w146,w162,w179,w180],[w60,w107,w146,w163,w180,w189,w197],[w60,w96,w107,w146,w163,w180,w192,w197],[w45,w96,w133,w146,w163,w180,w197],[w96,w107,w123,w133,w146,w163,w180,w197],[w96,w107,w123,w146,w163,w180,w197],[w30,w96,w107,w133,w146,w163,w180,w197],[w96,w123,w133,w146,w163,w180,w197],[w30,w96,w133,w146,w163,w180,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_13 : LevelN true n109_T 7 n109_d7_13 :=
  levelStep_fast (nl := 158) (nx := n109_x6) (hintWords 512 7 [0x7812d0680252c96,0x1dc80767b3c0e1e,0x12c14cd66829c807,0x792c1e2597a965e,0x394bc1f0fb3d9e96,0x3d38e77333cbc5e,0x84425e72a441e91,0x36012d068025aed7,0x2a962b157abd625d,0x2bdaed82f17962aa,0x178bc1f0fabd5ed7,0x806a0a1a829cce9,0x8442022f0040220,0x37012d068025d435,0x281e0a1a8d4145d,0xd46adc2f1781e0a,0x178bc5e1a8d46a35,0x852621d18844221,0x844207108d4421e,0x852221108844221,0x8443701083c4221,0x69442201a8852c21,0x39c43a6108844021,0x846a021ab5c4221,0xc06030400c4221,0xc16030180c0606,0x21c0c00018000001,0x6940202018140603,0x2140c060180c0402,0xc0c0501814060f,0x180c05006980c05,0x140a05028140c05,0x582c2d168145a05,0x2010060783c5a2d,0x140a0f168985a06,0x140a2d028140a05,0x5d0eef7721cc205,0x1c85a05030140a05,0x100805078200a87,0xc0a03020140a87,0xa04028000a04,0x100804020140c04,0x1c0402020100829,0x180800040100806,0x100a04050040204,0x140a0443bc5e005,0x100a04439d81e16,0x140a06028180a87,0xb40a2d028140a05,0x20102d0303c5a16,0xb44c2d078185a08,0x21ce42d028140a0f,0x21de2f0028b40a2d,0x140a05030180af0,0xb42c16168b40a2d,0x1810080303c1e2d,0x140a05078b44c2d,0x140a05168140a05,0x1dc8777bb90e76]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_14 : List (List Nat) := [[w96,w107,w113,w146,w163,w180,w197],[w45,w84,w96,w107,w163,w180,w197],[w45,w67,w96,w107,w111,w146,w180,w197],[w45,w96,w135,w146,w163,w180,w197],[w96,w135,w146,w163,w193,w197],[w96,w107,w125,w135,w146,w163,w180,w197],[w96,w107,w125,w146,w163,w180,w197],[w61,w96,w107,w146,w163,w193,w197],[w52,w61,w96,w107,w146,w163,w197],[w69,w96,w107,w120,w146,w162,w180],[w96,w107,w114,w146,w163,w180,w197],[w96,w107,w120,w146,w162,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_14 : LevelN true n109_T 7 n109_d7_14 :=
  levelStep_fast (nl := 158) (nx := n109_x6) (hintWords 512 7 [0x600018000000,0x3000000000,0x400020000000,0x8020000007,0x3c5e00a000040006,0xc0600018240804,0x3c1e04020100a04,0xa04078100c06,0xa40830180000804,0x81e041c011deee,0x280a05020d45a2d,0xb40a2d0582c0a05,0x140a0a05028142d,0xd40a05028b40a05,0x20964b0412c9635,0x118960a259189646,0x12c964b0512c8c4b,0x28964625e9c964b,0x2896080412d7e4b,0x28964b2592c104b,0x118140a040297e46,0x28140a0512c960a,0x94144b25894140a,0x1414082592c100a,0x10020102e9c5a0a,0x10000b0000c0a03,0x100201148100805,0x1808040301c0402,0xd40804050000204,0x1180046000000835,0x108c04020100004,0x1180004020100807,0x2ac8c042592c1404,0x2ac0cf47a0280804,0xab020105206,0x2c5620014aac00ab,0x2a9560058ae556b1,0x3c1eb158aad56b1,0x2c3e200f8803e1f,0x983e260f87c3e1f,0x7c4c1f0587c161f,0x803e200f8804026,0x7c3e1f10080161f,0x283e0b0f8983e1d,0x1087c141f,0xc0003,0x600,0x100007000080004,0xd41400008000c00,0x2283e1fa607c3e35,0x99121f0f8383e1f,0x9b501f0587c4c1f,0x7c3e260f8983fa9,0x7d141f4507c160b,0x7d148a0f82c3ebe,0x7c4c1f1307d140f,0x3c3e0b3487cd226,0xd46a0b078983e26,0x3c160f7bbdc1e0b,0x1e0b]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_15 : List (List Nat) := [[w45,w83,w96,w107,w163,w180,w197],[w83,w96,w107,w146,w163,w193,w197],[w52,w83,w96,w107,w146,w163,w197],[w45,w69,w96,w107,w146,w162,w180],[w69,w96,w107,w146,w162,w193],[w52,w69,w96,w107,w146,w162],[w69,w96,w107,w146,w162,w168,w180],[w69,w107,w146,w162,w168,w180],[w8,w69,w96,w107,w146,w162,w180],[w8,w69,w107,w146,w162,w180],[w69,w96,w107,w146,w162,w170,w180],[w45,w46,w96,w107,w146,w180,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_15 : LevelN true n109_T 7 n109_d7_15 :=
  levelStep_fast (nl := 158) (nx := n109_x6) (hintWords 512 7 [0xc06000182c0804,0x2c1404020100a04,0x101404020100c06,0x100800020100005,0xd45204168b40804,0xa40046000000835,0x2fc0804000000004,0x100809038100816,0x100846020100804,0xa4000014d34100a,0x10080a020105204,0x19e8f4050100804,0x180c04020a40c0f,0xa452005580000ab,0x597229588000000,0x2ad56b104ac452b9,0xa4000007ac452aa,0x2c556ab58ac56229,0x744026130801e0f,0x7c3e1d0e8744020,0x286a35d50d47e0a,0x1c1dc2105028420b,0x35dde351a8d51289,0xd46a35c622a9cd7,0x22914350e87c3a1f,0x7ce0190f8d46a8a,0x3d03e1f4487d121f,0x583ea90507de81f,0x3f8141f053f83e0a,0x79141f0fd3c3e1f,0x7b561f0507c3c1f,0x7c3e0a0f8783fac,0x283ebe0fa283e8a,0x29e8f40503c1e0f,0x28140a7a02814ff,0x7c1e211083c3e0a,0x2281e0f1087c3e21,0x841e21078841e21,0x2243e1f3803c3eb1,0x3c3e0f0f87c1e1f,0x7d620f0f83d621f,0x7e001fc687c3e1f,0x7c3e0f0783c3eb1,0x2c43ebe0fa283e8a,0x7c40205883c1eb1,0x8040203482c4020,0x801620100384020,0x806a200f8803e21,0x2c400b050804035,0x844021100804101,0x7c3e1f100803e20,0x8041ad100d4161d,0x804220058d4401d,0x2c41a80f8804021,0x28400b1002c401f,0x2c402005828400b,0x8440211002c4020,0x7c161f1a87c6a1f,0x283e1f100803e0a,0xd4160a078843fab,0x8040691a82c140b,0x2c420a050846a35,0x84420a05086020b,0x281c0b0e8804220,0x743a1f0eeb83e0a,0x281421100803a1d,0x2c400b130741621,0x76a21d0f02c1620,0x80141d0e8743abe,0x28141d05082020b,0x74160e0583c3c1e,0x743a1d0eaf83a69,0x78140a0e82e020b,0x28160b056a4160a,0x28140a0502c140b,0x743abe05028140a,0x297c0a0582c1435,0x2c160a0783c15ac,0x28141d050281e0a,0x2c16be1402c140a,0x2c40695f02c400b,0x74160b0782c160b,0x283e355f0803a20,0x2f97cbe05028141f,0x28421f0f8746a1d,0x381c0e83828420a,0xe212388482c1508,0x28140f048261435,0xd41c0e07418140f,0x63e155204824160a,0x42a150a048d41235]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_16 : List (List Nat) := [[w46,w96,w107,w146,w180,w197],[w96,w107,w138,w146,w163,w180,w197],[w96,w107,w146,w166,w180,w197],[w45,w96,w107,w146,w162,w179,w180],[w45,w96,w107,w146,w163,w180,w189,w197],[w45,w96,w146,w163,w180,w192,w197],[w96,w107,w146,w162,w168,w193,w197],[w8,w96,w107,w146,w162,w193,w197],[w52,w96,w107,w146,w162,w168,w197],[w8,w52,w96,w107,w146,w162,w197],[w55,w96,w107,w146,w162,w168,w180],[w8,w55,w96,w107,w146,w162,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_16 : LevelN true n109_T 7 n109_d7_16 :=
  levelStep_fast (nl := 158) (nx := n109_x6) (hintWords 512 7 [0x28160a05828160a,0x28140b0502c140b,0x428120b05828140a,0xd46a35c80d4130a,0x2c140f050281e35,0x26140985024140b,0x2c140f0782a140a,0x281e0a0503c140b,0x28140a05028160b,0x404030180c0603,0x180c0003,0xc0a050180c0803,0x3404030182c0403,0xc02030300c0c03,0x43a1c09010040601,0xe070141a8d42809,0xd5f50f87be87038,0x43813aa1abe9f6fa,0x261c09870261c09,0x438130e870261d0e,0x261d0e87438130e,0x3e86afa87c3df409,0xd5f50f87be86afa,0x6bdf40b1abe9f40b,0x84421e87bedf50f,0x4400e9349a592c1e,0x8416071a8d75e35,0x1c1e216b8850a85,0x64d295510a440e91,0x25926916bb5f60d7,0x6c5ae94888d52c93,0x35c6ad76ba51aed7,0x35daed748b5d22d7,0xc0604040181602,0x101356ca02c0238,0x21d2e060321f6005,0x190e0b050d5de0a,0x2c0a05030182e0f,0x654160a1abb8140b,0x21d0fb2ab05d0e87,0x6c5dcef438140bb3,0x12d0e1743a5ddeef,0x799ecf25826be09,0x7c14070381c3c07,0x24120904eac141f,0x33c12cf048241e09,0x33d9e9667a5b68d2,0x1c0f16520243c1e,0x7c3c706687c1516,0x780e07524582c0a,0x24121e0f6d4121e,0x78121e678792c1e,0x1c19a1e050780e07,0x580121e548283c1e,0x783c07678783c1e,0x27580a0f0781407,0x144121e0f024121e,0x3c1e0f0483c3c1e,0x2bd5e0904884420f,0x2c562b158b696209,0x24120907ac43e1f,0x3695e09578241209,0x255eaf6babdafb6,0x1c1541f5883c12da,0x3c1e0f07ac43eaa,0x24120904ac5620f,0x2c412da57b5daeaf,0x3d620f551c1551b,0x2bc12090783c3c1e,0x46d62b104b6962af,0x3c12090483d620f,0x4020b10028400a,0x28e02005828040b,0x2412211082c1620,0x2814690502c6a35,0x2412090482c160a,0x6dcd235058d41209,0x1a416351a8d46a35,0x2cfa0a07828140f,0x28140b0502c1670,0xd46a35048241209,0x3c140a0782cd235,0x24160b05828fa0a,0xd412090782c160b,0x2c160a059a41435,0x1209]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_17 : List (List Nat) := [[w55,w96,w146,w162,w170,w180],[w47,w96,w107,w146,w163,w180,w197],[w96,w107,w110,w146,w163,w180,w197],[w64,w96,w107,w146,w163,w180,w197],[w49,w96,w107,w146,w162,w180,w197],[w96,w107,w141,w162,w180,w197],[w96,w107,w146,w162,w168,w179,w180],[w96,w107,w109,w146,w162,w180,w197],[w8,w96,w107,w146,w162,w179,w180],[w96,w107,w146,w162,w170,w179,w180],[w96,w107,w146,w162,w180,w189],[w96,w107,w146,w162,w180,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_17 : LevelN true n109_T 7 n109_d7_17 :=
  levelStep_fast (nl := 158) (nx := n109_x6) (hintWords 512 7 [0x28160a05828160a,0x2c140a05828140b,0x28160b0502c160a,0xd46a351a828140a,0x2412090502c160a,0x2c140f050281e09,0x3c120904824140b,0x28120b0583c140a,0x24140a04828140a,0x1006030000c0600,0x400038000a00,0x4000a000100006,0x100000c0600,0x180c064f27c0000,0x180c060280c0c03,0x200c08028140c05,0x1c0c05018100c06,0x180606030180402,0x1802060503c0c06,0xc060304018ca64,0x140a03018000600,0x80602018100603,0x180603040180603,0xc00030080c0203,0x80200000400003,0x26802010e804021d,0x1c3a0903a683a1d,0x43e0a0781c0e0f,0x4020b0507c020e,0x2412090f87d349a,0x29370a4048241209,0xcc0372b8da4023b,0x46601560046a01,0x1a4020100c5402c6,0x6e877b91deb40201,0x6d22a3b560ec76ac,0x4d201566d98c3b,0x2b0666919ab36eac,0x558c68ac558c33,0x2b18cac5a2b00269,0x776ac348cd58c6,0x846b7310ab0d201,0x804221108840e21,0x6e04221498844220,0xd416d910c5843bc,0x35c4296108877621,0x2c040b1082c6a21,0x804320108804221,0x84420f108841621,0x743a21108852221,0x1f4783c0081c020b,0x24123c048743bae,0x2412090f6d43c09,0x2402071e0743a3c,0x1f4140f0381c1e07,0x24160a8b8041c01,0x6f43c07039f77a1c,0x846a1e4b079261e,0x2c1720058784221,0x2940e0f10a941621,0xd43c1eb50852207,0x294161e038844207,0x781e0f0f02f7ca5,0x783c0b0582c160b,0x2441e0bdf8843c21,0x1c0e930382c6a93,0x25926934982d2607,0x2d260b4883d2635,0x24416931082c160b,0x1d262105884160b,0x48c160f10a4c0e91,0x833c1e1007c401f,0x803c2005e94401e,0x8240211003c2c21,0x7dae1f0582c400f,0x783e0b0fefc3fb0,0x5b0401f0b0843f20,0x2c6ad705f003e20,0x70443200f0782c21,0x7843c36b88041c2,0x71041251002c420b,0x8040160b03c421c,0x252d69449c80420e,0x2f4cd76be7d2893,0x2150a160782f7dbc,0x7190b6c42f141e91,0x6c528936ba5127c7,0x24c160b49a4c160b,0x3d280f49a510a0f,0xd5ae0b0582c1616,0x3d2285428581e0b,0x2450a0b6ba150bc8,0x2d2285058581e0b,0x215288507a14d327,0x24c2c0e]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_18 : List (List Nat) := [[w54,w96,w107,w146,w163,w180,w197],[w96,w107,w143,w146,w163,w180,w189,w197],[w96,w107,w143,w163,w180,w189,w197],[w25,w96,w107,w163,w180,w189,w197],[w96,w107,w108,w146,w163,w180,w197],[w94,w96,w107,w146,w163,w180,w192,w197],[w68,w96,w107,w146,w163,w180,w192,w197],[w68,w96,w107,w146,w163,w180,w197],[w96,w107,w144,w146,w163,w180,w192,w197],[w96,w107,w144,w146,w163,w180,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_18 : LevelN true n109_T 7 n109_d7_18 :=
  levelStep_fast (nl := 158) (nx := n109_x6) (hintWords 512 7 [0x1006030000c0600,0x400038000a00,0x8000003c0c00,0x684060300004000a,0x4a93c00000000000,0xc109e4f7013e9e,0x2c0205530180634,0x21f82870180d0a06,0xc06030300c0634,0xc00000000c0203,0x140687428180003,0x804030180b9201,0xd006060100b8401,0x40601018180603,0x190a0043a1c0603,0xc0606018d00687,0x18040603,0x80603010000603,0xc0c020170c0202,0xc02030300c0687,0x180606030180601,0x140a06028180a03,0x180806030200c08,0x180c020101c0c05,0x180203050180c03,0xc1e850302cca64,0x188dc5930150b6d,0x21406060283d0a06,0x603018038c06,0xc08030280c0003,0x200c03018080602,0x40601018180603,0x364000180c0003,0xb8e01013d40c00,0x3d0a87d98190e02,0xb45a04e40110a05,0x5a04018140604,0xa4080414818000b,0x180e02010100804,0x100c04000200804,0xf1780280001]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7 : List (List Nat) := ((((n109_d7_0 ++ n109_d7_1) ++ (n109_d7_2 ++ n109_d7_3)) ++ ((n109_d7_4 ++ n109_d7_5) ++ (n109_d7_6 ++ (n109_d7_7 ++ n109_d7_8)))) ++ (((n109_d7_9 ++ n109_d7_10) ++ (n109_d7_11 ++ (n109_d7_12 ++ n109_d7_13))) ++ ((n109_d7_14 ++ n109_d7_15) ++ (n109_d7_16 ++ (n109_d7_17 ++ n109_d7_18)))))
theorem n109_l7 : LevelN true n109_T 7 n109_d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n109_l7_0 n109_l7_1) (LevelN_append n109_l7_2 n109_l7_3)) (LevelN_append (LevelN_append n109_l7_4 n109_l7_5) (LevelN_append n109_l7_6 (LevelN_append n109_l7_7 n109_l7_8)))) (LevelN_append (LevelN_append (LevelN_append n109_l7_9 n109_l7_10) (LevelN_append n109_l7_11 (LevelN_append n109_l7_12 n109_l7_13))) (LevelN_append (LevelN_append n109_l7_14 n109_l7_15) (LevelN_append n109_l7_16 (LevelN_append n109_l7_17 n109_l7_18)))))
def n109_x7 := toC16 n109_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_len7 : 226 = n109_d7.length := by decide +kernel
def n109_d8_0 : List (List Nat) := [[w39,w96,w136,w146,w163,w180,w197],[w82,w96,w107,w136,w146,w163,w180,w197],[w82,w107,w136,w146,w163,w180,w197],[w60,w96,w107,w136,w146,w163,w180,w197],[w60,w107,w136,w146,w163,w180,w197],[w93,w96,w107,w136,w146,w163,w180,w197],[w67,w96,w107,w136,w146,w163,w180,w197],[w95,w96,w107,w136,w146,w163,w180,w197],[w69,w96,w107,w136,w146,w163,w180,w197],[w45,w96,w136,w146,w163,w180,w197],[w96,w136,w146,w163,w193,w197],[w96,w107,w126,w136,w146,w163,w180,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l8_0 : LevelN true n109_T 8 n109_d8_0 :=
  levelStep_fast (nl := 226) (nx := n109_x7) (hintWords 512 7 [0x441805000140a00,0x140a00028000a05,0x141000030000400,0xc0001000140005,0xc0a03028141805,0xc0c030100c0405,0x140601018040606,0xc04030100c0a03,0x40601018180606,0x140c05010080a03,0x180a01008140c05,0x4052c0e0081002,0x141006008183802,0x140a22028000a05,0xc0623118140005,0x240a02120080a05,0x140a06028200d2d,0x165f2e028044a01,0x145205028140a05,0x140605158140629,0x200a1c028700a2c,0x166005138141005,0x226205110140a05,0x140604110201008,0xd066150200c0a05,0xd41004020206634,0x180c050e0d44c26,0x240a050e4cc0b32,0xe07009148140a29,0xe838051c8b00a23,0x200a0802cd03805,0x166f3602cd44e05,0x144405110a40a05,0xa444299c0ac4429,0x227208110205222,0x885222148884408,0xa40a05028ac0a29,0x22743c0e070782c,0xa67a2713cf27608,0x4f8523a028a40a3a,0x167e29158141005,0x7010081e0ac0a29,0x504741c13872803c,0xc0603018204e08,0xc0a000180c0a00,0xc06050180c1203,0xc0a030280c0639,0x180606018080602,0x1400030080c0203,0xc0603018140003,0xc04050180c5805,0x40606018180602,0x1400030000c0203,0x100600005080c00,0x806050280c0615,0xc0c030300c0403,0xc0401018040601,0x240a00018140009,0x1406030280c1203,0x8062216014180c,0xc0c030300c0403,0xa05000040601,0x8002b148000a39,0x50cae391c8007200,0x2001c8187200,0xac0a05018b05239,0x180602018080605,0xc02030080c0c03,0xa40a06028080429,0x80c05008045206,0x80202a20f0045c,0x180c5c030040c5f,0xc06311840c00,0x180a06318180c0c,0xc0609010080c05,0x180a06320180206,0x180606028180c06,0x200a05030140606,0x140c05030181006,0xc0c060b0181e06,0x3c1e06018181006,0x200c65320184c06,0xc10000180c0603,0xc1203018200003,0xc060f0180c1003,0x80608018140608,0xc02030300c0403,0xc0603018000601,0xc030180c0608,0x1006005140003,0xc04030280e8c00,0xc060f0300c0602,0xc02030080c1006,0x201010041006,0x14cc01008000a01,0x40402028040a01,0x40603030140206,0x40a01008040205,0x140205018040203,0x14ce08040201005,0x41a01050040a01,0x40201008280208,0xc0603018040201,0xc18000180e8e00,0xc060e0180c1603,0xc0a030600c060b,0x180602018080748,0xc00030080c0c03,0xc06039800c0603,0x29200018000203,0x14074b000029406,0xc0c030100c0403,0xc060b0080c0606,0x404050080c3201,0xe05a0502808054c,0x140a05028e00a2d,0xb4282b0a0e05a05,0xf05a601c0b4180c,0xe0102d0405c5b4d,0x30180c1c0b44a2d,0xac0a059c0ae6205,0x147805360145605,0x5240a2502d140a17,0x145605028169c2d,0x5e9e3c361b0782d,0xb6a42512d46a017,0x145a05168145a05,0x5c2e3c028b40a2d,0x180d82512d4c786c,0x30180c0b8942f54,0x2287420413a7208,0x201062040901024,0x556940812820c408,0x904824125588e47,0x55c2c6204020c462,0x904824125604a25,0x944b59310201062,0x568486204020c44e,0x941062120904a25,0xa40a29028a40a08,0xa41229018140622,0x58290180c5229,0x140a0500088182d,0x5385a22110b40a05,0x140a2211554e422,0x2404020480c0605,0x4035b030201006,0x10060515814075c,0x12ba3c399cc7881,0xeac02713d7ebc04,0xeac42bb08180c3a]) n109_cfg n109_l7 n109_len7 rfl (by decide +kernel)
def n109_d8_1 : List (List Nat) := [[w96,w107,w126,w146,w163,w180,w197],[w29,w96,w107,w136,w146,w163,w180,w197],[w96,w107,w132,w136,w146,w163,w180,w197],[w32,w96,w107,w136,w146,w163,w180,w197],[w96,w107,w134,w136,w146,w163,w180,w197],[w96,w107,w134,w146,w163,w180,w197],[w33,w96,w107,w136,w146,w163,w180,w197],[w33,w96,w107,w146,w163,w180,w197],[w96,w107,w136,w142,w146,w163,w180,w197],[w96,w107,w136,w145,w146,w163,w180,w197],[w96,w107,w136,w146,w162,w180,w197],[w96,w107,w136,w146,w163,w179,w180,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l8_1 : LevelN true n109_T 8 n109_d8_1 :=
  levelStep_fast (nl := 226) (nx := n109_x7) (hintWords 512 7 [0xb40a04148144405,0x140809020140a0c,0x14e6050a8100a15,0x9c0b46020100a3c,0x144429048129605,0x144405020140805,0xa44429110a44404,0x885222110104404,0x2c0839408104429,0x10163c068101a73,0x3c080802020080f,0x58c1c040709c1604,0xe80a04028e8080b,0x10560402012c804,0x10782b028100b65,0x1cc4e27b30f0e604,0xc060413812ce3a,0x140603028000674,0xc48020180c4403,0x18060601da00403,0xc00030080c0203,0xc58290180c0603,0x18002d0000c0003,0xd0204018000156,0xc0403012180a03,0x40601018180606,0x180c61030080203,0x4e80c06018180606,0x1880c610000c0606,0x1840c08030200c00,0x180c0631018c34f,0x1ad206028181006,0x40c03018240402,0x3c0c8703574c806,0x182e06018182c06,0x1832060783c0c03,0x1b806030b818ca64,0xc1003018200003,0x8060201da80605,0xc02030080c0c03,0xe76030180c0600,0x2a000018000603,0x21c075e00000c406,0x1806030100c0403,0xc02170300c060f,0x404010b8180601,0xc0203008040267,0x60300cf00201,0x544ce01338140001,0x19c026733d5cee67,0x40a01ad8380201,0x200206008080409,0x46a01af80c0606,0x28020f00834020a,0x40601128040601,0x4ce0603004020b,0x41801058040267,0x46a011a82c0205,0x28020f0082c020a,0x2c0201128040201,0x28120133804160a,0x2c14673399cce0b,0x3c14670503c140b,0x2c140133804140f,0x4160a02804160a,0x2c140b0082c1435,0x281001058281601,0x28160b0083c020b,0x3c140a07828160b,0x28140a05004020a,0x2c14010082c140a,0xc140f00804160a,0xc07470000cde03,0x8076b01814060e,0xc0c030300c0403,0xc0603018000601,0x2a40001800073d,0xd4076000002b006,0xc0c030100c0403,0xc060b0080c0606,0x8056c008084a01,0xd100b001bc1603,0xd4160b01814160b,0x81603058081603,0x2c06080302c060b,0xc000b058041e06,0x80635018d40600,0xc0c030300c0403,0x11000018040601,0x28000a000080088,0x200078180088,0x280c0a01008140a,0x181401008280c0a,0x5b4160b050081402,0x40c0b0102c0202,0x180c06148181406,0xa40c030300c0c06,0x180a06030180d3e,0x300c00b70191600,0x18c406458b45a06,0x400c03078180c06,0x181e06018400c06,0x1820050301ac804,0x180c06030580c0f,0x181e0f030180c10,0x80406040180c19,0x1900c01030180c09,0x1900c17030180c05,0xa40a290285c0c65,0x4c80605018145229,0xa0514a327e29,0x1e91a2d16a34008d,0xc1604ada351b59,0x10061b0da30361b,0x151805b2812c20b,0x3c140d068280835,0x281c0e0503c0804,0x181202010240201,0x40a05028181008,0x251c09128940a01,0x24120104806588e,0x2688011e0068133,0x4c801b8dc2de01,0x40225008040291,0x2391c09962391d4c,0x24120904d4d1c09,0x238135a3f2391c09,0x238028e008251c8e,0xd4783500d9ac48e,0x5c8d201058252401,0x244020f3202c0269,0x41601078052291,0x5b0020e008641c25,0x190123c1e026da0b,0x940201129912291,0x484825320252209,0x19222500806e664,0x1a8206030180c97,0x200c06018180606,0x5d00c97005512e06,0x1880c97030300c00,0x280c100359c0c06,0xc1606030181a06,0x1807760301aea06,0x180c06078180c0b,0x180c0b050180c17,0x1aee0503018320e,0x1940409010182e06,0x180c0632996e664,0x6030040c08]) n109_cfg n109_l7 n109_len7 rfl (by decide +kernel)
def n109_d8_2 : List (List Nat) := [[w37,w96,w107,w146,w163,w180,w197],[w96,w107,w115,w146,w163,w180,w197],[w38,w96,w107,w146,w163,w180,w197],[w39,w96,w107,w119,w146,w163,w180,w197],[w96,w107,w119,w146,w163,w180,w197],[w39,w82,w107,w146,w163,w180,w197],[w39,w60,w107,w146,w163,w180,w197],[w39,w69,w96,w107,w146,w163,w180,w197],[w39,w96,w107,w142,w146,w163,w180,w197],[w39,w96,w107,w145,w146,w163,w180,w197],[w39,w96,w107,w146,w162,w180,w197],[w39,w96,w107,w146,w163,w179,w180,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l8_2 : LevelN true n109_T 8 n109_d8_2 :=
  levelStep_fast (nl := 226) (nx := n109_x7) (hintWords 512 7 [0x104405028140a05,0x340a05058100a05,0x441605028140816,0x100a04040100a04,0x641c050282c0808,0x16f00b028140a04,0x140805028140a05,0x140a05028140805,0x140a05028140804,0xa44429020140a04,0x881004040101022,0x100a04110984c29,0x140804020100805,0x701004020200a04,0x10101c0e0984d79,0x5000000808,0x140005000140005,0x140a00028100a00,0xa00028000a00,0x5000140004,0xe40005000140009,0x7204000140a00,0x7204000e40039,0x1072001c8007239,0xa05058000a05,0x14080f0002c0a0d,0x141600028101000,0x14080b028380005,0x100804020100a04,0x7008044d0140805,0x5ecbe1c4e072f49a,0x2c0a0b058113804,0x280a0b05828ce0b,0x2c140b05014160b,0x28160a05828160a,0x2c14080502c1408,0x140a05028140a0b,0x14140b058280a05,0x28160b05014140a,0x2c160a028140a05,0x3c100a04028100a,0x2c160a0502c160a,0x2c1405050280a0a,0x28140a05028140b,0x28140b05028140b,0x140a,0x280005000141c00,0x1400028000a00,0x140a000002c1400,0,0xa00,0,0x240026000140005,0x140a00040001000,0x4c26be0983805,0x38000b000000000,0x140005058000a00,0xa00058001400,0x14160005828000a,0x2400880002c0000,0x11000028001600,0x1100a00028000b,0x280088058001e0f,0x2c00050582c000b,0x160a058006a0b,0x20140b0002c140b,0x2c160a078281600,0x28140f0502c160a,0x2c140b0282c1405,0x2c160a05028140a,0x28160a05828157d,0x140a0502828140a,0x140a05028140a0c,0x140a05028140a22,0x140a05028140a05,0x140a05028140a05,0x140a05028140a05,0x140a05028140a09,0x140a05028140a05,0x140a05028140a05,0x885222028140a05,0x201008040204429,0x700a22130985222,0x141005028140a05,0x140b7e028140a05,0x701008040200a05,0x20101c0e0984d7f,0x140005028001008,0xa05028000a39,0x140005000140005,0x240000028000a00,0x140a05028000000,0xa00028000a00,0x140005000140005,0x72001c8000a00,0xe400391c8007208,0x140a05028147200,0x140a05028140a05,0x73009a0e020109a,0x213808c097c389c,0xc0600001bc0000,0x8000a000140005,0x1400050000c00,1,0x980005000140000,0x1000040001200,0xa000180c0005,0x140000028000000,0x144c26c10983805,0xa06028180c05,0x180005028142010,0x580a0402814080f,0x102004028181e05,0x3c0a190283c0c05,0x140005148180c05,0x140a05040140a00,0x22c102d0022c0005,0x14122d4f0240a08,0x140a9f168985a05,0x2793c9f4f0200a08,0x100a8d028140a08,0x140a050d8b4000b,0x100a050202c0800,0x100805050141a0a,0x140a0a02838140f,0x140005000145205,0x11a0002816fc05,0x278120516a351a2d,0x153c08040b4122d,0x944a05168140a05,0x751d2c47024121d,0x5e83a350e8d43b79,0x24d21d34e0c161d,0x2443a910f03c3a0b,0x384a26058741e1e,0x5f4177c130383a19,0x251c0996238121d,0x77001d0e876fe1d,0x783a09c30770b84,0x983a25130743c1d,0x24128e0e8741382,0x2383c8e0f0241209,0x2391c0947098128e,0x783a9f0ea683a09,0x78121d130744a1d,0x61d3e120e0713e1e,0x1810080f0944c1e,0x34157b040401006,0x214000b030141408,0x2c0c00028200b88,0x5c14a60503c0ca6,0x18100a040381406,0x140005c08212e06,0x25c0097002994c00,0x2780a2d028b52e08,0x27d3c9e04a781208,0x201008132793d87,0x40981008]) n109_cfg n109_l7 n109_len7 rfl (by decide +kernel)
def n109_d8_3 : List (List Nat) := [[w82,w96,w107,w131,w146,w163,w180,w197],[w96,w107,w131,w146,w163,w180,w197],[w72,w82,w96,w107,w146,w180,w197],[w72,w96,w107,w146,w180,w197],[w81,w96,w107,w146,w163,w180,w197],[w82,w96,w107,w146,w163,w180,w198],[w74,w82,w96,w107,w146,w163,w180,w197],[w74,w82,w96,w107,w146,w163,w180],[w74,w96,w107,w146,w163,w180,w197],[w74,w96,w107,w146,w163,w180],[w69,w82,w96,w107,w146,w163,w180,w197],[w45,w82,w96,w107,w163,w180,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l8_3 : LevelN true n109_T 8 n109_d8_3 :=
  levelStep_fast (nl := 226) (nx := n109_x7) (hintWords 512 7 [0x140805028100a05,0x140a09148145205,0x700a051d0700a05,0x140a08028200b89,0x17198b028171427,0xa40a05028140a29,0x140a05028140a22,0xa40a04020100a05,0xa40808020231a04,0x105205028140a04,0x101033148d05215,0xa46a26130a41004,0x731c05148141005,0x145205028880a05,0x245205028304405,0x143805028140a05,0x9c0a08028200a1c,0x885205028171e05,0xa44429408a40a05,0x232008110205222,0x885222148884408,0xa40a05028144429,0x34520d0e02c5239,0x201008078a4163c,0x384e0b1483f2208,0xa40a2905e481c29,0x145205040145205,0xf03808040f00a29,0x23283a0e09c3993,0x142c050e0141027,0xa4661c148140a05,0x200805028146604,0x984c14198200804,0x140805028143835,0x101205028131205,0x101004028100a05,0x140a0b020200805,0x2c0a05028132a0e,0x140a059a0140b96,0x140805028140a05,0x140a05028100805,0x65c0805028140805,0xa73008020200808,0x100808020d44c26,0x140805cc8100a04,0x441604040101005,0x2c120b0482c0a0b,0x3c1608058441605,0x17340b0582c220b,0x140a05028240b2d,0x141c0b040141005,0x20121402814120b,0x241c0bce03c119b,0x141605040141e0b,0x2c160e0402c160e,0x133a0b058100a0b,0x100a0b02024160b,0x2c08160582c140b,0x1016040882c160a,0x2c14080202c0808,0x100a0502815640b,0x28160b050100a05,0x2c160a028100805,0x2c140402814080a,0x20080802020140b,0x2c080a0582c140f,0x100804020101404,0x28080405028080b,0x28160a05028160a,0x100a05028101404,0x2cc0a05026280a05,0x140a05020140a04,0x380a0502811681c,0x140808020140995,0x15641b028141004,0x140a05028166a05,0x140a05020140a05,0x140a04020140a05,0x140a05020140a05,0x2038290e0a73c04,0x98539f040101004,0x1408050e0104e26,0x140804020200805,0x200a05020143604,0x984c1b0e0200804,0x1010040d820381c,0x140a05070144c08,0x1158261a8985205,0x98080502ab00a15,0x983834130982833,0x140804040100808,0x140a2a02e2c0a05,0x280a05068340a0a,0x280808050280a0b,0x140a040d8980a0b,0x140a05028140b36,0x68411a0028140a05,0x2158ac1a8984c29,0x140805d12b00805,0x984da3130d40aac,0x101004040704c35,0x140a050c8143605,0x2e808261a8985205,0x9b4835020140a05,0x200804040983835,0x6300a05020140a05,0x140a04150140a04,0x11640d028141604,0x140996058140a05,0x141004028101004,0x140a05028166e05,0x140a05020140a05,0x100a04020140a05,0x7053a5020140a05,0x200808020206a29,0x140a040287009a6,0x200a04020101004,0x38160b050200804,0x2c160a0282c160a,0x2c14090582c15a7,0x286a0b058280a0b,0x2c140b05044160b,0x28160a058282c0b,0x2c140f0502c1408,0x140a2a02cb80a0b,0x14140b058280a05,0x6c160b05020140a,0x140a2a058280a0b,0x281e0a0582c1435,0x2c160a0783c15a8,0x2c140b050a8161b,0x280a0a0503c140b,0x2c143505814160b,0x2c160a05028140a,0x2c140b0502c15a9,0x28100a05829640b,0x14161b0582c140f,0x2c0a0b1502f540b,0x2d640b05eac1635,0x165e050782c100b,0x341605028140a2a,0xa81005040141605,0x2c1a0d05ac80a05,0x2f5a0f046b0100f,0x1410050782c1a05,0x6c0a260682c100b,0xc4c35130a40a26,0x100a05018142a04,0x100808130d04c33,0x63c0005028140a08,0x80a0a0180c0005,0x280c0b05014040d,0x43201028280c0a,0x1406059802c1405,0x140a05130140605,0x180cac566bc11ae,0x986a05560140aac,0x881804020984db0,0xb4080902054080c,0x1470050a8102a38,0x10742f198100a05,0x106804d90cf6214,0x104fb3020d00804,0x2408230a0176838,0x101222148131a29,0x10099717810742f,0x680099e138100804,0x167022988880ba5,0xbc0a2f028885222,0x144e05180100805,0x1052221488853ae,0xa44429110880822,0x6d4282f020102822,0x9c09b61d0bc4e2f,4]) n109_cfg n109_l7 n109_len7 rfl (by decide +kernel)
def n109_d8_4 : List (List Nat) := [[w82,w96,w107,w146,w163,w193,w197],[w52,w82,w96,w107,w146,w163,w180,w197],[w52,w82,w96,w107,w146,w163,w197],[w55,w82,w96,w107,w146,w163,w180,w197],[w82,w96,w107,w142,w163,w180,w197],[w82,w96,w107,w145,w163,w180,w197],[w82,w96,w107,w146,w162,w180,w197],[w82,w96,w107,w146,w163,w179,w180,w197],[w96,w107,w116,w146,w163,w180,w197],[w96,w99,w107,w146,w163,w180,w197],[w60,w67,w96,w107,w146,w163,w180,w197],[w60,w69,w96,w107,w146,w163,w180,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l8_4 : LevelN true n109_T 8 n109_d8_4 :=
  levelStep_fast (nl := 226) (nx := n109_x7) (hintWords 512 7 [0x201008020201046,0x241008040132022,0x2010041c820080c,0x201008022a42c08,0x101004040133609,0x201008020200808,0x6a01008040104a19,0x11a7222040208dac,0x1182008230201008,0x208c08230200808,0x1181046040100846,0x880846111180808,0x204408110a44429,0x1199804110a44429,0x100808023308c04,0x1180846db8101004,0x6e19e080201010ce,0x200808661284e4a,0x5c1087028100c04,0x140a040403c1006,0x100c04020141008,0xcc0805028180a34,0x990e08148cd0ed3,0x20440804021a626,0x582c08040180c09,0x3c0cab078241008,0x202e085585c1008,0x203219040201e06,0x400c081103c1e08,0x21c10ab042ac0c08,0x101008020205222,0x215634030a58cc6,0x210ec6630d00cab,0x21c10871a2e10e08,0x3d0e176983d5608,0x21568769aac2eab,0xd156ab1a0a41008,0x34d0ed343b4d0e29,0x25568743aada687,0x2ac1229112ac4429,0x58743404aac72d4,0x6701398580595616,0x2ac3219cfae01eab,0x8957ad07e9b4219,0x21daaab148895622,0x2ac68ab6a2ad0eab,0x2ac53af55ae156b0,0xa44429110a55622,0xe85222148885222,0x2af72291d2ac52ab,0x2e069ba57b555629,0x9c6a0b020287434,0x140835058d41425,0x2b04c26028d44e05,0x100a05560176604,0x100887198d06833,0x8812231a8a45287,0x34740a1cb6c1222,0x281e0b050d41a0d,0x38320e138281e0a,0xd46a221102c1435,0xa4442211089b635,0x3198cac560985226,0xd46bbb1a8d558ac,0x200808020201005,0x200817080200806,0x200808040101006,0x200808040100c08,0x200808040101006,0x1810059f0180a08,0x181006080200c06,0x180c06028180a08,0x140c05040180c08,0xd00c10de0400c06,0x200806630a46829,0x31852b8148d00c04,0x186610030406606,0x400c101a0180a05,0xd00c04040100cb8,0x1868c66331970c6,0xd40a08020180834,0x100829020a40835,0x54080e02064321b,0x1332ac0204d9204,0x383626020100804,0x4fe6405d12b01c04,0x6c362d020a6fc05,0x1592ac0a8103605,0x995837020100aac,0x10521b148115805,0x1052ac64b2559b3,0x984cacdcb1809b7,0xcd5804560cc08ac,0x2b06804020106804,0x2b19204022b00a05,0x11581b562b1581b,0x243a351a8740826,0x74125dbc877278e,0x537a14058742892,0x441614198503bbe,0x79221d488781e1d,0x641c1b1302c3a0f,0x77520bd18981c1d,0x503a55bf8768133,0x503a920e8d43a35,0x743c1d198503a14,0x6c04c1d0d8983a1e,0xcf6a140e8503a55,0x7b701e2a8ccaa14,0xd44c1b1315774b8,0xcc3a350e8cc67bb,0xd5701d0f07570b8,0x7866140e8983a1b,0x6fd701c0e0d5701e,0x2010080f06c4c1e,0x2014060325c1194,0x10160a040201a0d,0x2009c0428201606,0x3c0ca6058181005,0x2014060b8294c0a,0x504160a04020320e,0x200a06040400c08,0x2981005040178287,0x21c53c214ed90ea6,0xd00c04562b10e08,0x190e05030140805,0xd066ac560181034,0xd069bf5c0d10e33,0x981004020101026,0x140000028000004,0xa00028000a00,0xa05000140a05,0x140005000140005,0xe40000028000a00,0x140a00028140005,0xe472001c8007200,0xe40039000e47200,0x140a00028140a00,0x3400050282c0005,0xa05078001605,0x140a0b000140a08,0x140a05058141c00,0x140a05028140a05,0x269be5c2e2680a05,0x173885f6fa7139c3,0x40a0105804b89c,0x40a010282c0205,0x280205028040a05,0x41401028041601,0x281601008140201,0x24020b05714020b,0x4160a02804160a,0x2c140b0082c1405,0x281001058281601,0x14160b0083c020b,0x28160b050140a05,0x281e0f05718140f,0x28160b050280201,0x4160a028281405,0x28140a050280a01,0x28160a00804160a,0xc1e03018280201,0xc06080180c0a03,0x6000180c0605,0xc04030100c0a03,0x140c03018140c03,0xc06030080c0203,0x140a03018000600,0xc0403040100603,0x40601018180602,0xc0a030180c0003,0x140c00000180603,0xc060b0180c0401,0x2c06030700c0605,0xc00030000c0603,0x180602018080605,0xc0a010180c0c03,0x6030182c0203,0xc0a050180c0003,0x80602018540803,0xc02030300c0c03,0xc06050180c0600,0x80a01000000203,0x100b8e01]) n109_cfg n109_l7 n109_len7 rfl (by decide +kernel)
def n109_d8_5 : List (List Nat) := [[w60,w96,w107,w146,w163,w193,w197],[w52,w60,w96,w107,w146,w163,w180,w197],[w52,w60,w96,w107,w146,w163,w197],[w55,w60,w96,w107,w146,w163,w180,w197],[w60,w96,w107,w146,w162,w180,w197],[w60,w96,w107,w146,w163,w179,w180,w197],[w70,w96,w107,w146,w163,w180,w197],[w96,w97,w107,w146,w163,w180,w197],[w96,w107,w133,w146,w163,w180,w197],[w96,w133,w146,w163,w180,w197],[w62,w96,w107,w146,w163,w180,w197],[w45,w93,w96,w107,w146,w163,w180,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l8_5 : LevelN true n109_T 8 n109_d8_5 :=
  levelStep_fast (nl := 226) (nx := n109_x7) (hintWords 512 7 [0xe40009000402000,0x201004048007200,0x1182c000b1181200,0x200008023800009,0x324671801c004,0xe68400007188c19,0x200839000e40143,0x8c10041182000,0x1180004001180046,0x100046000008c00,0x38072391c8007200,0x108c041c8007200,0x1180804020100846,0x33dc0040233c8c04,0x11c0e27127139c8,0x180c0f01818089c,0x5c0606028180c05,0x1808060300c0606,0x3a00402030100c05,0x18b806008180000,0x200c09030e40c06,0x3c0c00048182c06,0x182e060005c0c06,0x181e060c8181e06,0xc10030180c39,0x1c0061c8000006,0x1700c0614aac0c06,0x18b80674b940c5c,0x3c0c170303c005c,0xe40c00000182e00,0x1852065581872e0,0x1700c5c031700c5c,0xe400090021d0e00,0x89a8ab048007200,0x2ac2c000b2ac1200,0x6400195583c0009,0xe40039000001eab,0x3515687003515600,0x15600558015687,0x52005580000ab,0xe40039000e40039,0xa55629558a55629,0x17dd2e574f255eab,0x280a051a82c060a,0xc0a25018d41605,0x140a04008040a03,0x100ce801009d004,0x24e835000000c04,0x3414226d8247239,0x281e0a0503c140d,0xd5b6391c8281c0e,0x2001c8e46a35,0x46a35e50d46a01,0x7861d048046a35,0x428920e8243a92,0x2c3a14008503a0b,0x752201488741e01,0x38020e0082c020f,0x6003b44008741601,0x503a3500a483a01,0x4281d0a0043a35,0x6c020100874021d,0x503a1d2f71c0201,0x721ce5e7417828e8,0x436012f725ca5e,0x3943a350eba39435,0x7402011a874281d,0x6c283572ba028e8,0x19ca1b0080796e5,0x200c97037100c06,0x2c0c03050181a06,0x182a06018140c06,0x182e06030181606,0x280c0e0303c0c06,0x1820060301b0206,0xc0a06037300c03,0x3800c00e68000c06,0x21c0c06020140c06,0x72dcae9013a00406,0x18080603019d2e9,0x38040b010180c01,0x2c1602028081602,0x2c04090582c040e,0x81c0b058080a0b,0x2c160205808160b,0x20140b0102c0412,0x2c160a070281602,0x140405010140405,0x2c0402068080402,0x8160a010280405,0xd40a05048080a0b,0x3ac140905008040a,0x28160b0503c1e0a,0x28140f05008040a,0x2c140b0282c1405,0x2c160a01028040a,0x281602058280411,0x38020b00828140a,0x700209058040a01,0x2c14011a8046a01,0x28020f008341601,0x2c0201070040201,0x4160a07004160a,0x2c14050082c1409,0x2c020b058281c01,0x2816010902c160a,0x38020b05020020b,0xd412350482c1601,0x3b014090502c160a,0x2802010503c1e0a,0x3c160a05834160a,0x2802010503c140a,0x2c160a05028140a,0x28160a058040211,0x188c205028280201,0x1840a05309840a05,0x140a09308140a0c,0x141e050b0140a05,0x640a16040142e08,0x184c205028141e05,0x3f9c61028140a05,0x3c1e6130858c20f,0x20c408308201e0f,0x3c1e16079841e08,0x73c1e0f309843261,0x207a205028140bd0,0x3c1a1606858160f,0x3010610403c1e0b,0x2c1e0f0b03c1008,0x3c160f070641c19,0x141005078142c05,0x20100f028640a0f,0x581e0f078641e0f,0x142e08078202c0f,0x140a05029840a62,0x1881005078142c05,0x3c0a19028581005,0x582c0fe98140bd2,0x581e08310201e0f,0x580a0f07864320f,0x141e05040141e05,0x3c1e080403c0a19,0x581e160783c1e19,0x140a040c8201e08,0x240805028140805,0x100a05408100a05,0x100a05058100a05,0x14080f0202c0a0d,0x141604028101004,0x140a0b028380805,0x140a05028100a05,0x100a05028140a04,0x140a05028140805,0x585204028140805,0x3c08e0020a41e29,0x14080f148645287,0x100804078100a04,0x101e05020140805,0x3c1e0f0c83c1e04,0x64080f0221c1e16,0x107005168140c04,0x180a05030150205,0xb40a2d028140a06,0x3c1e2d168582c2d,0xb44c2d030201006,0x738c20502810080f,0x140a04060240a05,0x21c0a0902bbc0a04,0x140a0577015dc05,0x145a05020100a05,0x21ddeee439840a05,23]) n109_cfg n109_l7 n109_len7 rfl (by decide +kernel)
def n109_d8_6 : List (List Nat) := [[w96,w107,w118,w146,w163,w180,w197],[w84,w96,w107,w146,w163,w180,w197],[w45,w67,w96,w107,w146,w163,w180,w197],[w95,w96,w107,w135,w146,w163,w180,w197],[w96,w107,w135,w146,w163,w180,w197],[w61,w96,w107,w146,w163,w180,w197],[w69,w95,w96,w107,w146,w163,w180],[w45,w95,w96,w107,w146,w163,w180,w197],[w95,w96,w107,w146,w163,w193,w197],[w52,w95,w96,w107,w146,w163,w197],[w69,w96,w107,w120,w146,w163,w180,w197],[w96,w107,w120,w146,w163,w180,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l8_6 : LevelN true n109_T 8 n109_d8_6 :=
  levelStep_fast (nl := 226) (nx := n109_x7) (hintWords 512 7 [0x1000000200000,0x200005000200005,0x200008000200008,0x1008000201000,0x201e00000200008,0x1e600798010e00,0x20000804020000f,0x3c00f30005810f3,0x200a0002823a800,0x3400080402c0008,0x201008040001608,0xa0804020000c,0x2c100e00020100b,0x202c08078590e0f,0x3c3287078201008,0x3c320f040201008,0x201008040581e0f,0x141004040200a04,0x200887040200805,0x2c080f040101208,0x101608040101a08,0x200808020140805,0x201004070201604,0x140808028200a0b,0x141005040100a08,0x200a08020100a08,0x100a87028101005,0x10100f1485853d5,0xa43229438200808,0x3c0a040283c080f,0x101004020101004,0x10100f028100a0f,0x3c1e0f0c83c1004,0xc0804040101016,0x20100404020700f,0x1406030283c0687,0x9de0f000000a05,0x185a0f07f580416,0x3c0c08040b4100f,0x3cc12040203c0201,0x142805180101287,0x250eef04f540830,0x515dc877721c0a05,0x100a04028c060f3,0xb50ef3028000a00,0x2c020100bbddc2d,0x402010582c020b,0x41601058041609,0x4020b0082c020b,0x40201008040201,0x14020a008040201,0x41e0a040281005,0x41401028040a01,0x4020a00820020b,0x140a01008040201,0x40a01008140a01,0x40a0900814020c,0x1402050082c0205,0x40201008040a01,0x140a673382c160b,0x3c160d0682fae67,0x3c1008ec020ce08,0x2c16010082c1667,0x40a0502807b5d9,0x341a0d0082c1681,0x2010010783c1601,0x38020b0083c0208,0x340a0b058041201,0x41605040141e0b,0x2c1a0b0402c1601,0x41625058040225,0x40a01028041601,0x140a09008140205,0x2c1604028150201,0x2c1a01028141601,0x2002050203c020b,0x40a01058040a04,0x40a010282c020e,0x2c0205028040a04,0x40801028040a01,0x140a04008040201,0x10520b068341604,0x4020bee03c09db,0x10080b02014080b,0x2c0201058100804,0xd4160d02010160b,0x4020b1a82c0201,0x2c06110582c0204,0x2c0600018000605,0xc04030100c1603,0xa0b008180606,0x280a01050001401,0x4040205828020b,0xc0006050040c0b,0x80605018140600,0xc0c030300c0403,0x400028000a00,0x3c0c0004028000a,0x28140605008040a,0x280802050080c06,0x20402041c0045a0b,0x1402010282c1405,0x345a0a028b40a05,0x285a0b050b41a0d,0x141401008281e0a,0x140bd7338140a05,0x140805028101809,0x21c0804028240aef,0x140a05028151005,0x140a05168140aee,0x2010461a8d4ce67,0x2bb06704020100a,0x20140c048201008,0x2bb646040282046,0x241408050581408,0x28100a04028100a,0x201046440201408,0x1188c46230201046,0x28144605118100a,0x2810460c8201008,0x2fc146723118ce08,0x19c14080782014bf,0x2014bf230281467,0x28324605118140a,0x284a0a05028140a,0x28140805094140a,0x3c1e0f07ac41408,0x2ac1e0f5583d620f,0x3d56ab078201008,0x3c1eb158ae572b1,0x3c12b13303d56b1,0x3d62090783d6267,0x2c7b8ab07ac50eab,0x25620f5883d6209,0x19d56675583c1eb1,0x2ad72b155aad56ab,0x2c41eab078641eb1,0x2e5626755aacce0f,0x2c5620f07ac562b9,0x2c41eab58ac572ab,0x1eb158ac41eb1,0x2c0003058000600,0x4c00048000000,0x98000b0002c0026,0x603058004c00,0x2c00000000c0003,0x1400000000603,0x280002000980005,0x200030001400,0x2fba0b0582c4c0a,0x2200000a3800000b,0xa00070000a00,0x1600130004c88,0x2c002600098000d,0x160b000004c00,0x2c000d002200088,0x1100f002211000,0x778000b058004c0b,0x10226028000a26,0x2c160d000341a0b,0x981000040981e00,0x24000e1302c000f,0x3c160d0682c160b,0x2c4c260583deaf5,0x95ec0b0682c1a0b,0x2c4a0b1282c17df,0x2c4c26]) n109_cfg n109_l7 n109_len7 rfl (by decide +kernel)
def n109_d8_7 : List (List Nat) := [[w83,w96,w107,w146,w163,w180,w197],[w45,w69,w96,w107,w146,w163,w180,w197],[w69,w96,w107,w146,w163,w193,w197],[w52,w69,w96,w107,w146,w163,w197],[w69,w96,w107,w146,w162,w163,w180],[w69,w96,w107,w146,w162,w180],[w96,w101,w107,w146,w163,w180,w197],[w79,w96,w107,w146,w163,w180,w197],[w45,w96,w107,w111,w146,w180,w197],[w96,w107,w111,w146,w180,w197],[w44,w96,w107,w146,w163,w180,w197],[w96,w107,w112,w146,w163,w180,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l8_7 : LevelN true n109_T 8 n109_d8_7 :=
  levelStep_fast (nl := 226) (nx := n109_x7) (hintWords 512 7 [0x141c040c8b40a04,0x2040835148240805,0x2c080b058101229,0x2c1a040b0346a0d,0x20080f020441635,0x141604078101004,0x2c6a0b070100a05,0x14082902d200ab2,0x141a0b0a8100a35,0x98160f020100a0b,0x100a35028101605,0x10520b0683417e0,0x984c0bf103c09e1,0x2c16040282c080b,0x101e04020101e04,0x2c0a0b020140a0b,0x2c6a0b06810080b,0x104c04058d4160b,0x1070261c02c0604,0xc0a0b018d50226,0x280000028140a03,0x2c14350103404f6,0x44a0a030281406,0x1bddc0b050d40219,0x146a0404a211009,0x3bc13e0020d40a14,0x150e040221c12ef,0x3b80a35d72229205,0x2200a0002801dc05,0xd7c6351a8140a88,0x1200378640035,0x38c0009002200088,0x3c2f40800020f4,0x241416000581409,0x28100004029f000,0x52800000402014f8,0x1000042200000,0x28000800020000a,0x201019000201400,0x2fc0088002200019,0x220000f0783c1400,0x3e014bf5f8281400,0x644a19053d0140a,0x28140a05029fa0a,0x284a0a057904aeb,0x3c000a050281425,0x181e00078181e06,0x19100f078180000,0x2c40cb90303c0c0f,0x1bc1e00588181e06,0x1e00440001200,0x3c00870783c0009,0x1eb104803c40f,0x1e0f58825620f,0x20000d78000000,0x1eb1002e400b1,0x11000078641e0f,0x3c00b1002e40088,0x2c562b95cac56200,0x3d620f5883c320f,0x3d620f58ac7ca0f,0x9ec0b010381602,0x8160205808160b,0x2816020b02c160a,0x8160b0102c040b,0x2c040b01058160b,0x7004be07828040a,0x2c14021a8086a02,0x8040b0282c1602,0x2c040d01034040b,0x2f86abe01028040f,0x2c140a0582c1435,0x2f8160a068081a02,0x2c140f07829d60a,0x8160a058281605,0x281e0b05034040d,0x28140b058281e0a,0x281a0205828140a,0x2c32190c834040b,0xd41689b682fbfdd,0x5816a90582c6a0b,0x581e0b07858160b,0xd46bb04560a988a,0x2fd3e8f3f9817c7,0x2286a8a07bfdfe0f,0x3fc1e0b457a817e3,0xd46a0bf283d15e4,0x3c160f7f8d41e0b,0xc00381c80c1e0b,0xe02a05019d00074,0xc0438018e00a03,0x40606018180602,0x1406050000c0203,0x30e82d0480ce800,0xc0a3802814060c,0x34040d0182c0409,0x181003078181603,0x38060b0083c0608,0xa000580c1c01,0x1d0007400008002d,0x2003a0180074,0x140c05010085a74,0x180a01008b40c2d,0x404382180a0402,0x1604060081a0602,0x8c0a05028140a05,0x141205028140a14,0x140a05028140a05,0x140a05068141605,0x5c1005028140a0b,0x142c08028140a05,0x2c0a05028380a0b,0x140a05118140a05,0x140a05028140a05,0x140a05028140a05,0x140a05028140a05,0x2046231188c0a05,0x984623040201008,0x140a05028144626,0x140a05028140a05,0x98701c040201008,0x201008040703826,0xb502041c0b50204,0x520a14820d45238,0x101e04048240905,0x2c080f021ac086b,0x241635070101d06,0x501304048b69b04,0x505a2dd8810122d,0x4185bd6020105a04,0x101209048246a2d,0x260809048d45209,0x4101304820120804,0x2408091a8120809,0x5012140a0102804,0x100804f58d41235,0x106a35020d40804,0x2c1304820240906,0xd46bb20a02c2211,0x2c1e6b3583c2814,0x2c12090582c1c0e,0x4120809820260809,0x2c120e05c101e09,0x441e0b0882c220b,0x2c1611058441e0b,0x2c1e6b3583fd80b,0x2c1c0e0582c1c0e,0x2c16040a82c1604,0x42c16044682c1605,0x102c0b058281604,0x2c08110582c140b,0x281e04058101004,0x10522d468b4160b,0x2c14041a8b45bb3,0x281e04020b4140b,0x10522902028160b,0x23408290502c160a,0x28160b0503c1e04,0x100804050101604,0x10140a0202c0804,0x28140a058281404,0x432180405010140b,0x2fda0b0582a190c,0xd46bb41a82c1405,0x3c140b058286a35,0x2c4a0b0503c140a,0x2e180b05828160a,0x432190c8602c1409,0x430140f0502c160a,0x2e180b0503c1e0a,0x280a0b05828160a,0x44160b05030160b,0x282c0b05828160a,0x2c14080502c140b,0x2c140b058281e0a,0x281e0a0503c140b,0x28140a1a82c160b,0x28140a05828140a,0x281e0a0502c140b]) n109_cfg n109_l7 n109_len7 rfl (by decide +kernel)
def n109_d8_8 : List (List Nat) := [[w45,w96,w107,w146,w162,w180,w197],[w45,w96,w107,w146,w163,w179,w180,w197],[w96,w107,w145,w146,w163,w193,w197],[w96,w107,w146,w162,w193,w197],[w52,w96,w107,w145,w146,w163,w197],[w52,w96,w107,w146,w162,w197],[w55,w96,w107,w146,w162,w180],[w96,w107,w146,w153,w163,w180,w197],[w21,w96,w107,w146,w163,w180,w197],[w96,w107,w146,w159,w163,w180,w197],[w96,w107,w146,w163,w168,w180,w197],[w8,w96,w107,w146,w163,w180,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l8_8 : LevelN true n109_T 8 n109_d8_8 :=
  levelStep_fast (nl := 226) (nx := n109_x7) (hintWords 512 7 [0xe124381c0e2f238,0x241209470d51c38,0x53dc141c0501609,0x3ddc11058501214,0xd41eee48a452291,0x2c6a0e77039dc0b,0x511c094754d1c09,0x5012140a0d46bb5,0xd5dc9148bb81214,0x2413e31abb84aee,0x24128e048246a8e,0x2391c0904a381214,0x251c8e04a391c09,0x506a141a8251c8e,0x3b86aee48a45dc09,0xd5dc09488246aee,0x95dc91f7bb82414,0x402008030181091,0x341a0d778290e97,0xe016060202c1435,0x190e81428107085,0x282e0a078190e0b,0x38320e770280c17,0x21f6c97aa02c1435,0x25c2e8743817e005,0x7c50e97048410e10,0x110e97438310e09,0x3bc1287438140805,0x3bddfef773bd0e09,0x21c2e04020110e87,0x234528daca345204,0x101112894481004,0x122410086dc08e3,0x100913052fd7e0a,0x24080a0c8641513,0x111a04048a51a29,0x297ebf050102010,0x28528d0503c1e0f,0x5814090242c3204,0x122604048282c04,0x401513020200808,0x44c080a020400810,0x642010898100804,0x10080a080283204,0x94140a05094140a,0x5691c0902028080a,0x7219ecfdc238128e,0x245231804fcfe409,0x7904a19128644b18,0x241209470251c09,0x2391c090ca391c09,0x259ecf04a391c09,0x64322567a452318,0x2a44b1804a441225,0x2444a1948c604a12,0x2341e0f0783c1e0f,0x2c41e0f0783c1eb1,0x2e562290783c520f,0xa5620f07ac562b9,0x4641e0f588a51a8d,0x21f722907ac6320f,0x2c572b9588a63287,0xa412b15883c1eb1,0xa4520f58824528d,0x2c562b95cac45229,0x2c6160f14ac4520f,0x25620f5883d6209,0x2c572b95883c1eb1,0x3d620f1483d0e0f,0x3c1eb158ac41eb1,0x3d1c19472441e91,0x241e0f04a441e91,0x241e160783c2c0f,0x7255eafdd0251c8e,0x64320f04fd7e809,0x238128e04f941e19,0x2391c09048241209,0x255eaf04a381e09,0x482c0f07864320f,0x2384b6d058944a0b,0x2c6a0b1a82d1c19,0x58160b0b02d1c0b,0x2391c090b03c160f,0x7d817ca1a8d77609,0x241e914883c17f7,0x27f00905a38128e,0x3c128e47024168e,0x2441e0b1a8d4168e,0x1e0b0782c1e91,0xc20080280c0003,0x401e030800c1005,0xc2006018080602,0xc0203008400606,0xc1200080000a00,0x801f9000240610,0x180010040001e00,0x40200f000040016,0x1410030280c2e10,0x180a02010401005,0x140201080181005,0xc1a020800c1602,0x140c08018400c0b,0x42003058040a03,0x810020302c060e,0x182c0200808320f,0x140a05030200c01,0x240c0502fe80c05,0x180a05028180a05,0x140a0d0302c0a05,0x200a06028181606,0x143408028180a06,0x2c0c05028380c0b,0x180a05030140c05,0x180a06028140c05,0x140c06028180a06,0x140a06028180a08,0x181f1c0b03c0a05,0x981e16030201008,0x180a05028141e26,0x140a05028180a05,0x98320f030201006,0x181016030581e26,0xa5176e458a41008,0x402010086f0208b,0x400a10080400a10,0x40200f0b0581ffb,0x64320f0b0402010,0x40201008040200f,0x3c528b148401e10,0x22c2010080402010,0x401e29458a42c10,0x142008080142010,0x402010080402010,0x402010080402010,0x401a10080401610,0x30101008040200b,0x2c2005080401010,0x401610070402010,0x641e16080402010,0x402c100b03c1e0f,0x23a03000402010,0xc6a030a070071d,0x1a40403058440414,0xc0c0b0580c1603,0xc0203058040606,0x80014000d4000b,0xcd203048001600,0x23d16004740009,0x2c1600008023a06,0x502811058082802,0xd428030280c2a69,0x182835030502805,0x44160205804020b,0x14040b018340611,0x441602058080c69,0xc1e06348080202,0x2c020f018200c08,0x181603028041c03,0x14160b0582c0c01,0x240a0502c5c0a05,0x140a05028140a05,0x141a050282c1605,0x140a11058141605,0x2c1005028141005,0x2c0a05070140a0b,0x162e05028581605,0x140a05028140a05,0x2c0a050282c1605,0x2c0a05028141605,0x2c0a0b028140a0b,0x24120b028140a05,0x45c100804020100b,0x140a0b058241c0b,0x141605028140a0b,0x2c100b0402c1605,0x20161c0582c1611,0x1608]) n109_cfg n109_l7 n109_len7 rfl (by decide +kernel)
def n109_d8_9 : List (List Nat) := [[w96,w107,w146,w162,w168,w180,w197],[w8,w96,w107,w146,w162,w180,w197],[w96,w107,w146,w162,w170,w180,w197],[w96,w107,w146,w162,w179,w180],[w96,w107,w146,w163,w180,w189,w197],[w1,w96,w107,w146,w163,w180,w197],[w96,w107,w146,w163,w180,w192,w197],[w4,w96,w107,w146,w163,w180,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l8_9 : LevelN true n109_T 8 n109_d8_9 :=
  levelStep_fast (nl := 226) (nx := n109_x7) (hintWords 1024 6 [0x5856116f00409,0x50010d40105014,0x4690440b0440b,0x40f02c0b0040b,0x1a40102c0100516,0x25e702de600401,0x240902c1402435,0x469004090240b,0x7c916025fc1a409,0x1a40102df403c09,0x501102df602c01,0x1a4140501102c11,0xd41400435005fd,0x503503c1405035,0x440b0040102c0f,0x3c0b03c0b1a411,0x40f03c690440b,0x40f0049145891,0x419038690040b,0x2c1602c690040e,0x2c0b1a401005fe,0x7fc690241d02c0b,0x501d024091a41d,0x501d0d41d0d41d,0x780f074111a411,0x2c0f0789107491,0x7419038690380b,0x74a902c6902c0e,0x74096181d5c570,0x2c140741d07414,0x2c1102c690440b,0x2c0b0781d0781d,0x2de802c1d1a40e,0x2c140741d025e9,0x7cc1e0240b02409,0x1a40e02df503c1e,0x441d02df702c09,0x2c1d0781d03c0b,0x2c1e02c0b0381d,0x8000b0701102c0f,0x240902c690381e,0x50350d41402409,0x240902c090240b,0x24091a4091a409,0x380b03c912440f,0x24097a80b03825,0x240b0500902409,0x2c0b02c090240b,0x24090240902c0b,0x240902c0b02409,0x2df802c0902c09,0x24090240b02409,0x3c090241402435,0x380e02c0f24491,0x240b024090240b,0x24250240b0240b,0x24090249102409,0x38090240b02c0f,0x2c0902c090248e,0x940e03a0102c16,0x6fc9461d732500b,0x801fe02dcb35cd7,0x2c168081602c0b,0x460912441603c16,0x2def35cd72500f,0x80c1602c0b44601,0x4609103c1602c94,0xd4d702c1603c94,0x3c0b35cd702c0b,0x2c0f460d735c16,0x2c1602c0b4600b,0x3c1603c0b4600f,0xc0000c0005816,0x730030200370408,0x580600c0200c02,0x3c034a40600c0f,0xc0b0040b02c03,0x870000b00c01,0xb00002001f0,0x16018004a408,0x900d7500c09,0x2c0b0000100204,0x20160180b00802,0x81815814064a408,0x21c1500c0500c15,0x40102c1481c05,0x80202c020180b,0x80b00c0d00c0b,0xa020641602c0d,0x3c060580205801,0x38030200305816,0x18010192901406,0x40e00c0b0040b,0x2c0b0180b00c05,0x14058200601405,0x14060140502406,0x2c0b0140601405,0x2c060140503406,0x14060200601406,0x380602c0b02006,0x180502c0601405,0x14060140501805,0x18050180b01406,0x20060180601406,0x2c060140602c0b,0x340b0140501405,0x20080200602c0d,0x2c260980b05806,0x140602c050140b,0x2c050140b01805,0x640b0180b02006,0x20060580b02c0b,0x25d7425c9702c06,0x7348721dc225c97,0x580f02c0d0340b,0x160903c1721485,0x82e0a014855d485,0x25c9702c852140b,0x2c0b7c49721c87,0x3c0f02c0b0340d,0x3c9703c8525c85,0x2c0b02c0b02c16,0x340b02c0b21485,0x214850580f02c0d,0x14858360c03c17,0x2140b0148720485,0x340b0340b02c85,0x2c0b0340d02c0b,0x80c190580b0340d,0x2141602c1602c0b,0x2140c25c082140f,0x2140b020850580e,0x2c0b02c1621417,0x2c0b0248503885,0x540421c2d01404,0x21c29024040142d,0x2c040242920404,0x100d0340b0100b,0x100e0100b02c0d,0x100f0100801005,0x2c0e010050400b,0x10290b5770b40b,0x340d02c0404010,0x2c0f010040b40b,0x40100100b0b485,0xa40b0340d02c04,0x2c8703c044ac04,0x10100100b0a485,0x10040100f0100b,0x2c040400b0100f,0x2c0d0100402c0b,0x2c1602c0b02c19,0x421404]) n109_cfg n109_l7 n109_len7 rfl (by decide +kernel)
def n109_d8 : List (List Nat) := (((n109_d8_0 ++ n109_d8_1) ++ (n109_d8_2 ++ (n109_d8_3 ++ n109_d8_4))) ++ ((n109_d8_5 ++ n109_d8_6) ++ (n109_d8_7 ++ (n109_d8_8 ++ n109_d8_9))))
theorem n109_l8 : LevelN true n109_T 8 n109_d8 := (LevelN_append (LevelN_append (LevelN_append n109_l8_0 n109_l8_1) (LevelN_append n109_l8_2 (LevelN_append n109_l8_3 n109_l8_4))) (LevelN_append (LevelN_append n109_l8_5 n109_l8_6) (LevelN_append n109_l8_7 (LevelN_append n109_l8_8 n109_l8_9))))
def n109_x8 := toC16 n109_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_len8 : 116 = n109_d8.length := by decide +kernel
def n109_d9_0 : List (List Nat) := [[w96,w107,w136,w146,w163,w180,w197],[w39,w96,w107,w146,w163,w180,w197],[w82,w96,w107,w146,w163,w180,w197],[w60,w96,w107,w146,w163,w180,w197],[w90,w96,w107,w146,w163,w180,w197],[w65,w96,w107,w146,w163,w180,w197],[w93,w96,w107,w146,w163,w180,w197],[w67,w96,w107,w146,w163,w180,w197],[w95,w96,w107,w146,w163,w180,w197],[w69,w96,w107,w146,w163,w180,w197],[w45,w96,w107,w146,w163,w180,w197],[w96,w107,w146,w163,w193,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l9_0 : LevelN true n109_T 9 n109_d9_0 :=
  levelStep_fast (nl := 116) (nx := n109_x8) (hintWords 512 7 [0x30192c06030180c,0xac572e96830180c,0x4c4c02412182612f,0x4d04a2599cc82e17,0x30180c064b0180c,0x30180c060326a0c,0x30180c9b188180c,0x4e26e0c06030180c,0x1802b390a0ac282b,0x44c016120584811,0x4ec2e170b85c2d3a,0x644a1912cf67816,0x500c024121827f3e,0xac4a25a08ac2e17,0x9684601205c2e24,0x5c4a17a19804825,0x14192c060301805,0x5140a14028500b44,0x702c050b0702205,0x5c0a17040580a11,0x143225a30142c08,0x4b0180c02d228e19,0x140b4902830180c,0x1438050e0169405,0x52c0a25028200a08,0x30180c060140a0c,0x30180806020180c,0x700a6006030180c,0x169a05040169805,0x1803808042800a25,0x229e600e094394e,0x300a140a0141025,0x141822a2016a350,0x58261c088142a15,0x54c23520e0580aa9,0x202e050b8202c05,0x6033550dd500a16,0x16b358abd583205,0x4c0a22a48165d2d,0x700a15028500a14,0x141005040143805,0x142605115680a1b,0x8828220e08ab613,0x6c455eae822b808,0x14380509852be22,0x4c0a0802d802613,0x5026050d816c21b,0x5039620a0701008,0x14101b0458c261c,0x56c805060e42814,0x502615028300a15,0x440a160a8580a11,0x142ee00b8142c15,0x643619028542a16,0x5280b3097816ca05,0x540a14028540a39,0x3800a1402b880a14,0xe6ce050d816cc05,0x5072e21c84c0a05,0xe6d5691cda1c039,0x1428050a5ac721b,0x6c0a1b02b800a13,0x5b028e20a3802805,0x6dc16d09b88281b,0x24220b0b0440ae0,0x44160c048441660,0x2c28050882c2805,0x2c2e080882c2211,0x641611058581011,0x14c005b702c220b,0x2a42205028140a09,0x200a11058440a11,0x2416050702c1005,0x2c1209058500a05,0x2cc00f042a41009,0x2c22050582c120e,0x380a0b028200a0f,0x44160f05820160b,0x38100b5482c160b,0x24220b0b044220b,0x44160c048441660,0x2c28110882c2811,0x2c2e0f0882c2211,0x641611058581e11,0x70c009b782c220b,0x4416141a8d43809,0x3b41e11548442211,0x24160e0702c1e1c,0x2c1209058501235,0x2cc00f04aa5da09,0x4428110582c120e,0x2c1e141a83c220b,0x3c160f0582c1c0e,0x2d520b0582c220b,0x142e170282c1c0e,0x580b71b80582c0c,0x142c05060302c61,0x440b72028680a14,0x20220f0b0142c0f,0x14320f0b0142c16,0x1840b31028641e16,0x142c05028140a05,0x202e050bbc8100f,0x14c20f028640a16,0x3c1e610b03ee605,0x641e1607821e408,0x3c0a160283c1e61,0x143205078141005,0x3c320f07820100f,0x3c1016078581e0f,0x301e170b8203208,0x3c18080b03ee808,0x5d4101a078501016,0x202c0f0b020220f,0x202c0f0b0581011,0x4c81019040581e19,0x22cc0843821e608,0x5c10160403c1016,0x3c10190405de408,0x3cc2c0fbb21d0ef3,0x581e08790201e0f,0x590e0f07bcc320f,0x3de408040581e0f,0x20100f078650e0f,0x581e0f078641e0f,0x6432050403c100f,0x19e8c0bbc5dc180b,0x50161402d50160c,0x2c2c0b0882ef205,0x5c1016058441616,0x62f40b0b0202e0b,0x140a05338166605,0x200a0b028341605,0x640a190c0641005,0x2ef6050299ef40b,0x22f8080782c1a0d,0x2c16670c82efa0f,0x1410050782c1a05,0x2c100b058640a0b,0x60160b05860160d,0x6432190583c100b,0x2227e0bbfdf8180b,0x5016141a854160c,0x2c2c0b0882f0035,0x5c1e16058441616,0x62f40b0b03c2e0b,0xd46b5a4452e6888,0x3e01e0b068341767,0x643219bd02c1ef8,0x2f02881aa2032f9,0x22304f80782c1a0d,0x2c16880c82f060f,0x3df0350782c1a0d,0x2d640b0c860320b,0x614318405834160d,0x3c161805860160b,0x2070c38a2204160f,0x3018140661c7015,0x58c03808850180c,0x62423880a05870a9,0xe02e170b85c2c81,0x644a1912e290216,0x301935060331638,0x4c26140a56c260c,0x5c2f730a4361a14,0x30198112896f776,0x30180c06030280c,0x30180c06030180c,0x50280c06030180c,0x6c28170b84c2814,0x4342e170a0504a25,0x634c10d128971814,0x326c0c0605c4a17,0x2a6d0ce67570180c,0x3c82e17792a552a9,0x30180cc10944b7c,0x30180c06030180c,0x2a5520c0603018f2,0x639e4170bbc952a9,0x3c82e17793384a25,0x3c952a9128971ea9,0x5c4a17]) n109_cfg n109_l8 n109_len8 rfl (by decide +kernel)
def n109_d9_1 : List (List Nat) := [[w52,w96,w107,w146,w163,w180,w197],[w52,w96,w107,w146,w163,w197],[w55,w96,w107,w146,w163,w180,w197],[w96,w107,w142,w146,w163,w180,w197],[w96,w107,w145,w146,w163,w180,w197],[w96,w107,w146,w162,w163,w180,w197],[w96,w107,w146,w162,w180,w197],[w15,w96,w107,w146,w180,w197],[w96,w107,w146,w163,w179,w180,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l9_1 : LevelN true n109_T 9 n109_d9_1 :=
  levelStep_fast (nl := 116) (nx := n109_x8) (hintWords 512 7 [0x5c2c0f0b85c2c0f,0x21c2c0f0605c1817,0x441e17438681e17,0x3c220f0b03c2e0f,0x3c2e0f0b03c180c,0x30180c0605c1e16,0x582c0fb4a1d0f5d,0x5c2e170b8581e0f,0x301e190c83c2c0f,0x3c180c078310e87,0x31e41706030180f,0x3c1e0c0603c180c,0x5d0e160783c2c87,0x650e0f0b03c2e87,0x5c1e17078581e0f,0x3c1e0f0c83c2c0f,0x581e17078581e16,0x302e160b8582e0f,0x582e160b85818f2,0x5c2c170b05c2c17,0x355ab5e06030180c,0x66fa600b058c16a,0x30180c060330619,0x30180c06030180c,0x643390300582c60,0x1802c190b644c0d5,0x967e0b128968c0b,0xd7140b060641825,0x4416251a8501625,0x2c220b0b02c2c0b,0x581e170585c1e16,0x30180c06030180b,0x341a0bb58d46b5f,0x64160f0b85c1e0b,0x2c180c060301619,0x30180c0782c1a0d,0x30320c0602c180f,0x3c160d0682c180c,0x2c32190583c2e17,0x94c00b0682c1a0b,0x2c4a0b1282c1792,0x22e99404582c1e0f,0x3f2810c98402c0f,0x4c2610085802616,0x3c8200f078582c0f,0x3c3219078581e10,0x3c1810ca840180f,0x581e13080411616,0x3c20f20803c1e8b,0x5c200f458641e16,0x581e16080441e17,0x581e1a0d0402210,0x3c32100b03c3210,0x402e14080402c10,0x403210078682017,0x3c2c0f08058200f,0x581e160783c1e19,0x536828d0c8401e10,0x6c361b0dd50168d,0x6c6a35b086c2a0b,0x44c1e0b06834161b,0x2c16190c82c1f13,0x628160c4686c360c,0x341a0b0da346a8d,0x6401e8dc744c1e0b,0x64321905a34320b,0x2c2c0b0b02c220b,0x5c1617078581611,0x3416140a02c2c0f,0x641f131a83c160d,0x2c280b0c8643214,0x2c161b05834160d,0x24160f0782c360b,0x506a350a024c060,0x2f2e11cb044220b,0x2a41aa9068441611,0x2c1f188c03c220b,0xd4138405838300e,0x24c0090882c2809,0x2a4121105844160c,0x2a630090882d1c09,0x24300e059801e09,0x4428110882cc00b,0x501a11058441614,0x506a0f0882c280d,0x44160b07038160f,0x441617078441611,0x4416160882c2c0f,0x2c320d0882e300d,0x60220b0882c3211,0x2c2c0e0705816a9,0x5029624753a848e,0x4603211cce60236c,0x6032180c8603318,0x668238c470511d85,0x651d8f8c238228e,0x6484a8e0c0651d91,0x4602819088502811,0x46022140c8643619,0x66c3218548603211,0x5952160c8603219,0x6c2c120b2a424a9,0x602c160b0595216,0x4c24603004830a9,0x5a51280b04c361b,0x4836120c0643218,0x1802c1254ca02460,0x4a25016128483212,0x642c1b0c8643616,0x58d2f4fa1a5c3216,0x2c1a0d05db50e87,0x2f3a16ce0582c0b,0x3de4170b8581e16,0x21d0e9705864320b,0x30160b06834178d,0x3c2c0b0625f3c16,0x64161607a5de417,0x2c160d0682c1697,0x68179f438510e16,0x2c1ef243a1c2c0f,0x5816110582c3287,0x2c1a0b0b02c220b,0x2c179b0c858160d,0x2c2c16078581616,0x581e190b83c2e17,0x2e0b]) n109_cfg n109_l8 n109_len8 rfl (by decide +kernel)
def n109_d9 : List (List Nat) := (n109_d9_0 ++ n109_d9_1)
theorem n109_l9 : LevelN true n109_T 9 n109_d9 := (LevelN_append n109_l9_0 n109_l9_1)
def n109_x9 := toC16 n109_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_len9 : 21 = n109_d9.length := by decide +kernel
def n109_d10_0 : List (List Nat) := [[w96,w107,w146,w163,w180,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l10_0 : LevelN true n109_T 10 n109_d10_0 :=
  levelStep_fast (nl := 21) (nx := n109_x9) (hintWords 512 7 [0x4c272e064b6580c,0x3ca653154aa6612f,0x326a180c4d266f2,0x18018a9064d81813,0x327338064dde40c,0x4d52a909ce81818,0x60313c09bc9e53b,0x4fa7aa9793c95213,0x61e5409faa43018,0xf2]) n109_cfg n109_l9 n109_len9 rfl (by decide +kernel)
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


def raw : Nat := 1179697285526613614
def wit : Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [1, 0]⟩, ⟨.not, [2]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [11, 6]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [14, 9]⟩, ⟨.or, [13, 12]⟩, ⟨.not, [16]⟩, ⟨.and, [17, 15]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n109_T) (V := 13) (p0 := 1) (p1 := 41) (p2 := 45) (p3 := 47)
    (by decide +kernel) (by decide +kernel) n109_B n109_L h hlt

end PEqualNP.Outside.V_meta_127732__k13

theorem PEqualNP.Outside.V_meta_127732__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1179697285526613614 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1179697285526613614 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127732__k13.upper, PEqualNP.Outside.V_meta_127732__k13.lower⟩
