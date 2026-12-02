import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127841__k13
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

def A : Nat := 0x22002200
def B : Nat := 0x22222222
def C : Nat := 0x30303030
def D : Nat := 0x33003300
def E : Nat := 0x33330000
def F : Nat := 0x55ff0000
def G : Nat := 0xaaaaaaaa
def H : Nat := 0xcccccccc
def I : Nat := 0xf0f0f0f0
def J : Nat := 0xff00ff00
def K : Nat := 0xffff0000
def L : Nat := 0xaaaa0000aaaa
def M : Nat := 0xcccc0000cccc
def N : Nat := 0xf0f00000f0f0
def O : Nat := 0xfcf00000fcf0
def P : Nat := 0xff000000ff00
def Q : Nat := 0xff003300ff00
def R : Nat := 0xff00ff00ff00
def S : Nat := 0xfff00000fff0
def T : Nat := 0xffff00000000
def U : Nat := 0xffff0000cccc
def V : Nat := 0xffffcccccccc
def X : Nat := 0xffffeecceecc
def Y : Nat := 0xfffffcfccccc
def Z : Nat := 0xffffffffcccc
def AA : Nat := 0xaa00aa00aa00aa
def AB : Nat := 0xaa00aa22aa22aa
def AC : Nat := 0xaaaaaa00aaaaaa
def AD : Nat := 0xcc00cc00cc00cc
def AE : Nat := 0xee00ee00ee00ee
def AF : Nat := 0xf000f000f000f0
def AG : Nat := 0xfa00fa00fa00fa
def AH : Nat := 0xfc00fc00fc00fc
def AI : Nat := 0xff000000ff0000
def AJ : Nat := 0xff000033ff0000
def AK : Nat := 0xff0000ffff0000
def AL : Nat := 0xff00ff00000000
def AM : Nat := 0xff00ff00cc00cc
def AN : Nat := 0xff00ffeecceecc
def AO : Nat := 0x202020202020202
def AP : Nat := 0x50f0000050f0000
def AQ : Nat := 0x50f55ff00000000
def AR : Nat := 0x5ff000005ff0000
def AS : Nat := 0x808080808080808
def AT : Nat := 0xa0a0a0a0a0a0a0a
def AU : Nat := 0xc0c0c0c0c0c0c0c
def AV : Nat := 0xcae0cae0cae0cae
def AW : Nat := 0xe0c0e0c0e0c0e0c
def AX : Nat := 0xe0e0e0e0e0e0e0e
def AY : Nat := 0xf000f000f000f00
def AZ : Nat := 0xf0c0f0c0f0c0f0c
def BA : Nat := 0xf0f00000f0f0000
def BB : Nat := 0xf0f0000ffff0000
def BC : Nat := 0xf0f020a0f0f020a
def BD : Nat := 0xf0ff0f00f0ff0f0
def BE : Nat := 0xf0fffff00000000
def BF : Nat := 0xf0fffff0c0ccccc
def BG : Nat := 0xfff00000fff0000
def BH : Nat := 0xfff0fff00000000
def BI : Nat := 0xfff0fff0ccc0ccc
def BJ : Nat := 0x20a020a020a020a0
def BK : Nat := 0x2200220022002200
def BL : Nat := 0x2222222222222222
def BM : Nat := 0x22aa22aa22aa22aa
def BN : Nat := 0x2a2a2a2a2a2a2a2a
def BO : Nat := 0x2faf22aa2faf22aa
def BP : Nat := 0x3030303030303030
def BQ : Nat := 0x30f030f030f030f0
def BR : Nat := 0x3232323232323232
def BS : Nat := 0x3300330033003300
def BT : Nat := 0x3322332233223322
def BU : Nat := 0x3330333033303330
def BV : Nat := 0x3333000033330000
def BW : Nat := 0x3333333300000000
def BX : Nat := 0x3333333322002200
def BY : Nat := 0x33ff000033ff0000
def BZ : Nat := 0x33ff30f033ff30f0
def CA : Nat := 0x3c3c3c3c3c3c3c3c
def CB : Nat := 0x3f3f00003f3f0000
def CC : Nat := 0x4444444444444444
def CD : Nat := 0x44cc44cc44cc44cc
def CE : Nat := 0x4c4c4c4c4c4c4c4c
def CF : Nat := 0x4e4c4e4c4e4c4e4c
def CG : Nat := 0x5050505050505050
def CH : Nat := 0x5050505070707070
def CI : Nat := 0x50505050f0f0f0f0
def CJ : Nat := 0x50f0000050f00000
def CK : Nat := 0x50f00000dcfccccc
def CL : Nat := 0x50f050f050f050f0
def CM : Nat := 0x5454545454545454
def CN : Nat := 0x54fc54fc54fc54fc
def CO : Nat := 0x5500550044004400
def CP : Nat := 0x5500550055005500
def CQ : Nat := 0x5500550077007700
def CR : Nat := 0x55005500ff00ff00
def CS : Nat := 0x5500ff005500ff00
def CT : Nat := 0x55550000ffff0000
def CU : Nat := 0x5555ffff00000000
def CV : Nat := 0x5555ffff4444cccc
def CW : Nat := 0x55ff000055ff0000
def CX : Nat := 0x55ff55ff00000000
def CY : Nat := 0x55ff55ff44cc44cc
def CZ : Nat := 0x5f005f005f005f00
def DA : Nat := 0x5f5f00005f5f0000
def DB : Nat := 0x8080808080808080
def DC : Nat := 0x8888888888888888
def DD : Nat := 0x88aa88aa88aa88aa
def DE : Nat := 0x8a8a8a8a8a8a8a8a
def DF : Nat := 0xa0a0a0a0a0a0a0a0
def DG : Nat := 0xa0a0aaaaa0a0aaaa
def DH : Nat := 0xa0a0ececa0a0ecec
def DI : Nat := 0xa0a0ffa0a0a0ffa0
def DJ : Nat := 0xa0aaa0aaa0aaa0aa
def DK : Nat := 0xa0ff0000a0ff0000
def DL : Nat := 0xa2a2a2a2a2a2a2a2
def DM : Nat := 0xa8a0a8a0a8a0a8a0
def DN : Nat := 0xa8a8a8a8a8a8a8a8
def DO : Nat := 0xaa00aa0088008800
def DP : Nat := 0xaa00aa00aa00aa00
def DQ : Nat := 0xaa00aa00bb33aa00
def DR : Nat := 0xaa00aa00ffffaa00
def DS : Nat := 0xaa00ffff00000000
def DT : Nat := 0xaa00ffff8800cccc
def DU : Nat := 0xaa00ffffeecceecc
def DV : Nat := 0xaa88aa88aa88aa88
def DW : Nat := 0xaaaa0000aaaa0000
def DX : Nat := 0xaaaaa0a0aaaaa0a0
def DY : Nat := 0xaaaaaaaa00000000
def DZ : Nat := 0xaaaaaaaa88888888
def EA : Nat := 0xaaaaaaaa88aa88aa
def EB : Nat := 0xaaaaaaaaaaaaaaaa
def EC : Nat := 0xab00ab00ab00ab00
def ED : Nat := 0xacacacacacacacac
def EE : Nat := 0xae0cae0cae0cae0c
def EF : Nat := 0xaeaeaeaeaeaeaeae
def EG : Nat := 0xaf00af00af00af00
def EH : Nat := 0xaf0f0000af0f0000
def EI : Nat := 0xaf0faa00af0faa00
def EJ : Nat := 0xafaaafaaafaaafaa
def EK : Nat := 0xafaf00000f0f0000
def EL : Nat := 0xafffafffaa00aa00
def EM : Nat := 0xb0b0b0b0b0b0b0b0
def EN : Nat := 0xb3b30000b3b30000
def EO : Nat := 0xbbaabbaabbaabbaa
def EP : Nat := 0xbcbcbcbcbcbcbcbc
def EQ : Nat := 0xbfbfaaaabfbfaaaa
def ER : Nat := 0xc0c0c0c0c0c0c0c0
def ES : Nat := 0xc4c4c4c4c4c4c4c4
def ET : Nat := 0xcc00cc00cc00cc00
def EU : Nat := 0xcc00fcf0cc00fcf0
def EV : Nat := 0xcccc0000cccc0000
def EW : Nat := 0xcccccccccccccccc
def EX : Nat := 0xcceecceecceeccee
def EY : Nat := 0xccfcccfcccfcccfc
def EZ : Nat := 0xccfeccfeccfeccfe
def FA : Nat := 0xcdcfddffcccccccc
def FB : Nat := 0xcececececececece
def FC : Nat := 0xcf0f0000cf0f0000
def FD : Nat := 0xcf0fcc00cf0fcc00
def FE : Nat := 0xd050d050d050d050
def FF : Nat := 0xd0d0d0d0d0d0d0d0
def FG : Nat := 0xdcdcdcdcdcdcdcdc
def FH : Nat := 0xdcfcdcfcdcfcdcfc
def FI : Nat := 0xdd00dd00dd00dd00
def FJ : Nat := 0xdd550000dd550000
def FK : Nat := 0xdd55d050dd55d050
def FL : Nat := 0xe0e0e0e0e0e0e0e0
def FM : Nat := 0xe4ece4ece4ece4ec
def FN : Nat := 0xeac0eac0eac0eac0
def FO : Nat := 0xeaeaeaeaeaeaeaea
def FP : Nat := 0xeca0eca0eca0eca0
def FQ : Nat := 0xeca0eeaaeca0eeaa
def FR : Nat := 0xececa0a0ececa0a0
def FS : Nat := 0xecececececececec
def FT : Nat := 0xee00ee00ee00ee00
def FU : Nat := 0xee44ee44ee44ee44
def FV : Nat := 0xeeaaeca0eeaaeca0
def FW : Nat := 0xeeaaeeaaeeaaeeaa
def FX : Nat := 0xeecceecceecceecc
def FY : Nat := 0xeeeeeeeeeeeeeeee
def FZ : Nat := 0xf000f000f000f000
def GA : Nat := 0xf000f000f030f030
def GB : Nat := 0xf000f000f0f0f0f0
def GC : Nat := 0xf0f00000f0f00000
def GD : Nat := 0xf0f00000f0f03030
def GE : Nat := 0xf0f00000f0f0f0f0
def GF : Nat := 0xf0f00000f2f02200
def GG : Nat := 0xf0f000f0f0f000f0
def GH : Nat := 0xf0f05050f0f05050
def GI : Nat := 0xf0f0f0f000000000
def GJ : Nat := 0xf0f0f0f0c0c0c0c0
def GK : Nat := 0xf0f0f0f0f0f00000
def GM : Nat := 0xf0f0f0f0f0f0c0c0
def GN : Nat := 0xf0f0f0f0f0f0f0f0
def GO : Nat := 0xf0f0fffff0f00000
def GP : Nat := 0xf0f0fffff0f0cccc
def GQ : Nat := 0xf0ff0000f0ff0000
def GR : Nat := 0xf2f02200f2f02200
def GS : Nat := 0xf2f2f2f2f2f2f2f2
def GT : Nat := 0xf300f300f300f300
def GU : Nat := 0xf3f0f3f0f3f0f3f0
def GV : Nat := 0xf3f30000f3f30000
def GW : Nat := 0xf8f8f8f8f8f8f8f8
def GX : Nat := 0xfa00aa00fa00aa00
def GY : Nat := 0xfaf00000faf00000
def GZ : Nat := 0xfaf0aa00f8f08800
def HA : Nat := 0xfaf0aa00faf0aa00
def HB : Nat := 0xfaf0faf0faf0faf0
def HC : Nat := 0xfafaaaaaf0f00000
def HD : Nat := 0xfafaaaaaf8f88888
def HE : Nat := 0xfafafafafafafafa
def HF : Nat := 0xfc00fc00fc00fc00
def HG : Nat := 0xfcccfcccfcccfccc
def HH : Nat := 0xfcf00000fcf00000
def HI : Nat := 0xfcf0cc00fcf0cc00
def HJ : Nat := 0xfcf0fcf0fcf0fcf0
def HK : Nat := 0xfcfcfcfcfcfcfcfc
def HL : Nat := 0xfefceeccfefceecc
def HM : Nat := 0xfefcfefcfefcfefc
def HN : Nat := 0xfefefefefefefefe
def HO : Nat := 0xff00000000000000
def HP : Nat := 0xff000000ff000000
def HQ : Nat := 0xff00aa00aa00aa00
def HR : Nat := 0xff00ff0000000000
def HS : Nat := 0xff00ff000000ff00
def HT : Nat := 0xff00ff0055005500
def HU : Nat := 0xff00ff00aa00aa00
def HV : Nat := 0xff00ff00cc00cc00
def HW : Nat := 0xff00ff00dd00dd00
def HX : Nat := 0xff00ff00ee00ee00
def HY : Nat := 0xff00ff00ff00ff00
def HZ : Nat := 0xff00ffffcc00cccc
def IA : Nat := 0xff0cff0cff0cff0c
def IB : Nat := 0xff330000ff330000
def IC : Nat := 0xffa0a0a0ffa0a0a0
def ID : Nat := 0xffaaffaaffaaffaa
def IE : Nat := 0xffccffcccccccccc
def IF : Nat := 0xffccffccffccffcc
def IG : Nat := 0xfff0f0f0fff0f0f0
def IH : Nat := 0xfff0fff0fff0fff0
def II : Nat := 0xfffafffafffafffa
def IJ : Nat := 0xfffcfffcfffcfffc
def IK : Nat := 0xffff000000000000
def IL : Nat := 0xffff000000ff0000
def IM : Nat := 0xffff00000f0f0000
def IN : Nat := 0xffff000022002200
def IO : Nat := 0xffff000022222222
def IP : Nat := 0xffff000033003300
def IQ : Nat := 0xffff000055550000
def IR : Nat := 0xffff0000aa000000
def IS : Nat := 0xffff0000cccc0000
def IT : Nat := 0xffff0000ffff0000
def IU : Nat := 0xffff00ff00000000
def IV : Nat := 0xffff00ffcccc00cc
def IW : Nat := 0xffff0c0cffff0c0c
def IX : Nat := 0xffff0f00ffff0f00
def IY : Nat := 0xffff0f0f00000000
def IZ : Nat := 0xffff0f0fcccc0c0c
def JA : Nat := 0xffff220022002200
def JB : Nat := 0xffff22aaffff22aa
def JC : Nat := 0xffff30f0ffff30f0
def JD : Nat := 0xffff4c4cffff4c4c
def JE : Nat := 0xffff555500000000
def JF : Nat := 0xffff5555cccc4444
def JG : Nat := 0xffff5f00ffff5f00
def JH : Nat := 0xffffa0a0ffffa0a0
def JI : Nat := 0xffffaa0088008800
def JJ : Nat := 0xffffaa00aa00aa00
def JK : Nat := 0xffffaa00eeccaa00
def JL : Nat := 0xffffaa00ffffaa00
def JM : Nat := 0xffffaaaaffffaaaa
def JN : Nat := 0xffffc0c0ffffc0c0
def JO : Nat := 0xffffcc00ffffcc00
def JP : Nat := 0xffffcccccccccccc
def JQ : Nat := 0xfffff000fffff000
def JR : Nat := 0xfffff0f0fffff0f0
def JS : Nat := 0xffffff00ffffff00
def JT : Nat := 0xfffffff0fffffff0
def JU : Nat := 0xffffffff00000000
def JV : Nat := 0xffffffff0000aaaa
def JW : Nat := 0xffffffff0000f0f0
def JX : Nat := 0xffffffff0000ff00
def JY : Nat := 0xffffffff33330000
def JZ : Nat := 0xffffffff55ff0000
def KA : Nat := 0xffffffffaa00aa00
def KB : Nat := 0xffffffffaaaa0000
def KC : Nat := 0xffffffffcccccccc
def KD : Nat := 0xffffffffcccceeee
def KE : Nat := 0xffffffffccccfcfc
def KF : Nat := 0xffffffffccccffcc
def KG : Nat := 0xffffffffddffcccc
def KH : Nat := 0xffffffffeecceecc
def KI : Nat := 0xfffffffff000f000
def KJ : Nat := 0xfffffffff0f00000
def KK : Nat := 0xfffffffffaf0aa00
def KL : Nat := 0xfffffffffcccfccc
def KM : Nat := 0xfffffffffcfccccc
def KN : Nat := 0xffffffffffff0000
def KO : Nat := 0xffffffffffffcccc
def n0_T : Nat := 0x2e2e2e2e2e2e2e2e
def n0_R : List Nat := [0,1,2]
def n0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t :=
  mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [2,4,8,32]
def n0_QM : List Nat := [1,16,64,0x80]
def n0_C16 := toC16 n0_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 0 15 4 4 16 0x1111 0xffff n0_PM n0_QM n0_C16 [] := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_h : List Nat := []
def n0_d2 := [[EB,EW,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2 : LevelN true n0_T 2 n0_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n0_cfg (LevelN_nil true n0_T 1) rfl rfl (by decide +kernel)
def n0_x2 := toC16 n0_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len2 : 1 = n0_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 3 :=
  lowSearch n0_B n0_l2 (by decide +kernel)
def n1_T : Nat := 0x3e3e3e3e3e3e3e3e
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := []
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by simp [n1_Z]
def n1_C : List (Nat × List (Nat × Nat × Nat)) := []
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t :=
  mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [2,4,8,16,32]
def n1_QM : List Nat := [1,64,0x80]
def n1_C16 := toC16 n1_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 0 0 7 5 3 8 0x1249 0x7fff n1_PM n1_QM n1_C16 [] := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_h : List Nat := []
def n1_d1 := [[EW,GS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l1 : LevelN true n1_T 1 n1_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n1_cfg (LevelN_nil true n1_T 0) rfl rfl (by decide +kernel)
def n1_x1 := toC16 n1_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len1 : 1 = n1_d1.length := by decide +kernel
def n1_d2 := [[EW,FY,GN],[AT,EW,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l2 : LevelN true n1_T 2 n1_d2 :=
  levelStep_fast (nl := 1) (nx := n1_x1) (hintWords 2 512 [1]) n1_cfg n1_l1 n1_len1 rfl (by decide +kernel)
def n1_x2 := toC16 n1_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len2 : 2 = n1_d2.length := by decide +kernel
def n1_d3 := [[EB,EW,GN]]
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
def n2_d1 := [[CE,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l1 : LevelN true n2_T 1 n2_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n2_cfg (LevelN_nil true n2_T 0) rfl rfl (by decide +kernel)
def n2_x1 := toC16 n2_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len1 : 1 = n2_d1.length := by decide +kernel
def n2_d2 := [[DC,EW,GN],[CC,EW,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l2 : LevelN true n2_T 2 n2_d2 :=
  levelStep_fast (nl := 1) (nx := n2_x1) (hintWords 2 512 [1]) n2_cfg n2_l1 n2_len1 rfl (by decide +kernel)
def n2_x2 := toC16 n2_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len2 : 2 = n2_d2.length := by decide +kernel
def n2_d3 := [[EB,EW,GN]]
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
def n3_T : Nat := 0xaffcaffcaffcaffc
def n3_R : List Nat := [0,1,2,3]
def n3_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_s0 : SliceProp true n3_R n3_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n3_B n1_B n1_L (by decide +kernel)
def n3_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by
  simp only [n3_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n3_s0
def n3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[],[2,3,4,5,6,7,8,9,10,11,13,15],[0,1,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t :=
  mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [4,8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x2000,0x8000]
def n3_QM : List Nat := [1,2,0x1000,0x4000]
def n3_C16 := toC16 n3_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 5 5 15 12 4 16 0x111111111111 0xffffffffffff n3_PM n3_QM n3_C16 [] := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_h : List Nat := [0,1,2,3,4]
def n3_d4 := [[EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l4 : LevelN true n3_T 4 n3_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x8d1000]) n3_cfg (LevelN_nil true n3_T 3) rfl rfl (by decide +kernel)
def n3_x4 := toC16 n3_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len4 : 1 = n3_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 5 :=
  lowSearch n3_B n3_l4 (by decide +kernel)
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
def n4_d1 := [[EW,FL],[FG,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l1 : LevelN true n4_T 1 n4_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n4_cfg (LevelN_nil true n4_T 0) rfl rfl (by decide +kernel)
def n4_x1 := toC16 n4_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len1 : 2 = n4_d1.length := by decide +kernel
def n4_d2 := [[EW,FY,GN],[BL,EW,GN],[DF,EW,GN],[CG,EW,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l2 : LevelN true n4_T 2 n4_d2 :=
  levelStep_fast (nl := 2) (nx := n4_x1) (hintWords 2 512 [2]) n4_cfg n4_l1 n4_len1 rfl (by decide +kernel)
def n4_x2 := toC16 n4_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len2 : 4 = n4_d2.length := by decide +kernel
def n4_d3 := [[EB,EW,GN]]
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
def n5_T : Nat := 0xefa0efa0efa0efa
def n5_R : List Nat := [0,1,2,3]
def n5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_s0 : SliceProp true n5_R n5_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n5_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_s1 : SliceProp true n5_R n5_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n5_B n1_B n1_L (by decide +kernel)
def n5_Z : List SliceD := [(0x3333,3,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by
  simp only [n5_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n5_s0
  · exact n5_s1
def n5_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(1,0,1)]),(1,[(2,0,1)])]
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t :=
  mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800]
def n5_QM : List Nat := [1,4,0x100,0x1000,0x2000,0x4000,0x8000]
def n5_C16 := toC16 n5_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n5_PM n5_QM n5_C16 [] := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_h : List Nat := [0,1,2,3]
def n5_d4 := [[EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l4 : LevelN true n5_T 4 n5_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x14e4]) n5_cfg (LevelN_nil true n5_T 3) rfl rfl (by decide +kernel)
def n5_x4 := toC16 n5_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len4 : 1 = n5_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 5 :=
  lowSearch n5_B n5_l4 (by decide +kernel)
def n6_T : Nat := 0xacacacacacacacac
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [4,8,32,0x80]
def n6_QM : List Nat := [1,2,16,64]
def n6_C16 := toC16 n6_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 15 4 4 16 0x1111 0xffff n6_PM n6_QM n6_C16 [] := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_h : List Nat := []
def n6_d2 := [[EB,EW,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l2 : LevelN true n6_T 2 n6_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n6_cfg (LevelN_nil true n6_T 1) rfl rfl (by decide +kernel)
def n6_x2 := toC16 n6_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len2 : 1 = n6_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 3 :=
  lowSearch n6_B n6_l2 (by decide +kernel)
def n7_T : Nat := 0xaefcaefcaefcaefc
def n7_R : List Nat := [0,1,2,3]
def n7_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s0 : SliceProp true n7_R n7_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n7_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s1 : SliceProp true n7_R n7_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n7_B n6_B n6_L (by decide +kernel)
def n7_Z : List SliceD := [(0x5555,3,[1,2,3],false),(0x3333,3,[0,2,3],false)]
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by
  simp only [n7_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n7_s0
  · exact n7_s1
def n7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[[]],[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [4,8,16,32,64,0x80,0x200,0x400,0x800,0x2000,0x8000]
def n7_QM : List Nat := [1,2,0x100,0x1000,0x4000]
def n7_C16 := toC16 n7_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 2 2 31 11 5 32 0x4210842108421 0x7fffffffffffff n7_PM n7_QM n7_C16 [] := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_h : List Nat := [0,1]
def n7_d3 := [[CP,EW,GN,HY],[EB,GN,HK,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l3 : LevelN true n7_T 3 n7_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n7_cfg (LevelN_nil true n7_T 2) rfl rfl (by decide +kernel)
def n7_x3 := toC16 n7_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len3 : 2 = n7_d3.length := by decide +kernel
def n7_d4 := [[EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l4 : LevelN true n7_T 4 n7_d4 :=
  levelStep_fast (nl := 2) (nx := n7_x3) (hintWords 4 256 [0x78]) n7_cfg n7_l3 n7_len3 rfl (by decide +kernel)
def n7_x4 := toC16 n7_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len4 : 1 = n7_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 5 :=
  lowSearch n7_B n7_l4 (by decide +kernel)
def n8_T : Nat := 0x8af08af08af08af0
def n8_R : List Nat := [0,1,2,3]
def n8_E : List (Nat × Nat × Nat) := [(0,8,9),(1,13,15),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s0 : SliceProp true n8_R n8_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n8_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s1 : SliceProp true n8_R n8_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n8_B n6_B n6_L (by decide +kernel)
def n8_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xcccc,3,[0,2,3],false)]
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by
  simp only [n8_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n8_s0
  · exact n8_s1
def n8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,1)]),(0,[(0,0,2)])]
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[],[4,5,6,7,9,11,15],[0,1,2,3,8,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [16,32,64,0x80,0x200,0x800,0x8000]
def n8_QM : List Nat := [1,2,4,8,0x100,0x400,0x1000,0x2000,0x4000]
def n8_C16 := toC16 n8_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n8_PM n8_QM n8_C16 [] := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_h : List Nat := [0,1,2,3]
def n8_d4 := [[EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l4 : LevelN true n8_T 4 n8_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x7604]) n8_cfg (LevelN_nil true n8_T 3) rfl rfl (by decide +kernel)
def n8_x4 := toC16 n8_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len4 : 1 = n8_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 5 :=
  lowSearch n8_B n8_l4 (by decide +kernel)
def n9_T : Nat := 0x88fa88fa88fa88fa
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := []
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by simp [n9_Z]
def n9_C : List (Nat × List (Nat × Nat × Nat)) := []
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [2,8,16,32,64,0x80,0x800,0x8000]
def n9_QM : List Nat := [1,4,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n9_C16 := toC16 n9_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n9_PM n9_QM n9_C16 [] := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_h : List Nat := []
def n9_d3 := [[EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3 : LevelN true n9_T 3 n9_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n9_cfg (LevelN_nil true n9_T 2) rfl rfl (by decide +kernel)
def n9_x3 := toC16 n9_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len3 : 1 = n9_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 4 :=
  lowSearch n9_B n9_l3 (by decide +kernel)
def n10_T : Nat := 0x88fafff088fafff0
def n10_R : List Nat := [0,1,2,3,4]
def n10_E : List (Nat × Nat × Nat) := [(0,16,17),(1,25,27),(2,0,4),(3,0,8),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s0 : SliceProp true n10_R n10_T (0x11111111,3,[2,3,4],false) :=
  mkSlice (w := 0) n10_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s1 : SliceProp true n10_R n10_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n10_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s2 : SliceProp true n10_R n10_T (0x33333333,5,[2,0,3,4],false) :=
  mkSlice (w := 0) n10_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s3 : SliceProp true n10_R n10_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n10_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s4 : SliceProp true n10_R n10_T (0xf0f0f0f,5,[0,1,3,4],false) :=
  mkSlice (w := 0) n10_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s5 : SliceProp true n10_R n10_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n10_B n9_B n9_L (by decide +kernel)
def n10_Z : List SliceD := [(0x11111111,3,[2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,5,[2,0,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by
  simp only [n10_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n10_s0
  · exact n10_s1
  · exact n10_s2
  · exact n10_s3
  · exact n10_s4
  · exact n10_s5
def n10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(5,[]),(1,[(1,1,2)]),(1,[(2,1,2)]),(1,[]),(3,[(0,0,3)]),(4,[(0,0,3)]),(4,[]),(2,[]),(3,[]),(2,[(1,0,2)]),(3,[(1,1,2)])]
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[[]],[4,5,6,7,8,9,10,11,12,13,14,15,17,19,20,21,22,23,27,31],[0,1,2,3,16,18,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x8000000,0x80000000]
def n10_QM : List Nat := [1,2,4,8,0x10000,0x40000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n10_C16 := toC16 n10_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 12 12 4095 20 12 4096 0x1001001001001001001001001001001001001001001001001001001001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n10_PM n10_QM n10_C16 [] := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_h : List Nat := [0,1,7,4,8,9,2,10,11,5,6,3]
def n10_d3 := [[DW,EW,HP,IH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l3 : LevelN true n10_T 3 n10_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n10_cfg (LevelN_nil true n10_T 2) rfl rfl (by decide +kernel)
def n10_x3 := toC16 n10_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len3 : 1 = n10_d3.length := by decide +kernel
def n10_d4 := [[DW,EW,HY,IH,IT],[DW,EW,GN,HP,HY],[EB,EW,HP,IH,IT],[AI,EB,EW,IH,IT],[EB,EW,HY,IG,IT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l4 : LevelN true n10_T 4 n10_d4 :=
  levelStep_fast (nl := 1) (nx := n10_x3) (hintWords 16 128 [0xccc]) n10_cfg n10_l3 n10_len3 rfl (by decide +kernel)
def n10_x4 := toC16 n10_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len4 : 5 = n10_d4.length := by decide +kernel
def n10_d5 := [[DW,EW,GN,HY,IT],[EB,EW,HY,IH,IT],[EB,EW,GN,HP,HY,IT],[AI,EB,EW,GN,HY,IT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l5 : LevelN true n10_T 5 n10_d5 :=
  levelStep_fast (nl := 5) (nx := n10_x4) (hintWords 32 102 [0xf025c78240d7b8e35a96a5a84c1082d330212802000000]) n10_cfg n10_l4 n10_len4 rfl (by decide +kernel)
def n10_x5 := toC16 n10_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len5 : 4 = n10_d5.length := by decide +kernel
def n10_d6 := [[EB,EW,GN,HY,IT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l6 : LevelN true n10_T 6 n10_d6 :=
  levelStep_fast (nl := 4) (nx := n10_x5) (hintWords 16 128 [0xf11e7117777d7798118098088070704411c040404040040040]) n10_cfg n10_l5 n10_len5 rfl (by decide +kernel)
def n10_x6 := toC16 n10_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len6 : 1 = n10_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 7 :=
  lowSearch n10_B n10_l6 (by decide +kernel)
def n11_T : Nat := 0x1a1a1a1a1a1a1a1a
def n11_R : List Nat := [0,1,2]
def n11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
def n11_Z : List SliceD := []
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by simp [n11_Z]
def n11_C : List (Nat × List (Nat × Nat × Nat)) := []
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t :=
  mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [2,8,16]
def n11_QM : List Nat := [1,4,32,64,0x80]
def n11_C16 := toC16 n11_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 0 0 31 3 5 32 0x421 0x7fff n11_PM n11_QM n11_C16 [] := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_h : List Nat := []
def n11_d1 := [[EB,EM],[FO,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l1 : LevelN true n11_T 1 n11_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n11_cfg (LevelN_nil true n11_T 0) rfl rfl (by decide +kernel)
def n11_x1 := toC16 n11_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len1 : 2 = n11_d1.length := by decide +kernel
def n11_d2 := [[EB,FY,GN],[CC,EB,GN],[EB,ER,GN],[BP,EB,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l2 : LevelN true n11_T 2 n11_d2 :=
  levelStep_fast (nl := 2) (nx := n11_x1) (hintWords 2 512 [2]) n11_cfg n11_l1 n11_len1 rfl (by decide +kernel)
def n11_x2 := toC16 n11_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len2 : 4 = n11_d2.length := by decide +kernel
def n11_d3 := [[EB,EW,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l3 : LevelN true n11_T 3 n11_d3 :=
  levelStep_fast (nl := 4) (nx := n11_x2) (hintWords 4 256 [0xe4]) n11_cfg n11_l2 n11_len2 rfl (by decide +kernel)
def n11_x3 := toC16 n11_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len3 : 1 = n11_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 4 :=
  lowSearch n11_B n11_l3 (by decide +kernel)
def n12_T : Nat := 0x1e1e1e1e1e1e1e1e
def n12_R : List Nat := [0,1,2]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := []
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by simp [n12_Z]
def n12_C : List (Nat × List (Nat × Nat × Nat)) := []
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,4,8,16]
def n12_QM : List Nat := [1,32,64,0x80]
def n12_C16 := toC16 n12_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 0 0 15 4 4 16 0x1111 0xffff n12_PM n12_QM n12_C16 [] := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_h : List Nat := []
def n12_d1 := [[FY,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l1 : LevelN true n12_T 1 n12_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n12_cfg (LevelN_nil true n12_T 0) rfl rfl (by decide +kernel)
def n12_x1 := toC16 n12_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len1 : 1 = n12_d1.length := by decide +kernel
def n12_d2 := [[EB,FY,GN],[FY,GN],[BL,EW,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l2 : LevelN true n12_T 2 n12_d2 :=
  levelStep_fast (nl := 1) (nx := n12_x1) (hintWords 2 512 [0]) n12_cfg n12_l1 n12_len1 rfl (by decide +kernel)
def n12_x2 := toC16 n12_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len2 : 3 = n12_d2.length := by decide +kernel
def n12_d3 := [[EB,EW,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3 : LevelN true n12_T 3 n12_d3 :=
  levelStep_fast (nl := 3) (nx := n12_x2) (hintWords 8 170 [0x5458]) n12_cfg n12_l2 n12_len2 rfl (by decide +kernel)
def n12_x3 := toC16 n12_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len3 : 1 = n12_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 4 :=
  lowSearch n12_B n12_l3 (by decide +kernel)
def n13_T : Nat := 0x606060606060606
def n13_R : List Nat := [0,1,2]
def n13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := []
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by simp [n13_Z]
def n13_C : List (Nat × List (Nat × Nat × Nat)) := []
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [2,4]
def n13_QM : List Nat := [1,8,16,32,64,0x80]
def n13_C16 := toC16 n13_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 0 0 63 2 6 64 65 0xfff n13_PM n13_QM n13_C16 [] := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_h : List Nat := []
def n13_d1 := [[HE,HK],[AT,AU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l1 : LevelN true n13_T 1 n13_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n13_cfg (LevelN_nil true n13_T 0) rfl rfl (by decide +kernel)
def n13_x1 := toC16 n13_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len1 : 2 = n13_d1.length := by decide +kernel
def n13_d2 := [[EB,GN,HK],[AT,EW,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l2 : LevelN true n13_T 2 n13_d2 :=
  levelStep_fast (nl := 2) (nx := n13_x1) (hintWords 2 512 [2]) n13_cfg n13_l1 n13_len1 rfl (by decide +kernel)
def n13_x2 := toC16 n13_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len2 : 2 = n13_d2.length := by decide +kernel
def n13_d3 := [[EB,EW,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l3 : LevelN true n13_T 3 n13_d3 :=
  levelStep_fast (nl := 2) (nx := n13_x2) (hintWords 4 256 [0xc6]) n13_cfg n13_l2 n13_len2 rfl (by decide +kernel)
def n13_x3 := toC16 n13_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len3 : 1 = n13_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 4 :=
  lowSearch n13_B n13_l3 (by decide +kernel)
def n14_T : Nat := 0x35a035a035a035a
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s0 : SliceProp true n14_R n14_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n14_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s1 : SliceProp true n14_R n14_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n14_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s2 : SliceProp true n14_R n14_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n14_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s3 : SliceProp true n14_R n14_T (0xf0f,3,[0,3,1],false) :=
  mkSlice (w := 0) n14_B n0_B n0_L (by decide +kernel)
def n14_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,3,[0,3,1],false)]
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by
  simp only [n14_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n14_s0
  · exact n14_s1
  · exact n14_s2
  · exact n14_s3
def n14_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[(1,0,2)]),(2,[(2,0,2)]),(3,[]),(2,[]),(0,[]),(1,[(1,0,1)]),(2,[(1,0,2),(1,1,2)]),(1,[]),(2,[(1,1,2)])]
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[]],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [2,8,16,64,0x100,0x200]
def n14_QM : List Nat := [1,4,32,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n14_C16 := toC16 n14_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 9 9 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n14_PM n14_QM n14_C16 [] := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_h : List Nat := [3,4,5,2,0,7,6,1,8]
def n14_d3 := [[EW,GN,ID,IH],[AY,EW,GN,ID],[EJ,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l3 : LevelN true n14_T 3 n14_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x16e]) n14_cfg (LevelN_nil true n14_T 2) rfl rfl (by decide +kernel)
def n14_x3 := toC16 n14_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len3 : 3 = n14_d3.length := by decide +kernel
def n14_d4 := [[EW,GN,HY,ID],[EB,EW,GN,HY,IH],[AY,EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l4 : LevelN true n14_T 4 n14_d4 :=
  levelStep_fast (nl := 3) (nx := n14_x3) (hintWords 16 128 [0xa374b378941a9050055050]) n14_cfg n14_l3 n14_len3 rfl (by decide +kernel)
def n14_x4 := toC16 n14_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len4 : 3 = n14_d4.length := by decide +kernel
def n14_d5 := [[EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l5 : LevelN true n14_T 5 n14_d5 :=
  levelStep_fast (nl := 3) (nx := n14_x4) (hintWords 16 128 [0xb2a233337327333244494424423333]) n14_cfg n14_l4 n14_len4 rfl (by decide +kernel)
def n14_x5 := toC16 n14_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len5 : 1 = n14_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 6 :=
  lowSearch n14_B n14_l5 (by decide +kernel)
def n15_T : Nat := 0x35e035e035e035e
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s0 : SliceProp true n15_R n15_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n15_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s1 : SliceProp true n15_R n15_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n15_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s2 : SliceProp true n15_R n15_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n15_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s3 : SliceProp true n15_R n15_T (0xff,4,[1,0,2],false) :=
  mkSlice (w := 0) n15_B n1_B n1_L (by decide +kernel)
def n15_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0x3333,4,[0,3,2],false),(0xf0f,4,[0,1,3],false),(0xff,4,[1,0,2],false)]
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n15_s0
  · exact n15_s1
  · exact n15_s2
  · exact n15_s3
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[(1,0,2)]),(2,[(2,0,2)]),(2,[]),(0,[]),(3,[]),(1,[]),(2,[(1,0,1)]),(3,[(1,0,1)]),(1,[(1,0,1)]),(0,[(1,0,1)]),(1,[(2,0,1)]),(3,[(1,0,2)]),(0,[(2,0,1)])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[[],[0,2]],[1,2,3,4,6,8,9],[0,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [2,4,8,16,64,0x100,0x200]
def n15_QM : List Nat := [1,32,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 13 13 511 7 9 512 0x40201008040201 0x7fffffffffffffff n15_PM n15_QM n15_C16 [] := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_h : List Nat := [2,3,4,5,9,11,1,0,8,10,6,12,7]
def n15_d3 := [[AE,EW,GN,ID],[AG,EW,GN,ID],[EB,EZ,GN,HY],[EB,HK,ID,IH],[AH,EW,GN,ID],[HK,ID,IH],[AH,GN,HK,ID],[AH,EB,HK,IH],[AV,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3 : LevelN true n15_T 3 n15_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x8908b298]) n15_cfg (LevelN_nil true n15_T 2) rfl rfl (by decide +kernel)
def n15_x3 := toC16 n15_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len3 : 9 = n15_d3.length := by decide +kernel
def n15_d4 := [[EB,FY,GN,HK,HY],[EB,EW,GN,HN,HY],[AE,EB,EW,GN,HY],[EB,GN,HK,HY,IF],[BR,EB,EW,GN,HY],[EB,EW,GN,HY,II],[AG,EB,EW,GN,HY],[BT,EB,EW,GN,HY],[EB,GN,HK,HY,ID],[AA,EW,GN,HK,HY],[EB,EW,GN,ID,IH],[AH,EB,EW,GN,HY],[EB,GN,HK,HN,HY],[BT,EW,GN,HY,ID],[GN,HK,HY,ID],[AA,GN,HK,HY],[EB,HK,HY,IH],[EB,GN,HK,HY,IJ],[AH,EB,GN,HK,HY],[AA,AU,GN,HY],[BU,EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l4 : LevelN true n15_T 4 n15_d4 :=
  levelStep_fast (nl := 9) (nx := n15_x3) (hintWords 32 102 [0xa80c632aa6526512ee2115745a52b5c9700ad4102529485219af800024b0200820ec6888501ab4282520191c578444bb4e115846]) n15_cfg n15_l3 n15_len3 rfl (by decide +kernel)
def n15_x4 := toC16 n15_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len4 : 21 = n15_d4.length := by decide +kernel
def n15_d5 := [[EB,EW,FY,GN,HY],[EB,EW,GN,HE,HY],[EB,EW,GN,HK,HY],[EB,GN,HK,HY],[AA,EW,GN,HY],[EB,EW,GN,HY,IH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l5 : LevelN true n15_T 5 n15_d5 :=
  levelStep_fast (nl := 21) (nx := n15_x4) (hintWords 64 85 [0x96490890820821189c40ac1422c540b0820850850825aaa433832421493491134840c24453850820e508208308210f8c40a43821c714d0c30e21861431430c3,0x20840840820a116714209d0acd83483104c845c404404410410180a7160440c40430c10c30c30c32df78b08209d08214208b7096d52ef]) n15_cfg n15_l4 n15_len4 rfl (by decide +kernel)
def n15_x5 := toC16 n15_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len5 : 6 = n15_d5.length := by decide +kernel
def n15_d6 := [[EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l6 : LevelN true n15_T 6 n15_d6 :=
  levelStep_fast (nl := 6) (nx := n15_x5) (hintWords 32 102 [0x20a422168415cb0788911daa410dc228da3]) n15_cfg n15_l5 n15_len5 rfl (by decide +kernel)
def n15_x6 := toC16 n15_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len6 : 1 = n15_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 7 :=
  lowSearch n15_B n15_l6 (by decide +kernel)
def n16_T : Nat := 0x3ec03ec03ec03ec
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s0 : SliceProp true n16_R n16_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n16_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s1 : SliceProp true n16_R n16_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n16_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s2 : SliceProp true n16_R n16_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n16_B n4_B n4_L (by decide +kernel)
def n16_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false)]
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n16_s0
  · exact n16_s1
  · exact n16_s2
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,1,2)]),(0,[(0,1,2),(1,0,3)]),(0,[(3,1,2)])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [4,8,32,64,0x80,0x100,0x200]
def n16_QM : List Nat := [1,2,16,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n16_C16 := toC16 n16_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n16_PM n16_QM n16_C16 [] := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_h : List Nat := [0,2,1,4,3,5]
def n16_d3 := [[EB,GN,HG,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3 : LevelN true n16_T 3 n16_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n16_cfg (LevelN_nil true n16_T 2) rfl rfl (by decide +kernel)
def n16_x3 := toC16 n16_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len3 : 1 = n16_d3.length := by decide +kernel
def n16_d4 := [[EB,EW,FZ,GN,HY],[EB,EW,GN,HY,IH],[AF,EB,EW,GN,HY],[AY,EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l4 : LevelN true n16_T 4 n16_d4 :=
  levelStep_fast (nl := 1) (nx := n16_x3) (hintWords 8 170 [0xa09042cc1]) n16_cfg n16_l3 n16_len3 rfl (by decide +kernel)
def n16_x4 := toC16 n16_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len4 : 4 = n16_d4.length := by decide +kernel
def n16_d5 := [[EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l5 : LevelN true n16_T 5 n16_d5 :=
  levelStep_fast (nl := 4) (nx := n16_x4) (hintWords 16 128 [0x98762222222222000100100000000100]) n16_cfg n16_l4 n16_len4 rfl (by decide +kernel)
def n16_x5 := toC16 n16_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len5 : 1 = n16_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 6 :=
  lowSearch n16_B n16_l5 (by decide +kernel)
def n17_T : Nat := 0x3e003e003e003e
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s0 : SliceProp true n17_R n17_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n17_B n13_B n13_L (by decide +kernel)
def n17_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n17_s0
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[],[1,2,3,4,5],[0,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,4,8,16,32]
def n17_QM : List Nat := [1,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n17_C16 := toC16 n17_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n17_PM n17_QM n17_C16 [] := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_h : List Nat := [0,1,2,3,4]
def n17_d4 := [[EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l4 : LevelN true n17_T 4 n17_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23440000]) n17_cfg (LevelN_nil true n17_T 3) rfl rfl (by decide +kernel)
def n17_x4 := toC16 n17_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len4 : 1 = n17_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 5 :=
  lowSearch n17_B n17_l4 (by decide +kernel)
def n18_T : Nat := 0xff80ff80ff80ff8
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s0 : SliceProp true n18_R n18_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n18_B n1_B n1_L (by decide +kernel)
def n18_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n18_s0
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[],[3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x400,0x800]
def n18_QM : List Nat := [1,2,4,0x1000,0x2000,0x4000,0x8000]
def n18_C16 := toC16 n18_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n18_PM n18_QM n18_C16 [] := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_h : List Nat := [0,1,2,3,4]
def n18_d4 := [[EB,EW,GN,HY]]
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
def n19_T : Nat := 0xf33ec000f33ec
def n19_R : List Nat := [0,1,2,3,4]
def n19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s0 : SliceProp true n19_R n19_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n19_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s1 : SliceProp true n19_R n19_T (0xaaaaaaaa,7,[1,2,3,4],false) :=
  mkSlice (w := 1) n19_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s2 : SliceProp true n19_R n19_T (0x33333333,6,[0,3,2,4],false) :=
  mkSlice (w := 0) n19_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s3 : SliceProp true n19_R n19_T (0x5050505,4,[1,4,3],false) :=
  mkSlice (w := 0) n19_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s4 : SliceProp true n19_R n19_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n19_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s5 : SliceProp true n19_R n19_T (0xff00ff,5,[1,0,4,2],false) :=
  mkSlice (w := 0) n19_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s6 : SliceProp true n19_R n19_T (0xffff,5,[0,2,1,3],false) :=
  mkSlice (w := 0) n19_B n18_B n18_L (by decide +kernel)
def n19_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0xaaaaaaaa,7,[1,2,3,4],false),(0x33333333,6,[0,3,2,4],false),(0x5050505,4,[1,4,3],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff,5,[1,0,4,2],false),(0xffff,5,[0,2,1,3],false)]
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n19_s0
  · exact n19_s1
  · exact n19_s2
  · exact n19_s3
  · exact n19_s4
  · exact n19_s5
  · exact n19_s6
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(3,[]),(2,[]),(5,[]),(6,[]),(0,[]),(1,[]),(1,[(1,0,3)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(1,[(1,2,3)])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[],[2,3,5,6,7,8,9,12,13,16,17,18,19],[0,1,4,10,11,14,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [4,8,32,64,0x80,0x100,0x200,0x1000,0x2000,0x10000,0x20000,0x40000,0x80000]
def n19_QM : List Nat := [1,2,16,0x400,0x800,0x4000,0x8000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n19_C16 := toC16 n19_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 11 11 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n19_PM n19_QM n19_C16 [] := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_h : List Nat := [1,2,0,3,4,5,6,7,8,9,10]
def n19_d7 := [[EB,EW,GN,HY,IT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l7 : LevelN true n19_T 7 n19_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x43a3010409180342272432231001451654351653610051221221]) n19_cfg (LevelN_nil true n19_T 6) rfl rfl (by decide +kernel)
def n19_x7 := toC16 n19_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len7 : 1 = n19_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 8 :=
  lowSearch n19_B n19_l7 (by decide +kernel)
def n20_T : Nat := 0x6a6a6a6a6a6a6a6a
def n20_R : List Nat := [0,1,2]
def n20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := []
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by simp [n20_Z]
def n20_C : List (Nat × List (Nat × Nat × Nat)) := []
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [2,8,32,64]
def n20_QM : List Nat := [1,4,16,0x80]
def n20_C16 := toC16 n20_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 0 0 15 4 4 16 0x1111 0xffff n20_PM n20_QM n20_C16 [] := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_h : List Nat := []
def n20_d1 := [[EB,ER]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l1 : LevelN true n20_T 1 n20_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n20_cfg (LevelN_nil true n20_T 0) rfl rfl (by decide +kernel)
def n20_x1 := toC16 n20_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len1 : 1 = n20_d1.length := by decide +kernel
def n20_d2 := [[EB,ER,EW],[EB,ER],[AU,EB,EW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l2 : LevelN true n20_T 2 n20_d2 :=
  levelStep_fast (nl := 1) (nx := n20_x1) (hintWords 2 512 [0]) n20_cfg n20_l1 n20_len1 rfl (by decide +kernel)
def n20_x2 := toC16 n20_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len2 : 3 = n20_d2.length := by decide +kernel
def n20_d3 := [[EB,EW,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l3 : LevelN true n20_T 3 n20_d3 :=
  levelStep_fast (nl := 3) (nx := n20_x2) (hintWords 8 170 [0x5458]) n20_cfg n20_l2 n20_len2 rfl (by decide +kernel)
def n20_x3 := toC16 n20_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len3 : 1 = n20_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 4 :=
  lowSearch n20_B n20_l3 (by decide +kernel)
def n21_T : Nat := 0x788078807880788
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s0 : SliceProp true n21_R n21_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n21_B n11_B n11_L (by decide +kernel)
def n21_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n21_s0
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[],[3,7,8,9,10],[0,1,2,4,5,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [8,0x80,0x100,0x200,0x400]
def n21_QM : List Nat := [1,2,4,16,32,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n21_C16 := toC16 n21_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n21_PM n21_QM n21_C16 [] := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_h : List Nat := [0,1,2]
def n21_d4 := [[EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l4 : LevelN true n21_T 4 n21_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x2400]) n21_cfg (LevelN_nil true n21_T 3) rfl rfl (by decide +kernel)
def n21_x4 := toC16 n21_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len4 : 1 = n21_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 5 :=
  lowSearch n21_B n21_l4 (by decide +kernel)
def n22_T : Nat := 0x1bec1bec1bec1bec
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s0 : SliceProp true n22_R n22_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n22_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s1 : SliceProp true n22_R n22_T (0x3333,4,[3,0,2],false) :=
  mkSlice (w := 0) n22_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s2 : SliceProp true n22_R n22_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n22_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s3 : SliceProp true n22_R n22_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n22_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s4 : SliceProp true n22_R n22_T (0xff00,3,[2,1,0],true) :=
  mkSlice (w := 8) n22_B n6_B n6_L (by decide +kernel)
def n22_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[3,0,2],false),(0xf0f,4,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,3,[2,1,0],true)]
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n22_s0
  · exact n22_s1
  · exact n22_s2
  · exact n22_s3
  · exact n22_s4
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(4,[]),(3,[]),(1,[]),(2,[]),(0,[(1,0,2)]),(3,[(2,0,1)]),(1,[(0,1,2)]),(2,[(0,0,2)]),(0,[(2,0,2)]),(1,[(2,1,2)])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[[]],[2,3,5,6,7,8,9,11,12],[0,1,4,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [4,8,32,64,0x80,0x100,0x200,0x800,0x1000]
def n22_QM : List Nat := [1,2,16,0x400,0x2000,0x4000,0x8000]
def n22_C16 := toC16 n22_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 11 11 127 9 7 128 0x102040810204081 0x7fffffffffffffff n22_PM n22_QM n22_C16 [] := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_h : List Nat := [0,1,2,4,3,5,7,6,8,9,10]
def n22_d2 := [[DP,FM,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l2 : LevelN true n22_T 2 n22_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n22_cfg (LevelN_nil true n22_T 1) rfl rfl (by decide +kernel)
def n22_x2 := toC16 n22_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len2 : 1 = n22_d2.length := by decide +kernel
def n22_d3 := [[DF,DP,FX,HY],[CD,DF,DP,HY],[DF,DV,EW,HY],[DD,DF,EW,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l3 : LevelN true n22_T 3 n22_d3 :=
  levelStep_fast (nl := 1) (nx := n22_x2) (hintWords 16 128 [0xb9]) n22_cfg n22_l2 n22_len2 rfl (by decide +kernel)
def n22_x3 := toC16 n22_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len3 : 4 = n22_d3.length := by decide +kernel
def n22_d4 := [[BK,EB,EW,GN,HY],[EB,EW,FI,GN,HY],[AT,BL,EW,HY],[BL,DP,EW,GN,HY],[DF,DP,EW,HY],[DF,EB,EW,HY,IF],[BS,DF,EB,EW,HY],[AT,EB,EW,HY,IF],[AT,BS,EB,EW,HY],[DP,EB,FX,GN,HY],[EB,EW,FX,GN,HY],[EB,FX,GN,HY],[CD,DP,EB,GN,HY],[EB,EW,EX,GN,HY],[DV,EB,EW,GN,HY],[DD,EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l4 : LevelN true n22_T 4 n22_d4 :=
  levelStep_fast (nl := 4) (nx := n22_x3) (hintWords 16 128 [0xed5c555b95e00d50077cb788882210066665]) n22_cfg n22_l3 n22_len3 rfl (by decide +kernel)
def n22_x4 := toC16 n22_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len4 : 16 = n22_d4.length := by decide +kernel
def n22_d5 := [[BL,EB,EW,GN,HY],[DF,EB,EW,HY],[AT,EB,EW,HY],[DP,EB,EW,GN,HY],[AA,EB,EW,GN,HY],[EB,EW,GN,HY,IF],[BS,EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l5 : LevelN true n22_T 5 n22_d5 :=
  levelStep_fast (nl := 16) (nx := n22_x4) (hintWords 32 102 [0x20001e8038000104220c775dab41843354940000006800000842108421004089e070000078000000e0210842108421002001cd30000000036042b2084400003,0x2308e7118c8211021d000b08441090230842300439940a50802100021204411870100401]) n22_cfg n22_l4 n22_len4 rfl (by decide +kernel)
def n22_x5 := toC16 n22_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len5 : 7 = n22_d5.length := by decide +kernel
def n22_d6 := [[EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l6 : LevelN true n22_T 6 n22_d6 :=
  levelStep_fast (nl := 7) (nx := n22_x5) (hintWords 32 102 [0x441122380c821100f0380d1018402c03]) n22_cfg n22_l5 n22_len5 rfl (by decide +kernel)
def n22_x6 := toC16 n22_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len6 : 1 = n22_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 7 :=
  lowSearch n22_B n22_l6 (by decide +kernel)
def n23_T : Nat := 0xbf80bf80bf80bf8
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s0 : SliceProp true n23_R n23_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n23_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s1 : SliceProp true n23_R n23_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n23_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s2 : SliceProp true n23_R n23_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n23_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s3 : SliceProp true n23_R n23_T (0xf0f,3,[0,3,1],false) :=
  mkSlice (w := 0) n23_B n6_B n6_L (by decide +kernel)
def n23_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0xaaaa,4,[1,2,3],false),(0xcccc,3,[0,2,3],false),(0xf0f,3,[0,3,1],false)]
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n23_s0
  · exact n23_s1
  · exact n23_s2
  · exact n23_s3
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[]),(1,[(2,0,1),(1,2,3)]),(0,[(3,0,1),(2,2,3)]),(0,[(3,0,1)]),(1,[(2,0,1)]),(0,[(0,1,2)]),(1,[(2,0,2)])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[[]],[3,4,5,6,7,8,9,11],[0,1,2,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x800]
def n23_QM : List Nat := [1,2,4,0x400,0x1000,0x2000,0x4000,0x8000]
def n23_C16 := toC16 n23_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n23_PM n23_QM n23_C16 [] := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_h : List Nat := [0,2,1,3,4,5,6,7,8,9]
def n23_d3 := [[EB,EW,GN,IA],[EB,EW,GN,GT],[AU,EB,GN,IA],[AU,EB,GN,GT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3 : LevelN true n23_T 3 n23_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0xb2c]) n23_cfg (LevelN_nil true n23_T 2) rfl rfl (by decide +kernel)
def n23_x3 := toC16 n23_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len3 : 4 = n23_d3.length := by decide +kernel
def n23_d4 := [[EB,GN,HK,HY],[AU,EB,EW,GN,HY],[AU,EB,GN,HY],[EB,ET,EW,GN,HY],[AD,EB,EW,GN,HY],[EB,EW,GN,HY,IH],[AY,EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4 : LevelN true n23_T 4 n23_d4 :=
  levelStep_fast (nl := 4) (nx := n23_x3) (hintWords 16 128 [0x9811dc0076076ba23010011]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_x4 := toC16 n23_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len4 : 7 = n23_d4.length := by decide +kernel
def n23_d5 := [[EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5 : LevelN true n23_T 5 n23_d5 :=
  levelStep_fast (nl := 7) (nx := n23_x4) (hintWords 32 102 [0x2017840e0340c5a8011084208c421044200062]) n23_cfg n23_l4 n23_len4 rfl (by decide +kernel)
def n23_x5 := toC16 n23_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len5 : 1 = n23_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 6 :=
  lowSearch n23_B n23_l5 (by decide +kernel)
def n24_T : Nat := 0x8ea08ea08ea08ea
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s0 : SliceProp true n24_R n24_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n24_B n0_B n0_L (by decide +kernel)
def n24_Z : List SliceD := [(0xcccc,3,[0,2,3],false)]
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n24_s0
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[],[1,3,5,6,7,11],[0,2,4,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [2,8,32,64,0x80,0x800]
def n24_QM : List Nat := [1,4,16,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n24_C16 := toC16 n24_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n24_PM n24_QM n24_C16 [] := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_h : List Nat := [0]
def n24_d4 := [[EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l4 : LevelN true n24_T 4 n24_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n24_cfg (LevelN_nil true n24_T 3) rfl rfl (by decide +kernel)
def n24_x4 := toC16 n24_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len4 : 1 = n24_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 5 :=
  lowSearch n24_B n24_l4 (by decide +kernel)
def n25_T : Nat := 0xacecacecacecacec
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := []
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by simp [n25_Z]
def n25_C : List (Nat × List (Nat × Nat × Nat)) := []
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x2000,0x8000]
def n25_QM : List Nat := [1,2,16,0x100,0x200,0x1000,0x4000]
def n25_C16 := toC16 n25_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n25_PM n25_QM n25_C16 [] := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_h : List Nat := []
def n25_d3 := [[EB,EW,GN,HY]]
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
def n26_T : Nat := 0x38feca0038feca0
def n26_R : List Nat := [0,1,2,3,4]
def n26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s0 : SliceProp true n26_R n26_T (0x55555555,5,[1,3,2,4],false) :=
  mkSlice (w := 0) n26_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s1 : SliceProp true n26_R n26_T (0xaaaaaaaa,7,[1,2,3,4],false) :=
  mkSlice (w := 1) n26_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s2 : SliceProp true n26_R n26_T (0x330033,4,[0,4,2],false) :=
  mkSlice (w := 0) n26_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s3 : SliceProp true n26_R n26_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n26_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s4 : SliceProp true n26_R n26_T (0x5050505,4,[4,1,3],false) :=
  mkSlice (w := 0) n26_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s5 : SliceProp true n26_R n26_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n26_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s6 : SliceProp true n26_R n26_T (0xff00ff,5,[0,1,4,2],false) :=
  mkSlice (w := 0) n26_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s7 : SliceProp true n26_R n26_T (0xff00ff00,6,[0,1,2,4],false) :=
  mkSlice (w := 8) n26_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s8 : SliceProp true n26_R n26_T (0xffff0000,4,[3,2,1,0],true) :=
  mkSlice (w := 16) n26_B n25_B n25_L (by decide +kernel)
def n26_Z : List SliceD := [(0x55555555,5,[1,3,2,4],false),(0xaaaaaaaa,7,[1,2,3,4],false),(0x330033,4,[0,4,2],false),(0xcccccccc,6,[0,2,3,4],false),(0x5050505,4,[4,1,3],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff,5,[0,1,4,2],false),(0xff00ff00,6,[0,1,2,4],false),(0xffff0000,4,[3,2,1,0],true)]
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n26_s0
  · exact n26_s1
  · exact n26_s2
  · exact n26_s3
  · exact n26_s4
  · exact n26_s5
  · exact n26_s6
  · exact n26_s7
  · exact n26_s8
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(2,0,1)]),(7,[(3,0,2)]),(8,[]),(7,[(0,1,2)]),(7,[(1,1,2)]),(7,[(2,1,2)]),(7,[(3,1,2)]),(6,[]),(7,[]),(7,[(0,1,3)]),(7,[(3,1,3)]),(7,[(0,2,3)]),(7,[(3,2,3)]),(3,[]),(2,[]),(1,[]),(4,[]),(5,[]),(3,[(0,0,1)]),(2,[(0,0,2)]),(6,[(0,0,3)]),(7,[(0,0,2)]),(2,[(3,0,2)]),(4,[(2,1,2)]),(2,[(1,0,1),(0,2,3)]),(7,[(0,0,2),(2,1,4)]),(6,[(3,0,3)]),(7,[(0,0,2),(1,3,4)]),(4,[(0,1,2)]),(5,[(0,1,2)]),(7,[(0,0,2),(3,2,3)]),(0,[(0,2,3)]),(1,[(3,1,3)]),(1,[(0,0,2),(1,1,4)]),(7,[(0,0,2),(1,1,4)]),(3,[(0,0,1),(1,2,4)]),(1,[(0,0,2)]),(7,[(0,0,2),(0,2,3)]),(0,[(3,2,3)]),(7,[(3,2,3),(0,0,2)]),(0,[(0,0,1),(2,2,4)]),(3,[(0,0,1),(3,2,4)]),(3,[(3,0,1)]),(0,[(0,0,1),(1,2,4)]),(1,[(0,0,2),(3,1,4)]),(7,[(0,0,2),(1,1,2)]),(3,[(0,0,1),(1,1,2)]),(7,[(0,0,2),(3,1,2)]),(7,[(3,1,2),(0,0,2)]),(3,[(2,1,2),(0,0,1)]),(1,[(0,0,2),(0,0,3)]),(0,[(0,0,1),(0,2,3)]),(3,[(0,0,1),(0,1,3)]),(1,[(0,0,2),(1,1,3)]),(0,[(3,2,3),(0,0,1)]),(3,[(3,1,3),(0,0,1)]),(1,[(2,0,2)]),(5,[(2,1,2)]),(1,[(2,0,2),(1,1,3)]),(1,[(0,0,3),(1,1,4)]),(1,[(0,0,3)]),(1,[(2,0,3)]),(3,[(0,0,1),(3,1,3)]),(7,[(0,2,3),(0,0,2)]),(1,[(1,1,3)]),(1,[(0,2,3)]),(1,[(2,2,3)]),(1,[(0,0,1),(2,3,4)]),(7,[(1,1,3)]),(6,[(0,1,3),(2,2,4)]),(6,[(0,1,3)]),(7,[(2,1,2),(2,0,4)]),(1,[(2,0,1)]),(7,[(2,0,1)]),(1,[(0,0,2),(1,3,4)]),(1,[(0,0,2),(2,3,4)]),(1,[(0,1,3)]),(7,[(0,2,3),(1,1,4)]),(7,[(1,2,3),(0,0,4)]),(7,[(1,2,3)]),(1,[(2,1,3)]),(7,[(2,2,3)]),(7,[(3,2,3),(2,0,4)]),(7,[(2,0,1),(2,2,4)]),(3,[(2,0,2),(2,1,4)]),(3,[(2,0,2)]),(3,[(1,1,2),(0,0,4)]),(7,[(1,1,2),(3,1,2)]),(3,[(2,1,2),(1,1,2)]),(3,[(1,1,2)]),(7,[(1,1,2),(0,0,4)]),(3,[(2,1,2),(1,3,4)]),(7,[(2,1,3)]),(3,[(2,1,2),(2,3,4)]),(1,[(0,0,2),(2,1,4)]),(3,[(2,1,2)]),(7,[(3,1,2),(0,0,4)]),(3,[(2,1,2),(0,0,4)]),(3,[(1,2,3)]),(3,[(3,2,3)]),(6,[(0,1,2)]),(3,[(2,1,3)]),(3,[(1,1,3)]),(1,[(0,1,3),(0,0,2)]),(3,[(0,1,3)]),(1,[(1,1,3),(0,0,2)]),(3,[(1,1,3),(0,0,4)]),(1,[(2,1,3),(0,0,2)]),(3,[(3,1,3),(2,0,4)]),(1,[(3,1,3),(0,0,2)]),(3,[(3,1,3)]),(1,[(2,0,2),(3,1,3)]),(1,[(3,1,2)]),(7,[(1,0,3)]),(7,[(2,0,3)])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[[]],[5,7,10,11,13,14,15,16,17,18,19,23,24,25],[0,1,2,3,4,6,8,9,12,20,21,22,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [32,0x80,0x400,0x800,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x800000,0x1000000,0x2000000]
def n26_QM : List Nat := [1,2,4,8,16,64,0x100,0x200,0x1000,0x100000,0x200000,0x400000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n26_C16 := toC16 n26_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 117 117 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n26_PM n26_QM n26_C16 [] := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_h : List Nat := [16,9,18,30,0,4,19,22,10,21,1,31,23,15,25,17,38,20,14,2,13,59,28,81,35,83,11,58,33,12,8]
def n26_d2 := [[BA,FP,IB],[BV,FC,FP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l2 : LevelN true n26_T 2 n26_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 102 [30]) n26_cfg (LevelN_nil true n26_T 1) rfl rfl (by decide +kernel)
def n26_x2 := toC16 n26_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len2 : 2 = n26_d2.length := by decide +kernel
def n26_d3 := [[AD,FP,GC,IT],[AD,BA,FP,IT],[AD,DF,HI,IT],[EW,FC,FP,IT],[BQ,BV,FP,IT],[EW,FD,FP,IT],[BV,DF,ET,FC],[BJ,BV,ET,FC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l3 : LevelN true n26_T 3 n26_d3 :=
  levelStep_fast (nl := 2) (nx := n26_x2) (hintWords 128 73 [0xec7bb1e55dbb75]) n26_cfg n26_l2 n26_len2 rfl (by decide +kernel)
def n26_x3 := toC16 n26_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len3 : 8 = n26_d3.length := by decide +kernel
def n26_d4 := [[AD,CE,GN,IT,JH],[AD,BA,CE,DF,IT],[EW,FP,GC,HY,IT],[BA,EW,FP,HY,IT],[DF,EW,HI,HY,IT],[DF,EW,FD,HY,IT],[BQ,EW,FP,IT],[BY,EW,FP,GN,IT],[ET,EW,FP,GC,IT],[BA,ET,EW,FP,IT],[BA,BJ,ET,EW,IT],[DF,ET,EW,HH,IT],[DF,ET,EW,FC,IT],[DF,ET,EV,GC,IT],[BA,DF,ET,EV,IT],[DF,ET,EW,HI,IT],[DF,ET,EW,FD,IT],[EW,GC,HY,IC,IT],[BA,EW,HY,IC,IT],[CB,EQ,ET,GN,IT],[EW,FV,GN,HY,IT],[EW,FQ,GN,HY,IT],[BC,BM,ET,EW,IT],[ET,EW,FK,GN,IT],[BO,ET,EW,GN,IT],[DM,ET,EW,HH,IT],[BJ,ET,EW,FC,IT],[DX,ET,EV,GN,IT],[N,BA,EB,ET,EV],[DG,ET,EV,GN,IT],[BD,EB,ET,EW,IT],[ET,EW,FV,GN,IT],[EU,EW,FW,GN,IT],[ET,EW,FQ,GN,IT],[AD,BD,EB,EW,IT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4 : LevelN true n26_T 4 n26_d4 :=
  levelStep_fast (nl := 8) (nx := n26_x3) (hintWords 128 73 [0x7cf0780faee7bdf8ede8f752a792792aa8af83c78af7edd4d19]) n26_cfg n26_l3 n26_len3 rfl (by decide +kernel)
def n26_x4 := toC16 n26_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len4 : 35 = n26_d4.length := by decide +kernel
def n26_d5_0 := [[DF,EW,GN,HY,IT,JD],[DF,EN,EW,GN,HY,IT],[CE,EW,GN,HY,IT,JH],[AD,CE,DF,GN,IT],[BA,CE,DF,EW,HY,IT],[DF,EW,GN,HY,IT,JG],[DF,DK,EW,GN,HY,IT],[BA,CZ,DF,EW,HY,IT],[DA,EW,GN,HY,IT,JH],[DF,ET,EW,GN,IT,JH],[AD,DF,EW,GN,IT,JH],[BA,DF,EW,HY,IT,JH],[DA,DF,ET,EW,GN,IT],[AD,DA,DF,EW,GN,IT],[DF,EW,FP,GN,HY,IT],[EW,FP,GN,HY,IT],[DF,EW,GN,HY,IT,JO],[BY,DF,EW,GN,HY,IT],[DF,ET,EW,GC,HY,IT],[BA,DF,ET,EW,HY,IT],[DF,ET,EW,FP,GN,IT],[ET,EW,FP,GN,IT],[BJ,ET,EW,GN,IT],[DF,ET,EW,HJ,IT],[BQ,DF,ET,EW,IT],[DF,ET,EW,GN,IT,JO],[BY,DF,ET,EW,GN,IT],[DF,ET,EV,GN,IT],[DF,ET,EW,GC,IT],[BA,DF,ET,EW,IT],[AD,DF,EW,GC,IT],[AD,BA,DF,EW,IT],[DF,EW,FR,GN,HY,IT],[DF,EV,EW,GC,HY,IT],[BA,DF,EV,EW,HY,IT],[DF,DH,EW,GN,HY,IT],[M,DF,EW,GC,HY,IT],[M,BA,DF,EW,HY,IT],[DF,EW,GC,HP,HY,IT],[P,DF,EW,GC,HY,IT],[BA,DF,EW,HP,HY,IT],[P,BA,DF,EW,HY,IT],[DF,EW,GN,HY,IC,IT],[EW,GN,HY,IC,IT],[DF,DI,EW,GN,HY,IT],[CB,EB,ET,GN,IT],[EB,EW,GN,HI,HY,IT],[DX,ET,EW,GN,HY,IT],[BZ,EB,EW,GN,HY,IT],[EB,EU,EW,GN,HY,IT],[DG,ET,EW,GN,HY,IT],[EB,EW,FD,GN,HY,IT],[ET,EW,FE,GN,IT],[BM,ET,EW,GN,IT,JB],[BM,ET,EW,FJ,GN,IT],[BM,ET,EW,GN,IT,JR],[BA,BM,ET,EW,GN,IT],[DM,ET,EW,GN,IT],[BQ,EB,EW,HJ,IT],[EB,ET,EW,GC,HJ,IT],[N,EB,ET,EW,HJ,IT],[EB,ET,EW,GN,HH,IT],[O,EB,ET,EW,GN,IT],[DM,ET,EW,HJ,IT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5_0 : LevelN true n26_T 5 n26_d5_0 :=
  levelStep_fast (nl := 35) (nx := n26_x4) (hintZip n26_h 435 (hintWords 32 102 [0x14afffe6ffc5fe7ce611cc267cffffcea3db073fd3f3fce71a55f508ff52b0a53bee1ac698f39f73beb18e2950844230514ffee9fff39a67f3cfe2fc62c39844,0x3ff529294fd638b1638b13f4fcfff9cff38fe31fce31d8e75ffe91a467f9edfffce7f8fe91a4e799eca528eaffed839fe91a549f9fe339cea57fe719d4a1ff0a,0x63efd4a1fd423fff63fcffffffcfffe24fffffffeefd7ff5ffee739ce739ce1fffffffffffc635ad7ffad63ffc631ffff18c63ffc7fffe291a5294a58c,0x7f00fde0796318021f8fff18d63fa46939e67b294a52947f83eaffc1f503ff1fc0a52bff1ffe3b5ad6fd821f91ff1189f08421793e2313e10fd1f18fff00063,0x2fff48d233fcf6c7fe73874308f5f07c60]) (hintWords 256 64 [0x8537368284272735357d838218347c33322a2a7b813180302f2e2d2d7f2b7e7d257c7b2424242928787a277977247877242524242424202075767675181b1a75,0x5c2d2d805b5a060659587f578d578c578b5756181818557a548a50894f794747468887861d2728872086364083823d7639273c29292920273983292938387f7e,0x8e58])) n26_cfg n26_l4 n26_len4 rfl (by decide +kernel)
def n26_d5_1 := [[EB,ET,EW,HH,HJ,IT],[O,EB,ET,EW,HJ,IT],[EB,ET,EW,GN,IT,JC],[EB,ET,EW,FC,GN,IT],[BQ,EB,ET,EW,IT,JR],[BA,BQ,EB,ET,EW,IT],[BJ,BQ,ET,EW,IT],[BQ,EB,ET,EW,IT,JC],[BQ,EB,ET,EW,FC,IT],[BY,EB,EW,GN,IT,JO],[EB,ET,EV,GC,GN,IT],[EB,ET,EV,GN,IT,JR],[N,EB,ET,EV,GN,IT],[BA,EB,ET,EV,GN,IT],[EB,ET,EW,GN,HI,IT],[EB,ET,EW,GC,IT,JR],[DX,ET,EW,GN,IT],[BZ,EB,ET,EW,GN,IT],[EB,ET,EU,EW,GN,IT],[N,BA,EB,ET,EW,IT],[DG,ET,EW,GN,IT],[EB,ET,EW,FD,GN,IT],[AD,EB,EW,GC,IT,JR],[AD,DX,EW,GN,IT],[N,AD,BA,EB,EW,IT],[AD,DG,EW,GN,IT],[DX,EV,EW,GN,HY,IT],[N,BA,EB,EV,EW,HY],[DG,EV,EW,GN,HY,IT],[M,DG,EW,GN,HY,IT],[BD,EB,EW,HY,IT],[DX,EW,GN,HP,HY,IT],[DG,EW,GN,HP,HY,IT],[P,DG,EW,GN,HY,IT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5_1 : LevelN true n26_T 5 n26_d5_1 :=
  levelStep_fast (nl := 35) (nx := n26_x4) (hintWords 256 64 [0x34901e1e10820c10015f10611e608f61105d601e631562168f1e1e62161e2a2a7b161e1c1e7f10611e606110601e095f5e1f810126091f0b5d2601105b1e108e,0x1266e921e1e1e1f02541c01010101969193090a1e1e951f091f0a26011f1e6c901e1e1e1f02501c0101010194931e091e0a1e4f841e911e83101e9234916867,0x73001d979392919003020154973b19030201509719090a1f1f85]) n26_cfg n26_l4 n26_len4 rfl (by decide +kernel)
def n26_d5 : List (List Nat) := (n26_d5_0 ++ n26_d5_1)
theorem n26_l5 : LevelN true n26_T 5 n26_d5 := (LevelN_append n26_l5_0 n26_l5_1)
def n26_x5 := toC16 n26_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len5 : 98 = n26_d5.length := by decide +kernel
def n26_d6_0 := [[CE,DF,EW,GN,HY,IT],[CZ,DF,EW,GN,HY,IT],[DF,EW,GN,HY,IT,JH],[DA,DF,EW,GN,HY,IT],[DF,ET,EW,GN,HY,IT],[DF,ET,EW,GN,IT],[AD,DF,EW,GN,IT],[DF,EV,EW,GN,HY,IT],[M,DF,EW,GN,HY,IT],[DF,EW,GC,HY,IT],[BA,DF,EW,HY,IT],[DF,EW,GN,HP,HY,IT],[P,DF,EW,GN,HY,IT],[EB,EW,GN,HY,IT,JN],[CB,EB,EW,GN,HY,IT],[EB,ER,ET,GN,IT],[DL,EW,GN,HY,IT],[EB,EW,GN,HY,IT,IW],[EB,EW,GN,GV,HY,IT],[BM,EW,GN,HY,IT],[EB,EW,HJ,HY,IT],[BQ,EB,EW,HY,IT],[EB,EW,GN,HY,IT,JO],[BY,EB,EW,GN,HY,IT],[EB,ET,EW,GC,GN,HY,IT],[EB,ET,EW,GN,HY,IT,JR],[N,EB,ET,EW,GN,HY,IT],[BA,EB,ET,EW,GN,HY,IT],[BM,ET,EW,GN,IT],[EB,ET,EW,GN,HJ,IT],[EB,ET,EW,HJ,IT],[BQ,EB,ET,EW,GN,IT],[BQ,EB,ET,EW,IT],[EB,ET,EW,GN,IT,JO],[BY,EB,ET,EW,GN,IT],[EB,ET,EV,GN,IT],[EB,ET,EW,GC,GN,IT],[EB,ET,EW,GN,IT,JR],[N,EB,ET,EW,GN,IT],[BA,EB,ET,EW,GN,IT],[AD,EB,EW,GC,GN,IT],[AD,EB,EW,GN,IT,JR],[N,AD,EB,EW,GN,IT],[AD,BA,EB,EW,GN,IT],[EB,EV,EW,GC,GN,HY,IT],[EB,EV,EW,GN,HY,IT,JR],[N,EB,EV,EW,GN,HY,IT],[BA,EB,EV,EW,GN,HY,IT],[M,EB,EW,GC,GN,HY,IT],[M,BA,EB,EW,GN,HY,IT],[EB,EW,GN,HY,IT,JQ],[BG,EB,EW,GN,HY,IT],[DJ,EW,GN,HY,IT],[EB,EW,GN,HY,IT,IX],[EB,EW,GN,GQ,HY,IT],[EB,EW,GC,HY,IT,JR],[EB,EW,GC,GN,HP,HY,IT],[P,EB,EW,GC,GN,HY,IT],[DX,EW,GN,HY,IT],[EB,EW,GN,HP,HY,IT,JR],[N,BA,EB,EW,HY,IT],[N,EB,EW,GN,HP,HY,IT],[DG,EW,GN,HY,IT],[BA,EB,EW,GN,HP,HY,IT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_0 : LevelN true n26_T 6 n26_d6_0 :=
  levelStep_fast (nl := 98) (nx := n26_x5) (hintZip n26_h 1987 (hintWords 32 102 [0x8461d8737c4210842f8842145314ffff27c84213e227c8c3fc4c3b0e421c9627cff3908c3b0e93a4e43fc514ffe9fa44927fe421124fa7e93b1871244921089,0x3eafc06952a2a51feaffd4c3b0fff9d8c3c52761d8760d3f3fce738847398c73b0e7531568294721c9f3fc9f10842ffc84f9044210ec61c4617c42109318a49f,0x2294a7e94c527630e2499294ffe98a49f27eaeafdd14c52e4d53f9fe7fdbbe99c6336318c6318c8b1936327f58d7f1c6298fd231a5634fcff3fc67facec633ea,0x3ffffffffffe2108dff98c631be637ffff984217fe2ffffffffffffc4210842e085c173fc10b821705c173ff8a5294a7ff8a4ec61c424a4c64a529227e4ffd29,0x25048a51145d294050000229482130e73ffec3dbec39ce211ce631ce93a4e43fc873b0ec39cfff9c463b0e74a4e761c8727cff25bffffffffffffffffffffff,0x9f210842108420c63183e0f801f003ff0000000c00fa3e807c6318c6318c63f800007c0a001400004200000f8002100014202291440e94042084f17c852a0a5,0x842108420884210842108000508098c629a800001d0140f23c86314a829426296862f4a50140003ca5218df07c0210840ffc000000007fe0000000108421084,0x200000210841087c10fbc0f08421084108426318c1f842108000007e10842607ffffe318c0421098c6318c00000108422108410842000001f84210800001084,0x101a0c023083f0fc5f087a1003a1ffc21084212f42231848e95047bc8529425284a1294a1314a22f4a5415052941f0bca527fe10842000001f04210884210421,0x21f8fe3f800000060000000842108421087e10fd5f57c6a1fd405280a50601908df17c284040d09be1fc32230be142020684bf2a0280b417f94a111a1f17c28,0x17ff8000003e0f800008421f843f08718c63185aff807c0000021084215fd7f5fd7f087e018c0802008f8c0000000187e308421f860b8297f5ab0bc2d7f5e060,0x21087c10fc7f1806000001084210fc7f1806007bc1f847f18fe3f8fe3f80630000000021f8c21f07e318c7f18c60087e3f8c2140c030211e08d5018c7f50d7f,0x3ff02800503e00001ff800007c010fc210f43fffc01084235ac68683e0423a1faa105042b1ac6df81004011f00000f83e1f8421087e182a0afffe0087e000000,0x3e1587ebbde0b8297f5a96b18fff18fe358c63ffc6318c60680601fc61f869418fe318d4350c63ffffffb4001800000000f801f003e007d1afa01fffffffffff,0x6b1ffe31fd7292d7f5fc63ffc635ac005adad5802bf87ea5ae105abe318fff18c7fce46318c7f58c63000636b46008fe150c6a18d6b58fe36ada058160ffc63,0x3f3ad77bace525ca48923ee739ce1e6eea380e6826e74d19ca1d9acaaefb9a0a8375dcebfaceb5ba2e8bdd7773bee93b2e701c06b9a073bee73a6e9d11440e9f,0x24110821084a1448a8000002084429425284a1914a828805282e1114a4108bfffffffffe237c0d01840ffffffffffffc0d11840303ff755d5afebfa3af5055a0,0xbc08421084a1319054528100000791e4318a5094a1285052d0c5014a0c85e5290c6084211084208421000000b021084000008421084213e4210842108408442,0x84210842105fb97fff9442314bf2fcc5cffe2ffca5f984528842ffc5f297ffffffff8842110a52108427c84210842109f908c14050808bff297e51145ff94a2,0x230bff0a028407fffffff1084217fe2ffffffffffffc421088421084213e4]) (hintWords 256 64 [0x9187419a99183f98979690183e959493827f03789291908f8e8d8c817e2c8b8a898887868584832282817d227d80807f7e7d7d1d777c7b7a79781b1b77187675,0x48484848a24805484848a2459e9c44a19d9ba09f43299e299d399a3997399429299288222880287c28292879283928202042279c279b27273699369636932727,0xaf608db8b78bb6b55b5b06af06b45bb3b2b1b05b5baf06ae8cadac574babaaa98b8822a8a752a6a5a442a3874e4d86464c850606060606064b49494949494903,0x68c0c6b9c5ac6bc46abfb0c39169c2c1c0bf6666666666663434343434343434903466666565be4d8f6565be646464bebe464c8e64616060bdbcaf60bbbab961,0x50506ccf6ccc5050c5a4039c4e9bd3cbc4039ad23f6a9970d0c297d13ed0c168c0673ecfbf96cd9471cecdcbcccb93c870c2ba926fad6fcac9c867c1b16dc7c4,0x229dd54354d654d554546ed26ed16ece5454c9a70352d0cdc828d343d44250d4])) n26_cfg n26_l5 n26_len5 rfl (by decide +kernel)
def n26_d6_1 := [[P,BA,EB,EW,GN,HY,IT],[AC,EW,GN,HY,IT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_1 : LevelN true n26_T 6 n26_d6_1 :=
  levelStep_fast (nl := 98) (nx := n26_x5) (hintWords 256 64 [0x9090909121212120909090910101010097409090909101010100000000000000000120000000000000000009ed6440d]) n26_cfg n26_l5 n26_len5 rfl (by decide +kernel)
def n26_d6 : List (List Nat) := (n26_d6_0 ++ n26_d6_1)
theorem n26_l6 : LevelN true n26_T 6 n26_d6 := (LevelN_append n26_l6_0 n26_l6_1)
def n26_x6 := toC16 n26_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len6 : 66 = n26_d6.length := by decide +kernel
def n26_d7 := [[DF,EW,GN,HY,IT],[EB,ER,EW,GN,HY,IT],[AU,EB,EW,GN,HY,IT],[EB,ET,EW,GN,HY,IT],[EB,ET,EW,GN,IT],[AD,EB,EW,GN,IT],[EB,EV,EW,GN,HY,IT],[M,EB,EW,GN,HY,IT],[EB,EW,FZ,GN,HY,IT],[AY,EB,EW,GN,HY,IT],[EB,EW,GC,GN,HY,IT],[EB,EW,GN,HY,IT,JR],[N,EB,EW,GN,HY,IT],[BA,EB,EW,GN,HY,IT],[EB,EW,GN,HP,HY,IT],[P,EB,EW,GN,HY,IT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l7 : LevelN true n26_T 7 n26_d7 :=
  levelStep_fast (nl := 66) (nx := n26_x6) (hintZip n26_h 1194 (hintWords 32 102 [0x3e0000000004007c0007c0000408fa3e1008000000210840ffc0210842100000000400804033ecffcc237c4663051fc7f1fb19ff88c617c9f27c8c23de2f9224,0x3e0f80c23081ff800000000ffc00100000001f17c40ffc06108461000007c0007c0000408fa3e1018000001f2000003de00101f07c0210840ffc0000000003ff,0x210a0210fffff84280a0210b400000010a0280850168000003e1087e1084210fc410843f304210a02184210085014042184210fc00d00000087e1205e178481,0x100f0101ffffed0340d0341bdef7bdef7fd81ad02108421084350842108fffff6b40df81ad037e0f87e1ffc3ff8508442108421087e006b5b0007f084028,0xd014204151f09440014c001400010002bc042e81a07ffff835a00000034000001ad7c0000000034000811a4682010000300000001ffffe0d681fffffff8000,0x2108428084000002808421000000840100421108420842110842108212044120400003e5283e52fc1ff81a0000a00001ff80000001f297e0ffc1fffffff8000,0x21084c230828084210800000501084200001f17c4108426108461000007c210fc210842140420084200843f204210bde109021084221084108421407e1087e1,0x3e620be528bf7b88c2108c2f8be2a7e9f10842f8842a504610822451140884217fffffff4a7fe2108421004d1004210842a504210842f8842108821088210842,0x339108421084210846114224151909442100422b44029042288442884545c2541426b94bf318c6308bf108d7b89a6014c501be52ffffbdfff118c2799e6214c5,0x3ffffff297fe23185f17c5f9484611842f9be2f8be21084132248904c631806319a601be4308c67bcc620b252ffe2108a210b3917ca5ffff9cffe21084229442,0xaf090a1084280850108421fffff084210844130421000000a021084210040108400003ffffc2108421f8481785e1207fffffff0000097e5ff8846308469485f,0x404212843f297e10842029401404210800007ca5f84210fffffffe000008094210882129821280212802129021]) (hintWords 256 64 [0x9b9a9998849796959493927a91908f8e8d8c8b8a8979880707070707074a4a070787860707850505050505058483820505050581807f7e7d7c7b7a7978777675,0x8eaf42424268aeadac6aa56aa16a9d998d7e7272abaaa9a8a75ea6a55e5e5e5e3f3f5e5e3f3f3f3f7d3f5ea4a3a2a1983e3e3e3e3e3e3e3e7c3ea09f9e9d7b9c,0xb5ae4444444444448144b4b2b0ad43434343b6434343438043b5b4b170a670a470a09c902222227f222270b3b2b167a3679f9b8fb0ac68a2689e9a])) n26_cfg n26_l6 n26_len6 rfl (by decide +kernel)
def n26_x7 := toC16 n26_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len7 : 16 = n26_d7.length := by decide +kernel
def n26_d8 := [[EB,EW,GN,HY,IT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l8 : LevelN true n26_T 8 n26_d8 :=
  levelStep_fast (nl := 16) (nx := n26_x7) (hintWords 256 64 [0xa840a838281807f7e0a0a7d0f7c0f7b0f7a0a0a79780f770f7611111111110a0a11111111117511110f0f11]) n26_cfg n26_l7 n26_len7 rfl (by decide +kernel)
def n26_x8 := toC16 n26_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len8 : 1 = n26_d8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 9 :=
  lowSearch n26_B n26_l8 (by decide +kernel)
def n27_T : Nat := 0xaac0aac0aac0aac0
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n27_B n6_B n6_L (by decide +kernel)
def n27_Z : List SliceD := [(0xcccc,3,[0,2,3],false)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n27_s0
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [64,0x80,0x200,0x800,0x2000,0x8000]
def n27_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x4000]
def n27_C16 := toC16 n27_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n27_PM n27_QM n27_C16 [] := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_h : List Nat := [0]
def n27_d3 := [[EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l3 : LevelN true n27_T 3 n27_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n27_cfg (LevelN_nil true n27_T 2) rfl rfl (by decide +kernel)
def n27_x3 := toC16 n27_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len3 : 1 = n27_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 4 :=
  lowSearch n27_B n27_l3 (by decide +kernel)
def n28_T : Nat := 0xaac0eac0aac0eac0
def n28_R : List Nat := [0,1,2,3,4]
def n28_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,14,30)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s0 : SliceProp true n28_R n28_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n28_B n25_B n25_L (by decide +kernel)
def n28_Z : List SliceD := [(0xcccccccc,4,[0,2,3,4],false)]
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n28_s0
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[6,7,9,11,13,14,15,22,23,25,27,29,31],[0,1,2,3,4,5,8,10,12,16,17,18,19,20,21,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [64,0x80,0x200,0x800,0x2000,0x4000,0x8000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def n28_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x1000000,0x4000000,0x10000000,0x40000000]
def n28_C16 := toC16 n28_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 1 1 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n28_PM n28_QM n28_C16 [] := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_h : List Nat := [0]
def n28_d4 := [[EB,EW,GN,HY,IT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l4 : LevelN true n28_T 4 n28_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n28_cfg (LevelN_nil true n28_T 3) rfl rfl (by decide +kernel)
def n28_x4 := toC16 n28_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len4 : 1 = n28_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 5 :=
  lowSearch n28_B n28_l4 (by decide +kernel)
def n29_T : Nat := 0x1eee1eee1eee1eee
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s0 : SliceProp true n29_R n29_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n29_B n12_B n12_L (by decide +kernel)
def n29_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n29_s0
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[],[1,2,3,5,6,7,9,10,11,12],[0,4,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000]
def n29_QM : List Nat := [1,16,0x100,0x2000,0x4000,0x8000]
def n29_C16 := toC16 n29_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 4 4 63 10 6 64 0x41041041041041 0xfffffffffffffff n29_PM n29_QM n29_C16 [] := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_h : List Nat := [1,0,2,3]
def n29_d4 := [[EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4 : LevelN true n29_T 4 n29_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x55780]) n29_cfg (LevelN_nil true n29_T 3) rfl rfl (by decide +kernel)
def n29_x4 := toC16 n29_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len4 : 1 = n29_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 5 :=
  lowSearch n29_B n29_l4 (by decide +kernel)
def n30_T : Nat := 0x6a006a006a006a
def n30_R : List Nat := [0,1,2,3]
def n30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s0 : SliceProp true n30_R n30_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n30_B n13_B n13_L (by decide +kernel)
def n30_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n30_s0
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[],[1,3,5,6],[0,2,4,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [2,8,32,64]
def n30_QM : List Nat := [1,4,16,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n30_C16 := toC16 n30_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n30_PM n30_QM n30_C16 [] := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_h : List Nat := [0,1,2,3,4]
def n30_d4 := [[EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l4 : LevelN true n30_T 4 n30_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x118000011]) n30_cfg (LevelN_nil true n30_T 3) rfl rfl (by decide +kernel)
def n30_x4 := toC16 n30_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len4 : 1 = n30_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 5 :=
  lowSearch n30_B n30_l4 (by decide +kernel)
def n31_T : Nat := 0x3f6a6a003f6a6a
def n31_R : List Nat := [0,1,2,3,4]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,16,24),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s0 : SliceProp true n31_R n31_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n31_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s1 : SliceProp true n31_R n31_T (0x3030303,3,[0,4,3],false) :=
  mkSlice (w := 0) n31_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s2 : SliceProp true n31_R n31_T (0xcccccccc,6,[0,3,2,4],false) :=
  mkSlice (w := 2) n31_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s3 : SliceProp true n31_R n31_T (0xff00ff,5,[0,4,1,2],false) :=
  mkSlice (w := 0) n31_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s4 : SliceProp true n31_R n31_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n31_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s5 : SliceProp true n31_R n31_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n31_B n20_B n20_L (by decide +kernel)
def n31_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0x3030303,3,[0,4,3],false),(0xcccccccc,6,[0,3,2,4],false),(0xff00ff,5,[0,4,1,2],false),(0xff00ff00,5,[0,1,2,4],false),(0xff,4,[0,1,2],false)]
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n31_s0
  · exact n31_s1
  · exact n31_s2
  · exact n31_s3
  · exact n31_s4
  · exact n31_s5
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(5,[]),(2,[]),(3,[]),(4,[])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[],[1,3,5,6,9,11,13,14,16,17,18,19,20,21],[0,2,4,7,8,10,12,15,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,8,32,64,0x200,0x800,0x2000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000]
def n31_QM : List Nat := [1,4,16,0x80,0x100,0x400,0x1000,0x8000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n31_C16 := toC16 n31_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 6 6 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n31_PM n31_QM n31_C16 [] := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_h : List Nat := [0,1,4,2,3,5]
def n31_d6 := [[EB,EW,GN,HY,IT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l6 : LevelN true n31_T 6 n31_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x59248821040821040c301b609289249048048]) n31_cfg (LevelN_nil true n31_T 5) rfl rfl (by decide +kernel)
def n31_x6 := toC16 n31_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len6 : 1 = n31_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 7 :=
  lowSearch n31_B n31_l6 (by decide +kernel)
def n32_T : Nat := 0xa8cca8cca8cca8cc
def n32_R : List Nat := [0,1,2,3]
def n32_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := []
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by simp [n32_Z]
def n32_C : List (Nat × List (Nat × Nat × Nat)) := []
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [4,8,64,0x80,0x800,0x2000,0x8000]
def n32_QM : List Nat := [1,2,16,32,0x100,0x200,0x400,0x1000,0x4000]
def n32_C16 := toC16 n32_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n32_PM n32_QM n32_C16 [] := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_h : List Nat := []
def n32_d3 := [[EB,EW,GN,HY]]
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
def n33_T : Nat := 0x3fe03fe03fe03fe
def n33_R : List Nat := [0,1,2,3]
def n33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n33_B n1_B n1_L (by decide +kernel)
def n33_Z : List SliceD := [(0x3333,4,[0,2,3],false)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n33_s0
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[],[1,2,3,4,5,6,7,8,9],[0,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [2,4,8,16,32,64,0x80,0x100,0x200]
def n33_QM : List Nat := [1,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n33_C16 := toC16 n33_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n33_PM n33_QM n33_C16 [] := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_h : List Nat := [0,1,2,3,4]
def n33_d4 := [[EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4 : LevelN true n33_T 4 n33_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23440]) n33_cfg (LevelN_nil true n33_T 3) rfl rfl (by decide +kernel)
def n33_x4 := toC16 n33_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len4 : 1 = n33_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 5 :=
  lowSearch n33_B n33_l4 (by decide +kernel)
def n34_T : Nat := 0x3eee3eee3eee3eee
def n34_R : List Nat := [0,1,2,3]
def n34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s0 : SliceProp true n34_R n34_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n34_B n1_B n1_L (by decide +kernel)
def n34_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n34_s0
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n34_QM : List Nat := [1,16,0x100,0x4000,0x8000]
def n34_C16 := toC16 n34_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n34_PM n34_QM n34_C16 [] := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_h : List Nat := [0,1,2]
def n34_d4 := [[EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l4 : LevelN true n34_T 4 n34_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [9]) n34_cfg (LevelN_nil true n34_T 3) rfl rfl (by decide +kernel)
def n34_x4 := toC16 n34_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len4 : 1 = n34_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 5 :=
  lowSearch n34_B n34_l4 (by decide +kernel)
def n35_T : Nat := 0x3ae03ae03ae03ae
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0x5555,4,[1,3,2],false) :=
  mkSlice (w := 0) n35_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s1 : SliceProp true n35_R n35_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n35_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s2 : SliceProp true n35_R n35_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n35_B n1_B n1_L (by decide +kernel)
def n35_Z : List SliceD := [(0x5555,4,[1,3,2],false),(0x3333,3,[0,3,2],false),(0xf0f,4,[0,1,3],false)]
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n35_s0
  · exact n35_s1
  · exact n35_s2
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(1,0,2)]),(2,[])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[[]],[1,2,3,5,7,8,9],[0,4,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [2,4,8,32,0x80,0x100,0x200]
def n35_QM : List Nat := [1,16,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n35_C16 := toC16 n35_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n35_PM n35_QM n35_C16 [] := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_h : List Nat := [0,3,1,2]
def n35_d3 := [[AZ,EB,EW,HY],[EO,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3 : LevelN true n35_T 3 n35_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n35_cfg (LevelN_nil true n35_T 2) rfl rfl (by decide +kernel)
def n35_x3 := toC16 n35_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len3 : 2 = n35_d3.length := by decide +kernel
def n35_d4 := [[EW,GN,HY,ID],[EB,EW,GN,HY,IF],[BS,EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l4 : LevelN true n35_T 4 n35_d4 :=
  levelStep_fast (nl := 2) (nx := n35_x3) (hintWords 8 170 [0x163012]) n35_cfg n35_l3 n35_len3 rfl (by decide +kernel)
def n35_x4 := toC16 n35_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len4 : 3 = n35_d4.length := by decide +kernel
def n35_d5 := [[EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l5 : LevelN true n35_T 5 n35_d5 :=
  levelStep_fast (nl := 3) (nx := n35_x4) (hintWords 8 170 [0x6dbc696cb640100000201]) n35_cfg n35_l4 n35_len4 rfl (by decide +kernel)
def n35_x5 := toC16 n35_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len5 : 1 = n35_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 6 :=
  lowSearch n35_B n35_l5 (by decide +kernel)
def n36_T : Nat := 0xfbbf8000fbbf8
def n36_R : List Nat := [0,1,2,3,4]
def n36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s0 : SliceProp true n36_R n36_T (0x55555555,6,[2,1,4,3],false) :=
  mkSlice (w := 0) n36_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s1 : SliceProp true n36_R n36_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n36_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s2 : SliceProp true n36_R n36_T (0x11111111,4,[2,3,4],false) :=
  mkSlice (w := 0) n36_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s3 : SliceProp true n36_R n36_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n36_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s4 : SliceProp true n36_R n36_T (0xf0f0f0f,6,[0,1,4,3],false) :=
  mkSlice (w := 0) n36_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s5 : SliceProp true n36_R n36_T (0xff00ff,5,[0,1,2,4],false) :=
  mkSlice (w := 0) n36_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s6 : SliceProp true n36_R n36_T (0xffff,5,[0,2,3,1],false) :=
  mkSlice (w := 0) n36_B n7_B n7_L (by decide +kernel)
def n36_Z : List SliceD := [(0x55555555,6,[2,1,4,3],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x11111111,4,[2,3,4],false),(0xcccccccc,6,[0,2,3,4],false),(0xf0f0f0f,6,[0,1,4,3],false),(0xff00ff,5,[0,1,2,4],false),(0xffff,5,[0,2,3,1],false)]
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n36_s0
  · exact n36_s1
  · exact n36_s2
  · exact n36_s3
  · exact n36_s4
  · exact n36_s5
  · exact n36_s6
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(1,[(2,0,3)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(2,[]),(6,[]),(5,[]),(3,[]),(4,[(1,0,2)]),(5,[(1,0,3)]),(3,[(1,0,3)]),(2,[(1,0,1)]),(6,[(1,1,2)]),(5,[(2,0,3)]),(0,[]),(4,[]),(5,[(2,1,3)]),(4,[(2,1,2)]),(5,[(1,1,3)]),(1,[(2,0,3),(1,1,2)]),(3,[(1,1,2)]),(0,[(1,0,3)]),(3,[(1,1,2),(1,2,3)]),(4,[(2,2,3)]),(3,[(1,2,3)]),(4,[(1,2,3)])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[[]],[3,4,5,6,7,8,9,11,12,13,15,16,17,18,19],[0,1,2,10,14,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x800,0x1000,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000]
def n36_QM : List Nat := [1,2,4,0x400,0x4000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n36_C16 := toC16 n36_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 26 26 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n36_PM n36_QM n36_C16 [] := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_h : List Nat := [5,6,4,0,12,11,2,15,16,9,1,7,8,20,17,25,19,22,24,3,13,18,23,10,21,14]
def n36_d4 := [[S,EB,EW,IH,JS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4 : LevelN true n36_T 4 n36_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n36_cfg (LevelN_nil true n36_T 3) rfl rfl (by decide +kernel)
def n36_x4 := toC16 n36_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len4 : 1 = n36_d4.length := by decide +kernel
def n36_d5 := [[EW,HY,IH,IT,JM],[M,EB,HY,IH,IT],[EB,EW,IH,IT,JS],[EB,EW,HY,IH,IT,JT],[S,EB,EW,HY,IH,IT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5 : LevelN true n36_T 5 n36_d5 :=
  levelStep_fast (nl := 1) (nx := n36_x4) (hintWords 32 102 [0x1a79997319ecd316b63042632d6832306327392d705ac4d1092c40c4b63169]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_x5 := toC16 n36_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len5 : 5 = n36_d5.length := by decide +kernel
def n36_d6 := [[EW,GN,HY,IT,JM],[M,EB,GN,HY,IT],[EB,EW,HY,IH,IT],[EB,EW,GN,HY,IT,JS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6 : LevelN true n36_T 6 n36_d6 :=
  levelStep_fast (nl := 5) (nx := n36_x5) (hintWords 32 102 [0x4230846a0962a2cb02c0a5296118ee30094a5094240c024090a42c08481084210810908028000000a92a400000a5295284690900000200a5294a54914941104,0xc6298a631b2fcbcc6e1b2721c8528080214b8c33dd618c6e18cf3199b5d28ca2e8b32cc6318555e84c12c4b]) n36_cfg n36_l5 n36_len5 rfl (by decide +kernel)
def n36_x6 := toC16 n36_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len6 : 4 = n36_d6.length := by decide +kernel
def n36_d7 := [[EB,EW,GN,HY,IT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7 : LevelN true n36_T 7 n36_d7 :=
  levelStep_fast (nl := 4) (nx := n36_x6) (hintWords 32 102 [0x29ba62bde533dfc798bb21ce5310e6791e40389a0140401804010e0200e4]) n36_cfg n36_l6 n36_len6 rfl (by decide +kernel)
def n36_x7 := toC16 n36_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len7 : 1 = n36_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 8 :=
  lowSearch n36_B n36_l7 (by decide +kernel)
def n37_T : Nat := 0xff8f8f80ff8f8f8
def n37_R : List Nat := [0,1,2,3,4]
def n37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,16,24),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n37_B n34_B n34_L (by decide +kernel)
def n37_Z : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],false)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n37_s0
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,2,3)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(2,2,3)]),(0,[(3,2,3)])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[],[3,4,5,6,7,11,12,13,14,15,19,20,21,22,23,24,25,26,27],[0,1,2,8,9,10,16,17,18,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [8,16,32,64,0x80,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000]
def n37_QM : List Nat := [1,2,4,0x100,0x200,0x400,0x10000,0x20000,0x40000,0x10000000,0x20000000,0x40000000,0x80000000]
def n37_C16 := toC16 n37_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 6 6 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n37_PM n37_QM n37_C16 [] := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_h : List Nat := [0,1,2,3,4,5]
def n37_d5 := [[EB,EW,GN,HY,IT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l5 : LevelN true n37_T 5 n37_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x2c24b400000]) n37_cfg (LevelN_nil true n37_T 4) rfl rfl (by decide +kernel)
def n37_x5 := toC16 n37_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len5 : 1 = n37_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 6 :=
  lowSearch n37_B n37_l5 (by decide +kernel)
def n38_T : Nat := 0x1616161616161616
def n38_R : List Nat := [0,1,2]
def n38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
def n38_Z : List SliceD := []
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by simp [n38_Z]
def n38_C : List (Nat × List (Nat × Nat × Nat)) := []
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,4],[0,3,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [2,4,16]
def n38_QM : List Nat := [1,8,32,64,0x80]
def n38_C16 := toC16 n38_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 0 0 31 3 5 32 0x421 0x7fff n38_PM n38_QM n38_C16 [] := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_h : List Nat := []
def n38_d1 := [[FO,HK],[EB,EP],[BN,CA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l1 : LevelN true n38_T 1 n38_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n38_cfg (LevelN_nil true n38_T 0) rfl rfl (by decide +kernel)
def n38_x1 := toC16 n38_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len1 : 3 = n38_d1.length := by decide +kernel
def n38_d2 := [[EB,EW,GN],[EB,EW,GW],[BN,EW,GN],[DC,FY,GN],[AT,FS,GN],[DC,FY,GW],[EB,FO,HK],[EB,FS,HE],[FO,HK],[AS,FY,GN],[BN,ER,HK],[CA,EB,EW],[CA,EB,ER],[CA,EB,HK],[FY,HE,HK],[DN,EW,HE],[AT,EW,FF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l2 : LevelN true n38_T 2 n38_d2 :=
  levelStep_fast (nl := 3) (nx := n38_x1) (hintWords 16 128 [0x76c60220cd6cc]) n38_cfg n38_l1 n38_len1 rfl (by decide +kernel)
def n38_x2 := toC16 n38_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len2 : 17 = n38_d2.length := by decide +kernel
def n38_d3 := [[DC,EB,EW,GN],[EB,EW,FY,GN],[AT,EB,EW,GN],[AT,DF,EW,GN],[DB,EB,EW,GN],[DC,EB,EW,GW],[EB,EW,FO,GN],[EB,EW,GW],[AS,EB,EW,GN],[BN,ER,EW,GN],[BN,EB,EW,GN],[BN,EW,GN],[DC,EB,FY,GN],[DC,FY,GN],[AT,EB,EW,HE],[EB,EW,HE,HK],[AT,EW,FY,GN],[DN,EB,EW,GN],[EB,EW,GN,HN],[AX,EB,EW,GN],[AO,EB,EW,GN],[EB,EF,EW,GN],[DE,EB,EW,GN],[AT,BL,EW,GN],[AT,CG,EB,EW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l3 : LevelN true n38_T 3 n38_d3 :=
  levelStep_fast (nl := 17) (nx := n38_x2) (hintWords 128 73 [0x1690420aa461e80092120588f1c00a4e1332505a340c6014d04816e5663a30182c66e563240410a00060e301]) n38_cfg n38_l2 n38_len2 rfl (by decide +kernel)
def n38_x3 := toC16 n38_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len3 : 25 = n38_d3.length := by decide +kernel
def n38_d4 := [[DC,EB,EW,GN],[EB,EW,FY,GN],[AT,EB,EW,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4 : LevelN true n38_T 4 n38_d4 :=
  levelStep_fast (nl := 25) (nx := n38_x3) (hintWords 128 73 [0xf8607032e40d0ec252388320fc1325d61284e6c85ab336ca71af864e3835f0cdfbb6880fa82849b38d9c]) n38_cfg n38_l3 n38_len3 rfl (by decide +kernel)
def n38_x4 := toC16 n38_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len4 : 3 = n38_d4.length := by decide +kernel
def n38_d5 := [[EB,EW,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5 : LevelN true n38_T 5 n38_d5 :=
  levelStep_fast (nl := 3) (nx := n38_x4) (hintWords 32 102 [0x8a1497088359420]) n38_cfg n38_l4 n38_len4 rfl (by decide +kernel)
def n38_x5 := toC16 n38_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len5 : 1 = n38_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 6 :=
  lowSearch n38_B n38_l5 (by decide +kernel)
def n39_T : Nat := 0x778077807780778
def n39_R : List Nat := [0,1,2,3]
def n39_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s0 : SliceProp true n39_R n39_T (0xaaaa,6,[1,2,3],false) :=
  mkSlice (w := 1) n39_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s1 : SliceProp true n39_R n39_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n39_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s2 : SliceProp true n39_R n39_T (0xff,4,[2,0,1],false) :=
  mkSlice (w := 0) n39_B n20_B n20_L (by decide +kernel)
def n39_Z : List SliceD := [(0xaaaa,6,[1,2,3],false),(0xf0f,4,[3,0,1],false),(0xff,4,[2,0,1],false)]
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n39_s0
  · exact n39_s1
  · exact n39_s2
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[],[3,4,5,6,8,9,10],[0,1,2,7,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [8,16,32,64,0x100,0x200,0x400]
def n39_QM : List Nat := [1,2,4,0x80,0x800,0x1000,0x2000,0x4000,0x8000]
def n39_C16 := toC16 n39_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 8 8 511 7 9 512 0x40201008040201 0x7fffffffffffffff n39_PM n39_QM n39_C16 [] := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_h : List Nat := [0,1,2,3,4,5,6,7]
def n39_d6 := [[EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6 : LevelN true n39_T 6 n39_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23cad518ca011008000000]) n39_cfg (LevelN_nil true n39_T 5) rfl rfl (by decide +kernel)
def n39_x6 := toC16 n39_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len6 : 1 = n39_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 7 :=
  lowSearch n39_B n39_l6 (by decide +kernel)
def n40_T : Nat := 0x16bc16bc16bc16bc
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n40_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s1 : SliceProp true n40_R n40_T (0x3333,4,[2,0,3],false) :=
  mkSlice (w := 0) n40_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s2 : SliceProp true n40_R n40_T (0xcccc,3,[3,2,0],true) :=
  mkSlice (w := 2) n40_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s3 : SliceProp true n40_R n40_T (0xf0f,4,[1,0,3],false) :=
  mkSlice (w := 0) n40_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s4 : SliceProp true n40_R n40_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n40_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s5 : SliceProp true n40_R n40_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n40_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s6 : SliceProp true n40_R n40_T (0xff00,6,[0,1,2],false) :=
  mkSlice (w := 8) n40_B n38_B n38_L (by decide +kernel)
def n40_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[2,0,3],false),(0xcccc,3,[3,2,0],true),(0xf0f,4,[1,0,3],false),(0xf0f0,3,[3,1,0],true),(0xff,4,[0,1,2],false),(0xff00,6,[0,1,2],false)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n40_s0
  · exact n40_s1
  · exact n40_s2
  · exact n40_s3
  · exact n40_s4
  · exact n40_s5
  · exact n40_s6
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(4,[]),(1,[]),(5,[]),(6,[(2,0,1)]),(3,[]),(6,[(2,0,2)]),(6,[]),(6,[(1,1,2)]),(0,[(1,0,1)]),(6,[(1,1,2),(0,0,3)]),(6,[(0,0,2),(1,1,3)]),(6,[(0,0,1),(1,2,3)]),(1,[(0,1,2)]),(0,[(2,0,1)]),(6,[(0,0,2),(2,1,3)]),(3,[(0,1,2)]),(5,[(0,0,2),(2,1,3)]),(6,[(0,0,1)]),(6,[(0,0,1),(1,0,1)]),(5,[(0,0,1)]),(5,[(3,0,1)]),(0,[(3,0,1)]),(6,[(1,0,1)]),(6,[(2,0,2),(1,1,3)]),(6,[(2,0,1),(3,2,3)]),(6,[(2,0,2),(2,0,1)]),(5,[(0,0,2)]),(6,[(3,0,1)]),(6,[(1,0,2),(1,0,1)]),(6,[(1,1,2),(1,0,1)]),(6,[(3,0,1),(1,1,2)]),(6,[(0,0,2)]),(1,[(2,1,2)]),(6,[(0,1,2)]),(6,[(0,1,2),(1,0,3)]),(6,[(0,1,2),(1,1,2)]),(6,[(2,1,2)]),(6,[(0,1,2),(2,0,3)]),(6,[(3,1,2),(2,0,3)])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[[],[1]],[2,3,4,5,7,9,10,12],[0,1,6,8,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [4,8,16,32,0x80,0x200,0x400,0x1000]
def n40_QM : List Nat := [1,2,64,0x100,0x800,0x2000,0x4000,0x8000]
def n40_C16 := toC16 n40_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 41 41 255 8 8 256 0x101010101010101 0xffffffffffffffff n40_PM n40_QM n40_C16 [] := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_h : List Nat := [0,3,14,1,10,2,4,6,8,17,15,9,23,11,19,7,37,21,24,13,16,35,38,22,34,29,18,39,12,40,28]
def n40_d2 := [[AA,FS,HB],[FU,HB,HK],[AA,FN,HK],[CA,DN,DP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l2 : LevelN true n40_T 2 n40_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0xaaaa]) n40_cfg (LevelN_nil true n40_T 1) rfl rfl (by decide +kernel)
def n40_x2 := toC16 n40_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len2 : 4 = n40_d2.length := by decide +kernel
def n40_d3 := [[DN,DP,EW,GW],[DP,EB,FS,HB],[CF,DP,EW,GN],[CC,DP,HB,HK],[CC,DP,FH,GN],[CC,CL,DP,HK],[DP,ED,EW,HK],[DN,DP,EW,HB],[DE,DP,EW,HB],[CD,DN,DP,GN],[DP,EB,FN,HK],[DN,DP,ER,HK],[CM,DP,ER,HK],[CA,DP,EB,HK],[CA,DN,EB,HY],[EB,EC,ER,HK],[AA,CA,EB,HK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l3 : LevelN true n40_T 3 n40_d3 :=
  levelStep_fast (nl := 4) (nx := n40_x2) (hintWords 64 85 [0x2c2ac28ab0a2ab5d128a2aa3caa4a]) n40_cfg n40_l2 n40_len2 rfl (by decide +kernel)
def n40_x3 := toC16 n40_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len3 : 17 = n40_d3.length := by decide +kernel
def n40_d4 := [[DC,EB,FS,GN,HY],[DP,EB,EW,FS,GN],[DN,EB,EW,GW,HY],[DP,EB,EW,GW],[CE,DP,EB,GN],[CE,DP,GN],[DC,DF,DP,EW,GN],[DC,EB,FB,GN,HY],[AT,DC,DP,EW,GN],[DC,DP,EB,FX,GN],[DC,DP,FX,GN],[DC,DP,EW,GN,HB],[CD,DF,DP,EW,GN],[DP,EB,EW,FB,GN],[AO,DP,EB,EW,GN],[AT,DP,EB,EW,HB],[AT,CL,DP,EB,EW],[CC,DP,EW,GN,HB],[CC,CL,DP,EW,GN],[CC,DP,GN,HK],[EB,ED,EW,HK,HY],[DP,EB,EW,HB,HK],[AU,DP,EB,FX,GN],[DP,EB,EW,GN,HM],[AW,DP,EB,EW,GN],[DP,EB,EW,FH,GN],[CD,DP,EB,GN,HK],[DP,EB,EW,FN,GN],[BN,DP,EB,EW,GN],[DP,EB,ER,HK],[CN,DP,EB,EW,GN],[DN,DP,EB,EW,GN],[DN,DP,EW,GN,HK],[DN,DP,EW,GN],[CM,DP,EW,GN,HK],[DP,EB,EE,EW,GN],[DE,DP,EB,EW,GN],[DE,DP,EW,GN],[DN,EB,ER,HK,HY],[CM,EB,ER,HK,HY],[CA,EB,HK,HY],[EB,EC,EW,GN,HK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l4 : LevelN true n40_T 4 n40_d4 :=
  levelStep_fast (nl := 17) (nx := n40_x3) (hintWords 128 73 [0x1c160088e1c39e0e2238a8e1c5870e2a00a3b223871104287111638892224870e1c3c90e1c487911e447901c3c78e14a450a142870e76286a91428500162830a,0xa142850010d8735682870a1438733449510e660072464fc70a004d6a1000040f841073014b020614bc70f5cb200a222850a147c52e1cb489100b08802278e00,0x3872d80b7020c50a6a29c251429bb4142851162387112e380001044b971001a8b142a1b0650400a520000a7400408680050a]) n40_cfg n40_l3 n40_len3 rfl (by decide +kernel)
def n40_x4 := toC16 n40_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len4 : 42 = n40_d4.length := by decide +kernel
def n40_d5 := [[EB,EW,FS,GN,HY],[EB,EW,GW,HY],[CE,EB,GN,HY],[DC,DF,EB,EW,GN,HY],[AT,DC,EB,EW,GN,HY],[DC,DP,EB,EW,GN],[DC,DP,EW,GN],[EB,EW,HE,HK,HY],[AU,EB,FY,GN,HY],[AX,EB,EW,GN,HY],[EB,EW,FT,GN],[AT,EB,EW,FB,GN,HY],[EB,EW,FB,GN,HY],[AO,EB,EW,GN,HY],[AT,EB,ES,EW,GN,HY],[AT,BL,EB,EW,GN,HY],[AT,DP,EB,EW,GN],[EB,EW,FG,GN,HY],[EB,EG,EW,GN],[CC,DP,EW,GN],[CC,EB,GN,HK,HY],[DP,EB,EW,FX,GN],[CD,DP,EB,EW,GN],[DP,EB,ER,EW,GN],[DP,EB,EW,GN,HK],[AU,DP,EB,EW,GN],[BN,EB,EW,GN,HY],[EB,ER,HK,HY],[DN,EB,EW,GN,HK,HY],[DN,EB,EW,GN,HY],[CM,EB,EW,GN,HK,HY],[DE,EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l5 : LevelN true n40_T 5 n40_d5 :=
  levelStep_fast (nl := 42) (nx := n40_x4) (hintZip n40_h 716 (hintWords 32 102 [0x3f08ce5f87e7f8cad09ce73d154a2bf4fd14751c21084210a82a504b32cc210842528493993f3214bf2102420468198651807c1f06719c63e7c8400c6d20c7f,0x14a3a94a50c6a0a945294a1294ac294250908529485210821085f8fe22147e28fd2210842108000444240a20f83e00004000be077d2217fe2100001184837ce5,0xe508c6508ca51ffe4290661a06518c6d18d0330ca3094631ffec6006338fec08ca6318c310c4330cc00000000000000031880318000298a828c6118ca0280aa,0x84210631085f10bf7fdc5715d200000010012000e739cc6318c6318000000000000000001a0661946719c6300003180030000907fff03c0017fe248126420df,0x122488424a4420081f0084211be6c545fffc5f10846308d83245f118c80004010846127ff4ffe637fe01010044902ffc5f1184631a460a884ffc842108427c87,0x7f204240877bdefe738426420c72946118ca10a442125221294217f1658842ffc400004230be61092948be9103e0f83ffffd24227e22105f37cdffffeb5885f,0x3fdf9d8c38c66420c109ca56040318063ffc6328feb69483235bf6fc8529083190c841804284bf0008338fe018fff18ca3010a418e03804210fc2184210fc3e3,0x3bd]) (hintWords 128 73 [0x3ff1de64696de5499199e4781b5f43d11a2c48795ae3d90603fd192f6266c9e20cef1dba62e5c376c6cd3732d985f68cec315ecabaca8c582f534d72d58ad529,0x9d3684ba52a42bab3e4d18d427c5])) n40_cfg n40_l4 n40_len4 rfl (by decide +kernel)
def n40_x5 := toC16 n40_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len5 : 32 = n40_d5.length := by decide +kernel
def n40_d6 := [[DC,EB,EW,GN,HY],[EB,EW,FY,GN,HY],[AT,EB,EW,GN,HY],[CC,EB,EW,GN,HY],[DP,EB,EW,GN],[EB,ER,EW,GN,HY],[EB,EW,GN,HK,HY],[AU,EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6 : LevelN true n40_T 6 n40_d6 :=
  levelStep_fast (nl := 32) (nx := n40_x5) (hintZip n40_h 414 (hintWords 32 102 [0xc00007f0006700c2308fe1f8c20f8c0000000000000000000061001ce7382108421085c07381f77dc0f83e000421000c108501307e708421ffc210840007c21,0x100000003e60000042000000e0003e0000200000029ca77bdef394a703de0fbce0000a7383e0f99e82a1e6280050ffe5ffc2539cf294a401a1000007f,0x2739ce1084210843f384260842809827084210d6b5afea739ce1084200fc200843ffffff07c1fffc1f07fff37cdf37cc842339ce421084210fc210000007f20,0x213842128436b5adfb1ca538421f8426084a8098ab094210fc2028021298685a066594e5384251846139c67184bf3842b5ad7f583ff1807fffce5f94ff08fe3,0xa729c21]) (hintWords 128 73 [0x84c7444831db468b7583da112043c50a0c0b8e67ce79657aebf79fbe7af2dda72e16b76cd5a3364c68055eb96ac96aa485])) n40_cfg n40_l5 n40_len5 rfl (by decide +kernel)
def n40_x6 := toC16 n40_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len6 : 8 = n40_d6.length := by decide +kernel
def n40_d7 := [[EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7 : LevelN true n40_T 7 n40_d7 :=
  levelStep_fast (nl := 8) (nx := n40_x6) (hintWords 64 85 [0x208208208208e30bee208208b48d2bcb1b33aa9]) n40_cfg n40_l6 n40_len6 rfl (by decide +kernel)
def n40_x7 := toC16 n40_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len7 : 1 = n40_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 8 :=
  lowSearch n40_B n40_l7 (by decide +kernel)
def n41_T : Nat := 0x3bc03bc03bc03bc
def n41_R : List Nat := [0,1,2,3]
def n41_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s0 : SliceProp true n41_R n41_T (0x5555,6,[1,2,3],false) :=
  mkSlice (w := 0) n41_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s1 : SliceProp true n41_R n41_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n41_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s2 : SliceProp true n41_R n41_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n41_B n2_B n2_L (by decide +kernel)
def n41_Z : List SliceD := [(0x5555,6,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xff,4,[0,1,2],false)]
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n41_s0
  · exact n41_s1
  · exact n41_s2
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[],[2,3,4,5,7,8,9],[0,1,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [4,8,16,32,0x80,0x100,0x200]
def n41_QM : List Nat := [1,2,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n41_C16 := toC16 n41_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 11 11 511 7 9 512 0x40201008040201 0x7fffffffffffffff n41_PM n41_QM n41_C16 [] := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_h : List Nat := [1,0,2,3,4,5,6,7,8,9,10]
def n41_d6 := [[EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6 : LevelN true n41_T 6 n41_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x2a9228726543011102101011101011]) n41_cfg (LevelN_nil true n41_T 5) rfl rfl (by decide +kernel)
def n41_x6 := toC16 n41_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len6 : 1 = n41_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 7 :=
  lowSearch n41_B n41_l6 (by decide +kernel)
def n42_T : Nat := 0x33c8ff0033c8ff0
def n42_R : List Nat := [0,1,2,3,4]
def n42_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,0,4),(3,0,8),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0x55555555,7,[1,4,2,3],false) :=
  mkSlice (w := 0) n42_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s1 : SliceProp true n42_R n42_T (0xaaaaaaaa,8,[1,2,3,4],false) :=
  mkSlice (w := 1) n42_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s2 : SliceProp true n42_R n42_T (0xcccccccc,7,[0,2,3,4],false) :=
  mkSlice (w := 2) n42_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s3 : SliceProp true n42_R n42_T (0x55550000,6,[1,2,3],false) :=
  mkSlice (w := 16) n42_B n38_B n38_L (by decide +kernel)
def n42_Z : List SliceD := [(0x55555555,7,[1,4,2,3],false),(0xaaaaaaaa,8,[1,2,3,4],false),(0xcccccccc,7,[0,2,3,4],false),(0x55550000,6,[1,2,3],false)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n42_s0
  · exact n42_s1
  · exact n42_s2
  · exact n42_s3
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(3,[]),(1,[(0,1,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(1,[(3,1,2)])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[],[4,5,6,7,8,9,10,11,15,18,19,20,21,24,25],[0,1,2,3,12,13,14,16,17,22,23,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x400,0x800,0x8000,0x40000,0x80000,0x100000,0x200000,0x1000000,0x2000000]
def n42_QM : List Nat := [1,2,4,8,0x1000,0x2000,0x4000,0x10000,0x20000,0x400000,0x800000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n42_C16 := toC16 n42_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 8 8 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n42_PM n42_QM n42_C16 [] := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_h : List Nat := [0,1,3,2,4,5,6,7]
def n42_d8 := [[EB,EW,GN,HY,IT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l8 : LevelN true n42_T 8 n42_d8 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x1b6db6feb0000000000024b251249449240000]) n42_cfg (LevelN_nil true n42_T 7) rfl rfl (by decide +kernel)
def n42_x8 := toC16 n42_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len8 : 1 = n42_d8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 9 :=
  lowSearch n42_B n42_l8 (by decide +kernel)
def n43_T : Nat := 0x2828282828282828
def n43_R : List Nat := [0,1,2]
def n43_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
def n43_Z : List SliceD := []
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by simp [n43_Z]
def n43_C : List (Nat × List (Nat × Nat × Nat)) := []
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [8,32]
def n43_QM : List Nat := [1,2,4,16,64,0x80]
def n43_C16 := toC16 n43_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 0 0 63 2 6 64 65 0xfff n43_PM n43_QM n43_C16 [] := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_h : List Nat := []
def n43_d1 := [[DC,DF],[AT,BL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l1 : LevelN true n43_T 1 n43_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n43_cfg (LevelN_nil true n43_T 0) rfl rfl (by decide +kernel)
def n43_x1 := toC16 n43_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len1 : 2 = n43_d1.length := by decide +kernel
def n43_d2 := [[DC,EB,GN],[AT,EB,EW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l2 : LevelN true n43_T 2 n43_d2 :=
  levelStep_fast (nl := 2) (nx := n43_x1) (hintWords 2 512 [2]) n43_cfg n43_l1 n43_len1 rfl (by decide +kernel)
def n43_x2 := toC16 n43_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len2 : 2 = n43_d2.length := by decide +kernel
def n43_d3 := [[EB,EW,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l3 : LevelN true n43_T 3 n43_d3 :=
  levelStep_fast (nl := 2) (nx := n43_x2) (hintWords 4 256 [0x6c]) n43_cfg n43_l2 n43_len2 rfl (by decide +kernel)
def n43_x3 := toC16 n43_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len3 : 1 = n43_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 4 :=
  lowSearch n43_B n43_l3 (by decide +kernel)
def n44_T : Nat := 0x1ab01ab01ab01ab0
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0x3333,4,[2,0,3],false) :=
  mkSlice (w := 0) n44_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s1 : SliceProp true n44_R n44_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n44_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s2 : SliceProp true n44_R n44_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n44_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s3 : SliceProp true n44_R n44_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n44_B n11_B n11_L (by decide +kernel)
def n44_Z : List SliceD := [(0x3333,4,[2,0,3],false),(0xcccc,4,[0,2,3],false),(0xf0f0,3,[3,1,0],true),(0xff00,4,[0,1,2],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n44_s0
  · exact n44_s1
  · exact n44_s2
  · exact n44_s3
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(0,[]),(1,[]),(0,[(0,1,2)]),(1,[(0,0,1),(0,0,2)]),(1,[(0,0,1)]),(1,[(0,0,2)])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[[]],[4,5,7,9,11,12],[0,1,2,3,6,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [16,32,0x80,0x200,0x800,0x1000]
def n44_QM : List Nat := [1,2,4,8,64,0x100,0x400,0x2000,0x4000,0x8000]
def n44_C16 := toC16 n44_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 8 8 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n44_PM n44_QM n44_C16 [] := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_h : List Nat := [0,2,4,1,3,7,5,6]
def n44_d3 := [[DF,DP,EW,GN],[EB,EG,EW,GN],[CG,DP,EW,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l3 : LevelN true n44_T 3 n44_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x12c]) n44_cfg (LevelN_nil true n44_T 2) rfl rfl (by decide +kernel)
def n44_x3 := toC16 n44_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len3 : 3 = n44_d3.length := by decide +kernel
def n44_d4 := [[DF,EB,EW,GN,HY],[CG,EB,EW,GN,HY],[DP,EB,EW,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4 : LevelN true n44_T 4 n44_d4 :=
  levelStep_fast (nl := 3) (nx := n44_x3) (hintWords 16 128 [0x74a8444744700a90326823]) n44_cfg n44_l3 n44_len3 rfl (by decide +kernel)
def n44_x4 := toC16 n44_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len4 : 3 = n44_d4.length := by decide +kernel
def n44_d5 := [[EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5 : LevelN true n44_T 5 n44_d5 :=
  levelStep_fast (nl := 3) (nx := n44_x4) (hintWords 16 128 [0x101000003211220000a09118222322]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_x5 := toC16 n44_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len5 : 1 = n44_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 6 :=
  lowSearch n44_B n44_l5 (by decide +kernel)
def n45_T : Nat := 0x6ac06ac06ac06ac
def n45_R : List Nat := [0,1,2,3]
def n45_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n45_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s1 : SliceProp true n45_R n45_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n45_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s2 : SliceProp true n45_R n45_T (0xcccc,3,[3,2,0],true) :=
  mkSlice (w := 2) n45_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s3 : SliceProp true n45_R n45_T (0xf0f,4,[1,0,3],false) :=
  mkSlice (w := 0) n45_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s4 : SliceProp true n45_R n45_T (0xff,3,[0,1,2],false) :=
  mkSlice (w := 0) n45_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s5 : SliceProp true n45_R n45_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n45_B n13_B n13_L (by decide +kernel)
def n45_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xcccc,3,[3,2,0],true),(0xf0f,4,[1,0,3],false),(0xff,3,[0,1,2],false),(0xff00,4,[0,1,2],false)]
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
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(5,[]),(2,[]),(5,[(2,1,2)]),(0,[]),(3,[]),(1,[]),(5,[(2,0,2)]),(5,[(1,0,2)]),(3,[(2,1,2)]),(1,[(2,0,2),(2,0,1)]),(1,[(2,0,1)]),(0,[(2,0,1)]),(5,[(2,0,2),(2,1,2)]),(5,[(1,0,2),(1,1,2)]),(3,[(0,1,2)]),(0,[(1,0,1)]),(5,[(1,1,2)]),(1,[(0,0,2)]),(1,[(0,0,1),(0,0,2)]),(1,[(2,0,2)]),(1,[(0,0,1)])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[[]],[2,3,5,7,9,10],[0,1,4,6,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [4,8,32,0x80,0x200,0x400]
def n45_QM : List Nat := [1,2,16,64,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n45_C16 := toC16 n45_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 22 22 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n45_PM n45_QM n45_C16 [] := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_h : List Nat := [2,4,1,0,5,16,12,6,3,17,15,9,18,7,20,8,14,19,11,13,21,10]
def n45_d3 := [[AA,AT,AU],[EB,HB,HK,HY],[DP,EB,HB,HK],[DN,DP,EW,GN],[DN,DP,GN,HK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l3 : LevelN true n45_T 3 n45_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 102 [0x2709c1ce]) n45_cfg (LevelN_nil true n45_T 2) rfl rfl (by decide +kernel)
def n45_x3 := toC16 n45_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len3 : 5 = n45_d3.length := by decide +kernel
def n45_d4 := [[EB,EW,GN,GS,HY],[AA,AT,EW,GN],[AT,AU,EB,HY],[EB,EW,GN,HB,HY],[DP,EB,GN,HK,HY],[AU,DP,EB,GN,HY],[DP,EB,EW,FX,GN],[DP,EB,EW,GN,HB],[DP,EB,EW,GN,HK],[DP,EB,GN,HK],[AU,DP,EB,GN],[AA,EB,EW,GN,HK],[AA,EB,GN,HK],[AA,AU,EB,GN],[DN,EB,EW,GN,HY],[DN,EB,GN,HK,HY],[EB,GN,HF,HK,HY],[DD,EB,EW,GN,HY],[EB,EW,GN,GU,HY],[DJ,EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l4 : LevelN true n45_T 4 n45_d4 :=
  levelStep_fast (nl := 5) (nx := n45_x3) (hintWords 32 102 [0x62006ba84215cc0564b18c8d183a0e09842118c2348318f7b06384a4c9321a842107bf118c899860817a06f8c0b705d01b358d62d8c289964a929410e701c62,1]) n45_cfg n45_l3 n45_len3 rfl (by decide +kernel)
def n45_x4 := toC16 n45_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len4 : 20 = n45_d4.length := by decide +kernel
def n45_d5 := [[BL,EB,EW,GN,HY],[AT,EB,EW,GN,HY],[DP,EB,EW,GN,HY],[DP,EB,EW,GN],[AA,EB,EW,GN],[EB,EW,GN,HK,HY],[EB,GN,HK,HY],[AU,EB,GN,HY],[BS,EB,EW,GN,HY],[AY,EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l5 : LevelN true n45_T 5 n45_d5 :=
  levelStep_fast (nl := 20) (nx := n45_x4) (hintWords 64 85 [0x1d01201c0010410010400010406da00100100110f0001406401820800406052c51571c41c4104105001040104182086105182104084082002042142582082102,0x100829504054101420420021424421820821850850a17840829104100821898d48a12445c41041041041010410410410440413e049f78f1041043c41041043c0,0x1000145040000040182080a40100002082182040002142a020829c21021430c53230c381b31814c1451830c614614630c1824429854511461454224517da]) n45_cfg n45_l4 n45_len4 rfl (by decide +kernel)
def n45_x5 := toC16 n45_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len5 : 10 = n45_d5.length := by decide +kernel
def n45_d6 := [[EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l6 : LevelN true n45_T 6 n45_d6 :=
  levelStep_fast (nl := 10) (nx := n45_x5) (hintWords 32 102 [0xf8425f04262f4dcd949a0873825c8525886]) n45_cfg n45_l5 n45_len5 rfl (by decide +kernel)
def n45_x6 := toC16 n45_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len6 : 1 = n45_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 7 :=
  lowSearch n45_B n45_l6 (by decide +kernel)
def n46_T : Nat := 0x35af3aa035af3aa
def n46_R : List Nat := [0,1,2,3,4]
def n46_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,10,14),(3,0,8),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s0 : SliceProp true n46_R n46_T (0x55555555,6,[2,1,3,4],false) :=
  mkSlice (w := 0) n46_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s1 : SliceProp true n46_R n46_T (0x33333333,5,[0,3,2,4],false) :=
  mkSlice (w := 0) n46_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s2 : SliceProp true n46_R n46_T (0xcccccccc,7,[2,0,3,4],false) :=
  mkSlice (w := 2) n46_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s3 : SliceProp true n46_R n46_T (0x30303030,4,[0,3,4],false) :=
  mkSlice (w := 4) n46_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s4 : SliceProp true n46_R n46_T (0x330033,4,[0,2,4],false) :=
  mkSlice (w := 0) n46_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s5 : SliceProp true n46_R n46_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n46_B n14_B n14_L (by decide +kernel)
def n46_Z : List SliceD := [(0x55555555,6,[2,1,3,4],false),(0x33333333,5,[0,3,2,4],false),(0xcccccccc,7,[2,0,3,4],false),(0x30303030,4,[0,3,4],false),(0x330033,4,[0,2,4],false),(0xffff0000,6,[0,1,2,3],false)]
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by
  simp only [n46_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n46_s0
  · exact n46_s1
  · exact n46_s2
  · exact n46_s3
  · exact n46_s4
  · exact n46_s5
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(1,[]),(3,[]),(0,[]),(2,[(1,1,2)]),(2,[]),(5,[]),(2,[(2,0,2)]),(2,[(0,0,3)])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[],[1,3,5,7,8,9,12,13,14,15,17,19,20,22,24,25],[0,2,4,6,10,11,16,18,21,23,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [2,8,32,0x80,0x100,0x200,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000,0x400000,0x1000000,0x2000000]
def n46_QM : List Nat := [1,4,16,64,0x400,0x800,0x10000,0x40000,0x200000,0x800000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n46_C16 := toC16 n46_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 9 9 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n46_PM n46_QM n46_C16 [] := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_h : List Nat := [3,1,2,0,6,5,4,7,8]
def n46_d7 := [[EB,EW,GN,HY,IT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l7 : LevelN true n46_T 7 n46_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x606026628627206161501051251521333303343032231331]) n46_cfg (LevelN_nil true n46_T 6) rfl rfl (by decide +kernel)
def n46_x7 := toC16 n46_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len7 : 1 = n46_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 8 :=
  lowSearch n46_B n46_l7 (by decide +kernel)
def n47_T : Nat := 0x3ac03ac03ac03ac
def n47_R : List Nat := [0,1,2,3]
def n47_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s0 : SliceProp true n47_R n47_T (0x5555,4,[1,3,2],false) :=
  mkSlice (w := 0) n47_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s1 : SliceProp true n47_R n47_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n47_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s2 : SliceProp true n47_R n47_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n47_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s3 : SliceProp true n47_R n47_T (0xff,3,[0,1,2],false) :=
  mkSlice (w := 0) n47_B n6_B n6_L (by decide +kernel)
def n47_Z : List SliceD := [(0x5555,4,[1,3,2],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false),(0xff,3,[0,1,2],false)]
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by
  simp only [n47_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n47_s0
  · exact n47_s1
  · exact n47_s2
  · exact n47_s3
def n47_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(1,[]),(2,[]),(1,[(1,0,1)]),(0,[(1,0,2),(1,1,2)]),(0,[(1,1,2)])]
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[[]],[2,3,5,7,8,9],[0,1,4,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [4,8,32,0x80,0x100,0x200]
def n47_QM : List Nat := [1,2,16,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n47_C16 := toC16 n47_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 9 9 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n47_PM n47_QM n47_C16 [] := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_h : List Nat := [0,5,6,1,2,4,7,3,8]
def n47_d3 := [[EB,HK,HY,IH],[AF,EB,HK,HY],[EB,EY,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l3 : LevelN true n47_T 3 n47_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x1b7]) n47_cfg (LevelN_nil true n47_T 2) rfl rfl (by decide +kernel)
def n47_x3 := toC16 n47_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len3 : 3 = n47_d3.length := by decide +kernel
def n47_d4 := [[EB,GN,HK,HY],[EB,EW,GN,HY,IH],[AF,EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l4 : LevelN true n47_T 4 n47_d4 :=
  levelStep_fast (nl := 3) (nx := n47_x3) (hintWords 16 128 [0xa5b409408a953266266222]) n47_cfg n47_l3 n47_len3 rfl (by decide +kernel)
def n47_x4 := toC16 n47_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len4 : 3 = n47_d4.length := by decide +kernel
def n47_d5 := [[EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l5 : LevelN true n47_T 5 n47_d5 :=
  levelStep_fast (nl := 3) (nx := n47_x4) (hintWords 16 128 [0x1ba115515559551004014000000000]) n47_cfg n47_l4 n47_len4 rfl (by decide +kernel)
def n47_x5 := toC16 n47_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len5 : 1 = n47_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 6 :=
  lowSearch n47_B n47_l5 (by decide +kernel)
def n48_T : Nat := 0x8a008a008a008a0
def n48_R : List Nat := [0,1,2,3]
def n48_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n48_B n4_B n4_L (by decide +kernel)
def n48_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n48_s0
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[],[5,7,11],[0,1,2,3,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [32,0x80,0x800]
def n48_QM : List Nat := [1,2,4,8,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n48_C16 := toC16 n48_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 5 5 8191 3 13 8192 0x4002001 0x7fffffffff n48_PM n48_QM n48_C16 [] := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_h : List Nat := [0,1,2,3,4]
def n48_d4 := [[EB,EW,GN,HY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l4 : LevelN true n48_T 4 n48_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23440000]) n48_cfg (LevelN_nil true n48_T 3) rfl rfl (by decide +kernel)
def n48_x4 := toC16 n48_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len4 : 1 = n48_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 5 :=
  lowSearch n48_B n48_l4 (by decide +kernel)
def n49_T : Nat := 0x3c88f0003c88f0
def n49_R : List Nat := [0,1,2,3,4]
def n49_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s0 : SliceProp true n49_R n49_T (0x55555555,5,[2,1,4,3],false) :=
  mkSlice (w := 0) n49_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s1 : SliceProp true n49_R n49_T (0xaaaaaaaa,7,[1,2,3,4],false) :=
  mkSlice (w := 1) n49_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s2 : SliceProp true n49_R n49_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n49_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s3 : SliceProp true n49_R n49_T (0xf0f0f0f,5,[1,0,4,3],false) :=
  mkSlice (w := 0) n49_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s4 : SliceProp true n49_R n49_T (0x550055,4,[2,1,4],false) :=
  mkSlice (w := 0) n49_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s5 : SliceProp true n49_R n49_T (0x55550000,4,[1,2,3],false) :=
  mkSlice (w := 16) n49_B n13_B n13_L (by decide +kernel)
def n49_Z : List SliceD := [(0x55555555,5,[2,1,4,3],false),(0xaaaaaaaa,7,[1,2,3,4],false),(0xcccccccc,6,[0,2,3,4],false),(0xf0f0f0f,5,[1,0,4,3],false),(0x550055,4,[2,1,4],false),(0x55550000,4,[1,2,3],false)]
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by
  simp only [n49_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n49_s0
  · exact n49_s1
  · exact n49_s2
  · exact n49_s3
  · exact n49_s4
  · exact n49_s5
def n49_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(4,[]),(5,[]),(3,[]),(1,[]),(1,[(1,1,2)]),(1,[(2,1,2)]),(1,[(3,1,3)]),(1,[(3,2,3)])]
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[],[4,5,6,7,11,15,18,19,20,21],[0,1,2,3,8,9,10,12,13,14,16,17,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [16,32,64,0x80,0x800,0x8000,0x40000,0x80000,0x100000,0x200000]
def n49_QM : List Nat := [1,2,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x10000,0x20000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n49_C16 := toC16 n49_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 10 10 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n49_PM n49_QM n49_C16 [] := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_h : List Nat := [1,0,4,3,2,5,6,7,8,9]
def n49_d7 := [[EB,EW,GN,HY,IT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l7 : LevelN true n49_T 7 n49_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x93328434274664113311211241143505305202504050110110]) n49_cfg (LevelN_nil true n49_T 6) rfl rfl (by decide +kernel)
def n49_x7 := toC16 n49_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len7 : 1 = n49_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 8 :=
  lowSearch n49_B n49_l7 (by decide +kernel)
def n50_T : Nat := 0x500055ff76fc66cc
def n50_R : List Nat := [0,1,2,3,4,5]
def n50_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,16,20),(3,1,9),(4,4,20),(5,0,32)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s0 : SliceProp true n50_R n50_T (0x5555555555555555,7,[2,3,1,5,4],false) :=
  mkSlice (w := 0) n50_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s1 : SliceProp true n50_R n50_T (0xaaaaaaaaaaaaaaaa,8,[2,1,4,3,5],false) :=
  mkSlice (w := 1) n50_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s2 : SliceProp true n50_R n50_T (0x3333333333333333,9,[2,3,4,0,5],false) :=
  mkSlice (w := 0) n50_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s3 : SliceProp true n50_R n50_T (0xcccccccccccccccc,5,[0,4,5,3,2],true) :=
  mkSlice (w := 2) n50_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s4 : SliceProp true n50_R n50_T (0xf0f0f0f0f0f0f0f,7,[1,0,3,4,5],false) :=
  mkSlice (w := 0) n50_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s5 : SliceProp true n50_R n50_T (0x55005500550055,5,[1,2,5,4],false) :=
  mkSlice (w := 0) n50_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s6 : SliceProp true n50_R n50_T (0xff00ff00ff00ff00,8,[2,4,1,5,0],false) :=
  mkSlice (w := 8) n50_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s7 : SliceProp true n50_R n50_T (0xf0f00000f0f,5,[1,5,0,3],false) :=
  mkSlice (w := 0) n50_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s8 : SliceProp true n50_R n50_T (0xffffffff,6,[2,4,1,0,3],false) :=
  mkSlice (w := 0) n50_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s9 : SliceProp true n50_R n50_T (0x3333333300000000,4,[0,4,3,2],true) :=
  mkSlice (w := 32) n50_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s10 : SliceProp true n50_R n50_T (0x1111111111111111,5,[2,3,5,4],false) :=
  mkSlice (w := 0) n50_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s11 : SliceProp true n50_R n50_T (0x2222222222222222,6,[2,3,4,5],false) :=
  mkSlice (w := 1) n50_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s12 : SliceProp true n50_R n50_T (0x5000500050005,3,[1,5,4],false) :=
  mkSlice (w := 0) n50_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s13 : SliceProp true n50_R n50_T (0xa0a0a0a0a0a0a0a,6,[1,4,3,5],false) :=
  mkSlice (w := 1) n50_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s14 : SliceProp true n50_R n50_T (0x5050505050505050,5,[3,1,4,5],false) :=
  mkSlice (w := 4) n50_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s15 : SliceProp true n50_R n50_T (0xa0a0a0a0a0a0a0a0,7,[1,4,3,5],false) :=
  mkSlice (w := 5) n50_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s16 : SliceProp true n50_R n50_T (0xaa00aa00aa00aa,5,[1,2,5,4],false) :=
  mkSlice (w := 1) n50_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s17 : SliceProp true n50_R n50_T (0x5500550055005500,5,[2,1,5,4],false) :=
  mkSlice (w := 8) n50_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s18 : SliceProp true n50_R n50_T (0xa0a00000a0a,4,[1,5,3],false) :=
  mkSlice (w := 1) n50_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s19 : SliceProp true n50_R n50_T (0x5555000055550000,4,[2,3,1,5],false) :=
  mkSlice (w := 16) n50_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s20 : SliceProp true n50_R n50_T (0xaaaa0000aaaa0000,5,[2,1,3,5],false) :=
  mkSlice (w := 17) n50_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s21 : SliceProp true n50_R n50_T (0xaaaaaaaa,5,[2,4,1,3],false) :=
  mkSlice (w := 1) n50_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s22 : SliceProp true n50_R n50_T (0x303030303030303,5,[0,3,4,5],false) :=
  mkSlice (w := 0) n50_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s23 : SliceProp true n50_R n50_T (0x3030303030303030,7,[3,4,0,5],false) :=
  mkSlice (w := 4) n50_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s24 : SliceProp true n50_R n50_T (0xc0c0c0c0c0c0c0c0,4,[0,4,5,3],true) :=
  mkSlice (w := 6) n50_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s25 : SliceProp true n50_R n50_T (0x11001100110011,4,[2,5,4],false) :=
  mkSlice (w := 0) n50_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s26 : SliceProp true n50_R n50_T (0x3300330033003300,6,[2,4,0,5],false) :=
  mkSlice (w := 8) n50_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s27 : SliceProp true n50_R n50_T (0xcccc3333cccc3333,9,[2,3,1,5,0],false) :=
  mkEqSlice (src := 1) (dst := 4) n50_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s28 : SliceProp true n50_R n50_T (0x30300000303,4,[5,0,3],false) :=
  mkSlice (w := 0) n50_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s29 : SliceProp true n50_R n50_T (0x3333000033330000,5,[2,3,0,5],false) :=
  mkSlice (w := 16) n50_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s30 : SliceProp true n50_R n50_T (0xcccc0000cccc0000,4,[0,5,3,2],true) :=
  mkSlice (w := 18) n50_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s31 : SliceProp true n50_R n50_T (0xcccccccc33333333,9,[2,3,4,0,1],false) :=
  mkEqSlice (src := 1) (dst := 5) n50_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s32 : SliceProp true n50_R n50_T (0xcccccccc00000000,4,[0,4,3,2],true) :=
  mkSlice (w := 34) n50_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s33 : SliceProp true n50_R n50_T (0x50005000500050,4,[1,4,5],false) :=
  mkSlice (w := 4) n50_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s34 : SliceProp true n50_R n50_T (0xf000f000f000f00,6,[1,4,0,5],false) :=
  mkSlice (w := 8) n50_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s35 : SliceProp true n50_R n50_T (0xf000f000f000f000,5,[4,1,5,0],false) :=
  mkSlice (w := 12) n50_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s36 : SliceProp true n50_R n50_T (0xf0f00000f0f0,5,[1,5,0,3],false) :=
  mkSlice (w := 4) n50_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s37 : SliceProp true n50_R n50_T (0xf0f00000f0f0000,5,[1,0,3,5],false) :=
  mkSlice (w := 16) n50_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s38 : SliceProp true n50_R n50_T (0xf0f00000f0f00000,4,[0,5,1,3],true) :=
  mkSlice (w := 20) n50_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s39 : SliceProp true n50_R n50_T (0xf0f0f0f00f0f0f0f,8,[1,4,3,2,0],false) :=
  mkEqSlice (src := 2) (dst := 5) n50_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s40 : SliceProp true n50_R n50_T (0xf0f,4,[1,0,3],false) :=
  mkSlice (w := 0) n50_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s41 : SliceProp true n50_R n50_T (0xf0f0f0f0,5,[4,1,0,3],false) :=
  mkSlice (w := 4) n50_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s42 : SliceProp true n50_R n50_T (0x3030303000000000,3,[0,4,3],true) :=
  mkSlice (w := 36) n50_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s43 : SliceProp true n50_R n50_T (0xf0000000f00,4,[1,5,0],false) :=
  mkSlice (w := 8) n50_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s44 : SliceProp true n50_R n50_T (0xff000000ff000000,6,[2,1,5,0],false) :=
  mkSlice (w := 24) n50_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s45 : SliceProp true n50_R n50_T (0xff00ff00,5,[2,4,0,1],false) :=
  mkSlice (w := 8) n50_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s46 : SliceProp true n50_R n50_T (0xffff00000000ffff,8,[2,3,1,4,0],false) :=
  mkEqSlice (src := 4) (dst := 5) n50_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s47 : SliceProp true n50_R n50_T (0xffff0000,5,[2,1,0,3],false) :=
  mkSlice (w := 16) n50_B n34_B n34_L (by decide +kernel)
def n50_Z : List SliceD := [(0x5555555555555555,7,[2,3,1,5,4],false),(0xaaaaaaaaaaaaaaaa,8,[2,1,4,3,5],false),(0x3333333333333333,9,[2,3,4,0,5],false),(0xcccccccccccccccc,5,[0,4,5,3,2],true),(0xf0f0f0f0f0f0f0f,7,[1,0,3,4,5],false),(0x55005500550055,5,[1,2,5,4],false),(0xff00ff00ff00ff00,8,[2,4,1,5,0],false),(0xf0f00000f0f,5,[1,5,0,3],false),(0xffffffff,6,[2,4,1,0,3],false),(0x3333333300000000,4,[0,4,3,2],true),(0x1111111111111111,5,[2,3,5,4],false),(0x2222222222222222,6,[2,3,4,5],false),(0x5000500050005,3,[1,5,4],false),(0xa0a0a0a0a0a0a0a,6,[1,4,3,5],false),(0x5050505050505050,5,[3,1,4,5],false),(0xa0a0a0a0a0a0a0a0,7,[1,4,3,5],false),(0xaa00aa00aa00aa,5,[1,2,5,4],false),(0x5500550055005500,5,[2,1,5,4],false),(0xa0a00000a0a,4,[1,5,3],false),(0x5555000055550000,4,[2,3,1,5],false),(0xaaaa0000aaaa0000,5,[2,1,3,5],false),(0xaaaaaaaa,5,[2,4,1,3],false),(0x303030303030303,5,[0,3,4,5],false),(0x3030303030303030,7,[3,4,0,5],false),(0xc0c0c0c0c0c0c0c0,4,[0,4,5,3],true),(0x11001100110011,4,[2,5,4],false),(0x3300330033003300,6,[2,4,0,5],false),(0xcccc3333cccc3333,9,[2,3,1,5,0],false),(0x30300000303,4,[5,0,3],false),(0x3333000033330000,5,[2,3,0,5],false),(0xcccc0000cccc0000,4,[0,5,3,2],true),(0xcccccccc33333333,9,[2,3,4,0,1],false),(0xcccccccc00000000,4,[0,4,3,2],true),(0x50005000500050,4,[1,4,5],false),(0xf000f000f000f00,6,[1,4,0,5],false),(0xf000f000f000f000,5,[4,1,5,0],false),(0xf0f00000f0f0,5,[1,5,0,3],false),(0xf0f00000f0f0000,5,[1,0,3,5],false),(0xf0f00000f0f00000,4,[0,5,1,3],true),(0xf0f0f0f00f0f0f0f,8,[1,4,3,2,0],false),(0xf0f,4,[1,0,3],false),(0xf0f0f0f0,5,[4,1,0,3],false),(0x3030303000000000,3,[0,4,3],true),(0xf0000000f00,4,[1,5,0],false),(0xff000000ff000000,6,[2,1,5,0],false),(0xff00ff00,5,[2,4,0,1],false),(0xffff00000000ffff,8,[2,3,1,4,0],false),(0xffff0000,5,[2,1,0,3],false)]
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by
  simp only [n50_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
def n50_C : List (Nat × List (Nat × Nat × Nat)) := [(19,[]),(12,[]),(3,[]),(9,[]),(24,[]),(35,[]),(20,[]),(8,[]),(7,[]),(22,[]),(10,[]),(27,[(0,1,4)]),(27,[(2,1,4)]),(5,[]),(27,[(1,2,3)]),(27,[(2,2,3)]),(27,[(0,0,2)]),(27,[(3,0,2)]),(0,[]),(11,[]),(6,[]),(23,[]),(4,[]),(27,[]),(2,[]),(2,[(0,0,2)]),(44,[]),(2,[(0,2,4)]),(46,[]),(1,[]),(15,[]),(2,[(0,1,3)]),(14,[]),(20,[(2,0,2)]),(33,[]),(5,[(3,1,3)]),(28,[]),(40,[]),(6,[(2,0,4)]),(37,[]),(16,[]),(17,[]),(2,[(0,1,3),(2,0,5)]),(7,[(1,0,1)]),(14,[(1,1,3)]),(0,[(1,2,3)]),(5,[(1,0,2)]),(6,[(2,0,4),(1,2,3)]),(37,[(1,0,3)]),(16,[(1,0,2)]),(45,[(2,0,2)]),(21,[(2,0,3)]),(6,[(1,1,4)]),(47,[]),(29,[]),(2,[(0,1,3),(1,2,5)]),(20,[(1,1,3)]),(6,[(1,1,4),(1,2,3)]),(30,[]),(45,[(1,1,2)]),(43,[]),(18,[]),(8,[(0,0,1)]),(17,[(0,0,3)]),(10,[(0,0,3)]),(15,[(2,1,2)]),(16,[(0,1,3)]),(36,[]),(6,[(2,1,4)]),(2,[(0,1,3),(2,2,5)]),(45,[(2,1,2)]),(21,[(2,1,3)]),(36,[(1,0,1)]),(6,[(2,1,4),(1,2,3)]),(32,[]),(42,[]),(6,[(1,3,4)]),(45,[]),(2,[(0,1,3),(1,4,5)]),(21,[]),(47,[(0,2,3)]),(21,[(0,0,1)]),(6,[(1,3,4),(1,2,3)]),(1,[(1,3,4),(1,1,4)]),(13,[(1,2,3),(1,0,3)]),(0,[(0,0,4),(1,2,3)]),(44,[(1,2,3),(1,1,2)]),(13,[(1,0,3),(1,2,3)]),(43,[(1,0,1)]),(18,[(1,0,1)]),(44,[(1,1,2),(1,2,3)]),(15,[(1,2,3),(1,0,3)]),(1,[(1,1,4),(1,3,4)]),(13,[(1,2,3)]),(0,[(0,0,4)]),(6,[(0,0,1),(1,3,4)]),(20,[(2,1,3)]),(7,[(2,0,1)]),(7,[(3,0,1)]),(38,[]),(44,[(1,2,3)]),(15,[(1,2,3)]),(1,[(1,3,4)]),(2,[(0,1,3),(2,4,5)]),(31,[]),(41,[]),(26,[]),(23,[(0,0,2)]),(34,[]),(13,[]),(6,[(1,2,3),(1,4,5)]),(35,[(1,1,2)]),(1,[(1,1,4),(3,3,5)]),(6,[(1,2,3),(3,4,5)]),(45,[(0,0,1)]),(15,[(1,0,3),(3,2,4)]),(34,[(1,0,3)]),(6,[(1,2,3)]),(1,[(1,1,4)]),(44,[(1,1,2)]),(13,[(1,0,3)]),(0,[(1,2,3),(0,0,4)]),(44,[(1,0,3),(1,1,2)]),(21,[(0,0,1),(1,3,4)]),(45,[(0,0,1),(1,2,4)]),(7,[(1,0,1),(0,2,3)]),(6,[(0,0,1),(1,2,3)]),(20,[(1,2,3),(1,1,3)]),(7,[(0,2,3),(1,0,1)]),(8,[(0,0,1),(0,3,4)]),(8,[(0,3,4),(0,0,1)]),(15,[(1,0,3)]),(36,[(0,2,3),(1,0,1)]),(33,[(1,0,2)]),(8,[(0,3,4)]),(10,[(0,1,3)]),(10,[(0,1,2)]),(0,[(0,3,4),(1,2,3)]),(0,[(1,2,3),(0,3,4)]),(2,[(0,1,3),(3,2,4)]),(0,[(3,3,4),(1,2,3)]),(0,[(1,2,3),(3,3,4)]),(27,[(0,1,4),(1,2,3)]),(2,[(0,0,2),(0,1,3)]),(20,[(1,0,2)]),(6,[(0,0,1),(1,4,5)]),(22,[(0,0,1)]),(11,[(0,0,2),(1,1,4)]),(43,[(2,0,1)]),(14,[(2,1,3)]),(18,[(2,0,1)]),(7,[(0,2,3)]),(35,[(1,0,3)]),(44,[(1,0,3)]),(26,[(0,0,1)]),(6,[(0,0,1)]),(27,[(0,1,4),(0,0,2)]),(2,[(0,1,3),(0,0,2)]),(41,[(0,2,3)]),(22,[(0,2,3)]),(0,[(0,0,4),(0,3,4)]),(0,[(0,3,4),(0,0,4)]),(20,[(1,2,3)]),(28,[(0,1,2)]),(11,[(0,0,2),(0,2,3)]),(36,[(0,2,3)]),(25,[]),(27,[(0,1,4),(0,1,3)]),(0,[(0,3,4)]),(2,[(0,2,4),(0,1,3)]),(11,[(0,2,3)]),(27,[(0,1,4),(0,2,3)]),(2,[(0,1,3),(0,2,4)]),(0,[(3,3,4)]),(2,[(2,2,4),(0,1,3)]),(6,[(1,0,4)]),(27,[(0,1,4),(1,0,5)]),(6,[(1,0,4),(1,2,3)]),(6,[(1,2,3),(1,0,4)]),(44,[(1,1,2),(1,0,3)]),(36,[(1,0,1),(0,2,3)]),(8,[(0,3,4),(1,0,5)]),(36,[(0,2,3),(2,0,1)]),(21,[(1,0,3)]),(36,[(1,0,1),(3,2,3)]),(45,[(1,0,2)]),(23,[(0,0,2),(3,1,3)]),(47,[(0,2,3),(1,0,4)]),(23,[(0,0,2),(1,1,3)]),(40,[(0,1,2)]),(36,[(3,2,3)]),(23,[(0,0,2),(0,1,3)]),(23,[(2,1,3),(0,0,2)]),(4,[(0,1,2)]),(37,[(0,1,2)]),(10,[(3,0,3)]),(17,[(3,0,3)]),(37,[(0,1,2),(1,0,3)]),(47,[(0,2,3),(2,0,4)]),(35,[(2,1,2)]),(33,[(2,0,2)]),(37,[(2,0,3),(0,1,2)]),(7,[(2,0,1),(0,2,3)]),(44,[(2,0,3)]),(27,[(0,1,4),(2,0,5)]),(6,[(1,2,3),(2,0,4)]),(8,[(0,3,4),(2,0,5)]),(44,[(2,0,3),(1,1,2)]),(14,[(0,0,3)]),(34,[(1,1,2)]),(37,[(1,0,3),(0,1,2)]),(8,[(0,3,4),(1,1,5)]),(35,[(1,0,3),(1,1,2)]),(22,[(0,0,1),(1,2,4)]),(34,[(1,1,2),(1,0,3)]),(6,[(1,2,3),(1,1,4)]),(10,[(0,0,1)]),(41,[(0,2,3),(1,0,4)]),(27,[(0,1,4),(3,2,3)]),(27,[(0,1,4),(2,2,5)]),(41,[(0,2,3),(2,0,4)]),(25,[(0,0,2)]),(22,[(0,0,1),(2,2,4)]),(35,[(2,0,3)]),(23,[(0,0,2),(2,1,4)]),(21,[(0,0,1),(3,3,4)]),(45,[(0,0,1),(3,2,4)]),(14,[(2,1,3),(1,2,4)]),(1,[(2,2,3)]),(31,[(0,1,3),(2,2,5)]),(8,[(0,3,4),(2,1,5)]),(6,[(1,2,3),(2,1,4)]),(34,[(1,2,3)]),(27,[(0,1,4),(1,3,5)]),(8,[(3,0,1),(0,3,4)]),(34,[(1,2,3),(1,0,3)]),(17,[(1,1,2)]),(26,[(1,2,3)]),(34,[(1,0,3),(1,2,3)]),(6,[(1,2,3),(1,3,4)]),(29,[(0,1,2)]),(43,[(3,0,1)]),(6,[(1,3,4),(0,0,1)]),(37,[(0,1,2),(1,3,4)]),(23,[(0,0,2),(1,3,4)]),(6,[(3,0,1),(1,3,4)]),(31,[(0,1,3)]),(27,[(0,1,4),(2,3,5)]),(47,[(3,2,3)]),(41,[(3,2,3)]),(45,[(3,0,1)]),(31,[(0,1,3),(0,0,2)]),(23,[(0,0,2),(2,3,4)]),(31,[(3,0,2),(0,1,3)]),(26,[(3,0,1)]),(14,[(3,0,3),(1,1,3)]),(10,[(3,1,2)]),(26,[(3,2,3)]),(1,[(1,1,4),(1,3,5)]),(6,[(1,2,3),(0,0,1)]),(6,[(1,2,3),(3,0,1)]),(6,[(0,0,1),(2,2,3)]),(1,[(3,0,2),(1,1,4)]),(6,[(3,0,1),(1,2,3)]),(25,[(3,0,2)]),(6,[(3,0,1),(2,2,3)]),(6,[(2,2,3)]),(6,[(1,2,3),(1,1,5)]),(27,[(1,2,3),(2,1,4)]),(27,[(0,1,4),(2,2,3)]),(14,[(3,0,2)]),(14,[(3,0,3)]),(23,[(3,0,3),(0,0,2)]),(14,[(0,0,2)]),(6,[(3,0,1)]),(6,[(3,0,1),(1,4,5)]),(1,[(3,0,2)]),(27,[(3,0,2),(0,1,4)]),(8,[(0,3,4),(3,0,1)]),(14,[(0,0,3),(2,2,4)]),(27,[(0,1,4),(0,1,2)]),(2,[(0,1,3),(0,1,2)]),(2,[(0,1,3),(0,1,4)]),(27,[(0,1,4),(1,2,5)]),(27,[(0,1,4),(3,2,5)]),(6,[(1,1,3)]),(23,[(2,0,2)]),(2,[(2,1,3)]),(40,[(3,1,2)]),(7,[(1,0,1),(3,2,3)]),(8,[(0,0,1),(3,3,4)]),(7,[(3,2,3),(1,0,1)]),(8,[(3,3,4),(0,0,1)]),(29,[(2,1,2)]),(11,[(0,0,2)]),(8,[(3,3,4)]),(36,[(3,2,3),(1,0,1)]),(2,[(2,1,3),(3,2,4)]),(27,[(2,1,4),(1,2,3)]),(11,[(2,2,3)]),(27,[(1,2,3),(0,1,4)]),(27,[(2,1,4),(2,2,3)]),(27,[(2,1,4),(0,0,2)]),(2,[(2,1,3),(0,0,2)]),(7,[(3,2,3)]),(11,[(0,0,2),(3,2,3)]),(27,[(2,1,4),(0,2,3)]),(2,[(2,1,3),(0,2,4)]),(20,[(2,2,3)]),(2,[(2,2,4),(2,1,3)]),(27,[(1,1,2)]),(27,[(3,2,3)]),(2,[(0,2,3)]),(2,[(3,2,3)]),(2,[(3,2,3),(2,0,5)]),(2,[(3,2,3),(1,4,5)]),(2,[(3,2,3),(2,4,5)]),(27,[(3,2,4)]),(2,[(0,3,4)]),(20,[(2,0,3)]),(8,[(3,0,1)]),(2,[(0,3,4),(2,0,5)]),(27,[(0,3,4),(2,1,5)]),(27,[(0,3,4)]),(2,[(0,0,2),(0,3,4)]),(31,[(0,0,2)]),(20,[(1,0,3)]),(2,[(2,3,4)]),(27,[(3,3,4),(2,1,5)]),(27,[(3,3,4)]),(2,[(0,0,2),(2,3,4)]),(27,[(3,3,4),(0,0,2)]),(2,[(2,3,4),(0,0,2)]),(21,[(2,0,2)]),(21,[(0,0,1),(1,2,4)]),(2,[(0,3,4),(3,2,4)]),(24,[(0,1,2)]),(21,[(2,1,2)]),(27,[(1,2,3),(3,4,5)]),(2,[(0,3,4),(2,2,4)]),(27,[(1,2,3),(0,4,5)]),(23,[(3,1,3)]),(27,[(0,0,2),(1,2,3)]),(3,[(0,1,2)]),(27,[(0,2,3),(1,2,3)]),(13,[(1,0,3),(3,1,4)]),(22,[(3,2,3)]),(47,[(1,0,1)]),(8,[(0,0,1),(1,2,5)]),(2,[(0,0,2),(3,2,4)]),(39,[(0,1,3),(1,0,3)]),(2,[(0,0,2),(0,2,4)]),(27,[(1,2,3),(0,0,2)]),(27,[(0,0,2),(2,2,3)]),(2,[(0,2,4),(0,0,2)]),(45,[(2,0,1)]),(8,[(2,0,1)]),(27,[(3,0,2),(1,2,3)]),(2,[(0,1,4),(3,2,4)]),(27,[(1,2,3),(0,1,5)]),(2,[(3,2,4)]),(46,[(1,2,3)]),(46,[(2,2,3),(1,2,3)]),(45,[(1,1,3)]),(8,[(1,1,2)]),(45,[(1,1,3),(0,0,4)]),(8,[(1,1,2),(0,0,5)]),(27,[(1,2,3),(0,0,5)]),(27,[(3,2,3),(1,2,3)]),(5,[(2,0,2)]),(2,[(2,2,4)]),(6,[(1,2,3),(3,1,5)]),(23,[(1,0,3)]),(23,[(3,0,3)]),(27,[(0,2,3)]),(13,[(3,1,3)]),(2,[(0,0,2),(1,4,5)]),(2,[(0,0,2),(2,4,5)]),(27,[(0,0,2),(2,3,5)]),(31,[(0,0,2),(0,2,4)]),(2,[(0,0,2),(0,1,4)]),(2,[(0,0,2),(2,1,4)]),(27,[(2,1,3),(0,0,2)]),(2,[(2,1,4),(0,0,2)]),(2,[(3,2,4),(0,0,2)]),(23,[(2,1,3)]),(23,[(0,1,3)]),(16,[(3,1,3)]),(23,[(0,0,3)]),(31,[(3,0,2)]),(11,[(3,0,2)]),(35,[(2,0,2)]),(23,[(2,0,3)]),(27,[(2,1,3),(3,0,2)]),(27,[(0,1,2)]),(2,[(0,1,2)]),(2,[(2,1,2)]),(2,[(2,1,2),(2,0,5)]),(2,[(2,1,2),(1,4,5)]),(2,[(2,1,2),(2,4,5)]),(27,[(2,1,2)]),(2,[(0,1,4)]),(27,[(0,1,3)]),(2,[(2,1,4)]),(27,[(2,1,3)]),(2,[(0,2,4),(1,2,4)]),(2,[(1,2,4)]),(23,[(1,1,3)]),(2,[(1,2,4),(0,0,5)]),(2,[(3,2,4),(2,0,5)])]
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[[]],[2,3,6,7,9,10,13,14,18,19,20,21,22,23,25,26,28,29,30,32,33,34,35,36,37,38,39,40,42,44,46,60,62],[0,1,4,5,8,11,12,15,16,17,24,27,31,41,43,45,47,48,49,50,51,52,53,54,55,56,57,58,59,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [4,8,64,0x80,0x200,0x400,0x2000,0x4000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x40000000000,0x100000000000,0x400000000000,0x1000000000000000,0x4000000000000000]
def n50_QM : List Nat := [1,2,16,32,0x100,0x800,0x1000,0x8000,0x10000,0x20000,0x1000000,0x8000000,0x80000000,0x20000000000,0x80000000000,0x200000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x2000000000000000,0x8000000000000000]
def n50_C16 := toC16 n50_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 410 410 2147483647 33 31 2147483648 0x100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n50_PM n50_QM n50_C16 [] := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_h : List Nat := [8,1,7,53,43,3,58,0,6,0x97,10,77,13,80,75,46,79,62,0x69,0x86,56,88,0x80,5,0x72,60,9,37,81,0x9e,32]
def n50_d3 := [[CQ,GC,JJ,KC],[CY,HA,HV,IK],[CY,GC,HV,JJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l3 : LevelN true n50_T 3 n50_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n50_cfg (LevelN_nil true n50_T 2) rfl rfl (by decide +kernel)
def n50_x3 := toC16 n50_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len3 : 3 = n50_d3.length := by decide +kernel
def n50_d4 := [[EB,HA,HV,IK,KC],[DZ,HA,HY,IK,KC],[V,EB,HA,HY,KC],[EB,GC,HV,JJ,KC],[EB,HA,HY,JJ,KC],[DZ,GC,HY,JJ,KC],[EB,GZ,HY,IK,KC],[DP,HD,HY,IK,KC],[CQ,DP,GC,IK,KC],[DP,GC,HW,IK,KC],[DP,GC,HY,IO,KC],[DU,EB,GC,HY,KC],[DT,HA,HY,JU,KC],[CW,HA,HV,JU,KC],[CY,GB,IT,KA,KC],[CY,GA,IT,KA,KC],[CY,GC,HV,IT,KA],[CY,GN,HZ,IT,KA],[AM,EI,IT,KA,KC],[DP,GC,HV,IK,KH],[DO,GC,HY,IK,KH],[X,DP,GC,HY,KC],[CY,EL,GN,IT,KC],[CY,HA,HV,IT,JU],[CY,HA,HY,IK,KC],[CY,DP,GC,HV,IK],[CY,GC,HY,JJ,KC],[CY,GN,HV,IT,JJ],[DP,GX,HA,IK,KC],[DP,HA,HV,IK,KC],[DP,HA,HY,JJ,KC],[DO,HA,HY,IK,KC],[V,DP,HA,HY,KC],[DP,GC,HV,JJ,KC],[V,DP,GC,HV,KC],[DO,GC,HY,JJ,KC],[DP,GC,HQ,JJ,KC],[DP,GC,HY,JI,KC],[DP,GZ,HY,IK,KC],[DP,GF,HY,IK,KC],[DP,GC,HY,IN,KC],[DP,DU,GC,HY,KC],[DP,GR,HY,IK,KC],[DP,GC,HY,JA,KC],[V,EB,HD,HY,KC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l4 : LevelN true n50_T 4 n50_d4 :=
  levelStep_fast (nl := 3) (nx := n50_x3) (hintWords 512 56 [0x8140a033480ce1fcb07b4066d0080ce670ff9ccde6f379acd200f67f]) n50_cfg n50_l3 n50_len3 rfl (by decide +kernel)
def n50_x4 := toC16 n50_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len4 : 45 = n50_d4.length := by decide +kernel
def n50_d5_0 := [[EB,GC,HV,IT,KA,KC],[EB,GC,HY,IR,KA,KC],[EB,GC,HY,IS,KA,KC],[CY,EB,GC,HY,IK,KC],[EB,HA,HV,IT,JU,KC],[EB,HA,HY,IK,KC],[EB,HA,HY,IS,JU,KC],[DP,EB,GC,HV,IK,KC],[DP,EB,HA,HY,IK,KC],[DP,EB,GC,HY,JJ,KC],[EB,GC,HY,JJ,KC],[DO,EB,GC,HY,IK,KC],[DP,DZ,GC,HY,IK,KC],[B,DP,GC,HY,IK,KC],[V,DP,EB,GC,HY,KC],[EB,GN,HV,IT,JJ,KC],[EB,EW,HA,HY,IK,KC],[EB,EW,GC,HY,JJ,KC],[BL,DP,GC,HY,IK,KC],[DP,GY,HV,IT,JU,KC],[DP,HB,HV,IK,IT,KC],[K,DP,HB,HV,IT,KC],[DQ,HB,HY,IT,JU,KC],[BI,DP,GN,JL,JU,KC],[DP,DT,GC,HY,JU,KC],[CW,HA,HY,JU,KC],[CW,DP,GC,HV,JU,KC],[CW,EI,HY,JU,KC],[CW,EW,HA,HL,HY,JU],[CW,EW,HA,HY,JU,KC],[H,CW,HA,HY,JU],[CW,EW,GX,HA,JU],[CW,EW,HA,HY,JU,KK],[CJ,DP,DT,HY,JU,KC],[CJ,CW,DP,HV,JU,KC],[CK,CW,DP,HY,JU],[CY,GN,HR,IT,KA,KC],[AL,CY,GN,IT,KA,KC],[CY,GN,HV,IT,JU,KA],[EI,HY,IT,JU,KA,KC],[CO,CY,GN,IT,KA,KC],[AM,CY,GN,IT,KA,KC],[CY,FZ,GN,IT,KA,KC],[AF,CY,GN,IT,KA,KC],[CY,GC,HY,IT,KA,KC],[BA,CY,HY,IT,KA,KC],[CY,GN,HP,IT,KA,KC],[AI,CY,GN,IT,KA,KC],[CY,GN,HU,IT,KA,KC],[CY,GN,HV,IT,KA,KC],[CY,GN,HV,IT,KA],[BI,DP,GN,IT,KA,KC],[DP,GC,HU,IT,KA,KC],[DP,GC,HV,IT,KA,KC],[DP,GC,HY,IR,KA,KC],[DP,GC,HY,IS,KA,KC],[EI,HY,IT,KA,KC],[DQ,GN,HY,IT,KA,KC],[CX,DP,GC,HV,IT,KC],[CY,GN,HV,IT,JU,KH],[BH,DP,GN,IT,KC,KH],[DP,GC,HV,IT,JU,KH],[DP,GC,HY,IK,KC,KH],[AN,DP,GN,IT,JU,KC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l5_0 : LevelN true n50_T 5 n50_d5_0 :=
  levelStep_fast (nl := 45) (nx := n50_x4) (hintWords 512 56 [0x1b0af40361b1cb3a8128a010051cfa04e451289fcfe7240200a23e3f9673c7b3de7856381d674759a3de70f67ccd1f4f67bcd9ecf87d3e6686c3e390acb258,0x42b71b8c562a0100804069ce440201634ebb5d9f57ba62c20100804020b4cd362a1100582c2913e5140674fe5115e706da5d268ce472d1203423acfe6c743e,0x4b1017a946532880946f379c6402c69d01a61f8057a004b8057abb0080402dd5e805ba9700a5c02bb5db29baca651608040200fc02400025dbc016eb0d8658,0x406bce451d6ebb5a8037bfd4c883920101ac42a790abd428b0582c16200a0592c6a8b28149135d82e42ea85c2e436acfe85d52145da9762793c9e536a128dd,0x20086]) n50_cfg n50_l4 n50_len4 rfl (by decide +kernel)
def n50_d5_1 := [[DP,GN,HV,IK,IT,KH],[K,DP,GN,HV,IT,KH],[X,DP,GN,HY,IT,KC],[BH,CY,DP,GN,IT,KC],[CY,HA,HY,IT,JU,KC],[CY,DP,GC,HV,IT,JU],[CY,DP,GC,HY,IK,KC],[CY,DP,GN,HV,IK,IT],[K,CY,DP,GN,HV,IT],[CY,GN,HY,IT,JJ,KC],[DP,GX,HA,IT,JU,KC],[DP,HA,HV,IT,JU,KC],[DP,HA,HY,IK,KC],[DP,HA,HY,IS,JU,KC],[DP,GC,HV,IK,KC],[DP,GC,HV,IS,JU,KC],[DP,GC,HY,JJ,KC],[DO,DP,GC,HY,IK,KC],[A,DP,GC,HY,IK,KC],[V,DP,GC,HY,KC],[DP,GC,HY,JK,JU,KC],[DP,GN,HV,IT,JJ,KC],[V,DP,GN,HV,IT,KC],[DP,DR,GN,HV,IT,KC],[DP,GN,HV,IT,JY,KC],[DP,GN,HQ,IT,JJ,KC],[CY,EW,HA,HY,IT,JU],[DP,EW,HA,HY,IK,KC],[AR,DP,EW,HA,JU],[DP,EW,GX,IT,JU,KK],[DP,EW,GX,HA,IK,JU],[DP,FA,HA,HY,IT,JU],[DP,FX,GC,HY,IK,KC],[DP,EW,GC,HY,JJ,KC],[DP,EW,GC,HQ,JJ,JU],[BK,DP,GC,HY,IK,KC],[DP,EW,GC,HV,IK,KC],[V,CP,GC,HY,KC],[CQ,EB,GC,HY,IK,KC],[EB,HD,HY,IK,KC],[EB,HD,HY,IS,JU,KC],[U,EB,HD,HY,JU,KC],[DZ,EB,HD,HY,IK,KC],[V,DZ,EB,GC,HY,KC],[Z,DZ,EB,GN,HY,KC],[EB,GC,HW,HY,IK,KC],[EB,GC,HY,IO,KC],[Y,EB,GC,HY,KC],[AB,EB,GC,HY,IK,KC],[V,EB,GC,HV,HY,KC],[EA,EB,GC,HY,IK,KC],[EB,GC,HY,IP,KC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l5_1 : LevelN true n50_T 5 n50_d5_1 :=
  levelStep_fast (nl := 45) (nx := n50_x4) (hintWords 512 56 [0x1c144b1b73e163747c3e6dd0080406db65b93e6e0f67b3e9f76fb1d3ed976bd5ea036bb43fecf6bb3da6c9e082390e367aad8ecb6258401bf6092436bd01ad,0xdd20904f039161e0f0e1f0b4680e0ebb7bb9416ff4480e03c37e72dda0b7c80406d37a8140944a2512c200b1b8401cb7872391c904822c1610080d9eb4e5bb,0x407137c8140a5ca2585ec452fb64ba5d7abd5e8057add5e805ba0100b652e014ba5d01be432010c8044160b07dde22101bbda960fe58411cb787d3e944a258,0xe8743a1d1c8e5bc1d160743a2c0ac74592c960574e1d0eab9501d0e8743a28e93472215d4057c615d3a9dc6a753b43a291144a27228c92485992a0b8aa4]) n50_cfg n50_l4 n50_len4 rfl (by decide +kernel)
def n50_d5 : List (List Nat) := (n50_d5_0 ++ n50_d5_1)
theorem n50_l5 : LevelN true n50_T 5 n50_d5 := (LevelN_append n50_l5_0 n50_l5_1)
def n50_x5 := toC16 n50_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len5 : 116 = n50_d5.length := by decide +kernel
def n50_d6_0 := [[EB,GC,HY,IT,JU,KA,KC],[EB,GC,HY,IT,KA,KC],[EB,GN,HV,IT,KA,KC],[EB,GN,HY,IR,IT,KA,KC],[EB,GN,HY,IS,IT,KA,KC],[EB,EW,GC,HY,IT,KA,KC],[H,EB,GC,HY,IT,JU,KA],[BW,EB,EW,GC,HY,IT,KA],[EB,EW,GC,HY,IR,JU,KA],[EB,GN,HV,IT,JU,KH],[CY,EB,GC,HY,IT,JU,KC],[CY,EB,GN,HY,IK,IT,KC],[K,CY,EB,GN,HY,IT,KC],[EB,HA,HY,IT,JU,KC],[DP,EB,GC,HV,IT,JU,KC],[DP,EB,GC,HY,IK,KC],[DP,EB,GC,HY,IS,JU,KC],[DP,EB,GN,HV,IK,IT,KC],[K,DP,EB,GN,HV,IT,KC],[EB,GN,HY,IT,JJ,KC],[EB,EW,HA,HY,IT,JU,KC],[H,EB,HA,HY,IT,JU],[BW,EB,EW,HA,HY,IT,JU],[EB,EW,HA,HY,IK,JU],[EB,EW,FX,GC,HY,IK,JU],[EB,EW,GC,HY,JJ,JU],[DP,EB,EW,GC,HY,IK,KC],[EB,EW,GN,HY,IT,JJ,KC],[DP,GY,HY,IT,JU,KC],[DP,HB,HP,IT,JU,KC],[DP,HB,HV,IT,JU,KC],[DP,HB,HY,IK,IT,KC],[K,DP,HB,HY,IT,JU,KC],[K,DP,HB,HY,IT,KC],[DP,HB,HY,IS,IT,JU,KC],[E,DP,HB,HY,IT,JU,KC],[DP,EH,EW,HY,IT,JU,KC],[DP,EH,HY,IT,JU,KC],[H,DP,EH,HY,IT,JU],[CL,DP,HV,IT,JU,KC],[DP,FZ,GN,JL,JU,KC],[DP,GN,HV,JL,JU,KC],[DP,DT,GN,HY,IT,JU,KC],[CW,DP,GC,HY,JU,KC],[BA,CW,DP,HY,JU,KC],[CW,DP,GN,HV,IT,JU,KC],[CW,EW,HA,HY,JU],[CW,DP,EW,GC,HY,JU,KC],[H,CW,DP,GC,HY,JU],[CW,EI,EW,HY,JU],[CJ,DP,DS,EW,HY,JU],[CJ,CW,DP,EW,HY,JU,KC],[CJ,CW,DP,HY,JU,KC],[H,CJ,CW,DP,HY,JU],[AP,CW,DP,HY,JU,KC],[CW,DP,GN,HY,JU,KC,KG],[CW,DP,DT,GN,HY,JU,KC],[CW,DP,GN,HV,JU,KC],[CY,GN,HY,IT,JU,KA,KC],[DP,GC,HY,IT,JU,KA,KC],[BA,DP,HY,IT,JU,KA,KC],[DP,GN,HR,IT,KA,KC],[DP,GN,HU,IT,JU,KA,KC],[DP,GN,HV,IT,JU,KA,KC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l6_0 : LevelN true n50_T 6 n50_d6_0 :=
  levelStep_fast (nl := 116) (nx := n50_x5) (hintWords 512 56 [0x30140aa0015824060315e7006032ce6cb0031700c064bcd00c0603018b85c090495b385a158af362b2b668a0572592ca85528154ac551d0aca2511c140a050,0x2c9eb3c592c810587915964f0782a960b07a2a960f23a159346a03ce8ac7436039373a091f0e856720100c063a010b8083a010085c2e000f7363c31154c061,0x28e9ca3a641144a282289447072288e1005928a033a3a1d6947c3e289474851d18f87038158acb259cf967442b289cb42381d668759e20100f5a03d9673e7b,0x2b164068a15937528627a0100592ce90b259402009e894313500802793cfe7f26a0100380180d01a11c0eb523a289646b9c158e857a0d4144e5a1412090080,0x4ba5c74720000130204b9ecf67bcf9ef547b3d9ecf8973e1ecaa7b3da592c4b4a900c29249a508093202488055201008040200007baa1f8048090000d91259,0x40200de6f40200aa552c154b2592c1e756032c9589e5128eb0a2a31f6ac57aa4f8e8749f000f902814094440204ba5ca251d2147568140a04e45128a894472,0xd71bcdeb55aa110885d6a145c2e170b85c2e170b85c851721d6c80401e908b55a9bcde8040211082e172d05cb4171f4fa40201e8b09e401613c802c6b53c9e,0xd7a0100804020108b4462e0b27d3e82908844221108b446a113c9e5d9bd087a5d21108845ceb900805aad500842c2010880422d112b4452e16e7d3ea2111af,0x64b2586c36430d8ec31630d86c361b0d86c361b0d00802c2158cc640200b02c62b14582c160b10a2c378b1882361a11782e3782b608442210de842c1e90858,0x62b1458c5163158bb162941a6d46a34d8ac562b14582c3e9f5a42c1c0b110882c160642e673390080170b85c2e170b85c2e429d10080172158cc6653292492,0x2c16366583cec8b082401c9048040200de2c2c160a0502c6c90c0a050b8de5837a2110773b8ec5cd3699dc5c853bb158a2e170b85c77170e05c2e17355aac5,0x25c00972c161008042ed0ee5826a0100853a30d865842b71b82c162145880402010050280b0582c166d4582c2c0b0582c20100b1b42814100802a954b259,0x201008040200fc0240db8012e721e0fc023f5e8057a01dd00402970080772015eee081b3db90002401f8040240db00400970025c00974b8012e010025c0001,0x610818420613092ec26f88184206130c00970025c00974b8012e970025c00970025c00972814194ca4b1008040dc25080824132994c7619008050281608040,0x2c1610080d99e4b02c160fc02400025cb1b76e371c4e24b80000000000000007080000004ba5c783c000f0003c1e37c46df1108d7ae061ed5c0c311b7dbec3,0x160b36a2c1616058946ea5880e27132994404a32995b82025186952c1008040201008040dea5080402016378585e954aa592ceecb0e240161c48040200aa58,0x432191088230b9cce6402005c2e170b85c2e170b8b058402010bbc171dd000a17118b02c2c6ed4646170b0b05861b0cb0856e370582c428b10080402005858,0x17221d82e4321b804d432190c86432205c50283b50cec431410c9e282790dbe172190c2e282185c2e4f3a93c9e4f27b82502c1c8e48228140a050e01c37fbe,0x88]) n50_cfg n50_l5 n50_len5 rfl (by decide +kernel)
def n50_d6_1 := [[K,DP,GN,HY,IT,KA,KC],[CY,GN,HY,IT,KA,KC],[DP,FZ,GN,IT,KA,KC],[DP,GC,HY,IT,KA,KC],[BA,DP,HY,IT,KA,KC],[DP,GN,HP,IT,KA,KC],[DP,GN,HU,IT,KA,KC],[DP,GN,HV,IT,KA,KC],[DP,GN,HY,IR,IT,KA,KC],[F,DP,GN,HY,IT,KA,KC],[DP,GN,HY,IS,IT,KA,KC],[E,DP,GN,HY,IT,KA,KC],[DP,EW,GC,HY,IT,KA,KC],[H,DP,GC,HY,IT,JU,KA],[BW,DP,EW,GC,HY,IT,KA],[DP,EW,GC,HY,IT,JU,KH],[BX,DP,EW,GC,HY,IT,JU],[DP,EW,GC,HR,IT,KA],[DP,EW,GC,HU,IT,JU,KA],[DP,EW,GC,HY,IR,JU,KA],[EI,EW,HY,IT,JU,KA],[CX,DP,GC,HY,IT,KC],[BA,CX,DP,HY,IT,KC],[CX,DP,GN,HV,IT,KC],[CX,DP,EW,GC,HY,IT,KC],[CY,GN,HY,IT,JU,KC,KH],[DP,FZ,GN,IT,JU,KC,KH],[DP,GC,HY,IT,JU,KC,KH],[BA,DP,HY,IT,JU,KC,KH],[DP,GN,HP,IT,JU,KC,KH],[DP,GN,HR,IT,JU,KC,KH],[DP,GN,HV,IT,JU,KC,KH],[DP,GN,HV,IT,JU,KH],[DP,GN,HX,IT,JU,KC,KH],[DP,GN,HY,IK,IT,KC,KH],[K,DP,GN,HY,IT,KC,KH],[CY,DP,FZ,GN,IT,JU,KC],[CY,DP,GC,HY,IT,JU,KC],[BA,CY,DP,HY,IT,JU,KC],[CY,DP,GN,HP,IT,JU,KC],[CY,DP,GN,HR,IT,JU,KC],[CY,DP,GN,HV,IT,JU,KC],[CY,DP,GN,HV,IT,JU],[CY,DP,GN,HY,IK,IT,KC],[K,CY,DP,GN,HY,IT,KC],[BH,DP,GN,IT,KC],[BI,DP,GN,IT,JU,KC],[DP,HA,HY,IT,JU,KC],[DP,GC,HV,IT,JU,KC],[DP,GC,HY,IK,KC],[DP,GC,HY,IS,JU,KC],[DP,EI,HY,IT,JU,KC],[BA,DP,HV,IT,JU,KC],[AJ,DP,GN,HV,IT,JU,KC],[DP,GN,HV,IK,IT,KC],[K,DP,GN,HV,IT,JU,KC],[K,DP,GN,HV,IT,KC],[DP,GN,HV,IS,IT,JU,KC],[E,DP,GN,HV,IT,JU,KC],[DP,GN,HY,IT,JJ,KC],[DP,DR,GN,HY,IT,KC],[DP,GN,HY,IT,JK,JU,KC],[DP,EW,HA,HL,HY,IT,JU],[DP,EW,HA,HY,IT,JU,KC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l6_1 : LevelN true n50_T 6 n50_d6_1 :=
  levelStep_fast (nl := 116) (nx := n50_x5) (hintWords 512 56 [0x5e8b058bde68b8de9e379bc5cbd170b05dc4162793c2c160b0582c160285bc317733962edff2b93c8e3f1b8bc40502814861770c5dc240218a05040140a050,0x4f2157a85e38b13c9e160b10a2c3c8b0582c160b3a42c16248aa56e89690058e8200adcf287397abd160b17abde3154a0502a954ac553c9e52492402017a2c,0x172205c592cbb45c86432f45c85e72145dca172190c86170b90c86170b90e2e40200ac2e280b89a2e42af50a2ee40b8a050170b85c2e170b9862c40200ac85,0x40029e02e2682ba680402009a2ee8a00a05917140a0802b140b286177411088170b8b058268b9d82e5e8b90bcf428bb99cb170b85c4d170b85c2e170b85c2e,0x5e889e8f4e9705e897028804020103cde600280f57bd0030f50401e7204a0bd1f8053c010080502010080402010025c0a0178954a09441140a055001600292,0x7c8b1869e40201d4ea16278a09e4f2793c2c282f4e5d4281413c9e392f4aa507c144f27920141008239201048241154a0000025d2e9e1088844234f08d3c23,0x42a14584028163b0723c75caad8401bcde80eb0b01470eaa181401392489a2e5e8b90bd4428b85c2e170b85c2e170b910882c1350c8617135f485281405850,0x40141004d2cf6d185040200a1dc2693fb5d844a20de2e380b91088edf69d82e42f5faa2e170b85c2e170b85c2e44221d9d51722111d9768b90e77400b9866f,0x170b85c88440b85c6f170bbaa88177579670440b8de38444077c7044218d486e421ca077402178ec34f1bc71e0eff1bbc9228140b0721c77788924f200de6f,0x3eaf4fa6f379bcfa92432190086432190c86432190c86432190c86431710c86f1141004d1c14101e1f078d0050782189a38f17850bdf170bb99c0170b85c2e,0x3eaf4fa6f3eaf4de6f5eaf79abdd8af4de80402192486431bd008026a00de6f401be04c540315006f5ea00de6f401bd00804014101dd7ff59febd3eb48a0d2,0x4120100743a2150a804077fafd4e7ed0ee383c1d3ca40201ebce7c2c798f8583d79576bb5eaf4de2c3c9617be4ef154aa55d9960aa552c1e8aa582c249247d,0x391c8e5e839209047239209045840161008240201047240200e48040783d9d8f59c90272f51c9025128944b07d2c798b07d6eb74efe939163d0722c1c8e482,0x4f2f50a58160b058c5628b059d2e08b36a58160b05885161bcdea34a140a082401c904802c7a4a05040200b0583796100805ef44b1ee2c964b1e7f69c8e472,0x43218b058f4160b08040787b4583b937de38279635c584021610c82c160de6f753a97a8042a15008542a150a85428e10b0342b158a8542b0d86582c33d0a9e,0x44a00b1f285961104d4020101e93b9609a4d40200b05840203c5db2c1dc70592c6bd4c8826934a0502c7c49a8643140a0583bfc09a58269349a8040160ee80,0x40140148628141005028161005828201f0592c230fa7d78224b0562c201148026fbd0df340200b058f5160b0804078d128643161005844a009e4f279610058,0x79f51f80481f4006dd24016eed9240a43160a080177b8b0502c163e28040140a080]) n50_cfg n50_l5 n50_len5 rfl (by decide +kernel)
def n50_d6_2 := [[H,DP,HA,HY,IT,JU],[BW,DP,EW,HA,HY,IT,JU],[DP,EW,GX,HA,IT,JU],[DP,EW,HA,HY,IT,JU,KK],[AQ,DP,EW,HA,HY,IT,JU],[DP,EW,HA,HR,IT,JU],[DP,EW,HA,HY,IK,JU],[DP,EW,FX,GC,HY,IK,JU],[DP,EW,GC,HY,JJ,JU],[DP,EW,GC,HY,IK,KC],[AK,BA,DP,EW,JU],[DP,EW,GN,HY,IT,JJ,KC],[DP,EW,GN,HQ,IT,JJ,JU],[DP,DR,EW,GN,HY,IT,KC],[CP,GC,HY,IK,KC],[CP,GC,HY,IS,JU,KC],[CP,EW,GC,HY,IK,KC],[CQ,EB,GC,HY,IT,JU,KC],[CQ,EB,GN,HY,IK,IT,KC],[K,CQ,EB,GN,HY,IT,KC],[EB,HD,HY,IT,JU,KC],[DZ,EB,GC,HY,IK,KC],[DZ,EB,GC,HY,IS,JU,KC],[U,DZ,EB,GC,HY,JU,KC],[DZ,EB,GN,HY,IK,KC,KO],[K,U,DZ,EB,GN,HY,KC],[EB,GC,HW,HY,IT,JU,KC],[EB,GN,HW,HY,IK,IT,KC],[K,EB,GN,HW,HY,IT,KC],[B,EB,GC,HY,IK,KC],[EB,GN,HY,IO,IT,KC],[EB,GC,HY,IK,KC,KM],[U,BF,EB,GC,HY,JU,KC],[BF,EB,GC,HY,IK,KC],[J,EB,GC,HV,IT,JU,KC],[EB,GC,HV,HY,IK,KC],[EB,GC,HV,HY,IS,JU,KC],[D,EB,GC,HY,IK,KC],[V,EB,GC,HY,IK,KC],[V,EB,GC,HY,IK],[EB,GC,GP,HY,JU,KC],[EB,GN,HY,IP,IT,KC],[EB,GK,HY,IK,KC],[EB,GM,HY,IK,KC],[Z,EB,GN,HY,KC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l6_2 : LevelN true n50_T 6 n50_d6_2 :=
  levelStep_fast (nl := 116) (nx := n50_x5) (hintZip n50_h 823 (hintWords 32 102 [0x290dc210843ff84210ffe108421087e7f87ffffcfef87fffffe1fa4210fc3f48421087ff0ffe90842908421ffffffffffffffffffffffffffffffffffffffff,0x1294a5284a7e94a529fe31fffeb5b5bfffe31fc6318b56b6c7f9caffffffcffffffff7929c63f8fffffff39cca73f4fce7ffd29ff93ffffffffffffffe94ffff,0x3fcfffffffebfff398c631fe739cfffffffffffe3f8ff29ca7e9cfe39cfd39ffd4334fff34cd3ffd7f5857fdef7bfff7bfffffffa53f4a5294a53f4a7e94fd29,0x3f423bffffc9ffff9c27ffcffe863539ce7ffca523ce47f8c7c84ffffff90c6ffffffffffffc9fffffffffffa7f9ce7ffffff9cfe318c7ffffe39ca729ffd29f,0x3ffa909121235c62a637e94f909ff98df310c4c18d5354c4318c4ffea4a18df37ff527fff318a631be6f98d0f9b9f31a86373e637f86f9b0621be6e1bfffffff,0x848ff9fe479c8f318c63042109f27c9ca5386c1b06354d8c18dfc1b0621aa6f9a86c7ff8c18d8c63188e31131ab5ae2a4a9318fe3f4fd3f837c95a98862109f,0x3918c63ca7298e11ce27fe6314c6318df3556bfbbfffbbff73bfff9bff8c6318c631210848c631e7f9fc70842123f8e318c1084f909cfff98c6311c622421091,0x3ff27c94fffffa7e9ff93ff27fff18c63193ff20e941fc84ffff5f909fffffff93fff93e4a7ffff909ffd3f4afc9ff93f18e0a5c46318b8a573a2e8b88e250a5,0x7ffffffff]) (hintWords 1024 51 [0xbd2603f101f93a03f7dcbd6e8997e1f72edf6375e4375b91f0bd1547c1f0bb2eca3374c72544010092375b8250401004024c402489215440100401004010040,0xea458f07f8822088220882209fb7d4a37f5fa28c8220882209fc7a9fb2048120481285fa364d9261f81f07c7987c7d47c1f07c2807b1ecd9364bb2ecbb2f4bb,0x12448c5916523290964912349123164591bc59165ff4912416523165234912348d2448d234892248521249fc7cdfb248563a8ea3a8ea089170891745916088ea,0x12181c8949e071560681859545500c20380a051645969859801a5164598045981040102038094e1660153859010781548c4860022527800554c4591652449124,0x4010301dc041dc77180600d8361806018060578368360c7a60b7a1a1829a5554591645916459010048255057059164595395755e0816489165a7822071648c,0x157541505415755e061dd6b1dc77541505b15755d50540365b55755d6e5b95055d57541505416e5415055d571656e5b8595b459541500d95755e0d0100401004,0x5ad5755c7754157])) n50_cfg n50_l5 n50_len5 rfl (by decide +kernel)
def n50_d6 : List (List Nat) := (n50_d6_0 ++ (n50_d6_1 ++ n50_d6_2))
theorem n50_l6 : LevelN true n50_T 6 n50_d6 := (LevelN_append n50_l6_0 (LevelN_append n50_l6_1 n50_l6_2))
def n50_x6 := toC16 n50_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len6 : 173 = n50_d6.length := by decide +kernel
def n50_d7_0 := [[EB,EH,EW,HY,IT,JU],[CL,EB,HY,IT,JU,KC],[EB,GN,HY,JL,JU,KC],[CW,EB,EW,GC,HY,JU],[CJ,CW,EB,EW,HY,JU],[CW,EB,GN,HY,JU,KC],[EB,GN,HY,IT,JU,KA,KC],[EB,GN,HY,IT,KA,KC],[EB,EW,GC,HY,IT,JU,KA],[EB,EW,GN,HY,IR,IT,JU,KA],[CX,EB,GN,HY,IT,KC],[EB,GN,HY,IT,JU,KC,KH],[CY,EB,GN,HY,IT,JU,KC],[DP,EB,GC,HY,IT,JU,KC],[DP,EB,GN,HP,IT,JU,KC],[DP,EB,GN,HV,IT,JU,KC],[DP,EB,GN,HY,IK,IT,KC],[K,DP,EB,GN,HY,IT,JU,KC],[K,DP,EB,GN,HY,IT,KC],[DP,EB,GN,HY,IS,IT,JU,KC],[EB,EW,HA,HY,IT,JU],[DP,EB,EW,GC,HR,IT,JU],[DP,EB,EW,GC,HY,IK,JU],[EB,EW,GN,HY,IT,JJ,JU],[DP,HB,HY,IT,JU,KC],[DP,EW,GY,HY,IT,JU],[DP,EW,HB,HP,IT,JU],[DP,EW,HB,HR,IT,JU],[DP,EW,HB,HY,IK,IT,JU],[K,DP,EW,HB,HY,IT,JU],[DP,EH,EW,HY,IT,JU],[CL,DP,HY,IT,JU,KC],[CL,DP,EW,HP,IT,JU],[CL,DP,EW,HR,IT,JU],[DP,GN,HY,JL,JU,KC],[DP,EW,FZ,GN,JL,JU],[DP,EW,GN,HR,JL,JU],[DP,EW,GN,HY,IT,JU,JZ],[CW,DP,GN,HY,IT,JU,KC],[CW,DP,EW,GC,HY,JU],[BA,CW,DP,EW,HY,JU],[CW,DP,EW,GN,HP,JU],[CJ,CW,DP,EW,HY,JU],[AP,CW,DP,EW,HY,JU],[CW,DP,EW,GN,HY,JU,JZ],[CW,DP,DS,EW,GN,HY,JU],[CW,DP,GN,HY,JU,KC],[CW,DP,EW,FZ,GN,JU],[CW,DP,EW,GN,HR,JU],[DP,GN,HY,IT,JU,KA,KC],[DP,GN,HY,IT,KA,KC],[DP,EW,FZ,GN,IT,JU,KA],[DP,EW,GC,HY,IT,JU,KA],[BA,DP,EW,HY,IT,JU,KA],[DP,EW,GN,HP,IT,JU,KA],[DP,EW,GN,HR,IT,JU,KA],[DP,EW,GN,HR,IT,KA],[DP,EW,GN,HU,IT,JU,KA],[K,DP,EW,GN,HY,IT,JU,KA],[DP,EW,GN,HY,IR,IT,JU,KA],[F,DP,EW,GN,HY,IT,JU,KA],[CX,DP,GN,HY,IT,KC],[CX,DP,EW,GC,HY,IT,JU],[BA,CX,DP,EW,HY,IT,JU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l7_0 : LevelN true n50_T 7 n50_d7_0 :=
  levelStep_fast (nl := 173) (nx := n50_x6) (hintZip n50_h 3873 (hintWords 32 102 [0x15f57d44ffc9f7a9ff57c9f27c9f26c8426c9f27c9f5137f21c0707ffff80e707ffadff4039c1fd7f40000000000000000003e7f9ce739fff3ffc7f9fe701c07,0xe701cea18cc6318c319863f98cf18c6318cc618fe637c7f1fc7f3187ffffffa18caa0e831d0c61d3f4553eaa2a9fd6b5f27c9f213e427dff7fdff793ff27d5f,0xe038007380e700401084210002000407080270001f0fc20080210843ffff7ff87ff084000a0e83fc270e4e101c013a0e83c4e03c40701c27000003802701c00,0x3effbfeffbfe4f93e4f93e4f93eafabeafabef53fea27fe4d9364f909b211e4f909b21364fa89bf93e1f87fffefff0ffe1f9fe7f84e1c9fe7f9f6701c00380e1,0xa577ddf77fee5b9fff94bf52fe52fd5f57d5f7a9ff57dce517ff294a5298a5240a5814a5114b02be05814a57fca5738a573be5294452acaa597e5295505a94a,0x4210842114a7ffff939d1f380e0f839c6c43747c2d0b43f0fc2e71b46d7fffffdb13a33f3b4ed3fffa294bf2fca5ffc85293ff594bf7c2052fdeb7adee295ce,0x3e5f94dff98a6fffff87dfffffefffffff9bf4ffd7f57ffffabff18c635bd6f18c6394a5294a521ca5294beafa86318e0f53d6a94a5250844108421084210842,0x3ffffdbffb6ad6d7ffa6314afff5f98df1c7ffffff1d93e619be4a5364ffffff931852bff7bffffabeafffff5285a2a8a217c86311fffd09ff916afd3fffffea,0x1f47be8ffbfef7ffff7bcbf2bdefa7e0f7bdef7fff6b7df39adffffdff7fded7fdb66b6d0b51efa5adffd9ef798cfa18637bdef7ffffff3ffe7fff6b7fffffff,0x65ffff0fc17fb5a73ffffffdad0fc3f66b6d38427085170a5bffb7cc6f909f30cdf2085087e1f1528427fffffc905fffffadf39fdffffdff7fdff7fdff7fdf0,0x86218c427fffafed6ffed6fffffb35b6ffe8b5d2dffdbe52fc84f9866f9294213eefbbe45ad4a841ad6d9b6193e51fc65835adffdb0114a220c8e6b5bf6a865,0x2108501084210fcff3ffff0fc3ff9cff0fc3f083de3fce0087e10fc3ffffffffce7f87ff087ff0fcff3e4e73e4ff09c3f3e4270fcff3fcff5416fffd5f57c7f,0x2fe4a79cff3fce7f9cfff9cff388c7109ff13cff3f1e72318f39fe7e284001ffffff07fffff31ffb4290f4210b5a10fc2d0b42d0a0210842108421f87e1085a1,0x3ffffffffffeafabfd57ffdffd5ffabff7ffff394a2840ff2a3e704e731044880529f87e1ffffffa53087e1ff97e5ffe73988e2bace94c21ffad2939ffffff9f,0x1273a4390e437ba42908521fffffffd273a437b843fc87e7f9f273fce7ffc3909fe13fcff3a94afffffeffffff7ff7ffefefdffef7ff7ffeffffffff7fdfffff,0x18c0b3e1e842c087ac0fc3f09d274f7e1ffc37ba6e1b852939d210fc21f87fffffff49ce90ffe10dee161d87f9cec39fe13b0274a43f3fcff3a4f94e6e1bfc29,0x3e94dff70dfff0a7f94fee1b853fef7fdfffff57d5ffffffffcff3ffe94ffbdfdeffff43df87e1b87b70dfe10f421e87fdef7bffffff0f7bde8437b87bf0b3a1,0xe9ffffffa7e9cf93ffa7ff4fd3f4f8fe3f8e7f1cfff7be7f9ee93fbe7e9cffef5294a53ffffffffffffa5273ffec0fef7bfc21bdc2afffe7ffce7ff4e73ffff,0x121fa42a52bf5fd7f5afebfffdfffbfff7ffefffdfffbfeafabff57feafd55ffabff7febfafebfffff5ffebffffff7ffff3a4e9cffffffd2939d29fffffffd27,0x2cf85810b021f87e1f87e1ffc3ff842908521f87e1ef42749d3f485290a529fffffffd273a4294858761d273b0e7484ec09fe7f9d214852939d210a42148521,0x3ed6fdbffbfff7b5affb5bffb5bf7fffffb7ff6ffed6fffffffff7fd5f57daaffdbffffff7ffeaffd5ffffff67d3f0fd21ffffffff3fffc2cfb18167c2c6058c,0x2d635010b0216042c087e1f87fffffff0fbe1ffc3ff85bf0ffe1ffc3ff87ff0ffffffffffffff0ffdf087ff0f83e0a529f843e085010f821f87e15294dfb7ed,0xe739fe7b9ee73b0e16b4e7b9ee73e4e139d29f9cffffce739ce739fe739fed6fdadfb5a16b43f0fc2df87ed087e10fc3f6b5adfb5ad685ad6b421ffc2df858d,0xf7f2727c84e93a7f93a95fafebfad6dfafed5fb5bfb7dfffd9ffafebffd6b6b7fed57dbf57ff5fffffaceb5b7d73b294f5fedf83ed5ffebffd6ad69d2739cea,0x1293a4e9f64fe4f93efa7df4fd3e4f8fe4ffdef1f3e49fc7f273f0ffe1c87210a421487fffffff0ffe10ff21f9fe7ffc390e4ffcfc27f9fe7c1d27c24e949d21,0x1210a43fffffff8529085290b0ec3a4293fd2c09d213fc27f9fe73a4e93a52949d213a527484e93a5893e7fffffffffffffffffff8fe3ffdef9fe73a4e93a527,0xfe4f93efa7df4fd3e4ffdef67c9cfc3ff87fffffff0ffe1f9fe7ffc3f3fcff3a4f949d293a42749d3fc9f21c842908521cfc39c87ffc87de4fd214a4290a421,0x3f93e4e739ce74fcff39d870e7fe3fce7c9c294fce757fe739ce73fce739ce73fce739ce73e7fffffffffffffffffff8fe3ffdef9fe73a4e93a5274a4e93a7d9,0x3ffffffffbfeafabff57feaffdfffabff57ebfafeb5fd7effffff7d7ffffebffffff4a7ff49d8139fff39f2139fdf39d4a39fff39ce7f9ce739ce7f9ce739ce7,0x3f9ffdad6a521f243f485290a521fffffffd214f9210a521f07c14843e085210f821f87e14a5290a529484294a5214a529fa52a52bff7ffefffdfffbff5fd7f5,0x1ebfcdebffebfaffff5ffebffff39ae6b54d5ffc21fffd9ff87e10a421487fffffff0b3ec6043ff859f0b1816042c085810b021f87e1fe7ff0a58c4843ffffe1,0x3fffffffafff5ffd6f5fdff5bd7f7fd6f5fdffffffffffffffffffffebffdfffabff52d6bffd5ffabff7ffeaffd4a57fea5294dab6abffd6bfce737ffff7fe6b,0x2e1bffe1687ed0ffff0fc3ef7fffffffffffff6b5a769ffffffff087e9fa6e9f86feb87fef7efdb86e960673fb3ccfffffffffffffddef43d0fbdef7bca52bff,0x1819cd6cb86e1fffecfffffffffffb5ad3b4ec6318c61ce749d37edd17ffffdfffbfffffffffffffffdef4fd3fbdff7d3f4ffdef7bdff78e7ffce93e7e9c61ad,0x3ec6043de86739b181634210842c085810fc3f0842d6b5b36b67ffce736cee1b8661e87adecfffffe7f9fff3fce739ce73986616367364d9d39ce93a5ad68589,0x1bffcd9ffb5336b7ed49ced6b5a10a3e8fce73985930fd9d0f43fffd9fffffffffff9ce730cc2c64e6c637edffd8c685a1e87a1ff43df8421087fffffed6fc2c,0x3e16fc3ffb5bffb7ff6b7edfad6f5fdeb5b5bf7f7fdfffadefffd5afbf7fd5f57fedfb55083fffeffaa529556cdab9be735ce7d9f67f5afe96ffff39d8d6a7e7,0x7ffdff5adef7fdff4fd3f9bff1ce939d3fbdff7423ffff7bfff7beeb7bdef7df4fd3fffc2df85adef71f6b7edfb4ed3fdbfe7fe73a707f9f09f85b7fdd01]) (hintWords 512 56 [0x1d8b06030180c0602c180b06039168c06030180c06432198c86030188c46231180c05e2d160b0582c160b05a2c1108c4423120904823110844222108844221,0x188c4a42d160080404cd0c48c46239189048241209048188c46231248b49048239185a311f8fc48242009080401f908843d201007e3f120908024201007e3d,0x10080402d18080802010100802010080402010b4046e168c4623dd1674c9a22e98cc7a1d066f359f2f17cbc2d2b678b59d29670b85b2b66ca853188b4622d,0x160b0b2593c154f0552a9e0f07e3c9e348552a957379a2a954aa793ce9cf079d3694e7a4169c05a70388b45a6f01010082d011c0de0201008040201008de02,0x422134a892ca275a8a2c920904844a2111acd59650ba8428c46231188c462311880b4602ce0090e873ba14b285188c46284421008077d516752593f6a0b259,0x201007e4031a4120912f17920902cea862312ce7890772ceb0b2592ca30b28c2c9650884d3230b28c2c921185946a30b2312c9dd1659d5964b3a92c9651289,0x10f4c8a2512090482410f753b44120904821ea8141b3500f47bb11ea853ea0d927d04824110884991eec47a3f1f8f47e3d3198cbc3d36ec35e40d3eb8803d,0x3d6e5626f37ee0de6f589bcdfb7379acde6b379bcd66f599bf6c6b37ac8de6f359bc5a2d168b45a2d168b45ab1169d05a2c1eaa008041e8f7663d1eeb76a02,0x5aad54aa55aaf56ab5532ed76885aaed108852a954aa552a994c87dba990ea552a954a8743a657abd359036c6b20100bc5e2f0f47a5e20100f5bd3d6f377ba,0x6130984c21130d86c252a9580c0ddee980a556af87aa552a954aa5582954aad52a954ab55aad54ab552a954bb95fa9532a552ac14ab052a9550a5542f96eb5,0xe08bc64325e8bc64325e8b45a2d190b45a2d168b45e2d160b0582c196fc582c3a0b19a32162f45a741608846221108d7bc061eff7cc311b0c44c36130984c2,0x168b4722d168b05a2c673198cce14b398cc66729910bd533398cc6442219cc6442219cd0113418cbd443417aa65321d7aa643a1d0ea567b3c64bd190bc6432,0x4c26184c2612994cd5e1299aac26ab09aac26ab55aad561355b0773b9dcee391d8ef863b6b8ecee2c6b0b1acd6161dc58773b8b0723b167085a2d168b45a77,0x167145a2d3b8b4b25916f111c8e5e9bcde6b379bce8466d2497abd1eb4da6d369b65b2d961309a6d36cb65a6884430984c26126184986126130c24c26184c2,0x43b7c46df1108d7ae061f19c0c311b7dbec31130d86df6fb0f963f1faf57bca207179240200fc805e2f0f47bc82f100805e3b9dc8cbd2371c9246232f78c2c,0x1e919be236f88846bd7030fa0e06188dbedf6188986c36fb7d87cb1f8fd7abde79039dcd201007e5e2f0f47a4020730bc40e41797aa65321d7aa6438694a87,0x160b05846161248c2c5e8b45a2d230b45a49168b4582d1674ba2465e919ce46232f7a02c167385a7716b99cc46230a5bedf72b948e46e60a5bebd6faf57abd,0x758b3add55ef505a2d168b45a2973399b8e6532217aa673221b8dc7322110e65eb9844dc6e2f510a6442f54ca66f2f54cde6f36184492311ba649231197a2c,0x2d78cb5e229785dfe02977c58eb163ac58ee163bbbc2c2b0b3baeb1614859dced8b45a2d168b45a2d290b45a2c168b05a2ded15bb26f3b760a5d75e9bcde2c,0x7a08984c22f7b83464f69b7d9eb2faf5d0e8792f7d492f4a4bd1e7eef57cc5e2f17cbc5e2f30984bd5eaf57aa64929924a6537717aa6530b45a2d2b794ade4,0x53783b0a65eaf45222f5a9910a6442991088442205229532214c8853223aea6112f444a643a990ea65377d7aa61108846231108dea227a30de8c37a3d3bdd6,0xf9179f05e2f2090482412f534927dbed245e5eaf7e2bd5eaf7e1ef5eaf45a2d168b45a2d160b45a641eaf7c6641eaf7dbe2ed0f47abd117b044a64429910a6,0xea11babe0fc7c88dd4ea7f30dfafc613090482412097bef])) n50_cfg n50_l6 n50_len6 rfl (by decide +kernel)
def n50_d7_1 := [[CX,DP,EW,GN,HR,IT],[DP,GN,HY,IT,JU,KC,KH],[CY,DP,GN,HY,IT,JU,KC],[DP,FZ,GN,IT,JU,KC],[DP,GC,HY,IT,JU,KC],[BA,DP,HY,IT,JU,KC],[DP,GN,HP,IT,JU,KC],[DP,GN,HR,IT,JU,KC],[DP,GN,HV,IT,JU,KC],[DP,GN,HY,IK,IT,KC],[K,DP,GN,HY,IT,JU,KC],[K,DP,GN,HY,IT,KC],[DP,GN,HY,IS,IT,JU,KC],[BG,DP,EW,GN,IT,JU],[BH,DP,EW,GN,IT,JU],[DP,EW,HA,HY,IT,JU],[DP,EW,GC,HR,IT,JU],[DP,EW,GC,HY,IK,JU],[DP,EI,EW,HY,IT,JU],[BA,DP,EW,HR,IT,JU],[DP,EW,GN,HO,IT,JU],[DP,GN,HR,IE,IT,JU],[AK,DP,EW,GN,IT,JU],[DP,EW,GN,HY,IT,JJ,JU],[DP,DR,EW,GN,HY,IT,JU],[DP,EW,GN,HS,IT,JU],[CP,GC,HY,IT,JU,KC],[CP,GN,HY,IK,IT,KC],[K,CP,GN,HY,IT,JU,KC],[K,CP,GN,HY,IT,KC],[CP,GN,HY,IS,IT,JU,KC],[CP,EW,GC,HY,IK,JU],[R,CP,EW,GN,IT,JU],[CS,EB,GN,HY,IT,JU,KC],[CV,EB,GN,HY,IT,JU,KC],[EB,GH,HY,IT,JU,KC],[EB,GN,HY,IT,JV,KC],[EB,GN,HY,IT,JE,KC],[EB,GN,HY,IT,JU,KC,KD],[EB,GN,HY,IT,JF,JU,KC],[EB,EK,EW,HY,IT,JU],[CI,EB,HY,IT,JU,KC],[CR,EB,EW,GC,HY,IT,JU],[EB,EW,HC,HY,IT,JU],[EB,EW,GC,HT,HY,IT,JU],[EB,EW,GC,HY,IQ,JU],[G,EB,GC,HY,IT,JU,KC],[G,K,EB,GN,HY,IT,KC],[CH,EB,HY,IT,JU,KC],[CQ,EB,GN,HY,IT,JU,KC],[DZ,EB,GC,HY,IT,JU,KC],[DZ,EB,GN,HY,IK,IT,KC],[DZ,EB,GN,HY,IT,JU,KC,KN],[K,DZ,EB,GN,HY,IT,JU,KC],[K,DZ,EB,GN,HY,IT,KC],[DZ,EB,GN,HY,IS,IT,JU,KC],[DZ,EB,GN,HY,IT,JU,KC,KO],[U,DZ,EB,GN,HY,IT,JU,KC],[EB,GN,HW,HY,IT,JU,KC],[B,EB,GC,HY,IT,JU,KC],[B,EB,GN,HY,IK,IT,KC],[B,K,EB,GN,HY,IT,KC],[EB,GN,HY,IT,KC,KI],[BH,EB,GN,HY,IT,KC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l7_1 : LevelN true n50_T 7 n50_d7_1 :=
  levelStep_fast (nl := 173) (nx := n50_x6) (hintZip n50_h 3706 (hintWords 32 102 [0x3efffffffd7f5ffffffffeaffd5ffffffffff30cc3de87ad084210b5ad686739cc21ef42c685ad086619842c087a10fc3f0ce73986739cc219cc339ce739b273,0x3ffffffffffffffe1ffffff52bfffbfff7fffffffffffd5f57fffffffffffff52a6a52beb9fead6d5ebffff07febffd7ff5294a5294dfb7fffafff7ffff7fdff,0x2bf6fff5aff18fd7fffffedfffedfd5bf6d7ffffebfffebfffff6fdbf6b7ed6ffedffdbffb7ff6fdad6fdbffb7ff6fcfffb7ff3b7ed6b7ecb5dbffffffdffffd,0x3bffffffff7ffff7bffb7ffffffffffbffffbfab7edffffffffffeffbfffebfffffffffffffffffffedab7f5c36ad6ff156ff1fc7fed6e30d6ff0d6febfafead,0x1ad9ce7f9cffdef7bdfffedb36cdb59b6b7ff6ffed36dbf3b2d76fdbf6fdbf6fdad6fdadfb5bf6fbfeffb5fffb7ff6fdbf87dbf7ffffffffffffedab6bdab5b5,0x3fffffff7fffffbfff7ffeffadfffbfff7ffef83dff7bfff7ffeffce6d6b5b36ce739fff39ce736ce739cfbdef6739cfbdef5bd9f6739cfeffbe739fe73fb5ad,0x16b5afebb59adb5a735ae73fdbf6adab6b7eb5b4ed69fed6fdadfffff5fb7edfae6bfae70842bffffffffffffffebfffff5ad6b9adff9bfff7ffeffffff5ffeb,0x3ff6d9aab2d766b6cd6dad6b59b5ffdbffb5b59b5ab9d97f6cdab5b66db5bf6fd9adb59bffb6adfc2bf6fdaa6b6736b5bf6fdaf6fff56d5aa6d6df6dbeb5d576,0x2cd6cd4ab7d73b7ff5fb5b6b2edf7fff67d6bfad7f5fd6d6ffebfaabeaffebffb6cdadaabaaff5b59adb5bf6fdab6b5ab6fdadfb5bffffebf6fdbfffff5fffff,0x2739fe734a53f4a5294dd294a5294fd294fffffffe94a7e94a529ba53ffffe94a7e94a529ba53fffff34a5334a5294a5294a5294a5294a5284a7ff6ffedad6df,0x3e7fe7e73fcf93ffe1ce43f3fcf39ce739a6739ce774a52d4ce739fe7f9cd3ffa7e9fdfe99ce73fa7edfa7e9bdee9fffff9ce699ce739fd339ce739ce739ce73,0x1ad6fdad6b42d6b5a10ffe16fc3f687ed0b5a14043f087e10fc21f87e1f9f27fe7ff0ffe1ffce7f87e1f86fef1fe7c843f087e1ffffffff273fc3ff843ff87e7,0x3fffff18fff1f4e71fbfd394ff094e129c7f18fe3f8fff18c63f8c6309ce53fc63f8fe3f8ff39cca73fca7fffffff6b7ff6b7e9685a90fc2d0f7bd0a421487ed,0x3bdffeffeffb7edfbdbffb73e4f9fdff7ffff739fffffffffff273fff7bfffeffb3ef9fc7f7fffbfefeffbfff78fff1ff9f1cfe3f8fff7be7f9ef7be31ffff18,0x2739a529486739cc214a4330cc29485a90cc2160429087e10b02c0ffbdfdefffa7bdff7a9fffbdef7ed6b5bfef7bdff7fdff7ff6b5ad6a3fdff7fffffffbf7ed,0x2739ce739ce6d6b5b39cdb30ce61fce730cc3de87ad0f43d087a10cc33985930b1a16b42c0b033085810b021e84339ce739cd339cc330a5214a421484330ce73,0x3fffff3f9ce73ca73f4c210ca73f4ce694ce734a67f4a5294a5299b5ad6cd294a5294a66d6cd294b5294a53f4a7ecfb2734a6739ce694a5294a5294a52942533,0x21605816b5ad4a5ad4a5adfb7f369cf369d476a5016a6f768437b87ff6fdadca72d4fff9fa5273aa6b59f2957ce99ce73986ecf8529b86e1ce7f9ca52b5fd7f,0x3fffffffffff5c63ffa7e9fa7294a529fffff4fd1a96a66d0b6614a42d987e1f85a90a5a10a421485ad6b5ad4b5a90b5a10ffe1685a16242d685010b0216042c,0x290fd29fffe9ffc21f87d6b5aff4a7ff08421fffffffffffffffffffffffffffc290a7e94ffe90fae10fd3fffffffa7e9fff29ffd3fcfff1fc7ff8c7f14a7fff,0x3ff5d575fd29ffffffffffffffffffff4fd3f4a7ebfffe9ffffffa7ff087ffffffffffe9ffffffffff4a43fffad7ffffffffff4851b0ffe9fa53fffffeffffff,0x3ffe7efffffffc7f1fe7f9cff3fcfff9ce73f8c631ffffff473ff473f8e73e8e7f88e23ffa7ff4ffffffd29ffffff87fffffdff7fffffffffffff4fd3fffd3f4,0x45288863108427fe4a7e94a1a9ffffff0fc3ff87ff0fe10843fffffe1ffc3f0b03f0fc210842c0b03f0b03f0fc210842c0b021505810a11fff39fff39ce7f9f,0x63190c627cc620c832488630c9f27c94319541d0643189fa2a9f5115422be421094a5294f90822944437c8fa7e84ffc94a7ccaf908ff9094a5294a7df4ffff4,0x42a18d4851545aa92a7f4529465314a6310a510fe52bc6528c6630dc52b9c52b86e3187f77ddfa14aaa14a3a18d4fd154faa8e77f5ad18c6318843109f319e3,0xc6f98cff9be4318caa1be4fffff57cbf29bff31be537fff7ffffffcd4ffd5f57fea108c6318c411842598cf10842198c3918df1084297cc61fe5f97e8632842,0x92208421488420c92248922488701fff94be039c1f96a52f80e707f5fd7c00f80000000000000f9fe739ce7ffcfff1fe7f9c0701cc3318da298a2118c6318df,0x3e1387e709c27f9fe78c62139e410846308c27f84f10dc2039c27384210e8c609d01084e1d085f27c822084212deb78842113ff2415050842113ff241ea7ad52,0x2709d0741f9c0f22140407384e7f04210879c368c1f8427f84e8084e109e2719e318846119ce188461048e7004210862318c7119ce30ff010ffe189fe739ce7,0x63dc47c88dcee7e34a479fe18daa5384e186619398e7c9fe123189c0788061e04073840100400380e1084211f3fce0c073803ff84200050741ce739f8138727,0x84f909f7fdff7fde4ffc9f57d5f57d44ffc9f7a9ff57c9f27c9f26c8426c9f27c8a27c852b8652c3e5288a52d0a5294a4214a629605815c571445294a3294bf,0x3ff218dfffffcfff9ffffffa18d4fffffffe948ebf1218c4fe31fd93fffffe43194afffefffdff7fdeafbd50ffe82294443188a513ff22bf47d3efd6b5f27c9f,0x3fffd0a5a7ff4a10c627d6bf909f77ddf214aa542032d0b0294452888e19685fc3fff94aafbbfffc3f0ffffffd0c6a4210fd28427cc337c828405f5afe427fff,0xdff9be63186631be6c1886f9be652bffffca5fffef114a2218c4ffffff93e4fbdeafbd5f7d1547abffd9bff82bff5408681bfffffffffd50f98c4310c6213ff,0x8e710a5318b4297ff294c52948629466297e5595c5717e5214a5194a5ffcd0294c6f9be6a18d0f98c6318df81be659886f9a0637cc631bfc37cdff9a8637fe6,0x3e4fffffffff0f93ff2684220842108421084210842108422e8a5f97e429484f94a4f94bff94bf27fe4714ae714aefb88ed91c4713e52ffe52bc9ff93fffffff,0x3e4f93ffffc9ff93fb27fe4f9084193e4f93effbc9f]) (hintWords 1024 51 [0x710b42d0b42d0b46f1c46f1c06f1bc2d7cc8e239fd7f06e1bc6f1d9fb1b9fa7e46e7e06e7dc6f1bdf67d46e7d1f30b5f30b42d0b42d0b42d1b82d0b42d22088,0x6f1bcbd2f5fe0b1f40b0bd0b1dc2f4bd1f4d2708d21f4bd1f46f1ac6f1f47d1bc6b1bc7d81a051c60480c7180871806007fc717f82d7cc2d0b5db7502d0b42d,0x7e1f8bd1d0742f5041d1032f5ff155f5155ef155dd755c51dc7e1e07e1d0798247424892248c5314c53146f2f46b1bc6f2f4bd1bcbd2f6081bc6f2f6071bc6f,0x6f3e86f41c6f1bcbd216000b1f60b1f00b1de759c61dc2c41d062146b1bc6b1bc6f1bd031d06b1bc6f4106f1bc2c1ac6f8342c1bc9a4149a1de0c82c7e1fa0a,0x10a1aa027e1d72f4762f4a6428a61dcbd2f4bd2f48421084210bd2f4bd2f6017dcbd77cbd2f47d1dc7d1f4771f4bd1f4b46dcb41f4fe424fe41c6f2146f83885,0xb41f4a6298a61de141de1384a111de101d4bd83c772f4851d0851d0742160e214772160a1d0bd214852f60480dfa7e5f1785d974dc770c771d9c1215b8214a6,0x206231fd2307d1dc7d164591647d2d1bb2d07d2387d8587d28e1121084231da3e1ba2386f1bc6f1bc7722e102108482c8421205225fc2247d1dc7d8547d2d1b9,0x10f2989205066308c128ca3248bd28c92308bd438bd438c22490e2989228d0d2388e2388e2388e84c6f1bcbd8306f1bcbd7907785d0c165bc1de122108421084,0x6d2f61f374dd266202443f0fe1f2443f2661e8745e2461c86e1a1020986440100400fc408605e179c81785e2445e1004081d10248c22f492248bd308c22f492,0xc2308c230dee72c2230cc32088220882208822088220882208822088282e2320882208812048188881880a32822128082208822088220882208dd2f4817acbd,0xa53a8ea3aa243a8ea3a8ea3a8ea3a8223a8223a8223a8223402234116458c2458c24582244c230882344c2208c6b1acc38346b30cc308cc3308c2308c2308c2,0xf81647816478164f8165203e1041e059164781e0f81f8781f859164a5294a52961689c92470923e03d2b4a889a22856254709246c92190a82a224294a6298a6,0x1234a45948d2348d2749d2848d2848c5948c5948d238a0591652349d2348d274a1234a1234852149d27484b848526415261dc598a459164f88a0593e07e1f8f8,0xb84852a3e1231652348cf848cf848d2348d2348d213e1214acf83e05949d2748cf83e12848d2848cf83e0f83e12a1652749cf81bc6f3e06f1bc593e05948c77,0x1271645948d2a49d234a92a1bc6f164598a4591646f1646f164ec3b12c1647748c5948d2348d2848d2848c5948d2348c5948d2848d2848c59165214845916521,0x1344c0be2f9274c13449d304d1244912449124491300f524491300f530491304c1248a22a49124491300f43d4c12248922489304c0aa4b52a4a859165234a923,0x590b4300c0300c0300c0ec0c0300c0590b4303b02c0b02c1dc2d1802d0086f01004008603b02d3b002008040110c49d304d12749cbe089304c03d49d274c134,0x5e51946178300c0300c0300c140501405014008cfa501405013f0893f4fd3f4fc021bc04010021642d0080200802008020086f0080201002008040100200802,0x22b0c4310b402008040110c008300c0300c0ec3b14d3b0300c14d5354d534300c0780b42c0b02c0b02c0b02c230401545515479100400fcf817840100635186d,0x78548301663253c59164598bc5916489164898b089164481204822440102318c0598bc591e0780b02c154781e0551e4781e22b154791e62e1e0798b62c3b085,0x126499568d078156368d4020086f008020080221634010040c42d432338c430554780b1538c82c1e1520c004166301223316459164592322d230591208c1642c,0x301bc6f1bc6f1be071bc6f1bc6f04c6f0c06f1bc6f1bc6f1bc6f1bc6f0c4300c06f1bc6f1bc6f1bc59232361655755e37164898e235120408dc78010041e055,0x300c06f1bc6f1bc6f1bc6f1bc6f1bc6f1bc310c430])) n50_cfg n50_l6 n50_len6 rfl (by decide +kernel)
def n50_d7_2 := [[EB,GN,HY,IT,JU,KC,KL],[BI,EB,GN,HY,IT,JU,KC],[BF,EB,GN,HY,IT,JU,KC],[EB,GC,GN,HY,IK,KC],[U,EB,GC,GN,HY,JU,KC],[EB,GC,HY,IT,JU,KC,KM],[BF,EB,GC,HY,IT,JU,KC],[J,EB,GC,HY,IT,JU,KC],[EB,GC,HV,HY,IT,JU,KC],[D,EB,GC,HY,IT,JU,KC],[EB,GC,HY,IK,IT,KC],[EB,GC,HY,IK,JU,KC],[EB,GC,HY,IK,KC],[K,EB,GC,HY,IT,KC],[T,EB,GC,HY,JU,KC],[EB,GC,HY,IS,JU,KC],[U,EB,GC,HY,JU,KC],[EB,GN,HY,IT,JW,KC],[EB,GN,HY,IT,IY,KC],[EB,GN,HY,IT,JU,KC,KE],[EB,GN,HY,IT,IZ,JU,KC],[N,EB,GN,HY,IK,KC],[J,BA,EB,HY,IT,JU,KC],[BA,EB,HV,HY,IT,JU,KC],[D,BA,EB,HY,IT,JU,KC],[BA,EB,HY,IK,IT,KC],[K,BA,EB,HY,IT,KC],[EB,GG,HY,IT,JU,KC],[EB,GN,HY,IT,JX,KC],[EB,GN,HY,IT,IU,KC],[EB,GN,HY,IT,JU,KC,KF],[EB,GN,HY,IT,IV,JU,KC],[J,EB,GN,HV,IT,JU,KC],[J,K,EB,GN,HY,IT,KC],[D,EB,GN,HV,IT,JU,KC],[AJ,EB,GN,HV,HY,IT,JU,KC],[EB,GN,HV,HY,IK,IT,KC],[K,EB,GN,HV,HY,IT,JU,KC],[K,EB,GN,HV,HY,IT,KC],[EB,GN,HV,HY,IS,IT,JU,KC],[D,EB,GN,HY,IK,IT,KC],[D,K,EB,GN,HY,IT,KC],[EB,GN,HY,IK,KC,KN],[V,EB,GN,HY,IK,IT,KC],[V,EB,GN,HY,IK,IT],[EB,GN,HY,IK,KC,KO],[EB,GK,HY,IT,JU,KC],[K,U,EB,GN,HY,KC],[EB,GE,HY,IT,JU,KC],[Q,EB,GN,HY,IT,JU,KC],[EB,GM,HY,IT,JU,KC],[EB,GD,HY,IT,JU,KC],[EB,EW,GC,HY,IK,KJ],[BE,EB,EW,GC,HY,IK],[EB,EW,GC,HY,IL,JU],[EB,GC,HY,IK,JP,JU],[EB,EW,GC,GO,HY,JU],[AK,BA,EB,EW,HY,JU],[EB,EW,GK,HY,IK,JU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l7_2 : LevelN true n50_T 7 n50_d7_2 :=
  levelStep_fast (nl := 173) (nx := n50_x6) (hintZip n50_h 3109 (hintWords 32 102 [0xa221bff7ffef1937ff98caa515ad109ffec9f26fffdffffffc84168ba2885f218c4fffff593ffffc8aa53fffebe5f94dff98a6ffffffffffffffff9a9ffabff,0x98ae2b12123f2109f21091890842463f2109f21084213e42448421224210842139fe7e24247fcc72bf213e4f908421084d6884213ff310c4def7bfffff21045,0xdfa53e6368da36866318df318c6f98c637f66c18df37cdb318c4ffffffee8637cdffff7ffffe637c7f1fffffffff294c6ffe9fa7c842449f8ffe697fe6fffe4,0x3ff27c9ffffffa7e9ff8c7b88f111e3f11e22e7631831b43c609830cc324624de098a53fad7c9bd9364fec9ff988626f7bdfffff9091d6e2419be69137fc63e6,0x84a18df210661988489091fd314afc84210df318c6fe0c6c18df37ffff98dff9be63186631be621be6f9a86fffffc57f8ae0c6c7ff8c475f890c6218dffffff,0x2388e2318c6318ec9b246248ee318c631dc6382609ce73918f23c8c6318c63ce7398e139c20cc430cc437c842109831aa420cc33109121224318842122424484,0x8421084a18df218c4fd3f4afc842106431884f9084210842108421084ffff8fe3f1c623f27c91212352609cff3f1e723fe639ff93fc27e31ffe318c638c6311,0x9f31be3dfc643189ffd7fff93ff27e31c18d88c631d98df8c631c7f1fa18dc8c631e5394c729ca7fff89bf18c62689b718c4d130cc6310d531aa43188431884,0x631fcc6f8fe3ffffffd0c6fd0741fe9fa7ff4fd3ff19bf118cc31c4c330cdf1fe86a1bfff8c668988437e24254c6f8f75190c626f66f988326c9221be625495,0x2863404210886312148517027e84d14a519466297e6f98852fc44a94bff94bf218c4714ae714aefb8c6f91c4712852fe852fc86313f4ad3ff239c4f8c7f31be3,0x3e637cc4f9be431a8637ffffff5f2fcb2f9bfff9be6ffca5f94dfffdfffffffffcd4ffd5ffe842318c6310461096632c4210886313e63104210be431be4f93e4,0x1dffb9ce218cefbbeea3bee77fe427cc6afc84f90c627c84f9084250c6ffc84ffe9fa57e42108621be63108421886f908421886368c6368a628846318c6ffcc6,0x84f909f2108421084fb8c6fffffffcdffffeef9be6ffffffd3ffffffffd6bffffee77fff73bfb27cc337c9ffffffffe9fa7ffffffff739d2739df73bff1b9ce,0xc33128637c86313f4fd2bf718ce21084711c4711c3718c4710842388e2388e739ce310c331be421084f98d5218c4f909fa18df218c4f909ffd3f4afc86313e4,0x3eefd0a57d0a51d0c6a568fa55f473bfad68c6318c421884c18cf18c63218c4f98c419064910c6191e4c128633e83a0c86313f47d3ef23e84198c621aa635484,0xc6208c212cc67884210cc61c8c6f884214be630ff2fcbf4319e21085431a90a3e8b7d254fe8a528ca6294c6214a21aca578ca518cc61b8a5738a570dc630fee,0xa52acaf2bca577cbff94a52fc4f2bca6198c6d14c5108c6318c6f98c67fcdf27cdf218d431955afffff97e537fe637ca6fffeffbffffffe6a7feaad7e2118c6,0x16b212a619be412d6231ab5fd6bf27c8b5fd7fa7e9fabc9ff9be529beff9bfff97e27fdff294a570d6b29445297e5294a5210a5314a22b8ae2acb4294a5194a5,0xc631be6aad66318c637d6659886f9be6a1ab5598c4310c627fffaaca55ad64318852d6ae23895afebfa7e9ffd56b19465594a22945f19465affebaad6632d6b,0x6b2956210852710a5f8c8e714ae709c2711c4a14b4a14b010842852145c08e710a52aca531ab5294c52948629466296a5715c5f9685214a5194a5ffccb294cb,0x832105f12d6b59084f9090ffe04210831909f2096b5ac4b5888421084f90822105f87e02840505908430cc322d6b5908427c9f24294810a5194a310be210ca5,0x3ff1ffffffc63f8fe4fffe327ffffffe4fffe4f929ffd29ffffe3a7ff4fd3ff27fe420844210821084421084f90841084221084210841084287e1f5c08421084,0xc5294a328cae2b8a32d0bf18c7ad1466297e6898852fe248e0a5fc4a5890c6238a5738a5749c630c8e23894297f1296243189fa629ff91ce2109ff8c63f8c63,0xc6310461096632c4210886312463104210a443186491244a18d010842218c4852145c092a12a52fdc52b9c4712852fff4ad3ff239c4210c330cc32186e350d4,0x852fc64257fff8ca5190c627fffffca574be6f8c9f27c94ffff4294643189fa569ff93ff21be6318c6318cf79bff308462d4a6318c6f90c4ffcca350da108c6,0x39fffe20047fcc733f00000fff9fd6b46318c6210c4254c6f8c63190c626cc620c832488630c952549431bf41d0643189fa569ff93f426b4519bfff9866,0x8c6318c71fc7c0007c008c631e739cc7000003fce7e318c6318c631046318c63ffc6318c631f8018fff31002318c6200472000000fffffffe2000011cff1f,0x2318c79ce72318c79ce731c000008800088061c0401004010040008001084211e318c0c0000038c042000461f8401007010870108421f87e18c6318c6318c400,0x23173a31ffc18f82318bb6edb9df761ce739c077dd173a3f4611ffa1cef83e803be8746318fe3f8c6318fe318c631c63188c6318c6208c400002318823100000,0x2318c63c47118e01ce017ff2fe5fffe5294bfffffff94bffffffffffffffffff801f000000000000000f801f000000000000000f80000022e7462e73a2e77ddf,0x118c6252c6318c5c52b9d1745c070225897f1f94bf8963f2fcbf2fcbf2c4a5]) (hintWords 1024 51 [0x781d0020106f1bc040086f1bc6f1bc6f1bc6f8206f1e06f1bc6f008041bc040086f1bc0200802008020086f008021bc021bc04008020100201004008021bc6f,0x741d15b56c0401074154781e0741e15a569550c0300c0770c0770c002008771dd590c0300c00401030010045544812048121581645916459120481d0741e078,0x440d032689a5587e1d055374dd1de3e8f63c1f87e1d074214851d1031d0741f87e8287e6a055154dd8f0558ea3b1d0741e0781e0748e8741d0551555655a39,0x15f8f960580598c0598a4591660c6a859164360c0300c0300415657c59164591655f576419023f8f63b8e6378be2882da9164245755d0d859164593763f1d004,0x201004008021dc77120481204812048120481207712048120481e0481dc771dc361dc778e8300c0301dc301dc308c4771dc771dd590c15657e420c02458424,0x6f3e8fa010045002c010040d9635916459164165645905958c5912162010021bc4801002120771dc0200802008020080200802008021206f008020100200804,0x140010041bc040108521404010043f80401004214040b0040100401004011083206f010041bc6f1bd405008521404010852160e214850b02c40c850c0040c004,0x401002008a600802008020086f0080200804008020100400802298300c0300c0300c0300c0300c0851f87e16459164590d8fa5014016540500593e85958940,0x6018048120369108c55d578fe43120898fa131de126b08c2316784477598778f448122106ac892248583c0200804008021a802008021be3c00802008021bc02,0x781dc771dd579183655d575ad5755c775b16c5415755e455415055d57541505416c5415055d5755d578c96c5b0775ac771dd5054241180600d848180605aa40,0x3d0f43d27c3d27c771e0771dc77164020096f91402008770100200804010040100401002008781dc771dc04011710080200804010778cc771dc779196f91077,0x220882360c2360c2350140501405002709c2709c270695a0681a0682709d7757c24584421084227c9f0909f27d7b0902718c630902427c2418c9f27c9f18c63,0x2440904a1284a1284a1284a1294061d405014008d8761c2350140088230898761e24])) n50_cfg n50_l6 n50_len6 rfl (by decide +kernel)
def n50_d7 : List (List Nat) := (n50_d7_0 ++ (n50_d7_1 ++ n50_d7_2))
theorem n50_l7 : LevelN true n50_T 7 n50_d7 := (LevelN_append n50_l7_0 (LevelN_append n50_l7_1 n50_l7_2))
def n50_x7 := toC16 n50_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len7 : 187 = n50_d7.length := by decide +kernel
def n50_d8_0 := [[CL,EB,EW,HY,IT,JU],[EB,EW,GN,HY,JL,JU],[CW,EB,EW,GN,HY,IT,JU],[CW,EB,EW,GN,HY,JU],[EB,EW,GN,HY,IT,JU,KA],[CX,EB,EW,GN,HY,IT,JU],[DP,EB,GN,HY,IT,JU,KC],[DP,EB,EW,GC,HY,IT,JU],[DP,EB,EW,GN,HP,IT,JU],[DP,EB,EW,GN,HR,IT,JU],[DP,EB,EW,GN,HY,IK,IT,JU],[K,DP,EB,EW,GN,HY,IT,JU],[DP,EW,HB,HY,IT,JU],[CL,DP,EW,HY,IT,JU],[DP,EW,GN,HY,JL,JU],[CW,DP,EW,GN,HY,IT,JU],[CW,DP,EW,GN,HY,JU],[DP,EW,GN,HY,IT,JU,KA],[CX,DP,EW,GN,HY,IT,JU],[DP,GN,HY,IT,JU,KC],[DP,EW,FZ,GN,IT,JU],[DP,EW,GC,HY,IT,JU],[BA,DP,EW,HY,IT,JU],[DP,EW,GN,HP,IT,JU],[DP,EW,GN,HR,IT,JU],[DP,EW,GN,HY,IK,IT,JU],[K,DP,EW,GN,HY,IT,JU],[CP,GN,HY,IT,JU,KC],[CP,EW,GC,HY,IT,JU],[CP,EW,GN,HY,IK,IT,JU],[K,CP,EW,GN,HY,IT,JU],[CS,EB,EW,GN,HY,IT,JU],[EB,EW,GN,HY,IT,JU,KB],[CU,EB,EW,GN,HY,IT,JU],[DW,EB,GN,HY,IT,JU,KC],[DW,EB,EW,GC,HY,IT,JU],[EB,EW,GH,HY,IT,JU],[EB,EW,GN,HY,IT,JU,JV],[EB,EW,GN,HY,IT,JE,JU],[L,EB,GN,HY,IT,JU,KC],[CI,EB,EW,HY,IT,JU],[CR,EB,EW,GN,HY,IT,JU],[CT,EB,EW,GN,HY,IT,JU],[DY,EB,GN,HY,IT,JU,KC],[DY,EB,EW,GC,HY,IT,JU],[EB,EW,GN,HT,HY,IT,JU],[EB,EW,GN,HY,IQ,IT,JU],[G,EB,GN,HY,IT,JU,KC],[G,EB,EW,GC,HY,IT,JU],[G,EB,EW,GN,HY,IT,JU,KN],[G,K,EB,EW,GN,HY,IT,JU],[DZ,EB,GN,HY,IT,JU,KC],[B,EB,GN,HY,IT,JU,KC],[EB,FZ,GN,HY,IT,JU,KC],[EB,GC,GN,HY,IT,JU,KC],[EB,GC,HY,IT,JU,KC],[N,EB,GN,HY,IT,JU,KC],[BA,EB,HY,IT,JU,KC],[EB,GI,GN,HY,IT,JU,KC],[I,EB,GN,HY,IT,JU,KC],[EB,GJ,GN,HY,IT,JU,KC],[C,EB,GN,HY,IT,JU,KC],[EB,GN,HP,HY,IT,JU,KC],[P,EB,GN,HY,IT,JU,KC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l8_0 : LevelN true n50_T 8 n50_d8_0 :=
  levelStep_fast (nl := 187) (nx := n50_x7) (hintZip n50_h 6555 (hintWords 32 102 [0x10a62beafabdf42903fa108fa3e8523ea4291f4290af83e0fb3ec07fe0dff5ffe81af819afebeafa81ff83ec533ead295af03c0f8000f83c0f0340d03ea07fc0,0x7fa0e8c9c0701d0741c4700367100003b0e0020e0000ff000003fc00068e007ce007d40380e801c0740d031b3e3ffd08fb07ff7fff423fff7fdf1fd5ff8fe8,0x14a56c1b0301f003e007c0a07c1f503ff06ce006ce007d9f6000c3fce00000007c00000e03fc000000007feadfd40028ff3800c57d40000083a0e038147f83e7,0xba2fcbf2ffff297e5f97e5f97e5f9562fdca82ffea52fea2956a57d5f57d8a67d5e73945ffcbf67d9f07c1f07c1bfabff5315f503ff07d5f57d8a67d40ffc0a,0x42b884200842b8842fe84210bff10842fa842109021084a5151f0150507e052c202820b72ffec6420c2960c62d8b65dc02dca0738a577ddf77fee5b99f2e8bf,0x37ffc95f97fff52d6a10842130421086318c4210a529487294a5210842f8be210c631b14b54a529084a1084210c631c18a62d5294a4a52942108021090210982,0x16f5fdfffffffffe1fffffffffebffdffffd5fffd4bffd5ffad5fffd5fffd5ffc1eb52e0ffffeafffeafffeafffeaf8bf0fabffffc4afefff1abe3fffea841ff,0xff3e4fffa0393e501c87e7f8727fa3e7fa3e71ffe7ffc67f83e741fe8f9c074203f07c3f3ffff080faffcfffe8f9c9d4a57ffffc3ffffe1f5bd7f7c20f5c1ff,0x3e861fe861d8761d8741d0c39d0141fec604ec09d813fcff3b187f9fe7fffff0ffe1ffce7f87e1f87def07e10fc3ffffffffce7f87ff087ff0fd1f3fd1f3e4ff,0x181fb1810b0216043f0fc2c604e93a60c0b181fb13f0fc3f49cff087e10b03fffffffa4e7487ec087ff0fd0c3fd0c3a4ec3fce93fd280b0ec40527487e7f8527,0x27f685ac0cc3d0ffa1efc21f842c0ce1f8427f6b7e167d8c087bd0ce6c0fd930fd8d0b5ac0fe680b02c40661f87a1e8581ffd81ffd8164d81831816302c68501,0x3f70dc294c21f87ffffaa0afc3ea9c2134b5a9fcd0a81ff042a678410b8213ffa61f87c5080800fa068f804282a07fc3e211d08003fffffe0fffff82e6d6ce0c,0x3e9fffff114a2003e81a3e042000fbbeef80bff956b39e10605b7fdda10dee157fea51dbf427e86a8e919c60f947f180e53c20739ff09cd2984ee1bb261fffff,0x3ffffeecbfd9fbb2ff65ff7ffeffbfff7fdeffbffeaffd5f57d4cbdd5fbdd5f57d5ffabff57fecfffca5295039e0d6a53ffa53ffffff6ffed4b5a9ffd0b5a13f,0x15f5315f57d5e57d5f57fffffd9ff2bfe5294a57f3fcffecffd9ffb3ff67feaffd5f57d4c57d5f57d5fcabff57fec5294af67d9ffb3efe7dfffbec567cafffdf,0x3e751fff66527ffcea3a8eb3e53f3ad2a51d87fdd29b9fec4a727fdf29b9ff9ca547fa7e7527f93fffffffecffd9ffb3ff67bfefffdff7ffefffdf67feaffd5f,0x3f9fe59ffffeccffdefe55ffabffffcf94fcf94e7ecffd9f4fd2c3fcff4b13f4fd3fcf9393f8ffce53f4a7e94ffeaffd5f4a8ff3a92c57d49ffd3f3fcf951ff9,0x15ffa95f5fd5ffffeafabea6296afabca5ad6b5a94b52bff57feaffd9ff2bfe5294a57fecffd9ecfb3efffdf67feaffd4c57d595795f57d5ffb3fe57fca5294a,0x3f79ceebfb273cf6f3bf573fa96a5cfff5ad53fad6a52bffcffffcfd7ffafffbad8cbafff633eb6317ffb19f5b17f65fd9fdfd9ffbfe5ffdff7ffefafdf67fea,0x3ffffffffcdad9ce6c62ff364d6b6b7ec9f7b3ff5bdfffab5f7ec5cd6afafeb9fdad5314b57fbd52d4a5ad53ffdbf6aa1067fddff54a5294a54f2d5cfed5cd8c,0x3ff4a7ff4ffdff7d3fffd3f4dff74fd37fdd3ff7ffffffffffd7ffffebfafebfffeb5afebfafebfffffffd7ffaffffffffffd6bffffffffebfffebffffffffff,0x339fe7f9fe7ffce7f9cff3fffffffffffcff39fffffcfffffff3ffff3fffff9ffff9ffffffa7e9bfd3fba7e94a7e9fdd37fa7e94a7e9ffd3fffffffa7ff4fd3f,0x3e9fa59f627e9fffe9fb3ecfe7f9fdff7ffff7fdffffffffffffffe7f7bfffeffbf9f7ffeffffff7fdfbfefffe7f7bfef7fdff7f7efff5fffcfff9fe7f9ffff9,0x3ffffe7f6b7f3fffff9ffbdffe6cffe7ffb7ed67e6cfb27fff7fd67d9f67d3f4ffe9ffd3ffa7e9fa7e94a7e94fd29fa7fffffff4ffe94ffe94ffe9fb3ecfa59f,0x3e94fd295cd6bfafeb9fd2dfb53f9fd6a5fd7f5aa6b5ad69ffd335ae794b7ed4ae6a5fd6a9c210ca7fffa7ffffe6d6cfff9fdb36fe73ef67feb7bffcffdefe73,0x3fffe5ab5a7ec6b6e9fddad62729ba6e9ca54dfa7ed5254dca7ed525735a5796ad73cad339ad739a52d6a53f9de6c5dd7f9b2734fe794e529fe729bcf29ba573,0x3fffad7ffc3f084210fc3f0fffff87e0bcb72d5a5ad5adad4a5ad4a7e9fa7294a729fa53f4a7edfffffffda96b5395af29ffd2dffdb94b7ed4ffffca7fffa7ff,0x11047d1f47ff9fe7ff423ffffffffff3fcffffffffffa11ffe73fffffffa3e842108fffff47d1f47d1ffffffffe1fffff05fd7f82d705fd7ffffff87ff0fffff,0x21ffa11fbfff0643f0bc19fffffffffffffffffdffffdff0ffffffc3f087e1f87fff47d1fffff0fc3f0fc21f5ad6bffffffa21ffa11f87d088411f5c21f47ff0,0x3fffffffffffffffffffffffa11fcad79ffffffa208fa11fcffff47fff47d0842210fb3f7fdfecffff7fdffffffffffffffa11ffffe8fa3f0fc108423ff87ff0,0x153021ffc280a020405080a028087ec404210850140448407e8104004050800400080280dc200e9080fd080a03f420280a10182108443ff5afff423fffffff,0xe0381f2a0a82e8a5d97652fcbf2fcbf2fcbf289082a0a8421052a100420084211f401ce017ff2a00803181fb020005000fc3f0a001020210843ffabff50108,0x84210210802109021098210ae21080210ae210bfa10842ffc42109021090210800289002a0a00200528017420a82b1032946042017700a8281ce295c8701c8,0x29f27e9f20a9f26e8224204fd1645d3e4d9244913e418e8200842108421010800842120000201f07c0210842101080314b503ff0090210840420084210b40108,0x38007404074040700407004074000740007400ea52a84a128425084fbfef1bfe325284f93e4f93e4d9084d93e4f928aa2a8aa0e041d070a7e8aa7d44fd09f,0x340d6808520604201f4291f5014802148d20e0380030fc2039c2008020000210847ffefe301ce00ffe10800141d0701c07020e809c3938407004e83a0e8000e8,0x1df19745f974519465f8fe52fcbf2fcbf2fcbf289002a0a31a14528c684211f4291f521cef97ff2a00800d9f1810800c1e07c0007c1e07803febffd01080335f,0x5f108434206c52d5f94be2508421084a12042121084410a42d48923e852148415080150510d082a0a3b8d85b9463194a31a103bb805b940e714ae1b90e1fddf,0x63188c319be31996319bfb1fe46fc87f19be3a0842108481084200902108421084260ae21086840c421084200ae210a5f4207f97e5f10842f8be21085f1685f,0x5f0001f048120681a0481202863318c630c6618fe633c6318c6630fe637c7f1fc7f3187ffffffa18caa0e831c28330e9fa2a9f55154ffcc337cc337c4318cdf,0x210842a0a8221303760820620281802210401b86e10074a6056cd0541fa1814054c0881f1098b103ff00bfaffc40d7c0cd2f4254040ffc1f6299f5694ad0812,0x67002e700007f800001fe000347000670006701d0701c43188420b04160c2318441907f20cbe10842112d4b58be31a82a604329044c0fd8160461605410fd8a,0x16210bf210842fc84210a02108e03884218c4001c670080010007380000000218c63100e70314b50000008e839c67380ff41d19380e03a0e8388e0020e210847,0x3fa18c67ffc63d1fe33a84218c6310c421096f5bc421086318e529484210a529487294a5282a0a108421404318c707a9eb54a5297fe210842188421884258842,0x2a0c4e33c63108c2339c3108c32948210862318c7119ce30ff010ff61444671a10739cff09c3f384e13a0e83a11101d0741c07f8467c8467f806119ffb18407,0x4c4060c1040c4050c0054a0f83e0ffc1f7c2108437080370803082a1057d5f5054c0b03a57d9a0855e0fd816302c0b02c0a821fb141fb10150501608210842a,0xe0000000000039fe00000001c07000000007054203000ff38000d1fe70018afa8000010741cea39c0701d4741c47820e8c9c0701d0741e108418c0c18160581,0x36e5b9f0814bf50a028144280c6a83d4ffabee72a05f9605f96102c20328c7f2c1eb2c1ff2c1d22c9df288423801038047002071000038d9018007f9c00030f7,0x10819ce739fe1387e709c2741d074211f070e83fd1c380ff0e4f90fce00fcff080faffcfffe8e319d4a28ca5d8be52c04b295e22944b18dee295ce295df70ddf,0xa5294a5814e52a8a729ca541e052a0a5414a0294a581ca541ca581605715c5294a53978719f83187e1f9ce118761f7bc108423fffff1fce7f87ff087ff08d08,0x3ff514e52b8652fca52a0a587ca51142519425714a52946729468294a5000a51a0a581605715c5294a5114052a0a5194a0294a529ca529d65287c5714bf284e7,0x21fffff0fbfef83feffbfeffffffffff0fffffffffffbe10fabf0843eafc1505415f7a9ff57d5f54210143eaffc4adfc6a1ffeafbd6a5bfeafefff92bf2fffea,0xdf297f0fffef814aff98cfffffff94aeffcdfffffffbff0843ff540a5540c657dea7fd5fffd5087ffff97e61fc66fffef5fd6ffff7f97e5ffffff5294afffff,0x3ff27f64ffc9fd937f26c8426c92fac8b97fffd93ffd93e2fff64fefff1136419064d9252fad64fbfef93ff227fe4fbffffffff793ff2409ffc3ff2294537fe6,0x37220c83913fff93ffd93fbf93fbd9052d937b1125227eab22ebb20c64fffff96ff227fe4ffebffff64fffffd9204ffe1ff935ad7c9f27c84f909f7fdff7fe44,0x63fffe3fffff1ffe3f8c7bffffb1ef63fff7ffff7ffffe3ffc7b18f7fffffffefffdeb5affc9fd925f213ff91095fd7f2dd644ffc9ffec9ffec83fec9bf8c9f,0x72218c4f98c4f93e41c89230c9f27c9431bf41d2443189fa569ff93f427cc337cc337c5ff8cdf1ffe234a46ffc665fc66fec64fd06685066fffff1fc7fdfc7f,0x2105c08e7104283a0e10bfff8fe3dcbe31fe5fffff2ffe5f18f7fffff2ffe5b18f7ffffffffe5f94a5297ffbfcbf2fcbf2d6b43318db348c421bf2212a637e43,0x25b2884e94a0594be5d09df73882239c212dce589ce113ff23b6e939c2709c293a4e23864711c4ffc4e109c3708437084b7084b7085213a0e7404e7089ff9210,0x21ff935a2fca5208852904b297e229444ffc92714bb70a4e9144e9388ed924e23b64814bf114a227fe4fc170ffe04749c491765917e5948b220cb226cb292cb2,0x1dfffc9f239c4257fffc9ce913ff24bfbffe5ffeddbfbb7f27f64f93e494be2ffddbf89dbf8c83fec9ffac8bfec9bdffffffe4e7489ff93ffaffff27fe4813ff,0x8529095ffff2296443189f97e5fdff7f2976edfcdfd93ff27f64fffff914b2218c4ffebffff64fffe494bffdecbf30fe337fffaafebaeffbdffff87e1ffff5a,0x16f1bd63590631ac7fdfc9fdec821ec9bd888b590631fc9f27c9f26c8426c9f27c9226c9226c9f7fde37fc6418c9f7fdeffffef813ef83fe427fe4d68a6ffcc6,0x7f31be3f8fe3f98c3fbfebfd0c67d0741d0c6a7e8fa7df47d3ff30cdf30cdf10c6337c63188c319be31ff63fc8df90fe337e833428337fff19064190832116f,0x7c63318c630c6618d6633c6318c6b18cc3]) (hintWords 1024 51 [0x280f41505817048290d0290682709c1a09c1a09c2709c37670370d82909c27068120d01209c2709c290a42709c2a66c2a09c290a02809c27098126681604816,0x4a1284a1284a0a012048280a028130121284a0a42910c4310c431159f1142910c430a0281101210c430a441678240481a0a0290a4291059d09024090240a41a,0x2c0b5a60b42d6942d0b5a40b42d685a00b42d67c2d0b59c0b42d0b59b0b42c0542d0b02d6906704c6819c12191a304c66194646885d1384e1384e685a01384a,0x77238776b5ac6ac776a8756a4756a02c1e02c1e02c1e02c20c2c1dc2c69c780b0750b0781d8310b4760c42d0c42d1d8311d8310b4770c42d1d8751d02c0b46b,0x3d0fc3d1b46d0f43d2749d101a727440270401003f1006d1b45e1b45e1781a1b49b1786d2685e1b45e1785e6885e6745e0685e0585e179ae1b45e1005e23c40,0x1af0888829c88220280a0130a0282202822013220880a4a5294220f422298a621da82988721ca5294280a02804ca5294280a01321c870683d6c03d26c3f0fdaf,0xad0f4ad0f4ad0f4432b44a1282902c0b0a0280f4ad0f43d0f5b00f43d6a8ac2ac1a02c0b02c280a0a5294a82a03d2a1b12a03d10c4310ca82a8a82a4a80f422,0x22304121b0996dc996d8af6d4af6d06b1ac6b265b31acaf1ac6b1adb21acb02646b0481204812048122bc121b0120f43d2b8ae6b1ab2b8ad0f43d0f4a52943d,0x1a0681a06834089bd0dc376f0370681a0a4d104812068120483404812048cb32c260a4296ec260a4296e82a0a9b90a8cc32c29048120481204826049b81b026,0x292f4440a42970ca5295c2704a5294bd115c0114db06829294a504812068120f43d048a56fc1404c6b1b00b02c120681a0681a0d0290a5be0d0290a41a344d1,0x4e139cc72c4e138e9190e804812048121301204812110290a5ca1102272445115c81142904812110120481271dc6110290a4e4715c436c450481a0481a06829,0xbd765d82f4bd75c673dcbd04812048120481a050131a8f619c12068647581a191d5750640504c075d3131d27444c740e83a0e873c64738e8131cd1384e1384e,0x1e31d475788751d5e11d475780751ac741ac741d06b77c6b1dc77778741d475774757702d76c2d75c2d731cb721c00b5bc1dc2d1d4761d5b91d02d6c86b0b5da,0x8f178c2308c11ac6b305e8305e730414050bd1ac927746b24892308c12486b24892248bd735c9309bd308c11ac131ac92298921a90a1a87723877799e579077,0xfe1ac6b7b01a0681a7ac9b26dea26c9b0686c1b1121b09b3049d2749a7789d2689c2701a26c9b2709a1b1d8179ce179c11781a0689b1b49b1b05e7a46c2685e,0xa52f5d070c1a06813069ba295b4294a62981a06912089ed089120881a0886b1acfe77c6b3f9154541a08822765cf7081a06912450223f86b1ac6b26c6c1ad12,0xc1468a67851a29ca6468a67bca62f4a6769d2745ca2f5be04c1d6ec226d4a6298bd2f41a2f4bd7b814050a52941a068c1304bd464a6781192991828ca6298a5,0x1d40683d0f43d295b7294a32b4ae2b51d7cc1402c0b7c8147b8a57aca5295e32b0ab0680b1a80b02ca52941a7c4a56d8a528ca82a4a8050147c1ee7b5ea2f4c1,0x10a04c774a8777e1f77d8777d4751d4751d51e1e11e1e07847883478771ddf41e0751d4761d8761dc751d8751e078294a5294a52b8ae28de5790ae2b8a5294ad,0x13049d274c13049d274c0be4c01a0f5f90f49b26c3d0f46d0f46d0f5121b43d0f43d4bd2f499f44bd264b83d26c9b4b9261b43d1b46d26c6d26c3d0f52649813,0x1270f53049d274c13049dfa0512749d302f9270f5300f5304c1f90f43d4c1270f5304c1272f9302f93049df54cd274c930069300312704c130300c49d302f8be,0x1353e1354adf77d9354d4f84c1304c0be2f9303e1304c03d0f5302f9300f43d4c0f84c0f84c03d4c1304c03d4c0133e00c4c00c3e03d4c0294c0293e13049d30,0x2d0b44310c4310c130380e4dc4a1284a1284a128121284a0a44310ca6299fb2984310c120a536031303e0f84c1302f9302f9300f5304c1300f5302f9302f930,0x2709c2709c3d7f93b1284a1284a1284a0f41209c4a12829044104e9fd4e829068120fc24100241003f3b0ec3b0481204812048120760b4487f00e0382d0b5fb,0x280480c09c2709d4180d4109c2709c6d04a02058ec0b0300c0300c0300b0300b0301dc2d0c201801ff7f8777f430054300b42709c2709dff4f00f1a13c09c27,0x5e1b4401794a1020920e080b42d0b02d0b42d0b42d0a607090170a42281948298290a012030401006d17a0405a05055455105e04c1380c150f4150582281142,0x20c1e02c2142c0b4760b4761d82d0b02c0b4150b42d0b42d82c2d8282d0b0150b42c0b42d0b6092b46d0fc3f530408214c52c401003f1006d1b45e81c1a8185e,0x760082d1d82d0b0040100204c130b40e0080e00a140082d00804008040b4020b42d84d5484a118420f83a0d3b0ec3b0ec3b02c1e02c1e02c1e02c20c2c1e02c,0x6f86c6f8686f8646f1be181bc6f1bc310c4310c0301d4751bc6f774751e06f1bc2d1bc6f0b40200a17858ec008023b004008020100420c04012151e00421404,0x480544812048054741207e1f8488700e038741647816478164300c078164591d0781e0481e0480b4591642d0c0300c0301bc6f1bc6f0c06f1bc151bc6f1bc6f,0x15054158a9568a62889e26896241fa231fa228847e1fa2055a1f054151d10340c7885478832081e1f41e07e1f9de69c781e21e0c0300c030874741d0300c015,0x23241e318c10741d0620d0620c83418834190741ddf20c150541905415410150562f1dc4812048120481e0771dc771222e8b62c120488ac4812077120480642d,0x1301004010740100401059010041e0300c078164591d078010040b4040102d0c0740c0301e0300c0781d07804c2d0c0300c015054300c01505415596348cd07,0x401059008021e078164591d07801078010020540e0080e00874008020102d164021642d00830010040c004010740c030010040540401004010040100401004,0x301d4750c2398e2378d8758d430054300b4a6428a61dc0e038481204812048120310c4311d475780756a02d0b44812002008020087405404008040100401074,0x298850c0300c0300c030])) n50_cfg n50_l7 n50_len7 rfl (by decide +kernel)
def n50_d8_1 := [[EB,GN,HR,HY,IT,JU,KC],[J,EB,GN,HY,IT,JU,KC],[EB,GN,HV,HY,IT,JU,KC],[D,EB,GN,HY,IT,JU,KC],[EB,GN,HY,IK,IT,JU,KC],[EB,GN,HY,IK,IT,KC],[EB,GN,HY,IT,JU,KC,KN],[K,EB,GN,HY,IT,JU,KC],[K,EB,GN,HY,IT,KC],[T,EB,GN,HY,IT,JU,KC],[EB,GN,HY,IS,IT,JU,KC],[EB,GN,HY,IT,JU,KC,KO],[U,EB,GN,HY,IT,JU,KC],[BG,EB,EW,GN,HY,IT,JU],[EB,EW,GN,HY,IT,JU,KI],[BH,EB,EW,GN,HY,IT,JU],[EB,EW,GN,HY,IT,JU,KJ],[BE,EB,EW,GN,HY,IT,JU],[EB,EW,GC,GN,HY,IK,JU],[T,EB,EW,GC,GN,HY,JU],[EB,EW,GC,HY,IT,JU,KJ],[BE,EB,EW,GC,HY,IT,JU],[EB,EW,GC,HR,HY,IT,JU],[J,EB,EW,GC,HY,IT,JU],[EB,EW,GC,HY,IK,IT,JU],[EB,EW,GC,HY,IK,JU],[K,EB,EW,GC,HY,IT,JU],[T,EB,EW,GC,HY,JU],[EB,EW,GN,HY,IT,JU,JW],[EB,EW,GN,HY,IT,IY,JU],[N,EB,EW,GN,HY,IK,JU],[BA,EB,EW,HR,HY,IT,JU],[J,BA,EB,EW,HY,IT,JU],[BA,EB,EW,HY,IK,IT,JU],[K,BA,EB,EW,HY,IT,JU],[BB,EB,EW,GN,HY,IT,JU],[EB,EW,GN,HY,IM,IT,JU],[EB,EW,GN,HO,HY,IT,JU],[EB,EW,GG,HY,IT,JU],[EB,EW,GN,HY,IT,JU,JX],[EB,EW,GN,HY,IT,IU,JU],[EB,GN,HR,HY,IE,IT,JU],[J,EB,EW,GN,HR,IT,JU],[AK,EB,EW,GN,HY,IT,JU],[EB,EW,GN,HY,IL,IT,JU],[J,K,EB,EW,GN,HY,IT,JU],[EB,GN,HY,IK,IT,JP,JU],[R,EB,EW,GN,HY,IT,JU],[EB,EW,GN,HY,IK,JU,KN],[EB,EW,GK,HY,IT,JU],[EB,EW,GN,HS,HY,IT,JU],[EB,EW,GE,HY,IT,JU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l8_1 : LevelN true n50_T 8 n50_d8_1 :=
  levelStep_fast (nl := 187) (nx := n50_x7) (hintZip n50_h 5600 (hintWords 32 102 [0x6318c43108425bd6f1084212c4318c7ff884210862108621096214a529084214a5290e5294a42148521085f7fde21084318c707c1effae0f10a028084294a52,0xa55896b297ef12c4b2884b18dee295ce295df70ddfdb96e7fca5788a517c637adef7adff739eb2fcab2fcab5956b19463d944212dd22c9db2adf02c1ff2fc42,0x16b5fdff5bd6f5bd6b5897f7ffe27efe378ffb7ffeffffff5ffebfffffffdeb5be4fdfe5fdbfeffbfeffbfeffbfeffbdffffdf07fdf07fdff7fdff594652ec5f,0x3ef594af598cfffffff94aeffcdffffebfbffffbfe52bfe633fef7bfeffffef5afffffcbf30fe337ffffbf7f97e5fdffef87e0ffffffffffffafffffd6b5fdff,0x4b1084418c8212c4b1085f27c821105f1085224884f8e4410a4290842f93e48421010a028084220c6410a0280842842105c09ff93ff29bff31be52fd7f5ad7f,0x3e4f8c9ffffff22febf90632096b17c9f27c9f213fff904420be4f921f87c831905080bf05c3ff27fe4f8843f90632085f1105f10c5ff88421086212d6b5884b,0xbf1944230cc52fcc230cbf10c4b18ca32ec6b297e2294433187f1c9c32c8bf1edce295ce295c3718c3fbbeefc28328cbfa50a5f88a5150c6a7e8ba7ff473be3,0x4418c8e295df710bf291c3711c32388e240a5f8c5f2fca31106327e0b87fe4738832fca32fca31944210c6b28c7b28dd22c9db28c7028c7f2fca328cbf2fc63,0x4680846f8c83f92bfafc83193e4f93e4213e4f93e4fffff20c64ffebfffc9ff93e320fe4ffc8320c842108320c9f194632976410c432fc4412ca5f8c5f2d4a3,0x46f98663086211842598cb10842198c3918df1084297e4637c72fcbf2fd0c680842150c6a4290a2e14953fff88df10843119621196211bf210846fc84211a02,0xc420c6611bff213e6f8884ffcd531be3dd4643188b27ccb36c9f3189f27c9b26cc6fef649136691b64f93e4f98df1efe3218c4813e681be4ffebfffc9ff93e2,0xa5f8c6358c7f1ffe3fffff194a3198c3f8e5f1fe5ff8f7fffffff94ae1fcdf1ffffffe141fc7ffd29fffe8528e86353f4fd3ffa7ffffffe337cdf198dfd909f,0x6637c7fffffffd0c6fd0741d0c6a7e9fa7ff4fd3ff19be218c66f8c631186337c6332c6337f63fc8df90fe337e833428330ffff8c65f8ca3198661ffe330cc3,0x2f7bfeffb80000699fd080007c0200000b800040000003e0000000001a0001f0001f000080001f18fe330cc331be318c6618fe637c6318c6630fe637c7f1fc7f,0xa8bdca82aaf229640ffc17bdef7b81ce017ff28000f8017bdee0b800000000b800000000f800000017003ffd6ffa0001f002fabe80005c00fb3ec0001f002f7,0x4217fe21084a10848108400151701505003e528057b96e5bdef7296f705ee013805b940e700a503aee03b60701c0d9745b9745d9765fefe52fcbf2fcbf2fcbf,0x2f7008401084215c0000c1705c021085f17c4206be0beafad8357d00421081ff82f7bdeffbc2e0bdc1a67f42108021090210ae210ae210be010842b884217f42,0x3e0189c02dcbfd81c3700a5181db701db07dc076c1f2e8bf2e8a5d97652fcbf2fcbf2fcbf2a3ea2a0aadc8a5903ff07ff9ffffb03bee017ff2884210ae210840,0x3e0842105c01ff83508684210042120421304215c4217c021085710842fe84210bff108425084240842000b217c05417fb0025f014b2002f9616e566e452c81f,0xf83e00000007c008ca5188011ff31ccfc00f83e000000003ffe7c40108421084207fe0108021084290000183e0f80421084206be05e97ad8352d00421081f,0x231fdfff8c7ffffff1ffe288a23f046329462004631003e08c7f104400000118fc0007c0000220048008822007c00044000000004a32ffe5f9462000011cff1f,0x1fffc1afff5194a318fc12fc632ffc12ffc11f825f8fc1f021008cbf2947ffc7fe097e5ff83e0fffe08c911fa308ffd0097d08f801f4011f47c008fe3f8fc17,0x3e0023ffd801bf801ffec00ce7ffcff7b1ef2307fe018c63180030037b07fe0fec1bdeb5ffeb43deb7bd035f07f59d035a023fffa3ffd8f7f183ff07ff9ffffb,0x232903e0f8223d0c7106be0feb1af835fd02231c41ff83fcc73ff07fe0d7f9a0022007d118a3ff0463f18e3918e3b18ffa1e871ffc63d47e3445031c40007f68,0x329482108461007610062318c7118c630e301187e3d0fe3f8f410ff618846118461f87e10ffff0a03f0a023084210fc3f0c62007ff1046231c41ff806000c60,0x3ff8461f87e1187e1087e108421f87e1ce71f063080fd181802318401f87e100758f87f8d07e140501f863118e311c4611e46308c231c40340503007e30c423,0x6018000047e0d03e0f8011ce3190000088d110006018000047e040011fa308cfc000011f47f0318f031e479c0c3808c230ec3fffc210847ffffe3f8c790e301,0x3ffffe3fc63e0ffc11e7231e723fe639ff83fc073fcffe2088003001008800088c71000601800004720c8011044000440000220000008800000e231fc7f1c400,0x10340c00003e8fa33f0000047d1f4001f000030000300000000000001a0000300003000080001ffc638c4638c47f107f71fc41f04720c03f1fffffffe31,0x23ffe3f1fffff8ff18ffffffc7888fd1847fe8fa3e8fa3fffc711c47ffffff1ffe288a223000000006318c000000000000000000000318c7f1fc6300000ce739,0x2e51fe452c8084004e016e5039c02940efb80ef81c070065d17e5d1465197e3f94bf2fcbf2fcbf2fca847ca828fe8296404201f4651ff81ce017ff2c7188c7fb,0x4217c0007c1f07c021085f17c4210be2d0be2f8842021005e97a06b4010842109424084202100822085c01f40110468002ffe8400a82fc4092105417e0bffe5,0x3f9fffe00001f923ff003ff47d19f8000023e8ffc00f83e000000003e00000007c000000010842109021084012042108421084c15c4210108008021084210057,0x25f97e52ffe52f8c631ffffbdfffffd1ff491297fffffff797c7295ef7bffe0bfe40fcaf2bcaf2ba01ffca5ff801ff801f07c0007c000025f97ff2fcbff00000,0x1dfbb9ce73beefbaf7703e87206074a52fbbeefbbeef7d0e47fce03beefb80efca5fbfe5295ef71dc77bffe09491ffa25207ff297e5294be318c7fbdff2ffe5f,0x3c04001ffa3e8cfd1f47c1f0001ff800007c000001f000000000000000939d295ef774a571dfeefbbee77dc377dd7749ce97c63ffff7bffeeffdce739dfffff7,0x6003ae00386e0386e03860039000380e0380e0381f002400201f0001f94be000000ffc17003f2fca5f97e5f000030001ff83e0f83e007f3ffe7f247c000001f,0xe03800769c077dc077c00720007480003800939d2000030006e1bbe3fb9c0701d9765c873a400001f47d19fbbe8701ce039c00000e039ce7380e0390070000,0x3fa109ce1084e7080007c00701df7380e001df0000e0380e1b86e701c0765cb701cefb9c2738400001f82e19f81ce03bf0709c0721c270842f800eb800e03be0,0xf82e0003e0000000000007c0007c000000000040f800000252d4a5a0001f00000d03e00033ace800002529480000000f8100003fffff3f0001f0035f,0x800108421104010044110842108000002c60441f8b42f8be2104200044110401005816043f630220a828088210842c0b020003e00080007c020000094a52,0x119621cef97ff2a00800d991810800c1f07c0007c0c07c03febffd010803359d035a021881810807d0c47d806200862342108420882008022108021304110441,0x1080150510d082a0a310c05b94631b0a518c6840eee016e5039c52b86e4387f77ddf19745c974519465f8fe52fcbf2fcbf2fcbf2a10a2a0a31a0a51a1084650c,0x4210982b88421a1031084210802b884297d081fe5f97c4210be2f884217c5a17c5f108434206c5ad9f94be2108421284810848421104310b62248fa18862105,0x1816044210c4208c420ffe213041104419483218641904210844190641104411046118581605816043f630220b02c08821084221084212042108024084213042,0xa19382e18421084a2288a5f97e5f88a2f97e5f9445284611842108421084bff944c28ca32fc4c084a1294a52b0250b0a2108421084210c63188420898218461,0x218c63100000316b6000000863100001801f67d8cfe7ec00000fb3ec1080040042108430000800000000000001a000030000300008000022944210841105c5,0x1ad6b58c0007c0000340f800062d6c000001b3e30001f00000501000016c6316c00000fb3ec1080010843188030000010002f80000000000000,0x7729425714a529425194a5000a51a0a5115c5714a529565414052a0a5194a02940002c0010000580400000362c60600000000c020020000000000003e000000,0x425ad6b00000109625884210842000000000007c0000840100421000000842142108000000850140421421082e0000005194a5194ae194bf2956b29445184a5,0x4160401187ec6042c0b0210842c0b0221303760820020281802210401b86e10074c607ecd0541405015044210be2f8842108420080000c001085ff884010842,0x65288a22fc5f297e228be5f97e5f97e5414a8114a210842822085c00e700bff9440188420b0410002300441f87e008321080210044b5ad6200c600b1810ffe1,0x10018360f8000f8320c807fd7ffa02100feb3a06b4047d0302100fa328ffc1f4011f468022fc6210842194a3114a210842938052fc60738a57384e1380e06ca5,0x10140c410003f0fc2300403084210dc200dc2008c6318c6018c01630230e87f1e821ffc2308c2008c2c0b021fb18140541404610842160581fa008f807fc8c08,0x1010212d620210010242f8000f82409005fd7fe202100fe97a06b401410202100fa168ffc124011f468601806308c6100023004434046310400]) (hintWords 1024 51 [0x758f4771d63c21474214741d0858c4851dc8588874214850c4310c4310c4311d475788756a42d0b4310c4a68ee3a8c2210c4310c47504c2d2990a1a8310c5e1,0x4012231d00401031008020c4311d4750c404010021a86a1a80e0080e008758f004008040082d0082d008a6298a61dd671de419023f1de3e8f0758e87504c75,0x246915695a6428f848122338be268921d1204885a0d7d5e36a8481202456169911685a048120488944812048120a62980200a439087500a3c010020080401232,0x5985c59841f716459795ac120480381306d69091698fe3b1204883e09165f6791ab038130b40e039690d80e91077056480c0300c02d838771dc770c15891d68,0xe04c130381b0380e9064b120481222912048166111642d0b5f816459799ad120480d9700c0308a0300c0300c0170381b928159256990e40120488d22712048,0xe009720d80203a47008021dd0b008021dc150100200a4c010040080201004010040c0040c0040c0020082d008028487742c771dc04010300900f0900e03969,0x4a12827058240902409c280a02779c3d0a0270442709c365c2495cc77554300c0300c22a878301dc305cc3084c775cc771dd550c00e06c0e1de4d0c0150c02d,0x130380e09c1c09c2709c161b1370384a1284a1284a1283d09c271b43d0f46c1b46d1284a8657509c2709de80a01404c685d427861741284a1284a1284a09c27,0x1a0684309c275dd5a09c2709c1509c4309c2709c275682709c2710c1510c430709f8742427c9f10c435d83d0f44310c9f0f49f09c2710c4309c2709c4310c16,0x6309c271b06318d7818c271b03d1786318c5e0f42709c6d0f43d1b06d18c6d18c6d0f42710c4309c4309c2709c2709d5a0695a568275695a09c27569375681a,0x17d1785e26c155157c3749b26dea26daf178421082793c2709c6318c271b17a5e42709c6d1b06d18c631b41a09c151b015515791781a09c270542709e4e1b063,0x2489a2557d5f57c249442457c24090247e5eb6c03d57c2406a2409015040100f43d0f43d0f422088225fcdd8857f5f8dd1b0421089b26c4210a500686c1b17d,0x1a0681a1284a09c1a09c27600368a1800683609c36600270681a0697709d800d95f06a5206827068360683689c240f43d0f43d0f55f0681a93e4e0541557d5f,0x24591645909f58c9f59164591640f5630f43d27d6410d645884310c4310c438b18203c68608430684310c4310c4310c4310c438ad811284a1284a1284a10c43,0x1405014094d4006940089405002308d400558661584501405002208c227b422088235014060c2360c235014009d4009d40591645916459164591645916427e2f,0x1561811045403e8fa50140501400f4fa0f43d0f540501625014008d888c18908d8308c2208c2208c2360c9b088220882208d833e986089880882308c2709d40,0x1305c177b82709c2710c160444309c2709c3d0f43d0f43d10c3d0f42710c1610c3d0f43d09c1109c278d0240f43d0f43d501405014050022501408cc2450140,0x1f00f4280a04a1284a1284a1284a12817428a67bc2709c2709e3763c0f1a18f09c2709c2709c278d98e1284a1284a1284a09c4a12822044100898d8d58d26c9b,0x437cc1a9501a04410662486601a1b41a0681a0f46d07254911951284a1284a1284a1284a10c2210c437e93606c2403c0f9463b9402405c280a0280a2530f43d,0x44106664a6641a0681a0686d10c434d843])) n50_cfg n50_l7 n50_len7 rfl (by decide +kernel)
def n50_d8 : List (List Nat) := (n50_d8_0 ++ n50_d8_1)
theorem n50_l8 : LevelN true n50_T 8 n50_d8 := (LevelN_append n50_l8_0 n50_l8_1)
def n50_x8 := toC16 n50_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len8 : 116 = n50_d8.length := by decide +kernel
def n50_d9 := [[DP,EB,EW,GN,HY,IT,JU],[DP,EW,GN,HY,IT,JU],[CP,EW,GN,HY,IT,JU],[DW,EB,EW,GN,HY,IT,JU],[L,EB,EW,GN,HY,IT,JU],[DY,EB,EW,GN,HY,IT,JU],[G,EB,EW,GN,HY,IT,JU],[EB,GN,HY,IT,JU,KC],[EB,EW,FZ,GN,HY,IT,JU],[EB,EW,GC,GN,HY,IT,JU],[EB,EW,GC,HY,IT,JU],[N,EB,EW,GN,HY,IT,JU],[BA,EB,EW,HY,IT,JU],[EB,EW,GI,GN,HY,IT,JU],[I,EB,EW,GN,HY,IT,JU],[EB,EW,GN,HP,HY,IT,JU],[P,EB,EW,GN,HY,IT,JU],[EB,EW,GN,HR,HY,IT,JU],[J,EB,EW,GN,HY,IT,JU],[EB,EW,GN,HY,IK,IT,JU],[EB,EW,GN,HY,IT,JU,KN],[K,EB,EW,GN,HY,IT,JU],[T,EB,EW,GN,HY,IT,JU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l9 : LevelN true n50_T 9 n50_d9 :=
  levelStep_fast (nl := 116) (nx := n50_x8) (hintWords 1024 51 [0xa0740a0480a67c120480a678120480a6759c048120480a66c1a048120480a050120359a058120801202815054120801202813028120281f02812028120480a,0x1a007c0a02c0a0680a0340a0a40a1b40a0800a074280480a074280480a074280480a068280480a074140480d0480a050120346c080120286b080120286a02812,0x1a8068120501d051a71b0126986b0486a0481f0481a6941a690140a40d0a5a3034140a40d0a5a2034201b4201b41e0801a081a11b420050220806d0341f07c0a,0x14051b20501405014051b10506b1b06b1b1b01ac1a069af1b01405014051ae0501f07c6a6b41f1a80b02c1a1a814050140506c1a86b1a9ac049ab049aa6a412,0x1a069b61b414050140511f47c136d51f04c0c0301a04c14050140506d04d1e04c1d04c1d04c1d04c1a04c14074141b4131b41304c1304c13069b4069b305014,0x60480804c12021b901812020140181202016020120201502012020130181702017018120201204806069b8069b7050140501405014050144786d4786d0791e,0x810c0809538029bc4e00a02006018080340a0a40a0204310c080180a0180a0480804806068120181d0180a018120280810c060200602806029bb01812021ba,0x60500d048066f816048270480605415048270480605c0a048064e40a05c060481201806020060202903429034080180602043020430201e02008021bd02043,0x13d018060280d02829028270282009c06028060d41a04806048060480606806028060480a0180a018270180a0180a70035048066fc350480604c120181a03412,0x121a41201c1504c120281201c684f8120281201c120480a01835018350d40d0a4350a4060180d0d4270802706827018060682708027080270d539029c14e435,0x70480a0741213c4f0d4350281d0340a03412028201a4690280a0280a02813048077103504807068350480770c0d048070500d0480770816048690480705415,0xa0480a04812028070d43501c070344d01c4d0d435034071a46901c1e1a4351a5c60946913469034074f80a7153e01d430d4350280d0284d028251a46902812,0xa13c0a13c0a0740d0280d0480a0800a0800a0280a0280a04c1213dc813c120281a13c12029c703412028140341202816080120281508012028130281202947,0x8313dcc72c4f13c0d0a40d0a40d0a40d0806d0804f078201b4207286d080220800d13d47029c951c0a5240a51c0a0340a0a40a1b40a0800a0741213c1213c12,0x75774757707576c7576875764757601575c157581575415751d3055d2055d1740151d47573c7673876734767247671476704766f1b51d8751d5ad6807605415,0x90540904c080a00d0a00d0202709c080500d05005015ae0506d034080140502013020120141301412020090342802415054157980e795e478de2785e077dde,0x50500805014015e901416021e801416021e7020160201a02016020140580505014020250540973c1502408024270200d024050241602009054090201602013,0x6d0f43c0f46c1b4160206d10c6d10c1602013020120f4130f412020091b43d024270202702005034050340809c0502005058080540502015020080201602016,0x160206c0f014020140f016020160580809415025d0054090200909c081b0090f0090580805409054090580805c0804c0905c0904c080f46d0f4250202709c08,0x191b4157b427020277b0080f06c0f0250202709c0805443058080544305808054150580805808068160206c10c9b0209b10c16021eb09416021ea0941602015,0x1a26c1a7bc167b816054150546c26c9b058190641574419054100401a0541926c9b05410054190586d7286d7186d0681a6f5b61b49b26daf684161b46d0586d,0x97dc43058087d84305808068160201a10c140201410c1602019058160201702416020150241702012018130201301812021f5069f4069f37c89b7c49b7c09b,0x8068160201602016020430204302035054097481502408018060201a0243c0240802409020061b4060d408018060201a0183c0181a0680810c06020061b406,0x1e4501a0681e07914449126c01e05415054150541505415064150541544912054150441505415054150541a01808019f8020350683c0d408018060204302043,0x6d13c4d13c6c1b4081a4690201301c1213c1313c1201c091b44f0241a7f01a7ed127e9127e51206912068150541574c15054110441a05415449120551407914,0x6c1341401c141341601c160580801c15025d4054070200909c081b00913409058080241502408058070541604c091a0160540904c0701c4f13c070202709c08,0x904c080486904c0804c690480801c0809c0701c4d134070202709c080580705808054161a4150200802016020690206902015058077f408058070680805807,0x691b43d1a40809c270206d0f43c0f46c1b416020691b469020091b43d02415058697f8080580806808058081b06905008050690580805816020130241602015,0x280342702027020691b03c1a40809c27020150586905869058080540802008058081b06902069058081a415025d5054090200909c081b0090f0090200902408,0x8628240200d0f03c034170201329817298130200810c430202803428034080342802014034140340d6c4146880d04c080480d04c0d048080204310c080a00d,0x3c034140201a034140503c0682507008068257fc0805014020140680d10c0810c0806808020080680810c0810c08054080580806808058080958b299d862ca6,0xd0180d8083506806804350680605014018140680d80016068270680605415068270580605c3c068066303c05c060480604c0604c060480609408094080f00d,0x3509c2209c1a09c060181a09c0d09c2209c35630a67658c0d590018060f00d0f03c034270882209c06034060d40601806018140180d01814034060340609c06,0x691a4a601c0d0a0070a0350d40d0500d0500d035b2051a30341301c12034130341201c281a4690342803428034060d4060d4350343c0d4140503c050060680d,0x204034071a46901df91a4351a5f009469134690341501c161a4151a41601c07644a67699101d920d4352980d1344d0359101c15644132986880d912981301c25,0x161341503415134160341313593035931341303412034130341303412034070d43501c1401e04034140504d134350d40d0501401e050d41a01c1a0d5ff01c14,0x1db64c4d65194068a60344d1340d1b022088a60a00d0a00d0a00d0a00d0500d0340d0500d0a00d0a00d0a00d0a00d05014136061341a0341a1341c034148100d,0x4f04c4f048076dc4f1344f6cda40204310c0813c1b13c24136070684d0501413414136040344d0344d0344d1b022135fa0881a089f11b00d1344d0344d64ca6,0x710c0810c0806c0706c2477dde06c1b01d760203506c350201701c1506c1309017820170901301c1b1344d0900810c430200713c4f01c080d4350201301c12,0x60d81a01c1c0220a068350681a01c1c0700801c4d13407020350d408050078244d0504d7fc0701c0810c077ec087e008021f37c9ec0201501c160201502016,0x60680605c250d5960d9e06583503806018250691d4743609c3665c2704c060480604c0604806019cb01835018060180606806474060681a019970182701996,0x6068358281a0d4144741a018140181a094350691d0d51d01806094150681509c160181a01a0b0681609c3509c2509c1a09c060181a09c1a09d1d09d9609417,0x430203d5c83d0901a0683506c1c0220c0d414020140d41c020160201c0201502016020130d417020170d413020120d413020130d4120201a070350681a0181a,0x4302043021fc02008021f40204302043021720d572091e2785725c835020350d4085c83c0f0240204310c080d5cc0f435020350d4086e03d0f03d6d1a502043,0x141341a01e0d0581a09c1a01c150541a09c1601c1705c1a0d81a01c685a01a0d81701c120181301c130181201c1c0683506835070080d6070f035020350d408,0x1680d9e35a0074dd370181a018250684d1343609c691a42701c4f01807018060180606806134060681a0186901827019680183606c1a01c1a068060684d05007,0x1c06835068060680701c4d13407134060182501c271a4070682706806019f5069ed09c6909c6909c07]) n50_cfg n50_l8 n50_len8 rfl (by decide +kernel)
def n50_x9 := toC16 n50_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len9 : 23 = n50_d9.length := by decide +kernel
def n50_d10 := [[EB,EW,GN,HY,IT,JU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l10 : LevelN true n50_T 10 n50_d10 :=
  levelStep_fast (nl := 23) (nx := n50_x9) (hintWords 512 56 [0xa6a42ba80ae9f4c15d285749a30a85029a20c0602ba10c0542e170c05430140a0542a150a8543ba00ee7c3b9e0ee77381d0a053379a0e8542a1e0a8603a15,0x361afd76b429ac0a6ac29aa]) n50_cfg n50_l9 n50_len9 rfl (by decide +kernel)
def n50_x10 := toC16 n50_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len10 : 1 = n50_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 11 :=
  lowSearch n50_B n50_l10 (by decide +kernel)

def raw : Nat := 5764702078735509196
def wit : Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.and, [5, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [12, 9]⟩, ⟨.not, [11]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [17, 16]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n50_T) (V := 13) (p0 := 2) (p1 := 50) (p2 := 62) (p3 := 63)
    (by decide +kernel) (by decide +kernel) n50_B n50_L h hlt
end PEqualNP.Outside.V_meta_127841__k13
theorem PEqualNP.Outside.V_meta_127841__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5764702078735509196 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5764702078735509196 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127841__k13.upper, PEqualNP.Outside.V_meta_127841__k13.lower⟩
