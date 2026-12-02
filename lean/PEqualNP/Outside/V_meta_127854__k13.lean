import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127854__k13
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
def B : Nat := 0xcccccccc
def C : Nat := 0xf0f0f0f0
def D : Nat := 0xff00ff00
def E : Nat := 0xffff0000
def F : Nat := 0xaaaa0000aaaa
def G : Nat := 0xaaaaaaaaaaaa
def H : Nat := 0xcccccccccccc
def I : Nat := 0xa000a000a000a
def J : Nat := 0x88008800aa00aa
def K : Nat := 0xaa00aa00aa00aa
def L : Nat := 0xaa00aaaaaaaaaa
def M : Nat := 0xae00ae00ae00ae
def N : Nat := 0xcc00cc00cc00cc
def O : Nat := 0xcc00cccccccccc
def P : Nat := 0xf000f000f000f0
def Q : Nat := 0xf800f800f800f8
def R : Nat := 0xfa00fa00fa00fa
def S : Nat := 0xff000000ff0000
def T : Nat := 0xff00ff00000000
def U : Nat := 0x20a020a020a020a
def V : Nat := 0x2aa02aa02aa02aa
def X : Nat := 0x300030003000300
def Y : Nat := 0x302030203020302
def Z : Nat := 0x330033003300330
def AA : Nat := 0x333033300000000
def AB : Nat := 0x3aa03aa03aa03aa
def AC : Nat := 0x3f003f003f003f0
def AD : Nat := 0x500050005000500
def AE : Nat := 0x550055005500550
def AF : Nat := 0x5aa05aa05aa05aa
def AG : Nat := 0x5f005f005f005f0
def AH : Nat := 0x700070007000700
def AI : Nat := 0x808080808080808
def AJ : Nat := 0x80a080a080a080a
def AK : Nat := 0x888088808880888
def AL : Nat := 0x8aa08aa08aa08aa
def AM : Nat := 0xa000a000a000a00
def AN : Nat := 0xa020a020a020a02
def AO : Nat := 0xa0a0a0a0a0a0a0a
def AP : Nat := 0xaa00aa00aa00aa0
def AQ : Nat := 0xaaa0aaa0aaa0aaa
def AR : Nat := 0xace0ace0ace0ace
def AS : Nat := 0xaf00af00af00af0
def AT : Nat := 0xb000b000b000b00
def AU : Nat := 0xb0a0b0a0b0a0b0a
def AV : Nat := 0xc000c000c000c00
def AW : Nat := 0xc040c040c040c04
def AX : Nat := 0xc080c080c080c08
def AY : Nat := 0xc0c0c0c0c0c0c0c
def AZ : Nat := 0xc0ccccc0c0ccccc
def BA : Nat := 0xc0e0c0e0c0e0c0e
def BB : Nat := 0xcaa0caa0caa0caa
def BC : Nat := 0xcae0cae0cae0cae
def BD : Nat := 0xcc00cc00cc00cc0
def BE : Nat := 0xccc0ccc0ccc0ccc
def BF : Nat := 0xcf00cf00cf00cf0
def BG : Nat := 0xe0a0e0a0e0a0e0a
def BH : Nat := 0xe0e0e0e0e0e0e0e
def BI : Nat := 0xeee0eee0eee0eee
def BJ : Nat := 0xf000f000f000f00
def BK : Nat := 0xf0a0f0a0f0a0f0a
def BL : Nat := 0xfaa0faa0faa0faa
def BM : Nat := 0xff00ff00ff00ff0
def BN : Nat := 0xfff00000fff0000
def BO : Nat := 0xfff0fff00000000
def BP : Nat := 0x1300130013001300
def BQ : Nat := 0x2222222200000000
def BR : Nat := 0x2222222222222222
def BS : Nat := 0x22222222aaaaaaaa
def BT : Nat := 0x2222aaaa2222aaaa
def BU : Nat := 0x22aa22aa22aa22aa
def BV : Nat := 0x2300230023002300
def BW : Nat := 0x2a002a002a002a00
def BX : Nat := 0x2a2a2a2a2a2a2a2a
def BY : Nat := 0x3000300030003000
def BZ : Nat := 0x3030303030303030
def CA : Nat := 0x30303030f0f0f0f0
def CB : Nat := 0x30f030f030f030f0
def CC : Nat := 0x3232323232323232
def CD : Nat := 0x32fa32fa32fa32fa
def CE : Nat := 0x3300330033003300
def CF : Nat := 0x3322330033223300
def CG : Nat := 0x3333000033330000
def CH : Nat := 0x33330000ffff0000
def CI : Nat := 0x3333333300000000
def CJ : Nat := 0x3333333330003000
def CK : Nat := 0x3333333333003300
def CL : Nat := 0x33ff000033ff0000
def CM : Nat := 0x33ff33ff00000000
def CN : Nat := 0x3f003f003f003f00
def CO : Nat := 0x3f2a3f2a3f2a3f2a
def CP : Nat := 0x3f3f3f3f00000000
def CQ : Nat := 0x40cc40cc40cc40cc
def CR : Nat := 0x4444444444444444
def CS : Nat := 0x44444444cccccccc
def CT : Nat := 0x4444cccc4444cccc
def CU : Nat := 0x444c444c444c444c
def CV : Nat := 0x44aa44aa44aa44aa
def CW : Nat := 0x44cc44cc44cc44cc
def CX : Nat := 0x44f444f444f444f4
def CY : Nat := 0x4c004c004c004c00
def CZ : Nat := 0x4c444c444c444c44
def DA : Nat := 0x4c4c4c4c4c4c4c4c
def DB : Nat := 0x4ccc4ccc4ccc4ccc
def DC : Nat := 0x4cee4cee4cee4cee
def DD : Nat := 0x4cf44cf44cf44cf4
def DE : Nat := 0x4f444f444f444f44
def DF : Nat := 0x5050505050505050
def DG : Nat := 0x50dc50dc50dc50dc
def DH : Nat := 0x50f050f050f050f0
def DI : Nat := 0x5100510051005100
def DJ : Nat := 0x5150515051505150
def DK : Nat := 0x5400540054005400
def DL : Nat := 0x5450545054505450
def DM : Nat := 0x5500550055005500
def DN : Nat := 0x5500ff005500ff00
def DO : Nat := 0x5550555055505550
def DP : Nat := 0x55f055f055f055f0
def DQ : Nat := 0x55ff55ff00000000
def DR : Nat := 0x565a565a565a565a
def DS : Nat := 0x56aa56aa56aa56aa
def DT : Nat := 0x595a595a595a595a
def DU : Nat := 0x59aa59aa59aa59aa
def DV : Nat := 0x5af05af05af05af0
def DW : Nat := 0x5c545c545c545c54
def DX : Nat := 0x5d005d005d005d00
def DY : Nat := 0x5d0c5d0c5d0c5d0c
def DZ : Nat := 0x5f005f005f005f00
def EA : Nat := 0x7070707050507070
def EB : Nat := 0x7070707070707070
def EC : Nat := 0x70f070f070f070f0
def ED : Nat := 0x7300730073007300
def EE : Nat := 0x7350735073507350
def EF : Nat := 0x7700770077007700
def EG : Nat := 0x7770777077707770
def EH : Nat := 0x7777000077770000
def EI : Nat := 0x7777777700000000
def EJ : Nat := 0x80aa80aa80aa80aa
def EK : Nat := 0x8800880088008800
def EL : Nat := 0x88008800aa00aa00
def EM : Nat := 0x88008800aaaaaaaa
def EN : Nat := 0x8800aa008800aa00
def EO : Nat := 0x8800aaaa8800aaaa
def EP : Nat := 0x8880888088808880
def EQ : Nat := 0x8888888800000000
def ER : Nat := 0x8888888888888888
def ES : Nat := 0x88888888aaaa8888
def ET : Nat := 0x88888888aaaaaaaa
def EU : Nat := 0x88888888ffff8888
def EV : Nat := 0x8888aaaa0000aaaa
def EW : Nat := 0x8888aaaa8888aaaa
def EX : Nat := 0x88f888f888f888f8
def EY : Nat := 0x8a0a8a0a8a0a8a0a
def EZ : Nat := 0x8a8a8a8a8a8a8a8a
def FA : Nat := 0x8c008c008c008c00
def FB : Nat := 0x8c0c8c0c8c0c8c0c
def FC : Nat := 0x8c888c888c888c88
def FD : Nat := 0x8c8c8c8c8c8c8c8c
def FE : Nat := 0x8f888f888f888f88
def FF : Nat := 0xa000a000a000a000
def FG : Nat := 0xa00aa00aa00aa00a
def FH : Nat := 0xa0a0a0a0a0a0a0a0
def FI : Nat := 0xa0a8a0a8a0a8a0a8
def FJ : Nat := 0xa0aaa0aaa0aaa0aa
def FK : Nat := 0xa0eca0eca0eca0ec
def FL : Nat := 0xa0f0a0f0a0f0a0f0
def FM : Nat := 0xa200a200a200a200
def FN : Nat := 0xa2a0a2a0a2a0a2a0
def FO : Nat := 0xa2a2a2a2a2a2a2a2
def FP : Nat := 0xa3a0a3a0a3a0a3a0
def FQ : Nat := 0xa3aaa3aaa3aaa3aa
def FR : Nat := 0xa4a4a4a4a4a4a4a4
def FS : Nat := 0xa5a0a5a0a5a0a5a0
def FT : Nat := 0xa5aaa5aaa5aaa5aa
def FU : Nat := 0xa800a800a800a800
def FV : Nat := 0xa8a0a8a0a8a0a8a0
def FW : Nat := 0xa8a8a8a8a8a8a8a8
def FX : Nat := 0xaa00aa00aa00aa00
def FY : Nat := 0xaa00aa00aaaaaaaa
def FZ : Nat := 0xaa00aaaaaa00aaaa
def GA : Nat := 0xaa08aa08aa08aa08
def GB : Nat := 0xaa0aaa0aaa0aaa0a
def GC : Nat := 0xaa22aa22aa00aa00
def GD : Nat := 0xaa22aa22aa22aa22
def GE : Nat := 0xaa88aa88aa88aa88
def GF : Nat := 0xaaa0aaa0aaa0aaa0
def GG : Nat := 0xaaaa0000aaaa0000
def GH : Nat := 0xaaaa888888888888
def GI : Nat := 0xaaaaaaaa00000000
def GJ : Nat := 0xaaaaaaaa0000aaaa
def GK : Nat := 0xaaaaaaaa00aa00aa
def GM : Nat := 0xaaaaaaaa22222222
def GN : Nat := 0xaaaaaaaa88888888
def GO : Nat := 0xaaaaaaaaaa00aa00
def GP : Nat := 0xaaaaaaaaaaaaaaaa
def GQ : Nat := 0xaaccaaccaaccaacc
def GR : Nat := 0xab00ab00ab00ab00
def GS : Nat := 0xac0aac0aac0aac0a
def GT : Nat := 0xaca0aca0aca0aca0
def GU : Nat := 0xacaaacaaacaaacaa
def GV : Nat := 0xacacacacacacacac
def GW : Nat := 0xae00ae00ae00ae00
def GX : Nat := 0xae0cae0cae0cae0c
def GY : Nat := 0xaeaeaeaeaeaeaeae
def GZ : Nat := 0xaf00af00af00af00
def HA : Nat := 0xaf0aaf0aaf0aaf0a
def HB : Nat := 0xafa0afa0afa0afa0
def HC : Nat := 0xafaaafaaafaaafaa
def HD : Nat := 0xb0b0b0b0b0b0b0b0
def HE : Nat := 0xb300b300b300b300
def HF : Nat := 0xb3a0b3a0b3a0b3a0
def HG : Nat := 0xb3aab3aab3aab3aa
def HH : Nat := 0xbb00bb00bb00bb00
def HI : Nat := 0xbb33bb33aa00aa00
def HJ : Nat := 0xbbb0bbb0bbb0bbb0
def HK : Nat := 0xc0c0c0c0c0c0c0c0
def HL : Nat := 0xc0c4c0c4c0c4c0c4
def HM : Nat := 0xc0ccc0ccc0ccc0cc
def HN : Nat := 0xc0eac0eac0eac0ea
def HO : Nat := 0xc0f0c0f0c0f0c0f0
def HP : Nat := 0xc444c444c444c444
def HQ : Nat := 0xc4c4c4c4c4c4c4c4
def HR : Nat := 0xcacacacacacacaca
def HS : Nat := 0xcc00cc00cc00cc00
def HT : Nat := 0xcc00cc00eeaaeeaa
def HU : Nat := 0xcc00cc00ff00ff00
def HV : Nat := 0xcc00eeaacc00eeaa
def HW : Nat := 0xcc08cc08cc08cc08
def HX : Nat := 0xcc0ccc0ccc0ccc0c
def HY : Nat := 0xcc44cc44cc44cc44
def HZ : Nat := 0xcc88cc88cc88cc88
def IA : Nat := 0xccaaccaaccaaccaa
def IB : Nat := 0xccc0ccc0ccc0ccc0
def IC : Nat := 0xccc4ccc4ccc4ccc4
def ID : Nat := 0xcccc0000cccc0000
def IE : Nat := 0xcccccccc00000000
def IF : Nat := 0xcccccccc0000cccc
def IG : Nat := 0xcccccccc00cc00cc
def IH : Nat := 0xcccccccc0c0c0c0c
def II : Nat := 0xcccccccc44444444
def IJ : Nat := 0xcccccccccccccccc
def IK : Nat := 0xcccccccceeeeeeee
def IL : Nat := 0xccccccccfcfcfcfc
def IM : Nat := 0xccccccccffffcccc
def IN : Nat := 0xcccceeee0000aaaa
def IO : Nat := 0xcceecceecceeccee
def IP : Nat := 0xccffccccccffcccc
def IQ : Nat := 0xccffccffcccccccc
def IR : Nat := 0xce0ace0ace0ace0a
def IS : Nat := 0xcf00cf00cf00cf00
def IT : Nat := 0xcfcccfcc0f000f00
def IU : Nat := 0xcfcfcfcf00000000
def IV : Nat := 0xd500d500d500d500
def IW : Nat := 0xd5c0d5c0d5c0d5c0
def IX : Nat := 0xdc50dc50dc50dc50
def IY : Nat := 0xdcdcdcdcdcdcdcdc
def IZ : Nat := 0xdcf0dcf0dcf0dcf0
def JA : Nat := 0xdddddddd00000000
def JB : Nat := 0xe0a0e0a0e0a0e0a0
def JC : Nat := 0xe0e0e0e0e0e0e0e0
def JD : Nat := 0xeac0eac0eac0eac0
def JE : Nat := 0xeaeaeaeaeaeaeaea
def JF : Nat := 0xec00ec00ec00ec00
def JG : Nat := 0xeca0eca0eca0eca0
def JH : Nat := 0xece4ece4ece4ece4
def JI : Nat := 0xecececececececec
def JJ : Nat := 0xeceeeceeeceeecee
def JK : Nat := 0xee00ee00ee00ee00
def JL : Nat := 0xeeaacc00eeaacc00
def JM : Nat := 0xeeaaeeaaeeaaeeaa
def JN : Nat := 0xeeeeccccaaaa0000
def JO : Nat := 0xeeeecccceeeecccc
def JP : Nat := 0xeeeeeeeecccccccc
def JQ : Nat := 0xeeeeeeeeeeeeeeee
def JR : Nat := 0xf000f000f000f000
def JS : Nat := 0xf000f000f0f0f0f0
def JT : Nat := 0xf000f0f0f000f0f0
def JU : Nat := 0xf030f030f000f000
def JV : Nat := 0xf050f050f050f050
def JW : Nat := 0xf0a0f0a0f0a0f0a0
def JX : Nat := 0xf0c0f0c0f0c0f0c0
def JY : Nat := 0xf0f00000f0f00000
def JZ : Nat := 0xf0f0f0f000000000
def KA : Nat := 0xf0f0f0f0f000f000
def KB : Nat := 0xf0f0f0f0f0f0f0f0
def KC : Nat := 0xf0faf0faf0faf0fa
def KD : Nat := 0xf0fcf0fcf0fcf0fc
def KE : Nat := 0xf222f222f222f222
def KF : Nat := 0xf2f2f2f2f2f2f2f2
def KG : Nat := 0xf2faf2faf2faf2fa
def KH : Nat := 0xf300f300f300f300
def KI : Nat := 0xf302f302f302f302
def KJ : Nat := 0xf333f33300000000
def KK : Nat := 0xf333f333f000f000
def KL : Nat := 0xf3a2f3a2f3a2f3a2
def KM : Nat := 0xf3f0f3f0f3f0f3f0
def KN : Nat := 0xf400f400f400f400
def KO : Nat := 0xf444f444f444f444
def KP : Nat := 0xf4f4f4f4f4f4f4f4
def KQ : Nat := 0xf500f500f500f500
def KR : Nat := 0xf50af50af50af50a
def KS : Nat := 0xf5a0f5a0f5a0f5a0
def KT : Nat := 0xf5f0f5f0f5f0f5f0
def KU : Nat := 0xf700f700f700f700
def KV : Nat := 0xf7f0f7f0f7f0f7f0
def KW : Nat := 0xf800f800f800f800
def KX : Nat := 0xf888f888f888f888
def KY : Nat := 0xf888f888faaaf888
def KZ : Nat := 0xf8f0f8f0f8f0f8f0
def LA : Nat := 0xf8f8f8f8f8f8f8f8
def LB : Nat := 0xfa00fa00fa00fa00
def LC : Nat := 0xfa0afa0afa0afa0a
def LD : Nat := 0xfa32fa32fa32fa32
def LE : Nat := 0xfa50fa50fa50fa50
def LF : Nat := 0xfaaafaaafaaafaaa
def LG : Nat := 0xfaf0faf0faf0faf0
def LH : Nat := 0xfaf2faf2faf2faf2
def LI : Nat := 0xfafafafafafafafa
def LJ : Nat := 0xfbaafbaafbaafbaa
def LK : Nat := 0xfbf0fbf0fbf0fbf0
def LL : Nat := 0xfbfafbfafbfafbfa
def LM : Nat := 0xfc00fc00fc00fc00
def LN : Nat := 0xfc54fc54fc54fc54
def LO : Nat := 0xfca8fca8fca8fca8
def LP : Nat := 0xfcccfcccf000f000
def LQ : Nat := 0xfcccfcccfcccfccc
def LR : Nat := 0xfcf0fcf0fcf0fcf0
def LS : Nat := 0xfcf4fcf4fcf4fcf4
def LT : Nat := 0xfcf8fcf8fcf8fcf8
def LU : Nat := 0xfcfcccccfcfccccc
def LV : Nat := 0xfcfcfcfcf0f0f0f0
def LW : Nat := 0xfcfcfcfcfcfcfcfc
def LX : Nat := 0xfcfefcfefcfefcfe
def LY : Nat := 0xfeaafeaafeaafeaa
def LZ : Nat := 0xfefafefafefafefa
def MA : Nat := 0xff000000ff000000
def MB : Nat := 0xff00ff0000000000
def MC : Nat := 0xff00ff00ff00ff00
def MD : Nat := 0xff08ff08ff08ff08
def ME : Nat := 0xff0aff0aff0aff0a
def MF : Nat := 0xff0cff0cff0cff0c
def MG : Nat := 0xff33ff33ff00ff00
def MH : Nat := 0xff50ff50ff50ff50
def MI : Nat := 0xff55ff5500000000
def MJ : Nat := 0xff88ff88ff88ff88
def MK : Nat := 0xffaaff00ffaaff00
def ML : Nat := 0xffaaffaaffaaffaa
def MM : Nat := 0xffccffcc00000000
def MN : Nat := 0xffccffccffccffcc
def MO : Nat := 0xfff0fff0fff0fff0
def MP : Nat := 0xffff000000000000
def MQ : Nat := 0xffff0000ffff0000
def MR : Nat := 0xffff888888888888
def MS : Nat := 0xffffcccccccccccc
def MT : Nat := 0xffffccccffff0000
def MU : Nat := 0xfffff000fffff000
def MV : Nat := 0xffffffff00000000
def MW : Nat := 0xffffffff88888888
def MX : Nat := 0xffffffffcccccccc
def MY : Nat := 0xfffffffff000f000
def MZ : Nat := 0xffffffffff00ff00
def n0_T : Nat := 0xacacacacacacacac
def n0_R : List Nat := [0,1,2]
def n0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t :=
  mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [4,8,32,0x80]
def n0_QM : List Nat := [1,2,16,64]
def n0_C16 := toC16 n0_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 0 15 4 4 16 0x1111 0xffff n0_PM n0_QM n0_C16 [] := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_h : List Nat := []
def n0_d2 := [[GP,IJ,KB]]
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
def n1_T : Nat := 0xbcbcbcbcbcbcbcbc
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := []
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by simp [n1_Z]
def n1_C : List (Nat × List (Nat × Nat × Nat)) := []
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t :=
  mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [4,8,16,32,0x80]
def n1_QM : List Nat := [1,2,64]
def n1_C16 := toC16 n1_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 0 0 7 5 3 8 0x1249 0x7fff n1_PM n1_QM n1_C16 [] := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_h : List Nat := []
def n1_d1 := [[DA,KB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l1 : LevelN true n1_T 1 n1_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n1_cfg (LevelN_nil true n1_T 0) rfl rfl (by decide +kernel)
def n1_x1 := toC16 n1_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len1 : 1 = n1_d1.length := by decide +kernel
def n1_d2 := [[ER,IJ,KB],[CR,IJ,KB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l2 : LevelN true n1_T 2 n1_d2 :=
  levelStep_fast (nl := 1) (nx := n1_x1) (hintWords 2 512 [1]) n1_cfg n1_l1 n1_len1 rfl (by decide +kernel)
def n1_x2 := toC16 n1_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len2 : 2 = n1_d2.length := by decide +kernel
def n1_d3 := [[GP,IJ,KB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l3 : LevelN true n1_T 3 n1_d3 :=
  levelStep_fast (nl := 2) (nx := n1_x2) (hintWords 4 256 [0xe4]) n1_cfg n1_l2 n1_len2 rfl (by decide +kernel)
def n1_x3 := toC16 n1_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len3 : 1 = n1_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 4 :=
  lowSearch n1_B n1_l3 (by decide +kernel)
def n2_T : Nat := 0x606060606060606
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := []
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by simp [n2_Z]
def n2_C : List (Nat × List (Nat × Nat × Nat)) := []
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t :=
  mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [2,4]
def n2_QM : List Nat := [1,8,16,32,64,0x80]
def n2_C16 := toC16 n2_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 0 0 63 2 6 64 65 0xfff n2_PM n2_QM n2_C16 [] := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_h : List Nat := []
def n2_d1 := [[LI,LW],[AO,AY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l1 : LevelN true n2_T 1 n2_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n2_cfg (LevelN_nil true n2_T 0) rfl rfl (by decide +kernel)
def n2_x1 := toC16 n2_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len1 : 2 = n2_d1.length := by decide +kernel
def n2_d2 := [[GP,KB,LW],[AO,IJ,KB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l2 : LevelN true n2_T 2 n2_d2 :=
  levelStep_fast (nl := 2) (nx := n2_x1) (hintWords 2 512 [2]) n2_cfg n2_l1 n2_len1 rfl (by decide +kernel)
def n2_x2 := toC16 n2_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len2 : 2 = n2_d2.length := by decide +kernel
def n2_d3 := [[GP,IJ,KB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3 : LevelN true n2_T 3 n2_d3 :=
  levelStep_fast (nl := 2) (nx := n2_x2) (hintWords 4 256 [0xc6]) n2_cfg n2_l2 n2_len2 rfl (by decide +kernel)
def n2_x3 := toC16 n2_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len3 : 1 = n2_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 4 :=
  lowSearch n2_B n2_l3 (by decide +kernel)
def n3_T : Nat := 0x6e606e606e606e6
def n3_R : List Nat := [0,1,2,3]
def n3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_s0 : SliceProp true n3_R n3_T (0xaaaa,3,[3,1,2],true) :=
  mkSlice (w := 1) n3_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_s1 : SliceProp true n3_R n3_T (0xcccc,3,[3,0,2],true) :=
  mkSlice (w := 2) n3_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_s2 : SliceProp true n3_R n3_T (0xff,4,[2,0,1],false) :=
  mkSlice (w := 0) n3_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_s3 : SliceProp true n3_R n3_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n3_B n2_B n2_L (by decide +kernel)
def n3_Z : List SliceD := [(0xaaaa,3,[3,1,2],true),(0xcccc,3,[3,0,2],true),(0xff,4,[2,0,1],false),(0xff00,4,[0,1,2],false)]
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by
  simp only [n3_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n3_s0
  · exact n3_s1
  · exact n3_s2
  · exact n3_s3
def n3_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(1,[]),(2,[(0,0,2),(2,1,3)]),(2,[(0,0,1)]),(2,[]),(2,[(3,0,1)])]
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[],[0]],[1,2,5,6,7,9,10],[0,3,4,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t :=
  mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [2,4,32,64,0x80,0x200,0x400]
def n3_QM : List Nat := [1,8,16,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n3_C16 := toC16 n3_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 7 7 511 7 9 512 0x40201008040201 0x7fffffffffffffff n3_PM n3_QM n3_C16 [] := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_h : List Nat := [0,1,2,5,3,4,6]
def n3_d3 := [[BX,IJ,KB,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3 : LevelN true n3_T 3 n3_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [3]) n3_cfg (LevelN_nil true n3_T 2) rfl rfl (by decide +kernel)
def n3_x3 := toC16 n3_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len3 : 1 = n3_d3.length := by decide +kernel
def n3_d4 := [[ER,GP,IJ,KB,MC],[FH,GP,IJ,KB,MC],[AO,GP,IJ,KB,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l4 : LevelN true n3_T 4 n3_d4 :=
  levelStep_fast (nl := 1) (nx := n3_x3) (hintWords 16 128 [0x6504821]) n3_cfg n3_l3 n3_len3 rfl (by decide +kernel)
def n3_x4 := toC16 n3_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len4 : 3 = n3_d4.length := by decide +kernel
def n3_d5 := [[GP,IJ,KB,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l5 : LevelN true n3_T 5 n3_d5 :=
  levelStep_fast (nl := 3) (nx := n3_x4) (hintWords 16 128 [0x5020202c2b101019181217]) n3_cfg n3_l4 n3_len4 rfl (by decide +kernel)
def n3_x5 := toC16 n3_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len5 : 1 = n3_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 6 :=
  lowSearch n3_B n3_l5 (by decide +kernel)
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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 0 0 15 4 4 16 0x1111 0xffff n4_PM n4_QM n4_C16 [] := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_h : List Nat := []
def n4_d2 := [[GP,IJ,KB]]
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
def n5_T : Nat := 0x9898989898989898
def n5_R : List Nat := [0,1,2]
def n5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := []
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by simp [n5_Z]
def n5_C : List (Nat × List (Nat × Nat × Nat)) := []
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t :=
  mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [8,16,0x80]
def n5_QM : List Nat := [1,2,4,32,64]
def n5_C16 := toC16 n5_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 0 0 31 3 5 32 0x421 0x7fff n5_PM n5_QM n5_C16 [] := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_h : List Nat := []
def n5_d1 := [[CC,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l1 : LevelN true n5_T 1 n5_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n5_cfg (LevelN_nil true n5_T 0) rfl rfl (by decide +kernel)
def n5_x1 := toC16 n5_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len1 : 1 = n5_d1.length := by decide +kernel
def n5_d2 := [[GP,IJ,LI],[BZ,GP,IJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l2 : LevelN true n5_T 2 n5_d2 :=
  levelStep_fast (nl := 1) (nx := n5_x1) (hintWords 2 512 [0]) n5_cfg n5_l1 n5_len1 rfl (by decide +kernel)
def n5_x2 := toC16 n5_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len2 : 2 = n5_d2.length := by decide +kernel
def n5_d3 := [[GP,IJ,KB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l3 : LevelN true n5_T 3 n5_d3 :=
  levelStep_fast (nl := 2) (nx := n5_x2) (hintWords 4 256 [0x6c]) n5_cfg n5_l2 n5_len2 rfl (by decide +kernel)
def n5_x3 := toC16 n5_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len3 : 1 = n5_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 4 :=
  lowSearch n5_B n5_l3 (by decide +kernel)
def n6_T : Nat := 0xbebebebebebebebe
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[],[1]],[1,2,3,4,5,7],[0,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,4,8,16,32,0x80]
def n6_QM : List Nat := [1,64]
def n6_C16 := toC16 n6_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 3 6 2 4 0x555 0xfff n6_PM n6_QM n6_C16 [] := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_h : List Nat := []
def n6_d1 := [[CR,LI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l1 : LevelN true n6_T 1 n6_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n6_cfg (LevelN_nil true n6_T 0) rfl rfl (by decide +kernel)
def n6_x1 := toC16 n6_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len1 : 1 = n6_d1.length := by decide +kernel
def n6_d2 := [[GP,IJ,LI],[CR,GP,KB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l2 : LevelN true n6_T 2 n6_d2 :=
  levelStep_fast (nl := 1) (nx := n6_x1) (hintWords 2 512 [0]) n6_cfg n6_l1 n6_len1 rfl (by decide +kernel)
def n6_x2 := toC16 n6_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len2 : 2 = n6_d2.length := by decide +kernel
def n6_d3 := [[GP,IJ,KB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3 : LevelN true n6_T 3 n6_d3 :=
  levelStep_fast (nl := 2) (nx := n6_x2) (hintWords 4 256 [0xc6]) n6_cfg n6_l2 n6_len2 rfl (by decide +kernel)
def n6_x3 := toC16 n6_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len3 : 1 = n6_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 4 :=
  lowSearch n6_B n6_l3 (by decide +kernel)
def n7_T : Nat := 0xef60ef60ef60ef6
def n7_R : List Nat := [0,1,2,3]
def n7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s0 : SliceProp true n7_R n7_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n7_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s1 : SliceProp true n7_R n7_T (0xaaaa,4,[2,3,1],true) :=
  mkSlice (w := 1) n7_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s2 : SliceProp true n7_R n7_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n7_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s3 : SliceProp true n7_R n7_T (0xcccc,4,[2,3,0],true) :=
  mkSlice (w := 2) n7_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s4 : SliceProp true n7_R n7_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n7_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s5 : SliceProp true n7_R n7_T (0xff,4,[2,0,1],false) :=
  mkSlice (w := 0) n7_B n6_B n6_L (by decide +kernel)
def n7_Z : List SliceD := [(0x5555,3,[1,2,3],false),(0xaaaa,4,[2,3,1],true),(0x3333,3,[0,2,3],false),(0xcccc,4,[2,3,0],true),(0xf0f,4,[3,0,1],false),(0xff,4,[2,0,1],false)]
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by
  simp only [n7_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n7_s0
  · exact n7_s1
  · exact n7_s2
  · exact n7_s3
  · exact n7_s4
  · exact n7_s5
def n7_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(1,0,2)]),(2,[]),(4,[]),(3,[]),(5,[]),(1,[(1,0,2),(3,1,3)]),(1,[(1,1,2)]),(5,[(1,0,2)]),(3,[(3,0,2)]),(5,[(3,0,1)]),(4,[(3,0,1)])]
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[[],[0]],[1,2,4,5,6,7,9,10,11],[0,3,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [2,4,16,32,64,0x80,0x200,0x400,0x800]
def n7_QM : List Nat := [1,8,0x100,0x1000,0x2000,0x4000,0x8000]
def n7_C16 := toC16 n7_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 13 13 127 9 7 128 0x102040810204081 0x7fffffffffffffff n7_PM n7_QM n7_C16 [] := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_h : List Nat := [1,4,0,5,2,3,6,10,11,12,7,8,9]
def n7_d3 := [[Q,GP,IJ,KB],[AO,IJ,KD,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l3 : LevelN true n7_T 3 n7_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [7]) n7_cfg (LevelN_nil true n7_T 2) rfl rfl (by decide +kernel)
def n7_x3 := toC16 n7_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len3 : 2 = n7_d3.length := by decide +kernel
def n7_d4 := [[GP,IJ,KB,LA,MC],[GP,IJ,KB,MC,MJ],[K,GP,KB,LW,MC],[GP,IJ,KB,MC,ME],[AO,HQ,IJ,KB,MC],[AO,IJ,KB,MC,ME],[K,AY,GP,KB,MC],[GP,IJ,KB,KC,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l4 : LevelN true n7_T 4 n7_d4 :=
  levelStep_fast (nl := 2) (nx := n7_x3) (hintWords 32 102 [0x20009201434c218022]) n7_cfg n7_l3 n7_len3 rfl (by decide +kernel)
def n7_x4 := toC16 n7_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len4 : 8 = n7_d4.length := by decide +kernel
def n7_d5 := [[ER,GP,IJ,KB,MC],[GP,KB,LW,MC],[AO,GP,IJ,KB,MC],[AO,IJ,KB,MC],[K,GP,IJ,KB,MC],[GP,IJ,KB,MC,MO]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l5 : LevelN true n7_T 5 n7_d5 :=
  levelStep_fast (nl := 8) (nx := n7_x4) (hintWords 32 102 [0x242108ada96a2108a22c32080008854121001004010002100401306010046128421294a529484210a4289e2488a228884208832840108061305c1205a118421,0x108621884214651908008024231937802108401000240d02309421]) n7_cfg n7_l4 n7_len4 rfl (by decide +kernel)
def n7_x5 := toC16 n7_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len5 : 6 = n7_d5.length := by decide +kernel
def n7_d6 := [[GP,IJ,KB,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l6 : LevelN true n7_T 6 n7_d6 :=
  levelStep_fast (nl := 6) (nx := n7_x5) (hintWords 32 102 [0x312442dca62daae29011018107d0040140d]) n7_cfg n7_l5 n7_len5 rfl (by decide +kernel)
def n7_x6 := toC16 n7_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len6 : 1 = n7_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 7 :=
  lowSearch n7_B n7_l6 (by decide +kernel)
def n8_T : Nat := 0xaea0aea0aea0aea
def n8_R : List Nat := [0,1,2,3]
def n8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := []
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by simp [n8_Z]
def n8_C : List (Nat × List (Nat × Nat × Nat)) := []
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [2,8,32,64,0x80,0x200,0x800]
def n8_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n8_C16 := toC16 n8_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n8_PM n8_QM n8_C16 [] := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_h : List Nat := []
def n8_d3 := [[GP,IJ,KB,MC]]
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
def n9_T : Nat := 0x2c2c2c2c2c2c2c2c
def n9_R : List Nat := [0,1,2]
def n9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := []
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by simp [n9_Z]
def n9_C : List (Nat × List (Nat × Nat × Nat)) := []
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [4,8,32]
def n9_QM : List Nat := [1,2,16,64,0x80]
def n9_C16 := toC16 n9_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 0 0 31 3 5 32 0x421 0x7fff n9_PM n9_QM n9_C16 [] := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_h : List Nat := []
def n9_d1 := [[IJ,JC],[IY,KB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l1 : LevelN true n9_T 1 n9_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n9_cfg (LevelN_nil true n9_T 0) rfl rfl (by decide +kernel)
def n9_x1 := toC16 n9_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len1 : 2 = n9_d1.length := by decide +kernel
def n9_d2 := [[IJ,JQ,KB],[BR,IJ,KB],[FH,IJ,KB],[DF,IJ,KB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l2 : LevelN true n9_T 2 n9_d2 :=
  levelStep_fast (nl := 2) (nx := n9_x1) (hintWords 2 512 [2]) n9_cfg n9_l1 n9_len1 rfl (by decide +kernel)
def n9_x2 := toC16 n9_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len2 : 4 = n9_d2.length := by decide +kernel
def n9_d3 := [[GP,IJ,KB]]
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
def n10_T : Nat := 0x98b898b898b898b8
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s0 : SliceProp true n10_R n10_T (0xff,3,[0,2,1],false) :=
  mkSlice (w := 0) n10_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s1 : SliceProp true n10_R n10_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n10_B n5_B n5_L (by decide +kernel)
def n10_Z : List SliceD := [(0xff,3,[0,2,1],false),(0xff00,4,[0,1,2],false)]
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by
  simp only [n10_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n10_s0
  · exact n10_s1
def n10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(1,1,2)]),(1,[(3,1,2)])]
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[],[3,4,5,7,11,12,15],[0,1,2,6,8,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [8,16,32,0x80,0x800,0x1000,0x8000]
def n10_QM : List Nat := [1,2,4,64,0x100,0x200,0x400,0x2000,0x4000]
def n10_C16 := toC16 n10_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n10_PM n10_QM n10_C16 [] := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_h : List Nat := [0,1,2,3]
def n10_d4 := [[GP,IJ,KB,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l4 : LevelN true n10_T 4 n10_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x41e4]) n10_cfg (LevelN_nil true n10_T 3) rfl rfl (by decide +kernel)
def n10_x4 := toC16 n10_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len4 : 1 = n10_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 5 :=
  lowSearch n10_B n10_l4 (by decide +kernel)
def n11_T : Nat := 0x8ff88ff88ff88ff8
def n11_R : List Nat := [0,1,2,3]
def n11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s0 : SliceProp true n11_R n11_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n11_B n6_B n6_L (by decide +kernel)
def n11_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by
  simp only [n11_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n11_s0
def n11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[],[3,4,5,6,7,8,9,10,11,15],[0,1,2,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t :=
  mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x8000]
def n11_QM : List Nat := [1,2,4,0x1000,0x2000,0x4000]
def n11_C16 := toC16 n11_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n11_PM n11_QM n11_C16 [] := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_h : List Nat := [0]
def n11_d4 := [[GP,IJ,KB,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l4 : LevelN true n11_T 4 n11_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n11_cfg (LevelN_nil true n11_T 3) rfl rfl (by decide +kernel)
def n11_x4 := toC16 n11_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len4 : 1 = n11_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 5 :=
  lowSearch n11_B n11_l4 (by decide +kernel)
def n12_T : Nat := 0xbe00be00be00be
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s0 : SliceProp true n12_R n12_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n12_B n2_B n2_L (by decide +kernel)
def n12_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n12_s0
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[],[1,2,3,4,5,7],[0,6,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,4,8,16,32,0x80]
def n12_QM : List Nat := [1,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n12_C16 := toC16 n12_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 5 5 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n12_PM n12_QM n12_C16 [] := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_h : List Nat := [0,1,2,3,4]
def n12_d4 := [[GP,IJ,KB,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l4 : LevelN true n12_T 4 n12_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23440000]) n12_cfg (LevelN_nil true n12_T 3) rfl rfl (by decide +kernel)
def n12_x4 := toC16 n12_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len4 : 1 = n12_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 5 :=
  lowSearch n12_B n12_l4 (by decide +kernel)
def n13_T : Nat := 0xbefc3c00befc3c
def n13_R : List Nat := [0,1,2,3,4]
def n13_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,0,4),(3,6,14),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s0 : SliceProp true n13_R n13_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n13_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s1 : SliceProp true n13_R n13_T (0xaaaaaaaa,7,[1,2,4,3],false) :=
  mkSlice (w := 1) n13_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s2 : SliceProp true n13_R n13_T (0xcccccccc,5,[4,3,2,0],true) :=
  mkSlice (w := 2) n13_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s3 : SliceProp true n13_R n13_T (0xf0f0f0f0,5,[4,3,1,0],true) :=
  mkSlice (w := 4) n13_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s4 : SliceProp true n13_R n13_T (0xff00ff,5,[0,4,1,2],false) :=
  mkSlice (w := 0) n13_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s5 : SliceProp true n13_R n13_T (0x5555,4,[3,1,2],false) :=
  mkSlice (w := 0) n13_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s6 : SliceProp true n13_R n13_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n13_B n12_B n12_L (by decide +kernel)
def n13_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0xaaaaaaaa,7,[1,2,4,3],false),(0xcccccccc,5,[4,3,2,0],true),(0xf0f0f0f0,5,[4,3,1,0],true),(0xff00ff,5,[0,4,1,2],false),(0x5555,4,[3,1,2],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by
  simp only [n13_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n13_s0
  · exact n13_s1
  · exact n13_s2
  · exact n13_s3
  · exact n13_s4
  · exact n13_s5
  · exact n13_s6
def n13_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(2,[]),(3,[]),(0,[]),(1,[]),(1,[(0,0,1)]),(4,[]),(1,[(2,0,3)]),(5,[]),(1,[(2,1,3)])]
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[],[2,3,4,5,10,11,12,13,14,15,17,18,19,20,21,23],[0,1,6,7,8,9,16,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [4,8,16,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x100000,0x200000,0x800000]
def n13_QM : List Nat := [1,2,64,0x80,0x100,0x200,0x10000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n13_C16 := toC16 n13_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 10 10 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n13_PM n13_QM n13_C16 [] := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_h : List Nat := [3,0,1,2,8,4,6,5,7,9]
def n13_d7 := [[GP,IJ,KB,MC,MQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l7 : LevelN true n13_T 7 n13_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x80082008292610081716121543003333343332233113]) n13_cfg (LevelN_nil true n13_T 6) rfl rfl (by decide +kernel)
def n13_x7 := toC16 n13_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len7 : 1 = n13_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 8 :=
  lowSearch n13_B n13_l7 (by decide +kernel)
def n14_T : Nat := 0x2828282828282828
def n14_R : List Nat := [0,1,2]
def n14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := []
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by simp [n14_Z]
def n14_C : List (Nat × List (Nat × Nat × Nat)) := []
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [8,32]
def n14_QM : List Nat := [1,2,4,16,64,0x80]
def n14_C16 := toC16 n14_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 0 0 63 2 6 64 65 0xfff n14_PM n14_QM n14_C16 [] := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_h : List Nat := []
def n14_d1 := [[ER,FH],[AO,BR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l1 : LevelN true n14_T 1 n14_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n14_cfg (LevelN_nil true n14_T 0) rfl rfl (by decide +kernel)
def n14_x1 := toC16 n14_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len1 : 2 = n14_d1.length := by decide +kernel
def n14_d2 := [[ER,GP,KB],[AO,GP,IJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l2 : LevelN true n14_T 2 n14_d2 :=
  levelStep_fast (nl := 2) (nx := n14_x1) (hintWords 2 512 [2]) n14_cfg n14_l1 n14_len1 rfl (by decide +kernel)
def n14_x2 := toC16 n14_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len2 : 2 = n14_d2.length := by decide +kernel
def n14_d3 := [[GP,IJ,KB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l3 : LevelN true n14_T 3 n14_d3 :=
  levelStep_fast (nl := 2) (nx := n14_x2) (hintWords 4 256 [0x6c]) n14_cfg n14_l2 n14_len2 rfl (by decide +kernel)
def n14_x3 := toC16 n14_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len3 : 1 = n14_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 4 :=
  lowSearch n14_B n14_l3 (by decide +kernel)
def n15_T : Nat := 0xaeeaaeeaaeeaaeea
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s0 : SliceProp true n15_R n15_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n15_B n6_B n6_L (by decide +kernel)
def n15_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n15_s0
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(1,0,2)]),(0,[(3,0,2)])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[],[1,3,5,6,7,9,10,11,13,15],[0,2,4,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [2,8,32,64,0x80,0x200,0x400,0x800,0x2000,0x8000]
def n15_QM : List Nat := [1,4,16,0x100,0x1000,0x4000]
def n15_C16 := toC16 n15_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 5 5 63 10 6 64 0x41041041041041 0xfffffffffffffff n15_PM n15_QM n15_C16 [] := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_h : List Nat := [0,1,2,3,4]
def n15_d4 := [[GP,IJ,KB,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l4 : LevelN true n15_T 4 n15_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23440]) n15_cfg (LevelN_nil true n15_T 3) rfl rfl (by decide +kernel)
def n15_x4 := toC16 n15_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len4 : 1 = n15_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 5 :=
  lowSearch n15_B n15_l4 (by decide +kernel)
def n16_T : Nat := 0x88f8f88888f8f888
def n16_R : List Nat := [0,1,2,3,4]
def n16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s0 : SliceProp true n16_R n16_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n16_B n15_B n15_L (by decide +kernel)
def n16_Z : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],false)]
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n16_s0
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(0,1,3)]),(0,[(2,1,3)])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[],[3,7,11,12,13,14,15,19,20,21,22,23,27,31],[0,1,2,4,5,6,8,9,10,16,17,18,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [8,0x80,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x200000,0x400000,0x800000,0x8000000,0x80000000]
def n16_QM : List Nat := [1,2,4,16,32,64,0x100,0x200,0x400,0x10000,0x20000,0x40000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n16_C16 := toC16 n16_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 5 5 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n16_PM n16_QM n16_C16 [] := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_h : List Nat := [0,1,2,3,4]
def n16_d5 := [[GP,IJ,KB,MC,MQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l5 : LevelN true n16_T 5 n16_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x4688000]) n16_cfg (LevelN_nil true n16_T 4) rfl rfl (by decide +kernel)
def n16_x5 := toC16 n16_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len5 : 1 = n16_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 6 :=
  lowSearch n16_B n16_l5 (by decide +kernel)
def n17_T : Nat := 0xac00ac00ac00ac0
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s0 : SliceProp true n17_R n17_T (0xaaaa,4,[1,3,2],false) :=
  mkSlice (w := 1) n17_B n9_B n9_L (by decide +kernel)
def n17_Z : List SliceD := [(0xaaaa,4,[1,3,2],false)]
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n17_s0
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(3,0,2)]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[],[6,7,9,11],[0,1,2,3,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [64,0x80,0x200,0x800]
def n17_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n17_C16 := toC16 n17_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n17_PM n17_QM n17_C16 [] := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_h : List Nat := [0,1,2,3,4]
def n17_d4 := [[GP,IJ,KB,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l4 : LevelN true n17_T 4 n17_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x8d1000]) n17_cfg (LevelN_nil true n17_T 3) rfl rfl (by decide +kernel)
def n17_x4 := toC16 n17_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len4 : 1 = n17_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 5 :=
  lowSearch n17_B n17_l4 (by decide +kernel)
def n18_T : Nat := 0x3e3e3e3e3e3e3e3e
def n18_R : List Nat := [0,1,2]
def n18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
def n18_Z : List SliceD := []
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by simp [n18_Z]
def n18_C : List (Nat × List (Nat × Nat × Nat)) := []
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [2,4,8,16,32]
def n18_QM : List Nat := [1,64,0x80]
def n18_C16 := toC16 n18_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 0 0 7 5 3 8 0x1249 0x7fff n18_PM n18_QM n18_C16 [] := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_h : List Nat := []
def n18_d1 := [[IJ,KF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l1 : LevelN true n18_T 1 n18_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n18_cfg (LevelN_nil true n18_T 0) rfl rfl (by decide +kernel)
def n18_x1 := toC16 n18_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len1 : 1 = n18_d1.length := by decide +kernel
def n18_d2 := [[IJ,JQ,KB],[AO,IJ,KB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l2 : LevelN true n18_T 2 n18_d2 :=
  levelStep_fast (nl := 1) (nx := n18_x1) (hintWords 2 512 [1]) n18_cfg n18_l1 n18_len1 rfl (by decide +kernel)
def n18_x2 := toC16 n18_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len2 : 2 = n18_d2.length := by decide +kernel
def n18_d3 := [[GP,IJ,KB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l3 : LevelN true n18_T 3 n18_d3 :=
  levelStep_fast (nl := 2) (nx := n18_x2) (hintWords 4 256 [0x6c]) n18_cfg n18_l2 n18_len2 rfl (by decide +kernel)
def n18_x3 := toC16 n18_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len3 : 1 = n18_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 4 :=
  lowSearch n18_B n18_l3 (by decide +kernel)
def n19_T : Nat := 0xefa0efa0efa0efa
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s0 : SliceProp true n19_R n19_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n19_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s1 : SliceProp true n19_R n19_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n19_B n18_B n18_L (by decide +kernel)
def n19_Z : List SliceD := [(0x3333,3,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n19_s0
  · exact n19_s1
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(1,0,1)]),(1,[(2,0,1)])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800]
def n19_QM : List Nat := [1,4,0x100,0x1000,0x2000,0x4000,0x8000]
def n19_C16 := toC16 n19_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n19_PM n19_QM n19_C16 [] := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_h : List Nat := [0,1,2,3]
def n19_d4 := [[GP,IJ,KB,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l4 : LevelN true n19_T 4 n19_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x14e4]) n19_cfg (LevelN_nil true n19_T 3) rfl rfl (by decide +kernel)
def n19_x4 := toC16 n19_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len4 : 1 = n19_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 5 :=
  lowSearch n19_B n19_l4 (by decide +kernel)
def n20_T : Nat := 0x6e6e6e6e6e6e6e6e
def n20_R : List Nat := [0,1,2]
def n20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := []
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by simp [n20_Z]
def n20_C : List (Nat × List (Nat × Nat × Nat)) := []
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [2,4,8,32,64]
def n20_QM : List Nat := [1,16,0x80]
def n20_C16 := toC16 n20_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 0 0 7 5 3 8 0x1249 0x7fff n20_PM n20_QM n20_C16 [] := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_h : List Nat := []
def n20_d1 := [[FO,IJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l1 : LevelN true n20_T 1 n20_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n20_cfg (LevelN_nil true n20_T 0) rfl rfl (by decide +kernel)
def n20_x1 := toC16 n20_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len1 : 1 = n20_d1.length := by decide +kernel
def n20_d2 := [[FH,GP,IJ],[AO,GP,IJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l2 : LevelN true n20_T 2 n20_d2 :=
  levelStep_fast (nl := 1) (nx := n20_x1) (hintWords 2 512 [1]) n20_cfg n20_l1 n20_len1 rfl (by decide +kernel)
def n20_x2 := toC16 n20_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len2 : 2 = n20_d2.length := by decide +kernel
def n20_d3 := [[GP,IJ,KB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l3 : LevelN true n20_T 3 n20_d3 :=
  levelStep_fast (nl := 2) (nx := n20_x2) (hintWords 4 256 [0xe4]) n20_cfg n20_l2 n20_len2 rfl (by decide +kernel)
def n20_x3 := toC16 n20_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len3 : 1 = n20_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 4 :=
  lowSearch n20_B n20_l3 (by decide +kernel)
def n21_T : Nat := 0x1a1a1a1a1a1a1a1a
def n21_R : List Nat := [0,1,2]
def n21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
def n21_Z : List SliceD := []
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by simp [n21_Z]
def n21_C : List (Nat × List (Nat × Nat × Nat)) := []
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [2,8,16]
def n21_QM : List Nat := [1,4,32,64,0x80]
def n21_C16 := toC16 n21_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 0 0 31 3 5 32 0x421 0x7fff n21_PM n21_QM n21_C16 [] := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_h : List Nat := []
def n21_d1 := [[GP,HD],[JE,KB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l1 : LevelN true n21_T 1 n21_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n21_cfg (LevelN_nil true n21_T 0) rfl rfl (by decide +kernel)
def n21_x1 := toC16 n21_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len1 : 2 = n21_d1.length := by decide +kernel
def n21_d2 := [[GP,JQ,KB],[CR,GP,KB],[GP,HK,KB],[BZ,GP,KB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l2 : LevelN true n21_T 2 n21_d2 :=
  levelStep_fast (nl := 2) (nx := n21_x1) (hintWords 2 512 [2]) n21_cfg n21_l1 n21_len1 rfl (by decide +kernel)
def n21_x2 := toC16 n21_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len2 : 4 = n21_d2.length := by decide +kernel
def n21_d3 := [[GP,IJ,KB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l3 : LevelN true n21_T 3 n21_d3 :=
  levelStep_fast (nl := 4) (nx := n21_x2) (hintWords 4 256 [0xe4]) n21_cfg n21_l2 n21_len2 rfl (by decide +kernel)
def n21_x3 := toC16 n21_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len3 : 1 = n21_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 4 :=
  lowSearch n21_B n21_l3 (by decide +kernel)
def n22_T : Nat := 0x1aba1aba1aba1aba
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s0 : SliceProp true n22_R n22_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n22_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s1 : SliceProp true n22_R n22_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n22_B n0_B n0_L (by decide +kernel)
def n22_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xf0f0,3,[3,1,0],true)]
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n22_s0
  · exact n22_s1
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(1,[])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[],[1,3,4,5,7,9,11,12],[0,2,6,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [2,8,16,32,0x80,0x200,0x800,0x1000]
def n22_QM : List Nat := [1,4,64,0x100,0x400,0x2000,0x4000,0x8000]
def n22_C16 := toC16 n22_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n22_PM n22_QM n22_C16 [] := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_h : List Nat := [3,0,1,2]
def n22_d4 := [[GP,IJ,KB,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l4 : LevelN true n22_T 4 n22_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xff90]) n22_cfg (LevelN_nil true n22_T 3) rfl rfl (by decide +kernel)
def n22_x4 := toC16 n22_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len4 : 1 = n22_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 5 :=
  lowSearch n22_B n22_l4 (by decide +kernel)
def n23_T : Nat := 0x28a828a828a828a8
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,7,15)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s0 : SliceProp true n23_R n23_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n23_B n20_B n20_L (by decide +kernel)
def n23_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n23_s0
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[],[3,5,7,11,13],[0,1,2,4,6,8,9,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [8,32,0x80,0x800,0x2000]
def n23_QM : List Nat := [1,2,4,16,64,0x100,0x200,0x400,0x1000,0x4000,0x8000]
def n23_C16 := toC16 n23_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n23_PM n23_QM n23_C16 [] := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_h : List Nat := [0,1,2,3,4]
def n23_d4 := [[GP,IJ,KB,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4 : LevelN true n23_T 4 n23_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23440000]) n23_cfg (LevelN_nil true n23_T 3) rfl rfl (by decide +kernel)
def n23_x4 := toC16 n23_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len4 : 1 = n23_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 5 :=
  lowSearch n23_B n23_l4 (by decide +kernel)
def n24_T : Nat := 0x1818181818181818
def n24_R : List Nat := [0,1,2]
def n24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
def n24_Z : List SliceD := []
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by simp [n24_Z]
def n24_C : List (Nat × List (Nat × Nat × Nat)) := []
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [8,16]
def n24_QM : List Nat := [1,2,4,32,64,0x80]
def n24_C16 := toC16 n24_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 0 0 63 2 6 64 65 0xfff n24_PM n24_QM n24_C16 [] := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_h : List Nat := []
def n24_d2 := [[ER,JQ,KB],[GP,IJ,KF],[GP,HD,IJ],[GP,JI,KB],[BX,IJ,KB],[FW,IJ,KB],[CC,GP,KB],[AO,DF,IJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l2 : LevelN true n24_T 2 n24_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n24_cfg (LevelN_nil true n24_T 1) rfl rfl (by decide +kernel)
def n24_x2 := toC16 n24_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len2 : 8 = n24_d2.length := by decide +kernel
def n24_d3 := [[ER,GP,IJ,KB],[GP,IJ,JQ,KB],[BR,GP,IJ,KB],[FH,GP,IJ,KB],[GP,IJ,KB,LI],[AO,GP,IJ,KB],[BZ,GP,IJ,KB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l3 : LevelN true n24_T 3 n24_d3 :=
  levelStep_fast (nl := 8) (nx := n24_x2) (hintWords 16 128 [0xf76dc3a100]) n24_cfg n24_l2 n24_len2 rfl (by decide +kernel)
def n24_x3 := toC16 n24_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len3 : 7 = n24_d3.length := by decide +kernel
def n24_d4 := [[GP,IJ,KB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l4 : LevelN true n24_T 4 n24_d4 :=
  levelStep_fast (nl := 7) (nx := n24_x3) (hintWords 16 128 [0x6cbad5439210]) n24_cfg n24_l3 n24_len3 rfl (by decide +kernel)
def n24_x4 := toC16 n24_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len4 : 1 = n24_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 5 :=
  lowSearch n24_B n24_l4 (by decide +kernel)
def n25_T : Nat := 0x18b818b818b818b8
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s0 : SliceProp true n25_R n25_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n25_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s1 : SliceProp true n25_R n25_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n25_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s2 : SliceProp true n25_R n25_T (0xff,3,[0,2,1],false) :=
  mkSlice (w := 0) n25_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s3 : SliceProp true n25_R n25_T (0xff00,5,[0,1,2],false) :=
  mkSlice (w := 8) n25_B n24_B n24_L (by decide +kernel)
def n25_Z : List SliceD := [(0xaaaa,3,[1,2,3],false),(0xf0f0,3,[3,1,0],true),(0xff,3,[0,2,1],false),(0xff00,5,[0,1,2],false)]
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n25_s0
  · exact n25_s1
  · exact n25_s2
  · exact n25_s3
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[(0,0,1)]),(3,[(2,0,1)]),(3,[(0,0,2)]),(2,[]),(3,[]),(3,[(0,1,2)]),(3,[(3,1,2)])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[],[3,4,5,7,11,12],[0,1,2,6,8,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [8,16,32,0x80,0x800,0x1000]
def n25_QM : List Nat := [1,2,4,64,0x100,0x200,0x400,0x2000,0x4000,0x8000]
def n25_C16 := toC16 n25_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 9 9 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n25_PM n25_QM n25_C16 [] := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_h : List Nat := [6,0,1,5,2,3,4,7,8]
def n25_d5 := [[GP,IJ,KB,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l5 : LevelN true n25_T 5 n25_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x1661655665811706606501040302]) n25_cfg (LevelN_nil true n25_T 4) rfl rfl (by decide +kernel)
def n25_x5 := toC16 n25_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len5 : 1 = n25_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 6 :=
  lowSearch n25_B n25_l5 (by decide +kernel)
def n26_T : Nat := 0xace0ace0ace0ace0
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s0 : SliceProp true n26_R n26_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n26_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s1 : SliceProp true n26_R n26_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n26_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s2 : SliceProp true n26_R n26_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n26_B n0_B n0_L (by decide +kernel)
def n26_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xcccc,4,[0,2,3],false),(0xff00,3,[0,1,2],false)]
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n26_s0
  · exact n26_s1
  · exact n26_s2
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[(0,0,1)]),(1,[(3,0,1)]),(1,[]),(2,[]),(0,[])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[[]],[5,6,7,10,11,13,15],[0,1,2,3,4,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [32,64,0x80,0x400,0x800,0x2000,0x8000]
def n26_QM : List Nat := [1,2,4,8,16,0x100,0x200,0x1000,0x4000]
def n26_C16 := toC16 n26_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n26_PM n26_QM n26_C16 [] := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_h : List Nat := [2,4,3,1,0]
def n26_d3 := [[BE,GP,KB,MC],[HC,IJ,KB,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l3 : LevelN true n26_T 3 n26_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n26_cfg (LevelN_nil true n26_T 2) rfl rfl (by decide +kernel)
def n26_x3 := toC16 n26_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len3 : 2 = n26_d3.length := by decide +kernel
def n26_d4 := [[DF,IJ,KB,MC],[GP,IJ,JR,KB,MC],[BJ,GP,IJ,KB,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4 : LevelN true n26_T 4 n26_d4 :=
  levelStep_fast (nl := 2) (nx := n26_x3) (hintWords 8 170 [0x9aa244]) n26_cfg n26_l3 n26_len3 rfl (by decide +kernel)
def n26_x4 := toC16 n26_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len4 : 3 = n26_d4.length := by decide +kernel
def n26_d5 := [[GP,IJ,KB,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5 : LevelN true n26_T 5 n26_d5 :=
  levelStep_fast (nl := 3) (nx := n26_x4) (hintWords 8 170 [0xede49b4924a372c924492]) n26_cfg n26_l4 n26_len4 rfl (by decide +kernel)
def n26_x5 := toC16 n26_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len5 : 1 = n26_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 6 :=
  lowSearch n26_B n26_l5 (by decide +kernel)
def n27_T : Nat := 0x6a006a006a006a0
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n27_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s1 : SliceProp true n27_R n27_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n27_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s2 : SliceProp true n27_R n27_T (0xcccc,5,[0,2,3],false) :=
  mkSlice (w := 2) n27_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s3 : SliceProp true n27_R n27_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n27_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s4 : SliceProp true n27_R n27_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n27_B n2_B n2_L (by decide +kernel)
def n27_Z : List SliceD := [(0xaaaa,4,[2,1,3],false),(0x3333,4,[0,2,3],false),(0xcccc,5,[0,2,3],false),(0xf0f,4,[3,0,1],false),(0xff00,4,[0,1,2],false)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n27_s0
  · exact n27_s1
  · exact n27_s2
  · exact n27_s3
  · exact n27_s4
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[(1,1,2)]),(4,[(2,1,2)]),(4,[]),(0,[]),(2,[]),(3,[]),(2,[(2,0,1)]),(4,[(2,0,2)]),(2,[(2,0,1),(2,2,3)]),(0,[(3,0,1)]),(1,[(2,0,1)]),(4,[(2,0,2),(2,1,2)]),(2,[(0,0,2)]),(2,[(0,0,2),(1,1,3)]),(3,[(0,0,1)]),(1,[(0,0,2)]),(0,[(0,1,2)]),(3,[(0,0,1),(0,0,2)]),(0,[(0,1,2),(1,0,3)]),(1,[]),(3,[(2,0,2)]),(0,[(3,0,1),(2,2,3)]),(3,[(0,0,2)]),(2,[(3,1,2)]),(0,[(1,0,1)]),(2,[(1,0,1)]),(4,[(1,0,2)]),(0,[(3,1,2)]),(2,[(3,0,2)]),(2,[(0,0,1)]),(1,[(0,0,1)]),(1,[(2,0,2)]),(1,[(0,0,1),(0,0,2)]),(1,[(0,0,2),(0,0,1)]),(3,[(0,0,2),(0,0,1)]),(4,[(1,1,2),(1,0,2)]),(2,[(2,0,2)]),(4,[(2,1,2),(2,0,2)]),(3,[(2,0,1)]),(3,[(2,0,2),(2,0,1)]),(3,[(2,0,1),(2,0,2)]),(2,[(3,0,1)]),(4,[(1,0,2),(1,1,2)]),(1,[(2,0,2),(2,0,1)]),(2,[(0,0,1),(1,0,1)]),(2,[(0,1,2),(2,0,3)]),(1,[(2,0,1),(2,0,2)]),(2,[(1,0,1),(0,0,1)]),(2,[(0,1,2)]),(2,[(2,0,1),(1,2,3)]),(2,[(3,0,1),(1,2,3)]),(2,[(3,0,1),(2,2,3)]),(2,[(0,0,2),(2,1,3)]),(2,[(1,1,2)]),(2,[(1,1,2),(0,0,3)]),(2,[(1,0,2)]),(2,[(1,0,2),(3,1,3)]),(2,[(1,0,2),(0,1,3)]),(2,[(2,0,2),(3,0,2)]),(2,[(1,1,2),(3,0,3)]),(2,[(3,1,2),(2,1,2)]),(2,[(2,1,2)]),(2,[(0,1,2),(1,0,3)]),(2,[(2,1,2),(3,1,2)])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[[]],[5,7,9,10],[0,1,2,3,4,6,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [32,0x80,0x200,0x400]
def n27_QM : List Nat := [1,2,4,8,16,64,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n27_C16 := toC16 n27_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 64 64 4095 4 12 4096 0x1001001001 0xffffffffffff n27_PM n27_QM n27_C16 [] := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_h : List Nat := [2,3,19,4,5,1,0,16,9,7,22,14,20,10,11,27,6,18,15,12,26,23,24,21,30,29,48,13,8,17,31]
def n27_d1 := [[GP,GS],[GB,GU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l1 : LevelN true n27_T 1 n27_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n27_cfg (LevelN_nil true n27_T 0) rfl rfl (by decide +kernel)
def n27_x1 := toC16 n27_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len1 : 2 = n27_d1.length := by decide +kernel
def n27_d2 := [[FX,GT,MC],[FX,GT],[X,FX,HB],[BJ,FX,GT],[BJ,FP,FX],[IJ,KH,KS],[AY,KH,KS],[KH,KS],[DM,GV,MF],[IJ,LE,LR],[HS,LE,LR],[LE,LR],[CB,IA,LI],[GF,LI,LM],[AY,GP,KR],[AY,GF,KQ],[AQ,KM,KQ],[FN,KM,KQ],[DJ,KM,KQ],[AO,KH,KS],[AO,BB,KB],[AO,BB,KH],[AO,BB],[X,AO,BL],[AO,BB,BJ],[AB,AO,BJ],[FX,LE,LR],[FX,GT,LR],[AQ,HS,LG],[DV,GP,HS],[GF,LG,LM],[LG,LM,LY],[V,LG,LM],[AQ,DM,KM],[AV,GF,LM],[DS,KB,MC],[AL,GW,KB],[DU,KB,MC],[BG,FV,MC],[DR,KB,MC],[DT,KB,MC],[AQ,AV,KM],[X,GP,HA],[AV,FG,GP],[X,GB,HC],[AV,FJ,GB],[AP,AV,BJ],[AP,AV,IJ],[AP,AV,BM],[AP,AV,GP],[AP,AV],[AE,AV,BM],[X,AP,BJ],[AP,HM,IJ],[AP,BD,BJ],[Z,AP,BJ],[AS,AV,GP],[AC,GP,HC],[P,GP,GU],[AC,AD,GP],[BJ,DD,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l2 : LevelN true n27_T 2 n27_d2 :=
  levelStep_fast (nl := 2) (nx := n27_x1) (hintWords 128 73 [0x8106025162c58b54960a38296040468c5a55681192]) n27_cfg n27_l1 n27_len1 rfl (by decide +kernel)
def n27_x2 := toC16 n27_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len2 : 61 = n27_d2.length := by decide +kernel
def n27_d3_0 := [[AO,GP,KH,MC],[FX,GP,KB,LR],[GF,IJ,LA,MC],[P,AH,GP,IJ],[AQ,EF,IJ,KB],[P,FE,GP,IJ],[BJ,CX,GP,IJ],[DC,GP,KB,MC],[DZ,GP,KM,MC],[AV,FH,FX,GP],[FX,GP,JG,KB],[FH,FX,HS,LG],[AY,FX,GV,MC],[AV,FH,FX,MC],[AV,FH,FX],[FH,FX,KH,MC],[FX,JG,KB,MC],[BJ,FH,FX,HS],[FX,HS,JG,KB],[FH,FX,IJ,KD],[FX,HF,KB,MC],[FH,FX,KM,MC],[BJ,CE,FH,FX],[BJ,FX,HB,IJ],[AV,BJ,FH,FX],[X,BJ,FH,FX],[GP,JH,KB,MC],[BC,FH,GP,MC],[K,AV,FH,GP],[K,GP,JG,KB],[AY,IJ,KS,MC],[AY,KS,MC],[DM,FH,IJ,KH],[AY,DM,GV,MC],[AV,DM,FH,MC],[AY,DM,FH,MF],[AY,DM,FH,KH],[DM,FH,KH,MC],[DM,FH,KH],[DM,JG,KB,MC],[DM,HF,KB,MC],[DM,FH,KM,MC],[FO,GP,GV,MC],[GP,GV,MC,MF],[GP,GT,MC],[AY,FH,GA,MC],[BJ,GP,JG,MC],[BJ,GP,HF,MC],[X,GP,HB,MC],[AM,AV,FH,MC],[BJ,FS,IJ,MC],[X,AD,FH,MC],[BJ,GP,GT,MC],[BJ,FP,GP,MC],[HS,IJ,KB,LE],[HS,KB,LE],[KB,LI,LN,MC],[K,KB,LI,LM],[BC,KB,LI,MC],[K,AV,KB,LI],[K,IJ,LI,LR],[HS,IA,KB,LI],[K,HS,LI,LR],[K,KB,LI,LR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l3_0 : LevelN true n27_T 3 n27_d3_0 :=
  levelStep_fast (nl := 61) (nx := n27_x2) (hintWords 128 73 [0x2254448cb232a4c4868c5c22c4891283009482a954474e552c64094ac84094a92911638b8c2c5c54a490158511043350902040410a02280ac12286021244890b,0x2295324a55488aaa]) n27_cfg n27_l2 n27_len2 rfl (by decide +kernel)
def n27_d3_1 := [[K,LI,LR],[K,CB,HS,LI],[GF,LI,LW,MC],[GP,LI,LM,MO],[GP,KB,LB,LM],[AV,GP,KB,LB],[BU,LI,LR,MC],[BU,HS,KB,LB],[GP,HS,LB,LR],[GP,KB,LB,LR],[FV,LI,LR,MC],[GP,LB,LR,MC],[CB,GP,HS,LB],[GP,IB,KB,LB],[AO,AY,FJ,MC],[GP,IJ,KB,KR],[AM,AY,GP,ME],[AM,GP,KB,LM],[AM,GP,KM,MC],[AO,GP,KH,ME],[AO,GP,KI,MC],[AO,GP,KM,ME],[GF,IJ,KB,KQ],[AO,AY,GF,MC],[I,AY,GP,KQ],[K,AO,AY,KQ],[AO,GP,KH,KQ],[AO,GP,KM,KQ],[AQ,CE,KB,KQ],[GP,KB,KH,KQ],[AY,GP,KQ,MO],[GP,KM,KQ,MC],[GP,KB,KM,KQ],[GP,KM,KQ],[AO,AV,FX,GP],[AO,AY,KS,MC],[AO,KB,LO,MC],[AO,IJ,KH,ML],[AO,IJ,KL,MC],[AO,KB,KH,ML],[AO,KB,KL,MC],[AO,AY,KH,ML],[AO,KH,ML],[AO,AY,KL,MC],[AO,KL,MC],[AO,BC,GP,MC],[K,AO,AV,GP],[K,AO,CN,IJ],[AO,KB,LN,MC],[K,AO,BJ,LW],[K,AO,KB,LM],[AO,BC,KB,MC],[K,AO,AV,KB],[K,AO,AY,BJ],[AO,AY,BC,MC],[K,AO,AV],[AO,HS,IA,KB],[K,AO,KB,LR],[AO,BJ,BL,IJ],[K,AO,AV,BJ],[K,X,AO,BJ],[AO,BJ,GP,LM],[M,AO,AY,KB],[AO,BJ,GP,KH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l3_1 : LevelN true n27_T 3 n27_d3_1 :=
  levelStep_fast (nl := 61) (nx := n27_x2) (hintWords 128 73 [0x235d5970b162c5d4162c58b2a2eb0bab1d2d35d1aa275d1698b43412d2a29d2a59e944084f405a79d3c44f9e205881b3a72a464892a1a446cd9aad522992c923,0x15022ebd9b15cd0b]) n27_cfg n27_l2 n27_len2 rfl (by decide +kernel)
def n27_d3_2 := [[AO,BH,FO,MC],[AO,AY,FR,MC],[M,AO,AY],[AO,FO,KH,MC],[AL,AO,AY,MC],[AO,KH,LJ,MC],[AL,AO,KH,MC],[AO,FN,KM,MC],[AO,DJ,KM,MC],[AO,AV,HC,MC],[AO,AV,FJ,MC],[GP,GZ,LR,MC],[GP,GZ,IJ,LR],[GP,GZ,HS,LR],[GP,GZ,LR],[FA,GP,GZ,LR],[FX,HS,KB,LE],[FX,IJ,IX,KB],[DF,FX,IJ,LR],[FX,IX,KB,MC],[DF,FX,LR,MC],[FX,HS,IX,KB],[FX,IX,KB],[DF,FX,HS,LR],[DF,FX,LR],[EE,FX,KB,MC],[GP,GT,LR,MC],[EE,FA,GP,KB],[AQ,IJ,LG,MC],[AQ,FX,HS,KB],[DV,GP,IJ,MC],[FF,GP,HS,LG],[FX,GP,LG,LM],[FX,GP,LG,LR],[GF,LG,LW,MC],[GP,KB,LG,LM],[GP,LG,LM,MC],[GP,LG,LM],[GP,LG,LR,MC],[GP,HS,JR,LG],[FJ,FX,HS,KB],[AM,DH,GP,HS],[DH,FX,GP,LM],[FX,GP,IZ,KB],[DH,FX,GP,LR],[FX,KB,LM,LY],[V,FX,KB,LM],[FX,HS,JB,MC],[BJ,FX,GP,LR],[BU,FX,JK,KB],[CV,FX,HS,KB],[FX,HS,JB],[BU,FX,KB,LR],[FV,FX,HS,KB],[FV,FX,KB,LR],[DL,FX,KB,LR],[BJ,FX,GP,KM],[AV,FX,HC,KB],[AF,BJ,IJ,KB],[AV,FJ,FX,KB],[AX,GP,LO,MC],[BK,GP,IJ,KH],[AY,BK,GP,KH],[BK,GP,KB,KH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l3_2 : LevelN true n27_T 3 n27_d3_2 :=
  levelStep_fast (nl := 61) (nx := n27_x2) (hintWords 128 73 [0x10a1244901240d8811244b000be486dd1a0ae0d5582fa2bca8011bc4955d1b72edcb96e0db252ed12432a0234326d0b16545d2a2ac58b56b458b]) n27_cfg n27_l2 n27_len2 rfl (by decide +kernel)
def n27_d3_3 := [[BK,GP,KH],[BB,GP,KB,KH],[BB,GP,KB],[AX,BK,GP,KH],[GP,KB,KC,LM],[BJ,GP,KB,LN],[BC,BJ,GP,KB],[BU,GP,IA,KB],[CB,GP,IA,KB],[K,EY,HS,KB],[X,BL,GP,KB],[K,AM,AV,KB],[K,X,AD,KB],[BB,BJ,GP,KB],[AB,BJ,GP,KB],[GP,KB,KH,KT],[AY,FO,KT,MC],[AV,GP,KT,MC],[AY,GP,KT,MF],[AY,GP,KH,KT],[GP,KH,KT,MC],[GP,KM,KT,MC],[BE,GP,KT,MC],[DM,FO,KB,KH],[AL,DM,KB,KH],[DM,GP,JR,KM],[AQ,CE,DM,KB],[GF,GP,KB,LM],[GF,KB,LM],[AV,GP,LM,MO],[DW,GP,KB,MC],[FJ,GP,KB,LM],[BJ,GP,LM,LR],[GP,KZ,LM,MC],[FU,KB,LY,MC],[BG,GP,LM,MC],[V,DK,KB,MC],[DO,IJ,KB,KH],[AL,GY,KB,MC],[GP,GW,KB,KH],[FM,GP,GW,KB],[DX,GP,KB,KH],[AY,DO,KB,KH],[FM,KB,LJ,MC],[AU,GP,KH,MC],[AL,DI,KB,MC],[BJ,GP,KH,KM],[DO,KB,KH],[BF,GP,KB,KH],[AM,AY,GF,MC],[IJ,LF,LR,MC],[FV,JM,KB,MC],[BG,GP,LR,MC],[U,BG,GP,MC],[GP,KG,LR,MC],[HS,LF,LR,MC],[FV,KB,LZ,MC],[U,DL,KB,MC],[GP,GR,KB,LR],[LF,LR,MC],[BF,GP,LR,MC],[AM,AQ,HS,KB],[FN,KB,LL,MC],[GP,KB,KM,KU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l3_3 : LevelN true n27_T 3 n27_d3_3 :=
  levelStep_fast (nl := 61) (nx := n27_x2) (hintWords 128 73 [0x2ba2e676d9b3e6ccdb3129f916e5cb932645a571e32449e620988022bc4668dc38441510952950256cd8462eb810332b542a54ad5]) n27_cfg n27_l2 n27_len2 rfl (by decide +kernel)
def n27_d3_4 := [[AJ,DJ,KB,MC],[GP,GW,KB,KM],[AQ,GP,KM,MC],[AQ,KM,MC],[AV,GP,JR,KM],[FJ,GP,KM,MC],[GP,HG,KB,MC],[AQ,IJ,KB,KU],[GF,IJ,KZ,MC],[BJ,GP,HA,IJ],[BJ,FG,GP,IJ],[BJ,GB,HC,IJ],[BJ,FJ,GB,IJ],[AV,BJ,GB,GP],[X,BJ,GB,GP],[AV,BJ,BM,GP],[AV,BM,GP,IJ],[AV,BM,GP],[X,BJ,BM,GP],[BM,GP,HM,IJ],[AP,BJ,BM,IJ],[AP,BJ,GP,IJ],[AP,BJ,IJ],[AE,BJ,BM,IJ],[BD,BJ,BM,GP],[Z,BJ,BM,GP],[AS,BJ,GP,IJ],[P,AM,AV,GP],[P,X,GP,HC],[P,BJ,FC,GP],[AG,BJ,GP,IJ],[P,X,AD,GP],[P,AV,FJ,GP],[P,BJ,CZ,GP],[BF,BJ,GP,IJ],[AV,BF,BJ,GP],[BF,BJ,GP],[AC,BJ,GP],[FT,IJ,KB,MC],[FQ,GP,KB,MC],[GP,GU,KB,MC],[BA,FJ,GP,MC],[FJ,GP,JF,KB],[BJ,GP,KH,LR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l3_4 : LevelN true n27_T 3 n27_d3_4 :=
  levelStep_fast (nl := 61) (nx := n27_x2) (hintWords 128 73 [0x1f5efcbc0007e7adbad1fbf5ab67917e3c07ee07b01e61faf4e5bf771efdb801ebd0081d7cf971e001fefdc0366adbaf69ad81f5ea79a426917412e11620ae8]) n27_cfg n27_l2 n27_len2 rfl (by decide +kernel)
def n27_d3 : List (List Nat) := ((n27_d3_0 ++ n27_d3_1) ++ (n27_d3_2 ++ (n27_d3_3 ++ n27_d3_4)))
theorem n27_l3 : LevelN true n27_T 3 n27_d3 := (LevelN_append (LevelN_append n27_l3_0 n27_l3_1) (LevelN_append n27_l3_2 (LevelN_append n27_l3_3 n27_l3_4)))
def n27_x3 := toC16 n27_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len3 : 300 = n27_d3.length := by decide +kernel
def n27_d4_0 := [[AM,GP,IJ,KB,MC],[GP,IJ,KB,KQ,MC],[AO,AY,GP,MC],[AO,GP,HS,KB,MC],[AO,BJ,GP,IJ,MC],[GP,IJ,KB,LG,MC],[AY,FX,GP,KB,MC],[FX,GP,HS,KB],[BJ,FX,GP,IJ,KB],[GP,KB,KH,MC],[GP,KB,LR,MC],[FJ,GP,IJ,KB,MC],[AV,BJ,GP,KB,MC],[FH,GP,IJ,LA,MC],[AO,GP,IJ,LA,MC],[GP,IJ,LA,MC,MO],[P,GP,IJ,LA,MC],[GP,IJ,KB,KW,MC],[AH,GP,IJ,KB,MC],[GP,IJ,KB,KV,MC],[EF,FX,GP,IJ,KB],[K,EF,GP,IJ,KB],[EF,GP,IJ,JR,KB],[P,EF,GP,IJ,KB],[GP,IJ,KB,KX,MC],[AQ,ER,IJ,KB,MC],[EG,GP,IJ,KB,MC],[ER,GF,IJ,KB,MC],[EX,GP,IJ,KB,MC],[P,BJ,ER,GP,IJ],[FE,GP,IJ,KB,MC],[GP,IJ,JR,KP,MC],[BJ,GP,IJ,KP,MC],[GP,IJ,KB,KN,MC],[AT,GP,IJ,KB,MC],[GP,IJ,KB,LK,MC],[GP,HH,IJ,KB,MO],[BJ,GP,HH,IJ,KB],[GP,IJ,KB,KO,MC],[AQ,CR,IJ,KB,MC],[GP,HJ,IJ,KB,MC],[CR,GF,IJ,KB,MC],[CX,GP,IJ,KB,MC],[P,BJ,CR,GP,IJ],[DE,GP,IJ,KB,MC],[GP,HE,KB,MC],[DA,FX,GP,KB,MC],[K,DA,GP,KB,MC],[CY,DZ,GP,KB,MC],[BP,DZ,GP,KB,MC],[DZ,FX,GP,IJ,KB],[K,DZ,GP,IJ,KB],[DZ,GP,HS,KB,MC],[CE,DZ,GP,KB,MC],[FH,GP,IJ,LG,MC],[AY,FH,FX,GP,MC],[FH,FX,GP,HS,KB],[BJ,FH,FX,GP,IJ],[FH,FX,IJ,LG,MC],[AY,FH,FX,IJ,MC],[AY,FH,FX,MC],[FH,FX,HS,IJ,KB],[FH,FX,HS,KB,MC],[FH,FX,HS,KB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4_0 : LevelN true n27_T 4 n27_d4_0 :=
  levelStep_fast (nl := 300) (nx := n27_x3) (hintWords 128 73 [0x1a00d432636102304c094000098400000002604041244809328040012a060141c147831f048111e40210040870f1a0838a0408507162e00a14244850824407,0xf045a4132810f938e3ca14264c0012a54013051a30204080070a4c1930608682002000704089930714003871410e8408102881c200350c9c4106c9821008143,0x4e22808a0452c8102246911040a8919a0a8024081009123870e1d3d04e9a8074c4081003960a48307248101f284c91b20984084cf85]) n27_cfg n27_l3 n27_len3 rfl (by decide +kernel)
def n27_d4_1 := [[N,FH,FX,IJ,KB],[CE,FH,FX,KB,MC],[BJ,FH,FX,IJ,MC],[BJ,FH,FX,IJ],[FH,GP,HY,KB,MC],[FH,GP,IJ,KC,MC],[K,AY,FH,GP,MC],[K,FH,GP,HS,KB],[K,BJ,FH,GP,IJ],[IJ,KB,KS,MC],[AY,DM,FH,IJ,MC],[AY,DM,FH,MC],[DM,FH,HS,KB,MC],[CE,DM,FH,KB,MC],[BJ,DM,FH,IJ,MC],[FH,GP,IJ,KH,MC],[AY,GP,GV,MC],[AY,FH,FO,GP,MC],[AV,FH,GP,MC],[AY,FH,GP,MC,MF],[AY,FH,GP,KH,MC],[FH,GP,KH,MC],[GP,IJ,JG,KB,MC],[GP,HS,JG,KB,MC],[GP,JG,KB,MC],[BJ,FH,GP,HS,MC],[FK,GP,IJ,KB,MC],[FH,GD,IJ,KB,MC],[FH,GP,IJ,KD,MC],[GP,HF,KB,MC],[FH,GP,KM,MC],[BJ,CE,FH,GP,MC],[BJ,GP,HB,IJ,MC],[AM,BJ,FH,IJ,MC],[AD,BJ,FH,IJ,MC],[AV,BJ,FH,GP,MC],[X,BJ,FH,GP,MC],[IJ,KB,LE,MC],[K,KB,LI,LW,MC],[K,AY,KB,LI,MC],[K,HS,IJ,KB,LI],[K,HS,KB,LI],[K,BJ,IJ,KB,LI],[GP,LI,LW,MC,MO],[GP,KB,LB,LW,MC],[GP,KB,LI,LM,MC],[FO,IJ,KB,LI,MC],[AY,FO,KB,LI,MC],[AV,GP,KB,LI,MC],[GP,KB,KH,LI,MC],[AY,GP,KB,LB,MC],[BU,IJ,KB,LI,MC],[GP,IJ,LI,LR,MC],[CD,GP,IJ,KB,MC],[GP,HS,IJ,KB,LB],[BU,HS,KB,LI,MC],[GP,HS,LI,LR,MC],[GP,KB,LI,LR,MC],[GP,LI,LR,MC],[CB,GP,HS,LI,MC],[CD,GP,HS,KB,MC],[GP,HS,KB,LB,MC],[GP,HS,KB,LB],[GP,IJ,KB,LD,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4_1 : LevelN true n27_T 4 n27_d4_1 :=
  levelStep_fast (nl := 300) (nx := n27_x3) (hintWords 256 64 [0x666564636218615e600707030707075f265e2626075c0e025c1f5d0722255c0e1e5b1e1e135a0e0e020220594e205803030e57565102024d5602115554205311,0x6515154f141414144014641e096d63146b625c4e4d490a16141e6c161e0a04096a614c04041e6b18096a1e1e1e60020e07622702076968626722070e095f2609,0x56026f1e1e1469554814291406146f1413130001685414141e53131e021e131851026e1e6e160404011e0016675d504a12161612101e1e52031e1e18021e1e66,0x822a077b0e1a1007817b807f7e77101a7d1a7c76257b0e7a792a780e2a031a0e1a1a1a771a760e0e5900737016751e58017114741a730e720771260202570270,0x8b121213802a122a12128a121200897f12168813127e86128710861a0403020d127c1009851501401501850a7b120a092c092c008483127916840d180e12830d,0x4108c8589881a0210021010221087108b1a1a1a02048c810a121212]) n27_cfg n27_l3 n27_len3 rfl (by decide +kernel)
def n27_d4_2 := [[N,GP,IJ,KB,LB],[GP,KB,KM,LI,MC],[CE,GP,KB,LB,MC],[GF,IJ,KB,LI,MC],[GP,IB,KB,LI,MC],[GP,IJ,KB,LB,MO],[FJ,IJ,KB,LI,MC],[BJ,GP,IJ,KB,LB],[AO,FO,IJ,KB,MC],[AO,GP,IJ,KB,MD],[AO,GP,IJ,KB,KU],[AO,FJ,IJ,KB,MC],[AO,GP,IJ,LG,MC],[AM,GP,IJ,KB,ME],[AM,GP,IJ,KB,KQ],[AM,AO,AY,GP,MC],[AM,FJ,IJ,KB,MC],[AM,GP,IJ,LG,MC],[AM,GP,KB,LW,MC],[AM,AY,GP,KB,MC],[AM,GP,HS,KB,MC],[AM,CE,GP,KB,MC],[AO,AY,GP,MC,ME],[AO,CE,GP,KB,ME],[AO,GP,HW,KB,MC],[AO,BJ,GP,IJ,ME],[AO,GF,IJ,KB,MC],[AO,GP,IC,KB,MC],[AO,GP,IJ,KC,MC],[I,GP,IJ,KB,KQ],[I,AO,AY,GP,MC],[K,AO,IJ,KB,KQ],[AO,AY,GP,KQ,MC],[AO,CE,GP,KB,KQ],[AO,BJ,GP,IJ,KQ],[AQ,IJ,KB,KQ,MC],[FX,GP,IJ,KB,KQ],[K,GP,IJ,KB,KQ],[GP,KB,KQ,LW,MC],[AY,GP,KB,KQ,MC],[GP,HS,KB,KQ,MC],[CE,GP,KB,KQ,MC],[CE,GP,KB,KQ],[GP,IJ,KB,KQ,MO],[BJ,GP,IJ,KB,KQ],[AO,AY,FX,GP,MC],[AO,FX,GP,HS,KB],[AO,BJ,FX,GP,IJ],[AO,IJ,KB,KS,MC],[AO,HK,IJ,MC,ML],[AO,KB,LW,MC,ML],[AO,AY,IJ,MC,ML],[AO,AY,KB,MC,ML],[AO,AY,MC,ML],[AO,GP,HY,KB,MC],[K,AO,AY,GP,MC],[K,AO,GP,HS,KB],[K,AO,BJ,GP,IJ],[K,AO,HK,IJ,MC],[K,AO,KB,LW,MC],[K,AO,AY,IJ,MC],[K,AO,AY,KB,MC],[K,AO,AY,MC],[K,AO,HS,IJ,KB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4_2 : LevelN true n27_T 4 n27_d4_2 :=
  levelStep_fast (nl := 300) (nx := n27_x3) (hintWords 256 64 [0x6988f08960a02020a97960207090795080b0b0b940993909208070e910d0202900e8e02908f028e020a13080a0a1302020e02850e8d03028d121a821a100610,0xe0202a207110ba20e0205260208089e96079c07272708080808a1a00808080707079f08079e0905269d082d08029c0502269b022799050b9a9826039998970a,0x5b50bb40bb3050b2b2bb2b10bb02d2baf0bae030202ae10090bae0aad0a0b0bac0bab0b0baa0ba90b0b5f25a305a8a726a6a55ea4050b260b2607a30307a203,0x2b2b2b0b0bb70b2b99250b0b0b0bb60b25]) n27_cfg n27_l3 n27_len3 rfl (by decide +kernel)
def n27_d4_3 := [[K,AO,HS,KB],[K,AO,BJ,IJ,KB],[K,AO,BJ,IJ],[AO,GP,HR,IJ,MC],[AO,CN,GP,IJ,MC],[AO,BJ,GP,LW,MC],[AO,GP,KB,LM,MC],[AO,GP,IJ,KH,MC],[AO,AY,GY,KB,MC],[AO,AY,FO,KB,MC],[AO,AV,GP,KB,MC],[AO,GP,KB,KH,MC],[AO,AY,GP,MC,MO],[AO,AY,BJ,GP,MC],[AO,AY,BH,GP,MC],[AO,AY,GY,MC],[AO,AY,FO,GP,MC],[AO,AY,FO,MC],[AO,AV,GP,MC],[AO,AY,GP,MC,MF],[AO,AY,GP,KH,MC],[AO,GP,KH,MC],[GP,IJ,IR,KB,MC],[U,GP,IJ,KB,MC],[AO,BU,IJ,KB,MC],[GP,HS,IR,KB,MC],[U,GP,HS,KB,MC],[AO,HS,JM,KB,MC],[AO,BU,HS,KB,MC],[AO,GP,KB,LR,MC],[AO,GP,HS,JR,MC],[AO,BJ,GP,HS,MC],[AR,GP,IJ,KB,MC],[AN,GP,IJ,KB,MC],[AO,GP,IJ,KD,MC],[AO,GP,KB,KM,MC],[AO,GP,KM,MC],[AO,CE,GP,JR,MC],[AO,BJ,CE,GP,MC],[AO,GP,IJ,LC,MC],[AO,BE,GP,MC],[AO,GP,IB,KB,MC],[AO,BJ,HC,IJ,MC],[AO,BJ,FJ,IJ,MC],[AO,AV,BJ,GP,MC],[X,AO,BJ,GP,MC],[ED,GP,KB,MC],[FA,GP,GZ,KB,MC],[BV,GP,GZ,KB,MC],[GP,GZ,HS,IJ,KB],[GP,GZ,HS,KB,MC],[GP,GZ,HS,KB],[N,GP,GZ,IJ,KB],[CE,GP,GZ,KB,MC],[CE,GP,GZ,KB],[FA,GP,GZ,IJ,KB],[FA,GP,GZ,KB],[BV,GP,GZ,KB],[CQ,GP,GZ,IJ,KB],[FX,IJ,KB,LE,MC],[DF,FX,HS,IJ,KB],[DF,FX,HS,KB,MC],[DF,FX,HS,KB],[N,DF,FX,IJ,KB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4_3 : LevelN true n27_T 4 n27_d4_3 :=
  levelStep_fast (nl := 300) (nx := n27_x3) (hintWords 256 64 [0x9ebf06a7149d01b416050109be05090a0aa503bd0ab20091bdb10a00000aaf0a2f2bbcb72bbb03070707ba070705b5b1b40705b7b42bb92b1a100707b8070707,0xa9c4090ac3300b0b0b40b70bae0ba2400a0a0a1e160a0a0b0bc30a0909050909c00909090409c20b090b09090a09c10509c01809b58e09bf0a0101970b060a09,0xbc8c7a19f9b959204041d141414a0010a07020a07070a02020a0710020ab9120a07131307160a130a10310a132d0a020331020a0a150baa0b15c6c59a931414,0xcd041b1010101002021bcb1b1005cc040310101bcb1b1b1b10130001bc0000bd0abbcac9bf010107ca07c9720a070b0b400a1e0503070a0202071b40020a400b,0x1a101111d811d711101010d6d51077d010d402d31ad2d17602d003101b1b33141033101010101616ce16cf1b333305cc1b1b331410331b1b10101b101616ce16]) n27_cfg n27_l3 n27_len3 rfl (by decide +kernel)
def n27_d4_4 := [[CE,DF,FX,KB,MC],[GP,IJ,IX,KB,MC],[DF,GP,IJ,LR,MC],[GP,HS,IX,KB,MC],[GP,IX,KB,MC],[DF,GP,HS,LR,MC],[DF,GP,LR,MC],[DG,GP,IJ,KB,MC],[DF,GD,IJ,KB,MC],[EE,GP,KB,MC],[BU,FX,IJ,KB,MC],[FX,GP,IJ,KZ,MC],[EC,FX,GP,IJ,MC],[AQ,FX,IJ,KB,MC],[DB,FX,GP,KB,MC],[FF,GP,IJ,LG,MC],[FF,FX,GP,HS,KB],[FX,GP,LG,LW,MC],[FX,GP,HS,KB,LG],[BJ,FX,GP,IJ,LG],[GF,IJ,KB,LG,MC],[GP,KB,LG,LW,MC],[GP,LG,LW,MC],[AY,GP,KB,LG,MC],[GP,HS,KB,LG,MC],[CE,GP,KB,LG,MC],[GP,IJ,JR,LG,MC],[BJ,GP,IJ,LG,MC],[FJ,FX,IJ,KB,MC],[AM,DH,GP,IJ,MC],[AM,FX,GP,HS,KB],[FB,FX,GP,KB,MC],[DH,FX,GP,LW,MC],[DH,FX,GP,HS,KB],[BJ,DH,FX,GP,IJ],[GP,IJ,JD,KB,MC],[BW,GP,IJ,KB,MC],[CN,FX,GP,IJ,KB],[FX,GP,KB,LW,MO],[BJ,FX,GP,KB,LW],[FX,GP,KB,LM,MC],[FX,GP,KB,LM],[GP,GX,IJ,KB,MC],[FM,GP,IJ,KB,MC],[FO,FX,IJ,KB,MC],[AY,GP,GX,KB,MC],[AY,FM,GP,KB,MC],[AY,FX,GY,KB,MC],[AY,FO,FX,KB,MC],[AV,FX,GP,KB,MC],[AV,FX,GP,KB],[FX,GP,KB,KH,MC],[AY,FX,GP,KB,MO],[AY,BJ,FX,GP,KB],[FX,GP,IJ,KB,LR],[FX,HS,JM,KB,MC],[BU,FX,HS,KB,MC],[FX,GP,KB,LR,MC],[FX,GP,HS,JR,KB],[BJ,FX,GP,HS,KB],[FX,GP,HS,JK,KB],[FX,HS,JM,KB],[BU,FX,GP,HS,KB],[BU,FX,HS,KB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4_4 : LevelN true n27_T 4 n27_d4_4 :=
  levelStep_fast (nl := 300) (nx := n27_x3) (hintWords 256 64 [0x141b1b1b10db1b1b000102130310031212d8d412cecb1212126cda121212d7cd1e131b32101001001010d6d3101610040232d5d2cc1e1302320302d1021a10d9,0xe70d02dc020d10e7e61a02010d0d0de5e40d0d0d2a2a0d0d0ee2e3000e0ee202051ae110024bdf1ae0342adf0f0cdddfde0ddc0fdddc020f0f130d0f13021bd9,0xf13020f133403130f41eeed11110404ea91e5e3e00000000016e40e050f1841180e050e0f030f0e02ec11e910eb1002ea0d0e10e907e8e9dee802021a02020d,0x160fe810100f0c11dde7100cf000d416e610020202ef10020f03d20e05090f090e050f0f4f1522a24e22490101410f0f0f0f0f014d0e010f13010e0f130f0934,0xff410f111111010020210101002041010f31110100f10f20210f11b10f051]) n27_cfg n27_l3 n27_len3 rfl (by decide +kernel)
def n27_d4_5 := [[FX,GP,HS,KB,LR],[FX,GP,KB,LR],[CB,FX,GP,HS,KB],[FX,GP,GQ,IJ,KB],[FX,GP,IJ,KB,KD],[FX,GP,KB,KM,MC],[BJ,CE,FX,GP,KB],[BE,FX,GP,KB,MC],[DP,FX,GP,IJ,KB],[FX,GP,IB,KB],[BJ,FX,HC,IJ,KB],[BJ,FJ,FX,IJ,KB],[AV,BJ,FX,GP,KB],[X,BJ,FX,GP,KB],[BX,IJ,KB,MC,ML],[CO,GP,IJ,KB,MC],[BK,GP,HK,IJ,MC],[BK,GP,KB,LW,MC],[BK,GP,LW,MC],[GP,KB,LO,MC],[GP,IJ,KB,KH,ML],[GP,IJ,KB,KL,MC],[AY,BK,GP,IJ,MC],[AY,GP,KB,KH,ML],[GP,KB,KH,ML],[AY,GP,KB,KL,MC],[GP,KB,KL,MC],[AY,BK,GP,KB,MC],[AY,BK,GP,MC],[GP,KB,LT,MC],[AX,BK,GP,KB,MC],[Y,BK,GP,KB,MC],[AX,BK,GP,IJ,MC],[AX,BK,GP,MC],[Y,BK,GP,MC],[BK,GP,HL,IJ,MC],[GP,KB,LS,MC],[GP,KB,KC,LW,MC],[AY,GP,KB,KC,MC],[GP,KB,KC,LX,MC],[AW,GP,KB,KC,MC],[GP,HN,IJ,KB,MC],[K,BX,IJ,KB,MC],[K,CN,GP,IJ,KB],[GP,KB,LN,MC],[K,BJ,GP,KB,LW],[K,GP,KB,LM],[BC,GP,IJ,KB,MC],[AY,BC,GP,KB,MC],[BC,GP,KB,MC],[K,AV,GP,KB],[K,AY,BJ,GP,KB],[K,GP,IJ,KB,LR],[GP,HS,IA,KB],[K,BU,GP,HS,KB],[K,GP,HS,KB,LR],[K,GP,KB,LR],[K,CB,GP,HS,KB],[BJ,BL,GP,IJ,KB],[K,AM,BJ,IJ,KB],[K,AD,BJ,IJ,KB],[K,AV,BJ,GP,KB],[K,X,BJ,GP,KB],[GP,HK,IJ,KT,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4_5 : LevelN true n27_T 4 n27_d4_5 :=
  levelStep_fast (nl := 300) (nx := n27_x3) (hintZip n27_h 342 (hintWords 32 102 [0xbfffbe2f98df298c631adfb18c6b18df294c52800520becffe5f57feafafebffe5fef40002e5f67df297fff64a5f077e7eca5ffffb18f7ff31a47fffff,0xa529be5318c6308b1894d6318bf2a108f97e529bfff80a5f98c6308a6b150847cbf294c3297e6314a5f98a5297ff421032ffff2ffe5f94a5bfff7bdfdff887f,0x226318df37be7fc87ff001ff8c7ff03dff94bfffffff9bd22ffc5f94b7297ffffca52f8a6f94be2f800294dfffcc6fccdf2fcc637cc5318dfffca2f7fc5018df,0x47fe529bffffcc5ffd34ffe8927c04ffcdf3ffc58ffff]) (hintWords 512 56 [0x818e070fd7fc01fcff1cab150ab1cc0a03007faa94efe54bf472a67ea95f8a41c16466f82c3edf2f07dbe9f2412b3e1f0554914c82f77b361d8e17ab5de835,0x2f2190a872ee170d863ea16ba8520613085ca00fe413f41e10b83ec1cf8b5832dd68ae3d972050659ab4f45b5b2c8f237822c60b05581e15e2d824107100])) n27_cfg n27_l3 n27_len3 rfl (by decide +kernel)
def n27_d4_6 := [[GP,KB,KT,LW,MC],[AY,GP,IJ,KT,MC],[AY,GP,KB,KT,MC],[AY,GP,KT,MC],[GP,HS,KB,KT,MC],[CE,GP,KB,KT,MC],[GP,IJ,JR,KT,MC],[BJ,GP,IJ,KT,MC],[GP,IJ,IW,KB,MC],[DM,GP,KB,LM,MC],[DY,GP,IJ,KB,MC],[DM,FO,IJ,KB,MC],[DM,GP,IJ,KB,KH],[AY,DY,GP,KB,MC],[AY,DM,FO,KB,MC],[AV,DM,GP,KB,MC],[AY,DM,GP,KB,MF],[AY,DM,GP,KB,KH],[DM,GP,KB,KH,MC],[DM,GP,KB,KH],[BU,DM,IJ,KB,MC],[BU,DM,HS,KB,MC],[DM,GP,KB,LR,MC],[DM,GP,KB,KM,MC],[CE,DM,GP,JR,KB],[AQ,DM,IJ,KB,MC],[BE,DM,GP,KB,MC],[DM,FJ,IJ,KB,MC],[GP,IJ,IV,KB,MC],[EJ,GP,IJ,KB,MC],[GF,GP,KB,LW,MC],[GF,KB,LW,MC],[DO,KB,LW,MC],[GP,KB,LM,MO],[FJ,GP,KB,LW,MC],[BJ,GP,KB,LM,MC],[BJ,GP,KB,LM],[FU,GP,KB,LM,MC],[GP,KB,LM,LY,MC],[V,GP,KB,LM,MC],[DK,GP,KB,LM,MC],[GP,KB,LM,LR,MC],[AV,GP,KB,LM,MC],[DX,GP,IJ,KB,MC],[AL,GP,IJ,KB,MC],[GP,IJ,KB,KH,MO],[BJ,GP,IJ,KB,KH],[AY,GF,IJ,KB,MC],[AY,DO,IJ,KB,MC],[GP,GY,KB,KH,MC],[AY,GP,GW,KB,MC],[AY,GP,GW,KB],[M,AY,GP,KB],[FO,GP,KB,KH,MC],[AY,DX,GP,KB,MC],[AY,GA,GP,KB,MC],[AY,BJ,GP,KB,MF],[AL,AY,GP,KB,MC],[AY,GP,KB,KH,MO],[AY,BJ,GP,KB,KH],[FM,GP,KB,KH,MC],[GP,KB,KH,LJ,MC],[AL,GP,KB,KH,MC],[DI,GP,KB,KH,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4_6 : LevelN true n27_T 4 n27_d4_6 :=
  levelStep_fast (nl := 300) (nx := n27_x3) (hintWords 512 56 [0x7c482a620785a221504c422e0904810c0080a824120c0101c05118b00c1007014562202128244a09048244c098a44e2511048122009008244d0f0200c1200,0x10205a07130162c158d09e34088c8542b19009a429150910424121d03c203a084602a150a99850150a84c2a1587854020100804ca148a19027138b8542a63,0xb48401205e8580800000023e9100000000000c7e3c00000f400178e80000008e002361641800003b008600000004700036000006c010738a360e410343e13,0x8040209048606728078241327078064e01180502b261dc9404360100826139287c5a080104e3a1318010012009802480c77490000400012460076c8a441c,0x4b64e141807e312d6304c021500cb0021595b141f2b94804021300ca826c40fc98260100850006d008246b2900c5c12c3948040214612f81209048006401]) n27_cfg n27_l3 n27_len3 rfl (by decide +kernel)
def n27_d4_7 := [[GP,KB,KH,KM,MC],[GP,KB,KH,MO],[BJ,GP,KB,KH,MC],[BJ,GP,KB,KH],[AY,GF,GP,KB,MC],[AY,GF,KB,MC],[AY,DO,KB,MC],[AY,FJ,GP,KB,MC],[GP,IJ,KB,KG,MC],[FV,GP,IJ,KB,MC],[GP,IJ,JR,LR,MC],[BJ,GP,IJ,LR,MC],[HS,IJ,KB,LF,MC],[AQ,HS,IJ,KB,MC],[GP,JM,KB,LR,MC],[GP,HS,JB,MC],[BG,GP,HS,KB,MC],[BG,GP,HS,MC],[GP,HS,KB,KG,MC],[BU,GP,KB,LR,MC],[FV,GP,HS,KB,MC],[GP,HS,JR,LR,MC],[BJ,GP,HS,LR,MC],[FV,GP,KB,LR,MC],[GP,KB,LR,LZ,MC],[U,GP,KB,LR,MC],[DL,GP,KB,LR,MC],[GP,JR,LR,MC],[BJ,GP,KB,LR,MC],[BJ,GP,LR,MC],[EY,GP,HS,KB,MC],[BJ,CB,GP,HS,MC],[HS,KB,LF,MC],[AQ,GP,HS,KB,MC],[AQ,HS,KB,MC],[FJ,GP,HS,KB,MC],[GP,IJ,KB,LH,MC],[FI,GP,IJ,KB,MC],[FN,GP,KB,KM,MC],[GP,KB,KM,LL,MC],[AJ,GP,KB,KM,MC],[DJ,GP,KB,KM,MC],[GP,JR,KM,MC],[BJ,GP,KB,KM,MC],[BJ,GP,KM,MC],[AV,GP,KB,KM,MC],[CE,KB,LF,MC],[AQ,CE,GP,KB,MC],[AQ,CE,KB,MC],[CE,FJ,GP,KB,MC],[AK,AQ,IJ,KB,MC],[AQ,HP,IJ,KB,MC],[AM,AQ,IJ,KB,MC],[EP,GF,IJ,KB,MC],[CU,GF,IJ,KB,MC],[AM,GF,IJ,KB,MC],[BJ,GB,GP,IJ],[BJ,BM,GP,IJ],[P,AM,BJ,GP,IJ],[P,BJ,GP,HC,IJ],[P,AD,BJ,GP,IJ],[P,BJ,FJ,GP,IJ],[P,AV,BJ,GP,IJ],[P,AV,BJ,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4_7 : LevelN true n27_T 4 n27_d4_7 :=
  levelStep_fast (nl := 300) (nx := n27_x3) (hintWords 512 56 [0xa38120114824020904cbc032a00804003b00806620e0080400364b8381201972fc28130080402150a8040201008000330008525e010a804021300cb80801,0x7accc26167a0410c000805a6c02180066c1b1c0402010084d4140a9a00436390f058201079bbc2016080006a169a4cc242d1f01664020104c27320f0d81a18,0x1e0080109098024000780002c000984824170005800010005a78010905a7616093de72129d0002412054e66c001acd2701e7b4e114120980804130104e6e1e,0x1e8023201a185284140a50191410087409409f80432069f4f98e040e878261806809d002098dc2c07038b42c1603cf40edd0106820100d0687c160b4ec2d37,0xa55266296075227adca381e8a04a30500e07168b45b430a0b538078d01e84080d868343e1f05027441a8065c017c0042801025152414008500200a20040214,0x160ad8007f4d00d469e01b258c023fa858ac23fb05329402af86abc3faed729202a5d6c0f5aacd629557ab556a953a9546a14f010080402a7536994b]) n27_cfg n27_l3 n27_len3 rfl (by decide +kernel)
def n27_d4_8 := [[P,X,BJ,GP],[P,BJ,GP,HM,IJ],[AM,HC,IJ,KB,MC],[AM,AV,GP,KB,MC],[X,AM,GP,KB,MC],[AV,GP,HC,KB,MC],[X,GP,HC,KB,MC],[BJ,FC,GP,KB,MC],[AD,FJ,IJ,KB,MC],[AD,AV,GP,KB,MC],[X,AD,GP,KB,MC],[AV,FJ,GP,KB,MC],[X,FJ,GP,KB,MC],[BJ,CZ,GP,KB,MC],[FJ,GP,JJ,KB,MC],[CZ,FJ,GP,KB,MC],[AV,BJ,GP,LR,MC],[AV,BJ,GP,KB,KH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4_8 : LevelN true n27_T 4 n27_d4_8 :=
  levelStep_fast (nl := 300) (nx := n27_x3) (hintWords 512 56 [0x63f45b3d81f6ca0087ad15f861cc2a1242c46cd5d00006b833005a0021600879f2c90a84ace0806a45255b859c6cc01a9d7eb8011fd380152005947800,0x100dac0201b5812d56909d842800]) n27_cfg n27_l3 n27_len3 rfl (by decide +kernel)
def n27_d4 : List (List Nat) := (((n27_d4_0 ++ n27_d4_1) ++ (n27_d4_2 ++ n27_d4_3)) ++ ((n27_d4_4 ++ n27_d4_5) ++ (n27_d4_6 ++ (n27_d4_7 ++ n27_d4_8))))
theorem n27_l4 : LevelN true n27_T 4 n27_d4 := (LevelN_append (LevelN_append (LevelN_append n27_l4_0 n27_l4_1) (LevelN_append n27_l4_2 n27_l4_3)) (LevelN_append (LevelN_append n27_l4_4 n27_l4_5) (LevelN_append n27_l4_6 (LevelN_append n27_l4_7 n27_l4_8))))
def n27_x4 := toC16 n27_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len4 : 530 = n27_d4.length := by decide +kernel
def n27_d5_0 := [[AO,GP,IJ,KB,MC],[FX,GP,IJ,KB,MC],[AY,GP,KB,MC],[GP,HS,KB,MC],[BJ,GP,IJ,KB,MC],[GP,IJ,KB,LA,MC],[EF,GP,IJ,KB,MC],[ER,FH,GP,IJ,KB,MC],[AO,ER,GP,IJ,KB,MC],[ER,FX,GP,IJ,KB,MC],[K,ER,GP,IJ,KB,MC],[ER,GP,IJ,JR,KB,MC],[ER,GP,IJ,KB,MC,MO],[P,ER,GP,IJ,KB,MC],[BJ,ER,GP,IJ,KB,MC],[GP,IJ,KB,KP,MC],[GP,HH,IJ,KB,MC],[CR,GP,IJ,JR,KB,MC],[CR,GP,IJ,KB,MC,MO],[P,CR,GP,IJ,KB,MC],[BJ,CR,GP,IJ,KB,MC],[DA,GP,KB,MC],[DZ,GP,IJ,KB,MC],[FH,FX,GP,IJ,KB,MC],[FH,FX,IJ,KB,MC],[K,FH,GP,IJ,KB,MC],[DM,FH,IJ,KB,MC],[AY,FH,GP,IJ,MC],[AY,FH,GP,MC],[FH,GP,HS,IJ,KB,MC],[FH,GP,HS,KB,MC],[N,FH,GP,IJ,KB,MC],[CE,FH,GP,KB,MC],[BJ,FH,GP,IJ,MC],[K,IJ,KB,LI,MC],[GP,KB,LI,LW,MC],[AY,GP,IJ,KB,LI,MC],[AY,GP,KB,LI,MC],[GP,HS,IJ,KB,LI,MC],[GP,HS,KB,LI,MC],[N,GP,IJ,KB,LI,MC],[CE,GP,KB,LI,MC],[GP,IJ,KB,LI,MC,MO],[BJ,GP,IJ,KB,LI,MC],[GP,IJ,KB,LB,MC],[AI,AO,GP,IJ,KB,MC],[AO,GP,HQ,IJ,KB,MC],[AM,AO,GP,IJ,KB,MC],[AM,GP,IJ,KB,MC],[AO,GP,IJ,KB,MC,ME],[I,AO,GP,IJ,KB,MC],[AO,GP,IJ,KB,KQ,MC],[GP,IJ,KB,KQ,MC],[AO,FX,GP,IJ,KB,MC],[AO,IJ,KB,MC,ML],[K,AO,GP,IJ,KB,MC],[K,AO,IJ,KB,MC],[AO,GP,HK,IJ,MC],[AO,GP,KB,LW,MC],[AO,AY,GP,IJ,KB,MC],[AO,AY,GP,IJ,MC],[AO,AY,GP,KB,MC],[AO,AY,GP,MC],[AO,GP,HS,IJ,KB,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l5_0 : LevelN true n27_T 5 n27_d5_0 :=
  levelStep_fast (nl := 530) (nx := n27_x4) (hintZip n27_h 1279 (hintWords 32 102 [0x210be21000007c07f9d4711c4429488297e8f910427c452884318c4840be0003e09fe610000158024ffc9318e6007c90ffc908412908424f801f086031c024,0x64f8e03cfffff885f17fff7be6227fe40801f005e30007f003fff8a1f10ec11fc6110bfff84611fff6b0000010002541ff9004002a31d462affe10fc0000003,0x107c00fffe10c043140701c04284201084210843f1885ff8bff013e21881f00c41ffc00113e21fc3f0105f1783f0087300c1210fe018013693e21e46386022,0x3e310bff003e421088fa3e82209f10842108621e5024205ff809f1883ff87e21841f00c41ffc000fc021fc24f903f0fff39885314c2127fe49801304c4108421,0x3fff80010ffeb0843f0ffe1fffff07fe927ff95901f07feb5affffffff5fd6b0856b5fd6002c215ad600017fffc21093ff07e7f0008427fe427fe42040008863,0x158563fffffe7528ff001473884a57fea17d59c6318f88631089f17d1f47fe42109f213ffc7ff8fa11827c99c671ffa328c607918f38813f8ce02127ffffffff,0x281a53f40a694fd3fffd29f0d094a53ffffffff800401084f9084c7ff8f87e1f93ff67fef631ff0018f7c18ace73f66723c8fecc8f1f10c9f57c2407c1f5673f,0x3e738bfffffffa1e8739ce751fe707fe339c5f08444fffe1414bffa09f421084111ff8d0815bff4406840be30861f0fff631bf61dbe4ffd1687ed6fdad6b1096,0x3fff83e0ffffff8c4317fe1a5021a0021080215841f27fe40041ffffe10801f07ffff87f47801f7c2947bdef63cfffbde3fffef07e9f004073800707fe73fdff,0x20083ffe73e310c5ffa7e9f809f22404fffe127fff227ff07fff07ff0ffc24fc3fffa529f83fffffe94ad7ffffe218c5ffffff5ffe06861010da287ffff8c21,0x3ff08463fff24fa7e94a53f4fffffffe9fa5340a5244a5294a524227fff8521f809ffc3e0201294a489225294a53fffffffa7e94d03fffc9f4fc0b2001ffffff,0x104213ff843fff94bf4208440c628360dffd10437ed835a10b5a31c0706e48118461841a4f8443188230c21ff93f027ff0812d627cc6fc07685ad9241bf6fe0d,0x41ad6b7ff0886310bff123fffa3fffb7ff6ffe8fa1bffffe42110380fedf93e4ffc88]) (hintWords 512 56 [0x2b940b85b2d13cb2562c154a84e2695cac1c0e07038552a148a61c29144a04f0c86432190c9389a482213096402511c8646211249047231008a44219088240,0x42a10968341205007f3f1f4f87b3d1e4f0773b1c8dc403a9d0e672389c09640379b8da6b32980c46c359a8d2683219cbe6632990c46331184c05f2e948bc5d,0x409d53c9d40271369a4ca4918873f9f8f0744c25c867d4b22d0c7c3b9092a9449a492290451ed1e29470991a8c458991426130984c26448991087431ccde24,0x5e90c32bc5dac174b95c2a56eb60cad568a859ac884a758ac032af0cab832ad5606556195306554a95429d4ca54fa651c8841a08f2445224946a250a813e8d,0x6bb5882cd6ab51a6d220b388ad125b419ece66b3196ca6493990c7629008ac2602f97ab6592b18e445510032b0631158a19622ad86c20c86432c10cb017ebe,0x7fbf9fafc7dbe9bef97c3ddcadc7b101eaf479bc9e289783bddced663908040673b1d6ea74ba1cee672b91c62613389c2e06fb759c266f375b8db6d101b2d8,0x1ff188bc59fcf77abb62b1489c4a231087b81bcd667c3a1b0c7ebd2170a84c21ced37e3ce0ec88341484fb79399a504213e9e21981c0a0300])) n27_cfg n27_l4 n27_len4 rfl (by decide +kernel)
def n27_d5_1 := [[AO,GP,HS,KB,MC],[N,AO,GP,IJ,KB,MC],[AO,CE,GP,KB,MC],[AO,GP,IJ,JR,MC],[AO,GP,IJ,KB,MC,MO],[AO,BJ,GP,IJ,KB,MC],[AO,BJ,GP,IJ,MC],[FD,GP,KB,MC],[GP,IJ,KB,MH],[GP,GZ,IJ,KB,MC],[GP,GZ,IJ,KB],[DF,FX,IJ,KB,MC],[DF,GP,HS,IJ,KB,MC],[DF,GP,HS,KB,MC],[N,DF,GP,IJ,KB,MC],[CE,DF,GP,KB,MC],[EK,FX,GP,IJ,KB,MC],[CW,FX,GP,IJ,KB,MC],[FF,FX,GP,IJ,KB,MC],[FX,GP,IJ,KB,LG,MC],[GP,IJ,KB,LG,MC],[AM,FX,GP,IJ,KB,MC],[DH,FX,GP,IJ,KB,MC],[FX,GP,HK,IJ,KB,MC],[FX,GP,KB,LW,MC],[AY,FX,GP,IJ,KB,MC],[AY,FX,GP,KB,MC],[FX,GP,HS,IJ,KB,MC],[FX,GP,HS,IJ,KB],[FX,GP,HS,KB,MC],[FX,GP,HS,KB],[N,FX,GP,IJ,KB],[CE,FX,GP,KB,MC],[FX,GP,IJ,JR,KB,MC],[FX,GP,IJ,KB,MO],[BJ,FX,GP,IJ,KB,MC],[BJ,FX,GP,IJ,KB],[GP,HK,IJ,KB,MC,ML],[GP,KB,LW,MC,ML],[AY,GP,IJ,KB,MC,ML],[AY,GP,KB,MC,ML],[GP,HZ,KB,MC],[GP,IJ,JW,MC],[BK,GP,IJ,KB,MC],[BK,GP,IJ,MC],[GP,HY,KB,MC],[GP,IJ,KB,KC,MC],[K,GP,HK,IJ,KB,MC],[K,GP,KB,LW,MC],[K,AY,GP,IJ,KB,MC],[K,AY,GP,KB,MC],[K,GP,HS,IJ,KB],[K,GP,HS,KB],[K,BJ,GP,IJ,KB],[GP,IJ,KB,KT,MC],[DM,GP,HK,IJ,KB,MC],[DM,GP,KB,LW,MC],[AY,DM,GP,IJ,KB,MC],[AY,DM,GP,KB,MC],[DM,GP,HS,IJ,KB,MC],[DM,GP,HS,KB,MC],[CE,DM,GP,KB,MC],[DM,GP,IJ,JR,KB,MC],[BJ,DM,GP,IJ,KB,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l5_1 : LevelN true n27_T 5 n27_d5_1 :=
  levelStep_fast (nl := 530) (nx := n27_x4) (hintZip n27_h 1466 (hintWords 32 102 [0x2007fe0f93fff91a46a521204810009f213ff4a58f7b3f0843ff8421fffc0007fef7e5838406d493fff83e0ffe10ffdbf6fd3f4fd473abfff801f39c5ff894a,0x9f200000000120421084210908420421084210843f10842108621fc410843fffd3f4fc846ffedffc21ffc0007c84080000909fffc90ffc3f00400ffe1ff87e9,0x3fffad610ad610000158421ffc3f2109f2108427ffffffe10842108421084210908427fffffffff90810900020863f8c42f84210842100400000000000007c84,0x27ffffe37fd8f7bfff780007bf2f7bcfffb1e378feffbfff00867f8420f81ff52beaf9cfff9d4739fff3800039d47108e7ffce739fe4fffe011c67107e15afff,0x639909ffffff218d2f83eb17fe2fffebf9020fcc20fffff4ffe408001fffffffc6218b7ffff74a2c20083e05fd7f083fff841f27ff4f93fffcfff94c4008e42,0xf20ca4190c731ce411846100260003e110c6208c33ffd052a17ffafe8413ff214bf97ff29cffff8be294a7f10c6204be1f8be29cfff9fff3fd8c6b4e6b5dad3,0x1f04e7f9ce6f98e53ffc630001ffcc000fc1ffcbff97cff3ffe7fffe797ffff9c731fe40003e007c13ffce000000fffff01d5ffa8e3188009ca7297c00ffcf3,0x22ffe1ffd7ffafe427fe40000097ff2ffc21f902109000ffc1f27e7ff84810fc1f003e097fe1004005ac1f21000ffff35fc24f87e127c0f0001ff81ecffd80,0x42000000802108421084a5f97e5290a42a0a52a3ff4211f2fca51145f2fca537fe4194a2fffe000be031866198df37cc6f9be6310c4f94d6318d6fdbe418be0,0x2108400003fffffff0842100000003fffffffffc010842100000000431fc6217c21084000000000000f9084f90000000009021084210840000000000001085f,0xa6b18dff98dff98c3198c437cd337be02ffe110c40f8000000000000018be21fc62ffc3f0ffff00000000000004217c42000003fcff388e2000000000000020,0x3fff9fe7f9fc00001f003e007fdff7be007fe7f9fc10800018c00f8260f94a8297fffffe52fcbe37ca5217e5f9442297ff294beffc1e11465103e031be6ffcdf,0x3fffa0d635adfb7e76fd87625bf63191f27c41f87e007fff087ff18862ffffffa42908020083e10843fffffffffe007bfff7c3f0fc800000007c1f07ffefffc7,0x1ff78000fffff7bc7f783fff800039fff3fc0751fe711c67003ff0cc4719e61184a82a108ffd1f4108847fe8414bffffffb7fe840be8ffc9f12068f83e108be1,0xffc9ffffe10fc81ffffff849f207e107c00001eff81ec]) (hintWords 512 56 [0x813e5df2d894b2572a713661b0580c2996ec20112530c6d101d64492c7a512793494872491ba9d2e16bb56444390c823f1e8942a3b007c3ba391b743523519,0xa04da6a2914d24533f9a5228e29a35167d3d99cca894314d0a7931a0d027f3e9ecf14b3b198ce7539198ce71379b4d4673419cce6531984bc6432970a64d1f,0xb65aed569b459ecc46b034aad55a8d948d64b1d8ac360aed7c8b5eaeb45c95cadd69a240acd62af56aad519876a9d4aa27a68d3ea14f3953a9a402a532974a,0xa0205ab5923e167e80c211f0782b9607013e771fcf17fbf5f6c35ea9542f97bbd5c6f33d3f5e2eed4ac5da787da55d6e8ed3e1dda757b9dcae370b7dbada7b,0xcee7336f57a66b3398cb8df2c3779e5729931be4b2237796431ef1c75d6ceef419e6c553c6dcb198bc561af682addc6b84024626e966c4122f587a6d688186,0x7f3f5eea7436c849a6236c760247e6bf5c24d6891f6a6d60934bab7d6ab53a8d3e9b4a4025b710ba47b21347a21c0e343a01c6733796c96447190cfe787239,0xe724381c130738026dff208041e3f1b8bc4e1f0b83c0df8984db3d6c0a02f9552237db2deef37648dd6e765b8dbc01f0a943edb6a471209368ff540906fb3,0x11c48e38739fdb20763b41c137678c41ec2378a1c0e75c381c0e73fac8cea91f881cea22c4c46e1f0ba7d2e8f439e1ce7734388ae0f3397ca])) n27_cfg n27_l4 n27_len4 rfl (by decide +kernel)
def n27_d5_2 := [[BX,GP,IJ,KB,MC],[CN,GP,IJ,KB,MC],[GP,KB,LW,MC,MO],[BJ,GP,KB,LW,MC],[GP,KB,LM,MC],[FO,GP,IJ,KB,MC],[GP,IJ,KB,KH,MC],[AY,GP,IJ,KB,MC,MO],[AY,BJ,GP,IJ,KB,MC],[AY,GP,GY,KB,MC],[AY,FO,GP,KB,MC],[AV,GP,KB,MC],[AY,GP,KB,MC,MF],[AY,GP,KB,KH,MC],[GP,KB,KH,MC],[AY,GP,KB,MC,MO],[AY,BJ,GP,KB,MC],[BU,GP,IJ,KB,MC],[GP,IJ,KB,LR,MC],[GP,HS,IJ,JR,KB,MC],[BJ,GP,HS,IJ,KB,MC],[GP,HS,JM,KB,MC],[BU,GP,HS,KB,MC],[GP,HS,KB,LR,MC],[GP,KB,LR,MC],[CB,GP,HS,KB,MC],[GP,HS,JR,KB,MC],[BJ,GP,HS,KB,MC],[GD,GP,IJ,KB,MC],[GP,IJ,KB,KD,MC],[GP,KB,KM,MC],[CE,GP,JR,KB,MC],[BJ,CE,GP,KB,MC],[IJ,KB,LF,MC],[AQ,GP,IJ,KB,MC],[AQ,IJ,KB,MC],[BE,GP,KB,MC],[GF,GP,IJ,KB,MC],[GF,IJ,KB,MC],[DO,IJ,KB,MC],[GP,IB,KB,MC],[GB,GP,IJ,KB,MC],[GP,HX,KB,MC],[P,BJ,GP,IJ],[AM,BJ,GP,IJ,KB,MC],[BJ,GP,HC,IJ,KB,MC],[AD,BJ,GP,IJ,KB,MC],[BJ,FJ,GP,IJ,KB,MC],[FJ,GP,IJ,KB,MC],[AV,BJ,GP,IJ,KB,MC],[AV,BJ,GP,KB,MC],[X,BJ,GP,KB,MC],[BJ,GP,HM,IJ,KB,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l5_2 : LevelN true n27_T 5 n27_d5_2 :=
  levelStep_fast (nl := 530) (nx := n27_x4) (hintZip n27_h 1432 (hintWords 32 102 [0x7530abf31bf6b7cc61986637cdf31be6f9aa63189f2fcd631be6f9be4f9095a8855157fff934218003a801500aa2f843f80850ffc84843e007c6108e010c322,0x42d1402d685a17fe1f87fff8b5a16442cfffff8b28467e007c231845910428cc04318fff37cca17cdffabff31bfffffff57feaad7ffa90c4312a4fffe4d12a3,0x3e818f23213e217c59c89024090847ca82ffe840c684108847fff4210847c56fa048409022544318be01801520ca517fff18015f82a2ffc6018345d1442d0340,0x3fffffecfffff6085ff8ca327fe8fa3fff9445108452eb5f17c4528ca527ca8297ff2ffff288a5288dff94aaffca5ffd5ffffeaf885f1084210bfffffffffca5,0x64ffc8000821382622148527fff210852fd08fffffffeb51d46518be2294a42948527ca8297e5f97ff20ca32944517cbf294df1085ff97e560f451fd9ff97e5,0x3e2f9c473ffe7f9ce739c42382a4f886316863a834310c44f8ea3d7fe30007ff8abf3185f19803f8c0207c42ffc5fffc3f0ffff17fe2f885ffffff17ce7f8c00,0xc6fa84217fe637ffffffff57fff50c001ffe217fea128421085ff9fe7fffe2ffc5ff8bfffffffffc4239c43003e018feaffd4738847000e018ce7ffce7fa8ef,0xa057fffffe0fffe05000218ea310bff39fea00000028000694afabe31284350c40ffd47fabff51d5f57fe21285ffabe30006217c4af9cea1fcc61ffff,0x3ec7b01ad6becd687a1fd9a18be52fffff94bf60c63f94bffffff67ffffb0000000000000188551d47510ab5a83e1f87fff80029801ffce6000004ffc9308660,0x13f21084ffffff801f0042010c6221034a0494a1021a0421ffe94ffc21087e4213e400000603fff82b5afff503000fbdff18abfa8c756000003000f83ec7fd9f,0x3ff00000ffc000017ffafffffc000003ff844318800214a4f94bf27c84213e22944210c43d14421088449124ffd29fffe4213e4fa53f21089fffff213ff213e9,0x8109043188000000000000003e217c4200000f815ffa842108000000000000fffffffc20000000842108421000000000000000ffffffac000017ffafff,0x3ffffc3ffffe020095fffffffc3ffffffffffff87fffffffffffffffff00000003e000000f80000000000000008621fc4000004210821085f010000008400084,0x7f330ccfffffd30c6fffffffebffd45fafcaa2abffffd4a297ffffffffffff1d6bf156bff8ffffffffffc800102000442f8c63f8bfffffe02009fafffff87ff,0xffea2]) (hintWords 1024 51 [0x10723dcb5b0c82b9eb5ade478de17a84a7a5c96b9695a1e879de6795062b5e478dad59d05131e23484a0d5e10d435781df779662adab59504775646a98e77164,0x947d5f17e1f77411324c490f44c73db25c9714490a2c0921244a7397044509440af245f65b8917d5f47cdf25bd0f421f10a5ee0d5f07bded7b9ed731947b16b,0x247514a460b30902445e086cd754360734e03809fb7e04c13206816045d10c805fa0d60380a01801d3749985cdff7f9fd7f11542cb1255fb7e9d165df95b914,0x18046a14514b884e0e0902484dd56d97f5e17e470b76d82446a128461083c378397d5dd1b82e0a8360c82e0a0d4350d4350d4350d5b45d917825422d0350d424,0x9b4862487c4c8761c8597b47c99132233521b8557a47a228862087c3d0f5b9608bb12a1e0d5e98761c86dd66e1815e61a8661885d46474ba2e616854350d5b7,0x1d9534670b42d164411022e0fa208303e0f9864989f8b22b8c4d5131d8496308be2e8a8498b4498022c8ae2a75d858a62889e26491233049e611218952227148,0x2380d44a625293103b819f07803b09836815ef77c368dd548d8360da35811de368c31a4360d85b10045769874a0498c02d88a0d0b42d38e348cc2d0b6328be21,0x23d62d2b9364c92e483423c6f0a292a49920c771c408ee476292a91a4512e428e9bb2864490cd0908ec56c6b0fc3f176419003f0fe3f8fa3d8f23b8ea388e43d,0x9044c901be6352d2924c92a46911e478e2c8ac4c8fdbd6312c28e4b9264590e0380a518761c9423e7ba0b8c62381de276d5c32cc693e4e100d0])) n27_cfg n27_l4 n27_len4 rfl (by decide +kernel)
def n27_d5 : List (List Nat) := (n27_d5_0 ++ (n27_d5_1 ++ n27_d5_2))
theorem n27_l5 : LevelN true n27_T 5 n27_d5 := (LevelN_append n27_l5_0 (LevelN_append n27_l5_1 n27_l5_2))
def n27_x5 := toC16 n27_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len5 : 181 = n27_d5.length := by decide +kernel
def n27_d6 := [[ER,GP,IJ,KB,MC],[CR,GP,IJ,KB,MC],[FH,GP,IJ,KB,MC],[GP,IJ,KB,LI,MC],[AO,GP,IJ,KB,MC],[DF,GP,IJ,KB,MC],[FX,GP,IJ,KB,MC],[GP,IJ,KB,MC,ML],[K,GP,IJ,KB,MC],[DM,GP,IJ,KB,MC],[GP,HK,IJ,KB,MC],[GP,KB,LW,MC],[AY,GP,IJ,KB,MC],[AY,GP,KB,MC],[GP,HS,IJ,KB,MC],[GP,HS,KB,MC],[N,GP,IJ,KB,MC],[CE,GP,KB,MC],[GP,IJ,JR,KB,MC],[GP,IJ,KB,MC,MO],[P,GP,IJ,KB,MC],[BJ,GP,IJ,KB,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l6 : LevelN true n27_T 6 n27_d6 :=
  levelStep_fast (nl := 181) (nx := n27_x5) (hintZip n27_h 1170 (hintWords 32 102 [0x6318c431886318c210842108461084210fc2008021090210fc2108c210843ffffe318c6218c4318c61f87e1f87e108c63087e2008021088210be21082108c63,0x6108421107fffffe40fc2108421084210902108421f9084213f9fe7ffcfc9f2132427c3f0ffe109084084390ffe401004210210fc4420f231932227c84fffff,0x2109021f882108463084210843ff93ff27e1f87ff0ffffffc3e40ffff0fc810842420601fffe0f83fff842117c701c05f21081080200fc3f27c81f87fffffff,0x3ff07c1ffcfe007ffffcffffcfe108000083e1f87ff0cc3f08424ffffff93e2f8e6398be000084213ffffffff9084f9021087e120421084210843ff84200fc01,0x7fff87e1f87e000080003e0003e20000018c00003e000000f83e000000f8080000001806000000f804000000003fffffff00400000000803f0842108421,0x3ffffc9f2108418c6308be208842f801fffc00ffffffffff00400004210843f084210fc2120421f842110421184210001f0000000000003e0f83fffffff00400,0x631887ffffe4fffff2086318c621fc401004210c631887f104411084318c7f1fc9f20fe3fffff18c6327fe42108418c6310c6310c631fc401004210c63f8c43,0x1f18c630000300c6218c6218c6320842f88420001ff801fffffff886318c621845f1044217c9f27ffff93ffffc9ff8bff10c63f8be2f93e418c4318c4318c63,0x1fffffff8c6318fe318c631800000060000001886318c00003e0fffff18c63000040001f0001f1801f000010001f003e318fff17fe2ffc00fffffffc5ff8be0,0x1ffffff27c010000007c1f0000007c04ffc9ffffe420000203e420000fe800fff44213441ebe4110641e844f801f27c8421024f93e4f9024213fad7fe007fe0,0x75f8bffffc3f0fffff80800000000000003e4213e40000021084fffff00004003e20000018c00003e00002000000003e0000000100300c000001f0080000000,0xf808000084fd400ffebfffea4ffc00ffc9ffffe4fd6bf210800005f18ff5]) (hintWords 256 64 [0x7c7b7a79787776754874737271706f6e6d6c6b6a4069196819676619656463196261605f5e5d5c5b5a5958574756554054535251504f4e4d4c4b4a4948474645,0xaead41acabaaa937a8a7a637a576a4a3a2a1a09f9e9d9c9b9a9998978b7558574996709594939291908f298e298d8c29298b8a898887868584838281807f7e7d,0xcccbcac9c8c7b9b1a7997c7b645bc6c5c4c3c242b8b0a6987a63c142b7afa59779c0bfbebd1cbcbb1cbab9b81cb75a41b6b5b4b324b2b1b024af78776259244a,0x83e3e2e1514be0dfbda08f82696043de9f8e81685fdd43dcdbdad9cbd8d7bcb49e9d8d80675ed6d5d4d3d2bbb39c9b8c7f665dd1d0cfbab2a89a7e7d655ccecd,0xebe0dbd4d0c8c3bfb5a4a386856b61544ef4f3cbf2f1f0efeeed70eceb3d3d533d3d4deae944e835cfc7c235e7e6e5a2846a5235354c44dfdad3e4bea1])) n27_cfg n27_l5 n27_len5 rfl (by decide +kernel)
def n27_x6 := toC16 n27_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len6 : 22 = n27_d6.length := by decide +kernel
def n27_d7 := [[GP,IJ,KB,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l7 : LevelN true n27_T 7 n27_d7 :=
  levelStep_fast (nl := 22) (nx := n27_x6) (hintWords 128 73 [0xab529d2a2128049f3824d992c24a93223c68b121c28210240]) n27_cfg n27_l6 n27_len6 rfl (by decide +kernel)
def n27_x7 := toC16 n27_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len7 : 1 = n27_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 8 :=
  lowSearch n27_B n27_l7 (by decide +kernel)
def n28_T : Nat := 0x2cec2cec2cec2cec
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s0 : SliceProp true n28_R n28_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n28_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s1 : SliceProp true n28_R n28_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n28_B n4_B n4_L (by decide +kernel)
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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n28_PM n28_QM n28_C16 [] := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_h : List Nat := [1,0,2,3]
def n28_d4 := [[GP,IJ,KB,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l4 : LevelN true n28_T 4 n28_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x5e50]) n28_cfg (LevelN_nil true n28_T 3) rfl rfl (by decide +kernel)
def n28_x4 := toC16 n28_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len4 : 1 = n28_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 5 :=
  lowSearch n28_B n28_l4 (by decide +kernel)
def n29_T : Nat := 0x7e7e7e7e7e7e7e7e
def n29_R : List Nat := [0,1,2]
def n29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := []
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by simp [n29_Z]
def n29_C : List (Nat × List (Nat × Nat × Nat)) := []
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,3,4,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [2,4,8,16,32,64]
def n29_QM : List Nat := [1,0x80]
def n29_C16 := toC16 n29_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 0 0 3 6 2 4 0x555 0xfff n29_PM n29_QM n29_C16 [] := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_h : List Nat := []
def n29_d2 := [[ER,JQ,KB],[GP,IJ,KF],[EZ,IJ,KB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l2 : LevelN true n29_T 2 n29_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n29_cfg (LevelN_nil true n29_T 1) rfl rfl (by decide +kernel)
def n29_x2 := toC16 n29_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len2 : 3 = n29_d2.length := by decide +kernel
def n29_d3 := [[ER,GP,IJ,KB],[GP,IJ,JQ,KB],[AO,GP,IJ,KB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3 : LevelN true n29_T 3 n29_d3 :=
  levelStep_fast (nl := 3) (nx := n29_x2) (hintWords 16 128 [0xb400]) n29_cfg n29_l2 n29_len2 rfl (by decide +kernel)
def n29_x3 := toC16 n29_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len3 : 3 = n29_d3.length := by decide +kernel
def n29_d4 := [[GP,IJ,KB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4 : LevelN true n29_T 4 n29_d4 :=
  levelStep_fast (nl := 3) (nx := n29_x3) (hintWords 32 102 [0x8a1497088359420]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_x4 := toC16 n29_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len4 : 1 = n29_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 5 :=
  lowSearch n29_B n29_l4 (by decide +kernel)
def n30_T : Nat := 0x3dfc3dfc3dfc3dfc
def n30_R : List Nat := [0,1,2,3]
def n30_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s0 : SliceProp true n30_R n30_T (0x5555,5,[1,2,3],false) :=
  mkSlice (w := 0) n30_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s1 : SliceProp true n30_R n30_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n30_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s2 : SliceProp true n30_R n30_T (0xff00,4,[1,2,0],true) :=
  mkSlice (w := 8) n30_B n5_B n5_L (by decide +kernel)
def n30_Z : List SliceD := [(0x5555,5,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xff00,4,[1,2,0],true)]
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n30_s0
  · exact n30_s1
  · exact n30_s2
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[],[2,3,4,5,6,7,8,10,11,12,13],[0,1,9,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [4,8,16,32,64,0x80,0x100,0x400,0x800,0x1000,0x2000]
def n30_QM : List Nat := [1,2,0x200,0x4000,0x8000]
def n30_C16 := toC16 n30_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 7 7 31 11 5 32 0x4210842108421 0x7fffffffffffff n30_PM n30_QM n30_C16 [] := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_h : List Nat := [0,2,1,3,4,5,6]
def n30_d5 := [[GP,IJ,KB,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l5 : LevelN true n30_T 5 n30_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x124924b58c0010040001000]) n30_cfg (LevelN_nil true n30_T 4) rfl rfl (by decide +kernel)
def n30_x5 := toC16 n30_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len5 : 1 = n30_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 6 :=
  lowSearch n30_B n30_l5 (by decide +kernel)
def n31_T : Nat := 0x2eec2eec2eec2eec
def n31_R : List Nat := [0,1,2,3]
def n31_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s0 : SliceProp true n31_R n31_T (0xaaaa,5,[1,2,3],false) :=
  mkSlice (w := 1) n31_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s1 : SliceProp true n31_R n31_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n31_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s2 : SliceProp true n31_R n31_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n31_B n4_B n4_L (by decide +kernel)
def n31_Z : List SliceD := [(0xaaaa,5,[1,2,3],false),(0xf0f0,3,[0,1,3],false),(0xff00,3,[0,1,2],false)]
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n31_s0
  · exact n31_s1
  · exact n31_s2
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[],[2,3,5,6,7,9,10,11,13],[0,1,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [4,8,32,64,0x80,0x200,0x400,0x800,0x2000]
def n31_QM : List Nat := [1,2,16,0x100,0x1000,0x4000,0x8000]
def n31_C16 := toC16 n31_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 8 8 127 9 7 128 0x102040810204081 0x7fffffffffffffff n31_PM n31_QM n31_C16 [] := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_h : List Nat := [0,1,2,3,4,5,6,7]
def n31_d5 := [[GP,IJ,KB,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l5 : LevelN true n31_T 5 n31_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0xa3f25612c2401200000]) n31_cfg (LevelN_nil true n31_T 4) rfl rfl (by decide +kernel)
def n31_x5 := toC16 n31_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len5 : 1 = n31_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 6 :=
  lowSearch n31_B n31_l5 (by decide +kernel)
def n32_T : Nat := 0x3dec3dec3dec3dec
def n32_R : List Nat := [0,1,2,3]
def n32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s0 : SliceProp true n32_R n32_T (0x5555,4,[1,3,2],false) :=
  mkSlice (w := 0) n32_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s1 : SliceProp true n32_R n32_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n32_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s2 : SliceProp true n32_R n32_T (0x3333,3,[2,3,0],false) :=
  mkSlice (w := 0) n32_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s3 : SliceProp true n32_R n32_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n32_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s4 : SliceProp true n32_R n32_T (0xff00,4,[1,2,0],true) :=
  mkSlice (w := 8) n32_B n5_B n5_L (by decide +kernel)
def n32_Z : List SliceD := [(0x5555,4,[1,3,2],false),(0xaaaa,4,[1,2,3],false),(0x3333,3,[2,3,0],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[1,2,0],true)]
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n32_s0
  · exact n32_s1
  · exact n32_s2
  · exact n32_s3
  · exact n32_s4
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(3,[]),(4,[]),(3,[(1,0,1)]),(4,[(1,0,2)]),(3,[(2,0,1)]),(4,[(3,0,2)]),(0,[(0,0,2)]),(1,[(0,0,2)]),(0,[(0,1,2)]),(1,[(0,1,2)])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[[]],[2,3,5,6,7,8,10,11,12,13],[0,1,4,9,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [4,8,32,64,0x80,0x100,0x400,0x800,0x1000,0x2000]
def n32_QM : List Nat := [1,2,16,0x200,0x4000,0x8000]
def n32_C16 := toC16 n32_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 13 13 63 10 6 64 0x41041041041041 0xfffffffffffffff n32_PM n32_QM n32_C16 [] := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_h : List Nat := [0,1,2,4,3,6,8,5,7,9,10,11,12]
def n32_d3 := [[BI,IJ,KB,MC],[IJ,KB,KE,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l3 : LevelN true n32_T 3 n32_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n32_cfg (LevelN_nil true n32_T 2) rfl rfl (by decide +kernel)
def n32_x3 := toC16 n32_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len3 : 2 = n32_d3.length := by decide +kernel
def n32_d4 := [[BZ,IJ,JQ,KB,MC],[CE,IJ,JQ,KB,MC],[IJ,JQ,JR,KB,MC],[BR,BZ,IJ,KB,MC],[BR,CE,IJ,KB,MC],[BR,IJ,JR,KB,MC],[CN,GP,IJ,KB,MC],[BY,GP,IJ,KB,MC],[GP,IJ,IS,KB,MC],[BZ,GP,IJ,JR,MC],[CB,GP,IJ,KB,MC],[GP,HO,IJ,KB,MC],[CE,GP,IJ,JR,KB],[IJ,JR,KB,LF,MC],[AQ,IJ,JR,KB,MC],[GP,IJ,KB,LQ,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l4 : LevelN true n32_T 4 n32_d4 :=
  levelStep_fast (nl := 2) (nx := n32_x3) (hintWords 16 128 [0x122100121ed2]) n32_cfg n32_l3 n32_len3 rfl (by decide +kernel)
def n32_x4 := toC16 n32_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len4 : 16 = n32_d4.length := by decide +kernel
def n32_d5 := [[IJ,JQ,KB,MC],[BR,IJ,KB,MC],[GP,HK,IJ,KB,MC],[BZ,GP,IJ,KB,MC],[GP,HS,IJ,KB,MC],[CE,GP,IJ,KB,MC],[GP,IJ,JR,KB,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l5 : LevelN true n32_T 5 n32_d5 :=
  levelStep_fast (nl := 16) (nx := n32_x4) (hintWords 32 102 [0x1004401007618060836a42500018c22104001826020060001290000100440100e844a204020038021084210842110425319e21084210842138060340500421,0x642108321324b0e80e018c5ac41d845a1064f264802022e003031d0840884100080202e01800052800]) n32_cfg n32_l4 n32_len4 rfl (by decide +kernel)
def n32_x5 := toC16 n32_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len5 : 7 = n32_d5.length := by decide +kernel
def n32_d6 := [[GP,IJ,KB,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6 : LevelN true n32_T 6 n32_d6 :=
  levelStep_fast (nl := 7) (nx := n32_x5) (hintWords 32 102 [0x6424e44246031bc41104411044e0b441]) n32_cfg n32_l5 n32_len5 rfl (by decide +kernel)
def n32_x6 := toC16 n32_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len6 : 1 = n32_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 7 :=
  lowSearch n32_B n32_l6 (by decide +kernel)
def n33_T : Nat := 0xbfa0bfa0bfa0bfa
def n33_R : List Nat := [0,1,2,3]
def n33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n33_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s1 : SliceProp true n33_R n33_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n33_B n4_B n4_L (by decide +kernel)
def n33_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,3,[0,2,3],false)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n33_s0
  · exact n33_s1
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[],[1,3,4,5,6,7,8,9,11],[0,2,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [2,8,16,32,64,0x80,0x100,0x200,0x800]
def n33_QM : List Nat := [1,4,0x400,0x1000,0x2000,0x4000,0x8000]
def n33_C16 := toC16 n33_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n33_PM n33_QM n33_C16 [] := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_h : List Nat := [0,1,2,3]
def n33_d4 := [[GP,IJ,KB,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4 : LevelN true n33_T 4 n33_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x14e4]) n33_cfg (LevelN_nil true n33_T 3) rfl rfl (by decide +kernel)
def n33_x4 := toC16 n33_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len4 : 1 = n33_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 5 :=
  lowSearch n33_B n33_l4 (by decide +kernel)
def n34_T : Nat := 0xeea0eea0eea0eea
def n34_R : List Nat := [0,1,2,3]
def n34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s0 : SliceProp true n34_R n34_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n34_B n18_B n18_L (by decide +kernel)
def n34_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n34_s0
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[1,3,5,6,7,9,10,11],[0,2,4,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [2,8,32,64,0x80,0x200,0x400,0x800]
def n34_QM : List Nat := [1,4,16,0x100,0x1000,0x2000,0x4000,0x8000]
def n34_C16 := toC16 n34_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n34_PM n34_QM n34_C16 [] := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_h : List Nat := [0]
def n34_d4 := [[GP,IJ,KB,MC]]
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
def n35_T : Nat := 0xbea0bea0bea0bea
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0x5555,5,[1,2,3],false) :=
  mkSlice (w := 0) n35_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s1 : SliceProp true n35_R n35_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n35_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s2 : SliceProp true n35_R n35_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n35_B n4_B n4_L (by decide +kernel)
def n35_Z : List SliceD := [(0x5555,5,[1,2,3],false),(0x3333,3,[0,3,2],false),(0xcccc,3,[0,2,3],false)]
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n35_s0
  · exact n35_s1
  · exact n35_s2
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[],[1,3,5,6,7,8,9,11],[0,2,4,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [2,8,32,64,0x80,0x100,0x200,0x800]
def n35_QM : List Nat := [1,4,16,0x400,0x1000,0x2000,0x4000,0x8000]
def n35_C16 := toC16 n35_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 7 7 255 8 8 256 0x101010101010101 0xffffffffffffffff n35_PM n35_QM n35_C16 [] := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_h : List Nat := [2,1,0,3,4,5,6]
def n35_d5 := [[GP,IJ,KB,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l5 : LevelN true n35_T 5 n35_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x358c1041052492491081]) n35_cfg (LevelN_nil true n35_T 4) rfl rfl (by decide +kernel)
def n35_x5 := toC16 n35_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len5 : 1 = n35_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 6 :=
  lowSearch n35_B n35_l5 (by decide +kernel)
def n36_T : Nat := 0x3efc3efc3efc3efc
def n36_R : List Nat := [0,1,2,3]
def n36_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s0 : SliceProp true n36_R n36_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n36_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s1 : SliceProp true n36_R n36_T (0xaaaa,5,[1,2,3],false) :=
  mkSlice (w := 1) n36_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s2 : SliceProp true n36_R n36_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n36_B n18_B n18_L (by decide +kernel)
def n36_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,5,[1,2,3],false),(0xff00,4,[0,1,2],false)]
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n36_s0
  · exact n36_s1
  · exact n36_s2
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(0,0,1)]),(1,[(1,0,1)]),(1,[(2,0,1)]),(1,[(3,0,1)])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[],[2,3,4,5,6,7,9,10,11,12,13],[0,1,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n36_QM : List Nat := [1,2,0x100,0x4000,0x8000]
def n36_C16 := toC16 n36_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 7 7 31 11 5 32 0x4210842108421 0x7fffffffffffff n36_PM n36_QM n36_C16 [] := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_h : List Nat := [0,2,1,3,4,5,6]
def n36_d5 := [[GP,IJ,KB,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5 : LevelN true n36_T 5 n36_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x124924b58d0000001000040]) n36_cfg (LevelN_nil true n36_T 4) rfl rfl (by decide +kernel)
def n36_x5 := toC16 n36_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len5 : 1 = n36_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 6 :=
  lowSearch n36_B n36_l5 (by decide +kernel)
def n37_T : Nat := 0xaeaeac00aeaeac0
def n37_R : List Nat := [0,1,2,3,4]
def n37_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0x33333333,5,[0,3,4,2],false) :=
  mkSlice (w := 0) n37_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s1 : SliceProp true n37_R n37_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n37_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s2 : SliceProp true n37_R n37_T (0xf0f0f0f0,5,[1,0,3,4],false) :=
  mkSlice (w := 4) n37_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s3 : SliceProp true n37_R n37_T (0xff00ff00,4,[0,1,2,4],false) :=
  mkSlice (w := 8) n37_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s4 : SliceProp true n37_R n37_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n37_B n8_B n8_L (by decide +kernel)
def n37_Z : List SliceD := [(0x33333333,5,[0,3,4,2],false),(0xcccccccc,6,[0,2,3,4],false),(0xf0f0f0f0,5,[1,0,3,4],false),(0xff00ff00,4,[0,1,2,4],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n37_s0
  · exact n37_s1
  · exact n37_s2
  · exact n37_s3
  · exact n37_s4
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[(0,0,2)]),(3,[]),(1,[(3,0,2)]),(1,[(0,0,3)]),(4,[]),(1,[(3,0,3)]),(1,[(0,2,3)])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[],[6,7,9,11,13,14,15,17,19,21,22,23,25,27],[0,1,2,3,4,5,8,10,12,16,18,20,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [64,0x80,0x200,0x800,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000]
def n37_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x10000,0x40000,0x100000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n37_C16 := toC16 n37_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 9 9 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n37_PM n37_QM n37_C16 [] := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_h : List Nat := [0,1,3,6,2,4,5,7,8]
def n37_d6 := [[GP,IJ,KB,MC,MQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6 : LevelN true n37_T 6 n37_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x363816611331000000001000007665433211110000]) n37_cfg (LevelN_nil true n37_T 5) rfl rfl (by decide +kernel)
def n37_x6 := toC16 n37_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len6 : 1 = n37_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 7 :=
  lowSearch n37_B n37_l6 (by decide +kernel)
def n38_T : Nat := 0xbeaf3c00beaf3c0
def n38_R : List Nat := [0,1,2,3,4]
def n38_E : List (Nat × Nat × Nat) := [(0,16,17),(1,4,6),(2,2,6),(3,0,8),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0x55555555,6,[2,1,3,4],false) :=
  mkSlice (w := 0) n38_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s1 : SliceProp true n38_R n38_T (0xaaaaaaaa,7,[1,4,2,3],false) :=
  mkSlice (w := 1) n38_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s2 : SliceProp true n38_R n38_T (0x33333333,5,[0,3,4,2],false) :=
  mkSlice (w := 0) n38_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s3 : SliceProp true n38_R n38_T (0xcccccccc,5,[0,2,4,3],false) :=
  mkSlice (w := 2) n38_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s4 : SliceProp true n38_R n38_T (0xf0f0f0f0,5,[1,0,3,4],false) :=
  mkSlice (w := 4) n38_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s5 : SliceProp true n38_R n38_T (0xff00ff00,5,[4,2,1,0],true) :=
  mkSlice (w := 8) n38_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s6 : SliceProp true n38_R n38_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n38_B n35_B n35_L (by decide +kernel)
def n38_Z : List SliceD := [(0x55555555,6,[2,1,3,4],false),(0xaaaaaaaa,7,[1,4,2,3],false),(0x33333333,5,[0,3,4,2],false),(0xcccccccc,5,[0,2,4,3],false),(0xf0f0f0f0,5,[1,0,3,4],false),(0xff00ff00,5,[4,2,1,0],true),(0xffff0000,6,[0,1,2,3],false)]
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
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(5,[]),(6,[]),(3,[]),(0,[]),(4,[]),(1,[(0,2,3)])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[],[6,7,8,9,12,13,14,15,17,19,21,22,23,24,25,27],[0,1,2,3,4,5,10,11,16,18,20,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [64,0x80,0x100,0x200,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x8000000]
def n38_QM : List Nat := [1,2,4,8,16,32,0x400,0x800,0x10000,0x40000,0x100000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n38_C16 := toC16 n38_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 7 7 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n38_PM n38_QM n38_C16 [] := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_h : List Nat := [2,0,3,1,4,5,6]
def n38_d7 := [[GP,IJ,KB,MC,MQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l7 : LevelN true n38_T 7 n38_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0xa2924a939861861861249284c96c0d8]) n38_cfg (LevelN_nil true n38_T 6) rfl rfl (by decide +kernel)
def n38_x7 := toC16 n38_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len7 : 1 = n38_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 8 :=
  lowSearch n38_B n38_l7 (by decide +kernel)
def n39_T : Nat := 0xbf3faf00bf3faf0
def n39_R : List Nat := [0,1,2,3,4]
def n39_E : List (Nat × Nat × Nat) := [(0,8,9),(1,16,18),(2,0,4),(3,1,9),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s0 : SliceProp true n39_R n39_T (0x55555555,5,[2,1,4,3],false) :=
  mkSlice (w := 0) n39_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s1 : SliceProp true n39_R n39_T (0xaaaaaaaa,6,[1,2,3,4],false) :=
  mkSlice (w := 1) n39_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s2 : SliceProp true n39_R n39_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n39_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s3 : SliceProp true n39_R n39_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n39_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s4 : SliceProp true n39_R n39_T (0xffff0000,5,[3,2,1,0],true) :=
  mkSlice (w := 16) n39_B n10_B n10_L (by decide +kernel)
def n39_Z : List SliceD := [(0x55555555,5,[2,1,4,3],false),(0xaaaaaaaa,6,[1,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff0000,5,[3,2,1,0],true)]
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n39_s0
  · exact n39_s1
  · exact n39_s2
  · exact n39_s3
  · exact n39_s4
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(3,[]),(4,[]),(1,[(2,0,1)])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[],[4,5,6,7,9,11,12,13,14,15,16,17,20,21,22,23,24,25,27],[0,1,2,3,8,10,18,19,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [16,32,64,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x8000000]
def n39_QM : List Nat := [1,2,4,8,0x100,0x400,0x40000,0x80000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n39_C16 := toC16 n39_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 6 6 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n39_PM n39_QM n39_C16 [] := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_h : List Nat := [0,4,1,3,2,5]
def n39_d6 := [[GP,IJ,KB,MC,MQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6 : LevelN true n39_T 6 n39_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x9249246db000800005000924649249289000]) n39_cfg (LevelN_nil true n39_T 5) rfl rfl (by decide +kernel)
def n39_x6 := toC16 n39_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len6 : 1 = n39_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 7 :=
  lowSearch n39_B n39_l6 (by decide +kernel)
def n40_T : Nat := 0xaafc0000aafc00
def n40_R : List Nat := [0,1,2,3,4]
def n40_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,8,12),(3,2,10),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0x33333333,5,[0,2,3,4],false) :=
  mkSlice (w := 0) n40_B n17_B n17_L (by decide +kernel)
def n40_Z : List SliceD := [(0x33333333,5,[0,2,3,4],false)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n40_s0
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(0,0,3)]),(0,[(3,0,3)]),(0,[(0,1,2)]),(0,[(3,1,2)]),(0,[(1,1,3)]),(0,[(2,1,3)])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[],[10,11,12,13,14,15,17,19,21,23],[0,1,2,3,4,5,6,7,8,9,16,18,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000]
def n40_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x100,0x200,0x10000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n40_C16 := toC16 n40_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 9 9 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n40_PM n40_QM n40_C16 [] := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_h : List Nat := [0,1,2,3,4,5,6,7,8]
def n40_d5 := [[GP,IJ,KB,MC,MQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l5 : LevelN true n40_T 5 n40_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x87650000000004321]) n40_cfg (LevelN_nil true n40_T 4) rfl rfl (by decide +kernel)
def n40_x5 := toC16 n40_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len5 : 1 = n40_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 6 :=
  lowSearch n40_B n40_l5 (by decide +kernel)
def n41_T : Nat := 0xae00ae00ae00ae0
def n41_R : List Nat := [0,1,2,3]
def n41_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s0 : SliceProp true n41_R n41_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n41_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s1 : SliceProp true n41_R n41_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n41_B n9_B n9_L (by decide +kernel)
def n41_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n41_s0
  · exact n41_s1
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,0,1)]),(1,[(1,0,1)]),(1,[(1,0,1),(0,2,3)]),(1,[(2,0,1)]),(0,[(2,0,1)]),(1,[(0,0,2)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(1,[(3,0,2),(1,1,3)]),(1,[(3,0,2)])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[[]],[5,6,7,9,11],[0,1,2,3,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [32,64,0x80,0x200,0x800]
def n41_QM : List Nat := [1,2,4,8,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n41_C16 := toC16 n41_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 12 12 2047 5 11 2048 0x100200400801 0x7fffffffffffff n41_PM n41_QM n41_C16 [] := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_h : List Nat := [0,1,4,10,2,3,5,6,7,8,9,11]
def n41_d3 := [[GP,IJ,KB,LB],[R,GP,IJ,KB],[GP,IJ,KT,MC],[FL,GP,IJ,MC],[IJ,KB,LF,MC],[AQ,IJ,KB,MC],[GF,IJ,KB,MC],[DO,IJ,KB,MC],[P,BJ,GP,IJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3 : LevelN true n41_T 3 n41_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0xa4]) n41_cfg (LevelN_nil true n41_T 2) rfl rfl (by decide +kernel)
def n41_x3 := toC16 n41_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len3 : 9 = n41_d3.length := by decide +kernel
def n41_d4 := [[FH,GP,IJ,KB,MC],[GP,IJ,KB,LI,MC],[AO,GP,IJ,KB,MC],[DF,GP,IJ,KB,MC],[FX,GP,IJ,KB,MC],[GP,IJ,KB,MC,ML],[K,GP,IJ,KB,MC],[DM,GP,IJ,KB,MC],[GP,IJ,JR,KB,MC],[GP,IJ,KB,MC,MO],[P,GP,IJ,KB,MC],[BJ,GP,IJ,KB,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l4 : LevelN true n41_T 4 n41_d4 :=
  levelStep_fast (nl := 9) (nx := n41_x3) (hintWords 32 102 [0x2810500100672082305bdc1024200810708001314206b00118820]) n41_cfg n41_l3 n41_len3 rfl (by decide +kernel)
def n41_x4 := toC16 n41_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len4 : 12 = n41_d4.length := by decide +kernel
def n41_d5 := [[GP,IJ,KB,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5 : LevelN true n41_T 5 n41_d5 :=
  levelStep_fast (nl := 12) (nx := n41_x4) (hintWords 32 102 [0x2f6ad0010000000000082728c1ee6b02000000]) n41_cfg n41_l4 n41_len4 rfl (by decide +kernel)
def n41_x5 := toC16 n41_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len5 : 1 = n41_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 6 :=
  lowSearch n41_B n41_l5 (by decide +kernel)
def n42_T : Nat := 0x6f006f006f006f0
def n42_R : List Nat := [0,1,2,3]
def n42_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n42_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s1 : SliceProp true n42_R n42_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n42_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s2 : SliceProp true n42_R n42_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n42_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s3 : SliceProp true n42_R n42_T (0xcccc,4,[2,0,3],false) :=
  mkSlice (w := 2) n42_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s4 : SliceProp true n42_R n42_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n42_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s5 : SliceProp true n42_R n42_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n42_B n2_B n2_L (by decide +kernel)
def n42_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,1,3],false),(0x3333,4,[0,2,3],false),(0xcccc,4,[2,0,3],false),(0xf0f,4,[3,0,1],false),(0xff00,4,[0,1,2],false)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n42_s0
  · exact n42_s1
  · exact n42_s2
  · exact n42_s3
  · exact n42_s4
  · exact n42_s5
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[(1,0,2)]),(5,[(2,0,2)]),(5,[]),(5,[(1,1,2)]),(5,[(2,1,2)]),(1,[]),(0,[]),(3,[]),(2,[]),(0,[(1,0,1)]),(1,[(1,0,1)]),(4,[]),(4,[(0,0,1)]),(3,[(0,1,2),(1,0,3)]),(5,[(1,0,2),(1,1,2)]),(3,[(0,1,2)]),(0,[(1,0,1),(0,2,3)]),(4,[(0,0,2),(0,0,1)]),(4,[(2,0,2)]),(3,[(1,0,1)]),(1,[(3,1,2)]),(4,[(0,0,2)]),(3,[(3,0,1)]),(1,[(3,0,1),(2,2,3)]),(3,[(3,0,1),(2,2,3)]),(4,[(2,0,1),(2,0,2)]),(2,[(2,0,1)]),(1,[(0,1,2)]),(0,[(3,0,2)]),(5,[(2,1,2),(2,0,2)]),(0,[(3,0,2),(1,1,3)]),(1,[(0,1,2),(1,0,3)]),(2,[(0,0,2)]),(4,[(2,0,1)]),(5,[(2,0,2),(2,1,2)]),(5,[(1,1,2),(1,0,2)])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[[],[0]],[4,5,6,7,9,10],[0,1,2,3,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [16,32,64,0x80,0x200,0x400]
def n42_QM : List Nat := [1,2,4,8,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n42_C16 := toC16 n42_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 36 36 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n42_PM n42_QM n42_C16 [] := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_h : List Nat := [2,3,7,6,4,1,11,5,22,8,18,0,21,9,10,15,20,16,24,26,14,29,30,28,34,35,19,31,32,13,17]
def n42_d2 := [[LB,LR],[KH,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l2 : LevelN true n42_T 2 n42_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n42_cfg (LevelN_nil true n42_T 1) rfl rfl (by decide +kernel)
def n42_x2 := toC16 n42_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len2 : 2 = n42_d2.length := by decide +kernel
def n42_d3 := [[LG,LW,MC],[FX,KB,LM],[CE,KB,KQ],[AO,KM,MC],[AM,AV,KB,MC],[X,AM,KB,MC],[X,AD,KB,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l3 : LevelN true n42_T 3 n42_d3 :=
  levelStep_fast (nl := 2) (nx := n42_x2) (hintWords 64 85 [0x8d88d08a29dd79d75862765841099140e3a638d]) n42_cfg n42_l2 n42_len2 rfl (by decide +kernel)
def n42_x3 := toC16 n42_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len3 : 7 = n42_d3.length := by decide +kernel
def n42_d4 := [[FX,KB,LW,MC],[CE,KB,LI,MC],[GP,KB,LM,MC],[GP,KB,KH,MC],[AO,HS,KB,MC],[AO,CE,KB,MC],[GP,KB,LR,MC],[GP,KB,KM,MC],[AM,BJ,IJ,KB,MC],[X,BJ,GP,KB,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l4 : LevelN true n42_T 4 n42_d4 :=
  levelStep_fast (nl := 7) (nx := n42_x3) (hintWords 64 85 [0x127830c30c81030df56b55f0565969d25a605c04101405669504101b1084840c4b445c41124831d50c40c30e50d05550005010134d20c39433cf103289264309,0x3aa9544101a688400041041070c412749e]) n42_cfg n42_l3 n42_len3 rfl (by decide +kernel)
def n42_x4 := toC16 n42_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len4 : 10 = n42_d4.length := by decide +kernel
def n42_d5 := [[GP,KB,LW,MC],[AO,IJ,KB,MC],[FX,IJ,KB,MC],[CE,GP,KB,MC],[BJ,GP,IJ,KB,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l5 : LevelN true n42_T 5 n42_d5 :=
  levelStep_fast (nl := 10) (nx := n42_x4) (hintWords 64 85 [0x208208208208fca090f8021421861b418618f3c62c104ba56041a1a58b68b59ac460411861451465961871c30e61cb0c32c7207bca0c390928728728b24b289,0x820822c208b2c208b2c22c20881c7b47208d86145dc5186b02082082082082094a5c9547021c21c71eb1c71d4507082]) n42_cfg n42_l4 n42_len4 rfl (by decide +kernel)
def n42_x5 := toC16 n42_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len5 : 5 = n42_d5.length := by decide +kernel
def n42_d6 := [[GP,IJ,KB,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l6 : LevelN true n42_T 6 n42_d6 :=
  levelStep_fast (nl := 5) (nx := n42_x5) (hintWords 64 85 [0xa0208b9c7082ac81ea2241c8b050829861651a9146147146]) n42_cfg n42_l5 n42_len5 rfl (by decide +kernel)
def n42_x6 := toC16 n42_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len6 : 1 = n42_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 7 :=
  lowSearch n42_B n42_l6 (by decide +kernel)
def n43_T : Nat := 0x3c803c803c803c8
def n43_R : List Nat := [0,1,2,3]
def n43_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s0 : SliceProp true n43_R n43_T (0x5555,5,[1,2,3],false) :=
  mkSlice (w := 0) n43_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s1 : SliceProp true n43_R n43_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n43_B n21_B n21_L (by decide +kernel)
def n43_Z : List SliceD := [(0x5555,5,[1,2,3],false),(0xaaaa,4,[1,2,3],false)]
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n43_s0
  · exact n43_s1
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[],[3,6,7,8,9],[0,1,2,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [8,64,0x80,0x100,0x200]
def n43_QM : List Nat := [1,2,4,16,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n43_C16 := toC16 n43_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 14 14 2047 5 11 2048 0x100200400801 0x7fffffffffffff n43_PM n43_QM n43_C16 [] := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_h : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13]
def n43_d5 := [[GP,IJ,KB,MC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l5 : LevelN true n43_T 5 n43_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0xdcba98765432010000010000000010]) n43_cfg (LevelN_nil true n43_T 4) rfl rfl (by decide +kernel)
def n43_x5 := toC16 n43_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len5 : 1 = n43_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 6 :=
  lowSearch n43_B n43_l5 (by decide +kernel)
def n44_T : Nat := 0x3cee00003cee00
def n44_R : List Nat := [0,1,2,3,4]
def n44_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,16,20),(3,1,9),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0x55555555,8,[1,2,3,4],false) :=
  mkSlice (w := 0) n44_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s1 : SliceProp true n44_R n44_T (0xaaaaaaaa,7,[1,2,3,4],false) :=
  mkSlice (w := 1) n44_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s2 : SliceProp true n44_R n44_T (0xf0f0f0f,6,[1,0,3,4],false) :=
  mkSlice (w := 0) n44_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s3 : SliceProp true n44_R n44_T (0xf0f0f0f0,6,[0,3,1,4],false) :=
  mkSlice (w := 4) n44_B n43_B n43_L (by decide +kernel)
def n44_Z : List SliceD := [(0x55555555,8,[1,2,3,4],false),(0xaaaaaaaa,7,[1,2,3,4],false),(0xf0f0f0f,6,[1,0,3,4],false),(0xf0f0f0f0,6,[0,3,1,4],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n44_s0
  · exact n44_s1
  · exact n44_s2
  · exact n44_s3
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(3,[]),(0,[]),(2,[]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(0,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[],[9,10,11,13,14,15,18,19,20,21],[0,1,2,3,4,5,6,7,8,12,16,17,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [0x200,0x400,0x800,0x2000,0x4000,0x8000,0x40000,0x80000,0x100000,0x200000]
def n44_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x100,0x1000,0x10000,0x20000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n44_C16 := toC16 n44_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 20 20 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n44_PM n44_QM n44_C16 [] := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_h : List Nat := [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
def n44_d8 := [[GP,IJ,KB,MC,MQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l8 : LevelN true n44_T 8 n44_d8 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 102 [0x2728c1e1185c30b46c08d6a4a0e62906108c020000000000100010800200000]) n44_cfg (LevelN_nil true n44_T 7) rfl rfl (by decide +kernel)
def n44_x8 := toC16 n44_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len8 : 1 = n44_d8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 9 :=
  lowSearch n44_B n44_l8 (by decide +kernel)
def n45_T : Nat := 0xefafcf00efafcf0
def n45_R : List Nat := [0,1,2,3,4]
def n45_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,0,4),(3,2,10),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n45_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s1 : SliceProp true n45_R n45_T (0xaaaaaaaa,6,[1,2,4,3],false) :=
  mkSlice (w := 1) n45_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s2 : SliceProp true n45_R n45_T (0x33333333,5,[0,2,4,3],false) :=
  mkSlice (w := 0) n45_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s3 : SliceProp true n45_R n45_T (0xff00ff00,5,[1,0,2,4],false) :=
  mkSlice (w := 8) n45_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s4 : SliceProp true n45_R n45_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n45_B n19_B n19_L (by decide +kernel)
def n45_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,6,[1,2,4,3],false),(0x33333333,5,[0,2,4,3],false),(0xff00ff00,5,[1,0,2,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by
  simp only [n45_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n45_s0
  · exact n45_s1
  · exact n45_s2
  · exact n45_s3
  · exact n45_s4
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(4,[]),(2,[]),(1,[(1,0,1)]),(3,[])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[],[4,5,6,7,10,11,12,13,14,15,17,19,20,21,22,23,25,26,27],[0,1,2,3,8,9,16,18,24,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [16,32,64,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000]
def n45_QM : List Nat := [1,2,4,8,0x100,0x200,0x10000,0x40000,0x1000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n45_C16 := toC16 n45_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 6 6 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n45_PM n45_QM n45_C16 [] := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_h : List Nat := [0,3,5,2,1,4]
def n45_d6 := [[GP,IJ,KB,MC,MQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l6 : LevelN true n45_T 6 n45_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0xb6d492b6d6dbadb6db71b400000000040000]) n45_cfg (LevelN_nil true n45_T 5) rfl rfl (by decide +kernel)
def n45_x6 := toC16 n45_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len6 : 1 = n45_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 7 :=
  lowSearch n45_B n45_l6 (by decide +kernel)
def n46_T : Nat := 0x74cc76ee72aa7000
def n46_R : List Nat := [0,1,2,3,4,5]
def n46_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,8,12),(3,4,12),(4,1,17),(5,1,33)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s0 : SliceProp true n46_R n46_T (0xaaaaaaaaaaaaaaaa,8,[2,4,5,1,3],false) :=
  mkSlice (w := 1) n46_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s1 : SliceProp true n46_R n46_T (0x3333333333333333,6,[2,3,0,4,5],false) :=
  mkSlice (w := 0) n46_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s2 : SliceProp true n46_R n46_T (0xf000f000f000f,6,[1,0,5,4],false) :=
  mkSlice (w := 0) n46_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s3 : SliceProp true n46_R n46_T (0xffff0000ffff,7,[5,2,3,0,1],false) :=
  mkSlice (w := 0) n46_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s4 : SliceProp true n46_R n46_T (0xffff0000ffff0000,8,[2,5,1,0,3],false) :=
  mkSlice (w := 16) n46_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s5 : SliceProp true n46_R n46_T (0xffffffff00000000,7,[2,4,1,3,0],false) :=
  mkSlice (w := 32) n46_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s6 : SliceProp true n46_R n46_T (0x9999999999999999,6,[2,4,5,0,3],false) :=
  mkEqSlice (src := 0) (dst := 1) n46_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s7 : SliceProp true n46_R n46_T (0x2222222222222222,5,[2,3,4,5],false) :=
  mkSlice (w := 1) n46_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s8 : SliceProp true n46_R n46_T (0xa0a0a0a0a0a0a0a,6,[4,5,1,3],false) :=
  mkSlice (w := 1) n46_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s9 : SliceProp true n46_R n46_T (0xa0a0a0a0a0a0a0a0,7,[4,5,3,1],false) :=
  mkSlice (w := 5) n46_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s10 : SliceProp true n46_R n46_T (0xa000a000a000a,4,[1,4,5],false) :=
  mkSlice (w := 1) n46_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s11 : SliceProp true n46_R n46_T (0xaa00aa00aa00aa00,5,[2,4,5,1],false) :=
  mkSlice (w := 9) n46_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s12 : SliceProp true n46_R n46_T (0xaaaa5555aaaa5555,8,[2,5,1,0,3],false) :=
  mkEqSlice (src := 0) (dst := 4) n46_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s13 : SliceProp true n46_R n46_T (0xaaaa0000aaaa,4,[5,2,3,1],false) :=
  mkSlice (w := 1) n46_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s14 : SliceProp true n46_R n46_T (0xaaaa0000aaaa0000,5,[3,1,5,2],true) :=
  mkSlice (w := 17) n46_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s15 : SliceProp true n46_R n46_T (0xaaaaaaaa,4,[4,2,3,1],false) :=
  mkSlice (w := 1) n46_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s16 : SliceProp true n46_R n46_T (0xaaaaaaaa00000000,5,[3,1,4,2],true) :=
  mkSlice (w := 33) n46_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s17 : SliceProp true n46_R n46_T (0x3000300030003,4,[0,4,5],false) :=
  mkSlice (w := 0) n46_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s18 : SliceProp true n46_R n46_T (0xc0c0c0c0c0c0c0c,4,[5,4,0,3],false) :=
  mkSlice (w := 2) n46_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s19 : SliceProp true n46_R n46_T (0x3030303030303030,5,[3,0,4,5],false) :=
  mkSlice (w := 4) n46_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s20 : SliceProp true n46_R n46_T (0xc0c0c0c0c0c0c0c0,5,[5,4,3,0],false) :=
  mkSlice (w := 6) n46_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s21 : SliceProp true n46_R n46_T (0xcc33cc33cc33cc33,9,[2,5,4,1,0],false) :=
  mkEqSlice (src := 1) (dst := 3) n46_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s22 : SliceProp true n46_R n46_T (0x3300330033003300,5,[2,0,4,5],false) :=
  mkSlice (w := 8) n46_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s23 : SliceProp true n46_R n46_T (0xcccc0000cccc,4,[5,2,3,0],false) :=
  mkSlice (w := 2) n46_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s24 : SliceProp true n46_R n46_T (0xcccc0000cccc0000,5,[5,2,0,3],false) :=
  mkSlice (w := 18) n46_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s25 : SliceProp true n46_R n46_T (0xcccccccc33333333,7,[2,4,1,0,3],false) :=
  mkEqSlice (src := 1) (dst := 5) n46_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s26 : SliceProp true n46_R n46_T (0xcccccccc,5,[2,4,0,3],false) :=
  mkSlice (w := 2) n46_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s27 : SliceProp true n46_R n46_T (0xf000f000f000f0,6,[1,0,5,4],false) :=
  mkSlice (w := 4) n46_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s28 : SliceProp true n46_R n46_T (0xf0f00000f0f,5,[5,0,1,3],false) :=
  mkSlice (w := 0) n46_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s29 : SliceProp true n46_R n46_T (0xf0f00000f0f0,6,[5,3,0,1],false) :=
  mkSlice (w := 4) n46_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s30 : SliceProp true n46_R n46_T (0xf0f00000f0f0000,6,[1,5,0,3],false) :=
  mkSlice (w := 16) n46_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s31 : SliceProp true n46_R n46_T (0xf0f0f0f0,5,[4,3,0,1],false) :=
  mkSlice (w := 4) n46_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s32 : SliceProp true n46_R n46_T (0xf0f0f0f00000000,5,[1,4,0,3],false) :=
  mkSlice (w := 32) n46_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s33 : SliceProp true n46_R n46_T (0xf0f0f0f000000000,6,[4,1,3,0],false) :=
  mkSlice (w := 36) n46_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s34 : SliceProp true n46_R n46_T (0xff000000ff00,5,[2,5,0,1],false) :=
  mkSlice (w := 8) n46_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s35 : SliceProp true n46_R n46_T (0xf0000000f0000,3,[1,0,5],false) :=
  mkSlice (w := 16) n46_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s36 : SliceProp true n46_R n46_T (0xff000000ff000000,6,[2,5,1,0],false) :=
  mkSlice (w := 24) n46_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s37 : SliceProp true n46_R n46_T (0xff00ff00,4,[2,4,0,1],false) :=
  mkSlice (w := 8) n46_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s38 : SliceProp true n46_R n46_T (0xff00ff0000000000,5,[2,4,1,0],false) :=
  mkSlice (w := 40) n46_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s39 : SliceProp true n46_R n46_T (0xffff0000,5,[2,0,3,1],false) :=
  mkSlice (w := 16) n46_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s40 : SliceProp true n46_R n46_T (0xffff00000000,6,[2,0,1,3],false) :=
  mkSlice (w := 32) n46_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s41 : SliceProp true n46_R n46_T (0xffff000000000000,5,[2,1,3,0],false) :=
  mkSlice (w := 48) n46_B n28_B n28_L (by decide +kernel)
def n46_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,8,[2,4,5,1,3],false),(0x3333333333333333,6,[2,3,0,4,5],false),(0xf000f000f000f,6,[1,0,5,4],false),(0xffff0000ffff,7,[5,2,3,0,1],false),(0xffff0000ffff0000,8,[2,5,1,0,3],false),(0xffffffff00000000,7,[2,4,1,3,0],false),(0x9999999999999999,6,[2,4,5,0,3],false),(0x2222222222222222,5,[2,3,4,5],false),(0xa0a0a0a0a0a0a0a,6,[4,5,1,3],false),(0xa0a0a0a0a0a0a0a0,7,[4,5,3,1],false),(0xa000a000a000a,4,[1,4,5],false),(0xaa00aa00aa00aa00,5,[2,4,5,1],false),(0xaaaa5555aaaa5555,8,[2,5,1,0,3],false),(0xaaaa0000aaaa,4,[5,2,3,1],false),(0xaaaa0000aaaa0000,5,[3,1,5,2],true),(0xaaaaaaaa,4,[4,2,3,1],false),(0xaaaaaaaa00000000,5,[3,1,4,2],true),(0x3000300030003,4,[0,4,5],false),(0xc0c0c0c0c0c0c0c,4,[5,4,0,3],false),(0x3030303030303030,5,[3,0,4,5],false),(0xc0c0c0c0c0c0c0c0,5,[5,4,3,0],false),(0xcc33cc33cc33cc33,9,[2,5,4,1,0],false),(0x3300330033003300,5,[2,0,4,5],false),(0xcccc0000cccc,4,[5,2,3,0],false),(0xcccc0000cccc0000,5,[5,2,0,3],false),(0xcccccccc33333333,7,[2,4,1,0,3],false),(0xcccccccc,5,[2,4,0,3],false),(0xf000f000f000f0,6,[1,0,5,4],false),(0xf0f00000f0f,5,[5,0,1,3],false),(0xf0f00000f0f0,6,[5,3,0,1],false),(0xf0f00000f0f0000,6,[1,5,0,3],false),(0xf0f0f0f0,5,[4,3,0,1],false),(0xf0f0f0f00000000,5,[1,4,0,3],false),(0xf0f0f0f000000000,6,[4,1,3,0],false),(0xff000000ff00,5,[2,5,0,1],false),(0xf0000000f0000,3,[1,0,5],false),(0xff000000ff000000,6,[2,5,1,0],false),(0xff00ff00,4,[2,4,0,1],false),(0xff00ff0000000000,5,[2,4,1,0],false),(0xffff0000,5,[2,0,3,1],false),(0xffff00000000,6,[2,0,1,3],false),(0xffff000000000000,5,[2,1,3,0],false)]
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by
  simp only [n46_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n46_s0
  · exact n46_s1
  · exact n46_s2
  · exact n46_s3
  · exact n46_s4
  · exact n46_s5
  · exact n46_s6
  · exact n46_s7
  · exact n46_s8
  · exact n46_s9
  · exact n46_s10
  · exact n46_s11
  · exact n46_s12
  · exact n46_s13
  · exact n46_s14
  · exact n46_s15
  · exact n46_s16
  · exact n46_s17
  · exact n46_s18
  · exact n46_s19
  · exact n46_s20
  · exact n46_s21
  · exact n46_s22
  · exact n46_s23
  · exact n46_s24
  · exact n46_s25
  · exact n46_s26
  · exact n46_s27
  · exact n46_s28
  · exact n46_s29
  · exact n46_s30
  · exact n46_s31
  · exact n46_s32
  · exact n46_s33
  · exact n46_s34
  · exact n46_s35
  · exact n46_s36
  · exact n46_s37
  · exact n46_s38
  · exact n46_s39
  · exact n46_s40
  · exact n46_s41
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[(0,2,3)]),(35,[]),(1,[]),(11,[]),(19,[]),(28,[]),(26,[]),(4,[]),(39,[]),(31,[]),(41,[]),(22,[]),(4,[(0,0,4)]),(4,[(3,0,4)]),(0,[]),(8,[]),(2,[]),(36,[]),(5,[]),(29,[]),(21,[]),(7,[]),(3,[]),(0,[(2,2,3)]),(15,[]),(18,[]),(17,[]),(40,[]),(21,[(2,1,3)]),(8,[(2,1,2)]),(21,[(0,0,3)]),(1,[(0,0,1)]),(39,[(0,0,2)]),(21,[(2,1,3),(0,0,3)]),(32,[]),(9,[]),(6,[]),(23,[]),(4,[(0,2,3),(2,0,5)]),(11,[(2,0,3)]),(26,[(2,0,2)]),(30,[(0,0,2),(2,1,4)]),(16,[(3,1,3)]),(28,[(2,0,2)]),(24,[(2,1,2)]),(10,[]),(4,[(0,2,3)]),(14,[]),(16,[]),(40,[(0,1,2)]),(13,[]),(3,[(0,3,4)]),(33,[]),(4,[(0,2,3),(1,1,5)]),(31,[(0,2,3)]),(4,[(0,2,3),(2,1,5)]),(11,[(2,2,3)]),(20,[]),(39,[(0,1,3)]),(24,[]),(9,[(2,1,3)]),(2,[(3,0,2)]),(16,[(0,0,3)]),(41,[(0,0,2)]),(11,[(1,0,3)]),(36,[(0,2,3),(1,0,4)]),(21,[(1,0,4),(0,3,5)]),(4,[(0,2,3),(0,0,4)]),(2,[(0,2,3)]),(37,[]),(2,[(0,2,3),(2,1,4)]),(2,[(3,2,3),(1,0,4)]),(2,[(3,2,3)]),(29,[(0,2,3)]),(41,[(0,1,3)]),(0,[(0,1,2)]),(41,[(2,1,3)]),(39,[(2,1,3)]),(4,[(3,2,3)]),(22,[(0,1,3)]),(21,[(3,1,3)]),(8,[(0,1,2)]),(26,[(0,0,3)]),(21,[(3,3,4)]),(21,[(0,1,3)]),(31,[(2,2,3)]),(21,[(0,1,3),(0,0,3)]),(6,[(0,0,4)]),(21,[(1,0,1),(0,3,5)]),(9,[(0,1,3)]),(24,[(0,1,3)]),(7,[(0,0,1)]),(4,[(0,0,4),(3,2,3)]),(4,[(3,2,3),(0,0,4)]),(21,[(3,3,4),(0,0,3)]),(36,[(3,2,3)]),(21,[(3,1,2),(0,0,3)]),(3,[(1,0,2)]),(3,[(3,0,2)]),(21,[(3,1,2)]),(29,[(2,2,3)]),(21,[(0,3,4)]),(8,[(2,2,3)]),(36,[(2,2,3)]),(4,[(0,3,4),(2,2,5)]),(4,[(0,3,4)]),(3,[(0,2,3)]),(0,[(2,1,3)]),(29,[(0,1,2)]),(40,[(0,1,3)]),(11,[(2,1,3)]),(28,[(0,1,3)]),(21,[(0,0,3),(0,3,4)]),(8,[(2,0,2)]),(40,[(0,1,3),(0,0,3)]),(4,[(0,3,4),(0,0,4)]),(11,[(1,2,3)]),(32,[(0,2,3)]),(38,[]),(10,[(3,0,2)]),(21,[(2,1,3),(0,3,4)]),(4,[(0,0,4),(0,3,4)]),(21,[(0,3,4),(0,0,3)]),(28,[(2,1,3)]),(8,[(0,0,1)]),(41,[(0,2,3),(0,0,2)]),(41,[(0,2,3)]),(41,[(2,2,3)]),(36,[(3,1,3)]),(4,[(2,3,4),(1,2,5)]),(4,[(2,3,4),(2,0,5)]),(36,[(2,1,2)]),(4,[(2,3,4)]),(27,[]),(29,[(3,1,2)]),(3,[(3,2,3)]),(14,[(0,0,3)]),(4,[(0,0,4),(2,3,4)]),(4,[(2,3,4),(0,0,4)]),(12,[]),(22,[(0,1,2)]),(14,[(2,0,3)]),(11,[(1,1,3)]),(36,[(1,2,3)]),(3,[(0,2,4)]),(4,[(0,2,4)]),(40,[(0,2,3)]),(28,[(0,2,3)]),(32,[(0,0,3)]),(8,[(0,2,3)]),(4,[(0,2,4),(0,0,4)]),(1,[(0,2,3),(0,0,1)]),(4,[(0,0,4),(0,2,4)]),(40,[(0,2,3),(0,0,3)]),(19,[(0,1,2)]),(21,[(0,2,4)]),(40,[(0,0,3)]),(20,[(0,1,3)]),(34,[]),(26,[(0,1,2)]),(21,[(0,2,4),(0,0,3)]),(22,[(2,1,2)]),(17,[(0,0,1)]),(31,[(0,0,2)]),(38,[(0,1,3)]),(8,[(0,2,3),(1,0,4)]),(31,[(3,0,2)]),(39,[(0,2,3)]),(8,[(2,1,2),(0,2,3)]),(8,[(0,2,3),(2,1,2)]),(39,[(0,2,3),(0,0,2)]),(1,[(0,0,1),(0,2,3)]),(4,[(1,2,4)]),(16,[(1,1,2)]),(8,[(0,1,2),(1,0,4)]),(9,[(0,1,3),(1,0,4)]),(3,[(0,0,4)]),(21,[(0,2,4),(0,1,3)]),(21,[(2,1,3),(0,2,4)]),(8,[(2,1,2),(2,3,4)]),(3,[(0,0,2)]),(8,[(0,1,3)]),(3,[(2,0,2)]),(29,[(2,0,1)]),(1,[(2,2,3)]),(19,[(2,1,2)]),(4,[(3,2,4)]),(36,[(1,1,2)]),(26,[(3,1,2)]),(39,[(2,2,3)]),(39,[(0,0,2),(0,2,3)]),(1,[(2,2,3),(0,0,1)]),(21,[(0,0,3),(0,2,4)]),(1,[(0,0,1),(2,2,3)]),(21,[(3,2,4),(0,0,3)]),(21,[(3,2,4)]),(8,[(0,1,2),(2,0,4)]),(10,[(0,0,2),(2,1,3)]),(9,[(0,1,3),(2,0,4)]),(21,[(3,2,4),(0,1,3)]),(17,[(2,0,1)]),(20,[(3,1,3)]),(32,[(3,1,2)]),(41,[(3,0,2)]),(33,[(3,0,3)]),(36,[(2,1,2),(2,3,4)]),(22,[(2,1,2),(2,1,3)]),(3,[(0,0,3)]),(1,[(0,2,4)]),(31,[(0,1,3)]),(1,[(0,2,4),(0,0,1)]),(21,[(0,1,4)]),(19,[(0,1,3)]),(22,[(2,1,3)]),(17,[(0,0,2)]),(21,[(0,1,4),(0,0,3)]),(36,[(0,1,3)]),(1,[(2,2,4)]),(1,[(0,0,1),(2,2,4)]),(26,[(3,0,3)]),(3,[(3,0,3)]),(1,[(2,2,4),(0,0,1)]),(21,[(3,1,4)]),(19,[(2,1,3)]),(21,[(3,1,4),(0,1,3)]),(17,[(2,0,2)]),(4,[(0,0,2)]),(4,[(2,0,2)]),(4,[(0,2,4),(2,3,5)]),(21,[(0,0,3),(3,3,4)]),(4,[(2,2,4)]),(4,[(0,0,4),(2,2,4)]),(10,[(0,0,2)]),(8,[(0,2,3),(0,1,2)]),(21,[(0,0,3),(2,1,3)]),(30,[(0,0,3),(0,0,1)]),(40,[(0,0,3),(0,2,3)]),(30,[(3,0,1),(0,0,3)]),(30,[(0,0,3)]),(28,[(2,2,3)]),(4,[(1,2,4),(0,3,5)]),(4,[(1,2,4),(0,0,5)]),(8,[(0,0,2)]),(36,[(0,2,3)]),(21,[(2,3,4)]),(4,[(0,0,4),(0,2,3)]),(4,[(0,2,3),(3,0,4)]),(30,[]),(5,[(2,1,2)]),(32,[(3,0,1)]),(25,[]),(40,[(0,0,3),(1,2,4)]),(30,[(0,0,1)]),(1,[(3,0,1)]),(29,[(0,0,3)]),(39,[(3,0,2)]),(3,[(3,1,2)]),(16,[(2,0,3)]),(21,[(2,1,3),(2,4,5)]),(19,[(1,0,3)]),(22,[(1,0,3)]),(22,[(3,0,3)]),(21,[(0,0,3),(1,1,5)]),(11,[(1,0,1)]),(21,[(0,0,3),(1,2,5)]),(22,[(1,0,2)]),(31,[(1,0,1)]),(30,[(3,0,1)]),(11,[(3,0,1)]),(21,[(0,0,3),(2,2,5)]),(22,[(3,0,2)]),(31,[(2,0,1)]),(11,[(1,0,2)]),(36,[(1,0,1)]),(11,[(3,0,2)]),(36,[(3,0,1)]),(21,[(0,0,3),(2,1,5)]),(21,[(2,0,3)]),(21,[(3,0,3)]),(29,[(2,0,3)]),(4,[(0,0,4),(2,2,5)]),(4,[(0,0,4),(1,2,5)]),(38,[(1,0,2)]),(36,[(1,0,2),(1,0,1)]),(24,[(0,1,3),(1,0,4)]),(5,[(1,0,2),(0,3,5)]),(36,[(1,0,1),(1,0,2)]),(20,[(1,0,2)]),(4,[(0,0,4),(1,1,5)]),(4,[(0,0,4),(2,1,5)]),(4,[(2,0,4)]),(0,[(3,0,4)]),(36,[(1,0,2)]),(4,[(1,0,2)]),(4,[(3,0,2)]),(21,[(0,0,2)]),(21,[(0,0,1)]),(21,[(2,0,1)]),(21,[(3,1,3),(2,4,5)]),(0,[(0,1,2),(1,3,5)]),(21,[(3,1,2),(2,4,5)]),(39,[(2,0,1)])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[[]],[12,13,14,17,19,21,23,25,28,29,30,33,34,35,37,38,39,41,42,44,45,46,50,51,54,55,58,60,61,62],[0,1,2,3,4,5,6,7,8,9,10,11,15,16,18,20,22,24,26,27,31,32,36,40,43,47,48,49,52,53,56,57,59,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [0x1000,0x2000,0x4000,0x20000,0x80000,0x200000,0x800000,0x2000000,0x10000000,0x20000000,0x40000000,0x200000000,0x400000000,0x800000000,0x2000000000,0x4000000000,0x8000000000,0x20000000000,0x40000000000,0x100000000000,0x200000000000,0x400000000000,0x4000000000000,0x8000000000000,0x40000000000000,0x80000000000000,0x400000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000]
def n46_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x8000,0x10000,0x40000,0x100000,0x400000,0x1000000,0x4000000,0x8000000,0x80000000,0x100000000,0x1000000000,0x10000000000,0x80000000000,0x800000000000,0x1000000000000,0x2000000000000,0x10000000000000,0x20000000000000,0x100000000000000,0x200000000000000,0x800000000000000,0x8000000000000000]
def n46_C16 := toC16 n46_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 302 302 17179869183 30 34 17179869184 0x4000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n46_PM n46_QM n46_C16 [] := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_h : List Nat := [3,2,5,11,9,4,8,1,15,10,6,25,17,31,48,34,47,45,22,7,24,29,21,37,63,32,19,0x76,0x8c,12,0x93]
def n46_d5 := [[G,CW,IJ,JR,MQ,MV],[CI,GC,GG,IJ,JR,MV],[F,EL,ET,IJ,JR,MV],[BU,CI,ET,JR,MQ,MV],[BU,GP,IM,JR,MQ,MV],[ET,GC,IJ,JR,MQ,MV],[GP,IJ,KY,MC,MQ,MV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l5 : LevelN true n46_T 5 n46_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 256 64 [0x1dd]) n46_cfg (LevelN_nil true n46_T 4) rfl rfl (by decide +kernel)
def n46_x5 := toC16 n46_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len5 : 7 = n46_d5.length := by decide +kernel
def n46_d6 := [[EB,GP,IJ,MC,MQ,MR,MV],[G,EB,ER,IJ,MC,MQ,MV],[EB,EU,GP,IJ,MC,MQ,MV],[EB,ER,GP,IM,MC,MQ,MV],[GP,IJ,KX,MC,MP,MQ,MV],[E,GP,IJ,KX,MC,MQ,MV],[G,ER,IJ,JR,MC,MQ,MV],[ER,GP,IM,JR,MC,MQ,MV],[BR,GP,LP,MC,MQ,MV],[CW,GP,IJ,JR,MP,MQ,MV],[E,CW,GP,IJ,JR,MQ,MV],[G,CW,IJ,KB,MC,MQ,MV],[CI,GP,HI,IJ,JR,MQ,MV],[G,FX,IJ,JR,MQ,MV],[FX,GP,IJ,JR,MQ,MS,MV],[FX,GP,IJ,IM,JR,MQ,MV],[CI,GG,GP,HS,JR,MV],[GP,IJ,JN,JR,MC,MV],[GG,GP,IJ,LP,MC,MV],[CI,GC,GG,IJ,KB,MC,MV],[CI,GG,GP,IJ,JR,MG,MV],[CI,GG,GP,HU,IJ,JR,MV],[F,CI,GP,HS,JR,MV],[CE,GP,IN,KB,MC,MV],[GP,IJ,IN,JR,MC,MV],[F,GP,IJ,LP,MC,MV],[F,EL,ET,IJ,KB,MC,MV],[F,ET,IJ,JR,MC,MV],[GI,GP,IJ,LP,MC,MQ],[GP,HS,IK,JR,MQ,MV],[A,GP,IJ,LP,MC,MQ],[BU,CI,ET,KB,MC,MQ,MV],[BU,CI,GP,JR,MQ,MV],[BU,GP,IJ,JR,MP,MQ,MV],[E,BU,GP,IJ,JR,MQ,MV],[BU,GP,IM,KB,MC,MQ,MV],[CI,ET,GP,HS,JR,MQ,MV],[G,GP,HS,IJ,JR,MQ,MV],[GJ,GP,HS,IJ,JR,MQ,MV],[GP,HS,IM,JR,MQ,MV],[EN,EW,GP,IJ,JR,MQ,MV],[EV,GP,IJ,JR,MC,MV],[ET,GC,IJ,KB,MC,MQ,MV],[ET,GP,IJ,JR,MG,MQ,MV],[ET,GP,HU,IJ,JR,MQ,MV],[EL,ET,GP,IJ,JR,MQ,MV],[J,ET,GP,IJ,JR,MQ,MV],[CI,GC,GP,IJ,JR,MQ,MV],[BO,GP,IJ,KK,MC,MQ],[AA,GP,IJ,MC,MQ,MY],[CJ,GP,LQ,MC,MQ,MY],[GH,GP,IJ,JR,MC,MQ,MV],[ES,GP,IJ,JR,MC,MQ,MV],[EA,ES,GP,IJ,MC,MQ,MV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l6 : LevelN true n46_T 6 n46_d6 :=
  levelStep_fast (nl := 7) (nx := n46_x5) (hintWords 512 56 [0x5525d2ea954a9148030091c0601379f4de6f379be5c463e9bcde6f0180c3e01974b8061928868345129144a20b28864325805948160b0f87c8e46028241205,0x544bd672f51145348c4623118972da312e5128a30a2514628944a1102b95c9a4d23110ae4423118974ba21108c440051888462a150a85426532a8541dceeaa,0x289454220642304020622e57220622857e5b50afd882050b1118a16228542a162af570b850af154a8542a17ebf552a576be552a954a85f1dd50aa552a95003,0xc9d8b4a9542a1ac2027b48b64f69080a24f289489e092893c9ed5048803aa6533399ccd2d33660200e8140b30530e040510080542a150afcb6a15f94440a1,0x6ecc80a1f992a552a954aa5521f0faa55331549dcee1f0f9d8ed316cb85c2d56e96daadd28945aa5128b5444e16ab549e090c86432190f8643eda0c864ee5a,0x18808a0300882660300ccc020502ae572bf5f88040a1620140a8c029bc027b01a4d26934987c3e9349a4d7cef5daa9273223a4c0293230043e19554c4ec1f,0xc10021d0c864323d22864401d22874321d824160c0104824021904804120900864323d22864401d22874321d0081412099787e66030080d9aa8998066045,0x25a041000c02019a00c03040c864331d8d066381d8d0760904830043219]) n46_cfg n46_l5 n46_len5 rfl (by decide +kernel)
def n46_x6 := toC16 n46_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len6 : 54 = n46_d6.length := by decide +kernel
def n46_d7_0 := [[CI,GP,IJ,JR,MC,MQ,MV],[EB,EI,GP,IJ,MC,MQ,MV],[CI,EB,ER,GP,MC,MQ,MV],[EB,ER,GP,IJ,MC,MP,MQ,MV],[E,EB,ER,GP,IJ,MC,MQ,MV],[CI,EB,GP,IJ,MC,MQ,MV],[EI,GP,IJ,JR,MC,MQ,MV],[CI,ER,GP,JR,MC,MQ,MV],[GP,IJ,KX,MC,MQ,MV],[ER,GP,IJ,JR,MC,MP,MQ,MV],[E,ER,GP,IJ,JR,MC,MQ,MV],[ER,GP,IJ,KB,MC,MQ,MR,MV],[G,ER,IJ,KB,MC,MQ,MV],[ER,EU,GP,IJ,KB,MC,MQ,MV],[ER,GP,IM,KB,MC,MQ,MV],[BQ,GP,IJ,JR,MC,MQ,MV],[GP,IJ,JA,JR,MC,MQ,MV],[BR,GP,IE,JR,MC,MQ,MV],[BR,CI,GP,JR,MC,MQ,MV],[E,BR,GP,IJ,JR,MC,MQ,MV],[CW,GP,IJ,JR,MQ,MV],[CW,GP,IJ,KB,MC,MP,MQ,MV],[E,CW,GP,IJ,KB,MC,MQ,MV],[CG,FX,GP,IJ,JR,MQ,MV],[FX,GP,IJ,JR,MQ,MV,MX],[CI,GP,HI,IJ,KB,MC,MQ,MV],[CI,FX,GP,IJ,JR,MQ,MV],[FX,GP,IJ,JR,MP,MQ,MV],[E,FX,GP,IJ,JR,MQ,MV],[G,FX,IJ,KB,MC,MQ,MV],[FX,GP,IJ,KB,MC,MQ,MS,MV],[FX,GP,IJ,IM,KB,MC,MQ,MV],[CI,GP,IJ,JV,MC,MQ,MV],[K,CI,GP,IJ,JR,MQ,MV],[GP,IJ,JO,JR,MC,MQ,MV],[GG,GP,HS,IJ,JR,MQ,MV],[GG,GP,IJ,JO,JR,MC,MV],[CT,GG,GP,IJ,JR,MC,MV],[CF,GG,GP,IJ,KB,MC,MV],[GP,IJ,JL,KB,MC,MV],[CM,GG,GP,IJ,KB,MC,MV],[CI,GG,GP,HS,KB,MC,MV],[GG,GP,HS,IJ,JR,MV],[GG,GP,IJ,KB,MC,MM,MV],[GP,IJ,JN,KB,MC,MV],[GG,GP,IE,IJ,JR,MC,MV],[CI,GG,GP,IJ,KB,MC,MG,MV],[CI,GG,GP,HU,IJ,KB,MC,MV],[CI,GG,GP,IJ,JR,MC,MV],[GG,GP,IJ,IQ,KB,MC,MV],[GP,HV,IJ,KB,MC,MV],[F,CI,GP,HS,KB,MC,MV],[F,GP,HS,IJ,JR,MV],[GP,IJ,IN,KB,MC,MV],[F,GP,IE,IJ,JR,MC,MV],[F,GP,IJ,JR,MC,MV,MX],[B,F,GP,IJ,JR,MC,MV],[F,ET,IJ,KB,MC,MV],[F,CI,GP,IJ,JR,MC,MV],[GP,IJ,JP,JR,MC,MQ,MV],[GI,GP,HS,IJ,JR,MQ,MV],[GI,GP,IE,IJ,JR,MC,MQ],[B,GI,GP,IJ,JR,MC,MQ],[GP,HS,IK,KB,MC,MQ,MV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l7_0 : LevelN true n46_T 7 n46_d7_0 :=
  levelStep_fast (nl := 54) (nx := n46_x6) (hintZip n46_h 2298 (hintWords 32 102 [0x95a87ff08c2b094612843ff87fff8c610d7f5a842239c47ffce108435ffd6529465394e45af2528da468dbf1b7351d5636b44738be72000019ce459c64a8004,0x2a000fe4cffe4ad7252b5ad6d499a8ead688e7144e40000339c953b4636d4002042b0fc230feab094612842239c47ffce15d7ff59ca538be40fc22f87e8107e1,0x3e2fffffffc7f1fc7f1ffffffffff94ad6ffe3f8c6d1b46d1b46d6fdad1b46dfa3e8fa3ff423e3ffd1ffa3e868fedad6b5296b51d6b51e06df8da31ac6d6fc75,0x335fd48411ce2f9c800008739167592a4ffc21fb800ffc42ffffffffeb0ffff17ffffffe42085ffffffffffffafe2f8942f805ff8b2cf8bedfb4596fc026e1bf,0x30bffd6b58c60c0160fffff2956318c63ffc7ffffe3ffc185e17f1fc631fdad27ff92108410887e9c8238007393e722fff0340df933fffc030348b5e484ffd6b,0x3fffffffffffffffed6b5ad6b5ad6b5a00000000000003e00000d035ad6b5ad6b5ad6b5adfb5ad6b40d6b5adc8bec1af22c896b5affffd6b518d6b5ad6002d78,0x3ff3fcfffffffafc7f183e0ffffff83e0383ff3ffe5fb5a31fffffffe719c7fffffff97ed68c7ffffe319fff39cff003ff3fc0007cff11822307ff008290ffff,0xfff9ce7ffffffffe7f9fe3f8fff07fff07c1fffc0701ffffffffad6b5f8fe3ad6b5ad7ff291bffb7e318c7f39fe7ad4fffd400afcff0001f3fc3f484e319fe7,0x3f558c6311ce2380073ad671aea002fe0380ebffc0701fffffffff908217ffffffff003e200002f9cffffffffffffffffffffec39fff3ffe71ffe3f801f38007,0x4210be22630401f870004700160f9d67108e2e0b8b5885f17fed383ebfff75f8c7f1feb518c7fffffffd7e3fd400fd47f68c6da8c601823f1816b28c6358c63,0x3e2ffffff801f07fff10842ffc42ffc1f07fff17fff10b9ce0b82f8bfeffbdef7bdefffdffffdef7ffff780007cff383ffffbfe000fef1dbe5b4fe89ce717fff,0x3ff87e1ffc3f0fffffffff0f9a1f843f0ffc00bf0000039705f89e7fe00039ff880000000fdf8210bfffff9fff042e0b9cf8bfcff3800705c1739cf801c17042,0x3d18fffffffffffd29bdfffffffffffff003ff8fffffc7ffffffff9bfff801f17fe2ffd3fa001f17e02fc7f1fffff8ffff8fe108421ffc21ffc2dfb7f9ffffff,0x290f800007c0007c5f1001fbfff7f80000000007c50100dfffbfff7fffffffeffffffc7f1ffbfffffe007c1f07c1f07bff07ffff83ffffbfef7fdff7bfeffff1,0xe085ce7ffce739fff3ffe03e0e7ffc1705fe7f9fcf3fcfffffffffcfffff843f0e7210ffe16ffedfff3fcffffffc3f0ffe14a43f4e7214ffe1f31a9087e10,0x3e2fff9fe00000000007057e00d5affffe7f9ffffffad6b5ffeb5ce79cfffe0003ff156a2ffea00545ff8bf74ffff07ebfbfef4ffc1ffffffe73fce7ffcfd79c,0xffffffffffffffffffffe007fffffffffffff3fcff3fcec39cec3fffff9fff39fff3fcff39ce739ce73fcff3fe3f89fff39fff3fffff9c5ffc8e007fe9e0000,0x3ff37cdffd8c637ffffdbfffffe2318c6fdbffb7fff3ffe7fffffffcfffffe789e273fcff39c00f83e0f9fe03ffe0f9fff07cff3fce7f9fe73ffe7ffce7f9e27,0x300ffff83e0f8fff19ffffffe7fffffffcfce001d07ffffff9ffffe7ffffc1f07f3fff7e7fff27e67e6ffffffffffffffff98df37fe637fe6ffcdffffffb7fff,0xc6fd3f4fd3ffad3f4ffcc6f98c631bff318c6308df318dfc7ff9ffffffe3fffe3fcc63e7000e7ffcffffc00f9ff83ffe0c00e0fe0ff3e0ffc7ff9ce7f9fffe0,0xeb3ad6727c9f5ac84fffff6e01f5ff35fff3fcfffffffffafebfffcf90001939f353e33fae40006739ad7393e4ff31bffffffffffffaffe631bffffffffffff,0x3fffffffffffffe7fffffe0ffc04fffff203e0f83e4ffffffffffffff189080003ff07ffff801e39fc7ffced5ada7fc4fffad6b590806fc6002c47388e002c1f,0x3ebfed61507e00253ffad6adfffffbdfffffffffffffffffc7ffff801ffff3ffffff]) (hintWords 512 56 [0x20100341a0d0683441208688042211008040201048040201008040201007a1a1f0e0702b1609c4e271389a633097cb8542b1389c5428148a04e271389c421e,0x28914a24f279143c399a8e8743a2391e62391d0c89a3a98124944a24cd06c362311a5e49260c8944a250909424124b8924899cd66845224c8833320cc88040,0x379bcde71379c0de6f9c4de72679c19e6e6633198cc6633198cc673319ccc661c980aa552d084425228944a33628944a45128944ae56290f8a25128914a451,0x228f87c381c1dc7a77379bc7c3e3806a753a1c1bcde751f1d47c753a8f87c3e1f0f87c3e3a8f87c701f1d0e83e379ccde6f379bce66f379bcdc6e379c8de3e,0x231f8fc7e3f0f8de6f379bcde6f398f8de6f379bcdf38241ecde6f379bcdf3d1f1bcde3e379bcde6f379bcde6f37cf0e66f9d9bcf86f379bcde6f37cdc887b,0x442592c992da5d2c974ba612e964b2552a524a2211c8e46879108844221104541915067b22a20f67b229ec8a4510915073d23cf0fc7e401be7680379fc6539,0x4d0013400000011c8e472391c8e472691c00470011c0051801349a0026934974ba2110a14e0f9108d440f9109c44221409e44278b688442211088442211c8e,0x9f1dd50773ba4924773ba9d4e000029148a34d2694600000e070a34929800004da8d349a0028c00a351a391c9a52a694a9a472394a8e472693400000011c00,0x26934a35180000a34aa552a959f16d2e5b2da5d2a97502812e974ba552ea05025d2e954aa552e954ba5d2a954aa5d32994aa55565b55aad56964b258eea8,0x4da8ca2514d2687c972da5e805128944a25128944a33f442855aa34d28d34a357a69353f5728d469a4d28c00ad00000009a0026800000028d469a4d0000000,0x1dae1706e5c2e464325c0c8dc6e371b9726e5c0ecdcb8191b946000026934a351a8c7c3e3b96e7c772da7138a05050e84a01f0f91088a1ac946a351d096541,0x5fb08b495612fd2a954aafcb4bf4aa552a964b2592a9660a592c98602592c8341d1106a853a9d7abc3b9dd70b85da9d4ea7539dd64a753a9cdc6e5cae476b8,0x532e54cb95331972a15cd1988a65328542b95ca9970b8a2a8570a15c2e570b95c2e170a6530c942a1192e572c45c2e178325c2552a954ad10b4bf2d16d7e95,0x50b2942a11f28542a150b0994ca65b2542a15d9687c3e1f3287c515cae542a150a857e5b50afd42a150d1ca2a150a84a2a12894542515094542a1a328542a1,0x41969065a50a858549532994ca65329878a666a9a92a61da9978cd5e0ed78a6533254ca666d214ca6250ed4ca6532994cca5cae542a150afd7e3e508f994a1,0x2793c9e5127944a44f2793ca24f2793c9e4f6a9492a954ab45a45b68b492a52291492a954aa54a49529250a44f0f13c9e3e1f0f87c3e1f2994ca150a0d0744,0x734b6c9dc763b3b9dceed46a349a43e1f13c7c521f13c9ed5279489e4f1f13ca2d46a13da45b27b489e4f2793e9451])) n46_cfg n46_l6 n46_len6 rfl (by decide +kernel)
def n46_d7_1 := [[GP,IJ,IK,JR,MC,MQ,MV],[GP,HT,IJ,KB,MC,MQ,MV],[A,GP,HS,IJ,JR,MQ,MV],[A,GP,IE,IJ,JR,MC,MQ],[BU,CI,GP,KB,MC,MQ,MV],[BU,GP,IJ,JR,MQ,MV],[BU,GP,IJ,KB,MC,MP,MQ,MV],[E,BU,GP,IJ,KB,MC,MQ,MV],[EO,GP,IJ,KB,MC,MV],[EM,GP,IJ,KB,MC,MQ,MV],[CG,GP,HS,IJ,JR,MQ,MV],[GP,HS,IE,JR,MQ,MV],[GP,HS,IJ,JR,MQ,MV,MX],[CI,GP,HS,IJ,JR,MQ,MV],[CI,ET,GP,HS,KB,MC,MQ,MV],[CI,GP,HS,JR,MQ,MV],[GP,HS,IJ,JR,MP,MQ,MV],[E,GP,HS,IJ,JR,MQ,MV],[G,GP,HS,IJ,KB,MC,MQ,MV],[GJ,GP,HS,IJ,KB,MC,MQ,MV],[GP,HS,IM,KB,MC,MQ,MV],[BT,GP,IJ,JR,MC,MQ,MV],[EN,EW,GP,IJ,KB,MC,MQ,MV],[EW,GP,IJ,JR,MC,MQ,MV],[BS,GP,IJ,JR,MC,MQ,MV],[GP,IJ,LV,MC,MT,MV],[CA,CH,GP,IJ,MC,MV],[EV,GP,IJ,KB,MC,MV],[CH,GP,IJ,JR,MC,MV],[GP,IJ,LP,MC,MQ,MV],[GP,IJ,IT,MC,MQ,MV],[GN,GP,IJ,JR,MC,MQ,MV],[GM,GP,IJ,JR,MC,MQ,MV],[ET,GP,IJ,KB,MC,MG,MQ,MV],[ET,GP,HU,IJ,KB,MC,MQ,MV],[CI,ET,GP,IJ,JR,MC,MQ,MV],[EL,ET,GP,IJ,KB,MC,MQ,MV],[J,ET,GP,IJ,KB,MC,MQ,MV],[ET,GP,IJ,JR,MC,MQ,MV],[CI,GC,GP,IJ,KB,MC,MQ,MV],[CI,GP,IJ,JR,MG,MQ,MV],[CI,GP,IJ,JU,MC,MQ,MV],[CI,GP,HU,IJ,JR,MQ,MV],[GP,IJ,KB,KK,MC,MQ,MV],[GP,IJ,JR,KK,MC,MQ,MV],[AA,GP,IJ,JR,MC,MQ,MV],[CI,GP,IJ,JR,MC,MU,MV],[BN,CI,GP,IJ,JR,MC,MV],[CI,GP,IJ,JR,MC,MQ,MY],[BO,CI,GP,IJ,JR,MC,MQ],[GP,IJ,LQ,MC,MQ,MV,MY],[GP,IJ,LQ,MC,MQ,MY],[GP,IJ,JR,KJ,MC,MQ,MV],[CJ,GP,IJ,JR,MC,MQ,MV],[BO,GP,IJ,MC,MQ,MY],[CJ,GP,IJ,JR,MC,MQ,MY],[AA,BO,GP,IJ,JR,MC,MQ],[G,GP,IJ,JR,MC,MQ,MV],[GP,IJ,JR,MC,MQ,MS,MV],[GJ,GP,IJ,JR,MC,MQ,MV],[GP,IJ,IM,JR,MC,MQ,MV],[GH,GP,IJ,KB,MC,MQ,MV],[ES,GP,IJ,KB,MC,MQ,MV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l7_1 : LevelN true n46_T 7 n46_d7_1 :=
  levelStep_fast (nl := 54) (nx := n46_x6) (hintZip n46_h 2692 (hintWords 32 102 [0xfe3ffe76b7ebfafed3fe27fff7bffc2001c47388e001ce529c3f487ffa50e40916b5afeb1800b037e239c4700160f9d675acf8fe3eb5ff6bc63f5dd5a405575,0x3fffffed6fc0d6b5adfffffffffff843ffa53ffa9610ef6f7fffffffffffffffbfffffffffffe003dffc7fff7fc9fffffffffffffe3127c00f801ffffff003c7,0x3f1fffe7f9ce739ce739fe7f9c4217cc20fcc230be61092917fffffffffffffffffffffedffdbf6fdbffb7ff683e0f83ff07fe0f83ed6fc0d6c6318c63ffc63f,0x17f6ffdff35a7f78e73fdbef801e247ff27fe4318c6a2a8109000f9c47388e001ce529c3f48484f9fe7f9fe789ce789edfb7cfff9cfff9fff8c7f13ffe73ffe7,0x3fffffffffffffffff6b5ad6b5ad6b5adffdad6b5ad6b5ad6b5ad6b5ad6b5ad6b5bfffffffffffffffffffed6b5adfb5ad6fbfef7bcb69da76b7cd6b7cd6ffcd,0x3ffffffb0fd6b5adad5b5ad5b7ed5b56d6b5a46b7ff6ad6dfb5adf1cfe3ad676af6d5fc005b5a7f1fcb3aceb5ad7f5b56d6b5abfadad6b56d68160fffff6ffff,0x3def7bc7f1ffff356df7bdff1fe7f7bffff81f07bfffffffffd7fffffffffebfb7edffdbffb56dfb7ffffffffffff5ffeb6fffffb5ad6fffffaffffaffbdefff,0x3fefffc10801ff885ff8bebffffffffe237ce737cff11bfff9c2a3a7e7f9cfef7bdefffdff7bdff7becffbff39fde3fbc76b7defafcd3fbe7f801e3fbe739fde,0x5f17ffffffe2f8842ffc425ac98c10603fcedf9c00f83e7f9c423b4eb6885ff9cff17fe010842294636b45f10843fb5a4c608201fe7108e001ce211da001dad,0xa5294a5294a51942108421084210842108484210c631ac618c63294a508421fffff295ad213ff18fe3fb5a400082e9fe710be7000e7ffced001ad68bfff8842,0x5ffffff31be6ffcc2ffc5f31be21086318c2108421084842106318c21084421086318c21084c210842294a5294a519421084a5294a5294842106318c6318ca5,0x42108a528da368dad1b5a368da4ffc8318c7f18842134636884210c63188421084d18dbf1084217cdfffc5f16bffffc5ff9bffffffffffff318c6fffffb0bff,0x3fff8c63194a52fca5f933920c6318c631fc8ffbc9ffe7f9f94ad18c631b46368da368c6d68fe36b46d1b49f7bfe4fff39ffc6318fe3fffff6fc631b46318c42,0x1ff7bffffffffdff18ffffffffeffad6068c0239c47003e0f9fe77fced22db8c108420c6318c63194a5294a528cbf294a5f97e5f97e32fca5f97e5f908427fff,0x2a76e16d213ffa02a4fbbe7ffcf427fe0fe563fe07fffc8407cdfa1c6700ce4afdc6a7e8001e80ffdef297e36b718ffc7f6b418c0047388e001cfff9da0035ad,0x8b38c95000845af2320c6418dbf1b73f1fd6318f24c93e322c8b20c9f0009ffffeb0fc07003f5ad6a427ffff909fcd735ad6b55ac6003447388e007c1f3fcf5,0x47388e001c8422c853940b3ffebfa4293ac95a82a05aea45af24190652357f6ff3f5ffff18f27390e459d6400c7f27c8459463190631e6ab18c6239c47000e7,0x3e45af2427feb5ffebcd7f55d48411ce2f9c800008759164a80046fce212c6239c453900002cff22d645ac84213ff5afff5adb83ad75ad6a0a816ba87e710961,0xe4c62bffad6bffdff5fd6bffd75aaebfffcebfb3eb39d6b3ad75ffd79cd6a711c595e57ffe7f9fffeb5ffebcd7f55d7ff11ce2f9f3f67f273e567c66bffe484,0x1effa11f47d0bc908b5ffebcd7f55d44738be727fff21ce427d643ac95ffc8b2348469dbf18c442116b211ad5affb5ad75aeeababd6239c5f3afffface7fac8b,0x3fffffffffd7f5ffe2fafffffffffffff108487bd0247fe81211ffa1085ad1f42d68f885f17c45ffdfff91a378fe45fd64f93fffffed7b57f5fffffffe217fff,0x3755d5bf3884b188e7114eb0000b39c8b3e3150016d688e7144e4000033916bc94a43aced68dbf1b46d19f351d41501163f8be2ffffffffe2fafebffc5f58beb,0x1623af18affebc8b2221098dbc59c8bf8c3c59c8bfbffffbfe31f1233940bfbffd1bfffe8108422644ff931b27fe47fc8f27c8b5ad7f5e3f8fffeb5ff6b5aff5,0xe7108edc2da212f2422d7ffaf35fd575fac9f213e239c5f393fff90ff59164affe4fffeb5afebc7f1fffd6bfed6b5fd6bad7755d7ff11ce2f9d7fffd673fd6b,0x7c9c4238007388476e56d108ed19058388e20600707f071084711c4220884108425ac1807f02ffc581084220bff210581085ffffffffc8001c403e0e211c00,0x3fffa7ff59021208e711c0039ca5387e20ffe21085f10f27688e711c00c83e7c9c423e72212d7ffac42c8bff0641f5ff2210842f8859fff391644217fe03e402,0xffcc6318c677d613182239c47000e23fca52fce1f883ffa53f]) (hintWords 512 56 [0x6ab55ab4c6ab55aa5128b54a2516ab55aad56a93d28944a25128dd2da51ba944a250a4524aa552a954a251294b4a250a4526cb6448381c36daa1e6ab56965a,0x4aa552a5f4a97d2b4e2d96cb65b2f9792a5e2f2552a952fa552a954a978be5f72978bc954a979ca7754d38eea93b9dcee77a69dcee776fb7daadd2db55bad5,0x2d96d28e974a50b6524b16ca4527396db2d91c0e07024371b972b95c2e1706e5c2e4dc1b371b8dcb9372e0dcb8190c97032a85469e5fa817e9e954aa552a95,0x5534554d110b447ad1a934552d1a929e9ad955168b65b2dba9d45b2d16cb6d1552a9a21a68a50349468869d6aa0d2a928ea2c069a25b4a250b6d17496d54aa,0x4c3bd2d5024554915429345a298223bc8a96a9d3c88d1552a9a23d688f528d11ebb5543d55345283d760f57c2168a5128d15451154aa9f26550a8a71dd503d,0x2d96ca251219b8dcf650a85e65b4e1c486f338bd542f33855aac6a191b90e5d79171075541a9d4e9053af54ebb53a42a247aa2406553480c88c32292a95452,0x28868a21a9b3e5f21aaba8542a65cae572a15cd5d4cb85c28570a15c2e570b95c2994c3250a8572b95c2f064b85329942a15cae570b828944a251289443451,0x1f0f87c521f0fa02391f13c7c4f2d8f87c9c4e0f87c3e1f0f8e03e1f3f5fafd7ebf5fafd7ebf5fc597fbfcb2fe7ebf4341a0d068341a2c5329451a3d01f61a,0xaf412083d3bc0e07033b8848b430d114355a59886855d0f566bb411c0e2b0246ab54b65ba4d70e15bae3360558add207045a9069ab5aacd688b59ac1487c3e,0x1e9148b148944e255e8944a0a3d834422310afc42210f87c3a1c3d3bc3a1d0d86432190c8542a1309158ac7a8341c26130883c1e0f07afc160a21229143d04,0x8341a09048341a0d06b04103504824120d048341209068341a091b8dc1209048214a365282410a55f29148a5068d148a50482148a5068d14880402914a3452,0x82410562b1ed820904834422310afc422052291148a101f0f87c45228f8a43e2294abe521f36e0904158ac425a820f6371b8247e091a8246e095f82068351e,0x1c89048241cd846c36198904824123fc3d5541a0e7b629abfdb1541f0f83d615dcf101534020276803e1f2683d22916bf0582c5225138957a251282c14a51f,0x1cd884963])) n46_cfg n46_l6 n46_len6 rfl (by decide +kernel)
def n46_d7 : List (List Nat) := (n46_d7_0 ++ n46_d7_1)
theorem n46_l7 : LevelN true n46_T 7 n46_d7 := (LevelN_append n46_l7_0 n46_l7_1)
def n46_x7 := toC16 n46_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len7 : 127 = n46_d7.length := by decide +kernel
def n46_d8_0 := [[GP,IE,IJ,KB,MC,MQ,MV],[CI,GP,IJ,KB,MC,MQ,MV],[GP,IJ,JR,MC,MQ,MV],[BR,ER,IJ,KB,MC,MQ,MV],[EB,ER,GP,IJ,MC,MQ,MV],[EB,GP,IJ,MC,MQ,MV],[EH,ER,GP,IJ,KB,MC,MQ,MV],[EQ,GP,IJ,KB,MC,MQ,MV],[ER,GP,IJ,KB,MC,MQ,MV,MW],[EI,ER,GP,IJ,KB,MC,MQ,MV],[EI,GP,IJ,KB,MC,MQ,MV],[CG,ER,GP,IJ,KB,MC,MQ,MV],[ER,GP,IE,KB,MC,MQ,MV],[ER,GP,IJ,KB,MC,MQ,MV,MX],[CI,ER,GP,IJ,KB,MC,MQ,MV],[CI,ER,GP,KB,MC,MQ,MV],[ER,GP,IJ,JR,MC,MQ,MV],[ER,GP,IJ,KB,MC,MP,MQ,MV],[E,ER,GP,IJ,KB,MC,MQ,MV],[BQ,GP,IJ,KB,MC,MQ,MV],[GP,IJ,JA,KB,MC,MQ,MV],[BR,GP,IE,KB,MC,MQ,MV],[BR,CI,GP,KB,MC,MQ,MV],[BR,GP,IJ,JR,MC,MQ,MV],[BR,GP,IJ,KB,MA,MC,MQ,MV],[S,BR,GP,IJ,KB,MC,MQ,MV],[BR,GP,IJ,KB,MC,MQ,MV,MZ],[D,BR,GP,IJ,KB,MC,MQ,MV],[E,BR,GP,IJ,KB,MC,MQ,MV],[CW,GP,IJ,KB,MC,MQ,MV],[DQ,GP,IJ,KB,MC,MQ,MV],[CG,FX,GP,IJ,KB,MC,MQ,MV],[FX,GP,IJ,KB,MC,MQ,MV,MX],[CI,FX,GP,IJ,KB,MC,MQ,MV],[FX,GP,IJ,JR,MQ,MV],[FX,GP,IJ,KB,MC,MP,MQ,MV],[E,FX,GP,IJ,KB,MC,MQ,MV],[GP,IJ,IO,KB,MC,MQ,MV],[GP,IJ,JV,MC,MQ,MV],[GP,IJ,KB,MC,MI,MQ,MV],[K,CI,GP,IJ,KB,MC,MQ,MV],[K,GP,IJ,JR,MQ,MV],[GP,IJ,JO,KB,MC,MQ,MV],[CT,GP,IJ,KB,MC,MQ,MV],[GG,GP,HS,IJ,KB,MC,MQ,MV],[GG,GP,IJ,JR,MC,MQ,MV],[GG,GP,IJ,JO,KB,MC,MV],[CT,GG,GP,IJ,KB,MC,MV],[GG,GP,IJ,KB,MC,MK,MV],[DN,GG,GP,IJ,KB,MC,MV],[GG,GP,HS,IJ,KB,MC,MV],[GG,GP,IJ,KB,MC,MN,MV],[GG,GP,IE,IJ,KB,MC,MV],[CI,GG,GP,IJ,KB,MC,MV],[GG,GP,IJ,JR,MC,MV],[GG,GP,IJ,KB,MB,MC,MV],[T,GG,GP,IJ,KB,MC,MV],[F,GP,HS,IJ,KB,MC,MV],[F,GP,IE,IJ,KB,MC,MV],[F,GP,IJ,KB,MC,MV,MX],[B,F,GP,IJ,KB,MC,MV],[F,CI,GP,IJ,KB,MC,MV],[F,GP,IJ,JR,MC,MV],[F,GP,IJ,KB,MB,MC,MV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l8_0 : LevelN true n46_T 8 n46_d8_0 :=
  levelStep_fast (nl := 127) (nx := n46_x7) (hintZip n46_h 5987 (hintWords 32 102 [0xa5294a528ca1084240842108461084210842120432104210ccc1084230842008428284210e8a1084210849621084318c6b186318ca52942a08421086c100421,0x3e420424204260982a1847f0942509084218c637cd418fe42948152e9f084211108431044f900300c84110a5294444909f20080210842108318c6318c65294a5,0xbf0a8330a83d1744060180e80487890f12042e885f433e378c43e8c6c003e310fe303c08077a04080c001000200202003210841906419866290a4290a421465,0xa5294a5294a328421094a52e8250aaeab8c6318c63194a5294a5294a528caa0842108421084210842108421084210842108421084210855f57effbfc7f1fcbf,0xa2288a228be519502094a1288a2fffff18c6318c63f842108421084210850842108ffd0818c63084210a03f0842f084220843f08423084230842108501094a5,0x21ffc210ffe1f84210c02108c23088a10e8a1084370a9ce5042300065294a10843f001460c3e2f886f1c47f18be178441f84611850f7a048ffd0240c680a101,0x65294a5294a5294a32842108421084210842109084218c6358c318c65294a10842408642084219982108461084010850508421d1421084210d821ffc6328fe1,0xa1f87e108436001490b82183a1ffb80300c63294a528fee08421085c108420701ce739c1085c4705c1084210fc2908c230bca10fca10842e0908420c6318c63,0x210888421882244801806420885294a220424224810fc802008422be31947f08421b2ad6084340842e0843f0982308c3f28424284210a8210fe1050c00194a5,0xa10842b0a9ce5042300065294a187c0054030210862106320c6419866290a4290a421465f908109021304c118461284a127c84210c631be6a0c7f214a40aa81,0x294b7e96ffed618c63294a5084210802108421484210842118421084210842108421404210a8215286328d4108601ffc21507e60a422084260842308c222843f,0x300ca5294a3fb82e084210380e738210bbee090290dc2608c230bca10fca10842b0fffff8c6318c63194a5294a5294a528cbf08421084210842108421087f6,0x3fffffe31ffe52fe80f829f739c51842e0842a0fc2308c250943fb0541506840a4370982308c3f28424284210ac210fe1050c00194a5285d60014e0b82183a1f,0x63601ad003e36b50218c6dfa0631b4006a063fffff1b87f1fc7f2fcbf2fcb5f9465fd7f4a7e9ffffffa0c7fa14b5fa429707e1f87e308fe1f943f2854a50421,0x84f8bffbdfffffc0300c0300d0842108423e8fa0a52fc6d18da368da36b40d68c6d40da04010047c08400600200042100401a318c00f8c6d78c6d10c6de8c6d,0x21053a20039052b821fbbeaf85c003821309c237cc108a0e7421073811028a82abffffd41507ff07fff47c0afdeff22524118c21094148529f8441fffff10be4,0x8421084218c637cd4fd3e42109ffd1442104427cc417fe407c0427c442fca417dc427c847420efffff529cefdeff2252410be631be2fb19f10be4d13e2ffef7,0x822108451086318caffd44210802048a20484b1084218c6358d4fd2c4210802588020494551442108421086318c421084210842109f2114421086318cbfad44,0x296ffed6a0c76a14bff8680a07e95392e57d5ffabea18d4a514aa739c10848421084210c6318842108421084213e4210921108424cc42089f200802108221485,0x3eafabfffffeaa03e0553eafa56953bf7ffd7f52d4a5afff5fd4a07d2b4294bffffff8dc3f8fe3f97e5f97e5ffca32ffea57d5f0abe1184615142a287f6a515f,0x10058c0000063ffdeb7ffeb17fabefc4bffff100180f83eb12d0b42c4b0000318ffffffee77efffdfffffffffafff5ffebfd29fa7ffffde9fa7e9ffad4afffff,0x6000cc949847388e001c47baaff65ee23fcf789c0018fffffc1107c1f07d1f5a10b42168fafffffd635fc6b1ac63f801f1ad0342c60403e047c084010002000,0xb8c630000000cc9498533dce215ce001cf7d1c0000d40702e00010b003e500020184000015f38000b5ce0f8017b815775c0085fff2acabbfd61587f707c17,0x14b705c00395ffa5c7b2be9f9c0e8001700000703e02800802d4e001401841f005c3000000000000ec05001f0000a07c89493e632800001e42280000ee0002ff,0xc215ff765c4420bff75e17bde2005d652aec1fad4bf85c005cdf30ae235cc2f89c003a31739ce1800322524f9cea380073908700063002f085d4e594abb05cb,0x200842108421080000000000000000000000100421090210a42108821098210802108021094210942108421004210042175ef7fffffbddd7bfff722524118d7,0x100010000300000000000000100002800008000500200000000000fffff0000000000294a5294a50000007c050042108421,0xc217cd337c5ff88a51056b08c7f73be319c0039fff39cff003ff3fc001001f11c44210800000000000010842108421080000000108451086318c00000421080,0x2001f21c8319dc7f80e03fcee3efffdfddf70dc30380e739c31b80e025270241f71d44fa529f92e635dce594ab0ad6118fffffd9ffb3e719c7fffc63f9929,0x108401004010088220f82204210047c1f07e2c603f5ffeae1b87fffff418e9ff909f4fd3f25cc6bd28b2956152febf87e318c7f39fe7000e7ffcee77c00ffcff,0x701fe7f9d9ffb3ff1fc7ff83fff83e0ffffff9129208c6100404a4e0480423ffe22105fbdfffffffffa1084210847d1f47ffffffffffd08401004011f02100,0x11b8000003e05840a180031814300c6e39dccffd9fffdcefb1df22524118c2ffc4420bf7bfdcc39fee380073bbe71bbe37000e31cc000800308e23b9c739dce,0x80080800d5755c0300c0300d4b52eebfac630006320c6348c6310c6330c6318c000002310ca328c6350c6318d4318c631800000c6318c00001405019f,0x8408d4408c6000c8320c1b20084018c089800d900021000000040100a00fe2f880c0301f009e27890213042fb000e8be378c43f8c6000c4340c0f0200cf8102,0x691dc6618c7f58ca428c7f08c6a18c3f1908300c11f8c0301084200001108431044000800100601800490002108421084210a4110a4110840018420c8330cc3,0x108da368433ecfb3e3d8d83f8fe340c1b0200cf810c020080200360180603e04319f1806c0218018fe3a8c7f18c7ff8e831fc631fff0f8c001a3fff8fff003e4,0x42ffc5ff888b4c12b240020c2e65fc50141608017f808455956212d4b50850bac4a12d4b5096b10842842101421080a10840508083032c0b842105ae10fb3ec,0x21084210842184210142108086318ca529430084212042148421f8821084c1084230842008425084250842108601084010860a142025294a90a108094250842,0xc949842fc0df81be217ef7146220001f3fce00441157f6a000e001ce529c2a5042780be284601388e780a0218c6318c63294a5294a5294a5194210844108421,0x18c003ec1084202008003a2e88400018002000100404011f1084f10840001820000010842108421086210be218ba217ffff83e0ffffffb3df67bf6fffffb8017,0x21084210142020421705e10842f78421214202848508084210a10bc2e2148428421d1085d1084060180074400084210842108421084217c42fffff10ba2e8842,0x4285c5f8421fbc3eebc3f1e03e0e43e2fc3faf8be217e1707c1787e10bffffffc5f16be2ffc50bba10bfe10b8200bfe0216a10b8857fdff7fdec2fdc4210a10,0x2028081000000000401485010b921421c0401cff3ff17c5aff3ff15ff7ff3fcffffffc2108439c80bff17e17bc3f014050e7042ffc52,0x20e8420210842843f010bf0843f08421000000840000000e0001f0000000000d0be2d0340000004004000000003fcff3e000000f80000005cd70000000000000,0x23fffffff801ffffffffedf87e5117ff18445ffffe0f83f11445ff801f17fffffc00f8a31102008020004000800408021014040100001084210a0280a1087e10,0x2f000000008000001fbfefcbdf80f8011047ffffe3ff801f8ffffb7ed6fff80f83e0ffffffc5df7463ffff82fc7f1f8be007c11044000001f07ff107c1f8c400,0x3ffffff0fcac2ffed0b0be63180070000f80000000007ffffe81a00000020020000000017e5f80f80000001f05f97e0000000000000000000000000000007eff,0x21f85c5fe3b9fffffffff9fffedf77dd677f9fe5bfffffffb7e3c07c1c8fd02b7f5fd6adf17dceffed4a5bf4e72d4fffffb7e96f83f6a0296ffdcefff9cfffff,0x3ee77ffffffffafff5759cebdbffbfeffb5fffffe94fd3f4fd3ffad3f7a7edffdfeeffeffbd7ffbdef7b98c6b5bfff83e0fffe2febfaf8bee75ff407c14ffc57,0x3e0f83e0f823f73bff003f0f8bf0f8bffffffffffe6318110450812102d211fffffff801f88908101004010002000400404011f17c5f000424090217c5f177bd,0x10200000d6800003e0003e00000000000000400020000000739c000000739dfffff1f8011fc7e2fc7e2ffdceffc008fff6ffff1ffffff8280f800000011a0011,0xe739ce739cfff9fff3fcf3f98ff8fce63ffff700000001fffffff80000001fe3b800001fe7f800000000000000000001f73be00001fffffcfff803022000000,0x3e637cdf998c6f98c637ec6300e03fcff3b0ec39fecf9fffffedff9c1f03007ffce68a4e9898fff9d0789e2741c00f822089c0039fe03ffe0f80f1880113fcff,0x1267253f37ffffffffffffff9be6f9be6fffffb7fffffcc6fc7e0f83e6fa106f9bffd1be6fa4dffd8c637e9ffda9fffff6fd2df07ec6018dff98df37fe637fe6,0x3e949be94a4094a409fa4c949b494a529424c949bfffffff318c632526f9bfffffffffc094a409724c9499ce739ce739ce7392931929318c6319264992649926,0xc6ffd3f37d3f37ffffffe6f992937ffffffffffcc94a5c677fee77feefb9df318c64ffe64ffe6f993f725294a63f07c1f4fd1f4ff5f4fcc6fb920f8129f98c9,0x3fffffffffea6f98c637ffffffffffffff98dfa7e9fa7ff5a7ff4ffcc6ffcc0f80c6fa3e6febe6fa4c6ffcc607d00318dff98df318c637fe6318c6f98c6f98c6,0x1f047e731ce739cc731cc731ce739cc731e2630180621084211f433ffffd8c003ecfa10802008030004000802008023bdef7a0077bdea3bdef7bd477bf31bff,0x6398000000931fe7f9d8739d8731d0789cc7f98df3800731ec6f98c73ffe70181f3800701e26000c73fc07]) (hintWords 512 56 [0x1b0c65e330b8d866350b86c6833170c45c33190c4362e130984d33130984c10134c84d31980984d2f130904824120904824120365c1e0f4b8381b0d05c2817,0x1d0f26a361b05c743a0b8c43436188e87a3d980f074361d0d834361b0d86c361d0ee66331985c2e391b0e874360b8d86c3a1d0b866321c8ba68170b8682e37,0x1d0c86433171209132248c8643a9e0ea76499b8d86c2e19ce8944b250c86539221148a4498924643221ce087372190e6a439a0426c361d0e86c361d0686c36,0x2a9542e552a9549a4d2a9549a1a2a9549a512ccfca25526934aa5526934a2242a9549a4d2a4f8a045229167a450b9142e241209048141209048240b926703a,0x294f4b45c0f078b65b0f1549a4d2a954aa4d26954aa552a9549a551c954ab402a954764d2685c2e172a954aa4d2a934aa552a954aa552a954aa552a9349a1c,0xa1d08c941269346432318c8644d268904862121148a241c94c48243093872241217cbe1a2717c482429504ba5229174be522e8e47239a04fcbc5b291767c52,0x3b85c2e170d0e024383c0f4ee6a351b0d8170b9943547351b0eb463a868ca743a1a8d26e371be8a6f349a86432371b86432369a8d46c359a8ca6a351a28868,0x190c86544241a4d94d351b0df49379aa98693552cfc4b3f1a86445228c86432a19108a4539d28e749399ce901aa306a8a7339868f4733cd08e0100d5203478,0x24522904822c723947d41161445229148aa7a28bc8a4487a9e454185c2e87229148a86229142e45a7070344541209040da72090481408e4df4a379a8d232,0x4d000360000000009a002680000000013e1b4f27d3e9d4ea76a41b4da7d3e9e4e835389c4e272a29ca8245209148245209a48a692151492400091002400091,0x48255349a48001200000242aa0048a45229e4f2793c9e0da8836a24f2793c9e4f27836a40da92a89b51289349a4d26aa60000000009a00268009a4d000009a,0x2c2b400aca7d489d4fa6d369f4f2793aac4d25534954d256b0954ad5c00004d801369a00268015600001369b4d0013400002692a0000000009248249209e,0xba8c2ea351a8d469a51a6946594d26ab65151801620000268009a0006d460000268009a0000146a34d268a2004f800000051a8d44b028a6934b00027d3e00,0xaf271395b50282b09c4e27aa75251a8d46a351a8c78a351d7946b25955d46a34ea8d46170ba8d46170b86d461b5186c36a351a8d375d51d7136a351a8d46a3,0x4fa8d46a34f28d46b64fa7d375f51a8d46a351ad546a351a8d46a34fa6d469f4da7d469f51a8d6aa351a8d6a9f51a8d3cb451ad148a35aa8d46b45127d3eb4,0x5c2f170b85c2994ca150ae572b85c2e2c6b85cae6c495b08ed703b5c0ed70b85cae876b85cae076b848a4522b848a452291b0245369148add46a35ba8d46a3,0x5daeecaca1daf176bc1daf192bc64a8542a65ca9972a62cae542b9b21454cb81db1d42b850ae172b85cae14ca15c28570b95c08d72b85c2994ca150ae57251,0x532994ca65306d4ca650a8572b9662e542b9b332876b850ae142b85cae172b850a8572b95c2e142a15cae570b850ae142b85cae172b85c2e170b85c30d98c9,0x532994cbc53036d166b2d92c4c2532994ca65329878a641a9ad03b530ed78835e58476bc5329992a65320c2ea6530ed78171da9986a6532994ca65359c2ea6,0x14ca65329876a6])) n46_cfg n46_l7 n46_len7 rfl (by decide +kernel)
def n46_d8_1 := [[D,F,GP,IJ,KB,MC,MV],[GP,IJ,JP,KB,MC,MQ,MV],[CS,GP,IJ,KB,MC,MQ,MV],[GI,GP,HS,IJ,KB,MC,MQ,MV],[GI,GP,IE,IJ,KB,MC,MQ],[B,GI,GP,IJ,KB,MC,MQ],[GI,GP,IJ,JR,MC,MQ,MV],[GP,IJ,IK,KB,MC,MQ,MV],[GP,II,IJ,KB,MC,MQ,MV],[A,GP,HS,IJ,KB,MC,MQ,MV],[A,GP,IE,IJ,KB,MC,MQ],[A,GP,IJ,JR,MC,MQ,MV],[CP,GP,IJ,KB,MC,MQ,MV],[GP,IJ,IU,KB,MC,MQ,MV],[BU,GP,IJ,KB,MC,MQ,MV],[CL,GP,IJ,KB,MC,MV],[CM,GP,IJ,KB,MC,MQ,MV],[CG,GP,HS,IJ,KB,MC,MQ,MV],[GP,HS,IE,KB,MC,MQ,MV],[GP,HS,IJ,KB,MC,MQ,MV,MX],[CI,GP,HS,IJ,KB,MC,MQ,MV],[CI,GP,HS,KB,MC,MQ,MV],[GP,HS,IJ,JR,MQ,MV],[GP,HS,IJ,KB,MC,MP,MQ,MV],[E,GP,HS,IJ,KB,MC,MQ,MV],[GE,GP,IJ,KB,MC,MQ,MV],[GP,IJ,JX,MC,MQ,MV],[GP,IJ,KB,MC,MM,MQ,MV],[BT,GP,IJ,KB,MC,MQ,MV],[GP,ID,IJ,JR,MC,MQ,MV],[EW,GP,IJ,KB,MC,MQ,MV],[CG,GP,IJ,JR,MC,MQ,MV],[BS,GP,IJ,KB,MC,MQ,MV],[GP,IE,IJ,LV,MC,MQ,MV],[CA,GP,IE,IJ,MC,MQ,MV],[CA,GP,IJ,MC,MQ,MV],[GP,IE,IJ,KB,MC,MT,MV],[CH,GP,IE,IJ,KB,MC,MV],[CH,GP,IJ,KB,MC,MV],[CI,GP,IE,IJ,KB,MC,MQ],[GP,IE,IJ,KB,MC,MQ,MX],[GP,IE,IJ,JR,MC,MQ,MV],[BJ,GP,IE,IJ,MC,MQ,MV],[GN,GP,IJ,KB,MC,MQ,MV],[GP,IJ,JR,MC,MQ,MV,MX],[GM,GP,IJ,KB,MC,MQ,MV],[B,GP,IJ,JR,MC,MQ,MV],[CI,ET,GP,IJ,KB,MC,MQ,MV],[ET,GP,IJ,KB,MC,MQ,MV],[CI,GP,IJ,KB,MC,MG,MQ,MV],[CI,GP,HU,IJ,KB,MC,MQ,MV],[CI,GP,IJ,JR,KB,MC,MQ,MV],[CI,GP,IJ,JR,MC,MQ,MV],[P,CI,GP,IJ,KB,MC,MQ,MV],[BJ,CI,GP,IJ,MC,MQ,MV],[BE,GP,IJ,KB,MC,MQ,MV],[BN,GP,IJ,KB,MC,MV],[GP,IJ,KB,MC,MQ,MY],[BO,GP,IJ,KB,MC,MQ,MV],[BO,GP,IJ,KB,MC,MQ],[GP,IJ,JR,LQ,MC,MQ,MV],[BE,GP,IJ,JR,MC,MQ,MV],[GP,IJ,JR,MC,MU,MV],[BN,GP,IJ,JR,MC,MV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l8_1 : LevelN true n46_T 8 n46_d8_1 :=
  levelStep_fast (nl := 127) (nx := n46_x7) (hintZip n46_h 6331 (hintWords 32 102 [0xc000006398e93b0e73b0e64a4c7000e78c4e0480c7000e7700e0701c6398e739ce739ce93a4ee4a400018c741d2789d27b2527fa527724070012731d2749cc7,0x842188bf9164fac040b9c95a08e20966318c2bb9607017f70965214825908e72c8a22cc6bad4b52c8459084239c4bb8c675dce7396422c2e4ac0b739ce5adce,0xa329021084210842108421084247388e718ce70c63194a5285c1084240842908422084260842308420084250842508421085c108401084863108e712e635c84,0x2c4247ff8ffffb7fea001444a49ffc4c6347ea53c847800052811882208801f39d47000e7294e1528213b88a23a2e09c9b510c620c6318c63194a5294a5294a5,0x3e6f93e427ffff90df37d5fffedffffff213e427fffffc9ff93ff713e6318d6353ffb13ff27d4aa5be0f9084013e421084ffc84ffc84f908a213e0f90882109f,0x7ff93ff191efffcdfffcdf7ffffffdeaf9bffffffffffee718ce73bff73bff77dcef988623bff213ff27d4473be94a53f37ffffffffffc84fb81f03bee73be6,0x144ce480f8080c83e827d1f22119465e42109ffffe4fe73fffc00fc7e8fbc007fde000119021004000800100783e040000167a4ee4448fc000022417d0447c44,0x2974a57ffafff592884a92048554150c9324575500a053ea150ab2d04ba25494a5545a53752d4bfa96b5ad294d129a53e94fef4dd3f4fd161a1280a7e9452e9f,0x2108421184210842108481085210864208421998210846108401084a1084a1084210d129a52c94dac318c65294a1b042108436080210a5294d129a5d29bd129,0x37f5000a22524ffe2649a3f529e423c005000a8c41104400f9cff38007394a70876afab6109e89da7f1a04e9529294a46318c6318ca5294a5294a52946508429,0xdf7ffffffdeaf9bffffff6ffffffd8dfb1bffffff6ffedffa53fa58c6b5a9ffda9ffbff6552df07e80a7d263269ffa69ffa7ea4a5544fedfa1084dfffbfeff6,0x1f87bdf87e1fb7bdefc63effe31fdec00fedef7bde00000ff811802100d8008001e07810040000163b8ee058dbc00001f813df87bc581bdf8fbc7843fff37fff,0x657888109021104c118461284a121084118c640a831a0452882aa0421088442188213c801806420845294a210424224810bc802008426318c030078300fbdf8,0xa0280a52a0a5294a529425294a5294a5294a5294a5294a5094a50948f21084118c640a9fa20a52940579405294a5294822086320c641986228845108a228885,0x283e10fc01092298a62488a33347e6fc8518ffe00000af8be5294a2f842af800108421208822108f21046308a4294a5294a5294a5295e5114a2294a6294af,0xa18fe3f88c71114a20da2190a4290c62114a208be1fc85290bffffc110441f07cbf2fcbf2fe25f801f8ffffb06d60d83f08c2009425082208823f0463100011,0x2608c23094250908489086318df35063890a520554084211108431044f900300c84110a5294440848449021f9004010841c471288a2d1465f8be1f8461184a1,0xbf19541384e108461305211082199821184a128421ffc2a0dbe15294a084e001ce529ce7f855600144210838906420cc3314a4294852148428cbf2102120426,0xa5294a5294a5f8ca5f8421084210842108021084210842108429084210842108c210842108421604210fedbddbffb7ff6b0c63194a528421086c10842a50c65,0x210fce751c0039ca53855b0aac0028213a8ff01c0729ca7297e32fd415042108461fa8240a43fb8429304230942508420502dfb06ce0fffff8c6318c63194a5,0x3fbdffffffffff8c7ff94bf0fffff84210ffffffc0300fff297fbdefffffca5f8ca10a8210a83f0a86108c25094240a43fb842630423094250843fb054a086d4,0x1bf6fdbffb7ff6fdbf6ffedffdbfd37ff6b18dfffffffffffffffffdbffb5bf8ffedfffff1fc7f1fc7f2fcbf2fcbff97e32ffffffd214ec3ff87ff0a943284a1,0xc138be007cea51ce7fa80701ca729d9efb3dffa82a0dfffb91292085f318df1084a0a4e94fc223dee22105ffffe0f815fffffffffffffffffffffffffffb7ff,0x10000080000000028000100205000008000028e7533df67bff52aec65c8949042f98c6f8af711082fb3fffffff39d4a38007394a7087eafabe109cc2f88df,0xf0280cf81020000007c0202803533ea000000000056fea67fec000000014350d4350c000014350c00000000000000000000000000a000000012000080000c0,0x6a20cc330c8408d4408d430018320c8306c8021006303e6003640008400000010040280350be20300a07c0250be210842fb000e894350c4350c6c003e310d43,0x3e9fa7e4f885337fe0f8a428fc0300fff108a5294420855f07c21084242108000044210c41100020004018060812400084210842108429044290442100061084,0x3ff174421086318fe31084268c6d037e300c6d80a021fc7f1c062288a2288a2d1465f8be1f86420fe0118461284a1fdbf610bfffc85217c63b08a51043ff8424,0x3fff8845f97e2107e682be1f88421084218c6318c63108421084210842294a368da318da218c6d68dad1b46df8c6d78c6d10c63181a018da218da218da31b7ff,0x5090bf012bff54850fc04a17c421085af8bff1294a50bf08484afaac2fa85ffffff5085fffe4290bffffc5ff8bea52bff27d3f4fc8a10a66ffc1f0c85ff83e0,0x4210842108421085f1096358c431884318d831fc621887ffffe2e8842131831fd82108435ac7f1084f1084318fec1080360043108421084210ba217c4010042,0x14130461184a128484a5084a58c6b5ad418ff6a14bf08554084844d0142105499ac631a42b5a3400c038d854294a517c21528140842108842e884360fe318863,0x2108421084810e8c10843f3042108c2108c210a0a10842125884210c631ac618c63294a50a82108421b06c1084863106e190661fca4290a62ffe5197ff205c1,0x6108421092c421086318d630c6318541084210d82808425294a5294a5294a3284210e825094a52908420c6318c63194a5294a5294a528ca1084240842108461,0x6220541104c11846123de4120c6409031a02a504a2288a228be519502094a1288a22108418c6318c630842120421084230842109021f8821087e60842118421,0xa5294a32842109021084211842108421084810c8c108c2108c210fca10843f284210842125884210c631ac618c63294a50a82108421b0601084823086f19066,0x21090211842118421f9421087450842108424b108420c63194a528541084210d836084242108318c65294a10843309826318d63108420c6318c63194a5294a5,0x261206c4210841fc64288a2d1465f888150461184a12849fb12c31fc452882a50482308c31884528822307e611a4218c63294a5294a5194210848108c2108421,0x63294a50a821084210846318ca5294a5294650842118421084210842108421084210842108421098c6358c318c65294a150421084210908420c63194a528481,0x6318fe37ffef6fc631b40df8c031b4c93246318c6318ca5294a5294a5294652042108421084210843f5042108421084210842108421085ca4a6cebfcc6b5c63,0xa4ce48318c6318c7f23fef27ff9fe5e5294631b5e318da368c6d68fe36b46d1b7e31fc4318dbde8c6368c60680636a04318dbff8c6368c6d27deff93ffce7ff,0xa5f90a52fcbf197e52fc852ebe5297fff94a5f8ca0f80a5f94bf27c84213fffffff18c63ffca52fc1ff94052fca5294a5294652fca5f97fa294bf294a5f94a5,0x129759ca4a7eadaacafabee4a529739ce4a7ff739ce739ce739ca739ce038294a48e138c93244e7380e03bee138ae2b84e0b88e7382e4a5242108318c6318c65,0x4b7ff0fc2defc3f0bfffeffadeb18de31ac7818f631fc6b1ac60fbf00c7fffc63fffe31ffff631ff6b7fd635ac694a52e4a5db4a7ee4a5df4a5fffbfff7b9ce,0x129739c31b9c52b82173821039294a48e138c93244e7380300d4e138a52944e0854e038210842318fb8163b816318c618f00df800fefdbc781fc781fdeb161f8,0x63f8feffbda31b5e3188636f46368c6068063688636bc6368c6df8c0d00c6d4a5291a46e1a47f2a4ae2a4aff9465fbdce0a5c15052118461284a1725294b9ce,0xa520529a53e1a1096210c4313e4f9084211c42109421080a1318c606318c6318dffc3f1f7bf0fc3ca52bc6318c6d1b46d1b5a36b46d1b7efc63fffff18ffc63,0x284253e6f98c6ffe9fa7e842568a52a962113405024150c63185ffd01f053ff150a4290550d12e5503621084f914422be4218c63514ba528421026318d418fe4,0x7f1906320d431847f1854318c66fd063fa8631988627c641800320c842108327c00210c6211ce27cc6f9084210c4afc9527ea4b39d6228c6fabeab2884f9094,0x4722c95000842109ff908320d5f5afe420c26318c4210a520529fafe1f9beafd3f4f8c6639c8419064390e421d4400c7f2448120c8330cc320c6419465f8c83,0x3e4210842648b210a319484213e4593f7598c65aca518c8521565ffcab1906b0ac35ad6ab21174ad16ba94a239c5f3900c010e239345268a411c823908427d64,0x3ef27ff9fe564211e31bd631ac791fc7f18ffff8d6358c8f792bfce7ffafc63ffd75aac7f5afe318c62cf49dc889ffffe01b01f1fc825fc9f5888f7afff01015,0x852908528ca518ca428cbf197f51d5632944738be72000019ce529c64a800420c83b8cc3297e41fc231a8630d4741908300cff20c033933920fe320f23ffc8b,0x210908420c8320fe3f90a5210a5f97e5f8ca3f9484213ffffffff8c7f2fffff94a52fc8427c8427c801806427c84f9004010842148521485f9085294a4290a4,0xa5294a5294a528ca108421084230842109421084210a1ef4091ffa04318c65294a140421090210a421088210982108c21080210b0a108425084210842808420,0x4e4a5c24252813bee4090e1390e431ec8bc4f169026205f7bfff63222420487bd08631024204842112148521745210ba214852122429485f17c4318c6318c65,0x3f4408841515450842108843104279004010a460882290a4200412108a2048f20080210891245f4a7624a45f789281084217d02fa05f4a7e24a45fffe28123e8,0x10a52044309e4f910227c8251144791e42104231042211e4f9084118c22108217c8420842108442088f1108a22884208c612bff508841108f23c84208c632054,0x6b1886b1fc7f18ffff8c421084318863fbdff123ff4090818d080210b02d0840908408685ad03118c210842f9044408463095f54444208483190247fe811082,0x6d78c6d10c6de8c6d18d806b403d0dadf8c631b503034031b7e2f886f1fc7f18beb7fdebffc42effab10beb603e300fffffd1f40bff43c481090217fff18c6b,0x1ef40bbdea04c63188609081210847c5f10c6318c631a1e243c4810902114a51b46d1b46d18dad1fc6d6886318c6d43de8123ff4086318d03121026a0631b7e3,0x10f16908fbdffffd8cfc4484090f7a108631081210242108f89e2f8ba2ef45f17c48409081745d1318c60bbd121e243c5d40be867deff8bbd1318c67d8242048,0x31ec8a1e2]) (hintWords 512 56 [0x6a13da96b683409ed027b41a8d06a341a0d027b409ed06a341a8d06813c9ed46a341a0d06813c9ed46a341a0d068256d49568b41a2d00db3d9e901cda4283b,0x1f0f87d3db48f87c4f27b59a8d41a3509ed4b6341a04f6813da0d468351a04f27b51a8d06813c9ed46a341a0d06813da04f68351a0d468341a0d02793da8d4,0x6ab7dbed96cb65b2d56ab7dbed96c84929704a365b21b6e3712090b6dbc72391cdb8296d1d86c2e390b85c8ad81f0fad83e1f5aca49c2935ed452290f8a445,0x4adc9c8e44a94dc8e40a14ca6954a94c8a80b8a7139701f5b87cd56ab85bedf1a37daadfb8b65b2e06ab65aad96fb65bed96cb65aad96ab65bed96fb65b2d5,0x68df1a27768ded4e1b1da41217a0e070363b68a9d4ed1bc871a2d17429d4f7848a4064e60855829770806c361b0da46ece4bab92e8e42fa552ae44aa56e695,0xa8a552a954a96d2b734a841a2a753b448ad153a0da2d1539dc7a3dbe8f47a77688f5243d53b45a277b0a9d4f57491dcee773bdc8ee771ea9da2a768915a2d1,0x48244884522a452180195d064444b5fd2d7e080412a100825420ee4b0412c95bedeef579bc2583c100f07820100804020980f0783c95b8256d495b12592d58,0x1913864321913864321d8c8764e190c8643b1d938655978bc4720d0f3c472f01cbc1e17f53a9d2091732452032ba8c890a7c129d2048c0a41237e68b448a45,0x170e472f3c28b9e6391906c361b190b86432193cc646b1c8c86432170c83632170c864f4193cc6465c20e46432190b938f24e3c9381ac186835831d8ec9c32,0xd069f81abccbb158b0d5c6d651b256d381a289467f867d0edf18a7c06b13887be1c21887be1c34512ce18a21a28944a40dbc149387129515381ec28b836f3,0x1f6347c3e1f0faca9c4e0fa8c3e0d8e468391ce3476391c86c36657ebf5fafd7ec01fa0d06bf5fafd7e8d1fc597fbfcb2fe7e965fafd2cbf5fafd7ee31fa1a,0xcbe58395cca8531e31188f3283b810e6ce170b8c42e1718bd32665c9646f81a0be431e52290fad83e1f599389c0d0f87d8e0d0d31c1e292eca4391c8e65d7a,0x970f50715970710a4541e7f3d9d85e704221be8f6f768af2729f480d5026a1e0f6608b960f66f3594c8cf4241b1e9dc3d99cc1148a45228708b5d0d1143590,0x2914a33190844e271389a162685229148b11090d222120941a23111a444361a86c6231188c3fd06db7f8e47b171e3fdfe3c8b86834396db6c790006c58723c,0x33a1a86c3420f74f3ddee0dce06821188c0423118d1078a5192946736520d14a321e0f0783c1e0f14b43a01c8e4721e0f0783c1e])) n46_cfg n46_l7 n46_len7 rfl (by decide +kernel)
def n46_d8_2 := [[GP,IJ,JR,MC,MQ,MV,MY],[GP,IJ,JR,MC,MQ,MY],[BO,GP,IJ,JR,MC,MQ,MV],[BO,GP,IJ,JR,MC,MQ],[GP,IJ,JR,MC,MP,MQ,MV],[E,GP,IJ,JR,MC,MQ,MV],[GP,IJ,KB,LU,MC,MQ,MV],[AZ,GP,IJ,KB,MC,MQ,MV],[GP,IJ,IL,KB,MC,MQ,MV],[GP,IH,IJ,KB,MC,MQ,MV],[FZ,GP,IJ,KB,MC,MQ,MV],[GP,IJ,IP,KB,MC,MQ,MV],[GP,IJ,JT,MC,MQ,MV],[L,GP,IJ,KB,MC,MQ,MV],[O,GP,IJ,KB,MC,MQ,MV],[GO,GP,IJ,KB,MC,MQ,MV],[CK,GP,IJ,KB,MC,MQ,MV],[CK,GP,KB,MC,MQ,MV],[GP,IJ,KA,MC,MQ,MV],[GK,GP,IJ,KB,MC,MQ,MV],[GP,IG,IJ,KB,MC,MQ,MV],[FY,GP,IJ,KB,MC,MQ,MV],[GP,IJ,IQ,KB,MC,MQ,MV],[GP,IJ,JS,MC,MQ,MV],[G,GP,IJ,KB,MC,MQ,MV],[GP,IJ,KB,MC,MQ,MS,MV],[H,GP,IJ,KB,MC,MQ,MV],[GJ,GP,IJ,KB,MC,MQ,MV],[GP,IJ,IM,KB,MC,MQ,MV],[GP,IF,IJ,KB,MC,MQ,MV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l8_2 : LevelN true n46_T 8 n46_d8_2 :=
  levelStep_fast (nl := 127) (nx := n46_x7) (hintZip n46_h 3182 (hintWords 32 102 [0x1fffbf1fc6de2c604f7bfef7bc427884f109e216deffbc787e06ffbdf87e3ef16302deffffede27fde207df80611f47df87e11f1231840bfbffd1b13fe2fa3e8,0x1ef0100f413e2f8beffec5ff8be87a0424085f423ef7fc5ff8bffffff1f891f4090f7a048ffd02423ff420484090842042177021770217f0217f02103efc031b,0x59c89e217def7884f109e211084f91ff7ffe416722ffffffc44ff89047bdef41048ce502423ff4204f7891ffa0421085d2772213fe0203f123def1ffe47fc64,0x3e200842633fffb04210bffffc5ff890212042fa102ffc5ffffff889081091ffa04847fe8409081210840bff13fff8a3ef7fdff7a1e8f9042fe442f91ffffe24,0x3e218be2008021084210ba21744210844c6082108401304010842108421084210842108421084410898c10421084218be218becfffec10842263041744210802,0x165e884210859c63221084210842108421085f10b38c6442174426318cfb04210b38c645d10842fb19ffb04210bfffffa2108426080200842108421084218842,0x142ffc445a54959145284a65884a581405fd45114451145f288a8104a2114a212cab28845588ab2aca210845294455294a17fff9091ffa00a52c0b42845288ab,0xa5294a529465084211042108421084a10842143de817fff9086318ca529421084810852108441084c10846108401084a1084a1084210a021080210a84a1294a,0x85284a211884208442008027c82104a52884421484288a92a9655c4a2294a2288422108417d29409db720452880421004410aa5ad05f8be218c6318c63294a5,0x210902109021088210982108c21080210a0a1084250842108424210824252810c63194a528501084210a0200842411044210824a4451144511444288a811084,0xe7000e000000024e0010e03ccc0380e201c0701c0701c0729c0711c2051c0009c000104410c6318c63194a5294a5294a528ca1084810842108c210842508421,0xe00000a0281f39e42380073fc070014701c6300c03388e201c07380e701f47d9e473fce701ce701fe3d8e423fce33800738f4706c000000001cf21000700000,0x6078100ef41210000001001010019c47100e039ce73a8ea39ce738ce738ce438c6938c62384e638ce3380e0384e2394e538cea18c631886738c670000039c63,0x231d8000d800407c0a044844d00000054318c616f74000004b854290a416c34529540ec842745d10180603a013c4f14842e885f6001d17c6f1887d18c0018868,0xa528421090210a421088210982108c21080210942109421084215042100421218c4038040181f210842189fd9000dec8e7114637d4006d4427c80a0084044c0,0x12000080000c0000400000000000000a0000400814000020000043188318c6318c65294a5294a5294a329021084210842308421084210914a246c635ac318c65,0x4308c000006318ca328c430000318000028694a520000000000e4a5cc4a58000000038691b0691800003c7f181200000000000fb00000000000000000000000,0x60029294a40300c0300d494aee94ac630006350c6348c6350c6348c6318c000006350c6350c630240e03120fdc000001f02c0050c0018c2348c6320c6330c63,0xe8be348c4348c6000c4340c090380c481020000002002020034a5290240a0240c5252a6252c63000630090380c483ec0000007c0f1a46a1a46a180031a86a,0x3ff0022f8c5e04a520f81c9039ce00011001c0701c07000002524f89c649922fbbe000004f89c5f95c2f85cafb9c1fa529489220240c0240243c484884210bec,0x2148421104213042118421004214142108745084210843f4a7eeb2536b0c63194a5286c1084210d820084294a520483e0483ff4a7f14a5f1880117fd29ffd29,0x5000000009000040000600002000000000000005000020040a00001000004a52918c6318c63294a5294a5294a5194210a42108421184210842108481,0x18c631800002804030c0fdc000000402c0050c0018c0300c8631000000000008421086230000000020dc350cc30000050c83000002000c300000000000000,0x6300062190607808061808100000008010140190c6200601806019084210c458c6000c641846918c6218c6618c6318000004621946518c6418c6318c6318c00,0xd21485fffffff888417feafffe4225204908214cc9300c248a29024094a442290a4108294a5490a4421104610180200c012082410421085f2001d1106a18866,0x8210842318425a96a110822252402529027e9124c690bffffc442094b5a889124c222524118c22088210842d1044f8889490463095f57c44208844a48410926,0x211042130421184210042128421284210842a0842008424205294908448926104c2118c211129201294813f488c61104411482114821084217c8227c4422524,0x4e300c0318c2114c530841318ce304c2108823086318c6318ca5294a5294a529465204210844108421084210842122524124c69086318ca5294210848108521,0xc037cce52d7f518c231846318c231846118421085ad0bff118c6348463185ffffe2d6846318c63084631a4270beefb84ef8beefb806318c621842998c601846,0xc2318c6118c2308c210842ffc5ff8886318c609842098c6108c601806f9842298a6108c6318c6108c61094b52fea12d6210846318c2318d213beef8bee100c6,0xa529465084260844108421084610842108421204213042190821084c10842308420084250842508421084c63184631a4218c63294a50d82108421b0401084c2,0x308c218c6318c63294a5294a5]) (hintWords 512 56 [0x22914a45222914a59b29482411188c8241a41a69435209041a0d11888420da190482231190482231188c4749a3cf06a2311086807c3e1f0f87d111f0f87c3e,0xa08fa71aad4ea0a44522dfb4e4522d24f852294de43210848643148a44e261090c86271390c862713d2698352190c4c8b1322e933e5229068a514229142052,0x22914361a951148a45229148a45229141a120d8e436391a06d00b50d2d56a0d0dae872690d9a4283b9349a4d26934964a141cc964b25924901b7f1f0fa943e,0x1c8e507aa0a609074d1ceb278d8d4cb1b0d8c08c86432190c82839d46ae56bb5dd334e80c012c64801952c964b190ca744b06d7c8a4522b608a45])) n46_cfg n46_l7 n46_len7 rfl (by decide +kernel)
def n46_d8 : List (List Nat) := (n46_d8_0 ++ (n46_d8_1 ++ n46_d8_2))
theorem n46_l8 : LevelN true n46_T 8 n46_d8 := (LevelN_append n46_l8_0 (LevelN_append n46_l8_1 n46_l8_2))
def n46_x8 := toC16 n46_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len8 : 158 = n46_d8.length := by decide +kernel
def n46_d9 := [[ER,GP,IJ,KB,MC,MQ,MV],[BR,GP,IJ,KB,MC,MQ,MV],[FX,GP,IJ,KB,MC,MQ,MV],[K,GP,IJ,KB,MC,MQ,MV],[GG,GP,IJ,KB,MC,MQ,MV],[GG,GP,IJ,KB,MC,MV],[F,GP,IJ,KB,MC,MV],[GI,GP,IJ,KB,MC,MQ,MV],[A,GP,IJ,KB,MC,MQ,MV],[GP,HK,IJ,KB,MC,MQ,MV],[BZ,GP,IJ,KB,MC,MQ,MV],[GP,HS,IJ,KB,MC,MQ,MV],[GP,IJ,KB,MC,MN,MQ,MV],[GP,ID,IJ,KB,MC,MQ,MV],[CG,GP,IJ,KB,MC,MQ,MV],[GP,IE,IJ,KB,MC,MQ,MV],[GP,IJ,KB,MC,MQ,MV,MX],[B,GP,IJ,KB,MC,MQ,MV],[CI,GP,IJ,KB,MC,MQ,MV],[GP,IJ,JR,KB,MC,MQ,MV],[GP,IJ,JR,MC,MQ,MV],[P,GP,IJ,KB,MC,MQ,MV],[BJ,GP,IJ,MC,MQ,MV],[GP,IJ,JY,KB,MC,MQ,MV],[GP,IJ,JZ,KB,MC,MQ,MV],[C,GP,IJ,KB,MC,MQ,MV],[GP,IJ,KB,MA,MC,MQ,MV],[S,GP,IJ,KB,MC,MQ,MV],[GP,IJ,KB,MB,MC,MQ,MV],[GP,IJ,KB,MC,MQ,MV,MZ],[D,GP,IJ,KB,MC,MQ,MV],[T,GP,IJ,KB,MC,MQ,MV],[GP,IJ,KB,MC,MP,MQ,MV],[E,GP,IJ,KB,MC,MQ,MV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l9 : LevelN true n46_T 9 n46_d9 :=
  levelStep_fast (nl := 158) (nx := n46_x8) (hintZip n46_h 3540 (hintWords 32 102 [0x3e3f9505417e547ca32fd1ff87ff0fc3f08c23094250a3e8fa3fffffe818fe8295080fedf423fff87fff865f9867f907e360583f87e8f9741febe5405080fff6,0x3eafffe8ffd1ffa3ea52bea57d5f57d5657d5f57d0a47fffffd1f47d1ffa3e84215fb7d5f57d5f54bf354ff257ecc532df523fa56be85210affedffffe3f8fe3,0x3f14001ffa11fffffffffff00228ffd00f83e0ffc1ffa00c031000200807c1ff83f1f83f19027f982514200806a3a0211f07fff07e2c6015ffa95ffabffffd48,0x7b1b07f18c001a07f18360f819f07d8c40180600080201f00fec603ec6024c9827f9018c07d0c6301fd318c07c6c07c6c07d80fffff0441107c0cfa3e8fffe8,0x5f633e2d6850fc3ff14e7384e708321f1220287e1ffc242fc2429fc5f8484c848481485a1485f8485f848539c3ecfb00c0301f033fbda19ffb18c6001f6219f,0x3fa46be8ffffffffff46b4847d1f47d1f4210847d1ffcbf2fcbf244b52fcbf29ce73848538484cfb3f214e138485a1685214c531485ad099f17ffffc85384e12,0x26499a44fb98463be441344d1104fbbe4fbbe4ffdccfb3ff47d1ffb19f47fffffd8cfa3ff423e8fa18cfa108423e8fce739ce739ce739ce739fe73fffffd2348,0x13fdb12cdfd287e93a7a13fffd3fffd3ffb8863108e713e637c8421086223e4413e827dcef914637d5f57d4422104fbbe873be637feefbbee2110e53be841246,0x3e812063408a5107ff0a028fa3e80a5294ed29ded29fbd297fd297ffefdfdfffa53fffd29fff7bfbfff7fd0e427ee77d29ffddb77dc873ddf77d084c9334cd32,0x182617e2420ba415054090540be2f886f1c47f188a2288a228be519502f87e1107e1184614150147cbffa03ffa03214c331483f1b02c1a028417480a1ef4091f,0x221b44280fe288fc2a17c4a7bd42ffc4540be51144517ca22a04a2a8a22a8aa2a8a8f95054154f7a848ffd0242108408a8288aa517e540be540a4598a6590be5,0x7ffffe388e23f8d8589625f963f2fc65ffff1ffc3ff87e1f87e36059f194250ffff0ffff0fe5ffcc339fff20ffe341741d150163031fc7f1ffffffc4638c4a5,0x3ea603ea9027f9824c0300a07c0c6300adfd4cffd9f6698c0301f6218c6000c6286a1a86a1b3e360d8067c6a1a860d814067c1f6200c0301f00000003e0f8140,0x2631144511445168a32fc5f0fc3214c339cc61184a1287f2907f29067217c720b0720a0b20e8b20ce61b7edf14e7390ac31fc452883ff87e1fc9129054cfa980,0x142f884210b5f133e25294a9ce735484a62be2fa84affd429ce7217d8cf8bff17d4affd5217d5214e42fca4264a4240a42d0a429cd5f97c489485314c43f8fe3,0x141307e308fe1284a1ffc9f97cd30ce7f3483f1b02c1fc3f47cba0ff5f2a03ff849ffdbe4b7cc6ffec31fec52fc3f52be1407f645be1548539895f62a429ce62,0x128fa92957d297ffefffdfffabeafa7ff52929fab6afabeafa1df4a13f7392973be94ffeedbbeefb9ee53be431883f8c8330fe521485317ff28cbfffc9f0ffea,0xa1285df4a7ee77d29ffdc31fdc52bc2a707ff4c9330cd320fc6c0b07f0a0ba0e8a80ffe1fb90143be1ffd334c9334c9294a52cdfd2c4ff6a4a55b4a7fafa13a,0x3ff27fe637ffffffff213fffa95ffffe491a6499a44ffd8467fe441344d1104ffd5ffa088ffc894a52348d4348fe549545495ff28cbf7ffeafa7e15052118461,0x3f140be8fa102f8be8fa10243de8123bd40908631084090842102409084210242108218c427fe4f98df210842189ff93e4fffff57d5f228c6ffd5f57fea213e4,0x3e8fa3fdeffe8fb19ffa108423e8ff45d131ec88bbd17de817de817c5d1744817fe84304c433ff43d02ffd0f40bf240a629cd0290b4843182fbdff177a2ffd8c,0x81018002000400404007f6301f6301214c131480c603e860be3603e36010060100603bfefd9f67d9deb3ff47fe8fffbfea3ffffffffffbdfffec67fffffd08,0x19fffffafff5f633ffffffafffffd7d8cffffffff5fd6bffd7fffffffafebfaf8be20300c07c02789e2108426218c0305f1bc621fc636001f18868181e04019f,0x1e290a629cc5a4098817e5217e5214e42fca4264a429cc5f7bfe29cc5f632224205217e5f948487bd029ce721218c4090817c48922521210847f5fd33ecfb3ff,0x10410842f904440b482485314c5217d0c131081210222944118c257d511108240beafa90223de4120c6409084204420902421084090a522629898f64453989e2,0x5f20888111292092917f7b8a044f90444a4824252813b6e408841390e4690490a6298a42f9182611024205f2205f220482204822044118447bc82318482205f,0x539cf42d08421098c131829098260a42fffff14e626318c9099264a4216b428fe3f14e739098c633e2649929085188a3f8fc82488894904948be82208810842,0x439cc63000621e860d83e09cc121000000340103e01fe5207e5204e429cc1f4485207f521481f1c81f1c81f07c080481314c4c6319214e739cd929099290a72,0x184fc744413444108a5114637d4c547e4fabeaf91442449bd923f31bff8b191413fb46fe4890918a95f98a620300c9ce730485a16c5210a62131800305f1ec72,0x1800319f67c6c0301f67c7f1a46c1a4630006f1fc680300c07c00481c06241f60000003e0783e0190c62309fdfd8c618cc6309234c933489ffec8421086247e4,0x1cc745d173ddf77d8c4c9334cd324fffb43f49d3d09fffe9fffe9fb90943be967d334c813049294a52c60180627ec6012067d9a6300c07d8867de9fa5ec4a58c,0x3e05007f61246982669018c07d0c2301fd308c07c6c07c6c07c0c0200c025294fd8c627fb6252c7a52ffa52ffc58cfbfe94ffe94ffec645fffbdc94b9df4a7ff,0x14c57c44208894905331a42f8be942642fb19f11082fa95f218c4fb18c030803019f213e4210c463080031841a86a198630006a19060d80806181f6000000080,0x27217cd2130d2120521685217cd217cd217cdf120d214c9214e669cc93908894904630a42fa589908822084210a4240b4290b44113e222524118c290be9fa642,0x9ccd3348464a4c231846124421085ad099f11929348469985f633e2d68464a4c2998d21398ef8b4e13beefce66]) (hintWords 512 56 [0x98d082412a08ec9c140a0e4720e988ba802e9f868342e0d0b8473e9ecf2773a9c8b81c0e070b85c0e0706a620e9c4dc24129b4d6682e0804267321188c1d31,0xd194341a070381c69070381c1aa6048241034d2c28650a042944ea4d228e4e2751872392713846391cd168943270eca6391c8381c4e270381c0e070e4720e,0x4dd68361b458381c0e0d8491610acd610884422150884abd590885072101c0eaa849095411852a61034d48d351348402010349a421500853c354e0d534d269,0x904add6d1188c4623b65aed569b430ece23118381c0e070381d660d86eca23b258c361bb126d3761b006c1c0e070381c1b0dd7ebd5dae06c375b0d86c361b,0xd8d06834bc84825780906c36debb8d0681209038361b070381c10095d82412ba848240e0906c3623ba5cee41b69dc4241207038360e070382010b8506df35,0x48850297e080482410085f42010082442814bbdc6ce9148d82b57c0838dc6e31184046e371dec24140a389c4e2080e472e211de872121c841c4e21c8e47239,0x1c9ae721b09053188b0d06b163b1d86c24100d86c343b1da2f14ac0962558ac1cab15823c405028acb0e1c721a48e19238548a442010c20402183c1607017f,0x9666d21b0dd38733b090683598cb86b2a1209658a98097e572993c90402191c808f1e12095e02572b4588361a0d50e758e9a86c7239c6dfc721b0d9ae9a39,0x9e4bb2a14d067c28120967b3a17a0868699c7d3e82412095ced41b0d86824120804a5c12cd84824120a05036391c8e468391ce68252f0904825961de047239,0xa2cf90a857b88c21a9d469c25a6d08683c1e082150a14d285024120d86c37a4d1e8b42fa7d04b2a3b0e07307821c848241bb5d8c3617ab05e9e171e05e893d,0x6cc0461011c58462391c8a4522d1c8821224284a601442ecf6410086c761afd76b5efac1188c21a2ce66b2f8dc58783d840807b57aabcdd2d964add5ea010,0x45d1834121a4a46810dbed824341a4a068340d848201b0d49f6bb4458341a34080341ba41a0d3300d06c5821231a0d046230683446100848c4723118d0680d,0xa0502412e0848241211f006812dfef82814090d37a1b1a52024120904820100d0537814085b6ca1bdd840341b0dd1c3612dd08c29b9dc22c361a0d868361b,0x36663c354a95400872f95c94584365c8e3e1517c625d44973f092150b66080438a230a7138612090d0681009048361a28068356e0d86e921a0804b8412])) n46_cfg n46_l8 n46_len8 rfl (by decide +kernel)
def n46_x9 := toC16 n46_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len9 : 34 = n46_d9.length := by decide +kernel
def n46_d10 := [[GP,IJ,KB,MC,MQ,MV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l10 : LevelN true n46_T 10 n46_d10 :=
  levelStep_fast (nl := 34) (nx := n46_x9) (hintWords 512 56 [0xa481c0f4811d1c47461181c0f45a208e8623a1506813f9f4f6780703cec28149d4e6702311cdc1d36074d41d340381e6732074c41d300708c1c23074bc1d2e,0x3d3c0f4ea6d32974a]) n46_cfg n46_l9 n46_len9 rfl (by decide +kernel)
def n46_x10 := toC16 n46_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len10 : 1 = n46_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 11 :=
  lowSearch n46_B n46_l10 (by decide +kernel)

def raw : Nat := 8416232570146680832
def wit : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [5, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [5, 1]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [3, 0]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [14, 12]⟩, ⟨.and, [13, 1]⟩, ⟨.not, [16]⟩, ⟨.and, [17, 15]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n46_T) (V := 13) (p0 := 17) (p1 := 49) (p2 := 51) (p3 := 59)
    (by decide +kernel) (by decide +kernel) n46_B n46_L h hlt
end PEqualNP.Outside.V_meta_127854__k13
theorem PEqualNP.Outside.V_meta_127854__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8416232570146680832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8416232570146680832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127854__k13.upper, PEqualNP.Outside.V_meta_127854__k13.lower⟩
