import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127804__k13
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

def A : Nat := 0xa0a0a0a0a0a
def B : Nat := 0xaaa0aaa0aaa
def C : Nat := 0x303030303030
def D : Nat := 0x330033003300
def E : Nat := 0x3f003f003f00
def F : Nat := 0xaaaaaaaaaaaa
def G : Nat := 0xcccccccccccc
def H : Nat := 0xf0f0f0f0f0f0
def I : Nat := 0xf300f300f300
def J : Nat := 0xfcfcfcfcfcfc
def K : Nat := 0xff000000ff00
def L : Nat := 0xff00ff00ff00
def M : Nat := 0xffff00000000
def N : Nat := 0xaa00aa00aa00aa
def O : Nat := 0xcc00cc00cc00cc
def P : Nat := 0xf000f000f000f0
def Q : Nat := 0xfa00fa00fa00fa
def R : Nat := 0xff000000ff0000
def S : Nat := 0xff00c000c000c0
def T : Nat := 0xff00ff00000000
def U : Nat := 0xff0ccc0ccc0ccc
def V : Nat := 0xff30f030f030f0
def X : Nat := 0x300030003000300
def Y : Nat := 0x504050405040504
def Z : Nat := 0xa080a080a080a08
def AA : Nat := 0xa0a0a0a0a0a0a0a
def AB : Nat := 0xa0a0a0aaaaaaaaa
def AC : Nat := 0xa0aaaaa0a0aaaaa
def AD : Nat := 0xaaa0aaa0aaa0aaa
def AE : Nat := 0xc0c0c0c0c0c0c0c
def AF : Nat := 0xcff0c0c0cff0c0c
def AG : Nat := 0xcff0cff0c0c0c0c
def AH : Nat := 0xf000f000f000f00
def AI : Nat := 0xf000f00ff00ff00
def AJ : Nat := 0xf003f003f003f00
def AK : Nat := 0xf00ff000f00ff00
def AL : Nat := 0xf0c0f0c0f0c0f0c
def AM : Nat := 0xf0f00000f0f0000
def AN : Nat := 0xf0f0a0a0a0a0a0a
def AO : Nat := 0xf0f0c0c0c0c0c0c
def AP : Nat := 0xf0f0f0f00000000
def AQ : Nat := 0xfff0ccc0ccc0ccc
def AR : Nat := 0x2200220022002200
def AS : Nat := 0x2222222222222222
def AT : Nat := 0x2a0a2a0a2a0a2a0a
def AU : Nat := 0x2a2a2a2a2a2a2a2a
def AV : Nat := 0x3000300030003000
def AW : Nat := 0x3000300033003300
def AX : Nat := 0x3030303030303030
def AY : Nat := 0x3232323232323232
def AZ : Nat := 0x3300000033000000
def BA : Nat := 0x3300330000000000
def BB : Nat := 0x3300330033003300
def BC : Nat := 0x33003300ff00ff00
def BD : Nat := 0x33003f003f003f00
def BE : Nat := 0x3300f300f300f300
def BF : Nat := 0x3300f3f0f3f0f3f0
def BG : Nat := 0x3300ff003300ff00
def BH : Nat := 0x3330333033303330
def BI : Nat := 0x3333000033330000
def BJ : Nat := 0x3333303030303030
def BK : Nat := 0x3333330033003300
def BL : Nat := 0x3333333300000000
def BM : Nat := 0x3f0000003f000000
def BN : Nat := 0x3f003f0000000000
def BO : Nat := 0x3f003f003f003f00
def BP : Nat := 0x3f0f3f0f33003300
def BQ : Nat := 0x3f3f00003f3f0000
def BR : Nat := 0x3f3f3f003f003f00
def BS : Nat := 0x3f3f3f3f00000000
def BT : Nat := 0x4444444444444444
def BU : Nat := 0x5050505050505050
def BV : Nat := 0x5500550055005500
def BW : Nat := 0x5544554455445544
def BX : Nat := 0x5555000055550000
def BY : Nat := 0x5555555500000000
def BZ : Nat := 0x5f005f005f005f00
def CA : Nat := 0x7700770077007700
def CB : Nat := 0x8888888888888888
def CC : Nat := 0x88888888aaaaaaaa
def CD : Nat := 0x88aa88aa88aa88aa
def CE : Nat := 0x88aa88aaaaaaaaaa
def CF : Nat := 0x8a8a8a8a8a8a8a8a
def CG : Nat := 0x8aaa8aaa8aaa8aaa
def CH : Nat := 0xa0a0a0a0a0a0a0a0
def CI : Nat := 0xa2a2a2a2a2a2a2a2
def CJ : Nat := 0xaa00aa00aa00aa00
def CK : Nat := 0xaa0aaa0aaa0aaa0a
def CL : Nat := 0xaa88aa88aa88aa88
def CM : Nat := 0xaaaa0000aaaa0000
def CN : Nat := 0xaaaa00aaaaaa00aa
def CO : Nat := 0xaaaa0a0a0a0a0a0a
def CP : Nat := 0xaaaaaaaa00000000
def CQ : Nat := 0xaaaaaaaaaaaaaaaa
def CR : Nat := 0xaafaaafaaafaaafa
def CS : Nat := 0xaf00af00af00af00
def CT : Nat := 0xb0b0b0b0b0b0b0b0
def CU : Nat := 0xbabababababababa
def CV : Nat := 0xbb00bb00bb00bb00
def CW : Nat := 0xbbbbbbbbaaaaaaaa
def CX : Nat := 0xc0c0c0c0c0c0c0c0
def CY : Nat := 0xc0f0c0f0c0f0c0f0
def CZ : Nat := 0xc0ffc0c0c0ffc0c0
def DA : Nat := 0xc0ffc0ffc0c0c0c0
def DB : Nat := 0xc3f0c3f0c3f0c3f0
def DC : Nat := 0xc8c8c8c8c8c8c8c8
def DD : Nat := 0xc8c8c8c8fafafafa
def DE : Nat := 0xcc00cc00cc00cc00
def DF : Nat := 0xcc00cc00ff00ff00
def DG : Nat := 0xcc00ff00cc00ff00
def DH : Nat := 0xcccc0000cccc0000
def DI : Nat := 0xcccc0c0c0c0c0c0c
def DJ : Nat := 0xccccc0c0c0c0c0c0
def DK : Nat := 0xcccccccc00000000
def DL : Nat := 0xcccccccccccccccc
def DM : Nat := 0xccccfcfcfcfcfcfc
def DN : Nat := 0xcceecceecceeccee
def DO : Nat := 0xccfcccfcccfcccfc
def DP : Nat := 0xccff0000ccff0000
def DQ : Nat := 0xccffc0f0c0f0c0f0
def DR : Nat := 0xccffccccccffcccc
def DS : Nat := 0xccffccff00000000
def DT : Nat := 0xccffccffcccccccc
def DU : Nat := 0xcf00cf00cf00cf00
def DV : Nat := 0xcfcccfcccfcccfcc
def DW : Nat := 0xcfcccfccffccffcc
def DX : Nat := 0xcfcfcccccfcfcccc
def DY : Nat := 0xcfcfcfcfcccccccc
def DZ : Nat := 0xdcdcdcdcdcdcdcdc
def EA : Nat := 0xdfccdfccdfccdfcc
def EB : Nat := 0xe0e0e0e0e0e0e0e0
def EC : Nat := 0xeaeaeaeaeaeaeaea
def ED : Nat := 0xecececececececec
def EE : Nat := 0xee00ee00ee00ee00
def EF : Nat := 0xeeaaeeaaeeaaeeaa
def EG : Nat := 0xeecceecceecceecc
def EH : Nat := 0xeeeeeeeeeeeeeeee
def EI : Nat := 0xf000f000f000f000
def EJ : Nat := 0xf000f000ff00ff00
def EK : Nat := 0xf000f300f300f300
def EL : Nat := 0xf000ff00f000ff00
def EM : Nat := 0xf030f030f030f030
def EN : Nat := 0xf050f050f050f050
def EO : Nat := 0xf0c0f0c0f0c0f0c0
def EP : Nat := 0xf0c0f0c0ffccffcc
def EQ : Nat := 0xf0f00000f0f00000
def ER : Nat := 0xf0f0303030303030
def ES : Nat := 0xf0f0c0c0c0c0c0c0
def ET : Nat := 0xf0f0f0f000000000
def EU : Nat := 0xf0f0f0f0f0f0f0f0
def EV : Nat := 0xf0f0fcfcfcfcfcfc
def EW : Nat := 0xf0faf0faf0faf0fa
def EX : Nat := 0xf0fcf0fcf0fcf0fc
def EY : Nat := 0xf0ffc0ccc0ccc0cc
def EZ : Nat := 0xf0fff0f0f0fff0f0
def FA : Nat := 0xf0fff0fff0f0f0f0
def FB : Nat := 0xf2f2f2f2f2f2f2f2
def FC : Nat := 0xf300f000f300f000
def FD : Nat := 0xf300f300f000f000
def FE : Nat := 0xf300f300f300f300
def FF : Nat := 0xf3f0f3f0f3f0f3f0
def FG : Nat := 0xf3f30000f3f30000
def FH : Nat := 0xf3f3f0f0f3f3f0f0
def FI : Nat := 0xf3f3f300f300f300
def FJ : Nat := 0xf3f3f3f3f0f0f0f0
def FK : Nat := 0xf8f8f8f8f8f8f8f8
def FL : Nat := 0xf8f8f8f8fafafafa
def FM : Nat := 0xfa00fa00fa00fa00
def FN : Nat := 0xfaaafaaafaaafaaa
def FO : Nat := 0xfac8fac8fac8fac8
def FP : Nat := 0xfaf0faf0faf0faf0
def FQ : Nat := 0xfaf8faf8faf8faf8
def FR : Nat := 0xfafaaaaafafaaaaa
def FS : Nat := 0xfafafafaaaaaaaaa
def FT : Nat := 0xfafafafafafafafa
def FU : Nat := 0xfc00fc00fc00fc00
def FV : Nat := 0xfcccfcccfcccfccc
def FW : Nat := 0xfcccfcccffccffcc
def FX : Nat := 0xfcf0fcf0fcf0fcf0
def FY : Nat := 0xfcfcccccfcfccccc
def FZ : Nat := 0xfcfcf0f0fcfcf0f0
def GA : Nat := 0xfcfcfcfccccccccc
def GB : Nat := 0xfcfcfcfcf0f0f0f0
def GC : Nat := 0xfcfcfcfcfcfcfcfc
def GD : Nat := 0xfcff0000fcff0000
def GE : Nat := 0xff000000ff000000
def GF : Nat := 0xff000c000c000c00
def GG : Nat := 0xff000f000f000f00
def GH : Nat := 0xff00330033003300
def GI : Nat := 0xff00c000c000c000
def GJ : Nat := 0xff00cc00cc00cc00
def GK : Nat := 0xff00cf00cf00cf00
def GM : Nat := 0xff00f000f000f000
def GN : Nat := 0xff00fc00fc00fc00
def GO : Nat := 0xff00ff0000000000
def GP : Nat := 0xff00ff00ff00ff00
def GQ : Nat := 0xff0c0c0cff0c0c0c
def GR : Nat := 0xffaaffaaffaaffaa
def GS : Nat := 0xffc0c0c0ffc0c0c0
def GT : Nat := 0xffccccccffcccccc
def GU : Nat := 0xffccffcccccccccc
def GV : Nat := 0xffccffccffccffcc
def GW : Nat := 0xfff0f0f0fff0f0f0
def GX : Nat := 0xfff0fff0f0f0f0f0
def GY : Nat := 0xfff0fff0fff0fff0
def GZ : Nat := 0xffff000000000000
def HA : Nat := 0xffff0000ffff0000
def HB : Nat := 0xffff0a0a0a0a0a0a
def HC : Nat := 0xffff0c0c0c0c0c0c
def HD : Nat := 0xffff0f000f000f00
def HE : Nat := 0xffff303030303030
def HF : Nat := 0xffff330033003300
def HG : Nat := 0xffff3f003f003f00
def HH : Nat := 0xffffaaaaaaaaaaaa
def HI : Nat := 0xffffc0c0c0c0c0c0
def HJ : Nat := 0xffffc0f0c0f0c0f0
def HK : Nat := 0xffffcc00cc00cc00
def HL : Nat := 0xffffcccccccccccc
def HM : Nat := 0xffffcf00cf00cf00
def HN : Nat := 0xffffcfc0cfc0cfc0
def HO : Nat := 0xfffff000f000f000
def HP : Nat := 0xfffff0f0f0f0f0f0
def HQ : Nat := 0xfffff0f0fffff0f0
def HR : Nat := 0xfffff300f300f300
def HS : Nat := 0xfffffc00fc00fc00
def HT : Nat := 0xfffffcfcfcfcfcfc
def HU : Nat := 0xffffff00ff00ff00
def HV : Nat := 0xffffff00ffffff00
def HW : Nat := 0xffffffc0ffc0ffc0
def HX : Nat := 0xffffffff00000000
def n0_T : Nat := 0x1e1e1e1e1e1e1e1e
def n0_R : List Nat := [0,1,2]
def n0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t :=
  mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [2,4,8,16]
def n0_QM : List Nat := [1,32,64,0x80]
def n0_C16 := toC16 n0_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 0 15 4 4 16 0x1111 0xffff n0_PM n0_QM n0_C16 [] := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_h : List Nat := []
def n0_d1 := [[EH,EU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l1 : LevelN true n0_T 1 n0_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n0_cfg (LevelN_nil true n0_T 0) rfl rfl (by decide +kernel)
def n0_x1 := toC16 n0_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len1 : 1 = n0_d1.length := by decide +kernel
def n0_d2 := [[CQ,EH,EU],[EH,EU],[AS,DL,EU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2 : LevelN true n0_T 2 n0_d2 :=
  levelStep_fast (nl := 1) (nx := n0_x1) (hintWords 2 512 [0]) n0_cfg n0_l1 n0_len1 rfl (by decide +kernel)
def n0_x2 := toC16 n0_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len2 : 3 = n0_d2.length := by decide +kernel
def n0_d3 := [[CQ,DL,EU]]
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
def n1_T : Nat := 0x6a6a6a6a6a6a6a6a
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := []
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by simp [n1_Z]
def n1_C : List (Nat × List (Nat × Nat × Nat)) := []
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t :=
  mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [2,8,32,64]
def n1_QM : List Nat := [1,4,16,0x80]
def n1_C16 := toC16 n1_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 0 0 15 4 4 16 0x1111 0xffff n1_PM n1_QM n1_C16 [] := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_h : List Nat := []
def n1_d1 := [[CQ,CX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l1 : LevelN true n1_T 1 n1_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n1_cfg (LevelN_nil true n1_T 0) rfl rfl (by decide +kernel)
def n1_x1 := toC16 n1_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len1 : 1 = n1_d1.length := by decide +kernel
def n1_d2 := [[CQ,CX,DL],[CQ,CX],[AE,CQ,DL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l2 : LevelN true n1_T 2 n1_d2 :=
  levelStep_fast (nl := 1) (nx := n1_x1) (hintWords 2 512 [0]) n1_cfg n1_l1 n1_len1 rfl (by decide +kernel)
def n1_x2 := toC16 n1_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len2 : 3 = n1_d2.length := by decide +kernel
def n1_d3 := [[CQ,DL,EU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l3 : LevelN true n1_T 3 n1_d3 :=
  levelStep_fast (nl := 3) (nx := n1_x2) (hintWords 8 170 [0x5458]) n1_cfg n1_l2 n1_len2 rfl (by decide +kernel)
def n1_x3 := toC16 n1_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len3 : 1 = n1_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 4 :=
  lowSearch n1_B n1_l3 (by decide +kernel)
def n2_T : Nat := 0x7f807f807f807f8
def n2_R : List Nat := [0,1,2,3]
def n2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_s0 : SliceProp true n2_R n2_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n2_B n0_B n0_L (by decide +kernel)
def n2_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by
  simp only [n2_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n2_s0
def n2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[],[3,4,5,6,7,8,9,10],[0,1,2,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t :=
  mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x400]
def n2_QM : List Nat := [1,2,4,0x800,0x1000,0x2000,0x4000,0x8000]
def n2_C16 := toC16 n2_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 3 3 255 8 8 256 0x101010101010101 0xffffffffffffffff n2_PM n2_QM n2_C16 [] := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_h : List Nat := [0,1,2]
def n2_d4 := [[CQ,DL,EU,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l4 : LevelN true n2_T 4 n2_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x24000]) n2_cfg (LevelN_nil true n2_T 3) rfl rfl (by decide +kernel)
def n2_x4 := toC16 n2_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len4 : 1 = n2_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 5 :=
  lowSearch n2_B n2_l4 (by decide +kernel)
def n3_T : Nat := 0x2828282828282828
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := []
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by simp [n3_Z]
def n3_C : List (Nat × List (Nat × Nat × Nat)) := []
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t :=
  mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [8,32]
def n3_QM : List Nat := [1,2,4,16,64,0x80]
def n3_C16 := toC16 n3_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 0 0 63 2 6 64 65 0xfff n3_PM n3_QM n3_C16 [] := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_h : List Nat := []
def n3_d1 := [[CB,CH],[AA,AS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l1 : LevelN true n3_T 1 n3_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n3_cfg (LevelN_nil true n3_T 0) rfl rfl (by decide +kernel)
def n3_x1 := toC16 n3_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len1 : 2 = n3_d1.length := by decide +kernel
def n3_d2 := [[CB,CQ,EU],[AA,CQ,DL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l2 : LevelN true n3_T 2 n3_d2 :=
  levelStep_fast (nl := 2) (nx := n3_x1) (hintWords 2 512 [2]) n3_cfg n3_l1 n3_len1 rfl (by decide +kernel)
def n3_x2 := toC16 n3_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len2 : 2 = n3_d2.length := by decide +kernel
def n3_d3 := [[CQ,DL,EU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3 : LevelN true n3_T 3 n3_d3 :=
  levelStep_fast (nl := 2) (nx := n3_x2) (hintWords 4 256 [0x6c]) n3_cfg n3_l2 n3_len2 rfl (by decide +kernel)
def n3_x3 := toC16 n3_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len3 : 1 = n3_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 4 :=
  lowSearch n3_B n3_l3 (by decide +kernel)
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
def n4_d1 := [[DL,EB],[DZ,EU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l1 : LevelN true n4_T 1 n4_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n4_cfg (LevelN_nil true n4_T 0) rfl rfl (by decide +kernel)
def n4_x1 := toC16 n4_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len1 : 2 = n4_d1.length := by decide +kernel
def n4_d2 := [[DL,EH,EU],[AS,DL,EU],[CH,DL,EU],[BU,DL,EU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l2 : LevelN true n4_T 2 n4_d2 :=
  levelStep_fast (nl := 2) (nx := n4_x1) (hintWords 2 512 [2]) n4_cfg n4_l1 n4_len1 rfl (by decide +kernel)
def n4_x2 := toC16 n4_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len2 : 4 = n4_d2.length := by decide +kernel
def n4_d3 := [[CQ,DL,EU]]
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
def n5_T : Nat := 0x2ec02ec02ec02ec
def n5_R : List Nat := [0,1,2,3]
def n5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_s0 : SliceProp true n5_R n5_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n5_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_s1 : SliceProp true n5_R n5_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n5_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_s2 : SliceProp true n5_R n5_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n5_B n4_B n4_L (by decide +kernel)
def n5_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false)]
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by
  simp only [n5_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n5_s0
  · exact n5_s1
  · exact n5_s2
def n5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[],[2,3,5,6,7,9],[0,1,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t :=
  mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [4,8,32,64,0x80,0x200]
def n5_QM : List Nat := [1,2,16,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n5_C16 := toC16 n5_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 3 3 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n5_PM n5_QM n5_C16 [] := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_h : List Nat := [0,2,1]
def n5_d5 := [[CQ,DL,EU,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l5 : LevelN true n5_T 5 n5_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xaa55a9a00000100]) n5_cfg (LevelN_nil true n5_T 4) rfl rfl (by decide +kernel)
def n5_x5 := toC16 n5_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len5 : 1 = n5_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 6 :=
  lowSearch n5_B n5_l5 (by decide +kernel)
def n6_T : Nat := 0x2ac02ac02ac02ac0
def n6_R : List Nat := [0,1,2,3]
def n6_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_s0 : SliceProp true n6_R n6_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n6_B n4_B n4_L (by decide +kernel)
def n6_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by
  simp only [n6_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n6_s0
def n6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[],[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [64,0x80,0x200,0x800,0x2000]
def n6_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def n6_C16 := toC16 n6_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n6_PM n6_QM n6_C16 [] := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_h : List Nat := [0,1,2]
def n6_d4 := [[CQ,DL,EU,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l4 : LevelN true n6_T 4 n6_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [9]) n6_cfg (LevelN_nil true n6_T 3) rfl rfl (by decide +kernel)
def n6_x4 := toC16 n6_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len4 : 1 = n6_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 5 :=
  lowSearch n6_B n6_l4 (by decide +kernel)
def n7_T : Nat := 0x2aeac0002aeac0
def n7_R : List Nat := [0,1,2,3,4]
def n7_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s0 : SliceProp true n7_R n7_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n7_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s1 : SliceProp true n7_R n7_T (0xff00ff,5,[0,1,2,4],false) :=
  mkSlice (w := 0) n7_B n6_B n6_L (by decide +kernel)
def n7_Z : List SliceD := [(0xcccccccc,6,[0,2,3,4],false),(0xff00ff,5,[0,1,2,4],false)]
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by
  simp only [n7_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n7_s0
  · exact n7_s1
def n7_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(2,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)])]
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[],[6,7,9,11,13,14,15,17,19,21],[0,1,2,3,4,5,8,10,12,16,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [64,0x80,0x200,0x800,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000]
def n7_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x10000,0x40000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n7_C16 := toC16 n7_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 15 15 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n7_PM n7_QM n7_C16 [] := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_h : List Nat := [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14]
def n7_d6 := [[CQ,DL,EU,GP,HA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l6 : LevelN true n7_T 6 n7_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0xedcb000011110000111111111a98706000054321111]) n7_cfg (LevelN_nil true n7_T 5) rfl rfl (by decide +kernel)
def n7_x6 := toC16 n7_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len6 : 1 = n7_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 7 :=
  lowSearch n7_B n7_l6 (by decide +kernel)
def n8_T : Nat := 0x2cf02cf02cf02cf0
def n8_R : List Nat := [0,1,2,3]
def n8_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s0 : SliceProp true n8_R n8_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n8_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s1 : SliceProp true n8_R n8_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n8_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s2 : SliceProp true n8_R n8_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n8_B n4_B n4_L (by decide +kernel)
def n8_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by
  simp only [n8_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n8_s0
  · exact n8_s1
  · exact n8_s2
def n8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(1,0,1)]),(0,[(1,0,1),(0,2,3)]),(0,[(2,0,1)])]
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[[]],[4,5,6,7,10,11,13],[0,1,2,3,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [16,32,64,0x80,0x400,0x800,0x2000]
def n8_QM : List Nat := [1,2,4,8,0x100,0x200,0x1000,0x4000,0x8000]
def n8_C16 := toC16 n8_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n8_PM n8_QM n8_C16 [] := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_h : List Nat := [0,2,1,4,3,5]
def n8_d3 := [[CQ,DL,EU,FU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3 : LevelN true n8_T 3 n8_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n8_cfg (LevelN_nil true n8_T 2) rfl rfl (by decide +kernel)
def n8_x3 := toC16 n8_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len3 : 1 = n8_d3.length := by decide +kernel
def n8_d4 := [[CQ,CX,DL,EU,GP],[CQ,DL,EU,GC,GP],[AE,CQ,DL,EU,GP],[AX,CQ,DL,EU,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l4 : LevelN true n8_T 4 n8_d4 :=
  levelStep_fast (nl := 1) (nx := n8_x3) (hintWords 8 170 [0x2282b10c1]) n8_cfg n8_l3 n8_len3 rfl (by decide +kernel)
def n8_x4 := toC16 n8_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len4 : 4 = n8_d4.length := by decide +kernel
def n8_d5 := [[CQ,DL,EU,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l5 : LevelN true n8_T 5 n8_d5 :=
  levelStep_fast (nl := 4) (nx := n8_x4) (hintWords 16 128 [0x22222222229876200000100000000100]) n8_cfg n8_l4 n8_len4 rfl (by decide +kernel)
def n8_x5 := toC16 n8_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len5 : 1 = n8_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 6 :=
  lowSearch n8_B n8_l5 (by decide +kernel)
def n9_T : Nat := 0x3e3e3e3e3e3e3e3e
def n9_R : List Nat := [0,1,2]
def n9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := []
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by simp [n9_Z]
def n9_C : List (Nat × List (Nat × Nat × Nat)) := []
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [2,4,8,16,32]
def n9_QM : List Nat := [1,64,0x80]
def n9_C16 := toC16 n9_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 0 0 7 5 3 8 0x1249 0x7fff n9_PM n9_QM n9_C16 [] := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_h : List Nat := []
def n9_d1 := [[DL,FB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l1 : LevelN true n9_T 1 n9_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n9_cfg (LevelN_nil true n9_T 0) rfl rfl (by decide +kernel)
def n9_x1 := toC16 n9_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len1 : 1 = n9_d1.length := by decide +kernel
def n9_d2 := [[DL,EH,EU],[AA,DL,EU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l2 : LevelN true n9_T 2 n9_d2 :=
  levelStep_fast (nl := 1) (nx := n9_x1) (hintWords 2 512 [1]) n9_cfg n9_l1 n9_len1 rfl (by decide +kernel)
def n9_x2 := toC16 n9_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len2 : 2 = n9_d2.length := by decide +kernel
def n9_d3 := [[CQ,DL,EU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3 : LevelN true n9_T 3 n9_d3 :=
  levelStep_fast (nl := 2) (nx := n9_x2) (hintWords 4 256 [0x6c]) n9_cfg n9_l2 n9_len2 rfl (by decide +kernel)
def n9_x3 := toC16 n9_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len3 : 1 = n9_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 4 :=
  lowSearch n9_B n9_l3 (by decide +kernel)
def n10_T : Nat := 0x2e2e2e2e2e2e2e2e
def n10_R : List Nat := [0,1,2]
def n10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := []
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by simp [n10_Z]
def n10_C : List (Nat × List (Nat × Nat × Nat)) := []
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [2,4,8,32]
def n10_QM : List Nat := [1,16,64,0x80]
def n10_C16 := toC16 n10_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 0 0 15 4 4 16 0x1111 0xffff n10_PM n10_QM n10_C16 [] := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_h : List Nat := []
def n10_d2 := [[CQ,DL,EU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l2 : LevelN true n10_T 2 n10_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n10_cfg (LevelN_nil true n10_T 1) rfl rfl (by decide +kernel)
def n10_x2 := toC16 n10_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len2 : 1 = n10_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 3 :=
  lowSearch n10_B n10_l2 (by decide +kernel)
def n11_T : Nat := 0x2efa2efa2efa2efa
def n11_R : List Nat := [0,1,2,3]
def n11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s0 : SliceProp true n11_R n11_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n11_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s1 : SliceProp true n11_R n11_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n11_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s2 : SliceProp true n11_R n11_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n11_B n10_B n10_L (by decide +kernel)
def n11_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xcccc,4,[0,2,3],false),(0xff00,3,[0,1,2],false)]
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by
  simp only [n11_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n11_s0
  · exact n11_s1
  · exact n11_s2
def n11_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(0,[(0,0,2)])]
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13],[0,2,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t :=
  mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800,0x2000]
def n11_QM : List Nat := [1,4,0x100,0x1000,0x4000,0x8000]
def n11_C16 := toC16 n11_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 4 4 63 10 6 64 0x41041041041041 0xfffffffffffffff n11_PM n11_QM n11_C16 [] := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_h : List Nat := [1,0,2,3]
def n11_d3 := [[DE,EF,EU,GP],[CQ,DE,EI,EU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l3 : LevelN true n11_T 3 n11_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n11_cfg (LevelN_nil true n11_T 2) rfl rfl (by decide +kernel)
def n11_x3 := toC16 n11_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len3 : 2 = n11_d3.length := by decide +kernel
def n11_d4 := [[CQ,DE,EU,GP],[CQ,DL,EI,EU,GP],[AH,CQ,DL,EU,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l4 : LevelN true n11_T 4 n11_d4 :=
  levelStep_fast (nl := 2) (nx := n11_x3) (hintWords 8 170 [0x514161c]) n11_cfg n11_l3 n11_len3 rfl (by decide +kernel)
def n11_x4 := toC16 n11_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len4 : 3 = n11_d4.length := by decide +kernel
def n11_d5 := [[CQ,DL,EU,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l5 : LevelN true n11_T 5 n11_d5 :=
  levelStep_fast (nl := 3) (nx := n11_x4) (hintWords 8 170 [0x30149021249402492249]) n11_cfg n11_l4 n11_len4 rfl (by decide +kernel)
def n11_x5 := toC16 n11_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len5 : 1 = n11_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 6 :=
  lowSearch n11_B n11_l5 (by decide +kernel)
def n12_T : Nat := 0x6e6e6e6e6e6e6e6e
def n12_R : List Nat := [0,1,2]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := []
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by simp [n12_Z]
def n12_C : List (Nat × List (Nat × Nat × Nat)) := []
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,4,8,32,64]
def n12_QM : List Nat := [1,16,0x80]
def n12_C16 := toC16 n12_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 0 0 7 5 3 8 0x1249 0x7fff n12_PM n12_QM n12_C16 [] := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_h : List Nat := []
def n12_d1 := [[CI,DL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l1 : LevelN true n12_T 1 n12_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n12_cfg (LevelN_nil true n12_T 0) rfl rfl (by decide +kernel)
def n12_x1 := toC16 n12_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len1 : 1 = n12_d1.length := by decide +kernel
def n12_d2 := [[CH,CQ,DL],[AA,CQ,DL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l2 : LevelN true n12_T 2 n12_d2 :=
  levelStep_fast (nl := 1) (nx := n12_x1) (hintWords 2 512 [1]) n12_cfg n12_l1 n12_len1 rfl (by decide +kernel)
def n12_x2 := toC16 n12_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len2 : 2 = n12_d2.length := by decide +kernel
def n12_d3 := [[CQ,DL,EU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3 : LevelN true n12_T 3 n12_d3 :=
  levelStep_fast (nl := 2) (nx := n12_x2) (hintWords 4 256 [0xe4]) n12_cfg n12_l2 n12_len2 rfl (by decide +kernel)
def n12_x3 := toC16 n12_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len3 : 1 = n12_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 4 :=
  lowSearch n12_B n12_l3 (by decide +kernel)
def n13_T : Nat := 0x9898989898989898
def n13_R : List Nat := [0,1,2]
def n13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := []
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by simp [n13_Z]
def n13_C : List (Nat × List (Nat × Nat × Nat)) := []
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [8,16,0x80]
def n13_QM : List Nat := [1,2,4,32,64]
def n13_C16 := toC16 n13_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 0 0 31 3 5 32 0x421 0x7fff n13_PM n13_QM n13_C16 [] := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_h : List Nat := []
def n13_d1 := [[AY,CQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l1 : LevelN true n13_T 1 n13_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n13_cfg (LevelN_nil true n13_T 0) rfl rfl (by decide +kernel)
def n13_x1 := toC16 n13_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len1 : 1 = n13_d1.length := by decide +kernel
def n13_d2 := [[CQ,DL,FT],[AX,CQ,DL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l2 : LevelN true n13_T 2 n13_d2 :=
  levelStep_fast (nl := 1) (nx := n13_x1) (hintWords 2 512 [0]) n13_cfg n13_l1 n13_len1 rfl (by decide +kernel)
def n13_x2 := toC16 n13_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len2 : 2 = n13_d2.length := by decide +kernel
def n13_d3 := [[CQ,DL,EU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l3 : LevelN true n13_T 3 n13_d3 :=
  levelStep_fast (nl := 2) (nx := n13_x2) (hintWords 4 256 [0x6c]) n13_cfg n13_l2 n13_len2 rfl (by decide +kernel)
def n13_x3 := toC16 n13_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len3 : 1 = n13_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 4 :=
  lowSearch n13_B n13_l3 (by decide +kernel)
def n14_T : Nat := 0x3cdc3cdc3cdc3cdc
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s0 : SliceProp true n14_R n14_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n14_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s1 : SliceProp true n14_R n14_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n14_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s2 : SliceProp true n14_R n14_T (0xf0f0,4,[1,3,0],true) :=
  mkSlice (w := 4) n14_B n13_B n13_L (by decide +kernel)
def n14_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xf0f0,4,[1,3,0],true)]
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by
  simp only [n14_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n14_s0
  · exact n14_s1
  · exact n14_s2
def n14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,0,2)]),(0,[(2,0,2),(2,1,3)]),(0,[(2,0,2)])]
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[]],[2,3,4,6,7,10,11,12,13],[0,1,5,8,9,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [4,8,16,64,0x80,0x400,0x800,0x1000,0x2000]
def n14_QM : List Nat := [1,2,32,0x100,0x200,0x4000,0x8000]
def n14_C16 := toC16 n14_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 6 6 127 9 7 128 0x102040810204081 0x7fffffffffffffff n14_PM n14_QM n14_C16 [] := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_h : List Nat := [0,2,1,4,3,5]
def n14_d3 := [[CQ,DL,EM,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l3 : LevelN true n14_T 3 n14_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n14_cfg (LevelN_nil true n14_T 2) rfl rfl (by decide +kernel)
def n14_x3 := toC16 n14_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len3 : 1 = n14_d3.length := by decide +kernel
def n14_d4 := [[CQ,DE,DL,EU,GP],[CQ,DL,EU,GP,GV],[O,CQ,DL,EU,GP],[BB,CQ,DL,EU,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l4 : LevelN true n14_T 4 n14_d4 :=
  levelStep_fast (nl := 1) (nx := n14_x3) (hintWords 8 170 [0x6e4082c1]) n14_cfg n14_l3 n14_len3 rfl (by decide +kernel)
def n14_x4 := toC16 n14_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len4 : 4 = n14_d4.length := by decide +kernel
def n14_d5 := [[CQ,DL,EU,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l5 : LevelN true n14_T 5 n14_d5 :=
  levelStep_fast (nl := 4) (nx := n14_x4) (hintWords 16 128 [0x22222298762222000100200000000100]) n14_cfg n14_l4 n14_len4 rfl (by decide +kernel)
def n14_x5 := toC16 n14_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len5 : 1 = n14_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 6 :=
  lowSearch n14_B n14_l5 (by decide +kernel)
def n15_T : Nat := 0x7fa07fa07fa07fa
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s0 : SliceProp true n15_R n15_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n15_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s1 : SliceProp true n15_R n15_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n15_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s2 : SliceProp true n15_R n15_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n15_B n12_B n12_L (by decide +kernel)
def n15_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,3,1],false)]
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n15_s0
  · exact n15_s1
  · exact n15_s2
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(0,[(1,0,2)]),(0,[(2,0,2),(1,1,3)]),(0,[(2,0,2)])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [2,8,16,32,64,0x80,0x100,0x200,0x400]
def n15_QM : List Nat := [1,4,0x800,0x1000,0x2000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 6 6 127 9 7 128 0x102040810204081 0x7fffffffffffffff n15_PM n15_QM n15_C16 [] := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_h : List Nat := [0,1,2,4,3,5]
def n15_d3 := [[CQ,DL,EW,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3 : LevelN true n15_T 3 n15_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n15_cfg (LevelN_nil true n15_T 2) rfl rfl (by decide +kernel)
def n15_x3 := toC16 n15_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len3 : 1 = n15_d3.length := by decide +kernel
def n15_d4 := [[CJ,CQ,DL,EU,GP],[CQ,DL,EU,GP,GR],[N,CQ,DL,EU,GP],[BV,CQ,DL,EU,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l4 : LevelN true n15_T 4 n15_d4 :=
  levelStep_fast (nl := 1) (nx := n15_x3) (hintWords 8 170 [0x2a8c522d1]) n15_cfg n15_l3 n15_len3 rfl (by decide +kernel)
def n15_x4 := toC16 n15_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len4 : 4 = n15_d4.length := by decide +kernel
def n15_d5 := [[CQ,DL,EU,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l5 : LevelN true n15_T 5 n15_d5 :=
  levelStep_fast (nl := 4) (nx := n15_x4) (hintWords 16 128 [0x2111110000009876000000121111]) n15_cfg n15_l4 n15_len4 rfl (by decide +kernel)
def n15_x5 := toC16 n15_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len5 : 1 = n15_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 6 :=
  lowSearch n15_B n15_l5 (by decide +kernel)
def n16_T : Nat := 0x606060606060606
def n16_R : List Nat := [0,1,2]
def n16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := []
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by simp [n16_Z]
def n16_C : List (Nat × List (Nat × Nat × Nat)) := []
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [2,4]
def n16_QM : List Nat := [1,8,16,32,64,0x80]
def n16_C16 := toC16 n16_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 0 0 63 2 6 64 65 0xfff n16_PM n16_QM n16_C16 [] := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_h : List Nat := []
def n16_d1 := [[FT,GC],[AA,AE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l1 : LevelN true n16_T 1 n16_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n16_cfg (LevelN_nil true n16_T 0) rfl rfl (by decide +kernel)
def n16_x1 := toC16 n16_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len1 : 2 = n16_d1.length := by decide +kernel
def n16_d2 := [[CQ,EU,GC],[AA,DL,EU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l2 : LevelN true n16_T 2 n16_d2 :=
  levelStep_fast (nl := 2) (nx := n16_x1) (hintWords 2 512 [2]) n16_cfg n16_l1 n16_len1 rfl (by decide +kernel)
def n16_x2 := toC16 n16_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len2 : 2 = n16_d2.length := by decide +kernel
def n16_d3 := [[CQ,DL,EU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3 : LevelN true n16_T 3 n16_d3 :=
  levelStep_fast (nl := 2) (nx := n16_x2) (hintWords 4 256 [0xc6]) n16_cfg n16_l2 n16_len2 rfl (by decide +kernel)
def n16_x3 := toC16 n16_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len3 : 1 = n16_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 4 :=
  lowSearch n16_B n16_l3 (by decide +kernel)
def n17_T : Nat := 0x6fa06fa06fa06fa
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s0 : SliceProp true n17_R n17_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n17_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s1 : SliceProp true n17_R n17_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n17_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s2 : SliceProp true n17_R n17_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n17_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s3 : SliceProp true n17_R n17_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n17_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s4 : SliceProp true n17_R n17_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n17_B n16_B n16_L (by decide +kernel)
def n17_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n17_s0
  · exact n17_s1
  · exact n17_s2
  · exact n17_s3
  · exact n17_s4
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(4,[]),(2,[]),(0,[]),(3,[])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[],[1,3,4,5,6,7,9,10],[0,2,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400]
def n17_QM : List Nat := [1,4,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n17_C16 := toC16 n17_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 5 5 255 8 8 256 0x101010101010101 0xffffffffffffffff n17_PM n17_QM n17_C16 [] := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_h : List Nat := [1,0,2,3,4]
def n17_d5 := [[CQ,DL,EU,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l5 : LevelN true n17_T 5 n17_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x924904850240925b71b090]) n17_cfg (LevelN_nil true n17_T 4) rfl rfl (by decide +kernel)
def n17_x5 := toC16 n17_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len5 : 1 = n17_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 6 :=
  lowSearch n17_B n17_l5 (by decide +kernel)
def n18_T : Nat := 0xeac2eac2eac2eac2
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s0 : SliceProp true n18_R n18_T (0xaaaa,4,[1,2,3],true) :=
  mkSlice (w := 1) n18_B n16_B n16_L (by decide +kernel)
def n18_Z : List SliceD := [(0xaaaa,4,[1,2,3],true)]
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n18_s0
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[],[1,6,7,9,11,13,14,15],[0,2,3,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [2,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n18_QM : List Nat := [1,4,8,16,32,0x100,0x400,0x1000]
def n18_C16 := toC16 n18_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n18_PM n18_QM n18_C16 [] := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_h : List Nat := [0]
def n18_d4 := [[CQ,DL,EU,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l4 : LevelN true n18_T 4 n18_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n18_cfg (LevelN_nil true n18_T 3) rfl rfl (by decide +kernel)
def n18_x4 := toC16 n18_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len4 : 1 = n18_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 5 :=
  lowSearch n18_B n18_l4 (by decide +kernel)
def n19_T : Nat := 0xac00ac00ac00ac0
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s0 : SliceProp true n19_R n19_T (0xaaaa,4,[1,3,2],false) :=
  mkSlice (w := 1) n19_B n4_B n4_L (by decide +kernel)
def n19_Z : List SliceD := [(0xaaaa,4,[1,3,2],false)]
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n19_s0
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(3,0,2)]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[],[6,7,9,11],[0,1,2,3,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [64,0x80,0x200,0x800]
def n19_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n19_C16 := toC16 n19_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n19_PM n19_QM n19_C16 [] := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_h : List Nat := [0,1,2,3,4]
def n19_d4 := [[CQ,DL,EU,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l4 : LevelN true n19_T 4 n19_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x8d1000]) n19_cfg (LevelN_nil true n19_T 3) rfl rfl (by decide +kernel)
def n19_x4 := toC16 n19_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len4 : 1 = n19_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 5 :=
  lowSearch n19_B n19_l4 (by decide +kernel)
def n20_T : Nat := 0xef00ef00ef00ef0
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s0 : SliceProp true n20_R n20_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n20_B n4_B n4_L (by decide +kernel)
def n20_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n20_s0
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[],[4,5,6,7,9,10,11],[0,1,2,3,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [16,32,64,0x80,0x200,0x400,0x800]
def n20_QM : List Nat := [1,2,4,8,0x100,0x1000,0x2000,0x4000,0x8000]
def n20_C16 := toC16 n20_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n20_PM n20_QM n20_C16 [] := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_h : List Nat := [0,1,2,3,4]
def n20_d4 := [[CQ,DL,EU,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l4 : LevelN true n20_T 4 n20_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x4688000000]) n20_cfg (LevelN_nil true n20_T 3) rfl rfl (by decide +kernel)
def n20_x4 := toC16 n20_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len4 : 1 = n20_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 5 :=
  lowSearch n20_B n20_l4 (by decide +kernel)
def n21_T : Nat := 0xaee0aee0aee0aee
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
def n21_Z : List SliceD := []
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by simp [n21_Z]
def n21_C : List (Nat × List (Nat × Nat × Nat)) := []
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x800]
def n21_QM : List Nat := [1,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n21_C16 := toC16 n21_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n21_PM n21_QM n21_C16 [] := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_h : List Nat := []
def n21_d3 := [[CQ,DL,EU,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l3 : LevelN true n21_T 3 n21_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n21_cfg (LevelN_nil true n21_T 2) rfl rfl (by decide +kernel)
def n21_x3 := toC16 n21_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len3 : 1 = n21_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 4 :=
  lowSearch n21_B n21_l3 (by decide +kernel)
def n22_T : Nat := 0x2fe02fe02fe02fe
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s0 : SliceProp true n22_R n22_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n22_B n10_B n10_L (by decide +kernel)
def n22_Z : List SliceD := [(0x3333,3,[0,2,3],false)]
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n22_s0
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [2,4,8,16,32,64,0x80,0x200]
def n22_QM : List Nat := [1,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n22_C16 := toC16 n22_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n22_PM n22_QM n22_C16 [] := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_h : List Nat := [0]
def n22_d3 := [[CQ,DL,EU,GP]]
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
def n23_T : Nat := 0x2aea2aea2aea2aea
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s0 : SliceProp true n23_R n23_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n23_B n10_B n10_L (by decide +kernel)
def n23_Z : List SliceD := [(0xcccc,3,[0,2,3],false)]
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n23_s0
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [2,8,32,64,0x80,0x200,0x800,0x2000]
def n23_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x4000,0x8000]
def n23_C16 := toC16 n23_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n23_PM n23_QM n23_C16 [] := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_h : List Nat := [0]
def n23_d3 := [[CQ,DL,EU,GP]]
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
def n24_T : Nat := 0x2affea002affea
def n24_R : List Nat := [0,1,2,3,4]
def n24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,6,22)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s0 : SliceProp true n24_R n24_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n24_B n22_B n22_L (by decide +kernel)
def n24_Z : List SliceD := [(0xcccccccc,4,[0,2,3,4],false)]
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n24_s0
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[],[1,3,5,6,7,8,9,10,11,12,13,14,15,17,19,21],[0,2,4,16,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [2,8,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000]
def n24_QM : List Nat := [1,4,16,0x10000,0x40000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n24_C16 := toC16 n24_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 1 1 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n24_PM n24_QM n24_C16 [] := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_h : List Nat := [0]
def n24_d4 := [[CQ,DL,EU,GP,HA]]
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
def n25_T : Nat := 0xaf80af80af80af8
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s0 : SliceProp true n25_R n25_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n25_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s1 : SliceProp true n25_R n25_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n25_B n10_B n10_L (by decide +kernel)
def n25_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xcccc,3,[0,2,3],false)]
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n25_s0
  · exact n25_s1
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(2,0,1)]),(0,[(2,0,2)])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [8,16,32,64,0x80,0x200,0x800]
def n25_QM : List Nat := [1,2,4,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n25_C16 := toC16 n25_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n25_PM n25_QM n25_C16 [] := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_h : List Nat := [0,1,2,3]
def n25_d4 := [[CQ,DL,EU,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4 : LevelN true n25_T 4 n25_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xd904]) n25_cfg (LevelN_nil true n25_T 3) rfl rfl (by decide +kernel)
def n25_x4 := toC16 n25_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len4 : 1 = n25_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 5 :=
  lowSearch n25_B n25_l4 (by decide +kernel)
def n26_T : Nat := 0x8f808f808f808f8
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s0 : SliceProp true n26_R n26_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n26_B n10_B n10_L (by decide +kernel)
def n26_Z : List SliceD := [(0xaaaa,3,[1,2,3],false)]
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n26_s0
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [8,16,32,64,0x80,0x800]
def n26_QM : List Nat := [1,2,4,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n26_C16 := toC16 n26_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n26_PM n26_QM n26_C16 [] := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_h : List Nat := [0]
def n26_d3 := [[CQ,DL,EU,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l3 : LevelN true n26_T 3 n26_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n26_cfg (LevelN_nil true n26_T 2) rfl rfl (by decide +kernel)
def n26_x3 := toC16 n26_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len3 : 1 = n26_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 4 :=
  lowSearch n26_B n26_l3 (by decide +kernel)
def n27_T : Nat := 0xaf20af20af20af2
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0xaaaa,4,[2,3,1],true) :=
  mkSlice (w := 1) n27_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s1 : SliceProp true n27_R n27_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n27_B n10_B n10_L (by decide +kernel)
def n27_Z : List SliceD := [(0xaaaa,4,[2,3,1],true),(0x3333,3,[0,2,3],false)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n27_s0
  · exact n27_s1
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(1,0,2)]),(0,[(1,1,2)])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[],[1,4,5,6,7,9,11],[0,2,3,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [2,16,32,64,0x80,0x200,0x800]
def n27_QM : List Nat := [1,4,8,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n27_C16 := toC16 n27_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n27_PM n27_QM n27_C16 [] := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_h : List Nat := [0,1,2,3]
def n27_d4 := [[CQ,DL,EU,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4 : LevelN true n27_T 4 n27_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x3254]) n27_cfg (LevelN_nil true n27_T 3) rfl rfl (by decide +kernel)
def n27_x4 := toC16 n27_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len4 : 1 = n27_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 5 :=
  lowSearch n27_B n27_l4 (by decide +kernel)
def n28_T : Nat := 0x2e002e002e002e
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := []
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by simp [n28_Z]
def n28_C : List (Nat × List (Nat × Nat × Nat)) := []
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [2,4,8,32]
def n28_QM : List Nat := [1,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n28_C16 := toC16 n28_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n28_PM n28_QM n28_C16 [] := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_h : List Nat := []
def n28_d3 := [[CQ,DL,EU,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l3 : LevelN true n28_T 3 n28_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n28_cfg (LevelN_nil true n28_T 2) rfl rfl (by decide +kernel)
def n28_x3 := toC16 n28_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len3 : 1 = n28_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 4 :=
  lowSearch n28_B n28_l3 (by decide +kernel)
def n29_T : Nat := 0x2c002c002c002c
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s0 : SliceProp true n29_R n29_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n29_B n16_B n16_L (by decide +kernel)
def n29_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n29_s0
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[],[2,3,5],[0,1,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [4,8,32]
def n29_QM : List Nat := [1,2,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n29_C16 := toC16 n29_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 5 5 8191 3 13 8192 0x4002001 0x7fffffffff n29_PM n29_QM n29_C16 [] := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_h : List Nat := [0,1,2,3,4]
def n29_d4 := [[CQ,DL,EU,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4 : LevelN true n29_T 4 n29_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23440000]) n29_cfg (LevelN_nil true n29_T 3) rfl rfl (by decide +kernel)
def n29_x4 := toC16 n29_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len4 : 1 = n29_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 5 :=
  lowSearch n29_B n29_l4 (by decide +kernel)
def n30_T : Nat := 0x2a3f0a002a3f0a
def n30_R : List Nat := [0,1,2,3,4]
def n30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,1,5),(3,0,8),(4,5,21)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s0 : SliceProp true n30_R n30_T (0xaaaaaaaa,5,[2,3,4,1],true) :=
  mkSlice (w := 1) n30_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s1 : SliceProp true n30_R n30_T (0xcccccccc,4,[0,3,4,2],false) :=
  mkSlice (w := 2) n30_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s2 : SliceProp true n30_R n30_T (0x3030303,3,[0,3,4],false) :=
  mkSlice (w := 0) n30_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s3 : SliceProp true n30_R n30_T (0xf0f0f0f0,5,[0,3,4,1],false) :=
  mkSlice (w := 4) n30_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s4 : SliceProp true n30_R n30_T (0xffff,4,[3,0,1,2],false) :=
  mkSlice (w := 0) n30_B n21_B n21_L (by decide +kernel)
def n30_Z : List SliceD := [(0xaaaaaaaa,5,[2,3,4,1],true),(0xcccccccc,4,[0,3,4,2],false),(0x3030303,3,[0,3,4],false),(0xf0f0f0f0,5,[0,3,4,1],false),(0xffff,4,[3,0,1,2],false)]
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n30_s0
  · exact n30_s1
  · exact n30_s2
  · exact n30_s3
  · exact n30_s4
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[(1,0,1)]),(3,[(2,0,1)]),(2,[]),(1,[]),(3,[]),(0,[]),(4,[])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[[]],[1,3,8,9,10,11,12,13,17,19,21],[0,2,4,5,6,7,14,15,16,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [2,8,0x100,0x200,0x400,0x800,0x1000,0x2000,0x20000,0x80000,0x200000]
def n30_QM : List Nat := [1,4,16,32,64,0x80,0x4000,0x8000,0x10000,0x40000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n30_C16 := toC16 n30_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 7 7 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n30_PM n30_QM n30_C16 [] := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_h : List Nat := [2,5,3,4,6,1,0]
def n30_d4 := [[N,DL,EU,HA,HV],[K,N,DL,EU,HA],[CN,DL,EU,GP,HA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l4 : LevelN true n30_T 4 n30_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n30_cfg (LevelN_nil true n30_T 3) rfl rfl (by decide +kernel)
def n30_x4 := toC16 n30_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len4 : 3 = n30_d4.length := by decide +kernel
def n30_d5 := [[N,DL,EU,GP,HA],[CQ,DL,EU,GP,HA,HV],[K,CQ,DL,EU,GP,HA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l5 : LevelN true n30_T 5 n30_d5 :=
  levelStep_fast (nl := 3) (nx := n30_x4) (hintWords 16 128 [0x895327871105]) n30_cfg n30_l4 n30_len4 rfl (by decide +kernel)
def n30_x5 := toC16 n30_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len5 : 3 = n30_d5.length := by decide +kernel
def n30_d6 := [[CQ,DL,EU,GP,HA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l6 : LevelN true n30_T 6 n30_d6 :=
  levelStep_fast (nl := 3) (nx := n30_x5) (hintWords 16 128 [0x69866246424232363232432342655657555524422332]) n30_cfg n30_l5 n30_len5 rfl (by decide +kernel)
def n30_x6 := toC16 n30_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len6 : 1 = n30_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 7 :=
  lowSearch n30_B n30_l6 (by decide +kernel)
def n31_T : Nat := 0x2ee02ee02ee02ee0
def n31_R : List Nat := [0,1,2,3]
def n31_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s0 : SliceProp true n31_R n31_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n31_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s1 : SliceProp true n31_R n31_T (0xaaaa,4,[2,3,1],false) :=
  mkSlice (w := 1) n31_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s2 : SliceProp true n31_R n31_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n31_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s3 : SliceProp true n31_R n31_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n31_B n10_B n10_L (by decide +kernel)
def n31_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,3,1],false),(0xf0f0,3,[0,1,3],false),(0xff00,3,[0,1,2],false)]
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n31_s0
  · exact n31_s1
  · exact n31_s2
  · exact n31_s3
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(3,[]),(1,[(0,0,2)]),(1,[(2,1,2),(2,0,3)]),(1,[(2,0,2)])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[[],[2]],[5,6,7,9,10,11,13],[0,1,2,3,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [32,64,0x80,0x200,0x400,0x800,0x2000]
def n31_QM : List Nat := [1,2,4,8,16,0x100,0x1000,0x4000,0x8000]
def n31_C16 := toC16 n31_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 7 7 511 7 9 512 0x40201008040201 0x7fffffffffffffff n31_PM n31_QM n31_C16 [] := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_h : List Nat := [0,2,3,1,5,4,6]
def n31_d3 := [[CQ,CY,DL,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l3 : LevelN true n31_T 3 n31_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [5]) n31_cfg (LevelN_nil true n31_T 2) rfl rfl (by decide +kernel)
def n31_x3 := toC16 n31_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len3 : 1 = n31_d3.length := by decide +kernel
def n31_d4 := [[CQ,CX,DL,EU,GP],[AX,CQ,DL,EU,GP],[CQ,DL,EI,EU,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l4 : LevelN true n31_T 4 n31_d4 :=
  levelStep_fast (nl := 1) (nx := n31_x3) (hintWords 16 128 [0x2683410]) n31_cfg n31_l3 n31_len3 rfl (by decide +kernel)
def n31_x4 := toC16 n31_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len4 : 3 = n31_d4.length := by decide +kernel
def n31_d5 := [[CQ,DL,EU,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l5 : LevelN true n31_T 5 n31_d5 :=
  levelStep_fast (nl := 3) (nx := n31_x4) (hintWords 16 128 [0x2329b33a822703300220010000]) n31_cfg n31_l4 n31_len4 rfl (by decide +kernel)
def n31_x5 := toC16 n31_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len5 : 1 = n31_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 6 :=
  lowSearch n31_B n31_l5 (by decide +kernel)
def n32_T : Nat := 0x2ce02ce02ce02ce0
def n32_R : List Nat := [0,1,2,3]
def n32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s0 : SliceProp true n32_R n32_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n32_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s1 : SliceProp true n32_R n32_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n32_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s2 : SliceProp true n32_R n32_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n32_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s3 : SliceProp true n32_R n32_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n32_B n4_B n4_L (by decide +kernel)
def n32_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,1,3],false),(0xf0f0,3,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n32_s0
  · exact n32_s1
  · exact n32_s2
  · exact n32_s3
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[]),(0,[(0,0,1)]),(1,[(0,1,2)]),(0,[(0,0,1),(0,0,2)]),(0,[(0,0,2)])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[[]],[5,6,7,10,11,13],[0,1,2,3,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [32,64,0x80,0x400,0x800,0x2000]
def n32_QM : List Nat := [1,2,4,8,16,0x100,0x200,0x1000,0x4000,0x8000]
def n32_C16 := toC16 n32_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 8 8 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n32_PM n32_QM n32_C16 [] := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_h : List Nat := [1,2,5,0,3,7,6,4]
def n32_d3 := [[CQ,CX,DE,EU],[CQ,DL,DU,EU],[AX,CQ,DE,EU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l3 : LevelN true n32_T 3 n32_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x175]) n32_cfg (LevelN_nil true n32_T 2) rfl rfl (by decide +kernel)
def n32_x3 := toC16 n32_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len3 : 3 = n32_d3.length := by decide +kernel
def n32_d4 := [[CQ,CX,DL,EU,GP],[AX,CQ,DL,EU,GP],[CQ,DE,DL,EU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l4 : LevelN true n32_T 4 n32_d4 :=
  levelStep_fast (nl := 3) (nx := n32_x3) (hintWords 16 128 [0xa811575755575a91238432]) n32_cfg n32_l3 n32_len3 rfl (by decide +kernel)
def n32_x4 := toC16 n32_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len4 : 3 = n32_d4.length := by decide +kernel
def n32_d5 := [[CQ,DL,EU,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l5 : LevelN true n32_T 5 n32_d5 :=
  levelStep_fast (nl := 3) (nx := n32_x4) (hintWords 16 128 [0x1011111a190081111220032232222]) n32_cfg n32_l4 n32_len4 rfl (by decide +kernel)
def n32_x5 := toC16 n32_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len5 : 1 = n32_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 6 :=
  lowSearch n32_B n32_l5 (by decide +kernel)
def n33_T : Nat := 0x2effe0002effe0
def n33_R : List Nat := [0,1,2,3,4]
def n33_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0x55555555,6,[1,3,2,4],false) :=
  mkSlice (w := 0) n33_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s1 : SliceProp true n33_R n33_T (0xaaaaaaaa,6,[2,1,3,4],false) :=
  mkSlice (w := 1) n33_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s2 : SliceProp true n33_R n33_T (0x33333333,5,[0,2,3,4],false) :=
  mkSlice (w := 0) n33_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s3 : SliceProp true n33_R n33_T (0x44444444,4,[2,3,4],false) :=
  mkSlice (w := 2) n33_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s4 : SliceProp true n33_R n33_T (0xf0f0f0f,5,[0,1,3,4],false) :=
  mkSlice (w := 0) n33_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s5 : SliceProp true n33_R n33_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n33_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s6 : SliceProp true n33_R n33_T (0xff00ff,6,[0,1,2,4],false) :=
  mkSlice (w := 0) n33_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s7 : SliceProp true n33_R n33_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n33_B n28_B n28_L (by decide +kernel)
def n33_Z : List SliceD := [(0x55555555,6,[1,3,2,4],false),(0xaaaaaaaa,6,[2,1,3,4],false),(0x33333333,5,[0,2,3,4],false),(0x44444444,4,[2,3,4],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff,6,[0,1,2,4],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n33_s0
  · exact n33_s1
  · exact n33_s2
  · exact n33_s3
  · exact n33_s4
  · exact n33_s5
  · exact n33_s6
  · exact n33_s7
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(5,[]),(0,[]),(7,[]),(0,[(0,2,3)]),(1,[]),(3,[]),(4,[]),(6,[]),(1,[(1,0,3)]),(0,[(1,2,3)]),(2,[(1,1,3)]),(6,[(1,2,3)]),(0,[(3,2,3)]),(6,[(3,2,3)]),(1,[(3,0,3)])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[[]],[5,6,7,8,9,10,11,12,13,14,15,17,18,19,21],[0,1,2,3,4,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000]
def n33_QM : List Nat := [1,2,4,8,16,0x10000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n33_C16 := toC16 n33_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 16 16 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n33_PM n33_QM n33_C16 [] := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_h : List Nat := [1,2,8,0,6,12,14,10,5,3,13,7,9,15,11,4]
def n33_d6 := [[CQ,DL,EU,GP,HA,HQ],[AM,CQ,DL,EU,GP,HA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l6 : LevelN true n33_T 6 n33_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x3111e1eedfdf4181e111016121d113c118111131c161611010cc1b51a11212a9a9]) n33_cfg (LevelN_nil true n33_T 5) rfl rfl (by decide +kernel)
def n33_x6 := toC16 n33_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len6 : 2 = n33_d6.length := by decide +kernel
def n33_d7 := [[CQ,DL,EU,GP,HA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l7 : LevelN true n33_T 7 n33_d7 :=
  levelStep_fast (nl := 2) (nx := n33_x6) (hintWords 32 102 [0x4210889e0742108420c03010802100380c01084210845108421080211440]) n33_cfg n33_l6 n33_len6 rfl (by decide +kernel)
def n33_x7 := toC16 n33_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len7 : 1 = n33_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 8 :=
  lowSearch n33_B n33_l7 (by decide +kernel)
def n34_T : Nat := 0x2cffe0002cffe0
def n34_R : List Nat := [0,1,2,3,4]
def n34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s0 : SliceProp true n34_R n34_T (0x55555555,6,[1,3,2,4],false) :=
  mkSlice (w := 0) n34_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s1 : SliceProp true n34_R n34_T (0xaaaaaaaa,6,[2,1,3,4],false) :=
  mkSlice (w := 1) n34_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s2 : SliceProp true n34_R n34_T (0x33333333,4,[0,2,3,4],false) :=
  mkSlice (w := 0) n34_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s3 : SliceProp true n34_R n34_T (0x44444444,4,[2,3,4],false) :=
  mkSlice (w := 2) n34_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s4 : SliceProp true n34_R n34_T (0x5050505,4,[1,3,4],false) :=
  mkSlice (w := 0) n34_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s5 : SliceProp true n34_R n34_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n34_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s6 : SliceProp true n34_R n34_T (0xff00ff,6,[0,1,2,4],false) :=
  mkSlice (w := 0) n34_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s7 : SliceProp true n34_R n34_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n34_B n29_B n29_L (by decide +kernel)
def n34_Z : List SliceD := [(0x55555555,6,[1,3,2,4],false),(0xaaaaaaaa,6,[2,1,3,4],false),(0x33333333,4,[0,2,3,4],false),(0x44444444,4,[2,3,4],false),(0x5050505,4,[1,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff,6,[0,1,2,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n34_s0
  · exact n34_s1
  · exact n34_s2
  · exact n34_s3
  · exact n34_s4
  · exact n34_s5
  · exact n34_s6
  · exact n34_s7
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(5,[]),(0,[]),(7,[]),(1,[]),(4,[]),(3,[]),(0,[(2,0,2)]),(6,[(2,1,2)]),(6,[]),(1,[(3,0,1)]),(0,[(0,0,3)]),(1,[(0,1,3)]),(6,[(0,1,3)]),(0,[(3,2,3)]),(6,[(3,2,3)]),(1,[(3,0,3)])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[[]],[5,6,7,8,9,10,11,12,13,14,15,18,19,21],[0,1,2,3,4,16,17,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x200000]
def n34_QM : List Nat := [1,2,4,8,16,0x10000,0x20000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n34_C16 := toC16 n34_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 17 17 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n34_PM n34_QM n34_C16 [] := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_h : List Nat := [0,2,1,3,9,6,5,4,7,11,13,12,14,15,16,8,10]
def n34_d5 := [[CQ,DL,EU,FG,GP,HA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l5 : LevelN true n34_T 5 n34_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n34_cfg (LevelN_nil true n34_T 4) rfl rfl (by decide +kernel)
def n34_x5 := toC16 n34_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len5 : 1 = n34_d5.length := by decide +kernel
def n34_d6 := [[AE,CQ,DL,EU,GP,HA],[CQ,DH,DL,EU,GP,HA],[AM,CQ,DL,EU,GP,HA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l6 : LevelN true n34_T 6 n34_d6 :=
  levelStep_fast (nl := 1) (nx := n34_x5) (hintWords 32 102 [0x2174061485e108401300420848e0846d6b4001800630060481a0280200016c62c00601601004402c05080c1000075042709c008806048100080001080021c00,0x61084a17bdd0]) n34_cfg n34_l5 n34_len5 rfl (by decide +kernel)
def n34_x6 := toC16 n34_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len6 : 3 = n34_d6.length := by decide +kernel
def n34_d7 := [[CQ,DL,EU,GP,HA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l7 : LevelN true n34_T 7 n34_d7 :=
  levelStep_fast (nl := 3) (nx := n34_x6) (hintWords 32 102 [0x1231a663195292a52530c7232529324d1314431884211042208421084211042]) n34_cfg n34_l6 n34_len6 rfl (by decide +kernel)
def n34_x7 := toC16 n34_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len7 : 1 = n34_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 8 :=
  lowSearch n34_B n34_l7 (by decide +kernel)
def n35_T : Nat := 0x2ee02ee02ee02ee
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
def n35_Z : List SliceD := []
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by simp [n35_Z]
def n35_C : List (Nat × List (Nat × Nat × Nat)) := []
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [2,4,8,32,64,0x80,0x200]
def n35_QM : List Nat := [1,16,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n35_C16 := toC16 n35_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n35_PM n35_QM n35_C16 [] := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_h : List Nat := []
def n35_d3 := [[CQ,DL,EU,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3 : LevelN true n35_T 3 n35_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n35_cfg (LevelN_nil true n35_T 2) rfl rfl (by decide +kernel)
def n35_x3 := toC16 n35_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len3 : 1 = n35_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 4 :=
  lowSearch n35_B n35_l3 (by decide +kernel)
def n36_T : Nat := 0x8a808a808a808a8
def n36_R : List Nat := [0,1,2,3]
def n36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
def n36_Z : List SliceD := []
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by simp [n36_Z]
def n36_C : List (Nat × List (Nat × Nat × Nat)) := []
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [8,32,0x80,0x800]
def n36_QM : List Nat := [1,2,4,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n36_C16 := toC16 n36_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n36_PM n36_QM n36_C16 [] := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_h : List Nat := []
def n36_d3 := [[CQ,DL,EU,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l3 : LevelN true n36_T 3 n36_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n36_cfg (LevelN_nil true n36_T 2) rfl rfl (by decide +kernel)
def n36_x3 := toC16 n36_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len3 : 1 = n36_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 4 :=
  lowSearch n36_B n36_l3 (by decide +kernel)
def n37_T : Nat := 0x1a1a1a1a1a1a1a1a
def n37_R : List Nat := [0,1,2]
def n37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
def n37_Z : List SliceD := []
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by simp [n37_Z]
def n37_C : List (Nat × List (Nat × Nat × Nat)) := []
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [2,8,16]
def n37_QM : List Nat := [1,4,32,64,0x80]
def n37_C16 := toC16 n37_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 0 0 31 3 5 32 0x421 0x7fff n37_PM n37_QM n37_C16 [] := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_h : List Nat := []
def n37_d1 := [[CQ,CT],[EC,EU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l1 : LevelN true n37_T 1 n37_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n37_cfg (LevelN_nil true n37_T 0) rfl rfl (by decide +kernel)
def n37_x1 := toC16 n37_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len1 : 2 = n37_d1.length := by decide +kernel
def n37_d2 := [[CQ,EH,EU],[BT,CQ,EU],[CQ,CX,EU],[AX,CQ,EU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l2 : LevelN true n37_T 2 n37_d2 :=
  levelStep_fast (nl := 2) (nx := n37_x1) (hintWords 2 512 [2]) n37_cfg n37_l1 n37_len1 rfl (by decide +kernel)
def n37_x2 := toC16 n37_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len2 : 4 = n37_d2.length := by decide +kernel
def n37_d3 := [[CQ,DL,EU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l3 : LevelN true n37_T 3 n37_d3 :=
  levelStep_fast (nl := 4) (nx := n37_x2) (hintWords 4 256 [0xe4]) n37_cfg n37_l2 n37_len2 rfl (by decide +kernel)
def n37_x3 := toC16 n37_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len3 : 1 = n37_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 4 :=
  lowSearch n37_B n37_l3 (by decide +kernel)
def n38_T : Nat := 0x3ec03ec03ec03ec
def n38_R : List Nat := [0,1,2,3]
def n38_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n38_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s1 : SliceProp true n38_R n38_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n38_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s2 : SliceProp true n38_R n38_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n38_B n4_B n4_L (by decide +kernel)
def n38_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n38_s0
  · exact n38_s1
  · exact n38_s2
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,1,2)]),(0,[(0,1,2),(1,0,3)]),(0,[(3,1,2)])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [4,8,32,64,0x80,0x100,0x200]
def n38_QM : List Nat := [1,2,16,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n38_C16 := toC16 n38_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n38_PM n38_QM n38_C16 [] := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_h : List Nat := [0,2,1,4,3,5]
def n38_d3 := [[CQ,EU,FV,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l3 : LevelN true n38_T 3 n38_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n38_cfg (LevelN_nil true n38_T 2) rfl rfl (by decide +kernel)
def n38_x3 := toC16 n38_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len3 : 1 = n38_d3.length := by decide +kernel
def n38_d4 := [[CQ,DL,EI,EU,GP],[CQ,DL,EU,GP,GY],[P,CQ,DL,EU,GP],[AH,CQ,DL,EU,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4 : LevelN true n38_T 4 n38_d4 :=
  levelStep_fast (nl := 1) (nx := n38_x3) (hintWords 8 170 [0xa09042cc1]) n38_cfg n38_l3 n38_len3 rfl (by decide +kernel)
def n38_x4 := toC16 n38_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len4 : 4 = n38_d4.length := by decide +kernel
def n38_d5 := [[CQ,DL,EU,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5 : LevelN true n38_T 5 n38_d5 :=
  levelStep_fast (nl := 4) (nx := n38_x4) (hintWords 16 128 [0x98762222222222000100100000000100]) n38_cfg n38_l4 n38_len4 rfl (by decide +kernel)
def n38_x5 := toC16 n38_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len5 : 1 = n38_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 6 :=
  lowSearch n38_B n38_l5 (by decide +kernel)
def n39_T : Nat := 0x2cc02cc02cc02cc
def n39_R : List Nat := [0,1,2,3]
def n39_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s0 : SliceProp true n39_R n39_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n39_B n37_B n37_L (by decide +kernel)
def n39_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n39_s0
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[],[2,3,6,7,9],[0,1,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [4,8,64,0x80,0x200]
def n39_QM : List Nat := [1,2,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n39_C16 := toC16 n39_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n39_PM n39_QM n39_C16 [] := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_h : List Nat := [0,1,2,3,4]
def n39_d4 := [[CQ,DL,EU,GP]]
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
def n40_T : Nat := 0x2fc02fc02fc02fc
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n40_B n0_B n0_L (by decide +kernel)
def n40_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n40_s0
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[],[2,3,4,5,6,7,9],[0,1,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [4,8,16,32,64,0x80,0x200]
def n40_QM : List Nat := [1,2,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n40_C16 := toC16 n40_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n40_PM n40_QM n40_C16 [] := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_h : List Nat := [1,0,2,3]
def n40_d4 := [[CQ,DL,EU,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l4 : LevelN true n40_T 4 n40_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x380555]) n40_cfg (LevelN_nil true n40_T 3) rfl rfl (by decide +kernel)
def n40_x4 := toC16 n40_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len4 : 1 = n40_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 5 :=
  lowSearch n40_B n40_l4 (by decide +kernel)
def n41_T : Nat := 0xafcf0000afcf0
def n41_R : List Nat := [0,1,2,3,4]
def n41_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,0,4),(3,2,10),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s0 : SliceProp true n41_R n41_T (0xaaaaaaaa,6,[1,2,3,4],false) :=
  mkSlice (w := 1) n41_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s1 : SliceProp true n41_R n41_T (0x33333333,5,[0,2,3,4],false) :=
  mkSlice (w := 0) n41_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s2 : SliceProp true n41_R n41_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n41_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s3 : SliceProp true n41_R n41_T (0xf0f0f0f,5,[0,1,3,4],false) :=
  mkSlice (w := 0) n41_B n19_B n19_L (by decide +kernel)
def n41_Z : List SliceD := [(0xaaaaaaaa,6,[1,2,3,4],false),(0x33333333,5,[0,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,5,[0,1,3,4],false)]
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n41_s0
  · exact n41_s1
  · exact n41_s2
  · exact n41_s3
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(0,[]),(1,[]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[],[4,5,6,7,10,11,12,13,14,15,17,19],[0,1,2,3,8,9,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [16,32,64,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000]
def n41_QM : List Nat := [1,2,4,8,0x100,0x200,0x10000,0x40000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n41_C16 := toC16 n41_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 8 8 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n41_PM n41_QM n41_C16 [] := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_h : List Nat := [0,1,2,3,4,5,6,7]
def n41_d6 := [[CQ,DL,EU,GP,HA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6 : LevelN true n41_T 6 n41_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x3eb092492490c0000018040012492492489249000]) n41_cfg (LevelN_nil true n41_T 5) rfl rfl (by decide +kernel)
def n41_x6 := toC16 n41_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len6 : 1 = n41_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 7 :=
  lowSearch n41_B n41_l6 (by decide +kernel)
def n42_T : Nat := 0x788078807880788
def n42_R : List Nat := [0,1,2,3]
def n42_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n42_B n37_B n37_L (by decide +kernel)
def n42_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n42_s0
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[],[3,7,8,9,10],[0,1,2,4,5,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [8,0x80,0x100,0x200,0x400]
def n42_QM : List Nat := [1,2,4,16,32,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n42_C16 := toC16 n42_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n42_PM n42_QM n42_C16 [] := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_h : List Nat := [0,1,2]
def n42_d4 := [[CQ,DL,EU,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l4 : LevelN true n42_T 4 n42_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x2400]) n42_cfg (LevelN_nil true n42_T 3) rfl rfl (by decide +kernel)
def n42_x4 := toC16 n42_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len4 : 1 = n42_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 5 :=
  lowSearch n42_B n42_l4 (by decide +kernel)
def n43_T : Nat := 0x2ac0c0002ac0c0
def n43_R : List Nat := [0,1,2,3,4]
def n43_E : List (Nat × Nat × Nat) := [(0,16,17),(1,4,6),(2,2,6),(3,17,25),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s0 : SliceProp true n43_R n43_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n43_B n42_B n42_L (by decide +kernel)
def n43_Z : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],false)]
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n43_s0
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,2,3)]),(0,[(3,2,3)])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[],[6,7,14,15,17,19,21],[0,1,2,3,4,5,8,9,10,11,12,13,16,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [64,0x80,0x4000,0x8000,0x20000,0x80000,0x200000]
def n43_QM : List Nat := [1,2,4,8,16,32,0x100,0x200,0x400,0x800,0x1000,0x2000,0x10000,0x40000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n43_C16 := toC16 n43_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 6 6 33554431 7 25 33554432 0x40000020000010000008000004000002000001 0x7fffffffffffffffffffffffffffffffffffffffffff n43_PM n43_QM n43_C16 [] := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_h : List Nat := [0,1,2,3,4,5]
def n43_d5 := [[CQ,DL,EU,GP,HA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l5 : LevelN true n43_T 5 n43_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x2c689200000]) n43_cfg (LevelN_nil true n43_T 4) rfl rfl (by decide +kernel)
def n43_x5 := toC16 n43_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len5 : 1 = n43_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 6 :=
  lowSearch n43_B n43_l5 (by decide +kernel)
def n44_T : Nat := 0x3feac0003feac0
def n44_R : List Nat := [0,1,2,3,4]
def n44_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n44_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s1 : SliceProp true n44_R n44_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n44_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s2 : SliceProp true n44_R n44_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n44_B n38_B n38_L (by decide +kernel)
def n44_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0xcccccccc,6,[0,2,3,4],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n44_s0
  · exact n44_s1
  · exact n44_s2
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(2,[(0,1,2)]),(2,[(1,1,2)]),(2,[(2,1,2)]),(2,[(3,1,2)]),(2,[(0,1,3)]),(2,[(1,1,3)]),(2,[(2,1,3)]),(2,[(3,1,3)]),(2,[(0,2,3)]),(2,[(1,2,3)]),(2,[(2,2,3)]),(2,[(3,2,3)])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[],[6,7,9,11,13,14,15,16,17,18,19,20,21],[0,1,2,3,4,5,8,10,12,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [64,0x80,0x200,0x800,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000]
def n44_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n44_C16 := toC16 n44_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 15 15 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n44_PM n44_QM n44_C16 [] := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_h : List Nat := [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14]
def n44_d6 := [[CQ,DL,EU,GP,HA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6 : LevelN true n44_T 6 n44_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0xedcba98765432222222222222222200010010000000000000]) n44_cfg (LevelN_nil true n44_T 5) rfl rfl (by decide +kernel)
def n44_x6 := toC16 n44_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len6 : 1 = n44_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 7 :=
  lowSearch n44_B n44_l6 (by decide +kernel)
def n45_T : Nat := 0x288028802880288
def n45_R : List Nat := [0,1,2,3]
def n45_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n45_B n37_B n37_L (by decide +kernel)
def n45_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by
  simp only [n45_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n45_s0
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[],[3,7,9],[0,1,2,4,5,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [8,0x80,0x200]
def n45_QM : List Nat := [1,2,4,16,32,64,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n45_C16 := toC16 n45_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 5 5 8191 3 13 8192 0x4002001 0x7fffffffff n45_PM n45_QM n45_C16 [] := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_h : List Nat := [0,1,2,3,4]
def n45_d4 := [[CQ,DL,EU,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l4 : LevelN true n45_T 4 n45_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23440000]) n45_cfg (LevelN_nil true n45_T 3) rfl rfl (by decide +kernel)
def n45_x4 := toC16 n45_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len4 : 1 = n45_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 5 :=
  lowSearch n45_B n45_l4 (by decide +kernel)
def n46_T : Nat := 0x7aa07aa07aa07aa
def n46_R : List Nat := [0,1,2,3]
def n46_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s0 : SliceProp true n46_R n46_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n46_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s1 : SliceProp true n46_R n46_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n46_B n12_B n12_L (by decide +kernel)
def n46_Z : List SliceD := [(0x3333,3,[0,3,2],false),(0xf0f,4,[0,3,1],false)]
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by
  simp only [n46_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n46_s0
  · exact n46_s1
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,0,2)]),(1,[]),(1,[(2,1,2)])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[],[1,3,5,7,8,9,10],[0,2,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [2,8,32,0x80,0x100,0x200,0x400]
def n46_QM : List Nat := [1,4,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n46_C16 := toC16 n46_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n46_PM n46_QM n46_C16 [] := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_h : List Nat := [0,2,1,3]
def n46_d4 := [[CQ,DL,EU,GP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l4 : LevelN true n46_T 4 n46_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xac24]) n46_cfg (LevelN_nil true n46_T 3) rfl rfl (by decide +kernel)
def n46_x4 := toC16 n46_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len4 : 1 = n46_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 5 :=
  lowSearch n46_B n46_l4 (by decide +kernel)
def n47_T : Nat := 0x2ee0e0002ee0e0
def n47_R : List Nat := [0,1,2,3,4]
def n47_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,17,25),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s0 : SliceProp true n47_R n47_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n47_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s1 : SliceProp true n47_R n47_T (0xaaaaaaaa,5,[2,1,3,4],false) :=
  mkSlice (w := 1) n47_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s2 : SliceProp true n47_R n47_T (0x33333333,4,[0,2,4,3],false) :=
  mkSlice (w := 0) n47_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s3 : SliceProp true n47_R n47_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n47_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s4 : SliceProp true n47_R n47_T (0xff00ff,6,[0,1,2,4],false) :=
  mkSlice (w := 0) n47_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s5 : SliceProp true n47_R n47_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n47_B n28_B n28_L (by decide +kernel)
def n47_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,5,[2,1,3,4],false),(0x33333333,4,[0,2,4,3],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff,6,[0,1,2,4],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by
  simp only [n47_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n47_s0
  · exact n47_s1
  · exact n47_s2
  · exact n47_s3
  · exact n47_s4
  · exact n47_s5
def n47_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(5,[]),(0,[]),(1,[]),(3,[]),(4,[(3,1,2)]),(4,[]),(4,[(3,1,3)]),(4,[(0,2,3)])]
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[],[5,6,7,13,14,15,17,18,19,21],[0,1,2,3,4,8,9,10,11,12,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [32,64,0x80,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000]
def n47_QM : List Nat := [1,2,4,8,16,0x100,0x200,0x400,0x800,0x1000,0x10000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n47_C16 := toC16 n47_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 9 9 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n47_PM n47_QM n47_C16 [] := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_h : List Nat := [2,0,6,4,1,3,5,7,8]
def n47_d6 := [[CQ,DL,EU,GP,HA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l6 : LevelN true n47_T 6 n47_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x66116641484646701060605040211222222442022320]) n47_cfg (LevelN_nil true n47_T 5) rfl rfl (by decide +kernel)
def n47_x6 := toC16 n47_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len6 : 1 = n47_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 7 :=
  lowSearch n47_B n47_l6 (by decide +kernel)
def n48_T : Nat := 0xff38c83ac83ac8
def n48_R : List Nat := [0,1,2,3,4,5]
def n48_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,32,48),(5,9,41)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0x5555555555555555,7,[2,4,5,1,3],false) :=
  mkSlice (w := 0) n48_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s1 : SliceProp true n48_R n48_T (0xcccccccccccccccc,5,[0,4,5,2,3],false) :=
  mkSlice (w := 2) n48_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s2 : SliceProp true n48_R n48_T (0x5050505050505050,5,[4,5,1,3],false) :=
  mkSlice (w := 4) n48_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s3 : SliceProp true n48_R n48_T (0xff00ff00ff00ff00,7,[0,4,5,2,1],false) :=
  mkSlice (w := 8) n48_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s4 : SliceProp true n48_R n48_T (0xffff0000ffff0000,8,[0,2,1,5,3],false) :=
  mkSlice (w := 16) n48_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s5 : SliceProp true n48_R n48_T (0xffff,6,[0,2,1,3],false) :=
  mkSlice (w := 0) n48_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s6 : SliceProp true n48_R n48_T (0xffffffff00000000,8,[0,2,1,4,3],false) :=
  mkSlice (w := 32) n48_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s7 : SliceProp true n48_R n48_T (0x1111111111111111,5,[2,4,5,3],false) :=
  mkSlice (w := 0) n48_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s8 : SliceProp true n48_R n48_T (0x2222222222222222,6,[2,4,3,5],false) :=
  mkSlice (w := 1) n48_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s9 : SliceProp true n48_R n48_T (0xa5a5a5a5a5a5a5a5,7,[0,4,5,1,3],false) :=
  mkEqSlice (src := 0) (dst := 2) n48_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s10 : SliceProp true n48_R n48_T (0xa0a0a0a0a0a0a0a,6,[1,4,3,5],false) :=
  mkSlice (w := 1) n48_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s11 : SliceProp true n48_R n48_T (0xa0a0a0a0a0a0a0a0,5,[4,5,1,3],false) :=
  mkSlice (w := 5) n48_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s12 : SliceProp true n48_R n48_T (0xaa00aa00aa00aa00,5,[5,1,2,4],true) :=
  mkSlice (w := 9) n48_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s13 : SliceProp true n48_R n48_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n48_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s14 : SliceProp true n48_R n48_T (0xaaaa0000aaaa,6,[5,1,3,2],false) :=
  mkSlice (w := 1) n48_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s15 : SliceProp true n48_R n48_T (0x5555000055550000,6,[2,5,1,3],false) :=
  mkSlice (w := 16) n48_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s16 : SliceProp true n48_R n48_T (0xaaaa0000aaaa0000,6,[1,2,5,3],false) :=
  mkSlice (w := 17) n48_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s17 : SliceProp true n48_R n48_T (0xaaaa,4,[1,3,2],false) :=
  mkSlice (w := 1) n48_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s18 : SliceProp true n48_R n48_T (0x5555555500000000,6,[2,4,1,3],false) :=
  mkSlice (w := 32) n48_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s19 : SliceProp true n48_R n48_T (0xaaaaaaaa00000000,6,[1,2,4,3],false) :=
  mkSlice (w := 33) n48_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s20 : SliceProp true n48_R n48_T (0xc3c3c3c3c3c3c3c3,7,[0,4,1,5,3],false) :=
  mkEqSlice (src := 1) (dst := 2) n48_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s21 : SliceProp true n48_R n48_T (0x303030303030303,5,[0,4,5,3],false) :=
  mkSlice (w := 0) n48_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s22 : SliceProp true n48_R n48_T (0xc0c0c0c0c0c0c0c,4,[0,4,5,3],false) :=
  mkSlice (w := 2) n48_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s23 : SliceProp true n48_R n48_T (0x1010101010101010,4,[3,4,5],false) :=
  mkSlice (w := 4) n48_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s24 : SliceProp true n48_R n48_T (0xcc33cc33cc33cc33,6,[0,4,5,2,1],false) :=
  mkEqSlice (src := 1) (dst := 3) n48_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s25 : SliceProp true n48_R n48_T (0x3300330033003300,4,[2,0,4,5],false) :=
  mkSlice (w := 8) n48_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s26 : SliceProp true n48_R n48_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n48_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s27 : SliceProp true n48_R n48_T (0x3333000033330000,5,[0,2,5,3],false) :=
  mkSlice (w := 16) n48_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s28 : SliceProp true n48_R n48_T (0xcccc0000cccc0000,4,[0,2,5,3],false) :=
  mkSlice (w := 18) n48_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s29 : SliceProp true n48_R n48_T (0x1111111100000000,4,[2,4,3],false) :=
  mkSlice (w := 32) n48_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s30 : SliceProp true n48_R n48_T (0xcccccccc00000000,4,[0,2,4,3],false) :=
  mkSlice (w := 34) n48_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s31 : SliceProp true n48_R n48_T (0xf00ff00ff00ff00f,7,[0,4,5,1,2],false) :=
  mkEqSlice (src := 2) (dst := 3) n48_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s32 : SliceProp true n48_R n48_T (0xf0f00000f0f0000,5,[0,1,5,3],false) :=
  mkSlice (w := 16) n48_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s33 : SliceProp true n48_R n48_T (0x5050000050500000,4,[1,5,3],false) :=
  mkSlice (w := 20) n48_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s34 : SliceProp true n48_R n48_T (0xf0f0f0f00000000,4,[0,1,4,3],false) :=
  mkSlice (w := 32) n48_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s35 : SliceProp true n48_R n48_T (0x5050505000000000,4,[1,4,3],false) :=
  mkSlice (w := 36) n48_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s36 : SliceProp true n48_R n48_T (0xff0000ffff0000ff,7,[0,2,1,5,3],false) :=
  mkEqSlice (src := 3) (dst := 4) n48_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s37 : SliceProp true n48_R n48_T (0xff000000ff00,5,[0,5,2,1],false) :=
  mkSlice (w := 8) n48_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s38 : SliceProp true n48_R n48_T (0xff000000ff000000,4,[0,2,1,5],false) :=
  mkSlice (w := 24) n48_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s39 : SliceProp true n48_R n48_T (0xff00,3,[0,2,1],false) :=
  mkSlice (w := 8) n48_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s40 : SliceProp true n48_R n48_T (0xff00ff0000000000,5,[0,2,1,4],false) :=
  mkSlice (w := 40) n48_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s41 : SliceProp true n48_R n48_T (0xffff0000,6,[0,2,1,3],false) :=
  mkSlice (w := 16) n48_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s42 : SliceProp true n48_R n48_T (0xffff00000000,6,[0,2,1,3],false) :=
  mkSlice (w := 32) n48_B n32_B n32_L (by decide +kernel)
def n48_Z : List SliceD := [(0x5555555555555555,7,[2,4,5,1,3],false),(0xcccccccccccccccc,5,[0,4,5,2,3],false),(0x5050505050505050,5,[4,5,1,3],false),(0xff00ff00ff00ff00,7,[0,4,5,2,1],false),(0xffff0000ffff0000,8,[0,2,1,5,3],false),(0xffff,6,[0,2,1,3],false),(0xffffffff00000000,8,[0,2,1,4,3],false),(0x1111111111111111,5,[2,4,5,3],false),(0x2222222222222222,6,[2,4,3,5],false),(0xa5a5a5a5a5a5a5a5,7,[0,4,5,1,3],false),(0xa0a0a0a0a0a0a0a,6,[1,4,3,5],false),(0xa0a0a0a0a0a0a0a0,5,[4,5,1,3],false),(0xaa00aa00aa00aa00,5,[5,1,2,4],true),(0x5555,4,[2,1,3],false),(0xaaaa0000aaaa,6,[5,1,3,2],false),(0x5555000055550000,6,[2,5,1,3],false),(0xaaaa0000aaaa0000,6,[1,2,5,3],false),(0xaaaa,4,[1,3,2],false),(0x5555555500000000,6,[2,4,1,3],false),(0xaaaaaaaa00000000,6,[1,2,4,3],false),(0xc3c3c3c3c3c3c3c3,7,[0,4,1,5,3],false),(0x303030303030303,5,[0,4,5,3],false),(0xc0c0c0c0c0c0c0c,4,[0,4,5,3],false),(0x1010101010101010,4,[3,4,5],false),(0xcc33cc33cc33cc33,6,[0,4,5,2,1],false),(0x3300330033003300,4,[2,0,4,5],false),(0xcccc,3,[0,2,3],false),(0x3333000033330000,5,[0,2,5,3],false),(0xcccc0000cccc0000,4,[0,2,5,3],false),(0x1111111100000000,4,[2,4,3],false),(0xcccccccc00000000,4,[0,2,4,3],false),(0xf00ff00ff00ff00f,7,[0,4,5,1,2],false),(0xf0f00000f0f0000,5,[0,1,5,3],false),(0x5050000050500000,4,[1,5,3],false),(0xf0f0f0f00000000,4,[0,1,4,3],false),(0x5050505000000000,4,[1,4,3],false),(0xff0000ffff0000ff,7,[0,2,1,5,3],false),(0xff000000ff00,5,[0,5,2,1],false),(0xff000000ff000000,4,[0,2,1,5],false),(0xff00,3,[0,2,1],false),(0xff00ff0000000000,5,[0,2,1,4],false),(0xffff0000,6,[0,2,1,3],false),(0xffff00000000,6,[0,2,1,3],false)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n48_s0
  · exact n48_s1
  · exact n48_s2
  · exact n48_s3
  · exact n48_s4
  · exact n48_s5
  · exact n48_s6
  · exact n48_s7
  · exact n48_s8
  · exact n48_s9
  · exact n48_s10
  · exact n48_s11
  · exact n48_s12
  · exact n48_s13
  · exact n48_s14
  · exact n48_s15
  · exact n48_s16
  · exact n48_s17
  · exact n48_s18
  · exact n48_s19
  · exact n48_s20
  · exact n48_s21
  · exact n48_s22
  · exact n48_s23
  · exact n48_s24
  · exact n48_s25
  · exact n48_s26
  · exact n48_s27
  · exact n48_s28
  · exact n48_s29
  · exact n48_s30
  · exact n48_s31
  · exact n48_s32
  · exact n48_s33
  · exact n48_s34
  · exact n48_s35
  · exact n48_s36
  · exact n48_s37
  · exact n48_s38
  · exact n48_s39
  · exact n48_s40
  · exact n48_s41
  · exact n48_s42
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(22,[]),(30,[]),(28,[]),(25,[]),(1,[]),(7,[]),(21,[]),(26,[]),(40,[]),(34,[]),(38,[]),(12,[]),(16,[]),(0,[]),(4,[(3,2,4)]),(32,[]),(37,[]),(17,[]),(31,[]),(36,[]),(18,[]),(15,[]),(8,[]),(10,[]),(2,[]),(31,[(1,0,4)]),(40,[(1,0,1)]),(37,[(1,0,2)]),(17,[(2,1,2)]),(35,[]),(16,[(3,1,3)]),(19,[]),(3,[(2,0,3)]),(37,[(2,0,2)]),(18,[(3,2,3)]),(15,[(3,2,3)]),(33,[]),(3,[]),(23,[]),(6,[(3,2,4)]),(5,[]),(0,[(3,0,4)]),(5,[(3,1,3)]),(6,[]),(4,[]),(11,[]),(15,[(0,2,3)]),(18,[(0,2,3)]),(29,[]),(21,[(0,0,3)]),(18,[(1,2,3)]),(15,[(1,2,3)]),(15,[(0,0,2)]),(18,[(0,0,2)]),(7,[(3,0,3)]),(31,[(1,0,4),(0,3,5)]),(15,[(0,0,2),(3,0,3)]),(18,[(0,0,2),(3,0,3)]),(15,[(3,0,3),(0,0,2)]),(18,[(3,0,3),(0,0,2)]),(0,[(2,0,3)]),(15,[(2,0,2)]),(18,[(2,0,2)]),(15,[(3,0,3)]),(18,[(3,0,3)]),(15,[(0,0,3)]),(18,[(0,0,3)]),(31,[(1,0,4),(3,3,5)]),(16,[(1,0,3),(3,1,4)]),(16,[(1,0,3)]),(12,[(0,0,3)]),(22,[(0,1,2)]),(7,[(0,1,2)]),(23,[(0,1,2)]),(12,[(2,0,3)]),(7,[(3,1,2)]),(21,[(0,1,2)]),(19,[(3,0,3)]),(40,[(2,0,1)]),(10,[(0,1,3)]),(2,[(0,0,1)]),(21,[(3,1,2)]),(16,[(3,0,3)]),(2,[(3,0,1)]),(14,[(3,1,2)]),(17,[(0,1,2)]),(14,[(3,1,2),(0,2,3)]),(8,[(0,1,3)]),(14,[]),(21,[(2,0,2)]),(34,[(0,0,1)]),(21,[(0,1,2),(2,0,2)]),(32,[(1,0,2)]),(21,[(2,0,2),(0,1,2)]),(40,[(1,0,1),(0,2,4)]),(36,[(1,0,1)]),(31,[(1,0,4),(0,1,2)]),(8,[(0,0,2)]),(14,[(0,2,3)]),(19,[(0,1,3)]),(16,[(0,1,3)]),(14,[(2,2,3)]),(31,[(2,0,4)]),(31,[(2,0,4),(1,0,4)]),(31,[(0,1,2),(1,0,4)]),(0,[(0,1,2)]),(31,[(1,0,4),(3,1,2)]),(31,[(3,1,2),(1,0,4)]),(0,[(3,1,2)]),(23,[(3,1,2)]),(8,[(0,2,3)]),(10,[(0,2,3)]),(8,[(0,2,3),(0,1,3)]),(10,[(0,2,3),(0,1,3)]),(8,[(3,2,3)]),(10,[(3,2,3)]),(8,[(3,1,3)]),(9,[]),(10,[(3,0,2)]),(15,[(1,0,2)]),(18,[(1,0,2)]),(5,[(2,0,1)]),(18,[(3,0,2)]),(15,[(0,2,3),(1,0,4)]),(18,[(0,2,3),(1,0,4)]),(15,[(1,2,3),(3,0,4)]),(18,[(1,2,3),(3,0,4)]),(10,[(3,1,3)]),(15,[(2,2,3)]),(18,[(1,0,1)]),(36,[(2,0,1)]),(18,[(0,1,2)]),(18,[(2,1,2)]),(15,[(0,1,2)]),(15,[(2,1,2)]),(0,[(1,0,4)]),(18,[(1,0,3)]),(0,[(3,0,1)]),(18,[(3,0,1)]),(0,[(3,0,2)]),(31,[(2,0,4),(0,1,2)]),(15,[(1,1,3)]),(0,[(3,0,2),(0,1,2)]),(0,[(0,1,4)]),(18,[(0,1,3),(1,2,4)]),(18,[(0,1,3)]),(0,[(2,1,4)]),(0,[(0,2,4)]),(15,[(0,1,3)]),(15,[(0,1,3),(1,2,4)]),(15,[(3,1,2)]),(0,[(0,2,4),(0,1,2)]),(0,[(2,2,4)]),(15,[(2,1,3),(1,2,4)]),(15,[(2,1,3)]),(0,[(0,1,2),(1,3,5)]),(15,[(1,1,2)]),(32,[(1,1,2)]),(18,[(1,1,2)]),(33,[(1,0,1)]),(32,[(2,1,2)]),(18,[(3,1,2)]),(0,[(0,1,2),(1,0,5)]),(15,[(1,0,1)]),(29,[(1,0,1)]),(15,[(3,1,3)]),(13,[]),(35,[(1,0,1)]),(10,[(0,1,3),(1,0,4)]),(15,[(1,1,2),(1,0,1)]),(18,[(1,1,2),(1,0,1)]),(18,[(1,0,1),(1,1,2)]),(7,[(0,1,2),(1,0,4)]),(2,[(0,0,1),(1,2,4)]),(15,[(1,0,1),(1,1,2)]),(35,[(2,0,1)]),(18,[(2,0,1)]),(0,[(0,1,2),(2,0,5)]),(18,[(1,1,3)]),(0,[(0,1,2),(1,4,5)]),(18,[(3,1,3)]),(0,[(0,1,2),(2,4,5)]),(31,[(3,0,4)]),(39,[]),(1,[(0,1,2)]),(31,[(0,3,4),(1,0,5)]),(19,[(3,1,3)]),(27,[]),(36,[(0,3,4)]),(30,[(1,1,2)]),(40,[(1,1,3)]),(31,[(0,3,4)]),(29,[(3,0,2)]),(27,[(3,1,3)]),(29,[(3,0,2),(1,1,3)]),(31,[(0,3,4),(0,1,2)]),(8,[(3,0,2),(0,1,3)]),(7,[(3,0,3),(0,1,2)]),(5,[(3,1,2)]),(5,[(0,1,2)]),(42,[]),(32,[(1,1,3)]),(36,[(0,1,2)]),(41,[(0,1,2)]),(41,[]),(18,[(0,0,2),(1,1,4)]),(15,[(0,0,2),(1,1,4)]),(6,[(2,1,2)]),(8,[(0,1,3),(1,0,4)]),(19,[(0,0,1),(1,2,4)]),(35,[(3,0,1)]),(18,[(0,0,2),(1,0,1)]),(16,[(0,0,1)]),(3,[(1,3,4)]),(40,[(1,0,3)]),(31,[(0,1,2)]),(31,[(3,1,2)]),(36,[(1,1,2)]),(11,[(0,0,1)]),(41,[(1,1,2)]),(11,[(3,0,1)]),(5,[(3,1,2),(2,3,4)]),(20,[]),(7,[(0,0,3)]),(8,[(0,0,2),(0,1,3)]),(7,[(0,0,3),(0,1,2)]),(31,[(2,3,4)]),(36,[(3,1,2)]),(41,[(3,1,2)]),(20,[(0,1,3)]),(7,[(0,1,2),(2,0,4)]),(15,[(3,0,2)]),(3,[(2,3,4)]),(6,[(2,1,2),(2,4,5)]),(8,[(3,0,2)]),(36,[(2,1,2)]),(42,[(2,1,2)]),(18,[(2,0,2),(1,1,4)]),(19,[(3,0,1)]),(0,[(2,0,3),(0,1,2)]),(14,[(3,1,3)]),(1,[(0,1,2),(1,3,5)]),(28,[(1,1,2)]),(18,[(2,0,2),(1,0,1)]),(16,[(3,0,1)]),(8,[(0,1,2)]),(5,[(0,2,3)]),(41,[(0,2,3)]),(16,[(0,0,3)]),(4,[(1,2,4)]),(18,[(1,2,3),(0,0,4)]),(0,[(0,0,2)]),(0,[(3,0,4),(1,3,5)]),(21,[(2,1,3)]),(24,[]),(0,[(0,0,4)]),(5,[(0,1,3)]),(0,[(0,0,1)]),(41,[(3,2,3)]),(32,[(2,0,2)]),(42,[(3,2,3)]),(18,[(1,0,1),(0,3,4)]),(2,[(2,0,2)]),(0,[(0,1,2),(3,0,4)]),(0,[(0,0,4),(0,1,2)]),(0,[(1,0,4),(0,1,2)]),(0,[(2,0,4)]),(0,[(2,0,4),(0,1,2)]),(15,[(3,0,3),(1,2,4)]),(2,[(2,1,2)]),(0,[(3,0,4),(0,1,2)]),(6,[(0,1,4)]),(40,[(2,0,3)]),(42,[(0,1,3)]),(27,[(1,1,2)]),(29,[(0,0,2)]),(40,[(2,2,3)]),(18,[(1,0,3),(3,2,4)]),(15,[(1,0,3),(3,2,4)]),(15,[(1,0,3)]),(18,[(2,0,3)]),(15,[(2,0,3)]),(18,[(3,0,3),(1,2,4)]),(31,[(0,1,4)]),(18,[(3,0,3),(1,1,4)]),(15,[(3,0,3),(1,1,4)]),(41,[(3,1,3)]),(41,[(3,1,3),(2,2,4)]),(2,[(0,0,1),(2,2,4)]),(31,[(0,1,2),(2,3,5)]),(31,[(0,1,2),(1,0,5)]),(5,[(3,1,3),(2,2,4)]),(31,[(0,1,2),(1,3,5)]),(31,[(0,1,2),(2,4,5)]),(37,[(1,1,2)]),(14,[(0,1,2)]),(15,[(1,1,2),(0,0,4)]),(15,[(2,0,1),(3,2,4)]),(42,[(0,2,3)]),(15,[(1,0,1),(0,3,4)]),(41,[(0,1,3)]),(15,[(2,0,1)]),(14,[(0,1,3)]),(18,[(1,1,2),(0,0,4)]),(42,[(0,1,2)]),(18,[(2,0,1),(3,2,4)]),(18,[(1,0,1),(3,2,4)]),(18,[(1,0,1),(2,0,1)]),(18,[(2,0,1),(1,0,1)]),(18,[(1,0,1),(0,2,4)]),(42,[(3,1,3)]),(42,[(1,1,2)]),(29,[(2,0,1)])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[[]],[3,6,7,9,11,12,13,19,22,23,25,27,28,29,35,38,39,43,44,45,48,49,50,51,52,53,54,55],[0,1,2,4,5,8,10,14,15,16,17,18,20,21,24,26,30,31,32,33,34,36,37,40,41,42,46,47,56,57,58,59,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [8,64,0x80,0x200,0x800,0x1000,0x2000,0x80000,0x400000,0x800000,0x2000000,0x8000000,0x10000000,0x20000000,0x800000000,0x4000000000,0x8000000000,0x80000000000,0x100000000000,0x200000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000]
def n48_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x4000,0x8000,0x10000,0x20000,0x40000,0x100000,0x200000,0x1000000,0x4000000,0x40000000,0x80000000,0x100000000,0x200000000,0x400000000,0x1000000000,0x2000000000,0x10000000000,0x20000000000,0x40000000000,0x400000000000,0x800000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n48_C16 := toC16 n48_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 313 313 68719476735 28 36 68719476736 0x1000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n48_PM n48_QM n48_C16 [] := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_h : List Nat := [7,17,5,0,11,8,6,4,16,15,1,3,0xb7,9,2,20,40,24,71,29,21,72,26,33,13,0xb8,76,48,38,12,80]
def n48_d4 := [[A,V,GP,HL,HX],[D,U,CQ,HP,HX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l4 : LevelN true n48_T 4 n48_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n48_cfg (LevelN_nil true n48_T 3) rfl rfl (by decide +kernel)
def n48_x4 := toC16 n48_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len4 : 2 = n48_d4.length := by decide +kernel
def n48_d5 := [[BB,DL,EI,FT,GO,GZ],[DD,DL,EI,GP,GZ],[AH,DD,DL,GP,GZ],[DF,DL,EI,FT,GP,GZ],[AH,DF,DL,FT,GP,GZ],[DL,EU,GP,HB,HF,HX],[BB,DL,GP,HB,HP,HX],[AA,EU,GP,HF,HL,HX],[H,AA,DL,GP,HF,HX],[AA,BB,GP,HL,HP,HX],[AA,GJ,GP,HL,HP,HX],[D,AA,GP,HL,HP,HX],[BO,CQ,GP,HL,HP,HX],[AH,CQ,DL,GO,GP,HI],[CQ,DL,GP,HD,HI,HX],[CQ,DL,GP,HI,HN,HX],[CQ,DL,GM,GP,HI,HX],[CQ,EU,GP,HL,HR,HX],[H,CQ,DL,GP,HR,HX],[CQ,DL,GP,HC,HO,HX],[AE,CQ,GP,HL,HO,HX],[CC,DL,EO,GP,GZ],[H,CO,DL,GP,HF,HX],[CQ,DQ,GP,HL,HP,HX],[A,BB,GP,HL,HP,HX],[BB,CQ,GM,HL,HP,HX],[H,CQ,DL,DQ,GP,HX],[DL,EI,FL,GP,GZ],[CQ,DF,DV,EU,GP,GZ],[B,EU,GP,HL,HO,HX],[AO,CQ,GP,HL,HO,HX],[AQ,CQ,GP,HL,HP,HX],[BD,CQ,GP,HL,HP,HX],[AJ,CQ,GP,HL,HP,HX],[CQ,GK,GP,HL,HP,HX],[A,GJ,GP,HL,HP,HX],[A,D,GP,HL,HP,HX],[CQ,GI,GP,HL,HP,HX],[V,CQ,GP,HL,HP,HX],[CQ,GP,HJ,HL,HP,HX],[D,CQ,GM,HL,HP,HX],[U,CQ,GP,HL,HP,HX],[CQ,GM,GP,HI,HL,HX],[E,CQ,GP,HL,HP,HX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l5 : LevelN true n48_T 5 n48_d5 :=
  levelStep_fast (nl := 2) (nx := n48_x4) (hintWords 512 56 [0x55045e4bd548448e470381d70070391c8e4723a9d4ebd0391c8e115511c8e4723a04225c0e070381c2f070381c2391c3a1d2395438472e91cba5c2391c8e5b,0x5e956740723ab6745653ab5e4bd5484672075eaa422075eaa422aa08845553956af40ebd03af5e44723884365d2e11caa1c239548e5d2391cb647239594ead,0x2f5e4a7]) n48_cfg n48_l4 n48_len4 rfl (by decide +kernel)
def n48_x5 := toC16 n48_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len5 : 44 = n48_d5.length := by decide +kernel
def n48_d6_0 := [[AH,DC,FM,HA,HX],[DL,EU,FO,GP,GZ,HX],[M,DL,EU,FO,GP,HX],[BB,DL,EI,FT,GO,HA,HX],[BB,DL,EI,FT,GP,GZ,HX],[M,BB,DL,EI,FT,GP,HX],[AH,BB,DL,FT,GP,GZ,HX],[M,AH,BB,DL,FT,GP,HX],[BB,DL,EU,FT,GO,GP,GZ],[DD,DL,EI,GP,HA,HX],[AH,DD,DL,GP,HA,HX],[DD,DL,EU,GP,GZ],[DF,DL,EI,FT,GP,HA,HX],[AH,DF,DL,FT,GP,HA,HX],[DF,DL,EU,FT,GP,GZ],[BL,DL,EI,FT,GP,GZ],[AH,BL,DL,FT,GP,GZ],[DL,EI,FT,GO,GP,GZ],[AH,DL,FT,GO,GP,GZ],[DL,EJ,EU,FT,GP,GZ],[DL,EU,FT,GP,GU,GZ],[AA,DE,EU,GP,GT,HA,HX],[AA,BB,DL,EU,GO,GP,GZ],[AA,DL,EU,GP,HA,HF,HX],[BB,DL,EU,GP,GZ,HB,HX],[AA,DL,EU,GP,GZ,HF,HX],[D,AA,DL,EU,GP,GZ,HX],[AA,BB,EU,GP,GZ,HL,HX],[AA,BB,DL,GP,GZ,HP,HX],[H,AA,BB,DL,GP,GZ,HX],[AA,DL,EJ,EU,GP,GZ],[AA,DL,EU,GP,GU,GZ],[AA,DL,EU,GJ,GP,HA,HX],[AA,EU,GJ,GP,HA,HL,HX],[DL,GP,HB,HP,HX],[AA,DL,GP,HL,HP,HX],[AA,DL,EU,GJ,GP,GZ,HX],[AA,GP,HL,HP,HX],[AA,EU,GJ,GP,GZ,HL,HX],[D,AA,EU,GP,GZ,HL,HX],[AA,BK,DL,EU,GP,GZ,HX],[BO,CQ,EU,GP,GT,HA,HX],[BN,BO,CQ,DL,EU,GP,GZ],[BO,CQ,DL,EU,GO,GP,GZ],[E,CQ,DL,EU,GP,HA,HX],[BO,CQ,EU,GP,HA,HL,HX],[CQ,DL,EU,GP,GZ,HG,HX],[E,CQ,DL,EU,GP,GZ,HX],[BO,CQ,EU,GP,GZ,HL,HX],[BO,CQ,DL,GP,GZ,HP,HX],[AH,CQ,CX,GP,GT,HA,HX],[AH,CQ,CX,DL,GO,GP,GZ],[CQ,CX,DL,GP,HA,HD,HX],[AH,CQ,DL,GP,HA,HI,HX],[AH,CQ,CX,GP,HA,HL,HX],[CQ,CX,DL,GP,GZ,HD,HX],[AH,CQ,DL,GP,GZ,HI,HX],[AH,CQ,DL,GP,HI,HX],[AH,CQ,CX,GP,GZ,HL,HX],[CQ,DL,EU,GO,GP,HI],[CQ,DL,EU,GI,GP,HA,HX],[CQ,EU,GP,HI,HL,HX],[CQ,DL,GP,HI,HP,HX],[CQ,DL,EU,GP,HI,HU,HX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l6_0 : LevelN true n48_T 6 n48_d6_0 :=
  levelStep_fast (nl := 44) (nx := n48_x5) (hintWords 512 56 [0xd0688c480d0688e470d86c341a231183c1c0e0703a1c0582c160b0582c160b0e0c43a310e0c43c31058c416311b8dc6e371b8dc6e371b8dc6e371b8dc6e37,0x2f07000000e874aa559d154aa0000070005a0000000002cce48e472386839392391e72090d068944b0d068341a25128341b0d06c341a0d118364624868361b,0x88442247088448f3b0e91c3b3a2391c225d0891cba472e91cba472391c8e110884422112e84422110891c9011088448e5b0891c8e112d870393b0e070bc5e,0x30180aa552395438472a91c9847239308e4c9e11e74552391c8e472391c8e1108844233d9e0445e110891c8e110884422472384422602811c8f3d9e0442211,0x2306c340f0d024121b230688c1a2306c361a0e98034462706c37390d11c8e4623070381c0e070381c0e03c393d0e4ec381c0e070341a0e0708e470e1203a1d,0x8844221104844c0600482412110482422600484412090482412110884422500491c8e1b0d03c341a0d06c8c1a230688c1b0d87034462306c361a0e868c01a,0xa1204233fa111c8e4ea011c8e4707d0491409f4fc281110cf81e090291c8e47000448e470d04422470891c22502391c8e470d11c22470891c8e47238688e11,0x524fc4221520013e00330012c47239388e792391cf2472391c8e4e191e48e4823844221104940120904a35180904824f2792391c84790484490092391c4341,0x1088548ac562a822ab55aa952aa54a8c228140a042211512890279089e54411108850281109e42221280843a21530854c7908a05028108874a0500ea9948a6,0x10a9c434410d0c22a954aa95211552a952110888556ae55ab9542110aa422090494042a95503c8e47088254eaa3c9e42247552a9544708a9d5aad538844342,0x782c39460411a8abe03d140207008080207008040e090091c8f442391e80114f50d50a75484554aa550455c1155aad561153ab55aa710aa954213c84442ad,0x38ab55aa76391c8e0753a9c0e30381209030383359aa70e03d4ea7a33014ead53b158aa7622b55aad56a9e900904af57a0f6029c8ca76229e8ec2a3874381c,0x568418ebd562b14ea753b415aad2391c049d5381c904853b1d5aad56af57aad03af420c70829d50482412090a72ba9d4e000001c08050583c1e090481d8f46,0x483c12a70483d5a0707a9c0ebd5ea9d8ea7a4b1d4ebd56ab57abd]) n48_cfg n48_l5 n48_len5 rfl (by decide +kernel)
def n48_d6_1 := [[L,CQ,DL,EU,GP,HI,HX],[CQ,DL,EU,GI,GP,GZ,HX],[CQ,DL,EU,GI,GP,HI,HX],[CQ,DL,EU,GP,HI,HW,HX],[E,CQ,DL,EU,GP,HI,HX],[S,CQ,DL,EU,GP,HI,HX],[CQ,CX,GP,HL,HP,HX],[CQ,CX,DL,GM,GP,GZ,HX],[BR,CQ,DL,EU,GP,GZ,HX],[CQ,DL,EU,FU,GO,GP,GZ],[CQ,EU,FU,GP,HA,HL,HX],[CQ,DL,EU,GP,HA,HS,HX],[DL,EU,FU,GP,GZ,HH,HX],[CQ,EU,FU,GP,GZ,HL,HX],[CQ,DL,EU,GP,GZ,HS,HX],[J,CQ,EU,GP,HL,HX],[J,CQ,DL,EU,GP,HU,HX],[CQ,DL,EU,FE,GO,GP,GZ],[CQ,DL,EU,FE,GO,GZ],[CQ,EU,FE,GP,GZ,HL,HX],[H,CQ,DL,FE,GP,GZ,HX],[CQ,DL,EU,GP,GZ,HR,HX],[I,CQ,DL,EU,GP,GZ,HX],[AE,CQ,DL,EI,GO,GP,GZ],[AE,CQ,DL,GP,HA,HO,HX],[CQ,DL,EI,GP,GZ,HC,HX],[AE,CQ,EI,GP,GZ,HL,HX],[AE,CQ,DL,GP,GZ,HO,HX],[CQ,DL,EU,GF,GP,HA,HX],[CQ,DL,EU,GF,GP,GZ,HX],[AE,CQ,DL,GG,GP,GZ,HX],[CQ,DL,EU,FI,GP,GZ,HX],[CQ,DU,EU,GP,GT,HA,HX],[CQ,DL,DU,EU,GO,GP,GZ],[CQ,DU,EU,GP,HA,HL,HX],[CQ,DL,EU,GP,HA,HM,HX],[CQ,DU,EU,GP,GZ,HL,HX],[CQ,DL,EU,GP,GZ,HM,HX],[CQ,EU,GP,HE,HL,HX],[AX,CQ,GP,HL,HP,HX],[CQ,DL,GP,HK,HP,HX],[CQ,DE,GP,HL,HP,HX],[CC,DL,EO,GP,HA,HX],[CC,DL,EU,GP,GV,GZ],[BL,CQ,DL,EO,GP,GZ],[AL,BL,CQ,DL,GP,GZ],[CQ,DL,EP,EU,GP,GZ],[CQ,DB,DL,GP,HA,HX],[BB,CE,DL,EU,GP,GZ],[BB,CC,DL,EU,GP,GZ],[BB,CQ,DL,EI,EU,GO,GZ],[AW,CQ,DL,EU,GP,GZ],[BB,CQ,DL,EJ,EU,GP,GZ],[CQ,EU,GP,HF,HL,HX],[H,CQ,DL,EU,GP,HF,HX],[H,CQ,DL,GP,HF,HX],[AN,BB,DL,EU,GP,GZ,HX],[BB,CQ,EU,GP,HL,HP,HX],[BB,CQ,GP,HL,HP,HX],[CQ,DL,DQ,EU,GP,GZ,HX],[H,BB,CQ,DL,GP,HP,HX],[BB,CQ,DL,EU,GM,GZ,HX],[CQ,DL,DQ,GP,GZ,HP,HX],[A,BB,DL,GP,GZ,HP,HX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l6_1 : LevelN true n48_T 6 n48_d6_1 :=
  levelStep_fast (nl := 44) (nx := n48_x5) (hintZip n48_h 608 (hintWords 32 102 [0x1ad0540cb94aa80007280af83eac95406cfe0ffff297fe107fffffc0007fff633fffffe1fffe1f87ff6b7f5fd7ed4ffed4fdbf6b7f5fd7ff5340aaffed4b7ed,0x3f9cb9ca5294a0014a5000802140003ff503ffffd4072940fca40fa9aa19ffffebfa64bf29481faffff94bff94bffffd45ffffffffff9ce5207d59ca8005294a,0x2b9aca4e77d4e18fffffd08083fffffe0fffff633fffffff0fc3fffc1ff81bf423fffb108fb19fffffffffffffc1f07fe1ffffffffffffffffffecffffff843f,0x335cb94d035c06a94d68019c800d681a0c801903339cfbf9ce41296652966400640094b2066732ce7ffce739064196481eccb39fe640ce739cb33990001cd739,0x3e05672ec8540529405280a07d40fff39cc800c80129641fce659cd72adfff20032cce72004a40c8335ccb32ce735cd7320032cce72004a40c8335ccb32ce735,0x3ff0ffe0fffe1ffeb297fc0fb940afffffffe047ffff83ffffffff87ffffffffffff47fff0fc1fffe52fffffffc20924004025200180f801f07bff97fdf]) (hintWords 512 56 [0xa5b7694a76eb75badd6bb5dbadd6eb7414a76b524aa9d56a9d8ec75eaa97aa76334a8aa4562b14ea75529d52a454b1d8ec768a9d7aa763b1d8ed1051198ea7,0x522f57aac5629092f25ebc5e2bd5eaf57aa753af57abd552f57abd63af57abd5eaf492bd5eaa952bd5eaf57a4924924924924b74154da653698dd6ed2e94dd,0x5eaf57b422a2b550bd56af515048253ca904a09515b402a3da72dd62d39c34ea73d948f6523d97aaa5ea9092ad56a917abd562b1484954aa5eca47b29148f6,0xa8a067f535f541445682d4ea646792f5e2f15ed497abd5ed44a8bd552f5e2bd5ebc6a0bd56af57abd5eaf57aa9])) n48_cfg n48_l5 n48_len5 rfl (by decide +kernel)
def n48_d6_2 := [[BB,CQ,DL,GM,GZ,HP,HX],[BF,CQ,DL,EU,GP,GZ,HX],[H,BF,CQ,DL,GP,GZ,HX],[H,BB,CO,DL,GP,GZ,HX],[DL,EI,FL,GP,HA,HX],[DL,EU,FL,GP,GZ],[CC,DL,EI,EU,GP,GZ],[P,CC,DL,EU,GP,GZ],[CQ,DL,EI,FJ,GP,GZ],[CQ,DL,EU,FD,GP,GZ],[CQ,DF,DL,EI,EU,GP,GZ],[CQ,DF,DV,EU,GP,HA,HX],[AH,CQ,DF,DL,EU,GP,GZ],[BL,CQ,DV,EU,GP,GZ],[B,DL,EU,GP,HA,HO,HX],[CQ,DL,EU,GP,HL,HO,HX],[AQ,CQ,DL,EU,GP,GZ,HX],[CQ,DL,EI,GP,HL,HP,HX],[CQ,EU,GP,HL,HO,HX],[AQ,CQ,EU,GP,GZ,HL,HX],[CQ,EI,GP,HL,HP,HX],[AO,CQ,EI,GP,GZ,HL,HX],[B,DL,EU,GP,GZ,HO,HX],[CQ,DL,EU,EY,GP,HA,HX],[CQ,EU,EY,GP,HA,HL,HX],[AH,CQ,ES,GP,HA,HL,HX],[G,CQ,EU,GP,HD,HX],[CQ,DL,EU,EY,GP,GZ,HX],[CQ,EU,EY,GP,GZ,HL,HX],[AH,CQ,ES,GP,GZ,HL,HX],[CQ,DL,EU,FW,GP,GZ],[AJ,CQ,EU,GP,HA,HL,HX],[CQ,EU,GN,GP,HA,HL,HX],[CQ,EU,GK,GP,HA,HL,HX],[G,CQ,EU,GJ,GP,HL,HX],[CQ,DL,ES,GP,HL,HP,HX],[A,DL,GP,HL,HP,HX],[CQ,DJ,GP,HL,HP,HX],[BJ,CQ,GP,HL,HP,HX],[CQ,DL,GJ,GP,HL,HP,HX],[CQ,DL,GM,GP,HL,HP,HX],[CQ,DL,GP,HI,HL,HP,HX],[CQ,ES,GP,HL,HP,HX],[C,CQ,GP,HL,HP,HX],[CQ,EU,GJ,GP,HL,HP,HX],[D,CQ,EU,GP,HL,HP,HX],[A,GP,HL,HP,HX],[CQ,GJ,GP,HL,HP,HX],[D,CQ,GP,HL,HP,HX],[CQ,GM,GP,HL,HP,HX],[CQ,GP,HI,HL,HP,HX],[AJ,CQ,EU,GP,GZ,HL,HX],[CQ,EU,GN,GP,GZ,HL,HX],[CQ,EU,GK,GP,GZ,HL,HX],[CQ,EK,EU,GP,GZ,HL,HX],[CQ,DL,DM,GP,HP,HX],[BD,CQ,DL,GP,GZ,HP,HX],[CQ,DJ,DL,GM,GP,GZ,HX],[CQ,DI,DL,GG,GP,GZ,HX],[H,BE,CQ,DL,GP,GZ,HX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l6_2 : LevelN true n48_T 6 n48_d6_2 :=
  levelStep_fast (nl := 44) (nx := n48_x5) (hintWords 512 56 [0x285508e48241208e11240448e48239208e480891c9047089208e482391c90472a956a8552a870005500000b2000011c8e21a791c8e072811c8e09a915a0a50,0x5b91c0e478011e0e472391cba472391d70475c11cba5c2391ea8472a91c9047240448e1123844221108844221108844ba110884422110891c221123940a047,0x2391c8e4c23c00a0472391c98475c2e0a0da2391c8e4723add6e472391d6e475badc8e470391d6e475b91c8e4723ae17047241208e47088448e47239408e47,0x23ae170b803d5570b85c1408eb8042e170b85c14218b85c2e16f3d1855570d7aaaddaeb79e0bc224707b5c8e472811c8eb823c008eb85c141b448239208e47,0x804440eb7080402157542dd6f1180558c45554188c4550481d7a47239317aa45ea9154112391c02095e91c8e48a6aa0c4211082c36470381d70b85c01c0e47,0x2313c3757262755a47239315010080440f005eaa97aa703add6f585eaf5501056ab55aa75384554a754844c41154d608e472401c049d8881c8e47240c02010,0x381d70b8242e0904723a9c39232481c02a70380646490081e4211038a820109048020b75bade41200e2bccaaf0e0a95e0700abd841c8fc7c09030a0849f56,0x552a954aa08a9d5aad5388443511088548ac5604422ab55aa952aa5481d7a4723af55abd63aa8220700bd80eb85c2dc8e075c11d70b803ae170b75c2e17047,0x5eaa952bd5e84422bd5eab55ac753a9d8e1103b1d7aaa5ea9c0ebd5eb19a5595badd48ac5629d4e115529d52115204552a9550455cab08a9d4eaa3c9e42279,0xa4a9c0ebd8029d4f52082f548bd5218954115e81d7af6952f57abd5baf420f25ebc5e2bd5eaf40ebd03a9d4e115eaf57aaa5eaf57ac75eaf57abd5e9257ab7,0x54af57a1108af57a9d5691c8ea7638440ec75eaa97aa70381c0ead56d696eb7542b55aa75384554a7548465c115483d4ebd5ebc97ac753af57abd56b1d5411,0x5481d7b442a11c8ea856aa17aad5e84554f6952b550ad5450e4ef25ebc5e24c5eaf57abd03af40ea753af55a115eaf57aaa5eaf57ac75eaf57b5b5eadd7aaa,0x5eaf654f6ae49c22a908aa55211552a954115704556ab558454ead56a9c42aa55084f21110ab442a710d74435c08aa552aa54844221108aad5cab572a84221,0x5e81c21615eadd7abd5e81eba545eaa97af15e8457af1b02f55abd5eaf420bd54af422bd7b4a9ed2a080416ebd5eadc22077b2f554bd9501ebead56d796eb7,0x8aa55aad8029d4f6353c002010082dd5a105bd84201103c017aaa5ea9c0eb75bd897abdaf0415aad569554e625395420ad08aa94ea90898822a9792f5e2f1,0x6ea9c8e4703d280207ad8040e0153d68020756ab58ea75eab55abd0881d8ebd552f54e075eaf55aad53b1d4f635bd916f5e56ab54ea756ab422aa53aa4232e,0x1ba472381e96070ed240e55acaf80ef25eaf40e115ebc5e2bd5e931e2f15e9317abd5e81da4d2]) n48_cfg n48_l5 n48_len5 rfl (by decide +kernel)
def n48_d6 : List (List Nat) := (n48_d6_0 ++ (n48_d6_1 ++ n48_d6_2))
theorem n48_l6 : LevelN true n48_T 6 n48_d6 := (LevelN_append n48_l6_0 (LevelN_append n48_l6_1 n48_l6_2))
def n48_x6 := toC16 n48_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len6 : 188 = n48_d6.length := by decide +kernel
def n48_d7_0 := [[AH,DL,FT,GP,HA,HX],[AA,BB,DL,EU,GP,HA,HX],[CQ,DL,EA,EU,GP,HA,HX],[BB,BZ,CQ,DL,EU,GP,HA,HX],[CJ,DC,EU,GP,HA,HX],[DL,EW,FT,GP,HA,HX],[AH,CQ,DC,GP,HA,HX],[AH,DC,FT,GP,HA,HX],[DC,EU,FM,GP,HA,HX],[AH,AY,FT,GP,HA,HX],[AL,DL,FT,GP,HA,HX],[DL,EU,FO,GP,HA,HX],[DL,EU,FT,GP,GV,GZ,HX],[M,DL,EU,FT,GP,GV,HX],[BB,DL,DS,EU,FT,GP,HA,HX],[BB,DL,EI,FT,GP,HA,HX],[AH,BB,DL,FT,GP,HA,HX],[BB,DL,EU,FT,GO,GP,HA,HX],[BB,DL,EU,FT,GP,GZ,HX],[M,BB,DL,EU,FT,GP,HX],[DD,DL,EU,GP,HA,HX],[DF,DL,EU,FT,GP,HA,HX],[BL,DL,EI,FT,GP,HA,HX],[AH,BL,DL,FT,GP,HA,HX],[BL,DL,EU,FT,GP,GZ],[DL,EI,FT,GO,GP,HA,HX],[DL,EI,FT,GP,GZ,HX],[M,DL,EI,FT,GP,HX],[AH,DL,FM,FT,HA,HX],[Q,AH,DL,FT,HA,HX],[AH,DL,FT,GO,GP,HA,HX],[AH,DL,FT,GP,GZ,HX],[M,AH,DL,FT,GP,HX],[DL,EJ,EU,FT,GP,HA,HX],[AP,DL,EU,FT,GP,GZ],[DL,EU,FT,GP,GU,HA,HX],[DL,EU,FT,GO,GP,GZ],[DL,DT,EU,FT,GP,HA,HX],[DL,FA,FT,GP,HA,HX],[AA,DL,EU,FE,GP,HA,HX],[AA,DL,FX,GP,HA,HX],[AA,DE,DL,EU,GE,GP,HA,HX],[AA,AL,DL,GP,HA,HX],[AA,DL,EU,GP,GV,GZ,HX],[M,AA,DL,EU,GP,GV,HX],[AA,BB,DL,DP,EU,GP,HA,HX],[AA,BB,DL,DS,EU,GP,HA,HX],[AA,BB,DL,EU,GE,GP,HA,HX],[AA,BB,DL,EU,GO,GP,HA,HX],[AA,BB,DL,EU,GP,GZ,HA,HX],[AA,BB,DL,EU,GP,GZ,HX],[M,AA,BB,DL,EU,GP,HX],[AA,BG,DL,EU,GP,HA,HX],[AA,DG,DL,EU,GP,HA,HX],[AA,BC,DL,EU,GP,HA,HX],[AA,BL,DL,EU,GP,GZ],[AA,DL,EJ,EU,GP,HA,HX],[AA,AP,DL,EU,GP,GZ],[AA,DL,EU,GP,GT,HA,HX],[AA,DL,DR,EU,GP,HA,HX],[AA,DL,EU,GP,GU,HA,HX],[AA,DL,EU,GO,GP,GZ],[AA,DL,DT,EU,GP,HA,HX],[AA,DL,EU,GP,HA,HL,HX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l7_0 : LevelN true n48_T 7 n48_d7_0 :=
  levelStep_fast (nl := 188) (nx := n48_x6) (hintZip n48_h 2999 (hintWords 32 102 [0xe239c4717fe218c611b4771a46218c6318c6310c421fd36b4ff6b5ad625884b58842109f25adfffed637cc9312d631086210dfb5bfffffe6ffc9ffd85ffffff,0x210fc2b22c8b22c81fffe1fffe422d64f8962589625ad6b5896258842208421084410842110425884212d6759d67728ea3a8ee3b8eb388e519ce339c4738c65,0x3e422d64fae3f27d7fffffffffe63197f8affff93ffa7ed67fed6b5ac4b1096b1084213ffb5884fdadffd29fffed63104217c5617c541105611082210511445f,0x27f210842108424c8421084213ff2109f2109f34cdf37cc4310c4e13ff8ffff8fcc63109ff905ff9bf1ffffffcfeb22c8b22c9f5fd7f5fd6b5ad648fc84f93e4,0x3fffc7e489084f909f8fe3fe8421f848421024210840909f210842108421081fc7e1fc7ff2449f2109f2089f2109f0fe7f0ffbff93e427fe4f909fffffffffff,0x96b108421096b107619866198761988330c861d8711c47f30ec3f9083210628906318fffffe7f21084210842108421084f9084213f39ffffffc842109c27ff1,0x2d6ffe52ffedfb5adafffffb5bffb5ad6b12c425ac42108425ac4e0ec3f8fe32107620c8220c8420c761fc7f1fc83b0c9f20fe327c6318fffb5a7fb5ad6b12c4,0x7f1a4661906418c6318c631b6cd6dad60dbf6b7edffdbedb26cdb5bffb7ed6b7fffb7ff6b26dfb3db6686d6b7edfb5ad6b7fff0dbf6b7edffdbff9dbcdb7ecd,0x3f297ff6d5b5ff85ed9342197ffffeb5ffffedf79b6b7ff6186c21d87ff9096358c427ed6ffd29f98c4ffc96b0c6417386ff3fff93e4f90641d86318cc31fc6d,0x361184611fe639fc630fc23f8fe3f8fe3f8c6318421f84210842108c410847f08c61ffffffdbf6fffe16b43fffffffb7ff6dadfffd3f4fffffffffffffffffff,0x3ff9fffffffe31fc7f1b46318cc61fc691fc761ffe31908318c6318c610fc21087ff0fc63084cd68bff4fc630fc811fe2310c62084210fc21084210842108423,0x2410cbf394ff20bc320e832d4b52d065a9075294a5a4c82197c320865f08432084329065e949e197ffffffffb1ac6ffcc6fa53ffdadffffe4213ffb5863f8a73,0x3ff6b7ed6ffedffdb39cffffffedfb75ffebffd7ed6d7ffafff4dd69b6b7edfb35b6b5ac9b7dadb13f6b13f6b4fe3b0c9ffd8761988408421084210842108421,0x3ffffffffffffffff66b6df6b7ffb5bed6b5bf4a7e94fdadffed6ffffffffedffdbf4a529b26c94ffe96a52dfa53f4a536fb5bfb5bf6fffed6fffffffffffed6,0x3fffffe42108427ed6ffff1f93f6fc7f1fdad6b12c4b7fe4258968909fffff3f9084210842108421084213e4fce7ffffff2108427c9c2108427fffffffffffff,0x3f69dbfffffffffed6fce7ffce7ffdadfffe7ffcfff9cdfefdbff9fe7fb5bf6fdad6b5ad64dbf6b589fb589fb58c427ed699ad6fd89ffdad3f92d62108427ed6,0x22d1886db5ad6fdadfffed6ffff6b7ff6b7fffffffffdadf4a534ffedfffffffcffffdac9fffe9fa7e9fa7ffffff69dadfb5bf6ffe76b4fffffe7fffe76b4fff,0x216fbcdf7da178421d043afebfa087410e9bed6bed6a521687ed0b4210b42d085e16b421fb74d6fda16b4216b7ff6b5a16b5ad1fda96fda1691a36b5a61b421,0x3ff9dadff8436f5821787e10843ffdadf086dfb0421ffc21fce7fb5bf608da3b0d23f8863b10630c46318cc31d86118ec118c63b0c210842108421084210842d,0x44b10840dac1f843f25ac421084212318c42120c831b4611a47f1d8621906418c6318423b0c6418ec1f86dfb2421b7de1b7c210ffff0dac1ffc36b043f08421,0x42108421084210842108421084210bf39cfff08da3b8d2310c6318c6318c6318c6210c62086d60fed6b5ac4b1084b588421084212d621036b07e10ffe4b58c4,0x7f1fc7f1fc7f1fc7f1c47f1dc7f1c46318fffffeffffe3ffffe31fc8420e238fc5fba4624893ffffff9fe7ffcfffffcc6318c631bff31842108421084210842,0x1bfffffffb7e9fb7fffffffffffffffffb7ff7fffe9fdfef6fdbfffff7fdfffad7ffbde7ff37fffb652bdffffd7f5ad6f7ffff5ffff5b7fffffe77ffffffdff7,0x3fffffffffffffa7e9ffffffffff94b7ffd7f50bdb26fc32bfff7ad5bef37ffad7ffffff5fd7e3e086f0dd29bdc7f18bff10c3f10c4310ee910c4318da31a7ed,0x211082d68eff4dc421fcc310c6d3084210bf7bdc63bb5a117fe218c7fb8c4318be1f8ae2fdef710aed686fff8c421fcc310c623084210bffffc2d687ff6ffed,0x1ad6b4776a5bf68dad18c436b42d111a1ffc21fcbff94e5394bf5fcab2acab294a554ca8196ff2ffe52f4bd293df20bebf7d5f57d4210d652acbefad7efacbff,0x63f8c7718c7f18fe318861f8c3ff843f6fbcdf37cd0ff5ffebfafe9bad35a94d1a1fb42df05ef6b7c1fb7417ffef0bfeff8421d7dfa0d5ada85adfb7ed6842d,0x1f77ffff0d7ffa84210bfeffffffffc6d1fc691dc431fc6318c7ff8c631ffe318861ffc6d184621dc7f1886318fe31dfe318c64f8c62ffc6d184621dc431a463,0x36318c7f18c430fc63fffe368c2348ee3f8c4318c630fc7f18c6327c6317ff7ffeff4869fbbdffbfffffde7ffffc1ffbe1bfffffdffffefe1fffe1fce7bbbfff,0x368d3ff8c431bc77f8c7f18c6318c631fc6118c7ff8c7718ee3]) (hintWords 512 56 [0x1b8706e381b8dc6c371b8dc6c1c0d864321c0e06c36190c87036341a8c46a31188d06231118883c1b0c864321c0d86432190c86432190c86432190c8643219,0x188c462310b0c46216188c46231188c43c1c0e07038371bce4381c0f0706e370e0dc6e371b8dc6e371b878381c0e070383b0e0e86c361b0d86c361b0706e39,0x2706c364d2311a76459d06c3645188c46231188c448440d86c321e0e070381c21870381c0f078381c2190c38432190c86432187c6a31188c46339188c46231,0x2a1349a1b2a150364d231189b419e5027e1c0e06c36190c864333e9ecf0ac550d92a764a1214c944e29144944a0d914361b0d9183646234e88c490d86c9e46,0xa28bc365f0d8643344a1d08b2592c964b2592c964b3409f08c465128948a45128948944a2914ca64d29148a45229136824d269509a4924950a93f9e8884457,0xd988c4629e98cc64631d28361b0c954324e9e5269147a207039490e070381c0e070361ba3072861c0e070381c0e06432552ad20aa550e1543745a11568f46,0xc86432190c928aa4a25078c85528cf8a26432144946428944a26325128a25131d28361b2318cc65523188aa632306c8c462798c366231188c64f31d20aa63,0xc87038190f070361c0e06c3c1e0d870ce1b3399cce673399c32660f070381c0e198381c0e0783c1c9c86432190c86432190c86432190c86432190c8643219,0xf0703c1c251283c1e35078d41e0f072961b0d9183846328708c1b3411a921c0e06cca4932994373f249188c1c30180c01b30194c063341a4d0603052c361b,0x231188c1b0dd2e94710d86e8270a69188c7138534364f24924934c24d3032190d864941c358783c4a0e072806d0f078944a0f078386b299acd86b121ac486b,0x271389c361b0d86c361b138fa363f0d89c361b1f46c36270d86c361b53848243d9f0f6243e1f0487b3d890cc6612090481b0d86c321b0d86c361b0d9188c1b,0x299389c4e11938964e259fc9c3325938d84e259289c33271389c4e271e49c4e271389c4e249389c4e279389c22271389e4e19138d24e23090fa4e271389c4e,0x41138cc4e25938964b2594ca64e2714846232588c96221188c46231188a9e491155aab5427138f353a91389c22a893444221108ea076a79389c4e2592c484e,0x270c84679271389c23199e5214e198ccf2793c9e4f27924926ae49471e51c8e4755cf2663c9e4f2793c9e4f2793c9e4f2693c8884482330b9044e3306c5c23,0x4ea71389b110889c99270889c793c9389c4e271e4f2793c9389c7127138f2793c9e69e4e271e49d58271c52e79271392e4e2725d2e4e275609c79271389c95,0x1389e275653c9c])) n48_cfg n48_l6 n48_len6 rfl (by decide +kernel)
def n48_d7_1 := [[AA,EU,GP,HA,HL,HX],[G,AA,EU,GP,HA,HX],[AA,DL,GP,HA,HP,HX],[L,AA,DL,EU,GP,HA,HX],[DL,EU,GP,GZ,HB,HX],[AA,DL,EU,GP,GZ,HL,HX],[AA,EU,GP,GZ,HL,HX],[G,AA,EU,GP,GZ,HX],[AA,DL,GP,GZ,HP,HX],[H,AA,DL,GP,GZ,HX],[AA,DL,EU,GP,GZ,HU,HX],[L,AA,DL,EU,GP,GZ,HX],[CP,CQ,DL,EU,GP,GV,GZ],[BB,CP,CQ,DL,EU,GP,GZ],[AH,DL,EC,GP,HA,HX],[BM,BO,CQ,DL,EU,GP,HA,HX],[BN,BO,CQ,DL,EU,GP,HA,HX],[BO,CQ,DL,EU,GE,GP,HA,HX],[BO,CQ,DL,EU,GO,GP,HA,HX],[BO,CQ,DL,EU,GP,GZ,HA,HX],[BO,CQ,DL,EU,GP,GZ,HX],[M,BO,CQ,DL,EU,GP,HX],[AH,CQ,CX,DL,GE,GP,HA,HX],[AH,CQ,CX,DL,GO,GP,HA,HX],[AH,CQ,CX,DL,GP,GZ,HA,HX],[AH,CQ,CX,DL,GP,GZ,HX],[M,AH,CQ,CX,DL,GP,HX],[CQ,DL,EU,GP,GS,HA,HX],[CQ,CX,EU,GP,GT,HA,HX],[CQ,CZ,DL,EU,GP,HA,HX],[CQ,CX,DL,EU,GO,GP,GZ],[CQ,DA,DL,EU,GP,HA,HX],[CQ,DL,EU,GP,HA,HI,HX],[CQ,CX,EU,GP,HA,HL,HX],[L,CQ,CX,DL,EU,GP,HA,HX],[CQ,DL,EU,GP,GZ,HI,HX],[CQ,DL,EU,GP,HI,HX],[CQ,CX,EU,GP,GZ,HL,HX],[CQ,CX,DL,GP,GZ,HP,HX],[CQ,CX,DL,EU,GP,GZ,HU,HX],[L,CQ,CX,DL,EU,GP,GZ,HX],[BL,CQ,DL,EU,GC,GP,GZ],[CQ,DL,EU,FU,GE,GP,HA,HX],[CQ,DL,EU,FU,GO,GP,HA,HX],[CQ,DL,EU,FU,GP,GZ,HA,HX],[CQ,DL,EU,FU,GP,GZ,HX],[M,CQ,DL,EU,FU,GP,HX],[CQ,DL,EU,GC,GO,GP,GZ],[CQ,EU,GC,GP,HA,HL,HX],[L,CQ,DL,EU,GC,GP,HA,HX],[DL,EU,GC,GP,GZ,HH,HX],[CQ,EU,GC,GP,GZ,HL,HX],[G,CQ,EU,GC,GP,GZ,HX],[H,CQ,DL,GC,GP,GZ,HX],[J,CQ,DL,EU,GP,GZ,HX],[CQ,DL,EU,GC,GP,GZ,HU,HX],[L,CQ,DL,EU,GC,GP,GZ,HX],[CQ,DL,EU,FE,GE,GP,HA,HX],[CQ,DL,EU,FE,GE,HA,HX],[R,CQ,DL,EU,FE,HA,HX],[CQ,DL,EU,FE,GO,GP,HA,HX],[CQ,DL,EU,FE,GO,HA,HX],[T,CQ,DL,EU,FE,HA,HX],[CQ,DL,EU,FE,GP,GZ,HA,HX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l7_1 : LevelN true n48_T 7 n48_d7_1 :=
  levelStep_fast (nl := 188) (nx := n48_x6) (hintZip n48_h 2452 (hintWords 32 102 [0x4210842108c210842108421084210842108421084210fe30fff7ffefff8c7fbdff70dc63fdfffbfc23ffc6318c7ff8fff1fc77187ff0fc63fdfffbfef7f8421,0x3e1fa6e9fdfe9ba7f7bfee1bc6f1ba537f87fff86318c7f74fd37e5eff0ffe1fffff09037fdd3f4dff7bfffffffffbfff7bfee1bfff7318c6318c6318c610842,0x2ef7dfe1bfeffbdef7f85ef787ffffc210dff7fffff9fef3bdfff0bdef0ff7fddfffffeffbdf7f9cf7fbdc37ffeff0a5adfbef7fffedbdc7fb8c431885fb8929,0x3ffffe1fffffbfffffdff7bfc210a5326bdb20fff5afffffffffff9be6fffffffe197fff906f7beff5bd7f7beffffeeb5fd7f5ffc21fffff0ffeff86940ffff,0x3ffd5ffafff5fd5f41ad7f5adff5ffebfadea1087e1afff5feffbadebaaeab5ad6bf0ffff0ffe1dfff7ffeff0dff7fdef7bfc3fffc3ffffffbffffffff7fdeff,0x1ba68421f87fff87ff0cfffbfff7f86febcef7bdfe1fffe19fbd3fdffffffffbfef7f87ffffc3ffffe1086ffbffffffff7fdefffffffffc37ffeff0def7bfc3a,0x3f7fffffffffffdfffff9bf6deffffebfadeffffebfadef6fa529bfdadf86f7bdfe16fdbabff5ffebfabe83f6b7e1bfffffdff7bff5ffebed6fdadfcfff6ddba,0xf83e0000000300000415002a0ad7ee07c00002a003000fe72a57ef7bfc37bfff7ffef7ffef7ffef7f86ef6dda94dfffbddbebb6bfbd6bfbd7ef6fdb4ffff7,0x9f27c8b5ffeb9afeb4ad6b5ac9f5fc8bfffffffd3f318dff93ebffd600000c00000057ee07c00fe72a500000541f0780005415003e0c82a0c8000001800781e,0x3ed6ef7bfd6b5aeffbf80aada820f83ff035ad2b15552ab5ffea93717f17ca007d205fd60fad6352c0bfad6372c1f5adaa5ad2bfbbe9fa7ff591645916427c9f,0x13f9a5294a67ffcffffcffffffec67bdffcfffffe7ffffff9fdad52bf34afebffffffffeb2917f5fc8d6ffe94814a035ad2fddf73bffffffb4a5c97253bfff7f,0x4e5ad6b58ceb28d673ad295888bffc63f8c63fa86800c6318fe339c6218c63fffea5016b189dffad6372fe03fc7ff9d67593ff125294ffff4ffff4fd3f6b5ce,0x16b02c6252d605b96b5ac675946b39d7bfac445ffe94b5bfffffef7ff2902730201fffffb07d8cd841f294bb0001f9fff5aefffffdfbf877ffa7eb5816a58163,0x18339c6218c7f1fc2308dc918949025296b53f68daa125c5f837f5fd7ffa53f4a4003a3e91a5a96fd3ff9feb47cebfd53502520ad482d889f20bf54d529fffff,0x10dfffedfffedffffb57ea8faabfdfebffeea0ffc15afffba87ffaff7fafffbaeffffb0acffc2df8c7f60fff18c6319ce318fe308063fa86318d0018fee18fe3,0x3fffb5bb6b7ff6ffedffdbffb77f6edb5ffebfdd775dd76dfd7fbd37f56b6b5deebfdd775dd5bbaffedafeb5fd5204a8aad81294b5bbfb3ecffffffff600291f,0x3ff07d8cffbdffce7ffffe1fcfe1f87f297ff5aefffdf94af7ffffffff083eafab60fed00fffffd83ec66d4aad6b5fff7f0ff7f0ec3f4a52ddb43ffedadfffff,0x33996400d673594b20de721ce4b9ce739f4b39cfab9ce7ec2b3ff0b5336b7ec6b53f9b585fb58d67fff4f9296b67f9fff357bcaffffff841fffff30000807fff,0x3fffbbeeffe7f0834a2ab4006be052b5ad4ffaab74dd6b5f5294c5575af7a7fd57f5d6be0283e9000df01a26fc7ff014ea2801f3bbe0c8320cb33a9033206739,0x3ee39dc73b0ff18ce738c6338c273fc63001c0528000000c07fe0c80a0c80000781f003390000098000a83e007e730294073bfffb7ed739df77fffffffffff5f,0x14af814a0294c57c0a5294d003e0fabea0000152bffff80007c130040003c00003e0f800000180f83def0000f80000000007c0a61ce6728e73a8ea39ce731ce7,0xc06a52001adf0000d001a0681a0680d0375a003e008000f8000000000301a06800056a0003400575a0014a001a068339739405002acabeaca94a5290a,0x3eb5ad6358c0c2a9cc52b4a001855315afb0009801f06800983400281f02800d03c00035a0800a2a8005280c069b50010d001405200006815002600824dfb640,0x17f2801f4816358c7158c5fffd4b9cfebfad6b5c56bffffffad7ffad4a5ad422afff5ae73fad6b58d63ffdcbfffebfad6b5c56bfffff5ad6e72d6e17d7ffad7f,0xfffff]) (hintWords 512 56 [0x3ca0502813ca8d48a251a8d46a35128d46a35128d44a35125940a050a8540a04f2713a9d4f2713a9e4f5693a9d3ca793c794ea713a9f4da71389b4ea75389b,0x53a9d3c9e4f1e53c9b4f26cd2693c9a4d2693ca994c793c9e4f2793c9e4f35b3c9e49e7953298f2793c9e6a24f529389c1b412089c4e3329546a340a8d0281,0x3cd82be794f2793ca75429d50793c9e6bc79539e54ea84da6d3c9b4f26d3c9b4f26cf29e4f26d389c4f1e49d5327574f29e3c9e6b879539e53c9e4f1e6a8a8,0x3cd5548a251205448140a05448140a8ab67940a0502a240a8902a24b25942a13c9e542a13c9e4f2af50a84f2a1509e542a14f1e5389e4f279389c509e53c9e,0x3c9389c79275849c4e59ac89c46581e4f2b03c9e4f35658ac560b13cac160b158ac0f2b0409e49ea340a0502a351ac0f281409e4f28140a04f2793cd78f35c,0xe0d86c1c5c8b5721c5cae46cb91b2e45a4926924921f279248c1f24a94f24e271e568795a2d56a1b2713aa6b4271389c4e271389c4e3c9389c4e271389c4e,0x5d3008cc361dc1816fb70d85a1c5fdb6d96b0512c960a2592c964a2512ec84927daad2572bd8ed1672311acc165e596c962b1d883c1c5d0706c361b0d86c1c,0xba31ec8c76331d8e701a8d48c972325d8ec963dad91620531c140a05028140a05028140a0514c743a250789424b63018173603018172b8b018ac5620ec7646,0x53a9c8c692b9198ec72bb1caecd66a954abfb2a758f6f4f272cc9c4db1d8ec7b2dd58ec763db98ebb5db1d8e5763b399cc7639c98ec763b1ed87163b1d8ec7,0x4f26d36c763dd18f7ebedf2f6496393eeea7b929d4e4f63b1d4f7653a9d9a572ba9d9acd63da2f4c7bcde18ec763b1c9ec7bbb1d4f7127b1d4ec763b1eecc7,0x63e06f0b22331f00c763b1efec75231d7c815f31d8f7763a92d4a4562b18ec769b4d02a2522893a9d63b1d8ec7bfb1d4f735431d3cc663b1eecc7b4b1d8e57,0x4da9d4e782336b0ada6d273069bc135d8c464bb60a24b28828965128944964a25944a22412090a2242889305876be1b0a46122f3098316e08140a63de56968,0x5db75badd6eaf05add6eb75badd6ee2dbadd6eb742412c5375ba2412375badd6eb75ba0a090484824c4e2710b057a853d88c329d5ac6])) n48_cfg n48_l6 n48_len6 rfl (by decide +kernel)
def n48_d7_2 := [[CQ,DL,EU,FE,GP,GZ,HX],[M,CQ,DL,EU,FE,GP,HX],[AE,CQ,DL,EI,GE,GP,HA,HX],[AE,CQ,DL,EI,GO,GP,HA,HX],[AE,CQ,DL,EI,GP,GZ,HA,HX],[AE,CQ,DL,EI,GP,GZ,HX],[M,AE,CQ,DL,EI,GP,HX],[CQ,DL,EU,GP,GQ,HA,HX],[AF,CQ,DL,EU,GP,HA,HX],[AE,CQ,DL,EU,GO,GP,GZ],[AG,CQ,DL,EU,GP,HA,HX],[CQ,DL,EU,GP,HA,HC,HX],[AE,CQ,EU,GP,HA,HL,HX],[L,AE,CQ,DL,EU,GP,HA,HX],[CQ,DL,EU,GP,GZ,HC,HX],[AE,CQ,EU,GP,GZ,HL,HX],[H,AE,CQ,DL,GP,GZ,HX],[AE,CQ,DL,EU,GP,GZ,HU,HX],[L,AE,CQ,DL,EU,GP,GZ,HX],[CF,DL,EU,GP,GV,HA,HX],[BB,CF,DL,EU,GP,HA,HX],[CQ,DL,DU,EU,GE,GP,HA,HX],[CQ,DL,DU,EU,GO,GP,HA,HX],[CQ,DL,DU,EU,GP,GZ,HA,HX],[CQ,DL,DU,EU,GP,GZ,HX],[M,CQ,DL,DU,EU,GP,HX],[AX,BL,CQ,DL,EU,GP,GZ],[AX,CQ,EU,GP,GT,HA,HX],[AX,CQ,DL,EU,GO,GP,GZ],[AX,CQ,EU,GP,HA,HL,HX],[L,AX,CQ,DL,EU,GP,HA,HX],[CQ,DL,EU,GP,GZ,HE,HX],[F,AX,DL,EU,GP,GZ,HX],[AX,CQ,EU,GP,GZ,HL,HX],[G,AX,CQ,EU,GP,GZ,HX],[AX,CQ,DL,GP,GZ,HP,HX],[AX,CQ,DL,EU,GP,GZ,HU,HX],[L,AX,CQ,DL,EU,GP,GZ,HX],[CQ,DE,EU,GP,GT,HA,HX],[CQ,DE,DL,EU,GO,GP,GZ],[CQ,DL,EU,GP,HA,HK,HX],[CQ,DE,EU,GP,HA,HL,HX],[CQ,DL,EU,GP,GZ,HK,HX],[CQ,DE,EU,GP,GZ,HL,HX],[CQ,DE,DL,GP,GZ,HP,HX],[H,CQ,DE,DL,GP,GZ,HX],[DL,EU,FQ,GP,HA,HX],[CC,DL,EU,GP,GV,HA,HX],[BL,CQ,DL,EO,GP,HA,HX],[AL,BL,CQ,DL,GP,HA,HX],[BL,CQ,DL,EU,GP,GV,GZ],[CQ,DL,EO,GP,GZ,HX],[M,CQ,DL,EO,GP,HX],[Z,AL,DL,GP,HA,HX],[Y,AL,DL,GP,HA,HX],[AL,CQ,DL,GP,GZ,HX],[M,AL,CQ,DL,GP,HX],[AB,DL,EU,GP,GV,HA,HX],[CQ,DL,EP,EU,GP,HA,HX],[AP,CQ,DL,EU,GP,GV,GZ],[BB,CG,DL,EU,GP,HA,HX],[BB,CQ,EU,FV,GP,HA,HX],[AV,CQ,DL,FF,GP,HA,HX],[BB,CQ,DL,EU,FF,GP,GZ,HX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l7_2 : LevelN true n48_T 7 n48_d7_2 :=
  levelStep_fast (nl := 188) (nx := n48_x6) (hintZip n48_h 2465 (hintWords 32 102 [0x7f58fff58fec58feb1ffe05281ffffee6fdbffbbee6ffffffff3fffff77ddfffe7ffffff015525041207fe0ad7defcffe537cd94b7fad555536b59fff5fd673,0x16358d6319c6339c6358d7ff8d4300d63fac63f8c671fc6719c631906310c7ffb9dfffffffb5bffe9294fd33feb5affb5296bea57ff3feb5296bec66b4d6ebe9,0x631906310c7ff8c6358d6358d6358d6319c6339c6358d7ffa7ffffff3ffbdffca530027ffd6b3983ff07ff36159398412294b20001f9fffffffe318d6358d63,0x3f598013ad7f5fd7ff9cfff1ac635ffe318c6719c631fc6318d4300c63fb86300c6c1fce71847f1ac60ffc6b18ca302c63f8c6330c6338c63f8ce31a06718c63,0x94bffad7ffffd4d537ffffffffd6bffffe10495f5481ff83ffafc15fb19f52be10fd20928aa903ffad67f67d9ff7bc8fb40a6fbf3ffa7f9495b6a3eaaeff5,0xea3a8ee3b8e289c67398e339ce711fe711ce238863fb0bf4fb4cfb2bffffda617ec657e99fe52d7fffffc20937ed9001af83ec669adfe83ad6bdafe94d5375a,0x557d4107c1ff814a6958dfffff52bff53155fffffffff5fd526e1400fa400e7c06ff3ff014ea2801f3bbe037dca11ce718d4751dc771c4719c6739c4711dca,0x240067599673900252ceb20de739dcb39cfeb9ce419067f966659ce5f5ce421ce439ce5f9ce5ad02940739a5fb5cefa5df77d29ffffffa52e4b929fffffffdad,0xe871cff71cff3b0e33ffe7384273800e02940003c006733000000541ff83e00001f03001000050001f0000ff8001f800e51c6739c4319d4e3fce739fe719ce7,0x515400000a57c00fb000f800d4010df81a06800a4000050140f815f0001f003e0a841f0001ff83ff0a8fc61dca39c6338ce718ce218c2a39fea39d0739ce7,0x1f07d4057c00ffc2a52bea5290a5294a5200a57c0a57d4c57d5ffa9410a94007c00f80000001e000010000f000000001f0301500015003ff983e0f82a100409,0x7c20003e0003e007c1f003ff0300007fe0004200001b003400540006b410001f000000001f0301507ea0004200000a56800003400672e7280a0014af2940,0x10061580f94a5281080000107ca52941f9cf6c62115aeffffffff42d6a57fff61ce31ffe0617e15395f62940030bf5315ff83c0035b30001e0001f07c1ff0273,0x3f5da2a8aefff4550b5ff68f814a031807380738fff1efe1f87ee5a81f4556a71500421675a108fee2388d1f3b16841d75ab195a9044156bbfa0a8294a847ca8,0x3f0fffbfa2b54218cfed08fa3e107d5f56c0c601080295ffff75aa11bf87e1fa41f5155b07d15aa1005310847f7e6f9a847d1ffed4c6210aaed154558cad7f5,0x6410c631fd0846b5a4018c0041a6fdba003480000c67fe846be1d6b48d69ba6eb5fffd1ad211ffa11f47c0c60020ffffff83fef7d00423e8f8000633ffffd08,0x873b9df538ea3a8ee3b8ec89c673fce339ce761ce309c47388e218e94b59ffb5ad6b12c425ac42108425ac478ec3f8e832107620c4210c4310c4310c4311062,0x1f9aca5903f39ce439ced99ce732ce7f5ce72e77d4e51ce759dc771d8759ce78fce7210e718c6718ce319dcefa9c31a8e738c6b3b8ee3b0eb38ce339cfff9ce4,0xa003180fb545534086a10d2b58dfa9455294802140531455694d0154af8008423e02b1856fffffb74a56b20c832c903f99673fcc819ce739db33990001c8739,0x3e388fe3b8fe388c631fffffdffffc7ffffc63f9084fa9406a94d2b7ed729ca77dc577dcd029402ffe56a529fb7ee77ca907ddf735c9739ce725df715200154a,0x26a57bf3ffe7fffed69fed6b5ac4b10761cc7f1fc76190761c4711fc83b0c8418c6325ac42108425ac4210641922427ffffcefffffffbfee3f8fe3f8fe3f8fe3,0xa500bff97ee77ffffffff2a01f77dce739df77ddf77dc540005528a003180fa9455294802140531450154af0008423e02b185fa95f0154af0008421002b185,0x339a81adfb40a53547181ce6816b69d4a6946d18ceb3adad6800d0006d180601806c88c631986318c6360c2310c6218863fa940729ca77dc5029402ffe5fb9df,0xe73b94b39ce738c66388e739c6739dca11ce718d4751dc771c4719c6739c4711c000000c003c0f341f0340000000600000802003c1fffdc0f81a0684006014a,0x1294a4d529ca39d67f8ce7]) (hintWords 512 56 [0x5144a251251472194c9b85c2e0c911b22df16e4014dd6e92c96d82994c964b25928964a2589048bb5daed76bb5daedbb8b6ee29baddc7e3b1ad7c615c8c46,0x636498cc6631188cc6631e9c4c66327d38bb4db198d95123198cc663318f47a6331b20c6633198cc66362f14c74b9188c976331814c605028145328944a20a,0x56642ec63d63cf4c663660a2c663399ccc6632c18d8d58e5d8cc653b195aad56b194ec656a9f26c66329d4e9e63a9d4ec6636314e9b4db198cc6c7e598cc6,0x52a79399b4e26ce2711f6698e972304b324924829820a25928964a25925d39a249249e4924924939e24924939d72b0092492493c924923119799ccdbab340a,0x5028140aa73d5684924ac88cbdd02f5e6816393d7abd24a0544a124a8740a777aa1e09ecfe758e9e4d8f87c491f0f9de6976124924fcfabc92692312492ed,0x40af948495268548ac5629092a2513d9ecf6d1125ec9e5429d4e574da6decf67b68492f623118aef67b3dd769f2ba6d36f67b3dcaef67b3d8e2702325c8c97,0x270d86c7d1b0d89c361b0d8140a05144140a25144a20a051289fa5279189efa2791b4da5d26986da5d1b7f49a30d86ca2b07339962f6523d9eca4d1291ecbe,0x5028144a3e82814c1299f4484a25090fa0a051f49453126988c463f1f88c463f090881b2206c36243e9389c4e271389c4e270d86c361b0d86c4e3e8d8fc36,0xd413d1c4924e9f4e0a])) n48_cfg n48_l6 n48_len6 rfl (by decide +kernel)
def n48_d7_3 := [[M,BB,CQ,DL,EU,FF,GP,HX],[CQ,DL,EI,FF,GP,HA,HX],[BB,CQ,DV,EU,GP,HA,HX],[BB,CQ,DL,EU,GD,GP,HX],[X,CQ,CY,DL,GP,HA,HX],[AT,BB,DL,EU,GP,HA,HX],[BB,CQ,CY,DL,EU,GP,GZ,HX],[M,BB,CQ,CY,DL,EU,GP,HX],[BB,CQ,EU,GP,GT,HA,HX],[BB,CE,DL,EU,GP,HA,HX],[BA,BB,CQ,DL,EU,GP,GZ],[BB,CC,DL,EU,GP,HA,HX],[BB,BL,CQ,DL,EU,GP,GZ],[AD,BB,DL,EU,GP,HA,HX],[BB,CQ,DL,EI,EU,GE,HA,HX],[BB,CQ,DL,EI,EU,GO,HA,HX],[BB,CQ,DL,EI,EU,GP,GZ,HX],[M,BB,CQ,DL,EI,EU,GP,HX],[AH,BB,CQ,DL,EU,GP,GZ,HX],[M,AH,BB,CQ,DL,EU,GP,HX],[AC,BB,DL,EU,GP,HA,HX],[AB,BB,DL,EU,GP,HA,HX],[AI,BB,CQ,DL,EU,GP,HA,HX],[BP,CQ,DL,EU,GP,HA,HX],[AW,CQ,DL,EU,GP,HA,HX],[BB,CQ,DL,EJ,EU,GP,HA,HX],[AP,BB,CQ,DL,EU,GP,GZ],[BB,CQ,DL,EU,GO,GP,GZ],[CQ,DL,EU,GP,HA,HF,HX],[D,CQ,DL,EU,GP,HA,HX],[F,BB,DL,EU,GP,HA,HX],[BB,CQ,EU,GP,HA,HL,HX],[BB,CQ,DL,GP,HA,HP,HX],[H,BB,CQ,DL,GP,HA,HX],[CQ,DL,EU,GP,GZ,HF,HX],[D,CQ,DL,EU,GP,GZ,HX],[BB,DL,EU,GP,GZ,HH,HX],[F,BB,DL,EU,GP,GZ,HX],[BB,CQ,EU,GP,GZ,HL,HX],[G,BB,CQ,EU,GP,GZ,HX],[BB,CQ,DL,EU,GP,GZ,HP,HX],[BB,CQ,DL,GP,GZ,HP,HX],[H,BB,CQ,DL,EU,GP,GZ,HX],[H,BB,CQ,DL,GP,GZ,HX],[CQ,DL,EI,FH,GP,HA,HX],[CQ,DL,EU,FC,GP,HA,HX],[DL,EU,FL,GP,HA,HX],[CC,DL,EI,EU,GP,HA,HX],[P,CC,DL,EU,GP,HA,HX],[CC,DL,EU,GP,GZ],[CQ,DL,EI,FJ,GP,HA,HX],[CQ,DL,EU,FD,GP,HA,HX],[CQ,DL,EU,FJ,GP,GZ],[CQ,DF,DL,EI,EU,GP,HA,HX],[AH,CQ,DF,DL,EU,GP,HA,HX],[CQ,DF,DL,EU,GP,GZ],[BL,CQ,DL,EI,EU,GP,GZ],[BL,CQ,DL,EU,GP,GY,GZ],[P,BL,CQ,DL,EU,GP,GZ],[BL,CQ,DV,EU,GP,HA,HX],[AH,BL,CQ,DL,EU,GP,GZ],[CQ,DL,EU,FV,GP,GZ,HX],[M,CQ,DL,EU,FV,GP,HX],[CQ,DL,EI,GP,GW,HA,HX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l7_3 : LevelN true n48_T 7 n48_d7_3 :=
  levelStep_fast (nl := 188) (nx := n48_x6) (hintZip n48_h 2146 (hintWords 32 102 [0x6318c6318d6b1b94738c673ace73fc677298739c6351d47f9dc771c6719ce789c277296739ce718ce751cee31ce719c4739cff3fe635ac6318c6738d631b5ce,0x1bde7322e73fae7392e72e77d4e61ce718d4751dc771c4719c6739c4711dca3ace718cea71ce711ce73fce33ffee77c0affe5252bdffac631ac6b1ac6b1ac63,0x252c837bce7399673fae73906419ae65996739ae439c9739c873973bea730e738c6a3a8ee3b8e238ce339ce2388f20032cce72004a40c833fccb32ce73fc8739,0x43fa7ff73be977cbfffd40da955dabeefffedfb5df77c0adabfffca4d9b55357d5bfb7eeffcdfffc4318fe368ee348c4318c6318c631886210e4006599ce400,0x3e719c6739c4721dad18dad19d6d5b9605ad6b1b56759ceb5816059ceb59c0060c6300da300c0310c6318c6318c6210c0060c6300da300c0310c6318c6318c62,0x506400a83ff000002800506401067e098000f83e00000060000003ff00000d01a0f3400f8020703e052b39a83f9681bfc83eb3aceb3b9df5386351d6771dc7,0x3801080e530e31a8eb395c73ace741c6719ce711c8759d6b4816002ceb595605ad6b5ad6b00d63f816b3896b59d6b5ad605ac1ff800e02940017e02800c00019,0x1f0239ffffec0001ce000007011000000200007c010394739d6738c6318c6a3a8e539ce739dc73fdc73a0e338cff384e00300000000000000081f0440000042,0x3ca52aaafa805501410000052900055804001f037cdf83e00000a4000050140f814c07c00afc0007fe0030631806d1a0031a403198631fc6118c6318c6318c60,0x2a0f83c0002a007fff05420f8000f810007fff00000001800000f00001003e0f800000100f83e0001ce5000a003390298a50000ffd455655f5640a429aa,0x541a07c15004000294c00019cb9ca0280a629405001f07d40003ff57d59505592a94a5294052be05290afabeafa82a0010007c00000006000003c0000400,0x3ff537ea07c00f810047c00f83e0fb00007c1ff8000f80000801f07800000080001f0040e517e0ffffffffff0fd5e57c1e00008003600540006fe0f800008000,0x6719c63110631fc7f4a06b1a80340c6318ce71906308c20020129000c0001f00000fb64d082480001f0001a0001f00400f83fff81bf683ffffe5247da09b40a,0xe318fe3f8c431046118421087e10842108421084210fc21084210842308c2308e311c7e31084310c4310c4310c411886110c431887f4006a1ac6e1fc6319c63,0x210f07dff7c30ac215fd7f5fd7d50febd0d4350d43fafc35ad6b5633ec6306318c601a8601b86c18c6339c6210c6108c7ffffff18d8300d4300dc3f8c6318ce3,0x37297a520f83f0843f0fe5ff57fe0d652f7fc196a52d7fffffd6350c0370fe318ce318ce338c621888320c63ffffff8d6018dd118c6319ce31906418c3080430,0x36c295ecdb20180581633e1dffe1f87e1f86ac657ff633fbf8cecffd851b0ff60fff086100e932f7a5ff4bdf90612f7a5ef4bdf904329435096a5a969f291652,0x24c9025f97e5296a529665997ff297e5f93e550c83296bf294bf294832cee52cca5ffca526318c64210833ec67d908420cded9b66f7bded906418c0858cfefcc,0x2529324c64a526325294a5ffca520499264a52967327d652086520e652dca59031809498c67d926498ccb3356302c65673fb36c665816658c678acf7d8c64bf2,0x3ff64992ffe7fffff3fcfe9ffffff7bdf297dffffe0ffc129319bacf3fcceb5086b9ffffffe7ee77d4e18d4739ce718ce751ceef9ce788ce539ce78fce73c98c,0x3fffffecffd6b27d29729ca77ddf77dce2b9aefb9ce735df73bfffa9ce739ce72801565455654a0280a62b405000aaa945537390295a5294a6a9400034a5575a,0xfa06b]) (hintWords 512 56 [0x4b9189249476b758d7d6eb1ed406c2ec973f1513daebb9f08ca4245deae7a2226eae78dd5d959ba231108b55aa7b08b53a90508ca453111344622d43f5f824,0x2795d42afd9ecaa8544f6b950a74d8889e22111509a2226ec49aa62313db5532a2f08d04d86bf5d0423548a8b1813c9e4bd5ea89389b81c0aa054d5d3e8271,0xdf7008241df9088229de9577c59dec0024622ac1161b058c136bbc2a6ee09b5ab1535e2226ee893b5dcaf766bd24ee0a881dba8b6c49daec8444daa95103b4,0x80400550080520abc3e0efe11c5e1b5c5e2fa38bc5e2f17f168dc40970c254517b5f85c16d1e8f4693d1ea0100e14020012804038300807037faad2124d269,0xa5f2f8140a05028240a0514496512892ca251150a8542a600a8541ca487055c5150a8550e150aa1c2a15719ae2a6b8a9aed7e3711f9c0858a81509])) n48_cfg n48_l6 n48_len6 rfl (by decide +kernel)
def n48_d7_4 := [[CQ,DL,EI,EU,GO,GP,GZ],[F,DL,EI,EU,GP,HA,HX],[CQ,EI,EU,GP,HA,HL,HX],[CQ,DL,EU,GP,HA,HO,HX],[CQ,DL,EI,GP,HA,HP,HX],[F,DL,EI,EU,GP,GZ,HX],[CQ,DL,EI,EU,GP,GZ,HL,HX],[CQ,EI,EU,GP,GZ,HL,HX],[G,CQ,EI,EU,GP,GZ,HX],[CQ,DL,EU,GP,GZ,HO,HX],[CQ,DL,EI,GP,GZ,HP,HX],[BH,CQ,DL,EU,GP,GZ,HX],[M,BH,CQ,DL,EU,GP,HX],[CQ,DL,DO,EU,GP,GZ,HX],[M,CQ,DL,DO,EU,GP,HX],[CQ,DL,DV,EU,GP,GZ,HX],[M,CQ,DL,DV,EU,GP,HX],[AH,CQ,DL,EU,GP,GT,HA,HX],[AH,CQ,DL,EU,GO,GP,GZ],[CQ,DL,EU,GP,HA,HD,HX],[AH,CQ,DL,EU,GP,HA,HL,HX],[AH,CQ,EU,GP,HA,HL,HX],[CQ,DL,EU,GP,GZ,HD,HX],[AH,DL,EU,GP,GZ,HH,HX],[AH,CQ,DL,EU,GP,GZ,HL,HX],[AH,CQ,EU,GP,GZ,HL,HX],[G,AH,CQ,EU,GP,GZ,HX],[H,AH,CQ,DL,GP,GZ,HX],[CQ,DL,DW,EU,GP,HA,HX],[CQ,DL,DY,EU,GP,GZ],[CQ,DL,EU,FW,GP,HA,HX],[CQ,DL,EJ,EU,GP,GZ],[CQ,DL,EU,GP,GU,GZ],[CQ,DL,EU,GP,GX,GZ],[CQ,DL,EU,GJ,GP,HA,HL,HX],[CQ,DL,EU,GJ,GP,HA,HX],[CQ,ES,EU,GP,HA,HL,HX],[CQ,EU,GP,HA,HL,HT,HX],[C,CQ,EU,GP,HA,HL,HX],[AO,CQ,EU,GP,HA,HL,HX],[CQ,EU,GJ,GP,HA,HL,HX],[D,CQ,EU,GP,HA,HL,HX],[CQ,DL,EU,GM,GP,HA,HX],[A,DL,GP,HA,HP,HX],[CQ,DL,GM,GP,HA,HP,HX],[AN,DL,EU,GP,GZ,HX],[G,CQ,EU,GP,HL,HX],[CQ,DL,EU,GP,HL,HP,HX],[CQ,DL,GP,HL,HP,HX],[CQ,DL,ES,EU,GP,GZ,HL,HX],[AO,CQ,DL,EU,GP,GZ,HL,HX],[CQ,DL,EU,GJ,GP,GZ,HL,HX],[CQ,DL,EU,GJ,GP,GZ,HX],[CQ,EU,GP,HL,HP,HX],[CQ,GP,HL,HP,HX],[CQ,ES,EU,GP,GZ,HL,HX],[CQ,EU,GP,GZ,HL,HT,HX],[C,CQ,EU,GP,GZ,HL,HX],[AO,CQ,EU,GP,GZ,HL,HX],[CQ,EU,GJ,GP,GZ,HL,HX],[D,CQ,EU,GP,GZ,HL,HX],[CQ,DL,EU,GH,GP,GZ,HX],[G,CQ,EU,EV,GP,GZ,HX],[G,CQ,ER,EU,GP,GZ,HX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l7_4 : LevelN true n48_T 7 n48_d7_4 :=
  levelStep_fast (nl := 188) (nx := n48_x6) (hintZip n48_h 3212 (hintWords 32 102 [0x11f633e0ffc00ffc08fb19ff8040123ffffffff8be20fc22415256b5089b185f94a5281080167f07ca52940c6211f2ca5ff8360da105f97ffffffffbfff0ffff,0x10d1a9c5401085fd7f4a00c1a1091b5ac67fe759d684fd2417c44f90494fd3ffa06318c6318c6360c2018fea18c6738d0018fee18d0318c63f8fe3f8fe11847f,0x3ffa11efa11e6310107fefffc0042008f319ffa113f82a0affe8fffff9fc3ffd43f0d5286a16b07fe06300948109fcd6b4241f0249124489fa7e14852e1a809,0x3a0d75a46b5ad681505652fff5a423ffffd08fa3ff6310107d5f57c1f52be80211f47c08fb19ffa11ffffff0ffff0fc3f94a6df815f529a0fca5affd5b56fff,0x15f0252d6a100fb10847fe063508437e86a1ac67feaaaaa847d1ffffffffff50fff5423ffffffffa11ad691a6334106bfffe800d2008d319ffa11ad7f5fd7f55,0x3205315e5280004e6afa8aaca82ac81405554c5355e5295557d49f252d6a10c6041fffff30318042008f7e7ad211f47c1f07fdefcff3fa101fcfe1f87e902545,0x1dfffdcefa9ce739ce7280050001565455654a0280a62aaaaa9b9c814c529aa5280006b5a52abf77ddffbbea729df77dcd77dce77ddf729ce739ce7280050019,0x1ce77fe177dcefbbeefa9ce739ce739ca00140028aa5282a5280a0298afa8a5529aafab395014aff94a5294a000139855f52beaaabee5394efbbeefb9bf739ae,0x3fff904417d1ffffff415252950861593f94a52a11f2cfe8417ff9fe7f021002cc05294bf07d8cd8013ffffff9bff31cfff9dca729df725c52b9cd7394effdce,0x27f9ffe8fa3ffffd1f60d83ffffff814a07ce7f81ce00c6c67c21f9626ffffff9cfff9cff72bea483ff47dca715004216359908f78a640d8b1a3cc61d675fd1f,0x3df9ffc8433ecffe6847fe07ffff083fffffe042008fb19b003e02abea083ff47fe8401ac4211ef15086b18d42268f319f9aaaaafd1f4227ff7bf5fd668fa11f,0x34c65421affe8fffe0a82bfffd1f4211ffffe847d1f67d9fffd08ffffff83eafa820ffd4af8108023ec67c21fa4beffffffffff503ea57f6a57fdffa3e8423de,0xe761ce3190e439c471252847e6847bc8403edfb420f8108035ba0035f087fff23cc67ff3fffff633e8423ff4219f66bff423fffffe0fffff083e80211f47c1a,0x43182100021287a5e97a598021907f3fcfff97c8b99660086419d6759f4bd990439040300803f0fe5fffc320d739aff5fce7fa728ea3a8ee3b8eb3b0e519ce3,0x1be635906c18dffd8d2b5ed6b2108419f633edf79bf6b3ec6b20180581633edfffe16b6ac655a1f87ee77d4e3a8ea3b8ee3acec38ce729c6761ce7190e439c47,0xa1f7fc1f87e1fe6002e400294052e725282128425e964b99164596600864050e4b92e4a5ccb3204030080b5ce6a5294a597fff0c839cfc2c6302c641b0f37ff,0x1c039fe3f8cec61cec5a1075904417fe839d7f39cec3a0a9294a5294a5294a5297f0f7bdf2fca5294a52fe10843ff294a5294a52fbdef7fc1f87e5a94b5294a5,0xe7084e73a8ea39dcaf9dc73a0ee39d873fc6338ce738c6309cff18fff18c6319ce318fe308063fa86318d0018fee18fe360ce71fc631fc7f08c23fa3eb5000b,0xe700e7ffd1ff8fe30fc3ffffff18c6338ce318fe318c6a180631fdc31a0031b07f39c611fdca39c6338ce718cff18c2a39fea39ce7438e7fb8e7f9d8719fff,0x3fffa3e8f8d4000dc0fffec67c0c1ffff1f10759d71e23e414444f905f8fe3f728e73b0e718c6318d4751ce7438e7fb8e741c6719fe709fe8fa1873b00a5018c,0x18c02520447f38f11fe201f07ff1fc7e8f87f1f87e1f87ff0fc370fefffdfffbdff70de378def7bfc3fffc318c63fbffffbf2f7f87ff08421fdffffdff7bffff,0x1000541507ebf05415057bd0de7fbfc37bdefe0ffdf0dfffffafebde7f0fe7f0dfffffeffbdff3f7a61f7ffe0dfff7fef3bdfc10867e9fbe88a3e86450c07fe0,0x3ffafff5423e847ffffffffffffffffffffc3ffffff0fc3f0fc3052b6a0a81b52a004295f8015b503ea56bfa4681552aa00a9550d515d6ebf0d6018015b50408,0x21ffffffffc3fffffffffff423fffa108fffe0ffff0007fff87e1fffe1423e10ffe1fffeeffc099482daeffbfc200ffffff8000fffedffdbf423f00cbfffc83f,0x3e847ebfafffffa940533ffffd4a531489494afca5f52a526d41f52bf29295f02bc0dca5a5295f57fe1803fff8030fffff0fffffffff07fff8011f47d1fffe01,0x3fffffe10a108ffffffffffffd08423ff0fc21f843fffc3f0fc3f0a11f087fffffff087fffa10842020fa8aaf80154014affd08fb7cdffd085318a5318842abf,0x3fffffe1fffe1f87f00ffff0c03fffc3ffffe8ffd100a3e8fa3e8f87e10c021fffe1f87e1f8508f87e1fffe10c03fffc3fffffffa3ff44028fa3e8fa3f00fc3f,0x14a0854a0ab2afab2ace54a73bea0280a0314af814afa94af801f07d400a95f003ff94bffd6bfffffea57fffffffff841f57d5f07fe807fffffc1f633ea57fff,0x25fffffffffeafabfffffffffffffffff0824afaa40ffc1ffffe807fec67d4af843fce5ce501400295f52800f83ea02be007fe15295f5294a57c0afa98afabff,0x37fce5ce501405314a02800f83ea0001ffabeaca82aca95f0290afabeafa82afffe8fa1086294c42020fabeaf818c0210052bff423e8ffffffffe8407e1ffff2,0x1a003e008000f8000000000301a06800056a0003400575a003e0000000680002000000aa028200014005400d801ad01be68000030000290000140a8000057e0,0xd801a00020003e000000003e0602a0a8000d681f05420080000034000000]) (hintWords 512 56 [0x51a8824128044723c731188aa9d4f270c4554e26e070381c42210381c0dbedf81c0e066281956070381b5daed7d5e40e24284118e34a389188c714b9c48c97,0xe72a39aa753c013d11e62a396a853c46005554188c4554f2a136624df2b93c8c9aa0c49e81c0c85008844085002144e11032115484622a9a484625f2fa0112,0x254548d005f2057d00e6f2948a42318c8c815118945116bc02224f8044797c8ca13e2300231a79e62231549e6231154a2a08a286284980188aaa14ea760111,0x8e070486512071ae2ab64388d4b2335dae97231192ee2b599424bb051b4a62412128d84b861278c49231a6340a2592c145128944960a29890491625828a64b,0x6b489b44623369b4da6b8a854d76b8aba649b81188d1c0e194382a8f2b55a9fe92b4389f32a7c39d14fa6d371e4fdbccbd0092ed76d7150a9af1e125b63b1d,0x578a95e4957b0054a7151255aad53f594ead9229d5aad0e29ccaa70e27a4924eaa9d4e9b4d93d4e2a539254f7332f51aea76d370804623489b42a6d311ad22,0x6bb5dafad24eb3ae42ab90a98422175f5849249247c3e248f8923e1f0f854b092c9562b11530180465d118ca2a904824320900715e6557871431490c5243d3,0x7ba7d3e9b4dd6a4ec66327d389f4dca53c9ced271369ceca6d3ac7e927939d89427136f605048255993bde4d266bc9a4c499336a4c884422111581953464d7,0x95a8d442d5120546a340a8d46a340a04f28140a04f2a351a8d48a251a8d44a351a8d44a35128d4500828282412090482412094ac5a5531155389b7b3dded2a,0x53ab57b7f53a915aad53a9eb8a7551614eaa552abb6492495d4ea7451e5148a3c9e4f27945228f2793c9e7624945228d28a3cc020abe5f402591289154c455,0xef2917bb35eaf744a424af57bdd5516154bd5eaad54aa5eaf554aa56ab54ea756af492bd56a9c9ebd5ef714fca5529d54a753ab55aa7d912740a75ea9d5aa7,0x953d88c46aec9ded2af03da55db539258ec6ee3198e9e5e9257abd5eb217abd27af54ebdbbf8990bd5ea9fc2bd5ef817aaa5eb2154c85eaf7bebd53a9d4ebd,0x53a9d5aadbb29d4eaa56a9fcde556aa954c8552b554a756f914ea756f8d4ea756f354ead56a9d54a7552ad56aaaf29d54aa2c29d54aa7b3da54f69535ded2a,0x63a7a60c653b1d8f7663aa3d8a89831e5f2f63b1d512e4f2a1372e4daa990aa55b2157e453a9fd6c85529fd5e9f4323ceaa2c2a956ab552b554ad552ad4eab,0xe72b55ac66329d4e9e63a9d4ec656b195bef53a6d36a7f229e62a87827b3fee63a79369ec47b58ca753ab536a753a753b3063b1e60a753b1d8fe363a9faca8,0x1424950abd42a72315fd3e6b01513dae5429d36f6953dbb6f64f4a9ed2af47954ea853aa254f64da6ebf276331892c653b195aad53a9d5ac653b195aa7])) n48_cfg n48_l6 n48_len6 rfl (by decide +kernel)
def n48_d7_5 := [[G,CQ,EU,GH,GP,GZ,HX],[BJ,CQ,DL,EU,GP,GZ,HX],[H,CQ,DL,GP,HP,HX],[CQ,DL,EU,GM,GP,GZ,HX],[A,DL,GP,GZ,HP,HX],[CQ,DJ,DL,GP,GZ,HP,HX],[BJ,CQ,DL,GP,GZ,HP,HX],[CQ,DL,GM,GP,GZ,HP,HX],[CQ,DL,DM,EU,GP,GZ,HX],[CQ,DL,EU,GG,GP,GZ,HX],[H,CO,DL,GP,GZ,HX],[H,CQ,DL,DM,GP,GZ,HX],[H,CQ,DI,DL,GP,GZ,HX],[H,CQ,DL,GG,GP,GZ,HX],[BK,CQ,DL,EU,GP,GZ,HX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l7_5 : LevelN true n48_T 7 n48_d7_5 :=
  levelStep_fast (nl := 188) (nx := n48_x6) (hintZip n48_h 888 (hintWords 32 102 [0x140067205794a5280004e6af854a5154a5014057d4c5354a4214a52bf55283f528004000007c000040000000a801b0035a06be0a800005420dfc000018000000,0x10847fff9d43ffd7f3fcfe94a5be684289b5b00a3c89c02d9b753d7b5fd2341f35be0867f987e1423faf87500c1adf342d4211f6a1bafb7fa6cfedf85ae72800,0x2f3bdef7f87fff867ef4ff7fffffffeffbdfe1fffff08421ffffffdeffffffffa27f421084041f51553001a807ffef211f6310063508437f3423e8555559ffde,0x3e0f8100ffc0c0001ff80010801ef7ffad4ff3ffe60f781ffffff083ffffe6000100ffffff83ec67fdeffe73fffff0fe7f0fc3ff87fff87ff0cfffbfff7f86fe,0x11344fe84219e43108083ffffe60630084011efce7f423e8ffd00f83fef7e7f9fd0847c3f9fc3f0fc1e0026098000f0000f83e0ff81398000f840007c0007c00,0x3e0fa00d6ffe8431ac695086b18dffd0855555fffff423f5fd7fffffee728005001f0682aca8aaca9405014c569555290d567205294d5294a0001ad694aafbdf,0x6800d035f0681a0340dd69294dfed6fc37bdeff0b7edd5ffafff5fd5f41fb5bf0dfffffeffbdffafff5f6b7ed6fe7ffb6edd374d084294a108400aafa820,0x1affd080fc3fffd1f6358d633fffffffffd3ffca5af84126fdb20035f07d8cd35bfffffaf875ad7f5fd01a06801ad001f004126fdb20000000180d4a40035bf,0x7394002800ce40a62940003ff51559505590280aaa98a6abca52aaafa9294210807dbf6841f021006b7ff4201a]) (hintWords 512 56 [0x3c9e7ce79ee9e770a45128902a2ad9e5028140a8902a240a8a01058035daed7806db0105231a4c4462a988abb59a4d269342793fe1332c4c89269232855e57,0x992058e4f5eaf492815131d8ec7f931d8ec7ef31d48c75f2057cc763ddd8ea4f8a9158ac63b1e6b3540a8948a251a05028151a8d607940a04f27940a050279,0x582c4f2b0582c562b03cac1027927cd854d7154d85536cb93e6c2a23118384f3299439f08041600be40afa01f2f578772a452154c45582a054462512f7bebd,0x2c254232c26c2a154da6c2a58ac4553627fcc9e4f0e194386528ce18cc65831be8e6733198cb1637ce6eb09bfc160793cac0f2793cef162b1])) n48_cfg n48_l6 n48_len6 rfl (by decide +kernel)
def n48_d7 : List (List Nat) := ((n48_d7_0 ++ (n48_d7_1 ++ n48_d7_2)) ++ (n48_d7_3 ++ (n48_d7_4 ++ n48_d7_5)))
theorem n48_l7 : LevelN true n48_T 7 n48_d7 := (LevelN_append (LevelN_append n48_l7_0 (LevelN_append n48_l7_1 n48_l7_2)) (LevelN_append n48_l7_3 (LevelN_append n48_l7_4 n48_l7_5)))
def n48_x7 := toC16 n48_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len7 : 335 = n48_d7.length := by decide +kernel
def n48_d8_0 := [[DL,EU,FT,GP,HA,HX],[AA,DL,EU,GP,HA,HX],[CQ,DL,EU,GC,GP,HA,HX],[BB,CQ,DL,EU,GP,HA,HX],[AH,CQ,DL,EU,GP,HA,HX],[CQ,DL,EU,FK,GP,HA,HX],[CA,CQ,DL,EU,GP,HA,HX],[CQ,DL,EE,EU,GP,HA,HX],[CQ,CV,DL,EU,GP,HA,HX],[BT,CJ,DL,EU,GP,HA,HX],[CQ,DL,ED,EU,GP,HA,HX],[BZ,CQ,DL,EU,GP,HA,HX],[CH,CQ,DL,EU,GP,GV,HA,HX],[BB,CH,CQ,DL,EU,GP,HA,HX],[AA,DL,FT,GP,HA,HX],[CJ,DL,EU,FT,GP,HA,HX],[N,DL,EU,FT,GP,HA,HX],[CQ,DC,EU,GP,HA,HX],[AY,CQ,EU,GP,HA,HX],[AH,CQ,DL,FT,GP,HA,HX],[CQ,DL,EU,FM,GP,HA,HX],[DL,EU,FT,GC,GP,HA,HX],[DC,EU,FT,GP,HA,HX],[AY,EU,FT,GP,HA,HX],[DL,EU,FT,GP,GV,HA,HX],[BB,DL,EU,FT,GP,HA,HX],[BL,DL,EU,FT,GP,HA,HX],[DL,EI,FT,GP,HA,HX],[DL,EU,FT,GP,GY,HA,HX],[AH,DL,EU,FT,GP,HA,HX],[AH,DL,FT,GP,HA,HX],[AP,DL,EU,FT,GP,HA,HX],[DL,EU,FM,FT,GP,HA,HX],[Q,DL,EU,FT,GP,HA,HX],[DL,EU,FT,GO,GP,HA,HX],[T,DL,EU,FT,GP,HA,HX],[DL,EU,FT,GP,GZ,HX],[M,DL,EU,FT,GP,HX],[AA,CQ,DL,EU,GP,GV,HA,HX],[AA,BB,CQ,DL,EU,GP,HA,HX],[AA,DL,EU,GC,GP,HA,HX],[AA,AE,DL,EU,GP,HA,HX],[AA,DE,DL,EU,GP,HA,HX],[AA,DL,EU,GP,GV,HA,HX],[O,AA,DL,EU,GP,HA,HX],[AA,BB,DL,EU,GP,HA,HX],[AA,DH,DL,EU,GP,HA,HX],[AA,BI,DL,EU,GP,HA,HX],[AA,DK,DL,EU,GP,HA,HX],[AA,BL,DL,EU,GP,HA,HX],[AA,DL,EU,GP,GY,HA,HX],[AA,AH,DL,EU,GP,HA,HX],[AA,AM,DL,EU,GP,HA,HX],[AA,AP,DL,EU,GP,HA,HX],[AA,DL,EU,GE,GP,HA,HX],[R,AA,DL,EU,GP,HA,HX],[AA,DL,EU,GO,GP,HA,HX],[T,AA,DL,EU,GP,HA,HX],[AA,DL,EU,GP,GZ,HA,HX],[AA,DL,EU,GP,GZ,HX],[M,AA,DL,EU,GP,HX],[CQ,CS,DL,EU,GP,HA,HX],[AH,BU,CQ,DL,GP,HA,HX],[CQ,DL,EG,EU,GP,HA,HX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l8_0 : LevelN true n48_T 8 n48_d8_0 :=
  levelStep_fast (nl := 335) (nx := n48_x7) (hintZip n48_h 6321 (hintWords 32 102 [0x226789e2a0922f8be2308c2c0b02c0922c0b02ee3021085d4853f091e409124090240912409084204cf324c937e2627cd8c60267982649be621bbd313a6318c6,0xe677ce5314e63006a1806e19866188433a8ea3b8ee388e2318e63886610c0a5000e70222888c611c8710866118c311ce2a26897d1ef7be894d1e67992649a26,0xeb3aca2594e259c671814a001ce0116b10fe2f906b39d61594e5584e85fce95a0e212cc3f9e2331ca538964391623fdca74c0052800738013954539948399c9,0xa531a26370c4297e44910429484347ff8908637c860fca5297ff47fff4ffff37fe52945ffff9f17c5fffc9f17fee53be05a9605b96000d4300dc3e0d633aceb,0x46118c6108c6e98423184231842c604fc0b02c0bf816302318c2174c430846c1842318421184610be929668294a52a4a8894a6499262fca52ffff294c8324dc,0x1617a17fa2568a084b32ff18acc612feb2ac4b12c842ac42a52947d1ef7be94a5026298a6319063192631be6298a6318c6318c631a26318c6108461184611846,0x4210842108421088210842108421084210854a528fa2deb7ae8ba3ccf350d43456b33d6f5d1745ac4b5896659964110441104412d6211b02f904b10961595e5,0xdf110825884b2104b22c42e8421d8484210842103ff843ff848421082108a210882108821088211842110421084210842108421084210842108421084210842,0x2225884b1085d0843f0ac8b22c8b204df304df3116b3057f5857f5ac4b589665996459485584845fc845a08212ccbf908b3184bfacab12c82208822088459162,0x4610c4211c471084239c42a042178564591645903f7fc3fa7c8b5fc4b12c4b12d6b5ac4b12c421104210842208421088212c4210962589625896b12cab5884b,0x421108520854729cf0014a001ce0006a1806e19866184e2514e2520e2724e277ce2114e2118e2198e219d4751dc771c47118e33886211c0a5000e7004210862,0x2897d08f23c89251e67992649a26310c6789e2a0922f8882308c220882208822084410886c0be4208421082f2bcaf0bd14fa52945042118df894863085ffffe2,0x611a46218c6318c621886218fe33fc6310cfff8da308d2308c5118c6330c6318c621fc6218c4310c631006a1806e1fc6311c6538c431906b18c6339c7f10e89,0x46150210bc2479024a102409024090242108113c411505f1105de889d104581045817f022605dc604210bff10c6318c6200d4300dc3f8d6318c6738fe21846d,0x8421084210842108421085214840bde10d28121084210421044f104541104411082113e410a2288884c08840888448884088842108431318108843084616044,0x84b58842108425ac4206d60fe94f9096b108210822b0be2a0882b08841108288a220d8827d8820908249082212c4213e621082fc484308c220b8230a81085e1,0x3ff0f084ff3f1e7fe4e93fd0843f093e4093e4084df304df37e2627cc117c4117c5f1104611844f8ba4110441748227c46f8ba410be2e88540dacffdad6b5896,0x8421084210842122421224ffffffffff244982449f2905f8fe3f1449ff909817ffd0843f093e4093e4087ff087ff0c484f90240902409084213ffe93e1ffc21,0x84210842108421884113a42104427c8421084213e4fffff9fc84210842108421084213e5210a4213fffffffffc84210842109f2708424484244842448424484,0x711986631866198c3e8421f8484210242108409084290a409084f9084413fff87ff087ff0ffff21082f97e421881ffc21ffc242109f208842089c8c78421084,0xc4377fd318c6fa7e99fe739cfe94fc23319e3318233192331a233188331a318c6294c6318c4c6c0c83318c330cc330e26198c331871318661986619866198c6,0x8120481210840ce210f621fc484fffbf88673087bd0f084ff7fde463ce8421f84932049d2049f0f48120481e9084f90268982689bf1313e6efe2134cc1374df,0x2c431ac4b58842109d210841907f21084b589c1d87f1fc7f244661907f2186420ec4193e41d8661986627c6419ac43188330c8618c63e8421f84932049d20481,0x3e3ff064f8fffe0cc330cc3310c620cc6f8cc3f986318c3f78dff08c3f48d3f08cc637fe41909f198711c46619083ffed6ffc837d8830d88349083092d6b5ac4,0x2f084c608cc6198661986608cc30986318cc6304291a4211fc24190211fc210907d20421198611c4661bc23fffffffc9f27c9f27c9f27c9f27c8421383e0f83,0x3e4f93e4493e4f93e4493e42109f37cc9324dffffffffcdf37cc937cc437fe627cc6318c108421f842108421084210842108421084210847c08c2308ff31cfe3,0x960d89649096092d6b5ac4b10c6b12d62108421084b12c421096b1091b58c9324df2448421ac43189124ed637cc937086b12c6312d631086210c6318df4fd3f,0x23199a3199a29f9a29f9bfff909ff98d18c66699be649b8621a3131226e1a2689b860c5ff7c43f0c53f4a43f318d1893e4263e4210c68ff9137fe9b5a7f259f6,0x1a10f1a637ff3fffe4993e4f93e499264f93fff909f27e73e7fffe7c84e7f8427f93fcffffffffffff1f931fe7f9ffa7e99fc9324c8927c9124489247f121224,0x21085ad085290842d684214a421084213342d3352d4b6316c7ed0bc210b66d304c9370dc30426084cd898dc698cd0b5294b421fb481234210b48123421785a6,0x84210842108423c842048422484204842108420671087b10fc91210842109f260982188427c8620673087bd0908421084213e4f93e431084313918f0290b5bf,0x23ff9224b12c4213e40dac1ff7bf25ac421084213918f036259f6258242592425884b1084f988425bf1210d631096f90d6e8421f848421024210840908421084,0x840d89608436b0421087f3b5bff084d68d8c10bc21b58210843fb5be109adfb1821090810fe73ff436b7fe4b5ac1b12c4b0484b5884210842109621036b07fd,0x2c421084213f39fc24b0484b2484b10962109621096f988425bf1210d631096f90d608436b7c21092c1b0496b06c1212c1b2429b042f0d896b048120481b5824,0x21ffff30fe7f9ffef7bfe17fde10fffff87fffffff087fffce7f086d60fc24b12c4b589621096b10842108425ac4206d60fc21f9096b108479036b07e10fc96,0x1673ac630bde1084210f43d0a5e9ffd3ffa694a05ef0ffffff7a10f7a9ffd3fe87a9ea4290a5294a7a9ea7bd087ef7fc21ffc21f843f087e1f8421f87ff0bfef,0xeb18fe710962fac4238bff23c812248110a248989f218822084220be220882f904218be31084220be21888410c431880a5000e703e4108e229c421088b58882,0x7f17c5f12451144463087118846898c21c462ffc4220be2f8be2f8be2f8862ff04310c620bde10a521108d1898441085f10fe2f884302940039c0fad6220967,0x42108421084610842188621084310c42fa7e99fe7ffcfe94fe23319e331a233192331a2331a23318c330cc330cc61c4c31086310c4310c4310c4630cc310cc2,0x421084211842108421084210842fa7e99fe7ffcfe94fcc330cc330e26198c3188621886218862308621887f1884f1885f188491885f1885f1884610c4218842,0x7f1e3e217c5f1108410c62dffffdef7ffefffffcc6318c6318c631842108421084210be21084217c4213c4217c421244217c42f984210be6108421084210842,0x421084210842ffffffdfe37fde3fffe34dd23fdfffffff7fdc421707f1dc7f1fff1198711ffe61f07f18c4310c4317fe3f8c42f884318c7f17c5717c5ffffe2,0x62f8c42ffc43dffffddfffffff7fdcdff98c6318dff98421084210be210842108421084210842108421184210842f884278842f884248842f88461084610842,0x421084210842ffffffffffffffffff83f8f83f8f83e0c621886218be217c6210c631ffef1bfff1ffe91a7ff1884230e2388cc3ffc7f17c5f17c5f17c5fff043,0x62a0c42a5043a26e9fdeffb86e94dcc6318c6318c6318421084210922108421084217c4213c4215042f8842f884230842308421084210842108421084610842,0x421084210a89ba7f7bfee1ba53708fe3fa47448fe3b8c62189221246210c4310c631fc2f1bc3f18842fdfe3fdfe330e2388cc34a461150571245415c4108443,0x42ffdef10de1085e10bde10ffe1318c6318c6318c6108427884210842108421084f10be21092210be210be2108c2108c2108421084210842108421184210842,0x2f087eff842f7843ff87e11bde308fe398e637884f1884310c4310c4318c6210be148d21f8f7ff8f7ff8cc388e2330def1844f1045f13c4f1042110c6278f0f,0x2f1fbfefffff1fa529ffefffffff4fee637e3ff992649a318c626ffcc69ffe6b9926e445f8fc46e7fe6e18d131bffffee94de3117e3f17e31fc7ff21086fc4cf,0x3e94fe26f992649bfffc62634cdf37cc9370dc31a26370df8bfeffc7ff8a7e94c7e631a31888d1ff222fffffffd29fc63f8c7ff8c626fc4d1f8bf188bff4fff3,0x1264992632526324c9304df37d264a4dc35cc6318c94bd294c526319298a5298a529488d14a522307f40d1294a534bdfe90a4dfa1a8912529127e9fa67f9fff3,0x1a66a5a96c5b16fc2d7b4c1324dc370cd319a6337ed4a52d887ed887ed885ef689b10f1a233c2d7b4214a42ffbfe1084df799e1135ed105294a7e9bfee14a529,0x1e1fde9fba5290a7e94a529fa6e98dcc98fcc90ffe1ba537fdefffdc5fffc574ffe90fe81ba537a5effa5c5fa505708434fd3ef4bdadfbfe10b5a10a521799af,0x1294a7fffa43ff86e94dfffffd3ffa43ff86e94de9fffc84253f4fffeffbffffd3f74a7e64c7f1f9be2ffffff8be2fd3f4a0bf44dd3fbdff70fee94a689f85f7,0x3e90a7ff0bdff0ffe10ffe19ffff884df8fcc10ffe10ffe1ffffbf845fffc41fce7b0ffe10ffe17ffff7845f7fc410842ffbff44ffffbfffffffff4fff70ffe9,0x2f3fffe1ffc37ffefffff7f9cf61ffc37ffeeffffe4211ff7fdffffee9fa6fffbdff37e3f8fcdf17fffffc5f17dff7bc5f785ffffdff0ffeffbdfffffe17ffff,0x3e64fd374fc2f7bc3fbd1344feffbffe2ffffff8affbdf69ffd21ffe9f0d2ff4d13fbd2f8a0bfffd282bd2f7f8421a7e9f787ff7ddeffbfffffeffb87ff0dfff,0x1ef7bdfffeffffff7fdfe73dbfff7ffef7ffeffbfefffdef7fdffa51297de894a529a3ef77beff0fef44d13fbfeffbfeffbfc297bd3f4d1344fd31bffe64fff1,0x8631086f9044210447bdef7a5e9fa7e97bdeffeffb4ffe9a7e9fa7e9fed294fd3efa5289a25294a689a27e9a2694a3def7fdfffffff7bdef7fffffcff3fcfff,0x5f2449d485330908421084204df324c9310c6218c137cc1324c4310c6318c4214852048427c8422086318c6f90a411846890841188421084210842108437c84,0x42388f810842108e71085f4fd33f90842108427cdf37cc9310c431084210842108421884310c4310c4310bf290d1318c437c8427ffffffe9f98c637e3f113e4,0x51ca73c0052800738001a8601b864190643894538944389c4389c43884538846388643886751d4771dc4388e211c671884702940039c0108421884410c42]) (hintWords 512 56 [0x705c5e2f170b82c1309038242d120482412150a45339148482412090482412090482412090482412090482412090481c279d05826121204a74200fce42e16,0x1e07c6a341a8d27e171a8d02c1f9e85c2c1b0d86c36179f4f42c171188a793a168b46632168b4413c1684c242d16cec5a2d188c462311887c44231108c2612,0x2110482160b8583c1c0e07038190e100801c0e0fc7e1c9f87032400c870323f0c86432190c86432190c87c7c3d1f0f87a3d0b85c783c1f0f87a3d0b0f02c3c,0x9d0582d4726950a4160b05a8c45a286e881b22d0c2e200b07e84170b85c2c160f87e83400b85c2c161209048241207c2612090488442209042412090482442,0xc86432191206e721baa18ea66231d48c463319902e639c85c2e170b85e9e63315202e610bd46a14fa753698522694a965426d28a45426934a452295269016,0xb05ab617ad5643c1eac196ae1e328783c19ab556a0650f07a9342a006432240c87832170b85e7c190c86432241209048190f09032190c85c2e240c8643219,0x2c5609f5327d443e582b960b14b2bd14ae1f0f87c3e4f2b86c361b0d86ce6720bd7ebd5dabd48df4a37570de6e0f86c361bab080361b0bcf82c1faa85c2f41,0x121e0f024121e0f0771188844221188c2c160b0b45a163b05c2e331905c9c2d169382f5912092a94c3a518e8241207c3f5d2c1603e1f2c07c3e1fad87cb058,0x271389c4e271389c33b18802e20270827420100c89c330b8802e2010080404e170bc5c2f178805c2eb1080f2799d05ec2243d090f47a12090f279b00804878,0x1188ed022118804079b3888f279b308cf220100884423119d840160b05c2e76401389c4e271389c4e271389c4e27080f27910594664e27590f24e3c938f279,0x2721c9c4e439389c8743dc0f286431e50c793c9e4f2793ca182e7942a14f36f101e508843c890f279b71e440793ca0cf36d105b0462211daed4201108ad220,0x3319880243c99880663c998cc66331005240148fc5229334e4526614998484e271389c4e3c9389c4e3c9389c4e271389c4e271389c20271389c4e27139104e,0x275d0f24e491389c79489e4f2793ca44487948a46d1623c9e6e679120911e8f47a3d1f723c9e4f3711022d168b3ca29147944a251224200908040120908066,0x27139269427139264e2724d264e271e49c4e27139048241138f24e270909c4e27138404e270804824271389c4e492492479271389c79271e49c4e3c938f279,0x271e49c4e3c938f24e3c9e49d773c939304e271389d763c9e49c4e27139284e3c938f24e271e49c4e27251284e271bc9c4e271392894b49389c79275d49c6f,0xbd1e4f3793cde0f36a12090d269349a4d2690b9e4d269349389c4e271e49c4e271389c9a4d1389c2027139349a101389c7327139309a2713930984c1e49c79,0x361b2ec79c260cf3723ce089f813c93c9f703ce02ff7e3cdaec84f349a4d26934df4d2693487cd2693c9e4f279be080f2793c9e42e79bd9e4f2243c9e4f279,0xf070381c200716d390e2d880b60e2d96cb65b2d96c402004c247509090496cb2890486c361b0d86c])) n48_cfg n48_l7 n48_len7 rfl (by decide +kernel)
def n48_d8_1 := [[CQ,DL,EU,FP,GP,HA,HX],[BB,CJ,CQ,DL,EU,GP,HA,HX],[CQ,DL,DN,EU,GP,HA,HX],[CQ,DL,EU,EW,GP,HA,HX],[CQ,DL,EW,GP,HA,HX],[CQ,DL,EN,GP,HA,HX],[BB,CM,CQ,DL,EU,GP,HA,HX],[CP,CQ,DL,EU,GP,GV,HA,HX],[BB,CP,CQ,DL,EU,GP,HA,HX],[CP,CQ,DL,EU,GP,GZ],[DL,EC,EU,GP,HA,HX],[AU,DL,EU,GP,HA,HX],[BO,CQ,DL,EU,GP,HA,HX],[BQ,CQ,DL,EU,GP,HX],[BS,CQ,DL,EU,GP,HA],[AH,CQ,CX,DL,GP,HA,HX],[CQ,CX,DL,EU,GE,GP,HA,HX],[R,CQ,CX,DL,EU,GP,HA,HX],[CQ,CX,DL,EU,GO,GP,HA,HX],[T,CQ,CX,DL,EU,GP,HA,HX],[CQ,CX,DL,EU,GP,GZ,HA,HX],[CQ,CX,DL,EU,GP,GZ,HX],[M,CQ,CX,DL,EU,GP,HX],[CQ,DL,EU,GC,GP,GV,HA,HX],[BB,CQ,DL,EU,GC,GP,HA,HX],[BI,CQ,DL,EU,GC,GP,HA,HX],[BL,CQ,DL,EU,GC,GP,HA,HX],[CQ,DL,EU,FU,GP,HA,HX],[X,CQ,DL,EU,GP,HA,HX],[CQ,DL,EU,GC,GE,GP,HA,HX],[R,CQ,DL,EU,GC,GP,HA,HX],[CQ,DL,EU,GC,GO,GP,HA,HX],[T,CQ,DL,EU,GC,GP,HA,HX],[CQ,DL,EU,GC,GP,GZ,HA,HX],[CQ,DL,EU,GC,GP,GZ,HX],[M,CQ,DL,EU,GC,GP,HX],[CQ,DL,EU,FE,GP,HA,HX],[AE,CQ,DL,EI,GP,HA,HX],[AE,AH,CQ,DL,GP,HA,HX],[AE,CQ,DL,EU,GE,GP,HA,HX],[R,AE,CQ,DL,EU,GP,HA,HX],[AE,CQ,DL,EU,GO,GP,HA,HX],[T,AE,CQ,DL,EU,GP,HA,HX],[AE,CQ,DL,EU,GP,GZ,HA,HX],[AE,CQ,DL,EU,GP,GZ,HX],[M,AE,CQ,DL,EU,GP,HX],[CU,DL,EU,GP,HA,HX],[CF,DL,EU,GP,HA,HX],[CQ,DL,DU,EU,GP,HA,HX],[AX,CQ,DL,EU,GP,GV,HA,HX],[AX,BB,CQ,DL,EU,GP,HA,HX],[AX,BI,CQ,DL,EU,GP,HA,HX],[AX,BL,CQ,DL,EU,GP,HA,HX],[AX,CQ,DL,EU,GE,GP,HA,HX],[R,AX,CQ,DL,EU,GP,HA,HX],[AX,CQ,DL,EU,GO,GP,HA,HX],[T,AX,CQ,DL,EU,GP,HA,HX],[AX,CQ,DL,EU,GP,GZ,HA,HX],[AX,CQ,DL,EU,GP,GZ,HX],[M,AX,CQ,DL,EU,GP,HX],[CQ,DL,EU,FX,GP,HA,HX],[CQ,DE,DL,EU,GE,GP,HA,HX],[CQ,DE,DL,EU,GO,GP,HA,HX],[CQ,DE,DL,EU,GP,GZ,HA,HX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l8_1 : LevelN true n48_T 8 n48_d8_1 :=
  levelStep_fast (nl := 335) (nx := n48_x7) (hintZip n48_h 5664 (hintWords 32 102 [0x8520484224842209ff97e52108f7bdf4a529fffc8420842789e2a0a8220882e10422104288a22208822088221044208c42085d2108211318108841088210b02,0xe23896b11ce25ffe2114425ac4222d60528007380410c4419162390e25ad6129428a510217231e08a212c4412c4212c823904b108f4a528fa10842108421085,0x42a394e7816a5816e5800350c0370e2358c2712ca712d0712d2712fe712ca712cc710e2710ceb3aceb3ace2594eb38ce3108e052800738025ac4310b8218962,0x3f1294a5345ef294a57bd08a529442231294a5fc44213c45120541704517222146221722214622110451104417c822e04626042ec48410884c6042fc48410842,0x8210842a50a57a0a5294a82a1e52bd14a22252fde228902a0be228b82888822888220be4117022605f2084210a94295e8294a52a0a80bca52942f421344d108,0x160183e359ceb7380000000000404822000040100405f407e816201e89295e8294a52a4a8794a649926f94a6788a240922f88a2308c2208a220882208a23605f,0xff02c403801f00000000000000c8822007c1c000006000a5082010002008440000e703e0008e029c020018b58060e0d673ad4a001800000e7085f029400010b,0x2a1a86a1fd7e1ad6b5a87f5806bffd7ffafff5ffeb5fd7f5afff5003e0030000014a10b80001ce07d6b00c1c1ace75a940000000000207011000020080202fe0,0x5d4853f0936409124084df324c937fe627cc4110441104411046c0ba41045b1044917c44118461744217441840218421e0fbfef8615842bfafebfafaa1fd601,0xab0fd0bfa52b47c425997fe15663097f5956258964f9162151344be8f7bdf44a68f33cc9324d1344cf13c541245f17c4611858160581245816046c0bb810842,0x5f0884210a09426084a128325261212212122fa769ffd7b5fd695ff86d992649b865acc6daf6bfad2b5896b12ccb32f62d8be248beb588df17f825884b0acbb,0x3ff8fc294852649b86e182248be2f88c23082248822088df17c22108420c12980601804c18184180841089104042681b864182280be2408c23082208822408df,0x944fc29227e99a7ff5cd7f5a57ffae6bfad2b5ad6be7d7c9af895f12b595655ae315fffffffe9ffd6bfae3ffc5645f3ffe13eb9fe7fffd3f318cbe7f9c5f39c,0x16be256358c6b10d655afeb5886b12feb4fd694afed6fd6b4a7e948d2318bebffc6b0252008125f95204013fa7d20fffe940122f8fff48803003e9f8be24a7ff,0x20ffffff83ec66c20f88a32976200c00fcfe2f8b7fffc8fdfc3b27d3ffad6b5ad6b4ac205aca55ad005ae9f5ad6b5ac0b5ad29fad745fc8b22feb6ad2b5acc3,0xb5ffeb5ad6b5816b5efff5adebf91645fd7f5a56b5986b5f22b1ac635886b2ad7f5ac435897f5ffffffd6d6ad6bfa53f6b7ff88e231ac6b04e60083e529760,0x2a9a8c5f5ffe358129004092bca902009a25b44a5006a0091247ffa4401fd8c4801f4d6bfaa6bf17c5fffc494ffe9a27e14853ffb56b5ad6b5cd6102d652ad68,0x3fb6fffbda1bfd95a5dedbfdb673afead6d6bfdd7fbaeebbab775fcdb5fd6bfa85afdfebfd86bf6a5296b5294b5bbffd29fafebfa5296a5a93247cfa47f4ffff,0x12dda5294a52d4a5bf4a7e96d1294fd294a5bf4a7e94a7fb6b7ffffffffb5bb6b7ff6fe6dfcdb3fb77f6edb5feebfdd775dd76d9d67bd403b695af2eda16c11b,0xe33fcff39e27118e710c7f6b7ed6b5bf4b5296fdadffffffa5a9fa7ff8052d2b5e54b52dfa4ad2a52d4a5bf4ffed6ffffffda9fa52dfffffffd2da27ffea43f,0xe639c431a8ea3b8ee388e639fe7394e731ce619cf119ce7388ff3b94751d4771dc711d4751dc777ce729ce539cc739cab39cc63c4e339cc719c6739ce639ce7,0x14751d47338e7338e761cc319c6e39ce739ce3398e710c6a3a8ee3fcff398e741ce939cc7398673c46739ce23fcee51d4751dc771ccb39cc639c6639ce739ce3,0x3f13184621846318c6318c6319cefa9c7328e7328e771dc761cc319c6a39ce739ce3398e710c6a3b8ee3ecfb398e709ce539cc7398673c46739cf111cfff9cee,0xe2ffce4f88fffcfffffe73ffffff84c5314c6320df324c637fff318c6318c6fffe63185f2fcc6318c6318c6318c6318c63184631846318c631bf1fc7f1fc7f1,0x3e02001ffffee53a6002940039c000d4300dc3f8fe33a8ea3b8ee398e63c467e0c0a5000e702318c4718c62331ce60a8a72abe7823eef9e89fbbe737ff1f8f9f,0x16b0000b4ac8007fff02940001ce300053ae270140b1822301ce0103e00000e77c0a50000738000001ff801ffffe039be08fce60000388c1f380e00000048002,0x1630446039c0207c0007c00029530000e7014a00000000000301ff80e5000a03980000e2307ce0380000026000be02001f9cc0077dc000000053e0fa00002d7f,0x3007104460fb9ca028073001f01c000000907c00ffc008805f07c01003fff800a9a80000000ffc005afeb580005cd64003f3980007380a5180029d71380a0,0x26a9ea7bd03ca578009ffff07ffff875f5055fd6a7f9fb5a52b5f0394a739ca54c00ffc00ffc010380f0380802a800500a4000801cc00440730000603e0f035e,0x1df77dc977dc977dc9739ce77ddf77fe004d4af801ff8201f28aa797ca0a90af826a4026a2e8aafebc05794007f53f03daf6a73d7d4a9a94af83ea02b4ad4fea,0x5f5ac441896458863f8bf11ac635814a005c5515c157dc5f95dff814a07ffffffff729ca77ddf4a5c977fe9ffc0a503ffffc3ffb82efffffffffffb9df9fc1f,0x6630c665906bffe7ffffeb9affffafebffc2b28cab08d0bf8d2b40c425c4711c4711ffe38ac7f194711986358d6358d6312c625fc621946218c631fc5f17c5f,0x22b5f22bf9164fae3f2aff18c57f4cd3ffae6bfad2bf9866198661c4c61ac6b1ac6b1ac6b30c6618ffffffff4ffeb5fc66f98c358c6b1ac6b1ac6b195651acc6,0x11fffd0018bebffc6202c004a7e427fffffe7f5cd735fd7f9ae6bfafeb5ad6b8fe3f8fe3f8ad7f5ffeb8fe3f8fe3f318d15c7fc8c57ffc7f15c5715c57159565,0xbfafeb5acab5ac0b5afeb22febfafeb5acc35ae3158d631ac4bfac4b5946bf8d625afff5a52bfffff5ad29ffe2388c6b1ad20027e2f8bff014a007fe0fffff,0x16b28d7f1ac4b5ffffffd7ffad6bfa53fffe7f88e231ac6b98013f8be29cc052801ff83ff9b0ac9cc20188ab2946202c00fcfe427ffffad6b5ad2b5afff02cab,0xbf0201fa26b44fd00aa00317d7ff8c405fd8cf80094fc21fffff5ad6b5cd6b5ce60595605fd7f5ad655ad605ad7f5917f5fd695ad661ad718ac6b18d625fd62,0x2bf9a2bf996a59ceb39eb73afea1a86bfaffe9ffd294fff3ffffffafebffbded7b5137c71fc47ffffffafea317d7ff8d6900135afebfafc5f17fff17fe107caf,0x3e94ffe9ffffffcfffffffffffded7bfaf7f53f6a7ed7bfadfeb3fd7fbaff75dd7759ff53d4ebfad7f5afe75ffebfafeba9d67ead6b5ac033f96af2cfe1aa3f3,0x3bd274dfffffffffffffffffffffffffffa7ffffd3fffffffffffffffffffffffc3f2fcbf0ffff2fcbfffffffa53fffc3f0ffff9ffff4fd3f4a7ff4ffff4ffff,0xd133c4f1504917c5f1184616058160491605811b02ee0421085d4853f093e409124084df324c937cc4304df304c937cc4318c631024091240908421b1fe90c6,0x3c473e94a51c318c637f85e08dc370dc324dce1b9c31be6370dfe08dce08dce739c4a79ce7386e739c31382e1382e1b9c351344be8f7bdf44a68f33cc9324d1,0xe33a9c739ce731c6739fe7f9cfc388633994751dc771f87394e729ce639f9c39cab39c6739fe239c8439fe9fa7ffffffffa53fe1b8649926e18dc3183c2f0bc,0x287398e7728c739c6739c633994751dc771c4730ce7e0ce739c47f9d4751dc771f9c39f8b39c6739fe239fe439fe7394e7e1ce639dca3a8ea3b8ee38b8719ce6,0x38761c6739de239c2139c27394e779ce639dca18dc739c6739c633994751dc7f9fe730ce7f8ce739c47f9d4751d0e39e8e39f8761c6739e8239c2139d07398e7,0x9483e000000ffc1fffc08000df3f3e0300e900014f80012000e77d4e18d4739cc719ce718ce651dc771f67d9cc339f6339ce7e08e7ffce70a8e77a8e771dc7,0xefb80958169483e000000ffc1f5ac0b58014f80042000052800039c30246039c0207c06380a05f00029d60001ce4814a0000e7006919cc007c07024000005f,0x1c05286088c0738040f80c70140be00053ac00f800052be0001ce029401c46701c130000017c1ff83e0000000001f03001000a039400300ff0000ff800120000,0x1c00be0f812907c20001e0001000500aa00080290001807e000601fe0601200029f000210000057d409ac0bffc1f0000007fe0fad605ac007fc00210000000e,0x3ea2a9e5fa82a403eaf810affcaa2ffeadedb39a9ffffc2af87fffa9207294e7394af80094801ff80090352d01803e012373940500e6003e038120003e002520,0x1ae4b9ce7392e4b92e4b92e4b929003ea57c00ffc1f6abea683edfcdb36cdbf52bea52be0fa80ad2b53fea6adb41f52be007ffff83ffffdbfffe6dd7d4afea01,0x46f98423184210842029406a94d4b52d729ca77ddf4ffe9725a05281ffffed4a5296ffee77fe1515c5525df495c54a5c94b7e9753e94a5dd0a52977d204b92e,0x9ffffff9fe739cfffffc26298a6319063192631bff2fca6318c6318c631bfff98c6108461184611846118463084630846108c2144511445114451118c2110c2,0x3e000020f88ab294a202ff39ed8c208a2dfc9f27fe85a10bf94a85ad0841b8607fe040bebfffeb014a04011fa7fe00010040beba7fe202d3ffa7ff20882ffc9f,0x3e5797e0401144d689fa0154010242fe8f880b0013ffa58cad515fd48240be820b7f0fc3f297e542ca55ad65f95052fca530185603e22aca52ac20f94a52801f,0x3ff414a8fa0a5420a82a1685a3fb46bfa41906e2386ffd15fd50242fe8fac0c60020]) (hintWords 512 56 [0xf8b70e2d0b8589e4fc361492693487cd21f349a4d2693487cd2690f9a4d3862687c3f850b87ca452090942e25128967c12128b67c0e118882412090482412,0xc9e4b2390c7b0182c0168d85a36168d86c2d1b0d86c36c38d97ebf122fd7ebf1b2fc6c160b05c2c160b85b1d8dc662f14bb0b0582e16c484f1012070582c16,0x16b1d8f9763b1d8ec7c81bd8ec74a33128cbc5b1d8c2d169b86a3549a4d8eca050d124c7cb0b58ec763e3d8f9563b20140ac5028140aca0298c2d168d0688f,0xcfe489ec763e798f9dce6359e356395cae351a9a43e6963b1d8f9b63b1f22c75db1d8f9a63e658f8c6331c5ac70b31c5a341a1a58ec766028e4354c31d8f98,0x168b576bb168485a12168b58ec7c9b1c96bb25aec964b5d9471cbb258d496d425b50964b258d0964b1a12cd84b2592c96c82592d8f9763b1f43a0639258e4f,0x12028140a0568c240a053185a8f1209048120904824120904824120904824120969c4824d3695aba46a89049a3098482412090482412090b45a2d168b45ba2,0x126a363b0d7e9b5da2d6eb19e78d5b69b4786d1e0d2693c091b6dbd53574ac6d49dcf0da168b4d2241202814d54c0b751a4093185a936c82814d549090482d,0xd9ec82612090481c2d168b45a2db00584851d3944a6512994576bb28944a2bb28aeca2dc3bb70ee51361b0a251121dc485328944a224120904824289dcee24,0x523d1e246089182246089182c11b0d86c361b0d86ce271389c4e21b3886c361b3884bbfdf6f779bb16b7c5adf16b7dbe2d6fb7f74bb5dee771b7db6d768bb,0x637098cc63d1e98cc63d1eb782d16a5129b6dab1d269363319c6241202b6892631e98c2de0b198cc63d1e98c24dd8b45a241202815b3d92ec140a5daec15c0,0x34aed8c7a3d1e8f4c663391c8c6e33198cc6126f58cbb633918dc563369b42d630b58c2d120918cbb633918dc4636e1766934b198c7a056dd30c6630b786c6,0x3612c964b3612d76c65daeca25125aec964b7392d764b5daec96bb5db198c7a3d7098cc6e5f298c7ae4ef98c7a63721ca7a3d368aeda6d3698c7a6371f7269,0x6314ca27a28890a65129efca2c6259e896bb25aec96bb28aeca24b3d12cf44b6e12db84b2889096242992c964b2592d8c4b3d12f74bb25aed764b122eca24b,0x5029d09216f505a3d0502b9c0a05028148fe98585abb5daec5a2de6858241616f33a4e9e8f41d0e97473dd1ce09849bc12e6f303e1f168b43e163ab18f47a,0x27bb9dc3e770f89e3e278f87c492493fb1d1249249e69278f83e4f249a5d9d7747587a16168f7a069741cce63e05029d09816f55d02d379bc7dcf63a4dd63d,0x1202815627aa3d1e245d8917624122ed76240904824120904ac25128aeca2f41ebd07a511e8f4a3d2121b19ecfeaf7bba492493fb9d367f6fb4e524927b23e,0xbb7b0b9ecf77b2edefe25dbd976f7f0aed76247b858ae6934f805cf67b3d928947b1bcdc9349bd9ec0a0502bbe0a5d82814bb0502976bb])) n48_cfg n48_l7 n48_len7 rfl (by decide +kernel)
def n48_d8_2 := [[CQ,DE,DL,EU,GP,GZ,HX],[M,CQ,DE,DL,EU,GP,HX],[CL,DL,EU,GP,HA,HX],[BW,DL,EU,GP,HA,HX],[BL,CQ,DL,EU,GP,GV,HA,HX],[CQ,DL,EO,GP,HA,HX],[AL,CQ,DL,EU,GP,HA,HX],[AL,CQ,DL,GP,HA,HX],[CQ,DL,ET,EU,GP,GV,HA,HX],[AP,CQ,DL,EU,GP,GV,HA,HX],[CQ,DL,EU,GP,GV,GZ,HX],[M,CQ,DL,EU,GP,GV,HX],[CQ,DL,EU,EX,GP,HA,HX],[O,CQ,DL,EU,GP,GZ,HX],[M,O,CQ,DL,EU,GP,HX],[AR,BB,CQ,DL,EU,GP,HA,HX],[BB,CD,CQ,DL,EU,GP,HA,HX],[AV,BB,CQ,DL,EU,GP,HA,HX],[BB,CQ,DL,EU,FF,GP,HA,HX],[CQ,DL,EU,FF,GP,HA,HX],[X,BB,CQ,DL,EU,GP,HA,HX],[BB,CQ,CY,DL,EU,GP,HA,HX],[AZ,BB,CQ,DL,EU,GP,HA,HX],[BB,CQ,DL,DP,EU,GP,HA,HX],[BA,BB,CQ,DL,EU,GP,HA,HX],[BB,CQ,DL,DS,EU,GP,HA,HX],[BB,BI,CQ,DL,EU,GP,HA,HX],[BB,BL,CQ,DL,EU,GP,HA,HX],[BB,CQ,DL,EI,EU,GP,HA,HX],[AH,BB,CQ,DL,EU,GP,HA,HX],[BB,CQ,DL,EQ,EU,GP,HA,HX],[AM,BB,CQ,DL,EU,GP,HA,HX],[BB,CQ,DL,ET,EU,GP,HA,HX],[AP,BB,CQ,DL,EU,GP,HA,HX],[BB,CQ,DL,EU,GE,GP,HA,HX],[BB,CQ,DL,EU,GO,GP,HA,HX],[BB,CQ,DL,EU,GP,GZ,HA,HX],[BB,CQ,DL,EU,GP,GZ,HX],[M,BB,CQ,DL,EU,GP,HX],[CQ,DL,EU,FZ,GP,HA,HX],[BG,CQ,DL,EU,GP,HA,HX],[CQ,DL,EU,FH,GP,HA,HX],[CQ,DG,DL,EU,GP,HA,HX],[BI,CQ,DL,EI,EU,GP,HA,HX],[AH,BI,CQ,DL,EU,GP,HA,HX],[CQ,DL,EU,GB,GP,HA,HX],[BC,CQ,DL,EU,GP,HA,HX],[CW,DL,EU,GP,HA,HX],[CC,DL,EU,GP,HA,HX],[CQ,DL,EU,FJ,GP,HA,HX],[CQ,DF,DL,EU,GP,HA,HX],[BL,CQ,DL,EI,EU,GP,HA,HX],[BL,CQ,DL,EU,GP,GY,HA,HX],[P,BL,CQ,DL,EU,GP,HA,HX],[AH,BL,CQ,DL,EU,GP,HA,HX],[BL,CQ,DL,EU,GP,GZ],[DL,EU,FN,GP,HA,HX],[AD,DL,EU,GP,HA,HX],[CQ,DL,EU,FV,GP,HA,HX],[CQ,DL,EI,EU,GE,GP,HA,HX],[CQ,DL,EI,EU,GO,GP,HA,HX],[CQ,DL,EI,EU,GP,GZ,HA,HX],[CQ,DL,EI,EU,GP,GZ,HX],[M,CQ,DL,EI,EU,GP,HX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l8_2 : LevelN true n48_T 8 n48_d8_2 :=
  levelStep_fast (nl := 335) (nx := n48_x7) (hintZip n48_h 5615 (hintWords 32 102 [0x348febffd7ca5d6ff5d96a8dd7fbaef65a9765d57558077f2d5e5d943542375fed15fef7fd4eb3d6ea52d7f5a96b546ebfdd7752d75baff75ad6b50d7f50d7f5,0xbf2fcbffffe1f97e5287ffffd3ffffff4fca5fffe5fffe5fff7fffffffffe1fffe1ffffbfffe52ffffffffffffff4ffff4ffffffffff97652fca54151ff9765,0xa441024214a4ff49ff93a4e9294295e8294a52a0a8794af45288894bf788a240a82f88a2e0a22208a220882208a22605f20842108a5297e52ffe52ffff2ffff,0xe73ed8738c2709cef3886359dc771de7394e729ce139f6c39cab39c6719ce7f88e7210e7e84a5fa0a5294a82a0252851dfa3e52fc252851dea3e52ffffffc25,0x3028c7e9297e8294a52a4a8f94a649926f94a6f94a641926f94a6318c6214bf22488214a437fff218df219cefa9c77a8e70a8e771dc760c7f38ce7f9c6a39ce7,0x2281c625194bf18ca330cc330ca3370711c47c190a589224410a52107f8c63f890911986330465294618a0698a468418622947f894a310fe3e0c4310fa489083,0x3e318fe3110641ffe52fd05294a54151f29788ffd1f2978429624891042948489233296288fd1f2963c8f231f909f8ffe52cd05294a541511894652cc6847c71,0x1e0ff383181ce07c0d29c053b4200316b0294b39d620100000da300c0300d831a87318c6330c601806e1cc6329c6538cc31b06b18c6318c6c19c671846118de3,0x14552948021402fd4551585d955b56c0552be002108f83e5094aa2a9e5f94ac617ffffffffa95f003e0001ad000000018a1a871045a0f81a3180000300100400,0x3fffffff73be5403ee2b8ae4bbeefbbeefb9ce73beefb8a80154f29545540a55154801548000aa51400630052b3e05154002108403e5994aa2abe5f94ac617ea,0x4411045118c2110c2118c617cc430842108ae2a8ae2abea500a5f814a07cbf295c577ca9297ff2b94e517ee2b8bf2fcaefbbe05281d284a5715d42fca5ffcbf,0x1932959b2d7f52b0352b3ff29668294a52a0a8098a5294c6418c6498c6f98a5294c6314a6318c6314a529842118451184611845118c2118c2118423084411444,0x18c2b1856318c67d852958c469086158c2ed952958c45508617652b0b5d5755656a5ab188aa3ec2b195d6ebffd6b5ad6052b0ac794ac2b10c2b10c2b0a567ca5,0x3ec614ac2ffe567cac2fca5f97fffffecf9585fffffdffffffffff9585f9585f94bf494bff94bff97fff97e1f97e5433fffffffffffffffffffcbf4ffff2fca8,0xb72d6b5ac6be0d673ace75bd7f5d17f5ad715f16bf88eb108e45adca11ce718ce751d4771dc711c6719ce7108e7f88ea3a8ee3b8fff9c6719c873ace439fec,0x16358d6358cc318fe33fc6718d6358dca31ce739c6351d4771dc731cc339fe339cfc3fcea3a8ee3b8fce1c67f9cff11cff21cff39fff5ad6b5296b170e702d4b,0x7ff8d7f1ffe31ac6b1ac6b1ac6be0c4328c43e0c7118e318c6318c62b5c48312c8b10c718c62358c6bffd6358d6358d6358d6339d6318ce338ce71ad6318d63,0xe739ce31a8ea3b8ee398ff19fe339ce789fe751d47fb8e7fb8e7318e33fce711c8731cffffff3fae6b9afebf8565195611a1691a568189651957f1c4711c471,0x10719c6739fe709d4751d67fa0e338cff39c4721fe73ffeb1ac6319ce01a8601b86b1ac6738ce718c63f8c5f1906b1ac6b1ac6b1fc671986718e231ac6b1b95f,0x37b38ce3394e7f88e7f90e729cee02d631b96e59ceb5ad635b8673ad6b59d675ffeb7396b72ddf71d6871d6b5b96e4ad6b5adcb7394c39ce31a8ea3a1c73fdc7,0xe75296b39d4b72d6b5ac6b50ce75ad6b3acebffd6a52fea3ac2a3ad4b52d6b52d455ad6b5a96a73bea730e738c6151cff51dc771fe719c6739fe709d6771dc7,0xe771dc711c6719ce711c2729ce539de7384e77286371ce761ce718d4751d67fa0e7face719c6739c4721d4751d0e39e8e39c4719c6739c4709ca73fce7a1ce8,0xe318fe320fe317c641fc6d1a0691986618c7f18c6218fe33fc6330ce31fc641b9df5386351ce761ce718d6771dc7dece7dace719c6739fe239fe439c2a39dea,0xcb5939fe13e52fd094a0c6f997fffd66297e427c0a5000e700635afebe1fe7e2c44208c73097ffaf9f3fffffffff18d6300d4300dc3e0c6328c6318cff18fe3,0x1cb39d62010093810b02560f9c0000c6e1806a180681ac631b06319c6718c63f8c5f190601b46800c6900c6618c6319863f8cff18cc338c7f1847ffac6b194c5,0x7f1ac631b06319c6718c63f8c5f190601b4601806618c631986398cf318cc338c7f184600386e18c6c0001ce000000000018060440007c010014a00c685ac0e,0x405ffe7a7d6801d20f83fff8080003e00286a18c6c0001ce01ad000000180d045a007c0100c607381f5ac0a52ce75880407ced0ac1f5b7e7000031a8601806e,0xe502ca03ac02283ff08160281600000028040594072816101fe098000f80800016e72c0a5016b7391f00f83f83e03ffebffceb00880ffc00001005fe9f58100,0xa01fe05fc075b00007c00ffc00f805f0101ff81e07002072000a0154001005200bf80ff02d003a00907c0007c010001f0016a52d6b039c0528bf00ca360000,0x15f003ffffc1f297ffffffffed4af854f2fd455403f5201f57c0856f7bffe6a9ffea2955ff8541ffd5f0394a739ca520004140b42c00f83ff003e01fc1c1b9ca,0x3e9ffddffa5c52bbff0b83ffbbff07dc577ddf739ce77ddf77dc977dc977fe007d4af8008283e057d4007ffff83e52ffea57d4a57c1f500bb2955bdab6ad83ea,0x4e119c2719c27384270841104487384112046309c470846308c6109ce1014a0014a07ca5fb94e517e52bbff77ddf02940f94bfffffffffee77c2a2b8aa0bbff,0x17f715687084b32fee42cce12feb2ac4b12c8e22c4e8390e821104050e7202e298ae3190e3392e33bee298ae318c6344c6419ce318c6318421384e119ce339ce,0x2847c8317c8110c238fff10846618cd0731c862d8b6216e5a18c3418c739885acce5b96e5b96b12d625b96e5b041631ce6216b11be2f844b73968595c5585c8,0x3e440984609104a130422080a1294042519621188c61a5281fe251951f186038c46848d281c62347c6840c66198661986619a8310d2310fe31c4630842142528,0x20c6310c6318c4318c43190831884310c6219083188433e862188fffff430ac2b02c433ec2b04c4218667d086190267d086090c0858c4218863101fffe1f87e1,0xe710821120e8fa3ff47fe7fa50318c6c1806a1a0031d1c31a0631986318c6719c631fc7f1d06208c23f8da330d0328cc318fe318cc31a067f8c6619c63f8c83,0x1423284a3284a5084a1082a5082208822088c61288a108c6118c212942fa11f60d8349926ffffffffff29506320a547cc8446283253f2110052800738031b182,0x3ea4ad0a109665fd51599425fd655896259144589500a9500854a086100854551546521463254637d4531546304ca518c631a26318c630842329465294250942,0x3fb20481204812108427ffd27c9d23e0c52a0c0ad4b0b16c5b18a531868338b5994b52d4b52d625ac4b52d4b6294c6082c0ad6237c5f0896a52c2b2a8ab0a90b,0x3efa042f78434a042f78434a063f8fc2278822a0be2f8b828882208822088220883817c2210842e84218048f2049d2042f7843df87e427c2f7843de87e426fff,0x10148d3140ff128cb1f8c211fc230c07188e311c7e30846330cc330cc330ccf188651887b18e231842108421087e1f907888bfd8902218e3f8846618cd40d021,0x20cded9b66f7bdec2c2b0ac1310cfb12c430216199fdc586d89852bd82db0a5630216058cf877ff87e1f87e40898460bf00c021fc2010ffe10c201118a32fc23,0x6368c6318ce338c63f8fe378c41184661a0691fc65198631fc631986308cfb18cc338c7ff8c7f20c706418cfc20c0b18c0b18c631852b190833ec67d852b190,0x6538d8cfb18052800738031b0acfb06c1b16c59d871058c14e6b5b3ff66d8c2ace55b02c3b16b6199161591fb1842319ffffff18c6360c2018dea18c0370fe3,0x19b14cff3cc42084413fffffeff3f9fec67d8c18d8318da318c6358d83f8d8358c6318c63ffc6321063080637a86300dc360c6319ce3788630846309c6518f63,0x1e1fbfe1785e1786818043f806100c201fc02f7bfff804300fc3ffffffffd8360ca629a7ffcff3f98c84a51f297ff37e318fcc52c7ff27c9ff814a001ce00c6c,0x5d4853f093e409124090240912409084204df324c937cc4363e6e90c137cc1324df310dd310c6318c184021842100fffff86108403fdff7fdff6180601085e1,0xe619cc61814a001ce07f9fe18c2390e230cc63186639cd44d12fa3def7d129a3ccf324c9344d133c4f1504917c5f11846160581604916058160d81771810842,0x1f0251f27c88227e921289f85244fdca77c0052800738013954539948399c9399df388c5398c01a8601b8661986610ca731fe630cea3a8ee3bbe731cc6318e6,0xa53006c67ca328cdff8360d97e4297e4fffe423fff0fc9f4a3e82a525fb5a8295294ffe9f9be3ffd23014a04013fa7d20427e0fffe3a7d2600ffffa06619be9,0x684b19ffa349d0cc837d0337d20f813ffa129413e8ffd044253f4fd344fc290a4a5f95056b4a529525435b3630bf294652946107ca529400ffc059fc1f29465,0x3fffa3e52ffedffffffcda16bffffffe1ffdbafff494a5ad4a52d6a10549505415094a5a96a4c91fd091a58c484092bca902009a25b44a5006a0093247f424c0,0x13f4a5294a525fb5bf2950547dadfb5a8fb7f36ce6569665807ed2b5e5fb42d423edffd0d9ce652b7ff6fdba47f5ffebe52e9bfd6bedfb77afeb6dffdadffd1f,0x1ad6a525695250b4ad2b52dfa5252b7ed6ffe52fdbfffd2d4b7ffffd2dfb5bff94bf4b529fa7e96a5b44fd3d485296ffffffd294a4a92a5a94b52d4a5294b7e9,0x56b4ad]) (hintWords 1024 51 [0x4b12c4b1b04b12c6c12cbb3d8bb0b8510b8bb1444b0b8bb12cbb12c2e2ecbb12c4b0b82e12cbb2ecf6780493d9e679449124f6790f678c2713c2f15c571a469,0x160b42d0582d05c2d0942579cf61446d144f612c4b2ecbb12cbb1444b1444b3d84b12c0e2ecbb144bb12c241444b12c2f12c4b3e04b12c5112c743e04b12c4b,0x14511832118327d01722df33edf27c4247c1ea0902409424095ef7b824090240956350c12049ed7b017049e90941705c1705c617adea7a5e807c2d0b42505816,0x571184f1a4242ec120580a029f1091ed0280a0380a2ecbb2ec6c0280a129650cd4612833128333e40a028f93e433129f47c1ec13deb09d851181f1a44659032,0x5112c4b0280a12c5112c741284b12c4b12c4b0280a0280a0900a2ec4b1b04b0284b0280a0280a02851028bb0284b028bb0284b0284a0280a028bb0280a12446,0x1fe059fd3f9fd0482d7f00e7ec2409024090240902405812049fa048127e5f8049f77dc617d9f50581208c220882305816058160280a0280a12cbb0284b1444b,0x12048290a4167ec120581204a0a824258202581c167d94881816401fa048163fe05810162ecbb04d6751c2780c273d82280816598540380e08cbb80413801ff,0x21509069852085a54a1bc9381c0a0281602a01029681500a028130280a0900a0288f84c8b84a118401283e0e058fb2241283416090244060c82d490a82a05c12,0x2228860b8260509e2087c2761a1e08a1d1344d0884d5ac2252c4d0882209e038721b13dff7e04f1a42213469039044090286a1905a1808c2240a170596a15216,0x16d058130480e04a0c828bb2ecbb2ecbb148231496c08d4c14823148232ecbb2ee00090247e46c08c521b0270380e0380e08c230380e0380e09e1484c2789223,0x1604c12038120a906304c107024194240702a05c29048122ec240481218855402252ecff2ecbb2ecbb2ec13048135b82e1602e0b82e04a26894bb39ce739c58,0x1004002a53c558ba2b8a0ff05e308be2e04c120bc2f5382f0bc2f0be2d1e87a1e8128b07a8ac7a1e87a1ea2a8a628811e889c2d0b417058160b42d05c2d0b56f,0x1eb74da25c1518c22d8a8691a42a0aa350a82a4350d3001c5401c8bc2a05c2a0a8290a82d0a8298d02a0482a0482a048128cc0a8a50a8c82a0280a21d0040231,0x1521bc6f24c6f24d004000a0281202a380280a02812048130280a0280a81dbb2ec413fc6223e378d812095f6184618182007c1f0b42d1d41f05a358ce328c605,0x4f10a3e1084f18c631086313c4254c4f18c4f1a44207c4f18c69108638f63c401118edbd2ec411063a3fc17188551a639049002509404812821bc1bc423fc6f,0x91001460a145bf144512ec518dc511084119041550641b051104641450f1445143e3913d0f13e4313d0f13e4213e314010f906408fe096f84f13e361090f])) n48_cfg n48_l7 n48_len7 rfl (by decide +kernel)
def n48_d8_3 := [[BH,CQ,DL,EU,GP,HA,HX],[CQ,DL,EU,GP,GY,GZ,HX],[M,CQ,DL,EU,GP,GY,HX],[CR,DL,EU,GP,HA,HX],[CK,DL,EU,GP,HA,HX],[CQ,DL,DO,EU,GP,HA,HX],[P,CQ,DL,EU,GP,GZ,HX],[M,P,CQ,DL,EU,GP,HX],[CQ,DL,DV,EU,GP,HA,HX],[AH,CQ,DL,EU,GE,GP,HA,HX],[AH,CQ,DL,EU,GO,GP,HA,HX],[AH,CQ,DL,EU,GP,GZ,HA,HX],[AH,CQ,DL,EU,GP,GZ,HX],[M,AH,CQ,DL,EU,GP,HX],[DL,EU,FR,GP,HA,HX],[AC,DL,EU,GP,HA,HX],[CQ,DL,EU,FY,GP,HA,HX],[AK,CQ,DL,EU,GP,HA,HX],[CQ,DL,DX,EU,GP,HA,HX],[CQ,DL,EL,EU,GP,HA,HX],[DL,EU,FS,GP,HA,HX],[AB,DL,EU,GP,HA,HX],[CQ,DL,EU,GA,GP,HA,HX],[AI,CQ,DL,EU,GP,HA,HX],[CQ,DL,DY,EU,GP,HA,HX],[CQ,DL,EJ,EU,GP,HA,HX],[AP,CQ,DL,EU,GP,GZ],[CQ,DL,EU,GP,GT,HA,HX],[CQ,DL,EU,GP,GW,HA,HX],[CQ,DL,DR,EU,GP,HA,HX],[CQ,DL,EU,EZ,GP,HA,HX],[CQ,DL,EU,GP,GU,HA,HX],[CQ,DL,EU,GP,GX,HA,HX],[CQ,DL,EU,GO,GP,GZ],[CQ,DL,DT,EU,GP,HA,HX],[CQ,DL,EU,FA,GP,HA,HX],[DL,EU,GP,HA,HH,HX],[F,DL,EU,GP,HA,HX],[CQ,DL,EU,GP,HA,HL,HX],[CQ,EU,GP,HA,HL,HX],[G,CQ,EU,GP,HA,HX],[CQ,DL,EU,GP,HA,HP,HX],[CQ,DL,GP,HA,HP,HX],[H,CQ,DL,GP,HA,HX],[L,CQ,DL,EU,GP,HA,HX],[DL,EU,GP,GZ,HH,HX],[F,DL,EU,GP,GZ,HX],[CQ,DL,EU,GP,GZ,HL,HX],[CQ,EU,GP,GZ,HL,HX],[G,CQ,DL,EU,GP,GZ,HX],[G,CQ,EU,GP,GZ,HX],[CQ,DL,EU,GP,GZ,HP,HX],[CQ,DL,GP,GZ,HP,HX],[H,CQ,DL,EU,GP,GZ,HX],[H,CQ,DL,GP,GZ,HX],[CQ,DL,EU,GP,GZ,HU,HX],[L,CQ,DL,EU,GP,GZ,HX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l8_3 : LevelN true n48_T 8 n48_d8_3 :=
  levelStep_fast (nl := 335) (nx := n48_x7) (hintZip n48_h 5744 (hintWords 32 102 [0x1cb0006a1806e1c46b19d6759d6759cab29d6788e271814a001ce0116b20f91e106b89cf158565395613a1693a568389653957f3887f3c466394a712c8722c47,0x18c630a5679852958c4210861665294ac2ccbf614a5631084219f2958566ca5630b3f7a6c294be6310847d812958567ca5630bf9fe7ffffffffdca77c0b52c0b,0x1852b3e52fcbff94bff953ffa5852b0252fcbff94bff97fffffe9fffff2a19ff97e5fa7fffffe9fa7ffffffffffe5430ac794ac2b2052b0ac430ac43185630ac,0x3a410842175252fd05294a549501294c9324dff94bf304a5320c937ca5318c6310a509124410a521b1fe90c6e90c5f9585f959f67d852fd852b0bf294a5f9525,0xe5594eb31c6730ca53814a001ce0116b20cc631866588e43896b39d74494af414a52952543ca5324c937ca533c451204917c451184611045110441104511b02,0xad430ad430ad2959f2b7652b7e52b5ff294adf84a52b7ee53be05a9605b96000d4300dc3f8d6309cab29ccb41ccb49ccbf9cab29c4b31c4331cc33aceb3aceb,0x13f4ffff2b53f4fcad2a58c2b5a56318c67dad2b5ac43508697e52b0adfb1a56b188d210c2b1856eb4d615adfb188423ec2b1856fffffb75ffea052b4ad794ad,0x51344e789bed6b1ad6b4bf297e56b1ad617ff2b7ff6b1ad617ff2b5294fdbffffe5695a5695a52fd256fca56fca56d3e5295bd094a56952c4ffe5ffdbf4b7ff,0x14300dc3f8e2309caa29c2a41d2e49d0e31c4629f9c31ff1e0ca71707f3a8fc51feef9ddf398fc31e3c1c4fc1ffe702940039c0fc7f11f23c88fbc27c4721f1c,0x19b0027f213ff415292fca5414a94ffff4ffff37fff320df37fe4f9104fffe4014a04011fa7fe04a4c037fffa7fff07ffff801ff909ffb94ef800a5000e70003,0x3f44fd00fa008fa3ff47fe0fa52c67c00ffc21f94bf2a0a5294a52a4a82958564fe5294a529be529a7f214bf24ff32041f294a5003ff01666018a5294a5f83ec,0x3739fff39ffff0fc3efffff494a94a4a5420a82a0a82a3de47fc847d068a22667d89fcd1ffa11c41be8f9bffffd1ffa09147fe8223fffffe0797e5083e802289,0x3e52a0a8f78be2fd1f9cfc82fca52ce7ff9665fa3ffffd1f297f39fbdf9ffc52fbe89ffff47ca5fcfd3ffe73f7fffffc3f797e529601ffd089fff347ff3994a5,0xa94fca5ffca5fa7ffffd3f297ff297ff4fffffffe9fffff0fca52943f4a525297ffffffffffff0fc3fffe7fffca54a5294fd3f4fd3f4ffe94ffe9fffff2cca5,0xc2308220890248822408d81742210842ea509820902048922081204892208421026f992649be621b1f3748609a0641926f9886e9886318c6294a5f94a92fca5,0x62198e63986732a07520ee399c731cc631cc719cc302940039c00a11f3184721c46198c630cc739a89425e843d0142528099e64992689906089e240922f8902,0x3ff098df0990c2b0ac0b10cfb0acfb0c66199f4159f3099f421823098441182441ca7400052800738013954539948389c9399df394c5398c01a86600cce19866,0xc748d271a50702940039c00a11f1a52948c8911c87124df39fe68318c4318c6310c6310c61a0c6192c4198c31986831864b10c618c6319810b1894b10c620df,0x18c4a588631094a5294912261182487e1fa5ca7400052800738001a8601b8691a4693954538546389c93a5c9395253f1263a4693886782a07524ee3a5c741907,0x1e609926f9886e9886318c64b18c4318c6312c6312c6252c6252cffd896250c2b0ac4b12cfb0ac333ff6159ffa5864b210631296218c425294a522621824b021,0x1e10a521099e64992689a26089e208922f8be2308c20882208922088223605d0884210ba90a60123c8122481204812248121084099e649926f9886c7cdd21826,0x148399c9399d3394c5398c600cca1806e1986618865398e6184ea399473392771cc7318c731c6730c0a5000e7003f0fcc611c8711866318c331ce6a24297842f,0x1852b1864b3ec618c6319852b1894b02c67cd3fcc2637c260b0ac2b3ec433ec4b10c3198667e65614a264e7f608c26102460bf0729d00014a001ce004e2514e6,0xe5e14fce18ef194e2184ea3854783a0771cc731e2389c6109c0a5000e7003f0fc7cff0232044721c5f37ce7f9a0c6320c0b18c0b18c631852b1864b266630c6,0xcd635ac6420cfb19c6c62dfb44cfb04d635ac6042c0b19f6ffff0b48d1308c1343f0fe0e829df84000528007380d1a8601b8711c46638945385483a5c93a1df,0x21785e1fbfe1785e1786818043f806100bdef8403f807e1087e18320d6fe106058d6858163181635ad6b1b16ffed8b1a1695a5699a867da9621bffb0ad2b5ed,0x22331e2730fe3f8cf0540ea41dc7439083fcff3ffff38cff1814a001ce01022390e2f87fff8ffff846139fe1840218421e0fbfef86108403fffffff7be180601,0x3e90c20147fe8e445f8fc51e7ffc4c6290842147fe82045f27c5f0ffff4c7f10a43f0fe0e53a0009caa29c2a29c4e49d0efa940fb9df17fe729e9f00d4300dc3,0x10b395653ace338ca53814a001ce0116b20ffff9064588e43896b39d70fa3f0407e5897e1097e6fa7e8ffe1f0fffff97fff97f4f86098c5284ffe84fffffffff,0x12429424491042948420be420be4247ff8908927c9f8394e8016a5816e5800350c0370fe358c272aca70ad0712d2742fe72aca712cc788e2730ce5594eb41d67,0xa7114a52947fffc2309cff824a5820a5294bf2a021294a5087e832529423f1294a532425294a94252942625294a9294a1294284a51c2979c88a3188a298c63c,0x3f0fcae2a9df2c00538945395453a5c53a1c05280073802294e5394a01a8601b871194e539865194653a8e551e0e81dc509ca729ca538ce302940039c021447,0xa5294a5294a9294a8294a5294a5294a5294a5294a5294a184631097e5294a5294a52943080785114a5114a5296318c4a52942108485114a5114a529431fc43f,0x3e419162390e25ace75960881505a060543de544210823e52fe012fca144210823e52fe012fca1fffff440300a0252bc3f297e10fdff0bc2f0bca5294bf2c0a5,0x9f27e0e53a005a9605b96000d4300dc3f8d6309c4b29c2b41d2b49d0bf9cab29c4b31e2389cc309d670acf05c0eb395653ace338ca53814a001ce0116b20fff,0xa8f84a529421421314c508fc4a5294d1084a5085108c628894a52c4a5284a50a210470a5e72228c6228c6318f22429424091042948420be420be4247ff8909f,0x22c2058088224083817c221084225024e87a14060878484ea08f20484210882202f787ff2749f45288f909f0bde1e909d45288f909ffffff804a5820a5294a8,0x3ff77ce883be742107fffe7f8fe7f8c0a5008111c8717c0e7002847c7fffc23087e709fffa05017a10f405084202f78514a222847c2278902a0be240b8288822,0x3e108421f87e808501423e1fffe1fa4e2514e1541ca7401f138a749df04380a500a8f9ca7ffc0e702001fd4388cc789cc38007f70fe340c27fabe70a9083a0ff,0x10137cc837cdc320c1104481044112046f8be114022ffc5040bff17c481184610842107ff0c0280c11ffa3f0423e80a3e8fa1084403fffc3fffff047fff47d08,0x3ff8a7e9445318a12847d300fe7f0f2228c6228c109fa51c4239c4c6318f121084240e222ff62408be84a501423e14fe3fffe210fd21f87f00a030423e80a108,0x11f42108807fff87918f208fffe8fa11c084210ffff0fd010a02847c3f0fd292a4bf0860942608899254252f8a108fa02547e2547e284a5010fd3ff852842109,0x10c1204c2208c122094260847d014252809be641926f990608421425280a11f37c26804dff9a0937d26f9906318c6ffcdf0983ff860140608ffd1f8211f40511,0x18c4310c6302c4158c2b10c614ac6210c43188614ac6210c43188fffff614ac6210c431880ffff0fc3f0fd0c2b0acfb1e8433ec295856210c333e8430c8133e8,0x37f9cf61f843f0c1e10a11f0bfff0fc3f0fc3f08601ef42f7851f7a2014051f42108805ff787ff0fc3f44210823e847e017fde1f843f44210823e847fffffe0c,0x8803ea4210afefeafefeafec1f52a00087ea0abff040300802847c3fffc3f087ea0abffa50287bd100a1084402f7bc288421044d08fc02f7bc288421047d08,0x3e1fa20180501423e1fffe1fd0305154f2fd4154200dc000fa9500151f5155ff81080400afa813ffd5357ff00421f87e00fa11f8060afabfffa82a4214857e1b,0x20fd601800a0797600821b07c05a941bafc13acc1baa100f8035083f5807fff86100fe1047fe88051f47d0842201fffe1fffff82210fc3f047d08f87e10c021,0x11bfeffbf843f84000dfd10001080401adfc0086a1007f48d403007c1ffec0102200fc360403e045500dd7e0dd7e0dd415a86a0042b0080354575bafc350d7e0,0x3c1085f3ffff3087ff440300a02847c21fcffffcc21ffc3f0fe100a3ff44028421100ffff0a2108411f423e1f84300a20180501423e1fffe1fc03fffc30fc3e8,0x3ef2fbe10c2019c2089fd1009513f151f9a1084403e0ffffffbe10a108423f09c11044fc84211f9c03f9fc3f9cfd3f6e704421f87e08fa11ffce7e9fbf30f821,0x10ddebedfeb6d7ffff0b7e1f87ed807fff86100fe1047fe88051347d0842201fffe1fce7f82210fc3f047d08f87e10c021fffe1fa20180501423e1f87f40f825,0x3ff685a8823f09c10dfcd0d423ed805bf6e910d421afe91afb7fafebed0fdad805100c0280a11f0b7fffffff087edd7c3a8060d2b5e5fb42d84e1ff95a547da8,0x3ffffffffffff84028ffd100a1084403fffc288421047d08f87e10c0288060140508f87e1fc03fffc30fc3e847ffffffff0fc3f4a528fb5b00a108440306fdbf,0x185430a861585632052b0a561585620ac830a52b2652b0acf95884210c2b185830a52b3e52b0acd95884210c2b185fffff614a5830252b0acf9588423ec2b185,0x18c44185f958c421086218c47ffffb3e52c18c421086218c407fff87e1f87e863ca8615940a1852b108621934219f4219f4219b421814219f4158f29585640a5,0x821886218c8050c4158562190617e56310842188]) (hintWords 1024 51 [0x5314c0a0286c0280a1282445c241284a45c4a45c240280a0280a0280a0280a0280a0900a0900a45c0a1280a8ca4411869118881188811888118889164403812,0xa0280a1440a0280a1280a0280a13cd78cc4f1184f4604f119181190f9186907e4791812038120941f04812094161d40a0280a0280a0900a9140a028bb0280a,0x650900a028240480a0480a090120480a028bb2ec8f23e499201209634090247ec120482d0b42d028d80280a028511440a0284a1451912851028bb91c6c0280a,0x290b41c090650901c35cd735d1e35c1204a4c09012048bb2ec691a64b0482a6402955c2a250940481224c930a82a0291b0281205c0a0480a04a4a0918f0a424,0x2529460b125921004010250368da100405604036840368400a8d735cd735e4f35d0f35e4835c69100d71a4d70902a4781735c2a4791e93a4d091910fc3f100da,0x1e0903f56424078533703f3703f0a8d82ec24090d8924242ecd81b03f360531b0d80902a090240903f0fc2436024090d8090240aa4b0aa5435e350a82a94c49,0x255100781e20e7c82d1d4160481204c1204812048411043d0f43d0903f0903f04c1204813090241de0d0b42d1d41614cd80a82a8306d0905314d931003f3703f,0xa028335cc331603313c4f84c497d049124495c95b962561a46996012048130481284a1195c425c4425684210a568443e0f83e0f83e0fa0f100401001204c12,0xa0280a0280a0480a0280a0280a04812048120480a02a380280a0280a0280a0280a0280a45c0a0291745d1745c0a0280a0281302a4a02a01029df2edd465433,0x2257a4b8e65a851e0965d5709a865c691a5765765a0488822088222595d4325703204c120483f0fc3f1603f0fc250397408c580280a0280a0280a0280a0280a,0x25b320cc9349e278cc270cc27218788bb759c56a59a2709c5e09c1609c2709c8ea17160170b42d0b417058160582d0b41604812100401015f100401002503977,0xcc28ca328d7b28ca3160a328ca3284a12597a05816284cc258162789e3309c2709e98a61278c827a6097e5e9749c3309c93a3b2709c2717927058270cc85a5c,0xa504c1304a162c0b08692d4b4c82c0cc05c174b45820481330a328c81994813208128ccc28e19990a3160a328ca328c812041298c8120481330a328e3d20481,0xc81a4692789e5f89e1609e2789e27a3e879d91a4691a469160691a46907c1f2981f998a607ca69404f07ca629a1d15c4f15dab15dd7719aa66d7c29458294a5,0xc827a673209e9d674278c827a739ca719c26f9ba52900c82789e2797f27858278c83221c9b66c3226b13c4f9aa699a2518fc9e3209e3226787de4769c86b19e,0x692048160481204582048120481320a1284c828653904c82858028458284a1320a199e799e277284a1284a1124a1320a199e2076dad15ca12867613c691a49e,0xb007c581a481320819ecc820680204c82067f9fa6f9a622794c89f481160812048120481204819f081204c8204819ee43204819ea6e9a221125dc67c692041f,0x1e6320b02c0b02c0c82c27ba184fa144fa104fa0cb0160b0320b0320b03227b9504f3222313dc96b84f320b06084f2c0b0160582c0b03228213c4f13e811a44f,0x320c8779cb6c5a1321842d0582d0b42d04f8706913e87775ca6c1a01a446119832c858118b2118b2118b2320b02c0c82c224])) n48_cfg n48_l7 n48_len7 rfl (by decide +kernel)
def n48_d8 : List (List Nat) := ((n48_d8_0 ++ n48_d8_1) ++ (n48_d8_2 ++ n48_d8_3))
theorem n48_l8 : LevelN true n48_T 8 n48_d8 := (LevelN_append (LevelN_append n48_l8_0 n48_l8_1) (LevelN_append n48_l8_2 n48_l8_3))
def n48_x8 := toC16 n48_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len8 : 249 = n48_d8.length := by decide +kernel
def n48_d9 := [[CB,CQ,DL,EU,GP,HA,HX],[CQ,DL,EH,EU,GP,HA,HX],[AS,CQ,DL,EU,GP,HA,HX],[BT,CQ,DL,EU,GP,HA,HX],[CH,CQ,DL,EU,GP,HA,HX],[CQ,DL,EU,FT,GP,HA,HX],[DL,EU,FT,GP,HA,HX],[AA,CQ,DL,EU,GP,HA,HX],[AA,DL,EU,GP,HA,HX],[BU,CQ,DL,EU,GP,HA,HX],[CJ,CQ,DL,EU,GP,HA,HX],[CQ,DL,EU,GP,GR,HA,HX],[N,CQ,DL,EU,GP,HA,HX],[BV,CQ,DL,EU,GP,HA,HX],[CM,CQ,DL,EU,GP,HA,HX],[BX,CQ,DL,EU,GP,HA,HX],[CP,CQ,DL,EU,GP,HA,HX],[BY,CQ,DL,EU,GP,HA,HX],[CQ,CX,DL,EU,GP,HA,HX],[CQ,DL,EU,GC,GP,HA,HX],[AE,CQ,DL,EU,GP,HA,HX],[AX,CQ,DL,EU,GP,HA,HX],[CQ,DE,DL,EU,GP,HA,HX],[CQ,DL,EU,GP,GV,HA,HX],[O,CQ,DL,EU,GP,HA,HX],[BB,CQ,DL,EU,GP,HA,HX],[CQ,DH,DL,EU,GP,HA,HX],[BI,CQ,DL,EU,GP,HA,HX],[CQ,DK,DL,EU,GP,HA,HX],[BL,CQ,DL,EU,GP,HA,HX],[CQ,DL,EI,EU,GP,HA,HX],[CQ,DL,EU,GP,GY,HA,HX],[P,CQ,DL,EU,GP,HA,HX],[AH,CQ,DL,EU,GP,HA,HX],[CQ,DL,EQ,EU,GP,HA,HX],[AM,CQ,DL,EU,GP,HA,HX],[CQ,DL,ET,EU,GP,HA,HX],[AP,CQ,DL,EU,GP,HA,HX],[CQ,DL,EU,GE,GP,HA,HX],[R,CQ,DL,EU,GP,HA,HX],[CQ,DL,EU,GO,GP,HA,HX],[T,CQ,DL,EU,GP,HA,HX],[CQ,DL,EU,GP,GZ,HA,HX],[CQ,DL,EU,GP,GZ,HX],[M,CQ,DL,EU,GP,HX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l9 : LevelN true n48_T 9 n48_d9 :=
  levelStep_fast (nl := 249) (nx := n48_x8) (hintZip n48_h 4743 (hintWords 32 102 [0x1f4a528f33cd4350d1344cf13c541505f17c5f308df163027e0581605fc0b1811b02fe0581605fc09f8c09f8c0a98c0a98c0bf8c0bf8c0be6c0be6c0bb816302,0x810bde10d281f909fe91e279202e9282a13a2e93e2e93e2e93e2e93e2089e208a82f8882e0be2c6044110441104411044f8ba4177a2e8b02fe054a528fa3def,0x1f4a5291fc7ef13c541505f17c5fe0a3f16058160581605816302fe05fc0b02c09f8c09f8c0a98c0a98c0bf8c0bf8c0bf8c0bf8c0bb816302e8421f848f20494,0x86089e208a82f8882308c227c5d2088220ba4113e237c5d20bf8174581402f13c3d174341503d17c9d17c9d17cdd17cdd16302ef454a528fa3def7d294a3def,0x1e278a8248be2f88c230b02c0b0248b02c0b06c0bf8c084213f1813f18151381513817f1817f1817706f8b02f8b02fe302e8421f848f204942042679826a1be6,0x3f8c602f78434a07e4273fdff7a4e93fdff7918f3a4f87a4f87a4e87a4e87a4f93a4f93bd2749ffe31fc63a4fe3a4fe289a25f47bdefa2534799e64992689a26,0x3bfeffbdef7bfeffffffffdefffffffffffffffffffef7fffffffff7bffffffff4210fc2479024a103d23c2f2403d250342743d27c9d27c817bc21a503f8909f,0x5f17c5c1444fc604fc6054c6054c605fc605fc605fc63ffc6302f8b02f8b027e3027e302a6302a6302fe302fe302ee31f1605f16058c0bfdff7fffffffff7bf,0x3e6e9bfde93f47d3fffbdfffd29ffbdfffd29fffffffbdfffd29fffffffffff7e1f8a6298fe3f8fffffc7f14a528fa3def7d294a3def7d294a47f1fbc4f15054,0x58c0ba90a7e123c8122481099e649926fc4c4f98267982649be6218c6318812048920484213f8c749831b043402f33c3d375343513d37c9d37c9d36306f9ba6,0x294a3e84791e4a128f7bdf4a5291213ef13c541505f1105c1444411044110582605fc109817c82f8842c09e4c09e4c0a84c0a84c0bb827c9817c9817c5817c58,0x3e8e95e579605e9688a17a8294a52a0a8c60a129428a511fff4bd2ffff297e129428a511fef4bd2ffbf297fffffe4294240911de93a4c17f8213f8e9304c1314,0x10543ca57a294444a5fbc451205417c4517051110451104417f04c17022605f20842109e5c09e5c0a88c0a88c0bb82fff8c605ffe31817c5817c5816302e84a5,0x1e10d281f909f0bde10d281f909ffffff2048120481fe09d26084fe3a4c749827f100bc8f0f49d0d0940f498c13ffe93ffe93fde93fde93bd252852bd05294a5,0x29444508f844f1205417c4817051104411611815301089020e05d08842109e1c09e1c0a9847518175181771817718174581745816302e8421f848f204942042f,0x3e427c2f78514a23e427fffffc81206980d0984108421298e9304c13140bc940f498c2284e9284e9294e9294e9294e9294e9294250280bd087a028421017bc28,0x3e113c411505f17c5c144580e04fc0422088220883817c22108427e0340e0540e05fc605fc605fc605fc605f1605f16058c0a814060823c81220880bde145288,0x2940fc84dffffdbf0179301204812108423f1d26098263180bc342503d23c9d23c9d23dfd23dfd23dfd23dfd23de4a06810fdf4085ef08694085ef086940c7f1,0x36f17dffdc05f87d3417e9f4c05fffc5fffc5ff9bff16c5b17c4917c5f11be2ff042f885f1745ffe05fff45813c210bc2479024a10217bc21a503f213e17bc21,0x3e699be6f9be6f9bff37cdf37fe6fc7f1fc7f1fc7f1e9b11ec70637e3f898d1f9be9da7fffef7ffa53fe1b6649926ff0dcf9b62d8be248be2f8be6f8bff37e1f,0x46f8bf1108421426f13e70143f4153f017fff17fff17fe6ffc581745d1605ffcfffffe73ffffffc22f33e30342343523037e3f37e3f344d1344d1344d137fe6,0x3e6871e67f20682686a2606ff3e6ff3e6ffcdff9bf8ff3a6ff7fcc1bff9fffffce7ffffff89a2689a26fc4d1f9b6298be2f8be2f8bff37cdf17c5f17c5f17c5f,0x3e2ffc5b16c5f17c5f17c46f8bfc10842174581745817d3f4fffffffff4a7fc370c9324dc370df37cdf324df37cdff9be6f9bfcff3e94f3fcff0dfe7f8637f9c,0xbf27c88fffa4c17a5fff04214a427fff27c9f27fffdfffffef7ffffffe1b66e1be6e1b86d8b62f8be2fffe2fffe611850dbc4fdc050fd054fc05ffffe6f8be6,0x3e5f9be2f9be2ffc581745d1605ff94bf440af2bcb02c0b4450b0414a52950547fe5f94bf47fe8ffffff97e5ffffff94bff94bf47fe8fffffffcbffffffffc85,0x3ffffffffffffc7fbfeff1fffca5fa0a5294a82a38529906f9b8529b6228902f8bffffcbf1184611045110441104511be2f9042108502bc4f2c050450544405f,0x3e110842174581745817fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff87dff7fe1f87e9fa7e1ffffff,0x114a5301ea3a1c220140608441014210809a0641a86e190608a0282282a7e9f12046118500bc4f0c050823e880be880be680be680a9410441120411044811be2,0x5817458140280c108820284210184030453f447d08f86100d3f4a5208fa11ffffff08421404280a1140fe9f0d0340d2017a1e18221047d1047d1047e1047e10,0x201c0601086010bde10c201099e609a06e1b86805e27fde11405f17c461185080601a0a8180bf080bf080be680be6809ef10441104411044111be2f84421085d,0x217bc21840300bfef086100fffffbfef7be010c201feffbfeffb08421084210bc2f0fdff0bc2f0be100c0340d0300fe100fe100fe100fe100bdeffe201e87fd,0x126fffe6ffff0fbccffc0d04d0d44c0dffffff37cdf37cc937cdf31be637cdf37cdf37cdffffff4a7fffffff37ffffffe6e9bffc7fffeff0637fe6806010fe10,0xa52950547fe5894b347e28ffe3f8fcbffffe52f11ffa3fcf97e5ff3e52f3918f0852c491223a4c17a5c10852909f8fc9124491fa7e9ffffffffe94ffe6f9926,0xa5320c937ca5318c6310a5f9124410a521bfff90c6f90d02bcaf2c0b04d0b44c0bff97ff37cdf2fcdf2ff1f274bfefc982ffe52fd102bcaf2c0b02d1142c105,0x39fe73f18ff9f8fe3f8fe3f8fe3f8fe3fffe31fc7f184dff7ce1f87e9fa7e1fffffffc7fcffffcfff11effb1c7fe9297e8294a52a4a8f94a649926fffff2fcdf,0x1103528609a0641926f9906318c681be6f9a0608421425280a11437e9f09ba6fc301fc3a1c18d409bff9fffffce7ffffff8ce338fe3ffffff8ffff9cf9ffff9f,0x284a50142289fd3e148681a412f43d3044209fa608fa608a513f4c11f4c1184f51d4e1104a130422080a129404d034134353e9f9906805e6786068413f440df,0x126f9be6318c681be6f9a06084210a5210bc2f37dff09ba6fc301fc3a1c18cf09a094260844101425280a629a7d344c1314a12184030427e947d08e263148421,0x3e1785e17c20180681a0601fc201fc2017bdff8403f840380f43d0e03048530085ef085290c02f33fef4992699a66840304d0d44c0df840df840cf7982679826,0x21047ffff84210a02140508a75180f438407f4f8681a06900c021fc2010bde10c2017fdef7c02184431fc7f00bfef086100ff9fe7231e042108421085e1787ef,0x1e58161045285fc205fc205fc205fc205c13a5e9305805018211040608a229f4402f43c3044208a510184028a511f423f047e1f8410184028a511f423f047e1f,0x3e12942108421295fd0e0bd2e021fbfe1785e17c0252c105294bfffe858202528514a23e52fc2528514a23e52ffffffc8528481220852909fa7c9425094815e5,0xbf840bf840bf840bf840b8274bd260b00c0a5fc201815e57fca58143081605a0685805ef284a5086100fca5fc03f2fcb0084a5086100fca5fc03f2fcb00ffff,0x301fc3a1c20284503fa7c340d034804a5821ff2bcb029505404a50a21047ca5f84a50a21047ca5ffffff90a509024410a5213eff91e4791f081608a1688815ef,0x1e880608fa3e882208fa3e8822017fde1823f4fd208823f0fc3f0fc208fa11f805ff78608fd3f482208fc3f0fc3f0823e847fffffc3408681821e1f85e8ea3f0,0x3f4fd3f4a5294ffe10fbdff843ff87e0ffbe10fffff87fffffe0ffbe10fffff87fffffffffbfef7fdf0fbfff7fdff7ffefffdff7fdff8502f43e81a502f7a11f,0x41ef841ef87ffffc1ef87fffffffffbe8fa769da77f4ff69da769ffc3f4fd3f4]) (hintWords 1024 51 [0x1751025059434e81f0b41607d4205c165042505c1705c170581605c1605816058160581607c2d05c255001705c160b417058160581705816058164fc2505d3e,0x5816157558175555405d474e81754c1f07c161601654816544165401653c1605c165381607c255354c05c170594b0594a0581f07d495214705c170581651945,0x1695a167599655916305d625841705c174e54705c1705c1705d6057c1705c7551c1705c1705c25058175781f574585701f07d5b1605807c1f569595601f07c17,0x170b4170b42d0941605816058160b42d0582505c175e8255214205d790597807d7705c161d57609416059395d5745cd725c5705bd6e05d6d05d6c05d6b05d6a,0x18205c176058007c1f07c1f07c1f07c2d05c16058160b42d058175fc1f0b417058160582d0b41609417058170b4170b41605825094255257e05d7d5f0165ec1f,0x18f6398d6318b62989620172ec160581605817059870582b059860582c0598505816094160581705816058160581605c16058166101660c160b417058160b42d,0x162058bb2ed9d05816094160593b058160599c0902466d9a6659865c240919665425095940581664d92091916401705c17058170582d0b42d0b42d0b5615382d,0xde05c1605816058160581705c1705da90942505c160593b05da805da705da62ecbb695a468da2684bb2eda067d9e2ecbb05816378de058160b42d0b42d0b42d,0xbb6e5b8095b7094bb2edb62ecbb2ec160581609416058bb2ed3c0581605c166d41605816058bb0581658c166d0cf6cdb26c4cf33db06bdae6b4cf6b1ab6a8de,0xf970c16059c2704f93e5c0095bf09425095be0941709425095bd058f93e4254f0250942505825058166a81664016600f96f0256ec255915f54545058166e8bb,0x1605816059d209c27745d00380e73c160581605dce655cd731cb05dca09425095c905816721c72edc62ecbb0941605816059650582505817059c505816059c4,0xe76dda09c27765d80380e75dd609425755d405827059d30380e058250581609425058166ac166441605827059810580e0397f058250597a059665815205946,0x1eb094177a9e97a0160581679c2505de65a4160b1e57902c74cbb6b0bb648bb5a05878c2505de20b0167842505de059c1677c0e09c0e779dd09427095dc0940e,0x25095ec43de4754256781705c167cc1605d0f43c1705c1705c250941705c1705d5405c1705df205c177c41705c1705df00adef7b9ed7b016751bd6b5935a953,0x167f4257f0257ec247e825094240953d0942509417095ed090247e416094160956b555f843df77d82543c257d4257d01743c1705c25094170941743d3d05c17,0x2d0b42d5dd6c55d565302d0b41204824048240481705c17094250599504a010581204812801ff05c1204812094257b82505c1705c1705c250941709416095fe,0x20d0b02c7616d1620c0941682c2c0920a095d705a0905c588220781824092058102580c25090248082409012048120941705def79424091d60959f6202d0b42d,0x25094256bda165d8a5c05805e1705a160b2027d017855db6d816851ae681966256f162130ac1705c2b769c25b9588482505a110ae10095d97041683c1705e0e,0xcc884168821f775b86c9a46698d3321e875731602509425094256c5a36658c5c95c05e1c05a1b8682580df505e19771b705a186c1a26618b5c55b04c1304c25,0x22e8b62c815ff7e9f77c02b8ae2a8a628779c670db96cda566d8e0ad8289e2607c1f07c1f5d15d07c1f07c2c320cc33225094c8330cc8901788e22811f6320cc,0x206801fb7e1df71dc46e9b46999c63d755782b0b02c0b02c0b02c0b02c0b02b86a318c2130ae2f])) n48_cfg n48_l8 n48_len8 rfl (by decide +kernel)
def n48_x9 := toC16 n48_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len9 : 45 = n48_d9.length := by decide +kernel
def n48_d10 := [[CQ,DL,EU,GP,HA,HX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l10 : LevelN true n48_T 10 n48_d10 :=
  levelStep_fast (nl := 45) (nx := n48_x9) (hintWords 512 56 [0x15d86c02c1657ebc2b15d76b82c1656eb559ac55eac2b15d56a82c1654ea551a853e9d4da652e942b15d26902c1651e8d45a250e8541a04fe7d3d9e4ee7539,0xb28b0562cb258ec42b]) n48_cfg n48_l9 n48_len9 rfl (by decide +kernel)
def n48_x10 := toC16 n48_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len10 : 1 = n48_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 11 :=
  lowSearch n48_B n48_l10 (by decide +kernel)

def raw : Nat := 71838551692032712
def wit : Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [5]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [12]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [16, 14]⟩, ⟨.and, [17, 13]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n48_T) (V := 13) (p0 := 9) (p1 := 41) (p2 := 43) (p3 := 47)
    (by decide +kernel) (by decide +kernel) n48_B n48_L h hlt
end PEqualNP.Outside.V_meta_127804__k13
theorem PEqualNP.Outside.V_meta_127804__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71838551692032712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71838551692032712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127804__k13.upper, PEqualNP.Outside.V_meta_127804__k13.lower⟩
