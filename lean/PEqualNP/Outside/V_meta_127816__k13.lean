import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127816__k13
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
def E : Nat := 0xffccffcc
def F : Nat := 0xffff0000
def G : Nat := 0xee000000ee
def H : Nat := 0x332200003322
def I : Nat := 0x554400005544
def J : Nat := 0xaa880000aa88
def K : Nat := 0xaaaa0000aaaa
def L : Nat := 0xeeee0000eeee
def M : Nat := 0xf0f00000f0f0
def N : Nat := 0xff000000ff00
def O : Nat := 0xffaa0000ffaa
def P : Nat := 0xffcc0000ffcc
def Q : Nat := 0xfff00000fff0
def R : Nat := 0xffff00000000
def S : Nat := 0xffff0000aaaa
def T : Nat := 0xffff0000ff00
def U : Nat := 0x220022aaaaaaaa
def V : Nat := 0xaa00aa00aa00aa
def X : Nat := 0xaa00aaaaaaaaaa
def Y : Nat := 0xaaffff00aa00aa
def Z : Nat := 0xcc00cc00cc00cc
def AA : Nat := 0xcc00cccccccccc
def AB : Nat := 0xccffcc00ccffcc
def AC : Nat := 0xee00ee00ee00ee
def AD : Nat := 0xf000f000f000f0
def AE : Nat := 0xff000000ff0000
def AF : Nat := 0xff002200ff0022
def AG : Nat := 0xff00cc00ff00cc
def AH : Nat := 0xff00ff00000000
def AI : Nat := 0xffffff00aaaaaa
def AJ : Nat := 0x202020202020202
def AK : Nat := 0x300030003000300
def AL : Nat := 0x500050005000500
def AM : Nat := 0x700070007000700
def AN : Nat := 0x808080808080808
def AO : Nat := 0xa000a000a000a00
def AP : Nat := 0xa0a0a0a0a0a0a0a
def AQ : Nat := 0xaaa0aaa0aaa0aaa
def AR : Nat := 0xace0ace0ace0ace
def AS : Nat := 0xafa0afa0afa0afa
def AT : Nat := 0xb000b000b000b00
def AU : Nat := 0xb0a0b0a0b0a0b0a
def AV : Nat := 0xc000c000c000c00
def AW : Nat := 0xc040c040c040c04
def AX : Nat := 0xc0c0c0c0c0c0c0c
def AY : Nat := 0xc8c0c8c0c8c0c8c
def AZ : Nat := 0xcae0cae0cae0cae
def BA : Nat := 0xccc0ccc0ccc0ccc
def BB : Nat := 0xcfc0cfc0cfc0cfc
def BC : Nat := 0xd000d000d000d00
def BD : Nat := 0xe000e000e000e00
def BE : Nat := 0xe0a0e0a0e0a0e0a
def BF : Nat := 0xe0e0e0e0e0e0e0e
def BG : Nat := 0xeee0eee0eee0eee
def BH : Nat := 0xf000f000f000f00
def BI : Nat := 0xf000f00afaaafaa
def BJ : Nat := 0xf0a0f0a0f0a0f0a
def BK : Nat := 0xf0c0f0c0f0c0f0c
def BL : Nat := 0xf0c0f0cffccffcc
def BM : Nat := 0xf0f00000f0f0000
def BN : Nat := 0xf0f0f0f00000000
def BO : Nat := 0xf0f0f0f0a0a0a0a
def BP : Nat := 0xf0f0f0f0f000f00
def BQ : Nat := 0xf0f0f0f0f0f0000
def BR : Nat := 0xff00ff00ff00ff0
def BS : Nat := 0x1010101010101010
def BT : Nat := 0x1f001f001f001f00
def BU : Nat := 0x2020202020202020
def BV : Nat := 0x20aa20aa20aa20aa
def BW : Nat := 0x20f020f020f020f0
def BX : Nat := 0x2222222222222222
def BY : Nat := 0x22222222aaaaaaaa
def BZ : Nat := 0x22aa22aa22aa22aa
def CA : Nat := 0x22f222f222f222f2
def CB : Nat := 0x22ff222222ff2222
def CC : Nat := 0x2300230023002300
def CD : Nat := 0x2322232223222322
def CE : Nat := 0x23aa23aa23aa23aa
def CF : Nat := 0x2a0a2a0a2a0a2a0a
def CG : Nat := 0x2a2a2a2a2a2a2a2a
def CH : Nat := 0x2f002f002f002f00
def CI : Nat := 0x2f222f222f222f22
def CJ : Nat := 0x2f2a2f2a2f2a2f2a
def CK : Nat := 0x2faa2faa2faa2faa
def CL : Nat := 0x3030303030303030
def CM : Nat := 0x3032303230323032
def CN : Nat := 0x30ba30ba30ba30ba
def CO : Nat := 0x30f030f030f030f0
def CP : Nat := 0x3232323232323232
def CQ : Nat := 0x32fa32fa32fa32fa
def CR : Nat := 0x3300330033003300
def CS : Nat := 0x3322332233223322
def CT : Nat := 0x3330333033303330
def CU : Nat := 0x3333000033330000
def CV : Nat := 0x3333002233330022
def CW : Nat := 0x3333333300000000
def CX : Nat := 0x33bb00aa33bb00aa
def CY : Nat := 0x3434343434343434
def CZ : Nat := 0x3a3a3a3a3a3a3a3a
def DA : Nat := 0x3b0a3b0a3b0a3b0a
def DB : Nat := 0x3c003c003c003c00
def DC : Nat := 0x3c3c3c3c3c3c3c3c
def DD : Nat := 0x3f003f003f003f00
def DE : Nat := 0x3f2a3f2a3f2a3f2a
def DF : Nat := 0x3f303f303f303f30
def DG : Nat := 0x4444444444444444
def DH : Nat := 0x44cc44cc44cc44cc
def DI : Nat := 0x44f444f444f444f4
def DJ : Nat := 0x4c4c4c4c4c4c4c4c
def DK : Nat := 0x4f004f004f004f00
def DL : Nat := 0x4f444f444f444f44
def DM : Nat := 0x5050505050505050
def DN : Nat := 0x50dc50dc50dc50dc
def DO : Nat := 0x50f050f050f050f0
def DP : Nat := 0x50fa50fa50fa50fa
def DQ : Nat := 0x54fc54fc54fc54fc
def DR : Nat := 0x5500550055005500
def DS : Nat := 0x5544554455445544
def DT : Nat := 0x5544ffcc5544ffcc
def DU : Nat := 0x5555000055550000
def DV : Nat := 0x5555555500000000
def DW : Nat := 0x5555ffff00000000
def DX : Nat := 0x55dd55dd00cc00cc
def DY : Nat := 0x5a5a5a5a5a5a5a5a
def DZ : Nat := 0x5c5c5c5c5c5c5c5c
def EA : Nat := 0x5d0c5d0c5d0c5d0c
def EB : Nat := 0x5f005f005f005f00
def EC : Nat := 0x5f0a5f0a5f0a5f0a
def ED : Nat := 0x5f4c5f4c5f4c5f4c
def EE : Nat := 0x5f505f505f505f50
def EF : Nat := 0x6666666666666666
def EG : Nat := 0x6e6e6e6e6e6e6e6e
def EH : Nat := 0x7050705070507050
def EI : Nat := 0x7070707070707070
def EJ : Nat := 0x7300730073007300
def EK : Nat := 0x7350735073507350
def EL : Nat := 0x7370737073707370
def EM : Nat := 0x73f073f073f073f0
def EN : Nat := 0x7530753075307530
def EO : Nat := 0x7700770077007700
def EP : Nat := 0x7770777077707770
def EQ : Nat := 0x8080808080808080
def ER : Nat := 0x8888888888888888
def ES : Nat := 0x88888888cccccccc
def ET : Nat := 0x88aa88aa88aa88aa
def EU : Nat := 0x88cc88cc88cc88cc
def EV : Nat := 0x88f888f888f888f8
def EW : Nat := 0x8a8a8a8a8a8a8a8a
def EX : Nat := 0x8c008c008c008c00
def EY : Nat := 0x8c048c048c048c04
def EZ : Nat := 0x8c888c888c888c88
def FA : Nat := 0x8c8c8c8c8c8c8c8c
def FB : Nat := 0x8f008f008f008f00
def FC : Nat := 0x8f888f888f888f88
def FD : Nat := 0xa00aa00aa00aa00a
def FE : Nat := 0xa0a0a0a0a0a0a0a0
def FF : Nat := 0xa0aaa0aaa0aaa0aa
def FG : Nat := 0xa0eca0eca0eca0ec
def FH : Nat := 0xa0f0a0f0a0f0a0f0
def FI : Nat := 0xa2a2a2a2a2a2a2a2
def FJ : Nat := 0xa2aaa2aaa2aaa2aa
def FK : Nat := 0xa3aaa3aaa3aaa3aa
def FL : Nat := 0xa5aaa5aaa5aaa5aa
def FM : Nat := 0xa8a8a8a8a8a8a8a8
def FN : Nat := 0xa8aaa8aaa8aaa8aa
def FO : Nat := 0xa8fca8fca8fca8fc
def FP : Nat := 0xaa00aa00aa00aa00
def FQ : Nat := 0xaa0aaa0aaa0aaa0a
def FR : Nat := 0xaa88aa88aa88aa88
def FS : Nat := 0xaa88aa88ffccffcc
def FT : Nat := 0xaa88ffccaa88ffcc
def FU : Nat := 0xaaaa0000aaaa0000
def FV : Nat := 0xaaaa0022aaaa0022
def FW : Nat := 0xaaaa5566aaaa5566
def FX : Nat := 0xaaaaaaaa00000000
def FY : Nat := 0xaaaaaaaaaaaaaaaa
def FZ : Nat := 0xaaaaffeeaaaaffee
def GA : Nat := 0xaafaaafaaafaaafa
def GB : Nat := 0xabaaabaaabaaabaa
def GC : Nat := 0xacaaacaaacaaacaa
def GD : Nat := 0xacacacacacacacac
def GE : Nat := 0xae0cae0cae0cae0c
def GF : Nat := 0xaeaaaeaaaeaaaeaa
def GG : Nat := 0xaeaeaeaeaeaeaeae
def GH : Nat := 0xaf00af00af00af00
def GI : Nat := 0xaf8caf8caf8caf8c
def GJ : Nat := 0xafa0afa0afa0afa0
def GK : Nat := 0xafaaafaaafaaafaa
def GM : Nat := 0xaffaaffaaffaaffa
def GN : Nat := 0xb0a0b0a0b0a0b0a0
def GO : Nat := 0xb0b0b0b0b0b0b0b0
def GP : Nat := 0xb3a0b3a0b3a0b3a0
def GQ : Nat := 0xba30ba30ba30ba30
def GR : Nat := 0xbabababababababa
def GS : Nat := 0xbb00bb00bb00bb00
def GT : Nat := 0xbbaabbaabbaabbaa
def GU : Nat := 0xbbb0bbb0bbb0bbb0
def GV : Nat := 0xc0c0c0c0c0c0c0c0
def GW : Nat := 0xc0c8c0c8c0c8c0c8
def GX : Nat := 0xc0ccc0ccc0ccc0cc
def GY : Nat := 0xc0eac0eac0eac0ea
def GZ : Nat := 0xc0f0c0f0c0f0c0f0
def HA : Nat := 0xc300c300c300c300
def HB : Nat := 0xc3ccc3ccc3ccc3cc
def HC : Nat := 0xc4c4c4c4c4c4c4c4
def HD : Nat := 0xc8fac8fac8fac8fa
def HE : Nat := 0xcacacacacacacaca
def HF : Nat := 0xcc00cc00cc00cc00
def HG : Nat := 0xcc0ccc0ccc0ccc0c
def HH : Nat := 0xcc44cc44cc44cc44
def HI : Nat := 0xcc88cc88cc88cc88
def HJ : Nat := 0xcc88ffaacc88ffaa
def HK : Nat := 0xccc0ccc0ccc0ccc0
def HL : Nat := 0xcccccccc00000000
def HM : Nat := 0xcccccccc00cc00cc
def HN : Nat := 0xcccccccccccccccc
def HO : Nat := 0xccccccccffccffcc
def HP : Nat := 0xccccffeeccccffee
def HQ : Nat := 0xcceecceecceeccee
def HR : Nat := 0xccfcccfcccfcccfc
def HS : Nat := 0xce0ace0ace0ace0a
def HT : Nat := 0xcececececececece
def HU : Nat := 0xcf00cf00cf00cf00
def HV : Nat := 0xcf8acf8acf8acf8a
def HW : Nat := 0xcfc0cfc0cfc0cfc0
def HX : Nat := 0xcfcccfcccfcccfcc
def HY : Nat := 0xd050d050d050d050
def HZ : Nat := 0xd0d0d0d0d0d0d0d0
def IA : Nat := 0xd5c0d5c0d5c0d5c0
def IB : Nat := 0xdc00dc00dc00dc00
def IC : Nat := 0xdc50dc50dc50dc50
def ID : Nat := 0xdcd0dcd0dcd0dcd0
def IE : Nat := 0xdcdcdcdcdcdcdcdc
def IF : Nat := 0xdcf0dcf0dcf0dcf0
def IG : Nat := 0xdcfedcfedcfedcfe
def IH : Nat := 0xdd00dd00dd00dd00
def II : Nat := 0xddccddccddccddcc
def IJ : Nat := 0xddd0ddd0ddd0ddd0
def IK : Nat := 0xdddddd00dddddd00
def IL : Nat := 0xddddddddcccccccc
def IM : Nat := 0xe0a0e0a0e0a0e0a0
def IN : Nat := 0xe0aae0aae0aae0aa
def IO : Nat := 0xe0e0e0e0e0e0e0e0
def IP : Nat := 0xe0eae0eae0eae0ea
def IQ : Nat := 0xe0eee0eee0eee0ee
def IR : Nat := 0xeac0eac0eac0eac0
def IS : Nat := 0xeaeaeaeaeaeaeaea
def IT : Nat := 0xeafaeafaeafaeafa
def IU : Nat := 0xeca0eca0eca0eca0
def IV : Nat := 0xecaaecaaecaaecaa
def IW : Nat := 0xee00ee00ee00ee00
def IX : Nat := 0xee00eeeeee00eeee
def IY : Nat := 0xee0eee0eee0eee0e
def IZ : Nat := 0xeeaaeeaaeeaaeeaa
def JA : Nat := 0xeecceecceecceecc
def JB : Nat := 0xeee0eee0eee0eee0
def JC : Nat := 0xeeeeee00eeeeee00
def JD : Nat := 0xeeeeeeeeaaaaaaaa
def JE : Nat := 0xeeeeeeeeeeeeeeee
def JF : Nat := 0xefaaefaaefaaefaa
def JG : Nat := 0xf000f000f000f000
def JH : Nat := 0xf000f0f0f000f0f0
def JI : Nat := 0xf030f030f030f030
def JJ : Nat := 0xf050f050f050f050
def JK : Nat := 0xf0a0f0a0f0a0f0a0
def JL : Nat := 0xf0c0f0c0f0c0f0c0
def JM : Nat := 0xf0ccf0ccf0ccf0cc
def JN : Nat := 0xf0f00000f0f00000
def JO : Nat := 0xf0f0f0f000000000
def JP : Nat := 0xf0f0f0f0a0a0a0a0
def JQ : Nat := 0xf0f0f0f0f000f000
def JR : Nat := 0xf0f0f0f0f0f00000
def JS : Nat := 0xf0f0f0f0f0f0f0f0
def JT : Nat := 0xf0faf0fa00aa00aa
def JU : Nat := 0xf0faf0faf0faf0fa
def JV : Nat := 0xf0fcf0fcf0fcf0fc
def JW : Nat := 0xf0fff0f0f0fff0f0
def JX : Nat := 0xf0fff0ffa0aaa0aa
def JY : Nat := 0xf100f100f100f100
def JZ : Nat := 0xf200f200f200f200
def KA : Nat := 0xf222f222f222f222
def KB : Nat := 0xf2f2f2f2f2f2f2f2
def KC : Nat := 0xf2faf2faf2faf2fa
def KD : Nat := 0xf300f300f300f300
def KE : Nat := 0xf3a2f3a2f3a2f3a2
def KF : Nat := 0xf3f0f3f0f3f0f3f0
def KG : Nat := 0xf400f400f400f400
def KH : Nat := 0xf444f444f444f444
def KI : Nat := 0xf4f4f4f4f4f4f4f4
def KJ : Nat := 0xf500f500f500f500
def KK : Nat := 0xf5c4f5c4f5c4f5c4
def KL : Nat := 0xf5f0f5f0f5f0f5f0
def KM : Nat := 0xf5f5f5f500000000
def KN : Nat := 0xf7f0f7f0f7f0f7f0
def KO : Nat := 0xf800f800f800f800
def KP : Nat := 0xf888f888f888f888
def KQ : Nat := 0xf8f8f8f8f8f8f8f8
def KR : Nat := 0xf8faf8faf8faf8fa
def KS : Nat := 0xfa00fa00fa00fa00
def KT : Nat := 0xfa0afa0afa0afa0a
def KU : Nat := 0xfa32fa32fa32fa32
def KV : Nat := 0xfaaafaaafaaafaaa
def KW : Nat := 0xfac8fac8fac8fac8
def KX : Nat := 0xfaf0faf0faf0faf0
def KY : Nat := 0xfafafafafafafafa
def KZ : Nat := 0xfbf0fbf0fbf0fbf0
def LA : Nat := 0xfc00fc00fc00fc00
def LB : Nat := 0xfc0cfc0cfc0cfc0c
def LC : Nat := 0xfc54fc54fc54fc54
def LD : Nat := 0xfca8fca8fca8fca8
def LE : Nat := 0xfcccfcccfcccfccc
def LF : Nat := 0xfcdcfcdcfcdcfcdc
def LG : Nat := 0xfcf0fcf0fcf0fcf0
def LH : Nat := 0xfcfcfcfcfcfcfcfc
def LI : Nat := 0xfcfefcfefcfefcfe
def LJ : Nat := 0xfdf0fdf0fdf0fdf0
def LK : Nat := 0xfef0fef0fef0fef0
def LL : Nat := 0xfefefefefefefefe
def LM : Nat := 0xff000000ff000000
def LN : Nat := 0xff000000ffaaaaaa
def LO : Nat := 0xff00ff0000000000
def LP : Nat := 0xff00ff00ff00ff00
def LQ : Nat := 0xff00ffeeff00ffee
def LR : Nat := 0xff55cc44ff55cc44
def LS : Nat := 0xff55ff00ff55ff00
def LT : Nat := 0xffaacc88ffaacc88
def LU : Nat := 0xffaaffaaaaaaaaaa
def LV : Nat := 0xffaaffaaffaaffaa
def LW : Nat := 0xffc0ffc0ffc0ffc0
def LX : Nat := 0xffcc0000ffccffcc
def LY : Nat := 0xffcc0f0cffcc0f0c
def LZ : Nat := 0xffcc5544ffcc5544
def MA : Nat := 0xffccaa88ffccaa88
def MB : Nat := 0xffccffcc00000000
def MC : Nat := 0xffccffcccccccccc
def MD : Nat := 0xffccffccffccffcc
def ME : Nat := 0xffeeffeeaaaaaaaa
def MF : Nat := 0xfff00000fff00000
def MG : Nat := 0xfff0fff0fff0fff0
def MH : Nat := 0xffff000000000000
def MI : Nat := 0xffff00000f0f0000
def MJ : Nat := 0xffff0000aaaa0000
def MK : Nat := 0xffff0000ff000000
def ML : Nat := 0xffff0000ffff0000
def MM : Nat := 0xffff0000fffff0f0
def MN : Nat := 0xffff00aaffff00aa
def MO : Nat := 0xffff2222ffff2222
def MP : Nat := 0xffffaaaaffffaaaa
def MQ : Nat := 0xffffccccffffcccc
def MR : Nat := 0xffffcceeffffccee
def MS : Nat := 0xfffff0f0fffff0f0
def MT : Nat := 0xffffff00ffffff00
def MU : Nat := 0xffffff22ffffff22
def MV : Nat := 0xffffffff00000000
def MW : Nat := 0xffffffff0a0a0a0a
def MX : Nat := 0xffffffffaaaa0000
def MY : Nat := 0xffffffffaaaaaaaa
def MZ : Nat := 0xffffffffcccccccc
def NA : Nat := 0xfffffffff0f0f0f0
def NB : Nat := 0xffffffffff00ff00
def NC : Nat := 0xffffffffffff0000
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
def n0_d2 := [[FY,HN,JS]]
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
def n1_T : Nat := 0xacacacacacacacac
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := []
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by simp [n1_Z]
def n1_C : List (Nat × List (Nat × Nat × Nat)) := []
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t :=
  mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [4,8,32,0x80]
def n1_QM : List Nat := [1,2,16,64]
def n1_C16 := toC16 n1_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 0 0 15 4 4 16 0x1111 0xffff n1_PM n1_QM n1_C16 [] := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_h : List Nat := []
def n1_d2 := [[FY,HN,JS]]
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
def n2_T : Nat := 0xaca0aca0aca0aca
def n2_R : List Nat := [0,1,2,3]
def n2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_s0 : SliceProp true n2_R n2_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n2_B n0_B n0_L (by decide +kernel)
def n2_Z : List SliceD := [(0xcccc,3,[0,2,3],false)]
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by
  simp only [n2_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n2_s0
def n2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[],[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t :=
  mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [2,8,64,0x80,0x200,0x800]
def n2_QM : List Nat := [1,4,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n2_C16 := toC16 n2_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n2_PM n2_QM n2_C16 [] := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_h : List Nat := [0]
def n2_d3 := [[FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3 : LevelN true n2_T 3 n2_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n2_cfg (LevelN_nil true n2_T 2) rfl rfl (by decide +kernel)
def n2_x3 := toC16 n2_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len3 : 1 = n2_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 4 :=
  lowSearch n2_B n2_l3 (by decide +kernel)
def n3_T : Nat := 0x8282828282828282
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := []
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by simp [n3_Z]
def n3_C : List (Nat × List (Nat × Nat × Nat)) := []
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[],[1]],[1,7],[0,2,3,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t :=
  mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [2,0x80]
def n3_QM : List Nat := [1,4,8,16,32,64]
def n3_C16 := toC16 n3_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 0 0 63 2 6 64 65 0xfff n3_PM n3_QM n3_C16 [] := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_h : List Nat := []
def n3_d1 := [[AP,ER]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l1 : LevelN true n3_T 1 n3_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n3_cfg (LevelN_nil true n3_T 0) rfl rfl (by decide +kernel)
def n3_x1 := toC16 n3_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len1 : 1 = n3_d1.length := by decide +kernel
def n3_d2 := [[ER,FY,JS],[AP,FY,HN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l2 : LevelN true n3_T 2 n3_d2 :=
  levelStep_fast (nl := 1) (nx := n3_x1) (hintWords 2 512 [0]) n3_cfg n3_l1 n3_len1 rfl (by decide +kernel)
def n3_x2 := toC16 n3_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len2 : 2 = n3_d2.length := by decide +kernel
def n3_d3 := [[FY,HN,JS]]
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
def n4_d1 := [[HN,IO],[IE,JS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l1 : LevelN true n4_T 1 n4_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n4_cfg (LevelN_nil true n4_T 0) rfl rfl (by decide +kernel)
def n4_x1 := toC16 n4_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len1 : 2 = n4_d1.length := by decide +kernel
def n4_d2 := [[HN,JE,JS],[BX,HN,JS],[FE,HN,JS],[DM,HN,JS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l2 : LevelN true n4_T 2 n4_d2 :=
  levelStep_fast (nl := 2) (nx := n4_x1) (hintWords 2 512 [2]) n4_cfg n4_l1 n4_len1 rfl (by decide +kernel)
def n4_x2 := toC16 n4_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len2 : 4 = n4_d2.length := by decide +kernel
def n4_d3 := [[FY,HN,JS]]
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
def n5_T : Nat := 0x2aca2aca2aca2aca
def n5_R : List Nat := [0,1,2,3]
def n5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_s0 : SliceProp true n5_R n5_T (0xaaaa,4,[2,1,3],true) :=
  mkSlice (w := 1) n5_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_s1 : SliceProp true n5_R n5_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n5_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_s2 : SliceProp true n5_R n5_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n5_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_s3 : SliceProp true n5_R n5_T (0xff,3,[1,0,2],false) :=
  mkSlice (w := 0) n5_B n1_B n1_L (by decide +kernel)
def n5_Z : List SliceD := [(0xaaaa,4,[2,1,3],true),(0xcccc,3,[0,2,3],false),(0xf0f0,4,[0,1,3],false),(0xff,3,[1,0,2],false)]
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by
  simp only [n5_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n5_s0
  · exact n5_s1
  · exact n5_s2
  · exact n5_s3
def n5_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(3,[]),(0,[])]
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[[]],[1,3,6,7,9,11,13],[0,2,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t :=
  mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [2,8,64,0x80,0x200,0x800,0x2000]
def n5_QM : List Nat := [1,4,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def n5_C16 := toC16 n5_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n5_PM n5_QM n5_C16 [] := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_h : List Nat := [0,1,2,3]
def n5_d4 := [[Z,FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l4 : LevelN true n5_T 4 n5_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [1]) n5_cfg (LevelN_nil true n5_T 3) rfl rfl (by decide +kernel)
def n5_x4 := toC16 n5_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len4 : 1 = n5_d4.length := by decide +kernel
def n5_d5 := [[FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l5 : LevelN true n5_T 5 n5_d5 :=
  levelStep_fast (nl := 1) (nx := n5_x4) (hintWords 8 170 [0x40008c2810404da00064b]) n5_cfg n5_l4 n5_len4 rfl (by decide +kernel)
def n5_x5 := toC16 n5_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len5 : 1 = n5_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 6 :=
  lowSearch n5_B n5_l5 (by decide +kernel)
def n6_T : Nat := 0x828a828a828a828a
def n6_R : List Nat := [0,1,2,3]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_s0 : SliceProp true n6_R n6_T (0xaaaa,4,[3,2,1],true) :=
  mkSlice (w := 1) n6_B n4_B n4_L (by decide +kernel)
def n6_Z : List SliceD := [(0xaaaa,4,[3,2,1],true)]
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by
  simp only [n6_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n6_s0
def n6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(3,0,2)]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[],[1,3,7,9,15],[0,2,4,5,6,8,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,8,0x80,0x200,0x8000]
def n6_QM : List Nat := [1,4,16,32,64,0x100,0x400,0x800,0x1000,0x2000,0x4000]
def n6_C16 := toC16 n6_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n6_PM n6_QM n6_C16 [] := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_h : List Nat := [0,1,2,3,4]
def n6_d4 := [[FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l4 : LevelN true n6_T 4 n6_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23440000]) n6_cfg (LevelN_nil true n6_T 3) rfl rfl (by decide +kernel)
def n6_x4 := toC16 n6_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len4 : 1 = n6_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 5 :=
  lowSearch n6_B n6_l4 (by decide +kernel)
def n7_T : Nat := 0x88fa88fa88fa88fa
def n7_R : List Nat := [0,1,2,3]
def n7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := []
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by simp [n7_Z]
def n7_C : List (Nat × List (Nat × Nat × Nat)) := []
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [2,8,16,32,64,0x80,0x800,0x8000]
def n7_QM : List Nat := [1,4,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n7_C16 := toC16 n7_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n7_PM n7_QM n7_C16 [] := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_h : List Nat := []
def n7_d3 := [[FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l3 : LevelN true n7_T 3 n7_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n7_cfg (LevelN_nil true n7_T 2) rfl rfl (by decide +kernel)
def n7_x3 := toC16 n7_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len3 : 1 = n7_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 4 :=
  lowSearch n7_B n7_l3 (by decide +kernel)
def n8_T : Nat := 0xefe0efe0efe0efe
def n8_R : List Nat := [0,1,2,3]
def n8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s0 : SliceProp true n8_R n8_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n8_B n0_B n0_L (by decide +kernel)
def n8_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by
  simp only [n8_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n8_s0
def n8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800]
def n8_QM : List Nat := [1,0x100,0x1000,0x2000,0x4000,0x8000]
def n8_C16 := toC16 n8_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n8_PM n8_QM n8_C16 [] := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_h : List Nat := [0]
def n8_d3 := [[FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3 : LevelN true n8_T 3 n8_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n8_cfg (LevelN_nil true n8_T 2) rfl rfl (by decide +kernel)
def n8_x3 := toC16 n8_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len3 : 1 = n8_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 4 :=
  lowSearch n8_B n8_l3 (by decide +kernel)
def n9_T : Nat := 0xaafcaafcaafcaafc
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s0 : SliceProp true n9_R n9_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n9_B n1_B n1_L (by decide +kernel)
def n9_Z : List SliceD := [(0x3333,3,[0,2,3],false)]
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by
  simp only [n9_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n9_s0
def n9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [4,8,16,32,64,0x80,0x200,0x800,0x2000,0x8000]
def n9_QM : List Nat := [1,2,0x100,0x400,0x1000,0x4000]
def n9_C16 := toC16 n9_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n9_PM n9_QM n9_C16 [] := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_h : List Nat := [0]
def n9_d3 := [[FY,HN,JS,LP]]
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
def n10_T : Nat := 0xaee0aee0aee0aee
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := []
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by simp [n10_Z]
def n10_C : List (Nat × List (Nat × Nat × Nat)) := []
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x800]
def n10_QM : List Nat := [1,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n10_C16 := toC16 n10_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n10_PM n10_QM n10_C16 [] := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_h : List Nat := []
def n10_d3 := [[FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l3 : LevelN true n10_T 3 n10_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n10_cfg (LevelN_nil true n10_T 2) rfl rfl (by decide +kernel)
def n10_x3 := toC16 n10_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len3 : 1 = n10_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 4 :=
  lowSearch n10_B n10_l3 (by decide +kernel)
def n11_T : Nat := 0xac00ac00ac00ac0
def n11_R : List Nat := [0,1,2,3]
def n11_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s0 : SliceProp true n11_R n11_T (0xaaaa,4,[1,3,2],false) :=
  mkSlice (w := 1) n11_B n4_B n4_L (by decide +kernel)
def n11_Z : List SliceD := [(0xaaaa,4,[1,3,2],false)]
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by
  simp only [n11_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n11_s0
def n11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(3,0,2)]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[],[6,7,9,11],[0,1,2,3,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t :=
  mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [64,0x80,0x200,0x800]
def n11_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n11_C16 := toC16 n11_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n11_PM n11_QM n11_C16 [] := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_h : List Nat := [0,1,2,3,4]
def n11_d4 := [[FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l4 : LevelN true n11_T 4 n11_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x8d1000]) n11_cfg (LevelN_nil true n11_T 3) rfl rfl (by decide +kernel)
def n11_x4 := toC16 n11_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len4 : 1 = n11_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 5 :=
  lowSearch n11_B n11_l4 (by decide +kernel)
def n12_T : Nat := 0xacfcacfcacfcacfc
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s0 : SliceProp true n12_R n12_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n12_B n0_B n0_L (by decide +kernel)
def n12_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n12_s0
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [4,8,16,32,64,0x80,0x400,0x800,0x2000,0x8000]
def n12_QM : List Nat := [1,2,0x100,0x200,0x1000,0x4000]
def n12_C16 := toC16 n12_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n12_PM n12_QM n12_C16 [] := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_h : List Nat := [0]
def n12_d3 := [[FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3 : LevelN true n12_T 3 n12_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n12_cfg (LevelN_nil true n12_T 2) rfl rfl (by decide +kernel)
def n12_x3 := toC16 n12_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len3 : 1 = n12_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 4 :=
  lowSearch n12_B n12_l3 (by decide +kernel)
def n13_T : Nat := 0x99b099b099b099b0
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s0 : SliceProp true n13_R n13_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n13_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s1 : SliceProp true n13_R n13_T (0x3333,3,[2,3,0],false) :=
  mkSlice (w := 0) n13_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s2 : SliceProp true n13_R n13_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n13_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s3 : SliceProp true n13_R n13_T (0xf0f0,4,[3,1,0],true) :=
  mkSlice (w := 4) n13_B n4_B n4_L (by decide +kernel)
def n13_Z : List SliceD := [(0xaaaa,3,[1,2,3],false),(0x3333,3,[2,3,0],false),(0xf0f,4,[3,0,1],false),(0xf0f0,4,[3,1,0],true)]
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by
  simp only [n13_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n13_s0
  · exact n13_s1
  · exact n13_s2
  · exact n13_s3
def n13_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(1,[]),(0,[]),(2,[]),(3,[(0,0,2)]),(3,[(3,0,2),(1,1,3)]),(3,[(3,0,2)]),(3,[(1,0,1),(0,2,3)]),(3,[(1,0,1)]),(3,[(2,0,1)])]
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[[]],[4,5,7,8,11,12,15],[0,1,2,3,6,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [16,32,0x80,0x100,0x800,0x1000,0x8000]
def n13_QM : List Nat := [1,2,4,8,64,0x200,0x400,0x2000,0x4000]
def n13_C16 := toC16 n13_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 10 10 511 7 9 512 0x40201008040201 0x7fffffffffffffff n13_PM n13_QM n13_C16 [] := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_h : List Nat := [0,2,1,3,5,7,4,6,8,9]
def n13_d3 := [[FY,HQ,JS,LP],[FR,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l3 : LevelN true n13_T 3 n13_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [61]) n13_cfg (LevelN_nil true n13_T 2) rfl rfl (by decide +kernel)
def n13_x3 := toC16 n13_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len3 : 2 = n13_d3.length := by decide +kernel
def n13_d4 := [[BX,FY,HN,JS,LP],[FP,FY,HN,JS,LP],[V,FY,HN,JS,LP],[FY,HN,JS,LP,MD],[CR,FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l4 : LevelN true n13_T 4 n13_d4 :=
  levelStep_fast (nl := 2) (nx := n13_x3) (hintWords 16 128 [0x93082b61a4302]) n13_cfg n13_l3 n13_len3 rfl (by decide +kernel)
def n13_x4 := toC16 n13_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len4 : 5 = n13_d4.length := by decide +kernel
def n13_d5 := [[FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l5 : LevelN true n13_T 5 n13_d5 :=
  levelStep_fast (nl := 5) (nx := n13_x4) (hintWords 16 128 [0x30000e1d101012c2b20202a21]) n13_cfg n13_l4 n13_len4 rfl (by decide +kernel)
def n13_x5 := toC16 n13_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len5 : 1 = n13_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 6 :=
  lowSearch n13_B n13_l5 (by decide +kernel)
def n14_T : Nat := 0x99b0ddf099b0ddf0
def n14_R : List Nat := [0,1,2,3,4]
def n14_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,0,4),(3,0,8),(4,6,22)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s0 : SliceProp true n14_R n14_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n14_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s1 : SliceProp true n14_R n14_T (0x3333,3,[2,3,0],false) :=
  mkSlice (w := 0) n14_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s2 : SliceProp true n14_R n14_T (0xf0f0f0f,5,[3,1,0,4],false) :=
  mkSlice (w := 0) n14_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s3 : SliceProp true n14_R n14_T (0xf0f0f0f0,5,[3,4,1,0],true) :=
  mkSlice (w := 4) n14_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s4 : SliceProp true n14_R n14_T (0xffff,4,[1,2,3,0],false) :=
  mkSlice (w := 0) n14_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s5 : SliceProp true n14_R n14_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n14_B n13_B n13_L (by decide +kernel)
def n14_Z : List SliceD := [(0xaaaa,3,[1,2,3],false),(0x3333,3,[2,3,0],false),(0xf0f0f0f,5,[3,1,0,4],false),(0xf0f0f0f0,5,[3,4,1,0],true),(0xffff,4,[1,2,3,0],false),(0xffff0000,6,[0,1,2,3],false)]
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by
  simp only [n14_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n14_s0
  · exact n14_s1
  · exact n14_s2
  · exact n14_s3
  · exact n14_s4
  · exact n14_s5
def n14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(4,[]),(1,[]),(2,[]),(5,[(2,0,1)]),(5,[(0,0,3)]),(5,[(2,0,3)]),(5,[]),(5,[(1,1,3)]),(5,[(3,1,3)]),(3,[])]
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[],[4,5,6,7,8,10,11,12,14,15,20,21,23,24,27,28,31],[0,1,2,3,9,13,16,17,18,19,22,25,26,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [16,32,64,0x80,0x100,0x400,0x800,0x1000,0x4000,0x8000,0x100000,0x200000,0x800000,0x1000000,0x8000000,0x10000000,0x80000000]
def n14_QM : List Nat := [1,2,4,8,0x200,0x2000,0x10000,0x20000,0x40000,0x80000,0x400000,0x2000000,0x4000000,0x20000000,0x40000000]
def n14_C16 := toC16 n14_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 11 11 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n14_PM n14_QM n14_C16 [] := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_h : List Nat := [3,0,1,2,7,4,5,6,8,9,10]
def n14_d6 := [[FY,HN,JS,LP,ML]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l6 : LevelN true n14_T 6 n14_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x17711331333a3317227192823232710701060503030402]) n14_cfg (LevelN_nil true n14_T 5) rfl rfl (by decide +kernel)
def n14_x6 := toC16 n14_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len6 : 1 = n14_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 7 :=
  lowSearch n14_B n14_l6 (by decide +kernel)
def n15_T : Nat := 0x6e6e6e6e6e6e6e6e
def n15_R : List Nat := [0,1,2]
def n15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := []
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by simp [n15_Z]
def n15_C : List (Nat × List (Nat × Nat × Nat)) := []
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [2,4,8,32,64]
def n15_QM : List Nat := [1,16,0x80]
def n15_C16 := toC16 n15_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 0 0 7 5 3 8 0x1249 0x7fff n15_PM n15_QM n15_C16 [] := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_h : List Nat := []
def n15_d1 := [[FI,HN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l1 : LevelN true n15_T 1 n15_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n15_cfg (LevelN_nil true n15_T 0) rfl rfl (by decide +kernel)
def n15_x1 := toC16 n15_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len1 : 1 = n15_d1.length := by decide +kernel
def n15_d2 := [[FE,FY,HN],[AP,FY,HN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l2 : LevelN true n15_T 2 n15_d2 :=
  levelStep_fast (nl := 1) (nx := n15_x1) (hintWords 2 512 [1]) n15_cfg n15_l1 n15_len1 rfl (by decide +kernel)
def n15_x2 := toC16 n15_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len2 : 2 = n15_d2.length := by decide +kernel
def n15_d3 := [[FY,HN,JS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3 : LevelN true n15_T 3 n15_d3 :=
  levelStep_fast (nl := 2) (nx := n15_x2) (hintWords 4 256 [0xe4]) n15_cfg n15_l2 n15_len2 rfl (by decide +kernel)
def n15_x3 := toC16 n15_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len3 : 1 = n15_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 4 :=
  lowSearch n15_B n15_l3 (by decide +kernel)
def n16_T : Nat := 0xbcbcbcbcbcbcbcbc
def n16_R : List Nat := [0,1,2]
def n16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := []
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by simp [n16_Z]
def n16_C : List (Nat × List (Nat × Nat × Nat)) := []
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [4,8,16,32,0x80]
def n16_QM : List Nat := [1,2,64]
def n16_C16 := toC16 n16_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 0 0 7 5 3 8 0x1249 0x7fff n16_PM n16_QM n16_C16 [] := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_h : List Nat := []
def n16_d1 := [[DJ,JS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l1 : LevelN true n16_T 1 n16_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n16_cfg (LevelN_nil true n16_T 0) rfl rfl (by decide +kernel)
def n16_x1 := toC16 n16_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len1 : 1 = n16_d1.length := by decide +kernel
def n16_d2 := [[ER,HN,JS],[DG,HN,JS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l2 : LevelN true n16_T 2 n16_d2 :=
  levelStep_fast (nl := 1) (nx := n16_x1) (hintWords 2 512 [1]) n16_cfg n16_l1 n16_len1 rfl (by decide +kernel)
def n16_x2 := toC16 n16_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len2 : 2 = n16_d2.length := by decide +kernel
def n16_d3 := [[FY,HN,JS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3 : LevelN true n16_T 3 n16_d3 :=
  levelStep_fast (nl := 2) (nx := n16_x2) (hintWords 4 256 [0xe4]) n16_cfg n16_l2 n16_len2 rfl (by decide +kernel)
def n16_x3 := toC16 n16_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len3 : 1 = n16_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 4 :=
  lowSearch n16_B n16_l3 (by decide +kernel)
def n17_T : Nat := 0x2ff02ff02ff02ff0
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,12,13),(1,13,15),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s0 : SliceProp true n17_R n17_T (0xaaaa,4,[2,3,1],false) :=
  mkSlice (w := 1) n17_B n15_B n15_L (by decide +kernel)
def n17_Z : List SliceD := [(0xaaaa,4,[2,3,1],false)]
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n17_s0
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[],[4,5,6,7,8,9,10,11,13],[0,1,2,3,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x400,0x800,0x2000]
def n17_QM : List Nat := [1,2,4,8,0x1000,0x4000,0x8000]
def n17_C16 := toC16 n17_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n17_PM n17_QM n17_C16 [] := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_h : List Nat := [0,1,2,3,4]
def n17_d4 := [[FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l4 : LevelN true n17_T 4 n17_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x4688000000]) n17_cfg (LevelN_nil true n17_T 3) rfl rfl (by decide +kernel)
def n17_x4 := toC16 n17_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len4 : 1 = n17_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 5 :=
  lowSearch n17_B n17_l4 (by decide +kernel)
def n18_T : Nat := 0x2ef22ef22ef22ef2
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s0 : SliceProp true n18_R n18_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n18_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s1 : SliceProp true n18_R n18_T (0xaaaa,4,[1,2,3],true) :=
  mkSlice (w := 1) n18_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s2 : SliceProp true n18_R n18_T (0xf0f,3,[3,0,1],false) :=
  mkSlice (w := 0) n18_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s3 : SliceProp true n18_R n18_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n18_B n0_B n0_L (by decide +kernel)
def n18_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],true),(0xf0f,3,[3,0,1],false),(0xff00,3,[0,1,2],false)]
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n18_s0
  · exact n18_s1
  · exact n18_s2
  · exact n18_s3
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(1,0,1)]),(0,[(1,0,1),(0,2,3)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2),(1,1,3)]),(0,[(3,0,2)])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[[]],[1,4,5,6,7,9,10,11,13],[0,2,3,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [2,16,32,64,0x80,0x200,0x400,0x800,0x2000]
def n18_QM : List Nat := [1,4,8,0x100,0x1000,0x4000,0x8000]
def n18_C16 := toC16 n18_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 10 10 127 9 7 128 0x102040810204081 0x7fffffffffffffff n18_PM n18_QM n18_C16 [] := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_h : List Nat := [0,2,3,1,5,8,4,6,7,9]
def n18_d3 := [[FY,HN,JS,LA],[FY,HN,KF,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l3 : LevelN true n18_T 3 n18_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x85]) n18_cfg (LevelN_nil true n18_T 2) rfl rfl (by decide +kernel)
def n18_x3 := toC16 n18_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len3 : 2 = n18_d3.length := by decide +kernel
def n18_d4 := [[FY,HN,JS,LH,LP],[AX,FY,HN,JS,LP],[FY,HF,HN,JS,LP],[CR,FY,HN,JS,LP],[BH,FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l4 : LevelN true n18_T 4 n18_d4 :=
  levelStep_fast (nl := 2) (nx := n18_x3) (hintWords 16 128 [0x292b7016013a4]) n18_cfg n18_l3 n18_len3 rfl (by decide +kernel)
def n18_x4 := toC16 n18_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len4 : 5 = n18_d4.length := by decide +kernel
def n18_d5 := [[FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l5 : LevelN true n18_T 5 n18_d5 :=
  levelStep_fast (nl := 5) (nx := n18_x4) (hintWords 16 128 [0xe232d33c2ba203302002000100]) n18_cfg n18_l4 n18_len4 rfl (by decide +kernel)
def n18_x5 := toC16 n18_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len5 : 1 = n18_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 6 :=
  lowSearch n18_B n18_l5 (by decide +kernel)
def n19_T : Nat := 0x1a1a1a1a1a1a1a1a
def n19_R : List Nat := [0,1,2]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := []
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by simp [n19_Z]
def n19_C : List (Nat × List (Nat × Nat × Nat)) := []
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,8,16]
def n19_QM : List Nat := [1,4,32,64,0x80]
def n19_C16 := toC16 n19_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 0 0 31 3 5 32 0x421 0x7fff n19_PM n19_QM n19_C16 [] := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_h : List Nat := []
def n19_d1 := [[FY,GO],[IS,JS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l1 : LevelN true n19_T 1 n19_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n19_cfg (LevelN_nil true n19_T 0) rfl rfl (by decide +kernel)
def n19_x1 := toC16 n19_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len1 : 2 = n19_d1.length := by decide +kernel
def n19_d2 := [[FY,JE,JS],[DG,FY,JS],[FY,GV,JS],[CL,FY,JS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l2 : LevelN true n19_T 2 n19_d2 :=
  levelStep_fast (nl := 2) (nx := n19_x1) (hintWords 2 512 [2]) n19_cfg n19_l1 n19_len1 rfl (by decide +kernel)
def n19_x2 := toC16 n19_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len2 : 4 = n19_d2.length := by decide +kernel
def n19_d3 := [[FY,HN,JS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l3 : LevelN true n19_T 3 n19_d3 :=
  levelStep_fast (nl := 4) (nx := n19_x2) (hintWords 4 256 [0xe4]) n19_cfg n19_l2 n19_len2 rfl (by decide +kernel)
def n19_x3 := toC16 n19_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len3 : 1 = n19_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 4 :=
  lowSearch n19_B n19_l3 (by decide +kernel)
def n20_T : Nat := 0xbebebebebebebebe
def n20_R : List Nat := [0,1,2]
def n20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := []
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by simp [n20_Z]
def n20_C : List (Nat × List (Nat × Nat × Nat)) := []
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[[],[1]],[1,2,3,4,5,7],[0,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [2,4,8,16,32,0x80]
def n20_QM : List Nat := [1,64]
def n20_C16 := toC16 n20_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 0 0 3 6 2 4 0x555 0xfff n20_PM n20_QM n20_C16 [] := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_h : List Nat := []
def n20_d1 := [[DG,KY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l1 : LevelN true n20_T 1 n20_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n20_cfg (LevelN_nil true n20_T 0) rfl rfl (by decide +kernel)
def n20_x1 := toC16 n20_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len1 : 1 = n20_d1.length := by decide +kernel
def n20_d2 := [[FY,HN,KY],[DG,FY,JS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l2 : LevelN true n20_T 2 n20_d2 :=
  levelStep_fast (nl := 1) (nx := n20_x1) (hintWords 2 512 [0]) n20_cfg n20_l1 n20_len1 rfl (by decide +kernel)
def n20_x2 := toC16 n20_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len2 : 2 = n20_d2.length := by decide +kernel
def n20_d3 := [[FY,HN,JS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l3 : LevelN true n20_T 3 n20_d3 :=
  levelStep_fast (nl := 2) (nx := n20_x2) (hintWords 4 256 [0xc6]) n20_cfg n20_l2 n20_len2 rfl (by decide +kernel)
def n20_x3 := toC16 n20_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len3 : 1 = n20_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 4 :=
  lowSearch n20_B n20_l3 (by decide +kernel)
def n21_T : Nat := 0x8bf88bf88bf88bf8
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s0 : SliceProp true n21_R n21_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n21_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s1 : SliceProp true n21_R n21_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n21_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s2 : SliceProp true n21_R n21_T (0xf0f,3,[0,3,1],false) :=
  mkSlice (w := 0) n21_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s3 : SliceProp true n21_R n21_T (0xff00,3,[2,1,0],true) :=
  mkSlice (w := 8) n21_B n0_B n0_L (by decide +kernel)
def n21_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0xaaaa,4,[1,2,3],false),(0xf0f,3,[0,3,1],false),(0xff00,3,[2,1,0],true)]
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n21_s0
  · exact n21_s1
  · exact n21_s2
  · exact n21_s3
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(1,0,1)]),(0,[(3,0,1),(2,2,3)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(0,1,2),(1,0,3)]),(0,[(3,1,2)])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[[]],[3,4,5,6,7,8,9,11,15],[0,1,2,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x800,0x8000]
def n21_QM : List Nat := [1,2,4,0x400,0x1000,0x2000,0x4000]
def n21_C16 := toC16 n21_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 10 10 127 9 7 128 0x102040810204081 0x7fffffffffffffff n21_PM n21_QM n21_C16 [] := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_h : List Nat := [0,2,3,1,5,8,4,6,7,9]
def n21_d3 := [[FY,HN,JS,KD],[FY,HN,LG,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l3 : LevelN true n21_T 3 n21_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x85]) n21_cfg (LevelN_nil true n21_T 2) rfl rfl (by decide +kernel)
def n21_x3 := toC16 n21_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len3 : 2 = n21_d3.length := by decide +kernel
def n21_d4 := [[FY,HN,JS,LH,LP],[AX,FY,HN,JS,LP],[FY,HF,HN,JS,LP],[CR,FY,HN,JS,LP],[BH,FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l4 : LevelN true n21_T 4 n21_d4 :=
  levelStep_fast (nl := 2) (nx := n21_x3) (hintWords 16 128 [0x29012b76a3104]) n21_cfg n21_l3 n21_len3 rfl (by decide +kernel)
def n21_x4 := toC16 n21_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len4 : 5 = n21_d4.length := by decide +kernel
def n21_d5 := [[FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l5 : LevelN true n21_T 5 n21_d5 :=
  levelStep_fast (nl := 5) (nx := n21_x4) (hintWords 16 128 [0xe232d33c2ba203302002100000]) n21_cfg n21_l4 n21_len4 rfl (by decide +kernel)
def n21_x5 := toC16 n21_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len5 : 1 = n21_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 6 :=
  lowSearch n21_B n21_l5 (by decide +kernel)
def n22_T : Nat := 0x1afa1afa1afa1afa
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s0 : SliceProp true n22_R n22_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n22_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s1 : SliceProp true n22_R n22_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n22_B n0_B n0_L (by decide +kernel)
def n22_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,3,[0,2,3],false)]
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n22_s0
  · exact n22_s1
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x800,0x1000]
def n22_QM : List Nat := [1,4,0x100,0x400,0x2000,0x4000,0x8000]
def n22_C16 := toC16 n22_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n22_PM n22_QM n22_C16 [] := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_h : List Nat := [0,1,2,3]
def n22_d4 := [[FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l4 : LevelN true n22_T 4 n22_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xe114]) n22_cfg (LevelN_nil true n22_T 3) rfl rfl (by decide +kernel)
def n22_x4 := toC16 n22_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len4 : 1 = n22_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 5 :=
  lowSearch n22_B n22_l4 (by decide +kernel)
def n23_T : Nat := 0xabccabccabccabcc
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s0 : SliceProp true n23_R n23_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n23_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s1 : SliceProp true n23_R n23_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n23_B n1_B n1_L (by decide +kernel)
def n23_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xf0f0,3,[0,1,3],false)]
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n23_s0
  · exact n23_s1
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(3,0,1)]),(0,[(0,1,2)])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[],[2,3,6,7,8,9,11,13,15],[0,1,4,5,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [4,8,64,0x80,0x100,0x200,0x800,0x2000,0x8000]
def n23_QM : List Nat := [1,2,16,32,0x400,0x1000,0x4000]
def n23_C16 := toC16 n23_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n23_PM n23_QM n23_C16 [] := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_h : List Nat := [0,1,2,3]
def n23_d4 := [[FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4 : LevelN true n23_T 4 n23_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x3854]) n23_cfg (LevelN_nil true n23_T 3) rfl rfl (by decide +kernel)
def n23_x4 := toC16 n23_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len4 : 1 = n23_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 5 :=
  lowSearch n23_B n23_l4 (by decide +kernel)
def n24_T : Nat := 0x1ade1ade1ade1ade
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s0 : SliceProp true n24_R n24_T (0x5555,3,[2,1,3],false) :=
  mkSlice (w := 0) n24_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s1 : SliceProp true n24_R n24_T (0xf0f0,3,[3,0,1],true) :=
  mkSlice (w := 4) n24_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s2 : SliceProp true n24_R n24_T (0xff,4,[1,0,2],false) :=
  mkSlice (w := 0) n24_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s3 : SliceProp true n24_R n24_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n24_B n19_B n19_L (by decide +kernel)
def n24_Z : List SliceD := [(0x5555,3,[2,1,3],false),(0xf0f0,3,[3,0,1],true),(0xff,4,[1,0,2],false),(0xff00,4,[0,1,2],false)]
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n24_s0
  · exact n24_s1
  · exact n24_s2
  · exact n24_s3
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(3,[(1,0,1)]),(2,[]),(1,[]),(3,[(3,0,1),(2,2,3)]),(3,[(3,0,1)]),(3,[(0,1,2),(1,0,3)]),(3,[(0,1,2)]),(3,[(3,1,2)])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[[]],[1,2,3,4,6,7,9,11,12],[0,5,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [2,4,8,16,64,0x80,0x200,0x800,0x1000]
def n24_QM : List Nat := [1,32,0x100,0x400,0x2000,0x4000,0x8000]
def n24_C16 := toC16 n24_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 10 10 127 9 7 128 0x102040810204081 0x7fffffffffffffff n24_PM n24_QM n24_C16 [] := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_h : List Nat := [0,1,4,3,5,7,2,6,8,9]
def n24_d3 := [[FY,GO,HN,LP],[HN,IS,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l3 : LevelN true n24_T 3 n24_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [61]) n24_cfg (LevelN_nil true n24_T 2) rfl rfl (by decide +kernel)
def n24_x3 := toC16 n24_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len3 : 2 = n24_d3.length := by decide +kernel
def n24_d4 := [[FY,HN,JE,JS,LP],[DG,FY,HN,JS,LP],[DM,FY,HN,JS,LP],[FY,GV,HN,JS,LP],[CL,FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l4 : LevelN true n24_T 4 n24_d4 :=
  levelStep_fast (nl := 2) (nx := n24_x3) (hintWords 16 128 [0x93081b16a4032]) n24_cfg n24_l3 n24_len3 rfl (by decide +kernel)
def n24_x4 := toC16 n24_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len4 : 5 = n24_d4.length := by decide +kernel
def n24_d5 := [[FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l5 : LevelN true n24_T 5 n24_d5 :=
  levelStep_fast (nl := 5) (nx := n24_x4) (hintWords 16 128 [0x4040000030e44d0101c141b1a1]) n24_cfg n24_l4 n24_len4 rfl (by decide +kernel)
def n24_x5 := toC16 n24_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len5 : 1 = n24_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 6 :=
  lowSearch n24_B n24_l5 (by decide +kernel)
def n25_T : Nat := 0x1e1e1e1e1e1e1e1e
def n25_R : List Nat := [0,1,2]
def n25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := []
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by simp [n25_Z]
def n25_C : List (Nat × List (Nat × Nat × Nat)) := []
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [2,4,8,16]
def n25_QM : List Nat := [1,32,64,0x80]
def n25_C16 := toC16 n25_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 0 0 15 4 4 16 0x1111 0xffff n25_PM n25_QM n25_C16 [] := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_h : List Nat := []
def n25_d1 := [[JE,JS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l1 : LevelN true n25_T 1 n25_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n25_cfg (LevelN_nil true n25_T 0) rfl rfl (by decide +kernel)
def n25_x1 := toC16 n25_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len1 : 1 = n25_d1.length := by decide +kernel
def n25_d2 := [[FY,JE,JS],[JE,JS],[BX,HN,JS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l2 : LevelN true n25_T 2 n25_d2 :=
  levelStep_fast (nl := 1) (nx := n25_x1) (hintWords 2 512 [0]) n25_cfg n25_l1 n25_len1 rfl (by decide +kernel)
def n25_x2 := toC16 n25_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len2 : 3 = n25_d2.length := by decide +kernel
def n25_d3 := [[FY,HN,JS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l3 : LevelN true n25_T 3 n25_d3 :=
  levelStep_fast (nl := 3) (nx := n25_x2) (hintWords 8 170 [0x5458]) n25_cfg n25_l2 n25_len2 rfl (by decide +kernel)
def n25_x3 := toC16 n25_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len3 : 1 = n25_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 4 :=
  lowSearch n25_B n25_l3 (by decide +kernel)
def n26_T : Nat := 0x256025602560256
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s0 : SliceProp true n26_R n26_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n26_B n19_B n19_L (by decide +kernel)
def n26_Z : List SliceD := [(0x3333,4,[0,3,2],false)]
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n26_s0
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [2,4,16,64,0x200]
def n26_QM : List Nat := [1,8,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n26_C16 := toC16 n26_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n26_PM n26_QM n26_C16 [] := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_h : List Nat := [0,1,2]
def n26_d4 := [[FY,HN,JS,LP]]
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
def n27_T : Nat := 0xabeeabeeabeeabee
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n27_B n19_B n19_L (by decide +kernel)
def n27_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n27_s0
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[],[1,2,3,5,6,7,8,9,11,13,15],[0,4,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [2,4,8,32,64,0x80,0x100,0x200,0x800,0x2000,0x8000]
def n27_QM : List Nat := [1,16,0x400,0x1000,0x4000]
def n27_C16 := toC16 n27_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 5 5 31 11 5 32 0x4210842108421 0x7fffffffffffff n27_PM n27_QM n27_C16 [] := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_h : List Nat := [0,1,2,3,4]
def n27_d4 := [[FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4 : LevelN true n27_T 4 n27_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23440000]) n27_cfg (LevelN_nil true n27_T 3) rfl rfl (by decide +kernel)
def n27_x4 := toC16 n27_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len4 : 1 = n27_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 5 :=
  lowSearch n27_B n27_l4 (by decide +kernel)
def n28_T : Nat := 0x8bfc8bfc8bfc8bfc
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s0 : SliceProp true n28_R n28_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n28_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s1 : SliceProp true n28_R n28_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n28_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s2 : SliceProp true n28_R n28_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n28_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s3 : SliceProp true n28_R n28_T (0xff00,3,[2,1,0],true) :=
  mkSlice (w := 8) n28_B n0_B n0_L (by decide +kernel)
def n28_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xf0f,4,[0,1,3],false),(0xff00,3,[2,1,0],true)]
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n28_s0
  · exact n28_s1
  · exact n28_s2
  · exact n28_s3
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(1,[]),(2,[]),(1,[(1,0,1)]),(1,[(3,0,2),(1,0,1)]),(1,[(3,0,2)])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[[]],[2,3,4,5,6,7,8,9,11,15],[0,1,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [4,8,16,32,64,0x80,0x100,0x200,0x800,0x8000]
def n28_QM : List Nat := [1,2,0x400,0x1000,0x2000,0x4000]
def n28_C16 := toC16 n28_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 9 9 63 10 6 64 0x41041041041041 0xfffffffffffffff n28_PM n28_QM n28_C16 [] := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_h : List Nat := [0,5,2,1,4,6,7,3,8]
def n28_d3 := [[FY,HF,LH,LP],[CR,FY,LH,LP],[FY,HN,LG,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l3 : LevelN true n28_T 3 n28_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x1d2]) n28_cfg (LevelN_nil true n28_T 2) rfl rfl (by decide +kernel)
def n28_x3 := toC16 n28_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len3 : 3 = n28_d3.length := by decide +kernel
def n28_d4 := [[FY,HN,LH,LP],[FY,HF,HN,JS,LP],[CR,FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l4 : LevelN true n28_T 4 n28_d4 :=
  levelStep_fast (nl := 3) (nx := n28_x3) (hintWords 16 128 [0xa80495b40a953626262222]) n28_cfg n28_l3 n28_len3 rfl (by decide +kernel)
def n28_x4 := toC16 n28_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len4 : 3 = n28_d4.length := by decide +kernel
def n28_d5 := [[FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l5 : LevelN true n28_T 5 n28_d5 :=
  levelStep_fast (nl := 3) (nx := n28_x4) (hintWords 16 128 [0x5115b11a5559554011000000400000]) n28_cfg n28_l4 n28_len4 rfl (by decide +kernel)
def n28_x5 := toC16 n28_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len5 : 1 = n28_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 6 :=
  lowSearch n28_B n28_l5 (by decide +kernel)
def n29_T : Nat := 0x88b888b888b888b8
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s0 : SliceProp true n29_R n29_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n29_B n0_B n0_L (by decide +kernel)
def n29_Z : List SliceD := [(0xf0f0,3,[3,1,0],true)]
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n29_s0
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [8,16,32,0x80,0x800,0x8000]
def n29_QM : List Nat := [1,2,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n29_C16 := toC16 n29_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n29_PM n29_QM n29_C16 [] := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_h : List Nat := [0]
def n29_d3 := [[FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3 : LevelN true n29_T 3 n29_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n29_cfg (LevelN_nil true n29_T 2) rfl rfl (by decide +kernel)
def n29_x3 := toC16 n29_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len3 : 1 = n29_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 4 :=
  lowSearch n29_B n29_l3 (by decide +kernel)
def n30_T : Nat := 0x888fb8bc888fb8bc
def n30_R : List Nat := [0,1,2,3,4]
def n30_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s0 : SliceProp true n30_R n30_T (0x55555555,5,[2,1,4,3],false) :=
  mkSlice (w := 0) n30_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s1 : SliceProp true n30_R n30_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n30_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s2 : SliceProp true n30_R n30_T (0x11111111,4,[2,3,4],false) :=
  mkSlice (w := 0) n30_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s3 : SliceProp true n30_R n30_T (0xf0f0f0f,4,[1,0,4,3],false) :=
  mkSlice (w := 0) n30_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s4 : SliceProp true n30_R n30_T (0xf000f0,3,[4,1,0],true) :=
  mkSlice (w := 4) n30_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s5 : SliceProp true n30_R n30_T (0xff00ff,6,[0,1,4,2],false) :=
  mkSlice (w := 0) n30_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s6 : SliceProp true n30_R n30_T (0xff00ff00,4,[0,1,2,4],false) :=
  mkSlice (w := 8) n30_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s7 : SliceProp true n30_R n30_T (0xffff,5,[0,2,3,1],false) :=
  mkSlice (w := 0) n30_B n23_B n23_L (by decide +kernel)
def n30_Z : List SliceD := [(0x55555555,5,[2,1,4,3],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x11111111,4,[2,3,4],false),(0xf0f0f0f,4,[1,0,4,3],false),(0xf000f0,3,[4,1,0],true),(0xff00ff,6,[0,1,4,2],false),(0xff00ff00,4,[0,1,2,4],false),(0xffff,5,[0,2,3,1],false)]
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n30_s0
  · exact n30_s1
  · exact n30_s2
  · exact n30_s3
  · exact n30_s4
  · exact n30_s5
  · exact n30_s6
  · exact n30_s7
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[]),(4,[]),(6,[]),(7,[]),(2,[]),(5,[])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[],[2,3,4,5,7,11,12,13,15,16,17,18,19,23,27,31],[0,1,6,8,9,10,14,20,21,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [4,8,16,32,0x80,0x800,0x1000,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x800000,0x8000000,0x80000000]
def n30_QM : List Nat := [1,2,64,0x100,0x200,0x400,0x4000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n30_C16 := toC16 n30_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 8 8 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n30_PM n30_QM n30_C16 [] := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_h : List Nat := [3,0,1,4,5,7,2,6]
def n30_d6 := [[FY,HN,JS,LP,ML]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l6 : LevelN true n30_T 6 n30_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x238d967b3e1b6eb5c8cb64001c8cb650000]) n30_cfg (LevelN_nil true n30_T 5) rfl rfl (by decide +kernel)
def n30_x6 := toC16 n30_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len6 : 1 = n30_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 7 :=
  lowSearch n30_B n30_l6 (by decide +kernel)
def n31_T : Nat := 0xabfeabfeabfeabfe
def n31_R : List Nat := [0,1,2,3]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s0 : SliceProp true n31_R n31_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n31_B n25_B n25_L (by decide +kernel)
def n31_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n31_s0
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[],[1,2,3,4,5,6,7,8,9,11,13,15],[0,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,4,8,16,32,64,0x80,0x100,0x200,0x800,0x2000,0x8000]
def n31_QM : List Nat := [1,0x400,0x1000,0x4000]
def n31_C16 := toC16 n31_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 4 4 15 12 4 16 0x111111111111 0xffffffffffff n31_PM n31_QM n31_C16 [] := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_h : List Nat := [1,0,2,3]
def n31_d4 := [[FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l4 : LevelN true n31_T 4 n31_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x380555]) n31_cfg (LevelN_nil true n31_T 3) rfl rfl (by decide +kernel)
def n31_x4 := toC16 n31_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len4 : 1 = n31_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 5 :=
  lowSearch n31_B n31_l4 (by decide +kernel)
def n32_T : Nat := 0x256ff560256ff56
def n32_R : List Nat := [0,1,2,3,4]
def n32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s0 : SliceProp true n32_R n32_T (0x55555555,4,[1,2,3,4],false) :=
  mkSlice (w := 0) n32_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s1 : SliceProp true n32_R n32_T (0x33333333,6,[0,3,2,4],false) :=
  mkSlice (w := 0) n32_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s2 : SliceProp true n32_R n32_T (0xc0c0c0c,3,[4,0,3],true) :=
  mkSlice (w := 2) n32_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s3 : SliceProp true n32_R n32_T (0x30303030,3,[4,0,3],true) :=
  mkSlice (w := 4) n32_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s4 : SliceProp true n32_R n32_T (0xff,4,[1,2,0],false) :=
  mkSlice (w := 0) n32_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s5 : SliceProp true n32_R n32_T (0xffff,5,[3,1,2,0],false) :=
  mkSlice (w := 0) n32_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s6 : SliceProp true n32_R n32_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n32_B n26_B n26_L (by decide +kernel)
def n32_Z : List SliceD := [(0x55555555,4,[1,2,3,4],false),(0x33333333,6,[0,3,2,4],false),(0xc0c0c0c,3,[4,0,3],true),(0x30303030,3,[4,0,3],true),(0xff,4,[1,2,0],false),(0xffff,5,[3,1,2,0],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n32_s0
  · exact n32_s1
  · exact n32_s2
  · exact n32_s3
  · exact n32_s4
  · exact n32_s5
  · exact n32_s6
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(5,[]),(0,[]),(3,[]),(4,[]),(1,[]),(6,[])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[],[1,2,4,6,8,9,10,11,12,13,14,15,17,18,20,22,25],[0,3,5,7,16,19,21,23,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [2,4,16,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x100000,0x400000,0x2000000]
def n32_QM : List Nat := [1,8,32,0x80,0x10000,0x80000,0x200000,0x800000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n32_C16 := toC16 n32_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 7 7 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n32_PM n32_QM n32_C16 [] := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_h : List Nat := [0,3,2,1,5,4,6]
def n32_d6 := [[FY,HN,JS,LP,ML]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6 : LevelN true n32_T 6 n32_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x7124b0c30c061861d145b4028a8a209a682]) n32_cfg (LevelN_nil true n32_T 5) rfl rfl (by decide +kernel)
def n32_x6 := toC16 n32_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len6 : 1 = n32_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 7 :=
  lowSearch n32_B n32_l6 (by decide +kernel)
def n33_T : Nat := 0x38bf0f8038bf0f8
def n33_R : List Nat := [0,1,2,3,4]
def n33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,3,11),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0x550055,4,[2,1,4],false) :=
  mkSlice (w := 0) n33_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s1 : SliceProp true n33_R n33_T (0xf0f0f0f,4,[4,0,1,3],false) :=
  mkSlice (w := 0) n33_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s2 : SliceProp true n33_R n33_T (0xff00ff,6,[0,1,2,4],false) :=
  mkSlice (w := 0) n33_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s3 : SliceProp true n33_R n33_T (0x55005500,4,[2,1,4],false) :=
  mkSlice (w := 8) n33_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s4 : SliceProp true n33_R n33_T (0xffff0000,4,[3,2,1,0],true) :=
  mkSlice (w := 16) n33_B n12_B n12_L (by decide +kernel)
def n33_Z : List SliceD := [(0x550055,4,[2,1,4],false),(0xf0f0f0f,4,[4,0,1,3],false),(0xff00ff,6,[0,1,2,4],false),(0x55005500,4,[2,1,4],false),(0xffff0000,4,[3,2,1,0],true)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n33_s0
  · exact n33_s1
  · exact n33_s2
  · exact n33_s3
  · exact n33_s4
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[(3,0,1)]),(1,[]),(2,[]),(4,[]),(2,[(1,1,2)]),(2,[(2,1,2)]),(3,[]),(2,[(0,1,3)]),(2,[(3,1,3)]),(2,[(3,2,3)])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[],[3,4,5,6,7,12,13,14,15,16,17,19,23,24,25],[0,1,2,8,9,10,11,18,20,21,22,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [8,16,32,64,0x80,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x80000,0x800000,0x1000000,0x2000000]
def n33_QM : List Nat := [1,2,4,0x100,0x200,0x400,0x800,0x40000,0x100000,0x200000,0x400000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n33_C16 := toC16 n33_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 11 11 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n33_PM n33_QM n33_C16 [] := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_h : List Nat := [0,2,4,1,3,5,6,7,8,9,10]
def n33_d6 := [[FY,HN,JS,LP,ML]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l6 : LevelN true n33_T 6 n33_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x440a24202029448070000265204400300000002002100000]) n33_cfg (LevelN_nil true n33_T 5) rfl rfl (by decide +kernel)
def n33_x6 := toC16 n33_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len6 : 1 = n33_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 7 :=
  lowSearch n33_B n33_l6 (by decide +kernel)
def n34_T : Nat := 0x888fbbb8888fbbb8
def n34_R : List Nat := [0,1,2,3,4]
def n34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s0 : SliceProp true n34_R n34_T (0x55555555,5,[4,2,3,1],false) :=
  mkSlice (w := 0) n34_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s1 : SliceProp true n34_R n34_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n34_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s2 : SliceProp true n34_R n34_T (0x11111111,4,[2,3,4],false) :=
  mkSlice (w := 0) n34_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s3 : SliceProp true n34_R n34_T (0xf0f0f0f,6,[0,1,4,3],false) :=
  mkSlice (w := 0) n34_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s4 : SliceProp true n34_R n34_T (0xf000f0,3,[4,1,0],true) :=
  mkSlice (w := 4) n34_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s5 : SliceProp true n34_R n34_T (0xf000f00,3,[4,1,0],true) :=
  mkSlice (w := 8) n34_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s6 : SliceProp true n34_R n34_T (0xffff,4,[0,2,3,1],false) :=
  mkSlice (w := 0) n34_B n9_B n9_L (by decide +kernel)
def n34_Z : List SliceD := [(0x55555555,5,[4,2,3,1],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x11111111,4,[2,3,4],false),(0xf0f0f0f,6,[0,1,4,3],false),(0xf000f0,3,[4,1,0],true),(0xf000f00,3,[4,1,0],true),(0xffff,4,[0,2,3,1],false)]
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n34_s0
  · exact n34_s1
  · exact n34_s2
  · exact n34_s3
  · exact n34_s4
  · exact n34_s5
  · exact n34_s6
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(4,[]),(1,[]),(5,[]),(6,[]),(2,[]),(3,[])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[3,4,5,7,8,9,11,12,13,15,16,17,18,19,23,27,31],[0,1,2,6,10,14,20,21,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [8,16,32,0x80,0x100,0x200,0x800,0x1000,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x800000,0x8000000,0x80000000]
def n34_QM : List Nat := [1,2,4,64,0x400,0x4000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n34_C16 := toC16 n34_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 7 7 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n34_PM n34_QM n34_C16 [] := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_h : List Nat := [1,3,4,0,6,5,2]
def n34_d6 := [[FY,HN,JS,LP,ML]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l6 : LevelN true n34_T 6 n34_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x10b91998e3b6265b0b6592e010b6592d0000]) n34_cfg (LevelN_nil true n34_T 5) rfl rfl (by decide +kernel)
def n34_x6 := toC16 n34_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len6 : 1 = n34_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 7 :=
  lowSearch n34_B n34_l6 (by decide +kernel)
def n35_T : Nat := 0x1bee1bee1bee1bee
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n35_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s1 : SliceProp true n35_R n35_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n35_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s2 : SliceProp true n35_R n35_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n35_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s3 : SliceProp true n35_R n35_T (0xff00,3,[2,1,0],true) :=
  mkSlice (w := 8) n35_B n1_B n1_L (by decide +kernel)
def n35_Z : List SliceD := [(0x3333,4,[0,3,2],false),(0xf0f,4,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,3,[2,1,0],true)]
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n35_s0
  · exact n35_s1
  · exact n35_s2
  · exact n35_s3
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[(1,0,1)]),(2,[(1,0,1)]),(1,[(3,0,2),(1,0,1)]),(2,[]),(1,[]),(1,[(3,0,2)])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[[]],[1,2,3,5,6,7,8,9,11,12],[0,4,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [2,4,8,32,64,0x80,0x100,0x200,0x800,0x1000]
def n35_QM : List Nat := [1,16,0x400,0x2000,0x4000,0x8000]
def n35_C16 := toC16 n35_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 8 8 63 10 6 64 0x41041041041041 0xfffffffffffffff n35_PM n35_QM n35_C16 [] := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_h : List Nat := [0,5,3,1,6,2,4,7]
def n35_d3 := [[FP,JE,JS,LP],[DR,JE,JS,LP],[FY,JA,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3 : LevelN true n35_T 3 n35_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x11b]) n35_cfg (LevelN_nil true n35_T 2) rfl rfl (by decide +kernel)
def n35_x3 := toC16 n35_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len3 : 3 = n35_d3.length := by decide +kernel
def n35_d4 := [[FY,JE,JS,LP],[FP,FY,HN,JS,LP],[DR,FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l4 : LevelN true n35_T 4 n35_d4 :=
  levelStep_fast (nl := 3) (nx := n35_x3) (hintWords 16 128 [0x79658560a3232983333200]) n35_cfg n35_l3 n35_len3 rfl (by decide +kernel)
def n35_x4 := toC16 n35_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len4 : 3 = n35_d4.length := by decide +kernel
def n35_d5 := [[FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l5 : LevelN true n35_T 5 n35_d5 :=
  levelStep_fast (nl := 3) (nx := n35_x4) (hintWords 16 128 [0x55116501100000a119555565000800]) n35_cfg n35_l4 n35_len4 rfl (by decide +kernel)
def n35_x5 := toC16 n35_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len5 : 1 = n35_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 6 :=
  lowSearch n35_B n35_l5 (by decide +kernel)
def n36_T : Nat := 0x2ce02ce02ce02ce
def n36_R : List Nat := [0,1,2,3]
def n36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s0 : SliceProp true n36_R n36_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n36_B n1_B n1_L (by decide +kernel)
def n36_Z : List SliceD := [(0xaaaa,3,[3,2,1],true)]
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n36_s0
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [2,4,8,64,0x80,0x200]
def n36_QM : List Nat := [1,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n36_C16 := toC16 n36_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n36_PM n36_QM n36_C16 [] := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_h : List Nat := [0]
def n36_d3 := [[FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l3 : LevelN true n36_T 3 n36_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n36_cfg (LevelN_nil true n36_T 2) rfl rfl (by decide +kernel)
def n36_x3 := toC16 n36_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len3 : 1 = n36_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 4 :=
  lowSearch n36_B n36_l3 (by decide +kernel)
def n37_T : Nat := 0x256cede0256cede
def n37_R : List Nat := [0,1,2,3,4]
def n37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0x55555555,4,[1,2,4,3],false) :=
  mkSlice (w := 0) n37_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s1 : SliceProp true n37_R n37_T (0xaa00aa,3,[4,2,1],true) :=
  mkSlice (w := 1) n37_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s2 : SliceProp true n37_R n37_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n37_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s3 : SliceProp true n37_R n37_T (0xf0f0f0f,5,[0,3,1,4],false) :=
  mkSlice (w := 0) n37_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s4 : SliceProp true n37_R n37_T (0xff00ff,6,[1,2,4,0],false) :=
  mkSlice (w := 0) n37_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s5 : SliceProp true n37_R n37_T (0xff00ff00,4,[0,1,2,4],false) :=
  mkSlice (w := 8) n37_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s6 : SliceProp true n37_R n37_T (0xffff,5,[1,0,3,2],false) :=
  mkSlice (w := 0) n37_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s7 : SliceProp true n37_R n37_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n37_B n26_B n26_L (by decide +kernel)
def n37_Z : List SliceD := [(0x55555555,4,[1,2,4,3],false),(0xaa00aa,3,[4,2,1],true),(0x3333,4,[0,3,2],false),(0xf0f0f0f,5,[0,3,1,4],false),(0xff00ff,6,[1,2,4,0],false),(0xff00ff00,4,[0,1,2,4],false),(0xffff,5,[1,0,3,2],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n37_s0
  · exact n37_s1
  · exact n37_s2
  · exact n37_s3
  · exact n37_s4
  · exact n37_s5
  · exact n37_s6
  · exact n37_s7
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[]),(5,[]),(4,[]),(2,[]),(6,[]),(7,[])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[],[1,2,3,4,6,7,9,10,11,14,15,17,18,20,22,25],[0,5,8,12,13,16,19,21,23,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [2,4,8,16,64,0x80,0x200,0x400,0x800,0x4000,0x8000,0x20000,0x40000,0x100000,0x400000,0x2000000]
def n37_QM : List Nat := [1,32,0x100,0x1000,0x2000,0x10000,0x80000,0x200000,0x800000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n37_C16 := toC16 n37_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 8 8 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n37_PM n37_QM n37_C16 [] := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_h : List Nat := [2,1,0,3,6,4,5,7]
def n37_d6 := [[FY,HN,JS,LP,ML]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6 : LevelN true n37_T 6 n37_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x1a6892536b7db64da24d250422118410410]) n37_cfg (LevelN_nil true n37_T 5) rfl rfl (by decide +kernel)
def n37_x6 := toC16 n37_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len6 : 1 = n37_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 7 :=
  lowSearch n37_B n37_l6 (by decide +kernel)
def n38_T : Nat := 0x38bfcfc038bfcfc
def n38_R : List Nat := [0,1,2,3,4]
def n38_E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,0,4),(3,19,27),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0x550055,4,[1,2,4],false) :=
  mkSlice (w := 0) n38_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s1 : SliceProp true n38_R n38_T (0xf0f0f0f,5,[0,3,1,4],false) :=
  mkSlice (w := 0) n38_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s2 : SliceProp true n38_R n38_T (0xff00ff,6,[0,1,2,4],false) :=
  mkSlice (w := 0) n38_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s3 : SliceProp true n38_R n38_T (0x55005500,4,[1,2,4],false) :=
  mkSlice (w := 8) n38_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s4 : SliceProp true n38_R n38_T (0xffff0000,4,[3,2,1,0],true) :=
  mkSlice (w := 16) n38_B n12_B n12_L (by decide +kernel)
def n38_Z : List SliceD := [(0x550055,4,[1,2,4],false),(0xf0f0f0f,5,[0,3,1,4],false),(0xff00ff,6,[0,1,2,4],false),(0x55005500,4,[1,2,4],false),(0xffff0000,4,[3,2,1,0],true)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n38_s0
  · exact n38_s1
  · exact n38_s2
  · exact n38_s3
  · exact n38_s4
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(4,[]),(2,[(3,0,1)]),(2,[]),(2,[(3,0,3)]),(1,[]),(2,[(1,1,2)]),(3,[]),(2,[(0,1,3)]),(2,[(3,1,3)])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[],[2,3,4,5,6,7,10,11,12,13,14,15,16,17,19,23,24,25],[0,1,8,9,18,20,21,22,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [4,8,16,32,64,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x80000,0x800000,0x1000000,0x2000000]
def n38_QM : List Nat := [1,2,0x100,0x200,0x40000,0x100000,0x200000,0x400000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n38_C16 := toC16 n38_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 10 10 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n38_PM n38_QM n38_C16 [] := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_h : List Nat := [0,1,5,7,2,3,4,6,8,9]
def n38_d6 := [[FY,HN,JS,LP,ML]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6 : LevelN true n38_T 6 n38_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x7011005115000091180700005556554011000300000000000200000]) n38_cfg (LevelN_nil true n38_T 5) rfl rfl (by decide +kernel)
def n38_x6 := toC16 n38_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len6 : 1 = n38_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 7 :=
  lowSearch n38_B n38_l6 (by decide +kernel)
def n39_T : Nat := 0x2aace0202aace02
def n39_R : List Nat := [0,1,2,3,4]
def n39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,2,10),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s0 : SliceProp true n39_R n39_T (0xaaaaaaaa,6,[3,4,2,1],true) :=
  mkSlice (w := 1) n39_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s1 : SliceProp true n39_R n39_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n39_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s2 : SliceProp true n39_R n39_T (0xff00ff00,4,[0,1,2,4],false) :=
  mkSlice (w := 8) n39_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s3 : SliceProp true n39_R n39_T (0xffff,4,[3,1,0,2],false) :=
  mkSlice (w := 0) n39_B n29_B n29_L (by decide +kernel)
def n39_Z : List SliceD := [(0xaaaaaaaa,6,[3,4,2,1],true),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff00,4,[0,1,2,4],false),(0xffff,4,[3,1,0,2],false)]
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n39_s0
  · exact n39_s1
  · exact n39_s2
  · exact n39_s3
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(3,[]),(0,[(2,2,3)]),(0,[(0,0,3)]),(0,[(2,0,3)]),(0,[(1,1,3)]),(0,[(3,1,3)]),(0,[(2,0,1)])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[],[1,9,10,11,14,15,17,19,21,23,25],[0,2,3,4,5,6,7,8,12,13,16,18,20,22,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [2,0x200,0x400,0x800,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000,0x2000000]
def n39_QM : List Nat := [1,4,8,16,32,64,0x80,0x100,0x1000,0x2000,0x10000,0x40000,0x100000,0x400000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n39_C16 := toC16 n39_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 10 10 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n39_PM n39_QM n39_C16 [] := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_h : List Nat := [0,1,2,3,4,5,6,7,8,9]
def n39_d6 := [[FY,HN,JS,LP,ML]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6 : LevelN true n39_T 6 n39_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x29233003022038736225400000311312210000101111]) n39_cfg (LevelN_nil true n39_T 5) rfl rfl (by decide +kernel)
def n39_x6 := toC16 n39_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len6 : 1 = n39_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 7 :=
  lowSearch n39_B n39_l6 (by decide +kernel)
def n40_T : Nat := 0x6a6a6a6a6a6a6a6a
def n40_R : List Nat := [0,1,2]
def n40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
def n40_Z : List SliceD := []
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by simp [n40_Z]
def n40_C : List (Nat × List (Nat × Nat × Nat)) := []
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [2,8,32,64]
def n40_QM : List Nat := [1,4,16,0x80]
def n40_C16 := toC16 n40_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 0 0 15 4 4 16 0x1111 0xffff n40_PM n40_QM n40_C16 [] := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_h : List Nat := []
def n40_d1 := [[FY,GV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l1 : LevelN true n40_T 1 n40_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n40_cfg (LevelN_nil true n40_T 0) rfl rfl (by decide +kernel)
def n40_x1 := toC16 n40_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len1 : 1 = n40_d1.length := by decide +kernel
def n40_d2 := [[FY,GV,HN],[FY,GV],[AX,FY,HN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l2 : LevelN true n40_T 2 n40_d2 :=
  levelStep_fast (nl := 1) (nx := n40_x1) (hintWords 2 512 [0]) n40_cfg n40_l1 n40_len1 rfl (by decide +kernel)
def n40_x2 := toC16 n40_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len2 : 3 = n40_d2.length := by decide +kernel
def n40_d3 := [[FY,HN,JS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l3 : LevelN true n40_T 3 n40_d3 :=
  levelStep_fast (nl := 3) (nx := n40_x2) (hintWords 8 170 [0x5458]) n40_cfg n40_l2 n40_len2 rfl (by decide +kernel)
def n40_x3 := toC16 n40_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len3 : 1 = n40_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 4 :=
  lowSearch n40_B n40_l3 (by decide +kernel)
def n41_T : Nat := 0x1af01af01af01af0
def n41_R : List Nat := [0,1,2,3]
def n41_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s0 : SliceProp true n41_R n41_T (0x3333,4,[2,0,3],false) :=
  mkSlice (w := 0) n41_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s1 : SliceProp true n41_R n41_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n41_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s2 : SliceProp true n41_R n41_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n41_B n19_B n19_L (by decide +kernel)
def n41_Z : List SliceD := [(0x3333,4,[2,0,3],false),(0xcccc,4,[0,2,3],false),(0xff00,4,[0,1,2],false)]
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n41_s0
  · exact n41_s1
  · exact n41_s2
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(1,[(1,0,1)]),(1,[(1,0,1),(0,2,3)]),(1,[(2,0,1)])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[[]],[4,5,6,7,9,11,12],[0,1,2,3,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [16,32,64,0x80,0x200,0x800,0x1000]
def n41_QM : List Nat := [1,2,4,8,0x100,0x400,0x2000,0x4000,0x8000]
def n41_C16 := toC16 n41_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n41_PM n41_QM n41_C16 [] := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_h : List Nat := [0,1,2,4,3,5]
def n41_d3 := [[FY,HN,JS,KS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3 : LevelN true n41_T 3 n41_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n41_cfg (LevelN_nil true n41_T 2) rfl rfl (by decide +kernel)
def n41_x3 := toC16 n41_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len3 : 1 = n41_d3.length := by decide +kernel
def n41_d4 := [[FE,FY,HN,JS,LP],[FY,HN,JS,KY,LP],[AP,FY,HN,JS,LP],[DM,FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l4 : LevelN true n41_T 4 n41_d4 :=
  levelStep_fast (nl := 1) (nx := n41_x3) (hintWords 8 170 [0x2aa2314d1]) n41_cfg n41_l3 n41_len3 rfl (by decide +kernel)
def n41_x4 := toC16 n41_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len4 : 4 = n41_d4.length := by decide +kernel
def n41_d5 := [[FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5 : LevelN true n41_T 5 n41_d5 :=
  levelStep_fast (nl := 4) (nx := n41_x4) (hintWords 16 128 [0x1111210000009876211111]) n41_cfg n41_l4 n41_len4 rfl (by decide +kernel)
def n41_x5 := toC16 n41_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len5 : 1 = n41_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 6 :=
  lowSearch n41_B n41_l5 (by decide +kernel)
def n42_T : Nat := 0x9a9a9a9a9a9a9a9a
def n42_R : List Nat := [0,1,2]
def n42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
def n42_Z : List SliceD := []
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by simp [n42_Z]
def n42_C : List (Nat × List (Nat × Nat × Nat)) := []
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[[]],[1,3,4,7],[0,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [2,8,16,0x80]
def n42_QM : List Nat := [1,4,32,64]
def n42_C16 := toC16 n42_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 0 0 15 4 4 16 0x1111 0xffff n42_PM n42_QM n42_C16 [] := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_h : List Nat := []
def n42_d1 := [[CL,FY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l1 : LevelN true n42_T 1 n42_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n42_cfg (LevelN_nil true n42_T 0) rfl rfl (by decide +kernel)
def n42_x1 := toC16 n42_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len1 : 1 = n42_d1.length := by decide +kernel
def n42_d2 := [[FY,GV,JS],[FY,HN,LH],[CL,FY,HN],[CL,FY,JS],[CL,FY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l2 : LevelN true n42_T 2 n42_d2 :=
  levelStep_fast (nl := 1) (nx := n42_x1) (hintWords 2 512 [0]) n42_cfg n42_l1 n42_len1 rfl (by decide +kernel)
def n42_x2 := toC16 n42_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len2 : 5 = n42_d2.length := by decide +kernel
def n42_d3 := [[FY,HN,JS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l3 : LevelN true n42_T 3 n42_d3 :=
  levelStep_fast (nl := 5) (nx := n42_x2) (hintWords 8 170 [0x4688]) n42_cfg n42_l2 n42_len2 rfl (by decide +kernel)
def n42_x3 := toC16 n42_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len3 : 1 = n42_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 4 :=
  lowSearch n42_B n42_l3 (by decide +kernel)
def n43_T : Nat := 0x19aa19aa19aa19aa
def n43_R : List Nat := [0,1,2,3]
def n43_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,11,15),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s0 : SliceProp true n43_R n43_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n43_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s1 : SliceProp true n43_R n43_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n43_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s2 : SliceProp true n43_R n43_T (0xff00,4,[2,0,1],true) :=
  mkSlice (w := 8) n43_B n16_B n16_L (by decide +kernel)
def n43_Z : List SliceD := [(0xf0f,4,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[2,0,1],true)]
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n43_s0
  · exact n43_s1
  · exact n43_s2
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(1,0,1)]),(2,[]),(1,[(3,0,1),(2,2,3)]),(1,[(3,0,1)])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[[]],[1,3,5,7,8,11,12],[0,2,4,6,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [2,8,32,0x80,0x100,0x800,0x1000]
def n43_QM : List Nat := [1,4,16,64,0x200,0x400,0x2000,0x4000,0x8000]
def n43_C16 := toC16 n43_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n43_PM n43_QM n43_C16 [] := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_h : List Nat := [0,3,1,4,2,5]
def n43_d3 := [[FY,GS,HN,JS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l3 : LevelN true n43_T 3 n43_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n43_cfg (LevelN_nil true n43_T 2) rfl rfl (by decide +kernel)
def n43_x3 := toC16 n43_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len3 : 1 = n43_d3.length := by decide +kernel
def n43_d4 := [[ER,FY,HN,JS,LP],[FY,HN,JE,JS,LP],[BX,FY,HN,JS,LP],[DG,FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l4 : LevelN true n43_T 4 n43_d4 :=
  levelStep_fast (nl := 1) (nx := n43_x3) (hintWords 8 170 [0xb99040281]) n43_cfg n43_l3 n43_len3 rfl (by decide +kernel)
def n43_x4 := toC16 n43_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len4 : 4 = n43_d4.length := by decide +kernel
def n43_d5 := [[FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l5 : LevelN true n43_T 5 n43_d5 :=
  levelStep_fast (nl := 4) (nx := n43_x4) (hintWords 16 128 [0x3033333300001033330000109876]) n43_cfg n43_l4 n43_len4 rfl (by decide +kernel)
def n43_x5 := toC16 n43_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len5 : 1 = n43_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 6 :=
  lowSearch n43_B n43_l5 (by decide +kernel)
def n44_T : Nat := 0x2df02df02df02df0
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n44_B n40_B n40_L (by decide +kernel)
def n44_Z : List SliceD := [(0xaaaa,4,[2,1,3],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n44_s0
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[],[4,5,6,7,8,10,11,13],[0,1,2,3,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [16,32,64,0x80,0x100,0x400,0x800,0x2000]
def n44_QM : List Nat := [1,2,4,8,0x200,0x1000,0x4000,0x8000]
def n44_C16 := toC16 n44_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 3 3 255 8 8 256 0x101010101010101 0xffffffffffffffff n44_PM n44_QM n44_C16 [] := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_h : List Nat := [0,1,2]
def n44_d4 := [[FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4 : LevelN true n44_T 4 n44_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x24000]) n44_cfg (LevelN_nil true n44_T 3) rfl rfl (by decide +kernel)
def n44_x4 := toC16 n44_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len4 : 1 = n44_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 5 :=
  lowSearch n44_B n44_l4 (by decide +kernel)
def n45_T : Nat := 0x9ada9ada9ada9ada
def n45_R : List Nat := [0,1,2,3]
def n45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0xf0f0,4,[3,0,1],true) :=
  mkSlice (w := 4) n45_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s1 : SliceProp true n45_R n45_T (0xff,4,[1,0,2],false) :=
  mkSlice (w := 0) n45_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s2 : SliceProp true n45_R n45_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n45_B n42_B n42_L (by decide +kernel)
def n45_Z : List SliceD := [(0xf0f0,4,[3,0,1],true),(0xff,4,[1,0,2],false),(0xff00,4,[0,1,2],false)]
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by
  simp only [n45_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n45_s0
  · exact n45_s1
  · exact n45_s2
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(0,0,1),(2,2,3)]),(2,[]),(1,[(0,0,1)]),(1,[(3,0,1)])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[[]],[1,3,4,6,7,9,11,12,15],[0,2,5,8,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [2,8,16,64,0x80,0x200,0x800,0x1000,0x8000]
def n45_QM : List Nat := [1,4,32,0x100,0x400,0x2000,0x4000]
def n45_C16 := toC16 n45_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 6 6 127 9 7 128 0x102040810204081 0x7fffffffffffffff n45_PM n45_QM n45_C16 [] := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_h : List Nat := [0,1,3,2,4,5]
def n45_d3 := [[EI,FY,HN,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l3 : LevelN true n45_T 3 n45_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [2]) n45_cfg (LevelN_nil true n45_T 2) rfl rfl (by decide +kernel)
def n45_x3 := toC16 n45_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len3 : 1 = n45_d3.length := by decide +kernel
def n45_d4 := [[ER,FY,HN,JS,LP],[FY,HN,JE,JS,LP],[BX,FY,HN,JS,LP],[DG,FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l4 : LevelN true n45_T 4 n45_d4 :=
  levelStep_fast (nl := 1) (nx := n45_x3) (hintWords 8 170 [0x6286c40f1]) n45_cfg n45_l3 n45_len3 rfl (by decide +kernel)
def n45_x4 := toC16 n45_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len4 : 4 = n45_d4.length := by decide +kernel
def n45_d5 := [[FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l5 : LevelN true n45_T 5 n45_d5 :=
  levelStep_fast (nl := 4) (nx := n45_x4) (hintWords 16 128 [0x1000003000011111100030011119876]) n45_cfg n45_l4 n45_len4 rfl (by decide +kernel)
def n45_x5 := toC16 n45_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len5 : 1 = n45_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 6 :=
  lowSearch n45_B n45_l5 (by decide +kernel)
def n46_T : Nat := 0x999a999a999a999a
def n46_R : List Nat := [0,1,2,3]
def n46_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s0 : SliceProp true n46_R n46_T (0x3333,4,[2,3,0],false) :=
  mkSlice (w := 0) n46_B n25_B n25_L (by decide +kernel)
def n46_Z : List SliceD := [(0x3333,4,[2,3,0],false)]
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by
  simp only [n46_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n46_s0
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[],[1,3,4,7,8,11,12,15],[0,2,5,6,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [2,8,16,0x80,0x100,0x800,0x1000,0x8000]
def n46_QM : List Nat := [1,4,32,64,0x200,0x400,0x2000,0x4000]
def n46_C16 := toC16 n46_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n46_PM n46_QM n46_C16 [] := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_h : List Nat := [1,0,2,3]
def n46_d4 := [[FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l4 : LevelN true n46_T 4 n46_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x38055]) n46_cfg (LevelN_nil true n46_T 3) rfl rfl (by decide +kernel)
def n46_x4 := toC16 n46_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len4 : 1 = n46_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 5 :=
  lowSearch n46_B n46_l4 (by decide +kernel)
def n47_T : Nat := 0x3dc03dc03dc03dc
def n47_R : List Nat := [0,1,2,3]
def n47_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s0 : SliceProp true n47_R n47_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n47_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s1 : SliceProp true n47_R n47_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n47_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s2 : SliceProp true n47_R n47_T (0x3333,4,[3,0,2],false) :=
  mkSlice (w := 0) n47_B n19_B n19_L (by decide +kernel)
def n47_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[3,0,2],false)]
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by
  simp only [n47_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n47_s0
  · exact n47_s1
  · exact n47_s2
def n47_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(1,[(0,1,2)]),(1,[(0,1,2),(1,0,3)]),(1,[(3,1,2)])]
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[[]],[2,3,4,6,7,8,9],[0,1,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [4,8,16,64,0x80,0x100,0x200]
def n47_QM : List Nat := [1,2,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n47_C16 := toC16 n47_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n47_PM n47_QM n47_C16 [] := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_h : List Nat := [0,1,2,4,3,5]
def n47_d3 := [[FY,JS,LE,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l3 : LevelN true n47_T 3 n47_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n47_cfg (LevelN_nil true n47_T 2) rfl rfl (by decide +kernel)
def n47_x3 := toC16 n47_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len3 : 1 = n47_d3.length := by decide +kernel
def n47_d4 := [[FY,HN,JG,JS,LP],[FY,HN,JS,LP,MG],[AD,FY,HN,JS,LP],[BH,FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l4 : LevelN true n47_T 4 n47_d4 :=
  levelStep_fast (nl := 1) (nx := n47_x3) (hintWords 8 170 [0xa80411cd0]) n47_cfg n47_l3 n47_len3 rfl (by decide +kernel)
def n47_x4 := toC16 n47_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len4 : 4 = n47_d4.length := by decide +kernel
def n47_d5 := [[FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l5 : LevelN true n47_T 5 n47_d5 :=
  levelStep_fast (nl := 4) (nx := n47_x4) (hintWords 16 128 [0x98761111111111020000000020010000]) n47_cfg n47_l4 n47_len4 rfl (by decide +kernel)
def n47_x5 := toC16 n47_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len5 : 1 = n47_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 6 :=
  lowSearch n47_B n47_l5 (by decide +kernel)
def n48_T : Nat := 0x3abdc5403abdc54
def n48_R : List Nat := [0,1,2,3,4]
def n48_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,3,11),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0x550055,4,[1,2,4],false) :=
  mkSlice (w := 0) n48_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s1 : SliceProp true n48_R n48_T (0xaaaaaaaa,6,[1,2,4,3],false) :=
  mkSlice (w := 1) n48_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s2 : SliceProp true n48_R n48_T (0x33333333,6,[4,0,3,2],false) :=
  mkSlice (w := 0) n48_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s3 : SliceProp true n48_R n48_T (0xc0c0c0c,4,[4,3,0],true) :=
  mkSlice (w := 2) n48_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s4 : SliceProp true n48_R n48_T (0xf0f0f0f,5,[0,3,4,1],false) :=
  mkSlice (w := 0) n48_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s5 : SliceProp true n48_R n48_T (0xf0f0f0f0,6,[4,3,0,1],true) :=
  mkSlice (w := 4) n48_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s6 : SliceProp true n48_R n48_T (0xff00ff,5,[4,0,1,2],false) :=
  mkSlice (w := 0) n48_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s7 : SliceProp true n48_R n48_T (0xff00ff00,6,[0,1,2,4],false) :=
  mkSlice (w := 8) n48_B n47_B n47_L (by decide +kernel)
def n48_Z : List SliceD := [(0x550055,4,[1,2,4],false),(0xaaaaaaaa,6,[1,2,4,3],false),(0x33333333,6,[4,0,3,2],false),(0xc0c0c0c,4,[4,3,0],true),(0xf0f0f0f,5,[0,3,4,1],false),(0xf0f0f0f0,6,[4,3,0,1],true),(0xff00ff,5,[4,0,1,2],false),(0xff00ff00,6,[0,1,2,4],false)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n48_s0
  · exact n48_s1
  · exact n48_s2
  · exact n48_s3
  · exact n48_s4
  · exact n48_s5
  · exact n48_s6
  · exact n48_s7
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(0,[]),(6,[]),(1,[]),(7,[]),(3,[]),(2,[]),(5,[])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[],[2,4,6,10,11,12,14,15,16,17,19,21,23,24,25],[0,1,3,5,7,8,9,13,18,20,22,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [4,16,64,0x400,0x800,0x1000,0x4000,0x8000,0x10000,0x20000,0x80000,0x200000,0x800000,0x1000000,0x2000000]
def n48_QM : List Nat := [1,2,8,32,0x80,0x100,0x200,0x2000,0x40000,0x100000,0x400000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n48_C16 := toC16 n48_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 8 8 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n48_PM n48_QM n48_C16 [] := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_h : List Nat := [0,1,2,3,4,5,6,7]
def n48_d7 := [[FY,HN,JS,LP,ML]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l7 : LevelN true n48_T 7 n48_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x8a2e38420bae522c2ea1965425a058659]) n48_cfg (LevelN_nil true n48_T 6) rfl rfl (by decide +kernel)
def n48_x7 := toC16 n48_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len7 : 1 = n48_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 8 :=
  lowSearch n48_B n48_l7 (by decide +kernel)
def n49_T : Nat := 0x9bd09bd09bd09bd0
def n49_R : List Nat := [0,1,2,3]
def n49_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s0 : SliceProp true n49_R n49_T (0x5555,3,[2,3,1],false) :=
  mkSlice (w := 0) n49_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s1 : SliceProp true n49_R n49_T (0xaaaa,3,[1,3,2],false) :=
  mkSlice (w := 1) n49_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s2 : SliceProp true n49_R n49_T (0x3333,3,[3,2,0],false) :=
  mkSlice (w := 0) n49_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s3 : SliceProp true n49_R n49_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n49_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s4 : SliceProp true n49_R n49_T (0xf0f0,4,[3,0,1],true) :=
  mkSlice (w := 4) n49_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s5 : SliceProp true n49_R n49_T (0xff00,4,[2,1,0],true) :=
  mkSlice (w := 8) n49_B n4_B n4_L (by decide +kernel)
def n49_Z : List SliceD := [(0x5555,3,[2,3,1],false),(0xaaaa,3,[1,3,2],false),(0x3333,3,[3,2,0],false),(0xcccc,3,[0,2,3],false),(0xf0f0,4,[3,0,1],true),(0xff00,4,[2,1,0],true)]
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
def n49_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(4,[(0,0,2)]),(5,[(0,0,2)]),(4,[(2,0,1)]),(5,[(2,0,1)])]
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[[],[0,2]],[4,6,7,8,9,11,12,15],[0,1,2,3,5,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [16,64,0x80,0x100,0x200,0x800,0x1000,0x8000]
def n49_QM : List Nat := [1,2,4,8,32,0x400,0x2000,0x4000]
def n49_C16 := toC16 n49_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n49_PM n49_QM n49_C16 [] := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_h : List Nat := [0,3,1,4,5,2,6,8,7,9]
def n49_d3 := [[BX,GS,JS,LP],[BW,FY,HN,LP],[CO,FY,HN,HU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l3 : LevelN true n49_T 3 n49_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n49_cfg (LevelN_nil true n49_T 2) rfl rfl (by decide +kernel)
def n49_x3 := toC16 n49_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len3 : 3 = n49_d3.length := by decide +kernel
def n49_d4 := [[EI,FY,HN,JS,LP],[CR,ER,FY,JS,LP],[FP,HN,JE,JS,LP],[FY,HN,IO,JS,LP],[FY,GS,HN,JS,LP],[FY,GO,HN,JS,LP],[BX,DG,JS,LP],[BX,DR,HN,JS,LP],[BX,FY,HF,JS,LP],[CO,FY,HN,JS,LP],[CO,FY,HN,LP],[CL,FY,HF,JS,LP],[FY,GH,HN,JS,LP],[CR,FY,GV,JS,LP],[DD,FY,HN,JS,LP],[FH,FY,HN,JS,LP],[FH,FY,HN,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l4 : LevelN true n49_T 4 n49_d4 :=
  levelStep_fast (nl := 3) (nx := n49_x3) (hintWords 16 128 [0xf880645c66311a1d010e5a]) n49_cfg n49_l3 n49_len3 rfl (by decide +kernel)
def n49_x4 := toC16 n49_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len4 : 17 = n49_d4.length := by decide +kernel
def n49_d5 := [[ER,FY,HN,JS,LP],[FY,HN,JE,JS,LP],[BX,FY,HN,JS,LP],[FE,FY,HN,JS,LP],[CR,FY,HN,JS,LP],[FP,FY,HN,JS,LP],[CL,FY,HN,JS,LP],[FY,HN,JG,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l5 : LevelN true n49_T 5 n49_d5 :=
  levelStep_fast (nl := 17) (nx := n49_x4) (hintZip n49_h 169 (hintWords 16 128 [0x40a00a20a03050100045151a1a55a13111022083a00030a0aa004400205010001aa0a5000a040a0302000242a232a1a002a222050a5a00050a040a0302000,0x3433333415152020931a3515a1aa1144115511022]) (hintWords 64 85 [0x158abaa83295cb9e68e591245081f78d74c2dc6ca])) n49_cfg n49_l4 n49_len4 rfl (by decide +kernel)
def n49_x5 := toC16 n49_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len5 : 8 = n49_d5.length := by decide +kernel
def n49_d6 := [[FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l6 : LevelN true n49_T 6 n49_d6 :=
  levelStep_fast (nl := 8) (nx := n49_x5) (hintWords 32 102 [0x21491714b581097c14afb108da316a]) n49_cfg n49_l5 n49_len5 rfl (by decide +kernel)
def n49_x6 := toC16 n49_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len6 : 1 = n49_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 7 :=
  lowSearch n49_B n49_l6 (by decide +kernel)
def n50_T : Nat := 0x2cef20202cef202
def n50_R : List Nat := [0,1,2,3,4]
def n50_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,4,12),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s0 : SliceProp true n50_R n50_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n50_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s1 : SliceProp true n50_R n50_T (0xaaaaaaaa,7,[3,4,2,1],true) :=
  mkSlice (w := 1) n50_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s2 : SliceProp true n50_R n50_T (0x44444444,4,[2,4,3],false) :=
  mkSlice (w := 2) n50_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s3 : SliceProp true n50_R n50_T (0x50505050,4,[1,3,4],false) :=
  mkSlice (w := 4) n50_B n4_B n4_L (by decide +kernel)
def n50_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,7,[3,4,2,1],true),(0x44444444,4,[2,4,3],false),(0x50505050,4,[1,3,4],false)]
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by
  simp only [n50_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n50_s0
  · exact n50_s1
  · exact n50_s2
  · exact n50_s3
def n50_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[]),(1,[]),(1,[(0,2,3)]),(1,[(0,0,3)]),(1,[(3,0,3)]),(1,[(0,1,3)]),(1,[(3,1,3)]),(1,[(0,0,2)]),(1,[(3,0,2)]),(1,[(0,1,2)]),(1,[(3,1,2)]),(1,[(0,0,1)]),(1,[(1,0,1)]),(1,[(2,0,1)]),(1,[(3,0,1)])]
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[],[1,9,12,13,14,15,17,18,19,22,23,25],[0,2,3,4,5,6,7,8,10,11,16,20,21,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [2,0x200,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x400000,0x800000,0x2000000]
def n50_QM : List Nat := [1,4,8,16,32,64,0x80,0x100,0x400,0x800,0x10000,0x100000,0x200000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n50_C16 := toC16 n50_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 17 17 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n50_PM n50_QM n50_C16 [] := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_h : List Nat := [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15,16]
def n50_d7 := [[FY,HN,JS,LP,ML]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l7 : LevelN true n50_T 7 n50_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 102 [0x83dcd1304b128490a0270982508824180601806010c031002300c20]) n50_cfg (LevelN_nil true n50_T 6) rfl rfl (by decide +kernel)
def n50_x7 := toC16 n50_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len7 : 1 = n50_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 8 :=
  lowSearch n50_B n50_l7 (by decide +kernel)
def n51_T : Nat := 0x3e3e3e3e3e3e3e3e
def n51_R : List Nat := [0,1,2]
def n51_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
def n51_Z : List SliceD := []
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by simp [n51_Z]
def n51_C : List (Nat × List (Nat × Nat × Nat)) := []
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [2,4,8,16,32]
def n51_QM : List Nat := [1,64,0x80]
def n51_C16 := toC16 n51_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 0 0 7 5 3 8 0x1249 0x7fff n51_PM n51_QM n51_C16 [] := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_h : List Nat := []
def n51_d1 := [[HN,KB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l1 : LevelN true n51_T 1 n51_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n51_cfg (LevelN_nil true n51_T 0) rfl rfl (by decide +kernel)
def n51_x1 := toC16 n51_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len1 : 1 = n51_d1.length := by decide +kernel
def n51_d2 := [[HN,JE,JS],[AP,HN,JS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l2 : LevelN true n51_T 2 n51_d2 :=
  levelStep_fast (nl := 1) (nx := n51_x1) (hintWords 2 512 [1]) n51_cfg n51_l1 n51_len1 rfl (by decide +kernel)
def n51_x2 := toC16 n51_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len2 : 2 = n51_d2.length := by decide +kernel
def n51_d3 := [[FY,HN,JS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l3 : LevelN true n51_T 3 n51_d3 :=
  levelStep_fast (nl := 2) (nx := n51_x2) (hintWords 4 256 [0x6c]) n51_cfg n51_l2 n51_len2 rfl (by decide +kernel)
def n51_x3 := toC16 n51_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len3 : 1 = n51_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 4 :=
  lowSearch n51_B n51_l3 (by decide +kernel)
def n52_T : Nat := 0x9898989898989898
def n52_R : List Nat := [0,1,2]
def n52_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
def n52_Z : List SliceD := []
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by simp [n52_Z]
def n52_C : List (Nat × List (Nat × Nat × Nat)) := []
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [8,16,0x80]
def n52_QM : List Nat := [1,2,4,32,64]
def n52_C16 := toC16 n52_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 0 0 31 3 5 32 0x421 0x7fff n52_PM n52_QM n52_C16 [] := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_h : List Nat := []
def n52_d1 := [[CP,FY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l1 : LevelN true n52_T 1 n52_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n52_cfg (LevelN_nil true n52_T 0) rfl rfl (by decide +kernel)
def n52_x1 := toC16 n52_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len1 : 1 = n52_d1.length := by decide +kernel
def n52_d2 := [[FY,HN,KY],[CL,FY,HN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l2 : LevelN true n52_T 2 n52_d2 :=
  levelStep_fast (nl := 1) (nx := n52_x1) (hintWords 2 512 [0]) n52_cfg n52_l1 n52_len1 rfl (by decide +kernel)
def n52_x2 := toC16 n52_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len2 : 2 = n52_d2.length := by decide +kernel
def n52_d3 := [[FY,HN,JS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l3 : LevelN true n52_T 3 n52_d3 :=
  levelStep_fast (nl := 2) (nx := n52_x2) (hintWords 4 256 [0x6c]) n52_cfg n52_l2 n52_len2 rfl (by decide +kernel)
def n52_x3 := toC16 n52_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len3 : 1 = n52_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_L : LowN true n52_R n52_T 4 :=
  lowSearch n52_B n52_l3 (by decide +kernel)
def n53_T : Nat := 0x3ec03ec03ec03ec
def n53_R : List Nat := [0,1,2,3]
def n53_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s0 : SliceProp true n53_R n53_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n53_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s1 : SliceProp true n53_R n53_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n53_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s2 : SliceProp true n53_R n53_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n53_B n4_B n4_L (by decide +kernel)
def n53_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false)]
theorem n53_Z_ok : ∀ s ∈ n53_Z, SliceProp true n53_R n53_T s := by
  simp only [n53_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n53_s0
  · exact n53_s1
  · exact n53_s2
def n53_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,1,2)]),(0,[(0,1,2),(1,0,3)]),(0,[(3,1,2)])]
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t :=
  mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [4,8,32,64,0x80,0x100,0x200]
def n53_QM : List Nat := [1,2,16,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n53_C16 := toC16 n53_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n53_PM n53_QM n53_C16 [] := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_h : List Nat := [0,2,1,4,3,5]
def n53_d3 := [[FY,JS,LE,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l3 : LevelN true n53_T 3 n53_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n53_cfg (LevelN_nil true n53_T 2) rfl rfl (by decide +kernel)
def n53_x3 := toC16 n53_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len3 : 1 = n53_d3.length := by decide +kernel
def n53_d4 := [[FY,HN,JG,JS,LP],[FY,HN,JS,LP,MG],[AD,FY,HN,JS,LP],[BH,FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l4 : LevelN true n53_T 4 n53_d4 :=
  levelStep_fast (nl := 1) (nx := n53_x3) (hintWords 8 170 [0xa09042cc1]) n53_cfg n53_l3 n53_len3 rfl (by decide +kernel)
def n53_x4 := toC16 n53_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len4 : 4 = n53_d4.length := by decide +kernel
def n53_d5 := [[FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l5 : LevelN true n53_T 5 n53_d5 :=
  levelStep_fast (nl := 4) (nx := n53_x4) (hintWords 16 128 [0x98762222222222000100100000000100]) n53_cfg n53_l4 n53_len4 rfl (by decide +kernel)
def n53_x5 := toC16 n53_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len5 : 1 = n53_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_L : LowN true n53_R n53_T 6 :=
  lowSearch n53_B n53_l5 (by decide +kernel)
def n54_T : Nat := 0x9e9e9e9e9e9e9e9e
def n54_R : List Nat := [0,1,2]
def n54_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
def n54_Z : List SliceD := []
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by simp [n54_Z]
def n54_C : List (Nat × List (Nat × Nat × Nat)) := []
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[[],[0]],[1,2,3,4,7],[0,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [2,4,8,16,0x80]
def n54_QM : List Nat := [1,32,64]
def n54_C16 := toC16 n54_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 0 0 7 5 3 8 0x1249 0x7fff n54_PM n54_QM n54_C16 [] := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_h : List Nat := []
def n54_d1 := [[EI,JE],[CL,GG],[EG,JS],[EF,KQ],[CY,FY],[DC,FI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l1 : LevelN true n54_T 1 n54_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n54_cfg (LevelN_nil true n54_T 0) rfl rfl (by decide +kernel)
def n54_x1 := toC16 n54_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len1 : 6 = n54_d1.length := by decide +kernel
def n54_d2 := [[FY,HN,JS],[FY,HN,KQ],[EI,FY,HN],[ER,JE,JS],[FY,HT,JS],[FI,HN,JS],[AP,DM,HN],[BX,EI,HN],[EQ,JE,JS],[ER,JE,KQ],[EI,ER,JE],[EI,JE,JS],[EI,FY,JE],[EI,JE],[EF,FY,JS],[EF,ER,JS],[EF,JE,JS],[EW,JE,JS],[CL,DM,JE],[BF,CL,FY],[FE,HN,KB],[AJ,DM,HN],[BX,DJ,JS],[FE,HT,JS],[DC,FY,HN],[DC,FY,JS],[FY,HT,KY],[FM,HN,KY],[AP,DM,HT],[CL,FY,GG],[CL,GG,HN],[CL,GG,JS],[CL,GG],[AP,DM,HC],[AP,DY,HN],[CL,DC,FY],[CL,FA,FY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l2 : LevelN true n54_T 2 n54_d2 :=
  levelStep_fast (nl := 6) (nx := n54_x1) (hintWords 16 128 [0x1b7ba7727aa117003030207700]) n54_cfg n54_l1 n54_len1 rfl (by decide +kernel)
def n54_x2 := toC16 n54_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len2 : 37 = n54_d2.length := by decide +kernel
def n54_d3 := [[ER,FY,HN,JS],[FY,HN,JE,JS],[BX,FY,HN,JS],[FE,FY,HN,JS],[FY,HN,JS,KY],[AP,FY,HN,JS],[CL,FY,HN,JS],[BX,ER,HN,JS],[EQ,FY,HN,JS],[ER,FY,HN,KQ],[FY,HN,JS,KQ],[FY,HN,KQ],[AN,FY,HN,JS],[EI,ER,FY,HN],[EI,FY,HN,JS],[EI,FY,HN],[ER,FY,JE,JS],[ER,JE,JS],[BX,FY,JE,JS],[FE,HN,JE,JS],[CL,FY,JE,JS],[FY,HN,IO,JS],[FY,HN,JS,LL],[BF,FY,HN,JS],[BS,FY,HN,JS],[BU,FY,HN,JS],[FY,HN,JS,KB],[AJ,FY,HN,JS],[FY,GO,HN,JS],[BX,DG,FY,JS],[BX,FE,HN,JS],[BX,DM,HN,JS],[AP,FE,HN,JS],[FY,HN,IS,JS],[CG,FY,HN,JS],[CL,FY,GV,HN],[FE,FY,HN,KY],[FE,HN,JS,KY],[AP,FY,HN,KY],[CL,FY,JS,LH],[FY,HN,KY,LH],[CL,FY,HN,KY],[FM,FY,HN,JS],[CP,FY,HN,JS],[AP,FY,HT,JS],[FY,GG,HN,JS],[FY,HT,JS],[AP,FY,HC,JS],[FI,FY,HN,JS],[FI,HN,JS],[AP,DM,FY,HN],[AP,DM,HN,JS],[AP,DM,HN],[FY,GR,HN,JS],[EW,FY,HN,JS],[CL,DM,FY,HN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3 : LevelN true n54_T 3 n54_d3 :=
  levelStep_fast (nl := 37) (nx := n54_x2) (hintWords 128 73 [0x4036ac0060069f3d5601daa0c5c0152c5028e2a1029426e02292648211100018d1628488203c60e581c6b1182c52c0e040aa0a24108041c1805619504060c101,0x4924905248820884ac5847242288fa1bd42122c48668b9d38695173605d01]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_x3 := toC16 n54_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len3 : 56 = n54_d3.length := by decide +kernel
def n54_d4 := [[ER,FY,HN,JS],[FY,HN,JE,JS],[BX,FY,HN,JS],[FE,FY,HN,JS],[FY,HN,JS,KY],[AP,FY,HN,JS],[CL,FY,HN,JS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4 : LevelN true n54_T 4 n54_d4 :=
  levelStep_fast (nl := 56) (nx := n54_x3) (hintWords 128 73 [0x532d894a8befafa64a92da04a90f137d6ed19b2202a03e7aa9d241ea1b3464092001cc172c54a4b240a61394ea512232083f0e464101e3868c162848874fc107,0x6cd7a93a36ea6b94768de276c61a9968cd9264011369d0bcdaecab060340982ab]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_x4 := toC16 n54_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len4 : 7 = n54_d4.length := by decide +kernel
def n54_d5 := [[FY,HN,JS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5 : LevelN true n54_T 5 n54_d5 :=
  levelStep_fast (nl := 7) (nx := n54_x4) (hintWords 16 128 [0x6cbad5439210]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_x5 := toC16 n54_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len5 : 1 = n54_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 6 :=
  lowSearch n54_B n54_l5 (by decide +kernel)
def n55_T : Nat := 0x19ee19ee19ee19ee
def n55_R : List Nat := [0,1,2,3]
def n55_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_B : baseOK n55_T n55_R n55_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s0 : SliceProp true n55_R n55_T (0xf0f,6,[0,1,3],false) :=
  mkSlice (w := 0) n55_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s1 : SliceProp true n55_R n55_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n55_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s2 : SliceProp true n55_R n55_T (0xff00,4,[2,0,1],true) :=
  mkSlice (w := 8) n55_B n16_B n16_L (by decide +kernel)
def n55_Z : List SliceD := [(0xf0f,6,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[2,0,1],true)]
theorem n55_Z_ok : ∀ s ∈ n55_Z, SliceProp true n55_R n55_T s := by
  simp only [n55_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n55_s0
  · exact n55_s1
  · exact n55_s2
def n55_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[]),(2,[]),(0,[(0,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n55_t : Tabs := (n55_C.map (mkCut true n55_Z),[],[],[1,2,3,5,6,7,8,11,12],[0,4,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_tp : TabsP true n55_R n55_T n55_t :=
  mkTabsP (cutsGood n55_Z_ok (by decide +kernel)) (by decide +kernel)
def n55_PM : List Nat := [2,4,8,32,64,0x80,0x100,0x800,0x1000]
def n55_QM : List Nat := [1,16,0x200,0x400,0x2000,0x4000,0x8000]
def n55_C16 := toC16 n55_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_cfg : DagCfg true n55_R n55_T n55_E n55_t 11 11 127 9 7 128 0x102040810204081 0x7fffffffffffffff n55_PM n55_QM n55_C16 [] := mkDagCfg n55_B n55_tp (by decide +kernel)
def n55_h : List Nat := [5,0,6,1,2,3,4,7,8,9,10]
def n55_d6 := [[FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l6 : LevelN true n55_T 6 n55_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x506055a66955005586675500554321]) n55_cfg (LevelN_nil true n55_T 5) rfl rfl (by decide +kernel)
def n55_x6 := toC16 n55_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len6 : 1 = n55_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_L : LowN true n55_R n55_T 7 :=
  lowSearch n55_B n55_l6 (by decide +kernel)
def n56_T : Nat := 0xaf40af40af40af4
def n56_R : List Nat := [0,1,2,3]
def n56_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_B : baseOK n56_T n56_R n56_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s0 : SliceProp true n56_R n56_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n56_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s1 : SliceProp true n56_R n56_T (0xcccc,4,[3,2,0],true) :=
  mkSlice (w := 2) n56_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s2 : SliceProp true n56_R n56_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n56_B n52_B n52_L (by decide +kernel)
def n56_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,4,[3,2,0],true),(0xf0f,4,[0,3,1],false)]
theorem n56_Z_ok : ∀ s ∈ n56_Z, SliceProp true n56_R n56_T s := by
  simp only [n56_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n56_s0
  · exact n56_s1
  · exact n56_s2
def n56_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(0,[(0,0,2)]),(0,[(3,0,2),(1,1,3)]),(0,[(3,0,2)])]
def n56_t : Tabs := (n56_C.map (mkCut true n56_Z),[],[[]],[2,4,5,6,7,9,11],[0,1,3,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_tp : TabsP true n56_R n56_T n56_t :=
  mkTabsP (cutsGood n56_Z_ok (by decide +kernel)) (by decide +kernel)
def n56_PM : List Nat := [4,16,32,64,0x80,0x200,0x800]
def n56_QM : List Nat := [1,2,8,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n56_C16 := toC16 n56_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_cfg : DagCfg true n56_R n56_T n56_E n56_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n56_PM n56_QM n56_C16 [] := mkDagCfg n56_B n56_tp (by decide +kernel)
def n56_h : List Nat := [0,1,2,4,3,5]
def n56_d3 := [[FY,HN,KL,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l3 : LevelN true n56_T 3 n56_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n56_cfg (LevelN_nil true n56_T 2) rfl rfl (by decide +kernel)
def n56_x3 := toC16 n56_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len3 : 1 = n56_d3.length := by decide +kernel
def n56_d4 := [[FP,FY,HN,JS,LP],[FY,HN,JS,LP,LV],[V,FY,HN,JS,LP],[DR,FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l4 : LevelN true n56_T 4 n56_d4 :=
  levelStep_fast (nl := 1) (nx := n56_x3) (hintWords 8 170 [0xa314514ca]) n56_cfg n56_l3 n56_len3 rfl (by decide +kernel)
def n56_x4 := toC16 n56_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len4 : 4 = n56_d4.length := by decide +kernel
def n56_d5 := [[FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l5 : LevelN true n56_T 5 n56_d5 :=
  levelStep_fast (nl := 4) (nx := n56_x4) (hintWords 16 128 [0x1112110000009876000000111211]) n56_cfg n56_l4 n56_len4 rfl (by decide +kernel)
def n56_x5 := toC16 n56_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len5 : 1 = n56_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_L : LowN true n56_R n56_T 6 :=
  lowSearch n56_B n56_l5 (by decide +kernel)
def n57_T : Nat := 0x8e8e8e8e8e8e8e8e
def n57_R : List Nat := [0,1,2]
def n57_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_B : baseOK n57_T n57_R n57_E = true := by decide +kernel
def n57_Z : List SliceD := []
theorem n57_Z_ok : ∀ s ∈ n57_Z, SliceProp true n57_R n57_T s := by simp [n57_Z]
def n57_C : List (Nat × List (Nat × Nat × Nat)) := []
def n57_t : Tabs := (n57_C.map (mkCut true n57_Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_tp : TabsP true n57_R n57_T n57_t :=
  mkTabsP (cutsGood n57_Z_ok (by decide +kernel)) (by decide +kernel)
def n57_PM : List Nat := [2,4,8,0x80]
def n57_QM : List Nat := [1,16,32,64]
def n57_C16 := toC16 n57_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_cfg : DagCfg true n57_R n57_T n57_E n57_t 0 0 15 4 4 16 0x1111 0xffff n57_PM n57_QM n57_C16 [] := mkDagCfg n57_B n57_tp (by decide +kernel)
def n57_h : List Nat := []
def n57_d3 := [[FY,HN,JS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l3 : LevelN true n57_T 3 n57_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n57_cfg (LevelN_nil true n57_T 2) rfl rfl (by decide +kernel)
def n57_x3 := toC16 n57_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len3 : 1 = n57_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_L : LowN true n57_R n57_T 4 :=
  lowSearch n57_B n57_l3 (by decide +kernel)
def n58_T : Nat := 0x2cfa2cfa2cfa2cfa
def n58_R : List Nat := [0,1,2,3]
def n58_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_B : baseOK n58_T n58_R n58_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s0 : SliceProp true n58_R n58_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n58_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s1 : SliceProp true n58_R n58_T (0xaaaa,4,[3,1,2],true) :=
  mkSlice (w := 1) n58_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s2 : SliceProp true n58_R n58_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n58_B n57_B n57_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s3 : SliceProp true n58_R n58_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n58_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s4 : SliceProp true n58_R n58_T (0xf0f,3,[1,0,3],false) :=
  mkSlice (w := 0) n58_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s5 : SliceProp true n58_R n58_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n58_B n4_B n4_L (by decide +kernel)
def n58_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[3,1,2],true),(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f,3,[1,0,3],false),(0xff00,4,[0,1,2],false)]
theorem n58_Z_ok : ∀ s ∈ n58_Z, SliceProp true n58_R n58_T s := by
  simp only [n58_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n58_s0
  · exact n58_s1
  · exact n58_s2
  · exact n58_s3
  · exact n58_s4
  · exact n58_s5
def n58_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(4,[]),(0,[]),(3,[]),(5,[]),(1,[]),(0,[(0,0,2)]),(1,[(0,0,1)]),(0,[(3,0,2)]),(1,[(2,0,1)]),(1,[(0,0,2)]),(5,[(3,0,2)]),(1,[(2,0,2)]),(3,[(2,0,2)]),(0,[(1,0,1)]),(3,[(2,0,1)]),(3,[(1,0,1)]),(5,[(1,0,1)]),(3,[(2,0,2),(1,1,3)]),(3,[(1,0,2)]),(1,[(2,0,2),(0,0,1)]),(0,[(2,0,1)]),(5,[(1,0,1),(0,2,3)]),(5,[(2,0,1)]),(5,[(0,0,2)]),(0,[(3,0,2),(1,1,3)]),(1,[(2,0,1),(0,0,2)]),(5,[(3,0,2),(1,1,3)]),(0,[(1,0,1),(0,2,3)])]
def n58_t : Tabs := (n58_C.map (mkCut true n58_Z),[],[[]],[1,3,4,5,6,7,10,11,13],[0,2,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_tp : TabsP true n58_R n58_T n58_t :=
  mkTabsP (cutsGood n58_Z_ok (by decide +kernel)) (by decide +kernel)
def n58_PM : List Nat := [2,8,16,32,64,0x80,0x400,0x800,0x2000]
def n58_QM : List Nat := [1,4,0x100,0x200,0x1000,0x4000,0x8000]
def n58_C16 := toC16 n58_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_cfg : DagCfg true n58_R n58_T n58_E n58_t 29 29 127 9 7 128 0x102040810204081 0x7fffffffffffffff n58_PM n58_QM n58_C16 [] := mkDagCfg n58_B n58_tp (by decide +kernel)
def n58_h : List Nat := [0,3,1,2,4,5,6,8,7,11,9,13,12,24,19,15,17,18,23,16,14,21,27,10,28,20,25,26,22]
def n58_d2 := [[IB,JS,JU],[IB,JU],[FF,GZ,HF],[BZ,JZ,LG],[CK,LG,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l2 : LevelN true n58_T 2 n58_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 102 [18]) n58_cfg (LevelN_nil true n58_T 1) rfl rfl (by decide +kernel)
def n58_x2 := toC16 n58_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_len2 : 5 = n58_d2.length := by decide +kernel
def n58_d3_0 := [[EL,FY,JS,LP],[EI,FY,KF,LP],[EO,FY,JS,LA],[HN,IO,JU,LP],[HN,IP,JS,LP],[HN,IP,JU,LP],[BT,FY,HF,JS],[FY,HF,JS,JZ],[CJ,HN,JS,LP],[FY,ID,JS,LP],[FY,HZ,LG,LP],[BH,HN,IH,KY],[FY,IH,JS,KD],[BX,JS,KD,LV],[CR,FY,JS,KG],[EB,HF,JS,KY],[EB,HF,IZ,JS],[DY,HF,JS,LP],[CR,DY,JS,LP],[FY,GP,HF,JS],[DP,IG,JS,LP],[DP,EY,JS,LP],[FP,HF,JG,KY],[DC,FY,KY,LP],[FY,HD,HF,JS],[BZ,HF,JS,KS],[AS,BH,FY,HN],[FY,HK,JS,KS],[CR,FY,KF,KJ],[CR,FY,GZ,KJ],[CT,FY,JS,KJ],[AP,IB,JS,LP],[AP,IC,JS,LP],[CR,FY,HS,JS],[IE,JS,JU,LP],[IE,JU,LP],[V,IB,JS],[BZ,IB,JS,LP],[FY,IB,JS,MG],[BH,FY,IB,JS],[BZ,IC,JS,LP],[FY,IC,JG,LP],[BH,FY,IC,LP],[EK,FY,JG,LP],[BH,EK,FY,LP],[FY,IF,JS,LP],[EM,FY,JS,LP],[FY,HN,JU,LA],[FY,HN,KD,KL],[CR,FY,JG,KL],[BH,FH,FY,HF],[CG,JS,LA,LP],[CG,JS,KF,LP],[DB,FY,JS,LP],[DD,FY,JS,LA],[FY,HA,JS,LP],[BZ,JS,LA,LP],[FF,HN,JS,LA],[FY,HU,JS,KD],[CL,FY,KD,MG],[GK,HN,JS,KD],[CR,IZ,JG,JS],[HN,IN,JS,LP],[BZ,JS,KF,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l3_0 : LevelN true n58_T 3 n58_d3_0 :=
  levelStep_fast (nl := 5) (nx := n58_x2) (hintWords 32 102 [0x24b3bdd39c6f39eef27c94bdb9779a6acf2c5e54]) n58_cfg n58_l2 n58_len2 rfl (by decide +kernel)
def n58_d3_1 := [[CK,HN,JS,LP],[CR,FY,JG,LG],[CO,FY,KF,LP],[BH,FY,GZ,HF],[CR,GK,HF,JS],[CR,FF,HF,JS],[BE,BZ,JS,LP],[BT,HF,IZ,JS],[HF,IN,JS,LP],[FY,HY,LG,LP],[BZ,KC,LG,LP],[BZ,HF,JS,JZ],[BZ,HY,LG,LP],[BZ,JG,LG,LP],[BH,BZ,LG,LP],[CK,HF,JS,LP],[FF,HF,JG,JS],[BH,CE,JS,LP],[CE,HF,JS,LP],[CE,JS,LP],[HF,IV,JS,LP],[FF,HN,KF,LP],[FF,GZ,HN,LP],[EH,FY,KF,LP],[CF,JS,KF,LP],[CR,FF,KF,LP],[CR,IT,JG,LP],[BH,CR,IT,LP],[CR,FF,GZ,LP],[CR,GK,JG,JS],[BR,GM,HN,JS],[BR,FD,HN,JS],[BR,GK,HN,JS],[BR,FF,HN,JS],[FL,HN,JS,LP],[EZ,FF,JS,LP],[CD,FF,JS,LP],[FK,HN,JS,LP],[GC,HN,JS,LP],[BH,GK,IB,JS],[FY,HB,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l3_1 : LevelN true n58_T 3 n58_d3_1 :=
  levelStep_fast (nl := 5) (nx := n58_x2) (hintWords 64 85 [0x6dc49c49f5127d26e136136081651f51f]) n58_cfg n58_l2 n58_len2 rfl (by decide +kernel)
def n58_d3 : List (List Nat) := (n58_d3_0 ++ n58_d3_1)
theorem n58_l3 : LevelN true n58_T 3 n58_d3 := (LevelN_append n58_l3_0 n58_l3_1)
def n58_x3 := toC16 n58_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_len3 : 105 = n58_d3.length := by decide +kernel
def n58_d4_0 := [[BH,GK,HN,JS,LP],[BH,FF,HN,JS,LP],[CR,FY,JS,KQ,LP],[FY,HN,JG,KQ,LP],[BH,FY,HN,KQ,LP],[FY,HN,JS,KO,LP],[AM,FY,HN,JS,LP],[FB,FY,HN,JS,LP],[CR,EI,FY,JS,LP],[BH,EI,FY,HN,LP],[CR,EO,FY,JS,LP],[FY,HN,JS,KN,LP],[EO,FY,JS,LH,LP],[EO,FY,HN,JG,JS],[AD,EO,FY,HN,JS],[ER,FY,JS,LA,LP],[ER,FY,JS,KF,LP],[FY,HN,JS,KP,LP],[EP,FY,HN,JS,LP],[EV,FY,HN,JS,LP],[FC,FY,HN,JS,LP],[AP,HF,JE,JS,LP],[AP,HN,IW,JS,LP],[HN,JE,JS,JU,LP],[HN,JE,JU,LP],[V,HN,IO,JS,LP],[FY,HF,IO,JS,LP],[BF,FY,HF,JS,LP],[FY,HF,IW,JS,LP],[BT,FY,HN,JS,LP],[FY,HN,IO,LP,MG],[BD,FY,HN,JS,LP],[FY,HN,JS,JY,LP],[BF,FY,HN,LP,MG],[AD,BF,FY,HN,LP],[FY,HN,JS,LK,LP],[FY,HN,IW,JG,JS],[AD,FY,HN,IW,JS],[BG,FY,HN,JS,LP],[FY,HN,JB,JS,LP],[FY,HN,IY,JS,LP],[FY,HN,IQ,JS,LP],[FY,HF,JS,KB,LP],[FY,HN,JG,KB,LP],[BH,FY,HN,KB,LP],[FY,HN,JS,JZ,LP],[BC,FY,HN,JS,LP],[HN,HZ,JS,LP,LV],[FY,HF,HZ,JS,LP],[CH,FY,HN,JS,LP],[BH,FY,HN,HZ,LP],[HN,IH,JS,KY,LP],[FY,HF,IH,JS,LP],[AX,FY,IH,JS,LP],[FY,HN,JS,LJ,LP],[FY,HN,IH,JS,MG],[BH,FY,HN,IH,JS],[AX,BX,JS,KY,LP],[BX,HF,JS,KY,LP],[BX,HN,JG,KY,LP],[BH,BX,HN,KY,LP],[AX,BX,JS,LP,LV],[BJ,BX,HN,JS,LP],[BX,FY,JS,KD,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l4_0 : LevelN true n58_T 4 n58_d4_0 :=
  levelStep_fast (nl := 105) (nx := n58_x3) (hintWords 64 85 [0x260254d300b9030a43020410000c50ca0c00c50c30800d68cc0420c01958c70208524528924524a14a03d100b0410dd79f00201f00300009e74034b0cb1002c2,0xaa902502a5e8497141a010c20c2001540a431801d7a174030832e7]) n58_cfg n58_l3 n58_len3 rfl (by decide +kernel)
def n58_d4_1 := [[BX,FY,JS,LG,LP],[FY,HN,JS,KA,LP],[FY,HN,IJ,JS,LP],[CA,FY,HN,JS,LP],[CI,FY,HN,JS,LP],[CR,FY,JS,KI,LP],[FY,HN,JS,KG,LP],[AT,FY,HN,JS,LP],[DK,FY,HN,JS,LP],[CR,FY,GO,JS,LP],[CR,FY,GS,JS,LP],[FY,HN,JS,KZ,LP],[FY,HN,JS,KH,LP],[FY,GU,HN,JS,LP],[DI,FY,HN,JS,LP],[DL,FY,HN,JS,LP],[EB,HN,JS,KY,LP],[EB,FY,HF,HN,JS],[EB,FY,HF,JS,LP],[EB,FY,HF,JS],[Z,EB,FY,HN,JS],[CR,EB,FY,JS,LP],[DY,HN,JS,LP],[AX,FE,HN,KY,LP],[FE,HF,JS,KY,LP],[CR,FE,JS,KY,LP],[BH,FE,HN,KY,LP],[EC,HN,JS,LP],[BJ,FE,HN,JS,LP],[DZ,FY,HN,JS,LP],[FY,GD,HN,JS,LP],[FY,HN,IU,JS,LP],[CR,FE,FY,HF,JS],[FY,HF,IU,JS,LP],[FE,HF,IZ,JS,LP],[ED,FY,HN,JS,LP],[FG,FY,HN,JS,LP],[FY,GP,HN,JS,LP],[FE,FY,HN,KF,LP],[CR,FY,GP,JS,LP],[CR,FE,GT,JS,LP],[CR,FE,FY,KF,LP],[CR,FE,FY,GZ,LP],[EE,FY,HN,JS,LP],[FE,FY,HK,JS,LP],[CT,FE,FY,JS,LP],[FY,GJ,HN,JS,LP],[DP,HN,JS,LP],[FP,HF,JS,KY,LP],[CR,FP,JS,KY,LP],[FP,HN,JG,KY,LP],[BH,FP,HN,KY,LP],[CZ,FY,HN,JS,LP],[FY,GV,KY,LH,LP],[AX,CL,FY,KY,LP],[FY,HE,HN,JS,LP],[CQ,FY,HN,JS,LP],[CR,FY,HF,JS,KY],[FY,HF,HN,JS,KS],[BZ,HF,JS,KY,LP],[CQ,FY,HF,JS,LP],[FY,HF,JG,KY,LP],[BH,FY,HF,KY,LP],[FY,HF,JS,KS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l4_1 : LevelN true n58_T 4 n58_d4_1 :=
  levelStep_fast (nl := 105) (nx := n58_x3) (hintWords 64 85 [0xb082cb10c02c20c36433f00f00ed443180183c0000104b618602bd8b2e06fb88186186b061ad0c319819818305806c6020410c30024c20ebac32c10400059a7,0x114184cc7103017d870c31750c7000041d3438110b0b32cb1332cb2cb]) n58_cfg n58_l3 n58_len3 rfl (by decide +kernel)
def n58_d4_2 := [[FY,HF,JS,KS],[FY,HN,JL,KY,LP],[BK,FY,HN,KY,LP],[FY,HN,JS,KW,LP],[FY,HN,JV,KY,LP],[FY,HN,JI,KY,LP],[FY,HN,JS,KU,LP],[Z,FY,HN,JS,KS],[FY,HD,HN,JS,LP],[CR,FY,HD,JS,LP],[CR,FY,JG,KY,LP],[BH,CR,FY,KY,LP],[CR,FY,JS,KS,LP],[AS,FY,HN,JS,LP],[BH,FY,HN,JG,KY],[AS,FY,HN,JG,LP],[FY,HK,JS,KY,LP],[CT,FY,JS,KY,LP],[FY,HN,JS,KS,MG],[FY,HR,JS,KY,LP],[FY,HG,JS,KY,LP],[FY,HN,JS,KT,LP],[BH,FY,HN,JS,KS],[BH,FF,HN,KY,LP],[FY,HF,JS,KJ,LP],[FY,HN,JS,KJ,MD],[CR,FY,HN,JS,KJ],[CR,FY,JS,KJ,LP],[CR,FY,JS,KJ],[FY,HN,JS,KJ,MG],[BH,FY,HN,JS,KJ],[AP,IE,JS,LP],[AP,GH,HN,JS,LP],[AP,DM,HF,JS,LP],[AP,CR,DM,JS,LP],[AP,DR,HF,JS,LP],[AP,CR,DR,JS,LP],[FY,HN,HS,JS,LP],[AP,CR,FY,HF,JS],[FY,HF,HS,JS,LP],[AP,HF,IZ,JS,LP],[FY,HN,JS,KK,LP],[AR,FY,HN,JS,LP],[DA,FY,HN,JS,LP],[AP,FY,HN,KF,LP],[AP,FY,GZ,HN,LP],[CR,DA,FY,JS,LP],[AP,CR,FY,KF,LP],[AP,CR,FY,GZ,LP],[AP,FY,HK,JS,LP],[AP,CT,FY,JS,LP],[AP,FY,HR,JS,LP],[AP,FY,HG,JS,LP],[AD,AP,BH,FY,HN],[V,IE,JS,LP],[FY,IB,JS,LP],[FY,IE,JS,LP,MG],[BH,FY,IE,JS,LP],[EJ,FY,JS,LP],[FA,FY,JS,LP,MG],[BH,FA,FY,JS,LP],[EX,FY,GH,JS,LP],[CC,FY,GH,JS,LP],[FY,GH,HF,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l4_2 : LevelN true n58_T 4 n58_d4_2 :=
  levelStep_fast (nl := 105) (nx := n58_x3) (hintWords 128 73 [0x3060c0be001803e7c0000608603181e2d7bd5c3c58b1ef071b02380bb102000074e40001020c020205c0470dc0b76e043841010d106ad41810e10003060db07,0x1801634487001c4832a14e80000220c1c141a68638dc4860c1c13670d9c781e1071a3609b1a4c70e1d01f8e1c35bbb0825d0f720c180103c28f]) n58_cfg n58_l3 n58_len3 rfl (by decide +kernel)
def n58_d4_3 := [[CR,FY,GH,JS,LP],[DM,HN,JS,JU,LP],[DM,HN,JU,LP],[FY,HN,IC,JS,LP],[CR,DM,FY,HF,JS],[FY,HF,IC,JS,LP],[FY,IC,JS,LP],[BZ,DM,HF,JS,LP],[DM,FY,HF,JG,LP],[BH,DM,FY,HF,LP],[FY,GI,HN,JS,LP],[BK,DM,FY,HN,LP],[DN,FY,HN,JS,LP],[DM,FY,HN,JV,LP],[EK,FY,HN,JS,LP],[CR,EK,FY,JS,LP],[EK,FY,JS,LP],[CR,DM,ET,JS,LP],[CR,DM,FY,JG,LP],[BH,CR,DM,FY,LP],[DM,FY,HK,JS,LP],[CT,DM,FY,JS,LP],[BH,EE,FY,HN,LP],[BH,DM,FF,HN,LP],[FY,HF,JS,KX,LP],[CR,FY,JS,KX,LP],[FY,HN,JG,KX,LP],[BH,FY,HN,KX,LP],[DO,FY,HF,JS,LP],[CR,DO,FY,JS,LP],[BH,DO,FY,HN,LP],[FY,HN,IR,JS,LP],[DQ,FY,HN,JS,LP],[FP,FY,HN,JS,LA],[FY,GE,HN,JS,LP],[FY,GQ,HN,JS,LP],[CR,FP,FY,HF,JS],[FP,HF,IZ,JS,LP],[FP,FY,HF,JG,JS],[CR,FP,GT,JS,LP],[DE,FY,HN,JS,LP],[FY,HN,JS,LD,LP],[FY,HN,JS,KD,LV],[FY,HN,JS,KE,LP],[FY,HN,HU,JS,LV],[FY,HN,HV,JS,LP],[FY,GV,HN,JU,LP],[FY,HN,JU,LH,LP],[AX,FY,HN,JU,LP],[CL,FY,HN,JU,LP],[FY,GW,HN,JU,LP],[FY,HN,JU,LI,LP],[AW,FY,HN,JU,LP],[CM,FY,HN,JU,LP],[FY,HN,JJ,LH,LP],[AX,FY,HN,JJ,LP],[FY,HN,JJ,LF,LP],[AY,FY,HN,JJ,LP],[FY,GY,HN,JS,LP],[FY,HN,JS,LC,LP],[V,FY,HN,JS,LA],[AZ,FY,HN,JS,LP],[CN,FY,HN,JS,LP],[FY,GV,HN,KL,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l4_3 : LevelN true n58_T 4 n58_d4_3 :=
  levelStep_fast (nl := 105) (nx := n58_x3) (hintWords 128 73 [0x4a0c0438c0674026922058411208039320c990000083000008306045848e185868c022c78c0c19b36f43c50e02287020000b162c582043094024301027e2c003,0x141001a0418d980c080040c092245410c093060224086122454182181260018089021800983040c02a004c1811acc39306000830604082100e580]) n58_cfg n58_l3 n58_len3 rfl (by decide +kernel)
def n58_d4_4 := [[AX,FY,HN,KL,LP],[FY,HF,JS,KL,LP],[CR,FY,JS,KL,LP],[FY,HN,JG,KL,LP],[BH,FY,HN,KL,LP],[AX,FH,FY,HN,LP],[FH,FY,HF,JS,LP],[CR,FH,FY,JS,LP],[BH,FH,FY,HN,LP],[FY,HN,IA,JS,LP],[FO,FY,HN,JS,LP],[EA,FY,HN,JS,LP],[DR,FY,HN,JS,KD],[EN,FY,HN,JS,LP],[DR,FY,HN,HU,JS],[CR,DR,FY,HF,JS],[BZ,DR,HF,JS,LP],[BH,DR,FY,HF,JS],[CR,DR,ET,JS,LP],[CR,DR,FY,JG,JS],[CR,IS,JS,LP],[HN,IS,JS,LP,MG],[BH,HN,IS,JS,LP],[CG,JS,LH,LP],[CG,CR,JS,LP],[CG,HN,JS,LP,MG],[BH,CG,HN,JS,LP],[CR,DD,FY,JS,LP],[DD,FY,JS,LH,LP],[DC,FY,JS,LP],[FY,GV,JS,LA,LP],[FY,GV,JS,KF,LP],[DF,FY,HN,JS,LP],[GK,GV,HN,JS,LP],[FF,GV,HN,JS,LP],[FY,HN,HW,JS,LP],[BZ,JS,LH,LP],[FY,HF,JS,LA,LP],[BB,FY,HN,JS,LP],[FY,HN,JG,LH,MG],[FY,HN,JS,LA,MG],[GA,HN,JS,LH,LP],[FQ,HN,JS,LH,LP],[FY,HN,JS,LB,LP],[GK,HN,JS,LH,LP],[FF,HN,JS,LH,LP],[BH,FY,HN,JS,LA],[CL,FY,JS,KD,LP],[CR,FY,JS,KD,LP],[FY,HN,JS,KD,MG],[BH,FY,HN,JS,KD],[AX,FY,HU,JS,LP],[AX,CL,FY,LP,MG],[AX,GA,HN,JS,LP],[AX,FQ,HN,JS,LP],[AD,AX,BH,FY,HN],[AX,GK,HN,JS,LP],[AX,FF,HN,JS,LP],[HN,HU,JF,JS,LP],[BV,HN,HU,JS,LP],[FY,HF,HU,JS,LP],[CL,FY,JS,LG,LP],[CL,GK,HN,JS,LP],[CL,FF,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l4_4 : LevelN true n58_T 4 n58_d4_4 :=
  levelStep_fast (nl := 105) (nx := n58_x3) (hintWords 128 73 [0x250a0c183a34e95002d2a52a7480011e001251e000001f444081f400010239085200000035384130c527860c343030c000809a067840a127980c100ce113a683,0xc3071a343131a4c3d916041d80204ad7a806c80b002c03af500d63158083020ea8daa0000e1a387000414121]) n58_cfg n58_l3 n58_len3 rfl (by decide +kernel)
def n58_d4_5 := [[CR,IZ,JS,LP],[HN,IZ,JG,JS,LP],[BH,HN,IZ,JS,LP],[BZ,CR,JS,LP],[BZ,HN,JG,JS,LP],[BH,BZ,HN,JS,LP],[CR,FY,JS,LG,LP],[FY,HN,JG,LG,LP],[BH,FY,HN,LG,LP],[CO,CR,FY,JS,LP],[BH,CO,FY,HN,LP],[FY,HF,JS,KF,LP],[FY,GZ,HF,JS,LP],[CR,FY,HF,JG,JS],[BH,CR,FY,HF,JS],[GK,HF,HN,JS,LP],[FF,HF,HN,JS,LP],[BZ,IZ,JS,LP],[FY,HF,IM,JS,LP],[BE,FY,HF,JS,LP],[HF,IM,IZ,JS,LP],[BE,HF,IZ,JS,LP],[HF,IW,IZ,JS,LP],[HF,IZ,JG,JS,LP],[BH,HF,IZ,JS,LP],[FY,HF,JS,KC,LP],[FY,HF,HY,JS,LP],[BZ,FY,JS,LG,LP],[BZ,HF,JS,KC,LP],[BZ,HF,HY,JS,LP],[BZ,HF,IH,JS,LP],[BZ,JS,LG,LP],[BZ,HF,JG,JS,LP],[BH,BZ,HF,JS,LP],[CO,FY,JS,LG,LP],[FY,HF,JG,LG,LP],[BH,FY,HF,LG,LP],[CO,FY,HF,JG,LP],[BH,CO,FY,HF,LP],[BH,FY,HF,JG,JS],[BH,GK,HF,JS,LP],[GK,HF,JS,LP],[BH,FF,HF,JS,LP],[FF,HF,JS,LP],[FY,HN,JG,KF,LP],[BH,FY,HN,KF,LP],[BH,FY,GZ,HN,LP],[CR,GK,HN,JS,LP],[CR,FF,HN,JS,LP],[CR,FY,GN,JS,LP],[AU,CR,FY,JS,LP],[ET,FY,JS,KF,LP],[CR,FY,JS,KR,LP],[CR,EH,FY,JS,LP],[FY,GZ,JS,KF,LP],[CR,FY,JG,KF,LP],[BH,CR,FY,KF,LP],[CR,GZ,IT,JS,LP],[CR,IT,JS,LP],[CF,CR,GZ,JS,LP],[CF,CR,JS,LP],[CR,FY,GZ,JG,LP],[BH,CR,FY,GZ,LP],[BH,CR,FY,JG,JS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l4_5 : LevelN true n58_T 4 n58_d4_5 :=
  levelStep_fast (nl := 105) (nx := n58_x3) (hintWords 128 73 [0x63008c30700343630e1c9800188693c2349e0078b080bc0ed00c0002060e0025fb802f830806f03bc10b8d0036e801a0000db83440d116c9da23688930000893,0x70e1c5ee0c1006d080000009ac05ed400017d634006d9a80551b575ea0002287d39c68d0c1f4808a5f4000f9c3070f9b30700112000c47287b44c313c61f211,0x401ebc60f2100770c3c7f51023a90f1dc4900e40780ec0c203000faf4120cc89e8ac403c5cf961c03398107c8198da231060c18306e26368b178786f]) n58_cfg n58_l3 n58_len3 rfl (by decide +kernel)
def n58_d4_6 := [[BH,CR,GK,JS,LP],[CR,GK,JS,LP],[BH,CR,FF,JS,LP],[CR,FF,JS,LP],[GK,HN,JG,JS,LP],[FF,HN,JG,JS,LP],[BH,GK,HN,JG,JS],[BH,FF,HN,JG,JS],[BR,FY,HN,JS],[BH,BR,FY,HN,JS],[AD,BH,GK,HN,JS],[AD,BH,FF,HN,JS],[AO,GK,HN,JS,LP],[FF,GK,HN,JS,LP],[BH,EZ,FY,JS,LP],[BH,CD,FY,JS,LP],[AV,GK,HN,JS,LP],[GK,HN,HX,JS,LP],[AK,GK,HN,JS,LP],[GK,GX,HN,JS,LP],[BH,EZ,GK,JS,LP],[BH,CD,GK,JS,LP],[AL,FF,HN,JS,LP],[AV,FF,HN,JS,LP],[FF,HN,HX,JS,LP],[AK,FF,HN,JS,LP],[FF,GX,HN,JS,LP],[BH,FF,HN,JU,LP],[BH,GF,HN,JS,LP],[BH,FJ,HN,JS,LP],[AV,FY,HX,JS,LP],[BH,GB,HN,JS,LP],[BH,FN,HN,JS,LP],[AK,FY,GX,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l4_6 : LevelN true n58_T 4 n58_d4_6 :=
  levelStep_fast (nl := 105) (nx := n58_x3) (hintWords 256 64 [0x85020b020b85020b020b180b567282837f1b8481808359820c44810580050281800b7f7e7d7e7d7c7b020b6d7a0808066279760b0b7a0b6109097a08]) n58_cfg n58_l3 n58_len3 rfl (by decide +kernel)
def n58_d4 : List (List Nat) := ((n58_d4_0 ++ (n58_d4_1 ++ n58_d4_2)) ++ ((n58_d4_3 ++ n58_d4_4) ++ (n58_d4_5 ++ n58_d4_6)))
theorem n58_l4 : LevelN true n58_T 4 n58_d4 := (LevelN_append (LevelN_append n58_l4_0 (LevelN_append n58_l4_1 n58_l4_2)) (LevelN_append (LevelN_append n58_l4_3 n58_l4_4) (LevelN_append n58_l4_5 n58_l4_6)))
def n58_x4 := toC16 n58_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_len4 : 418 = n58_d4.length := by decide +kernel
def n58_d5_0 := [[FY,HF,JS,LP],[CR,FY,JS,LP],[FY,HN,JG,JS,LP],[BH,FY,HN,JS,LP],[FY,HN,JS,KQ,LP],[EI,FY,HN,JS,LP],[EO,FY,HN,JS,LP],[ER,FY,JS,LH,LP],[CR,ER,FY,JS,LP],[ER,FY,HN,JG,JS,LP],[ER,FY,HN,JS,LP,MG],[AD,ER,FY,HN,JS,LP],[BH,ER,FY,HN,JS,LP],[AP,HN,JE,JS,LP],[V,HN,JE,JS,LP],[FY,HF,JE,JS,LP],[FY,HN,IO,JS,LP],[BF,FY,HN,JS,LP],[FY,HN,IW,JS,LP],[FY,HN,JE,JG,JS,LP],[FY,HN,JE,JS,LP,MG],[AD,FY,HN,JE,JS,LP],[BH,FY,HN,JE,JS,LP],[FY,HN,JS,KB,LP],[FY,HN,HZ,JS,LP],[FY,HN,IH,JS,LP],[BX,HN,JS,KY,LP],[BX,HN,JS,LP,LV],[AX,BX,FY,JS,LP],[BX,FY,HF,JS,LP],[BX,FY,HN,JG,JS,LP],[BX,FY,HN,JS,LP,MG],[AD,BX,FY,HN,JS,LP],[BH,BX,FY,HN,JS,LP],[FY,HN,JS,KI,LP],[FY,GO,HN,JS,LP],[FY,GS,HN,JS,LP],[CR,DG,FY,JS,LP],[DG,FY,HN,JG,JS,LP],[DG,FY,HN,JS,LP,MG],[AD,DG,FY,HN,JS,LP],[BH,DG,FY,HN,JS,LP],[EB,FY,HN,JS,LP],[FE,HN,JS,KY,LP],[FE,HN,JS,LP,LV],[FE,FY,HN,JS,LH,LP],[AX,FE,FY,HN,JS,LP],[FE,FY,HF,HN,JS,LP],[FE,FY,HF,JS,LP],[FE,FY,HN,JS,LP,MD],[Z,FE,FY,HN,JS,LP],[CR,FE,FY,HN,JS,LP],[CR,FE,FY,JS,LP],[FE,FY,HN,JS,LP,MG],[BH,FE,FY,HN,JS,LP],[FP,HN,JS,KY,LP],[FY,GV,HN,JS,KY,LP],[FY,HN,JS,KY,LH,LP],[AX,FY,HN,JS,KY,LP],[CL,FY,HN,JS,KY,LP],[FY,HF,HN,JS,KY,LP],[FY,HF,JS,KY,LP],[FY,HN,JS,KY,LP,MD],[Z,FY,HN,JS,KY,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l5_0 : LevelN true n58_T 5 n58_d5_0 :=
  levelStep_fast (nl := 418) (nx := n58_x4) (hintZip n58_h 1051 (hintWords 32 102 [0x1046118c00208822118c108840042018fa5297a31088220842210400885710ca22108421c8751d47000010842108424210810000000086219064180000000,0x80e83a0080000f4270043d00281e802010820ef7a000000e8c6018002ef440083a000023187a2e8002008431744410840008401082218ba4277bd003a010000,0x4010481e87a1e84010421d4000300c005c17d5c16b70c63ef46b18003581fd109fd7bc7098de3003bd08065077a0e900119402e8820e8080007a417440e8ba0,0x3bde8403813a2e8457197bd0845de8821087a108020e80b0817a50406028061377a1e8425286bd213a1088210080018bbd11042107a208801174a21144510860,0x210041d00c6390c7d1806090c030f45d11042107a2104411080110443e88621080200862e909def4210f420088211006018d9d087a3293bd174411002328481,0xe9a46e800501ba1207a1e8401002bdaf7a110800e8020002a00806bec9c00480e975d2749dd739d2977a37cfa504c1d9f665988539f7a108bbd104210f7a1,0x107400014a7004611f4001744410840100422886117484e801d00800000011844528280077a4ef4201943de840119422e88201cba1207a4007a328ba20f441,0x1ade8862ef7a2e8ba5108429885def7bd18da318fa310844208010806318c6d18ca0ef40008ca017441074040081d174040741d0040000c200f40000000177a2,0x14739cddef4fd387a1e802100ba32883d17486103a23f44111fa6698dd31bbde98c4218c8300dd018dd197a40042000ba2e885de88431f5ad6b5bd68da348dce,0xcaef408023a8420dd37504ef420083a0283a8197bd10820ef7a100403280210041d28e7de8865213bd18fbd28fa5188621ce62eb065ef7a36f4ed39fa7e9c87,0x13bd0141dea0652843def5451a084413bd477a6]) (hintWords 256 64 [0x45443e3b414342413c403939333f3e383d3c3b3a3736393837323635343332262123312b302f2a202e27251f2d2c292b2a2729232827262524232221201f1e1d,0x6a6967666267646867666564636259554f494b61605f5458485e5d57514d475a56525c5b5a4c595857565055544b53515251504f4e4d4c4b4a494847463c423f,0x979695579394937456929291908f8e8d8c778b8a898876727d878685847d83827181807d757f706f7e7d6e7c747b7a7978777675746d737271706f6e6d646c6b,0xa4a3a2a1a09f9e9d9c9b9a96998d7598])) n58_cfg n58_l4 n58_len4 rfl (by decide +kernel)
def n58_d5_1 := [[CR,FY,HN,JS,KY,LP],[CR,FY,JS,KY,LP],[FY,HN,JG,JS,KY,LP],[FY,HN,JG,KY,LP],[FY,HN,JS,KY,LP,MG],[AD,FY,HN,JS,KY,LP],[BH,FY,HN,JS,KY,LP],[BH,FY,HN,KY,LP],[FY,HN,JS,KS,LP],[FY,HN,JS,KJ,LP],[AP,DM,HN,JS,LP],[AP,DR,HN,JS,LP],[AP,FY,GV,HN,JS,LP],[AP,FY,HN,JS,LH,LP],[AP,AX,FY,HN,JS,LP],[AP,CL,FY,HN,JS,LP],[AP,FY,HF,HN,JS,LP],[AP,FY,HF,JS,LP],[AP,FY,HN,JS,LP,MD],[Z,AP,FY,HN,JS,LP],[AP,CR,FY,HN,JS,LP],[AP,CR,FY,JS,LP],[AP,FY,HN,JG,JS,LP],[AP,FY,HN,JS,LP,MG],[AD,AP,FY,HN,JS,LP],[AP,BH,FY,HN,JS,LP],[FY,IE,JS,LP],[FA,FY,JS,LP],[FY,GH,HN,JS,LP],[V,DM,HN,JS,LP],[DM,FY,HN,JS,LH,LP],[AX,DM,FY,HN,JS,LP],[DM,FY,HF,HN,JS,LP],[DM,FY,HF,JS,LP],[DM,FY,HN,JS,LP,MD],[Z,DM,FY,HN,JS,LP],[CR,DM,FY,HN,JS,LP],[CR,DM,FY,JS,LP],[DM,FY,HN,JG,LP],[DM,FY,HN,JS,LP,MG],[BH,DM,FY,HN,JS,LP],[BH,DM,FY,HN,LP],[FY,HN,JS,KX,LP],[DO,FY,HN,JS,LP],[FP,FY,GV,HN,JS,LP],[FP,FY,HN,JS,LH,LP],[AX,FP,FY,HN,JS,LP],[CL,FP,FY,HN,JS,LP],[FP,FY,HF,HN,JS,LP],[FP,FY,HF,JS,LP],[CR,FP,FY,HN,JS,LP],[CR,FP,FY,JS,LP],[FP,FY,HN,JG,JS,LP],[BH,FP,FY,HN,JS,LP],[FY,GV,HN,JS,LP,LV],[FY,HN,JS,LH,LP,LV],[AX,FY,HN,JS,LP,LV],[CL,FY,HN,JS,LP,LV],[FY,HI,JS,LP],[CS,FY,JS,LP],[FY,HN,JK,JS,LP],[BJ,FY,HN,JS,LP],[FY,HQ,JS,LP],[FY,HH,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l5_1 : LevelN true n58_T 5 n58_d5_1 :=
  levelStep_fast (nl := 418) (nx := n58_x4) (hintZip n58_h 977 (hintWords 32 102 [0x3acbf46321063eb064ef59d19483197b7ef46528c832759de9464233b7ef7b7e88421887dbf7a21084a213bde9ceaea94a3f4e8ef42a0ce7d080209cfa128673,0x1e00840008cbdef463109ef190a3e947def4421085d7886910fa218c7de9445177bdef4200806318c6218ca5ef46218bbdef7a100405288651908c233bd6758c,0x3bd7bfbd39c8439d4739c27e87af7f7af7f480084011f42619460e80e51f4211f487ef4dd318c6ef4c4320c037406374dd1940108003e8042ed46500401080a3,0xa548ca528fa2e88b52d45528ba0000001000200000e8ba208421e8441088bda14b41768528821087a32f48c28c83ef7a32f7bd28ca320fa410afde9fa739cdd,0x15d104400f7aaea53d320dd47484418c00211dea008474650042000ba21003d174014a5294a4632afab2a4631f7a318fa51885de884221040087a1003a54a4bd,0x8c6318210c7d60d9d133bd197acef469ef7ac177a948862108441084310842b8bbd4a7a751fa4228e75291dea941507aae87a0084032883d10022ea040e8ba2,0xdd3003d018dd19401080010806518ba208060e809de84230806510fa2e8bbd1a443108a220842000420844218c4218845110bde8c7de84010086318c7dea524,0x82e91ce083bd0101d20ca1207a10146e083a220865277bd1944528fbd1945d10ca239c873f487e9fa739cdd3f401e87a00840328020093a7e98c431ba6e90dd,0x85297bd288632108008402e94a528c4420862108841002211443288842108721ca729c0108421084210842121084080000000000086218a62980000000083a2,0x108420400000000000318c6318c60000000108420421080210842318c6318c610842421084]) (hintWords 512 56 [0x48a5182c03c2fd7cbd5e1cd76ba5cae16eb65aacd5ea95227538975426d205955ad166ab3bac962b057ab95aab5629d348f2c2ad54a95429d1c764b2992ca5,0x70b80f47b69b7dbc8c6eb71b6da5eb65b0d76b355a8d35e34976d268b4154cf672e964c15fb0d9acc5cae196c3653256ec863b196cc3602f98ab56230c64c2,0x81c051b027cbd47301803fdfcfd7e3edf4f97c3ddecf578399e8f36cb5910f278a2db0d577b95e0ef5fb75c2ee76bb1c2eb753a5d0e773395c2be72371c6e2,0x1e4b67985424b50883c1a0a907dbe2068f7ba39f4f680c10cf01])) n58_cfg n58_l4 n58_len4 rfl (by decide +kernel)
def n58_d5_2 := [[FY,HN,JS,JU,LP],[FY,HN,JU,LP],[FY,HN,JJ,JS,LP],[FY,HN,JJ,LP],[V,FY,GV,HN,JS,LP],[V,FY,HN,JS,LH,LP],[V,AX,FY,HN,JS,LP],[V,CL,FY,HN,JS,LP],[FY,HN,JS,KL,LP],[FH,FY,HN,JS,LP],[DR,FY,GV,HN,JS,LP],[DR,FY,HN,JS,LH,LP],[AX,DR,FY,HN,JS,LP],[CL,DR,FY,HN,JS,LP],[DR,FY,HF,HN,JS,LP],[DR,FY,HF,JS,LP],[CR,DR,FY,HN,JS,LP],[CR,DR,FY,JS,LP],[DR,FY,HN,JG,JS,LP],[BH,DR,FY,HN,JS,LP],[HN,IS,JS,LP],[CG,HN,JS,LP],[DD,FY,HN,JS,LP],[FY,GV,JS,LH,LP],[CR,FY,GV,JS,LP],[FY,GV,HN,JS,LP,MG],[BH,FY,GV,HN,JS,LP],[FY,HF,JS,LH,LP],[FY,HN,JG,JS,LH,LP],[FY,HN,JS,LH,LP,MG],[AD,FY,HN,JS,LH,LP],[BH,FY,HN,JS,LH,LP],[FY,HN,JS,LA,LP],[FY,HN,JS,KD,LP],[AX,CL,FY,JS,LP],[AX,CR,FY,JS,LP],[AX,FY,HN,JG,JS,LP],[AX,FY,HN,JS,LP,MG],[AD,AX,FY,HN,JS,LP],[AX,BH,FY,HN,JS,LP],[FY,HN,HU,JS,LP],[CL,FY,HF,JS,LP],[CL,FY,HN,JS,LP,MG],[BH,CL,FY,HN,JS,LP],[HN,IZ,JS,LP],[BZ,HN,JS,LP],[FY,HN,JS,LG,LP],[CO,FY,HN,JS,LP],[CR,FY,HF,JS,LP],[CR,FY,HF,JS],[FY,HF,HN,JG,JS,LP],[BH,FY,HF,HN,JS,LP],[FY,HF,IZ,JS,LP],[HF,IZ,JS,LP],[BZ,FY,HF,JS,LP],[BZ,HF,JS,LP],[FY,HF,JS,LG,LP],[CO,FY,HF,JS,LP],[FY,HF,JG,JS,LP],[BH,FY,HF,JS,LP],[FY,HN,JL,JS,LP],[BK,FY,HN,JS,LP],[FY,HN,JS,JV,LP],[FY,HN,JI,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l5_2 : LevelN true n58_T 5 n58_d5_2 :=
  levelStep_fast (nl := 418) (nx := n58_x4) (hintZip n58_h 1199 (hintWords 32 102 [0x6319044110441084420bbd10801108631086311084210842109def7a418c631f46318c6318fa3190841108420c6420401077bde907d10c6318fbd18c6318c7d,0x420082218844208431107de94bde8401077a4190452ad62e80221f455197bd00403e809d28d7d0847de802328ba00887d110441108421082ef44318c6218c43,0x3aa007a1e802100ca00803d213a421886ea3a831ba8ea001e8084e90650042000420e906528ba2ef401e90a0e83a1094011945d117a2e8bbde89ad1084518882,0x20e8000194a3e8ba2e8000000400740218c6310c6200000e8ba2294a5114a2e80000004000800003acef46510c65edc65174451889d21c87ea8e7eabaa2109d,0x3a100404ef420ef4420903d000200804240426e828000bbd083bde841def7a02002007407e81400003d0043d00ba2e844210bbd1504210ba000000e884221040,0x4004070280100ba2ef4421545d0081d10000ef42208ba000001e800000ba0ef4a328fa0087bd0080208421e8440083a00f7bd28ca30f49d00420007bde803d,0x1077bd1041de8400e801d09020000260a02210842210410843de84210041d077a51f465e947d007bde9020083a2007bde841d08020e9042e80021543d,0x200841110421000210042188a208881ef400e83a20000007400014651f41d94bbd0000000000e800318d6318c600006007610eba10294a52f4000000000005,0x1108751d47400074060009def7bd0042010420ef7a100402e8801177a00001def7a000000004210802008421e909de83a0e909d07407e8140e87a130501e8ba0,0x1d00008320dd07400eca5de8000003a0074d2374dd303a03801de9a46e9ba6003a0303a6207a6e9806003b0875108751d477a000000074000989d4751d500c0,0x2200442e8865110842749def7a4ef7bd27484007a0e9ba8ea3a6e908427484277bd083a0277bd41906ef7bde8000074000748408000e990830484ef7a00741d,0x221041108440004200042e886511021110800100200000014651f7a4204810f7a2000810882100ca5188841004210482]) (hintWords 512 56 [0x974b1812d91c78a32c95caa451d94ca24f1c93496492391486411f8f476390e8dc521b1a8cc62270c85c5e2d158a44e25118843dbe3587436190b6f37dbc34,0x9dc65fc2ca5d2a9348a3d1a8b44a250e85419bcce813f9f4f66d329c4d6633c9dce674929a4e273389bcda6b3499cca632e92c86612098306491f964bc4f2c,0xb2d92c75aad176c561b0506bf5eaed72b73da8d02b559acd42b32b84d62af54ab5569f54a9d4a8751a75229b5149d42993aa7d3a9b4da64a60e5ca5d168542,0xbed82f97bbd5e6dd7896b91316e28ddeed75ba5cee571aedb87370b7c098a7fb75aecf65b157edb6cb5592c35e70b0d2c7db5daacd6396406c15db4da2cf66,0x289d4a17427d3d84b5e0f032e7326efd75c25671187c36170984b560b014281b95357dba60f0566bfd66ff42c0e02c77fbfdf2f17e])) n58_cfg n58_l4 n58_len4 rfl (by decide +kernel)
def n58_d5_3 := [[FY,HN,JS,KF,LP],[FY,GZ,HN,JS,LP],[CR,FY,HN,JG,JS,LP],[BH,CR,FY,HN,JS,LP],[CR,FY,GT,JS,LP],[CR,ET,FY,JS,LP],[CR,FY,JS,KF,LP],[CR,FY,GZ,JS,LP],[CR,FY,JG,JS,LP],[BH,CR,FY,JS,LP],[FY,HN,JG,JS,KV,LP],[AQ,FY,HN,JG,JS,LP],[FY,HN,JG,JS,LE,LP],[BA,FY,HN,JG,JS,LP],[BH,FY,HN,JG,JS,LP],[BH,FY,HN,JG,JS],[FY,HN,JG,JS,MG],[FY,HK,JS,LP],[CT,FY,JS,LP],[GA,HN,JS,LP],[FQ,HN,JS,LP],[FY,HR,JS,LP],[FY,HG,JS,LP],[AD,BH,FY,HN,JS],[AO,BH,FY,HN,JS,LP],[BH,FY,GK,HN,JS,LP],[BH,GK,HN,JS,LP],[GK,HN,JS,LP],[AL,BH,FY,HN,JS,LP],[BH,FF,FY,HN,JS,LP],[BH,FF,HN,JS,LP],[FF,HN,JS,LP],[AV,BH,FY,HN,JS,LP],[BH,FY,HN,HX,JS,LP],[AK,BH,FY,HN,JS,LP],[BH,FY,GX,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l5_3 : LevelN true n58_T 5 n58_d5_3 :=
  levelStep_fast (nl := 418) (nx := n58_x4) (hintZip n58_h 613 (hintWords 32 102 [0x15d5755d08501384e1087bde8021077a200024e840100ba20805d107a210820110421004208442e884310ca228802203bd0843d084200f4410843d28ca3ef43d,0x84e909d277aa3a8e4ef7a00f43def4840043deabbd3f7aa3f4210f43d08084ef7a10a8ea3f7bd0f43d08421e87a7e9fa7203a7e9c213043d084e1384072755d,0x20000000000021084ef7bd0000000082e904211082e8842e8880113bd1109de93bd108201084210ae515c6210884277bd277bd27484e9faaeaba7083a1e9084,0x11042221084177a20842120882210842105de886318c431886318c8411082210842105de888421045288a52948421084213bdef40108421084210842121084,0xa9494a5494a5294a54f53def589ef7bd4a7bdef47deb09deb183e97a3ef7bd2f45d1089de88421085de888220820000001000221084177a2000002088208421,0x1ef7a1ef7bdef4000f7bd077bdef7bd0f5adef7ad6f7bdef7a318c6318c6318c631b7adef7bdef7ad6f7bde97bdef584ef465e97bde8fa94f7bd4a7bdef7bd,29]) (hintWords 512 56 [0x77a9ed59aca537379a9c3350f99cc65f2d69c9e4e9b95ca3310d68c9e4f212f7709f2591c819f1f8e82216d78bc5637196ac4e2ed2cac5626d13c9e325062d,0xd507b59abd56a752bb7c07aa8d2d469f4ba668ac5a0b0a9d1ea5467933d5c8a78b395a89d2d1157a4d1e7309a2d0e71e0a8b5e6f2b9cd067f3d9d9c6733930,0xdd6e43da2d0637116dae55a953fd46933f877a6e345a4dbedb6bb4d5075e8b4d9eab66b3908743ba1cf6330d6cadd56933ed3e8f3b85d96c743a3d86bf5dad,0x37db7d86fb6dafa5e2b7bbcdded75dbbda6b69f65])) n58_cfg n58_l4 n58_len4 rfl (by decide +kernel)
def n58_d5 : List (List Nat) := ((n58_d5_0 ++ n58_d5_1) ++ (n58_d5_2 ++ n58_d5_3))
theorem n58_l5 : LevelN true n58_T 5 n58_d5 := (LevelN_append (LevelN_append n58_l5_0 n58_l5_1) (LevelN_append n58_l5_2 n58_l5_3))
def n58_x5 := toC16 n58_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_len5 : 228 = n58_d5.length := by decide +kernel
def n58_d6 := [[ER,FY,HN,JS,LP],[FY,HN,JE,JS,LP],[BX,FY,HN,JS,LP],[DG,FY,HN,JS,LP],[FE,FY,HN,JS,LP],[FY,HN,JS,KY,LP],[AP,FY,HN,JS,LP],[DM,FY,HN,JS,LP],[FP,FY,HN,JS,LP],[FY,HN,JS,LP,LV],[V,FY,HN,JS,LP],[DR,FY,HN,JS,LP],[FY,GV,HN,JS,LP],[FY,HN,JS,LH,LP],[AX,FY,HN,JS,LP],[CL,FY,HN,JS,LP],[FY,HF,HN,JS,LP],[FY,HF,JS,LP],[FY,HN,JS,LP,MD],[Z,FY,HN,JS,LP],[CR,FY,HN,JS,LP],[CR,FY,JS,LP],[FY,HN,JG,JS,LP],[FY,HN,JS,LP,MG],[AD,FY,HN,JS,LP],[BH,FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l6 : LevelN true n58_T 6 n58_d6 :=
  levelStep_fast (nl := 228) (nx := n58_x5) (hintZip n58_h 1374 (hintWords 32 102 [0x81087a1087a1087a108401e802008021097a329465e8ca5180000002100c1def7bd0000000000e800318c6318c6000000183a000080003a0003a00000000400,0x28ca328ca300c000001d000040001d0001d0000000020077bde84200f401e802100c63e8c6318fa31806008400e842120421e8421e842108420003bdef421,0x3bde84a0284a02f7bde94a32f465294a518fa3197a32947d1745def7bde8bbd10c63e8c6310c7d18c6318fa318883188a3100611046010c63ef7bde800000000,0x7d290442944318ba029422e84a5008a52f7bdef7bdef7bdef7bd18c631f46318c6318c7d18fa318c8318ca3180611846018c6329485217a5ef7bdef4631f7bd,0x6320c6528cbd197a32947d213bde909def7bde8c631906318c7d18c6318ca31f4631f463180611846018c63ef45de8bbdef7bd177a22f46528fa3194a311465,0x8421084277bde906318c63e8c6318c631f46320c7de8c631f7a318c7d00c611f4231806318c631f4842109d21084274812008127480210842109def7a429084,0x1001d003a0008800082010000ef7bd177a20000000ba0183a028002e909def484ef7bdef48319083197a3294651946318fa5297a529405094250148421084,0x3bdef7bdef41d00000e8000200000800000060000a00002120421e87bdef400004200f40108421003a0077bde9421084230f7bde80210f41d1745d00000,0x740000000e909def7bd003a0e8000003a0183a028000e8ba208401e83a000420177bde8bbd1002107421110211000208423084450845def7bd0000007400,0x1d084210f4242109d084210800400020080a10842118484213bdef401083a4277bdef41d07484ef7bde83bdef41d213bde800001000e8000e80000801d,0x87bd00021e8021e83a4277bdef7a008421e8000074210f421084211842128421210842000000000000042109def7a000001003a0003a0003a000060000a0,0x3a520c8420c842109def7bdef7bde9044e93bde9082ef484ef45de88220743d00ba4277a2ef7a22887d2f462ef7bde909de909def7bdef7bd0f43d0f43d213a4,0x3a5ef4bde8fa4e90842088421084177a221084177a2ef7bd2109d20ba021022e848400ba321082e948418884213a4210842749d204802049d2008421084277bd,0x27484277bde909def7bdef484ef7bdef7bdef7bdef484203a1e87a0ef47d]) (hintWords 512 56 [0x2b154a8481b94ca4512813c9c4d2612c94492411c8c452210c8441200fc7c3d1e0ec74391c0dc6c351a0cc6431180bc5c2d160ac54291409c4c251208c4421,0x45a2912544421d0c854220d0481401fcfc7d3e1ecf4673c9e0ee763a9d0e672389c0de6e369b0d66a349a0ce2a33194c86331184c05f2f174b85b2d164b057,0x122dd6cb55a2cd4ea149a24d255592c560af572b558ab552a550a7342994aa451a89427a15a813e9e4ea71369a4ca612e964aa5126491c249229047a391a8c,0x632e198cb55a34fa6d2c930742c6532590c7632fd54a44b230d85862b1186c260b017ea951a55167c3595c96395f2f578bb5d2e570b454289288a3d9a8ac4a,0x66b91c6e270b81bece66b016aad47a04e25d281084ade6ea00e05c27b71b61d6d3643c7f3796c9cd86b8799ccd6b355588e3f1b8b44d6a34da4d16833d9ccd,0x79bc9e2f0103b5deee63b0974b6421d0c252220f06227763adda20763adcadf6bb3d82b9753a55e91419ccc05f7439c863b18099cce55724104722f1443ace,0x7a3b1d6e670361a0c8622f16eb0492190a763218ca6461f0cc521f763ae00ff7f3f5f8fb7d3e5f0f77b3d5e8c35d9d4c4451e8c8501f])) n58_cfg n58_l5 n58_len5 rfl (by decide +kernel)
def n58_x6 := toC16 n58_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_len6 : 26 = n58_d6.length := by decide +kernel
def n58_d7 := [[FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l7 : LevelN true n58_T 7 n58_d7 :=
  levelStep_fast (nl := 26) (nx := n58_x6) (hintWords 64 85 [0xdb5d33cb1c2fbadb2baa9a279a59238a181f79d]) n58_cfg n58_l6 n58_len6 rfl (by decide +kernel)
def n58_x7 := toC16 n58_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_len7 : 1 = n58_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_L : LowN true n58_R n58_T 8 :=
  lowSearch n58_B n58_l7 (by decide +kernel)
def n59_T : Nat := 0x989e989e989e989e
def n59_R : List Nat := [0,1,2,3]
def n59_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_B : baseOK n59_T n59_R n59_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s0 : SliceProp true n59_R n59_T (0x5555,4,[2,3,1],false) :=
  mkSlice (w := 0) n59_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s1 : SliceProp true n59_R n59_T (0x3333,4,[2,3,0],false) :=
  mkSlice (w := 0) n59_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s2 : SliceProp true n59_R n59_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n59_B n57_B n57_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s3 : SliceProp true n59_R n59_T (0xff,6,[0,1,2],false) :=
  mkSlice (w := 0) n59_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s4 : SliceProp true n59_R n59_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n59_B n52_B n52_L (by decide +kernel)
def n59_Z : List SliceD := [(0x5555,4,[2,3,1],false),(0x3333,4,[2,3,0],false),(0xf0f,4,[0,1,3],false),(0xff,6,[0,1,2],false),(0xff00,4,[0,1,2],false)]
theorem n59_Z_ok : ∀ s ∈ n59_Z, SliceProp true n59_R n59_T s := by
  simp only [n59_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n59_s0
  · exact n59_s1
  · exact n59_s2
  · exact n59_s3
  · exact n59_s4
def n59_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(4,[]),(3,[(1,0,1)]),(1,[]),(3,[(1,0,2)]),(3,[]),(3,[(1,1,2)])]
def n59_t : Tabs := (n59_C.map (mkCut true n59_Z),[],[],[1,2,3,4,7,11,12,15],[0,5,6,8,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_tp : TabsP true n59_R n59_T n59_t :=
  mkTabsP (cutsGood n59_Z_ok (by decide +kernel)) (by decide +kernel)
def n59_PM : List Nat := [2,4,8,16,0x80,0x800,0x1000,0x8000]
def n59_QM : List Nat := [1,32,64,0x100,0x200,0x400,0x2000,0x4000]
def n59_C16 := toC16 n59_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_cfg : DagCfg true n59_R n59_T n59_E n59_t 8 8 255 8 8 256 0x101010101010101 0xffffffffffffffff n59_PM n59_QM n59_C16 [] := mkDagCfg n59_B n59_tp (by decide +kernel)
def n59_h : List Nat := [0,2,6,1,4,3,5,7]
def n59_d6 := [[FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l6 : LevelN true n59_T 6 n59_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x36190c94138c91068859]) n59_cfg (LevelN_nil true n59_T 5) rfl rfl (by decide +kernel)
def n59_x6 := toC16 n59_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len6 : 1 = n59_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_L : LowN true n59_R n59_T 7 :=
  lowSearch n59_B n59_l6 (by decide +kernel)
def n60_T : Nat := 0x3de03de03de03de
def n60_R : List Nat := [0,1,2,3]
def n60_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_B : baseOK n60_T n60_R n60_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s0 : SliceProp true n60_R n60_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n60_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s1 : SliceProp true n60_R n60_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n60_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s2 : SliceProp true n60_R n60_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n60_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s3 : SliceProp true n60_R n60_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n60_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s4 : SliceProp true n60_R n60_T (0xff,4,[1,0,2],false) :=
  mkSlice (w := 0) n60_B n20_B n20_L (by decide +kernel)
def n60_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,3,[3,2,1],true),(0x3333,4,[0,3,2],false),(0xf0f,4,[0,1,3],false),(0xff,4,[1,0,2],false)]
theorem n60_Z_ok : ∀ s ∈ n60_Z, SliceProp true n60_R n60_T s := by
  simp only [n60_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n60_s0
  · exact n60_s1
  · exact n60_s2
  · exact n60_s3
  · exact n60_s4
def n60_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(3,[]),(0,[]),(2,[]),(4,[])]
def n60_t : Tabs := (n60_C.map (mkCut true n60_Z),[],[],[1,2,3,4,6,7,8,9],[0,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_tp : TabsP true n60_R n60_T n60_t :=
  mkTabsP (cutsGood n60_Z_ok (by decide +kernel)) (by decide +kernel)
def n60_PM : List Nat := [2,4,8,16,64,0x80,0x100,0x200]
def n60_QM : List Nat := [1,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n60_C16 := toC16 n60_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_cfg : DagCfg true n60_R n60_T n60_E n60_t 5 5 255 8 8 256 0x101010101010101 0xffffffffffffffff n60_PM n60_QM n60_C16 [] := mkDagCfg n60_B n60_tp (by decide +kernel)
def n60_h : List Nat := [1,2,0,3,4]
def n60_d5 := [[FY,HN,JS,LP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l5 : LevelN true n60_T 5 n60_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x925b6c92c90940810424c2]) n60_cfg (LevelN_nil true n60_T 4) rfl rfl (by decide +kernel)
def n60_x5 := toC16 n60_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len5 : 1 = n60_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_L : LowN true n60_R n60_T 6 :=
  lowSearch n60_B n60_l5 (by decide +kernel)
def n61_T : Nat := 0x3abde5203abde52
def n61_R : List Nat := [0,1,2,3,4]
def n61_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_B : baseOK n61_T n61_R n61_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s0 : SliceProp true n61_R n61_T (0x55555555,6,[3,2,1,4],false) :=
  mkSlice (w := 0) n61_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s1 : SliceProp true n61_R n61_T (0xaaaaaaaa,6,[3,4,2,1],true) :=
  mkSlice (w := 1) n61_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s2 : SliceProp true n61_R n61_T (0x33333333,7,[0,4,3,2],false) :=
  mkSlice (w := 0) n61_B n55_B n55_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s3 : SliceProp true n61_R n61_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n61_B n56_B n56_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s4 : SliceProp true n61_R n61_T (0xf0f0f0f,8,[0,3,4,1],false) :=
  mkSlice (w := 0) n61_B n58_B n58_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s5 : SliceProp true n61_R n61_T (0xf0f0f0f0,6,[4,3,0,1],true) :=
  mkSlice (w := 4) n61_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s6 : SliceProp true n61_R n61_T (0xff00ff,7,[0,4,2,1],false) :=
  mkSlice (w := 0) n61_B n59_B n59_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s7 : SliceProp true n61_R n61_T (0xff00ff00,6,[0,1,2,4],false) :=
  mkSlice (w := 8) n61_B n60_B n60_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s8 : SliceProp true n61_R n61_T (0xffff,6,[3,1,2,0],false) :=
  mkSlice (w := 0) n61_B n21_B n21_L (by decide +kernel)
def n61_Z : List SliceD := [(0x55555555,6,[3,2,1,4],false),(0xaaaaaaaa,6,[3,4,2,1],true),(0x33333333,7,[0,4,3,2],false),(0xcccccccc,6,[0,2,3,4],false),(0xf0f0f0f,8,[0,3,4,1],false),(0xf0f0f0f0,6,[4,3,0,1],true),(0xff00ff,7,[0,4,2,1],false),(0xff00ff00,6,[0,1,2,4],false),(0xffff,6,[3,1,2,0],false)]
theorem n61_Z_ok : ∀ s ∈ n61_Z, SliceProp true n61_R n61_T s := by
  simp only [n61_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n61_s0
  · exact n61_s1
  · exact n61_s2
  · exact n61_s3
  · exact n61_s4
  · exact n61_s5
  · exact n61_s6
  · exact n61_s7
  · exact n61_s8
def n61_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(1,[(0,0,3)]),(1,[(1,0,3)]),(1,[(3,0,3)]),(1,[(2,0,3)]),(1,[(0,1,3)]),(1,[(1,1,3)]),(1,[(3,1,3)]),(1,[(2,1,3)]),(1,[(0,0,1)]),(1,[(1,0,1)]),(1,[(2,0,1)]),(1,[(3,0,1)]),(6,[]),(6,[(0,1,3)]),(6,[(1,1,3)]),(6,[(3,1,3)]),(6,[(2,1,3)]),(0,[]),(8,[]),(2,[]),(3,[]),(5,[]),(4,[]),(6,[(1,0,3)]),(3,[(2,0,2)]),(6,[(3,0,3)]),(6,[(2,0,3)]),(7,[(1,0,1)]),(6,[(3,1,3),(1,0,4)]),(6,[(1,0,1),(2,3,4)]),(6,[(2,0,1),(1,3,4)]),(6,[(2,0,3),(3,1,4)]),(6,[(1,0,3),(3,1,4)]),(7,[(1,0,1),(3,3,4)]),(0,[(2,2,3)]),(4,[(2,0,1),(1,0,3)]),(7,[]),(0,[(3,0,2)]),(4,[(1,0,3),(3,1,4)]),(8,[(1,1,3)]),(4,[(1,0,3),(3,2,4)]),(4,[(1,0,3)]),(3,[(1,2,3)]),(4,[(1,1,2)]),(5,[(1,0,1)]),(6,[(1,0,3),(0,1,4)]),(6,[(0,0,1),(1,3,4)]),(6,[(0,0,1),(3,3,4)]),(8,[(1,1,3),(0,0,4)]),(5,[(1,2,3)]),(3,[(3,2,3)]),(4,[(3,1,2)]),(5,[(2,0,1)]),(6,[(2,0,3),(1,1,4)]),(3,[(1,0,2)]),(2,[(1,0,2),(1,0,1)]),(3,[(2,1,3),(1,0,2)]),(8,[(3,1,3)]),(2,[(1,0,1)]),(4,[(2,0,3),(1,2,4)]),(0,[(1,0,3)]),(2,[(1,0,1),(1,1,2)]),(7,[(2,0,1),(1,3,4)]),(0,[(0,0,3)]),(2,[(2,1,2),(1,0,1)]),(0,[(2,0,3)]),(2,[(1,0,2)]),(4,[(2,0,3),(1,0,1)]),(4,[(2,0,3)]),(6,[(0,0,3)]),(7,[(2,0,1)]),(6,[(0,0,1),(0,3,4)]),(6,[(0,1,3),(2,0,4)]),(6,[(2,0,3),(2,1,4)]),(2,[(1,1,2),(3,0,4)]),(8,[(3,1,3),(2,0,4)]),(2,[(1,1,2)]),(5,[(2,2,3)]),(0,[(3,0,3)]),(6,[(3,1,3),(2,0,4)]),(6,[(0,0,3),(3,1,4)]),(1,[(3,0,1),(2,3,4)]),(2,[(2,1,2),(1,0,4)]),(2,[(2,1,2)]),(6,[(2,0,1)]),(2,[(2,0,1),(1,0,2)]),(4,[(2,0,2),(1,0,1)]),(8,[(1,0,3)]),(7,[(2,0,3)]),(4,[(1,0,1)]),(4,[(1,2,3)]),(5,[(1,0,3)]),(5,[(1,1,2)]),(7,[(1,1,3)]),(2,[(1,0,2),(0,1,4)]),(8,[(1,0,3),(0,1,4)]),(6,[(1,1,3),(0,0,4)]),(0,[(1,2,3),(0,0,4)]),(6,[(2,1,3),(2,0,4)]),(4,[(2,2,3)]),(5,[(2,0,3)]),(2,[(1,0,2),(3,1,4)]),(4,[(1,0,1),(3,2,4)]),(6,[(1,0,1)]),(8,[(3,0,3)]),(2,[(2,0,2),(1,1,4)]),(4,[(2,0,1),(1,2,4)]),(6,[(0,0,3),(1,1,4)]),(6,[(1,0,3),(1,1,4)]),(6,[(1,0,1),(0,3,4)]),(6,[(3,0,1)]),(2,[(2,0,2),(1,0,1)]),(4,[(2,0,1),(1,0,2)]),(7,[(1,0,3)]),(2,[(2,0,2)]),(4,[(2,0,1)]),(0,[(1,2,3)]),(1,[(1,1,3),(0,0,4)]),(6,[(1,1,3),(3,0,4)]),(2,[(2,0,2),(2,1,4)]),(6,[(3,0,1),(1,3,4)]),(6,[(3,0,1),(3,3,4)]),(6,[(3,0,3),(1,1,4)]),(5,[(3,1,2)]),(0,[(3,2,3)]),(6,[(1,0,1),(3,3,4)]),(6,[(3,0,3),(2,1,4)]),(6,[(3,0,1),(0,3,4)]),(7,[(3,1,3)]),(6,[(0,0,1)]),(2,[(0,0,1)]),(4,[(0,0,2)]),(8,[(1,0,1)]),(3,[(0,0,3)]),(5,[(1,1,3)]),(4,[(1,1,3)]),(7,[(0,0,3)]),(6,[(0,0,1),(2,3,4)]),(5,[(0,0,2)]),(4,[(1,0,2)]),(3,[(1,0,3)]),(5,[(1,0,2)]),(1,[(1,1,3),(3,0,4)]),(8,[(3,0,1)]),(4,[(1,2,3),(3,1,4)]),(5,[(1,0,3),(3,1,4)]),(2,[(2,0,1)]),(4,[(2,0,2)]),(0,[(1,0,2)]),(3,[(2,0,3)]),(6,[(2,0,1),(2,3,4)]),(5,[(3,0,2)]),(0,[(1,2,3),(3,0,4)]),(2,[(3,0,1),(1,2,4)]),(4,[(3,0,2),(1,1,4)]),(2,[(3,0,1)]),(4,[(3,0,2)]),(3,[(3,0,3)]),(7,[(3,0,3)]),(6,[(0,0,3),(2,1,4)]),(6,[(3,0,1),(2,3,4)]),(5,[(2,0,2)]),(0,[(1,0,3),(2,2,4)]),(4,[(1,1,3),(3,2,4)])]
def n61_t : Tabs := (n61_C.map (mkCut true n61_Z),[],[[]],[1,4,6,9,10,11,12,14,15,16,17,19,21,23,24,25],[0,2,3,5,7,8,13,18,20,22,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_tp : TabsP true n61_R n61_T n61_t :=
  mkTabsP (cutsGood n61_Z_ok (by decide +kernel)) (by decide +kernel)
def n61_PM : List Nat := [2,16,64,0x200,0x400,0x800,0x1000,0x4000,0x8000,0x10000,0x20000,0x80000,0x200000,0x800000,0x1000000,0x2000000]
def n61_QM : List Nat := [1,4,8,32,0x80,0x100,0x2000,0x40000,0x100000,0x400000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n61_C16 := toC16 n61_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_cfg : DagCfg true n61_R n61_T n61_E n61_t 165 165 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n61_PM n61_QM n61_C16 [] := mkDagCfg n61_B n61_tp (by decide +kernel)
def n61_h : List Nat := [0,13,19,18,21,37,85,10,6,0x68,23,2,27,15,22,16,8,0x69,24,12,55,54,20,25,0x75,58,61,0x85,17,7,0x72]
def n61_d4 := [[FW,HN,JS,LP,ML]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l4 : LevelN true n61_T 4 n61_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n61_cfg (LevelN_nil true n61_T 3) rfl rfl (by decide +kernel)
def n61_x4 := toC16 n61_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len4 : 1 = n61_d4.length := by decide +kernel
def n61_d5 := [[HN,JN,JS,LP,LV,MO],[M,HN,JS,LP,LV,MO],[K,HN,JS,LP,LT,ML],[HN,JS,LP,LR,ML,MP],[J,FZ,HN,JS,LP,ML],[I,FV,HN,JS,LP,ML]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l5 : LevelN true n61_T 5 n61_d5 :=
  levelStep_fast (nl := 1) (nx := n61_x4) (hintWords 256 64 [0xa5a3a50d003937]) n61_cfg n61_l4 n61_len4 rfl (by decide +kernel)
def n61_x5 := toC16 n61_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len5 : 6 = n61_d5.length := by decide +kernel
def n61_d6 := [[L,V,HN,JS,LP,ML],[L,FY,HN,JS,LP,LQ,ML],[G,L,FY,HN,JS,LP,ML],[L,FY,HN,JS,LP,ML,MT],[FY,HN,JC,JS,LP,ML],[FY,HN,IX,JS,LP,ML],[HN,JS,LP,LV,ML,MO],[FY,HN,JS,LP,ML,MO,MT],[FY,HN,JS,LP,MO,MT],[AE,FY,HN,JS,LP,MO],[FY,HN,JS,LP,ML,MO,MU],[AF,FY,HN,JS,LP,ML,MO],[FY,HN,IK,JS,LP,ML],[CB,FY,HN,JS,LP,ML],[K,HN,JS,LP,LV,ML,MQ],[O,FY,HN,JS,LP,ML,MQ],[FY,HN,JS,LP,LT,ML],[FY,HJ,HN,JS,LP,ML],[O,FY,HN,HP,JS,LP,ML],[H,O,FY,HN,JS,LP,ML],[FY,HN,JS,LP,ML,MN,MQ],[FY,HN,JS,LP,ML,MN,MR],[CV,FY,HN,JS,LP,ML,MN],[V,HN,JS,LP,ML,MP,MQ],[FY,HN,JS,LP,LR,ML],[CX,FY,HN,JS,LP,ML],[DT,FY,HN,JS,LP,ML],[P,FY,HN,JS,LP,ML,MP],[FY,HN,JS,LP,MA,ML],[AG,FY,HN,JS,ML,MP],[FY,HN,JS,LP,LZ,ML],[K,P,FY,HN,JS,LP,ML],[K,AG,FY,HN,JS,ML],[FT,FY,HN,JS,LP,ML],[J,P,FY,HN,JS,LP,ML],[P,FY,FZ,HN,JS,LP,ML],[I,P,FY,HN,JS,LP,ML],[P,FV,FY,HN,JS,LP,ML]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l6 : LevelN true n61_T 6 n61_d6 :=
  levelStep_fast (nl := 6) (nx := n61_x5) (hintWords 256 64 [0xc310a00000a1716161730102f0e1c2e0a0a0a000a000a0a0a22000a000b0d252221250b0b09252121222122191922212323000000000d220d0d21201f1e1d,0x20360d250d3a153b3d1206070707070d0d36360736a6a500003737383721280c000009000a1c0c00000c171616171c21200e1f10210c000c000c312e000b0a00,0x49004836253f0d12360d4225363f073b3d360d3f0d3f36413336364020363a3c3a3a15123a0d120d0d363a363f0d360d3f3c3f153f3f3e2b12123d363d36360d,0x60007141500a759550600375333363652520d06070d01363604171616171000000e510000504c4a080d0d05044a4a01171616174b2b0010000e4a3d4a4a00,0x1566080000050d63630d171616170006080008083708000800080007060062610d610d610d161716176060080006005f37a70600370600060006060637062555,0xd000d770d16171617775e7a0379015e77781975a8000d770d19000d767675192000726819a8126a156e1e230b68156a1e206d6c2568151466150755420705,0x26e02853600005112008a8a00100f00098a8a0b17161617050d0d075000005169697d19800a0b7f0d00000d17161617017e6d030d00000d0c1e7b09775e76,0x9709161716170d070d0559970049004897978f90928f8f91158f8f8d8d908f8f8f8f908f728f8f258f7211516c0e0300020016171617040002006e726e6e0002,0xa912a972009fa1a0100f4800039f02000002171616170004020002000002908f8f9059998f8f91999299969915999090259959991200002000511100000e970b,0xaa1200aa00595125105000]) n61_cfg n61_l5 n61_len5 rfl (by decide +kernel)
def n61_x6 := toC16 n61_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len6 : 38 = n61_d6.length := by decide +kernel
def n61_d7 := [[V,HN,JE,JS,LP,ML],[AC,FY,HN,JS,ML],[L,FY,HN,JS,LP,ML],[FY,HN,JE,JS,LP,ML,MT],[AE,FY,HN,JE,JS,LP,ML],[FY,HN,JS,LP,ML,MO],[BX,HN,JS,LP,LV,ML],[BX,FY,HN,JS,LP,ML,MT],[AE,BX,FY,HN,JS,LP,ML],[K,HN,JS,LP,LV,ML],[FY,HN,JS,LP,LV,ML,MQ],[CU,FY,HN,JS,LP,LV,ML],[O,FY,HN,JS,LP,ML],[FY,HN,JS,LP,ML,MN],[V,HN,JS,LP,ML,MP],[V,FY,HN,JS,LP,ML,MQ],[V,CU,FY,HN,JS,LP,ML],[FU,FY,HN,JS,LP,MD,ML],[FY,HN,JS,LP,MD,ML,MP],[FY,HN,JS,LP,ML,MP,MQ],[FY,HN,JS,LP,ML,MP,MT],[K,FY,HN,JS,LP,MD,ML],[K,FY,HN,JS,LP,ML,MQ],[K,FY,HN,JS,LP,ML,MT],[FY,HN,JS,LS,ML],[DU,FY,HN,JS,LP,MD,ML],[P,FY,HN,JS,LP,ML],[FY,HN,JS,LP,ML,MQ,MT],[AG,FY,HN,JS,ML]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l7 : LevelN true n61_T 7 n61_d7 :=
  levelStep_fast (nl := 38) (nx := n61_x6) (hintZip n61_h 1882 (hintWords 32 102 [0x84000000000000000294a5294a597ca50000094a5f94bffffe5297e5207c0000000000010800000017bdef2fca5295ef7b818018c630000318c60f82e31c863,0x3f239ce739cff3fffffffffffffff93e4213ff213e42108000000003e00000000000000000003f2fcbf0fd5f77ddf57fff1fc647900000000003ffffc8421084,0x2610ce7f9fff29b2539ce73fcff23ffffffff3f80130026298adfffc84ffe6004e5ffcff294bffffc07014a701c1ff9cff388e591ce109cff3fc9fffcec01c07,0xc632fc352fc35fe6bffd5df57ddf57f3fffff9afff5011e4077f926484266a42549f210840746307463e8c7d1e7a31ffb5e8fa3e8fa394bf29fe6299653,0x19a633e73ebffd0f4329743d0c42d6bffd082c607fafe8e7fe8000018c6300c07ffff80000318c65294a00000500c63194fd294a0c63f8c601802c6302c18c63,0x6318c63a0c6c6659f67fec67e73f8859cff3f1042c6159f0fffffce7ffb18ccff3fcff24c8c00c8c791645ffe459131996658c67ffff93e4ffedffffe01807a,0xbf685a16850dfd29ffa11ffc3f4fd088453f400e8802008fa108421a8a200000040318c60181ffffe000006318dffffe000006318dffffe000003004c6304c3,0x1df57edf27c9fb7c00000000021f80a1cfc21ffd3ff2409085a14fc21084390a43fffc3e00400080a020f381fffff47c70f80008429d020042200807e8847d02,0x3f6fc7ff8a5294fffff83e1483e14fc63f8e3f4fd3f1fc7f1fc66318c637ffff98c637ffff98c637ffff80000000000000000000000000000098c63182657ddf,0x81294f929000008fff14a53e4a6e0000008fff14f9294a7ffffc1f00a2348a200006318c6318c6618121483e14a5294a52efabeefabf1ffe294a524fdbe4,0x3f7f93fce08511c47f8fc428dde5fb42d0b42dffef7fb7f1e46f1bfdbfb8078182e01e3ed421b8bfef81e0642607818b1f1211fc7f16be3042630d680c000000,0x37b17ffffffffffffffaf7b580601ad7ffec5b114bb16c41ffc3fdff7fd9366df23cfc6f18ff918f210e7eff8843ce17910fe3f8b6231c400046228c45087fff,0x13f4fd086ffffffd08f8a0441108b23e2f885ff81004007f421084091f42cc5594005800bfafc2ff8495ac3effd6bfffdef916bfa7e9f252b5ad7b581605a562,0x26307fffffff27ffb01c0631c07004274fce614ca749ce1384494a7fef7fe73fffef7fe73ffe201c0700fc739ce711fc939ce040078401001fd1fea05fff93e,0x3e6f9bffffc4217c42ffc1f00c03c0c4840b1f07c03c0c0800f03421b8fb7f8fe2dfc6084c604217fe2f9bffffcc637cc6dad7b00c033196bfffe3f8ca5f8fe3,0xa210845294bffffe010000000000000000000018c2308c637fffffffff83e03007a188e7168da31801018c601c01098e7084c629b41febfafebfaf8be2fffe6,0x1a5285ef7bde17abeefbbeafff61785ef78fe0f83e3f8b7b17ffffffffffffffed6b581605fd7ffac0b014ab02c010ad65fad7f5fd7f5916b58be210842114a5,0x1ad6842d6b7ef134bf685a16844d6b7fffffffffc9f27db6ffc5c17c42ffd18460fa3ebed7bdef7bf7ffedef7bc9b7909b7bdef21084dfffb7bdeffffff21084,0x3fffffe427c84213fffffffffc84211a52fca5295bf294a5294216bdff]) (hintWords 256 64 [0x33282828280b2828321c1c2aa91ca82d2c1c1c2b1c2b2821a821282929282129292128282121a521a7a621292929290e282327272727261c242424241ca51c1a,0x464f454e33b24f4e474745474747472b4d2b2bb147adac2c2d464444444443abb0afaeadac3c3c3c3c3c3c3c3c3c3c0e3bab282835341c3309282a283228aa28,0x6667666767676766b8b766586564585858580558b6585a585d585858b5b45e5d5a5c5b58585843b3585757585856b35857565756475433334fae4f4f344f354f,0x7d657d7d7dbe7d5e5e7c745e5e73bcbdb95b5c717170bc717071706f0b6b6b6b6b6b6bbb6aba6a6ab96b6a6b6a0b0b0b0b0b0b0b0b0b0b586767585866b45867,0x820b8e8c2d2c8d3b2b4d3e8d8dc28d8d5e8e8d8d8c5c5b8d8d3b8d8dbcc1c00387888e8c8d0489828b898984828282898282bf89828288878681817d0e747c64,0x6f88879e6f9b9a9b9a9859599496595993592c2d4d2b8296c5965959969896969496939696b3965e5b5c96c459599859599459c3599595959588958795969595,0x90909090c5c2909191919190905e2b5e5c5e5e5b2d2b2b2c5e5e5e2b2b4d2b5ea4a4c4c0a4a4a4a4a4a4a4a40ecac9c8c79f03a29f9f9d6f046f9f6f6f82c69f,0x909191])) n61_cfg n61_l6 n61_len6 rfl (by decide +kernel)
def n61_x7 := toC16 n61_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len7 : 29 = n61_d7.length := by decide +kernel
def n61_d8 := [[FY,HN,JE,JS,LP,ML],[BX,FY,HN,JS,LP,ML],[FY,HN,JS,LP,LV,ML],[V,FY,HN,JS,LP,ML],[FU,FY,HN,JS,LP,ML],[FY,HN,JS,LP,ML,MP],[K,FY,HN,JS,LP,ML],[DU,FY,HN,JS,LP,ML],[FY,HN,JS,LP,MD,ML],[FY,HN,JS,LP,ML,MQ],[CU,FY,HN,JS,LP,ML],[FY,HN,JS,LP,ML,MT],[AE,FY,HN,JS,LP,ML]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l8 : LevelN true n61_T 8 n61_d8 :=
  levelStep_fast (nl := 29) (nx := n61_x7) (hintZip n61_h 991 (hintWords 32 102 [0x6160c651858a18c6e18c60000631fe5f97ffffcbff9001f000020001f28000004200000e0000a010842488491084200600000007c0000000000000000001000,0x21fffff20000002c008421fffff07c000000000000004000000007c00003ecfb3ffffd9ffb08421184230962108400c0300c7f0300300c8000003188631fc62,0x2109421fffff09421087ffffc031fc0308000004201806018fe0188631fc621800050c6370c63b0c6320c630842007c000080108420083ffffdc00000050021,0x10000f8000000000000000be2f884217ffff884217fffffffff80021080000c1f00c0300c0300001f8845107ea1084e1085610844108431082109421fffff,0x4200c7f0180300c0300c00004c319461328631b8631d863190631884200c0500000004024fd2e0000002802ffc49ffd240000005802ffc49ffd3ffffe000000,0x4210bffffc4210bfffffffffc40000000000000000000000080008400003e5000005000070000b0000200000000237cc2ffc46ffcc2ffc46ffcdffffe200000,0x8020c8020c82ffc4dffdbffffe4210822fca5288a108425087ffffdc5294a5514210848421021084250842121084fffff014650146508421fffff2108417c5f,0x8410842e7ffcfffff2108410841e08451078a1084e1084410862008021089627c85205a520481689bf6b8842108a20bff137ff68842108841104d211a4b1084,0x420842208441084210b8a5294aa28bff10421090a5294b628bff104210fffff80a3280a328bff104a10843fffffffffe2e0b821085cfff822084210b8427084,0x1084410844210821084421082508421fffff1084208421ffffffffff0842110542109c210ac2108821086200802]) (hintWords 256 64 [0x84828283b6828483848382828274747474b573b47374737473b3a5b2b15a5a5a5ab043af435a435a43aeabadac454545454545abaaa9a82a2a2a2a2a2aa7a6a5,0x5b5b5b5bbf88888888bebab7b6888888886f6f6f9d9d6f6f9cbe6f9d9c9d9cbdbc9494949493bb93ba94939493aeb98c8c8c8c3bb83bb78c3b8c3bb382828284,0x345434543434343454ada9542c2c4dc02c4d2c4dbcb92c2c2c2c4daca84d6464b5b064646464c1c05b5b5b5bbbb8b4af])) n61_cfg n61_l7 n61_len7 rfl (by decide +kernel)
def n61_x8 := toC16 n61_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len8 : 13 = n61_d8.length := by decide +kernel
def n61_d9 := [[FY,HN,JS,LP,ML]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l9 : LevelN true n61_T 9 n61_d9 :=
  levelStep_fast (nl := 13) (nx := n61_x8) (hintWords 256 64 [0xb10db00d171717170d17170daf14ae140d14ad0d17141714acabaaa90da8a70d1717171714a6a514]) n61_cfg n61_l8 n61_len8 rfl (by decide +kernel)
def n61_x9 := toC16 n61_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len9 : 1 = n61_d9.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_L : LowN true n61_R n61_T 10 :=
  lowSearch n61_B n61_l9 (by decide +kernel)
def n62_T : Nat := 0xf22f0f25f665566
def n62_R : List Nat := [0,1,2,3,4,5]
def n62_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,25,29),(3,0,8),(4,9,25),(5,2,34)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_B : baseOK n62_T n62_R n62_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s0 : SliceProp true n62_R n62_T (0xaaaaaaaaaaaaaaaa,7,[4,2,1,3,5],true) :=
  mkSlice (w := 1) n62_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s1 : SliceProp true n62_R n62_T (0xcccccccccccccccc,7,[2,4,0,5,3],true) :=
  mkSlice (w := 2) n62_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s2 : SliceProp true n62_R n62_T (0xf0f0f0f0f0f0f0f,7,[4,3,0,5,1],false) :=
  mkSlice (w := 0) n62_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s3 : SliceProp true n62_R n62_T (0xf0f0f0f0f0f0f0f0,7,[0,1,3,5,4],false) :=
  mkSlice (w := 4) n62_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s4 : SliceProp true n62_R n62_T (0xff00ff00ff00ff,7,[2,5,0,4,1],false) :=
  mkSlice (w := 0) n62_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s5 : SliceProp true n62_R n62_T (0x3300330033003300,6,[2,4,0,5],true) :=
  mkSlice (w := 8) n62_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s6 : SliceProp true n62_R n62_T (0xffff0000ffff,7,[2,5,1,3,0],false) :=
  mkSlice (w := 0) n62_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s7 : SliceProp true n62_R n62_T (0xffff0000ffff0000,7,[0,3,1,5,2],false) :=
  mkSlice (w := 16) n62_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s8 : SliceProp true n62_R n62_T (0xffffffff,7,[4,3,1,2,0],false) :=
  mkSlice (w := 0) n62_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s9 : SliceProp true n62_R n62_T (0x9999999999999999,7,[3,5,0,2,4],false) :=
  mkEqSlice (src := 0) (dst := 1) n62_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s10 : SliceProp true n62_R n62_T (0x1111111111111111,6,[3,2,5,4],false) :=
  mkSlice (w := 0) n62_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s11 : SliceProp true n62_R n62_T (0x2222222222222222,5,[3,2,4,5],true) :=
  mkSlice (w := 1) n62_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s12 : SliceProp true n62_R n62_T (0x4444444444444444,5,[5,4,2,3],true) :=
  mkSlice (w := 2) n62_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s13 : SliceProp true n62_R n62_T (0x8888888888888888,5,[3,5,2,4],false) :=
  mkSlice (w := 3) n62_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s14 : SliceProp true n62_R n62_T (0xa5a5a5a5a5a5a5a5,8,[5,3,1,4,0],false) :=
  mkEqSlice (src := 0) (dst := 2) n62_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s15 : SliceProp true n62_R n62_T (0x505050505050505,4,[3,4,1,5],false) :=
  mkSlice (w := 0) n62_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s16 : SliceProp true n62_R n62_T (0xa0a0a0a,3,[1,3,4],true) :=
  mkSlice (w := 1) n62_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s17 : SliceProp true n62_R n62_T (0x5050505050505050,4,[1,3,5,4],false) :=
  mkSlice (w := 4) n62_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s18 : SliceProp true n62_R n62_T (0xaa55aa55aa55aa55,8,[1,0,5,2,4],false) :=
  mkEqSlice (src := 0) (dst := 3) n62_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s19 : SliceProp true n62_R n62_T (0x55005500550055,4,[1,2,5,4],false) :=
  mkSlice (w := 0) n62_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s20 : SliceProp true n62_R n62_T (0x1100110011001100,4,[5,2,4],true) :=
  mkSlice (w := 8) n62_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s21 : SliceProp true n62_R n62_T (0x2200220022002200,4,[5,4,2],false) :=
  mkSlice (w := 9) n62_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s22 : SliceProp true n62_R n62_T (0x555500005555,4,[2,1,3,5],false) :=
  mkSlice (w := 0) n62_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s23 : SliceProp true n62_R n62_T (0x5555000055550000,4,[3,1,2,5],false) :=
  mkSlice (w := 16) n62_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s24 : SliceProp true n62_R n62_T (0xaaaa0000,3,[2,1,3],true) :=
  mkSlice (w := 17) n62_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s25 : SliceProp true n62_R n62_T (0xaaaaaaaa,4,[2,1,3,4],true) :=
  mkSlice (w := 1) n62_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s26 : SliceProp true n62_R n62_T (0x1111111100000000,4,[3,2,4],false) :=
  mkSlice (w := 32) n62_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s27 : SliceProp true n62_R n62_T (0xaaaaaaaa00000000,6,[4,2,1,3],true) :=
  mkSlice (w := 33) n62_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s28 : SliceProp true n62_R n62_T (0x303030303030303,5,[4,0,5,3],false) :=
  mkSlice (w := 0) n62_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s29 : SliceProp true n62_R n62_T (0x3030303030303030,6,[0,5,3,4],false) :=
  mkSlice (w := 4) n62_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s30 : SliceProp true n62_R n62_T (0xc000c000c000c0,3,[4,0,5],true) :=
  mkSlice (w := 6) n62_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s31 : SliceProp true n62_R n62_T (0xcc00cc00cc00cc,4,[4,0,5,2],true) :=
  mkSlice (w := 2) n62_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s32 : SliceProp true n62_R n62_T (0xcc00cc00cc00cc00,6,[2,4,0,5],true) :=
  mkSlice (w := 10) n62_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s33 : SliceProp true n62_R n62_T (0xcccc3333cccc3333,10,[3,5,0,2,1],false) :=
  mkEqSlice (src := 1) (dst := 4) n62_B n61_B n61_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s34 : SliceProp true n62_R n62_T (0x333300003333,6,[2,5,0,3],false) :=
  mkSlice (w := 0) n62_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s35 : SliceProp true n62_R n62_T (0xcc000000cc,3,[0,5,2],true) :=
  mkSlice (w := 2) n62_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s36 : SliceProp true n62_R n62_T (0x3333000033330000,5,[0,5,3,2],false) :=
  mkSlice (w := 16) n62_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s37 : SliceProp true n62_R n62_T (0x33333333,5,[4,2,0,3],false) :=
  mkSlice (w := 0) n62_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s38 : SliceProp true n62_R n62_T (0x3333333300000000,6,[0,3,2,4],false) :=
  mkSlice (w := 32) n62_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s39 : SliceProp true n62_R n62_T (0x4444444400000000,4,[3,2,4],false) :=
  mkSlice (w := 34) n62_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s40 : SliceProp true n62_R n62_T (0xf0000000f,4,[0,5,1],false) :=
  mkSlice (w := 0) n62_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s41 : SliceProp true n62_R n62_T (0xf000f000f000f0,6,[0,5,1,4],false) :=
  mkSlice (w := 4) n62_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s42 : SliceProp true n62_R n62_T (0x3000300030003000,3,[4,0,5],true) :=
  mkSlice (w := 12) n62_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s43 : SliceProp true n62_R n62_T (0xf0f00000f0f,5,[0,1,3,5],false) :=
  mkSlice (w := 0) n62_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s44 : SliceProp true n62_R n62_T (0xf0f00000f0f0,5,[5,1,3,0],false) :=
  mkSlice (w := 4) n62_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s45 : SliceProp true n62_R n62_T (0xf0f00000f0f0000,5,[3,0,5,1],false) :=
  mkSlice (w := 16) n62_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s46 : SliceProp true n62_R n62_T (0xf0f00000f0f00000,5,[0,1,3,5],false) :=
  mkSlice (w := 20) n62_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s47 : SliceProp true n62_R n62_T (0xf0f0f0f,6,[4,3,1,0],false) :=
  mkSlice (w := 0) n62_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s48 : SliceProp true n62_R n62_T (0xf0f0,4,[1,3,0],false) :=
  mkSlice (w := 4) n62_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s49 : SliceProp true n62_R n62_T (0xf0f0f0f00000000,4,[4,3,0,1],false) :=
  mkSlice (w := 32) n62_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s50 : SliceProp true n62_R n62_T (0xff000000ff,6,[2,5,0,1],false) :=
  mkSlice (w := 0) n62_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s51 : SliceProp true n62_R n62_T (0x330000003300,3,[0,5,2],true) :=
  mkSlice (w := 8) n62_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s52 : SliceProp true n62_R n62_T (0xf0000000f0000,4,[0,5,1],false) :=
  mkSlice (w := 16) n62_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s53 : SliceProp true n62_R n62_T (0xf0f,4,[1,3,0],false) :=
  mkSlice (w := 0) n62_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s54 : SliceProp true n62_R n62_T (0xffff0000,6,[3,1,2,0],false) :=
  mkSlice (w := 16) n62_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s55 : SliceProp true n62_R n62_T (0xffff000000000000,4,[0,3,1,2],false) :=
  mkSlice (w := 48) n62_B n36_B n36_L (by decide +kernel)
def n62_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[4,2,1,3,5],true),(0xcccccccccccccccc,7,[2,4,0,5,3],true),(0xf0f0f0f0f0f0f0f,7,[4,3,0,5,1],false),(0xf0f0f0f0f0f0f0f0,7,[0,1,3,5,4],false),(0xff00ff00ff00ff,7,[2,5,0,4,1],false),(0x3300330033003300,6,[2,4,0,5],true),(0xffff0000ffff,7,[2,5,1,3,0],false),(0xffff0000ffff0000,7,[0,3,1,5,2],false),(0xffffffff,7,[4,3,1,2,0],false),(0x9999999999999999,7,[3,5,0,2,4],false),(0x1111111111111111,6,[3,2,5,4],false),(0x2222222222222222,5,[3,2,4,5],true),(0x4444444444444444,5,[5,4,2,3],true),(0x8888888888888888,5,[3,5,2,4],false),(0xa5a5a5a5a5a5a5a5,8,[5,3,1,4,0],false),(0x505050505050505,4,[3,4,1,5],false),(0xa0a0a0a,3,[1,3,4],true),(0x5050505050505050,4,[1,3,5,4],false),(0xaa55aa55aa55aa55,8,[1,0,5,2,4],false),(0x55005500550055,4,[1,2,5,4],false),(0x1100110011001100,4,[5,2,4],true),(0x2200220022002200,4,[5,4,2],false),(0x555500005555,4,[2,1,3,5],false),(0x5555000055550000,4,[3,1,2,5],false),(0xaaaa0000,3,[2,1,3],true),(0xaaaaaaaa,4,[2,1,3,4],true),(0x1111111100000000,4,[3,2,4],false),(0xaaaaaaaa00000000,6,[4,2,1,3],true),(0x303030303030303,5,[4,0,5,3],false),(0x3030303030303030,6,[0,5,3,4],false),(0xc000c000c000c0,3,[4,0,5],true),(0xcc00cc00cc00cc,4,[4,0,5,2],true),(0xcc00cc00cc00cc00,6,[2,4,0,5],true),(0xcccc3333cccc3333,10,[3,5,0,2,1],false),(0x333300003333,6,[2,5,0,3],false),(0xcc000000cc,3,[0,5,2],true),(0x3333000033330000,5,[0,5,3,2],false),(0x33333333,5,[4,2,0,3],false),(0x3333333300000000,6,[0,3,2,4],false),(0x4444444400000000,4,[3,2,4],false),(0xf0000000f,4,[0,5,1],false),(0xf000f000f000f0,6,[0,5,1,4],false),(0x3000300030003000,3,[4,0,5],true),(0xf0f00000f0f,5,[0,1,3,5],false),(0xf0f00000f0f0,5,[5,1,3,0],false),(0xf0f00000f0f0000,5,[3,0,5,1],false),(0xf0f00000f0f00000,5,[0,1,3,5],false),(0xf0f0f0f,6,[4,3,1,0],false),(0xf0f0,4,[1,3,0],false),(0xf0f0f0f00000000,4,[4,3,0,1],false),(0xff000000ff,6,[2,5,0,1],false),(0x330000003300,3,[0,5,2],true),(0xf0000000f0000,4,[0,5,1],false),(0xf0f,4,[1,3,0],false),(0xffff0000,6,[3,1,2,0],false),(0xffff000000000000,4,[0,3,1,2],false)]
theorem n62_Z_ok : ∀ s ∈ n62_Z, SliceProp true n62_R n62_T s := by
  simp only [n62_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n62_s0
  · exact n62_s1
  · exact n62_s2
  · exact n62_s3
  · exact n62_s4
  · exact n62_s5
  · exact n62_s6
  · exact n62_s7
  · exact n62_s8
  · exact n62_s9
  · exact n62_s10
  · exact n62_s11
  · exact n62_s12
  · exact n62_s13
  · exact n62_s14
  · exact n62_s15
  · exact n62_s16
  · exact n62_s17
  · exact n62_s18
  · exact n62_s19
  · exact n62_s20
  · exact n62_s21
  · exact n62_s22
  · exact n62_s23
  · exact n62_s24
  · exact n62_s25
  · exact n62_s26
  · exact n62_s27
  · exact n62_s28
  · exact n62_s29
  · exact n62_s30
  · exact n62_s31
  · exact n62_s32
  · exact n62_s33
  · exact n62_s34
  · exact n62_s35
  · exact n62_s36
  · exact n62_s37
  · exact n62_s38
  · exact n62_s39
  · exact n62_s40
  · exact n62_s41
  · exact n62_s42
  · exact n62_s43
  · exact n62_s44
  · exact n62_s45
  · exact n62_s46
  · exact n62_s47
  · exact n62_s48
  · exact n62_s49
  · exact n62_s50
  · exact n62_s51
  · exact n62_s52
  · exact n62_s53
  · exact n62_s54
  · exact n62_s55
def n62_C : List (Nat × List (Nat × Nat × Nat)) := [(19,[]),(15,[]),(25,[]),(22,[]),(17,[]),(31,[]),(3,[(1,1,2)]),(36,[]),(23,[]),(49,[]),(11,[]),(43,[]),(44,[]),(12,[]),(4,[]),(5,[]),(0,[]),(1,[]),(2,[]),(3,[]),(14,[]),(18,[]),(6,[]),(7,[]),(8,[]),(27,[]),(33,[(1,0,4)]),(33,[(3,0,4)]),(13,[]),(34,[]),(28,[]),(37,[]),(32,[]),(29,[]),(16,[]),(24,[]),(1,[(2,0,1)]),(4,[(2,0,3)]),(5,[(2,0,1)]),(35,[]),(30,[]),(9,[]),(38,[]),(8,[(3,2,4)]),(47,[(3,2,3)]),(5,[(0,0,3)]),(4,[(0,0,1)]),(1,[(0,0,3)]),(32,[(0,0,3)]),(34,[(0,0,1)]),(5,[(3,1,3)]),(4,[(2,1,3)]),(55,[]),(1,[(3,1,3)]),(32,[(3,1,3)]),(40,[]),(53,[]),(45,[]),(43,[(1,1,2)]),(6,[(1,2,3)]),(27,[(1,2,3)]),(8,[(1,1,2)]),(45,[(1,0,3)]),(47,[(1,1,2)]),(10,[]),(47,[]),(46,[]),(41,[]),(0,[(2,1,4)]),(0,[(0,1,4)]),(48,[]),(8,[(3,3,4)]),(12,[(0,0,2)]),(4,[(2,0,2)]),(43,[(2,1,2)]),(3,[(2,1,2)]),(45,[(3,0,3)]),(6,[(2,2,3)]),(27,[(2,2,3)]),(8,[(3,1,2)]),(52,[]),(50,[]),(42,[]),(18,[(1,1,2)]),(5,[(1,2,3)]),(4,[(1,1,2)]),(50,[(1,1,2)]),(41,[(1,0,1)]),(47,[(3,1,3)]),(8,[(3,1,4)]),(13,[(0,1,2)]),(40,[(1,0,1)]),(4,[(0,0,1),(1,1,2)]),(13,[(2,1,3)]),(0,[(3,0,4)]),(52,[(1,0,1)]),(4,[(2,1,3),(1,1,2)]),(18,[(2,3,4)]),(18,[(0,2,3)]),(18,[(2,2,4)]),(0,[(1,0,4)]),(8,[(0,0,4)]),(12,[(2,0,1)]),(46,[(1,1,2)]),(4,[(1,2,3)]),(46,[(2,1,2)]),(26,[]),(20,[]),(54,[]),(5,[(0,2,3)]),(48,[(1,0,1)]),(21,[]),(3,[(1,1,2),(1,0,3)]),(3,[(1,0,3),(1,1,2)]),(13,[(2,0,2)]),(6,[(1,2,3),(1,1,4)]),(17,[(1,0,1)]),(44,[(1,1,2)]),(27,[(3,1,3),(1,2,3)]),(22,[(1,1,2)]),(46,[(1,0,3),(1,1,2)]),(8,[(2,1,3),(1,1,2)]),(3,[(1,1,2),(3,0,3)]),(13,[(0,1,2),(2,0,2)]),(43,[(1,1,2),(1,0,3)]),(13,[(2,0,2),(0,1,2)]),(46,[(1,1,2),(1,0,3)]),(13,[(3,1,2)]),(11,[(0,1,3)]),(4,[(1,1,2),(0,0,5)]),(13,[(0,0,3)]),(8,[(0,0,1),(1,1,2)]),(6,[(1,1,4),(1,2,3)]),(13,[(3,0,3)]),(43,[(1,0,3),(1,1,2)]),(27,[(0,0,3),(1,2,3)]),(13,[(2,1,3),(0,0,3)]),(36,[(1,0,1)]),(13,[(1,1,3)]),(4,[(1,1,2),(3,3,5)]),(3,[(1,0,3)]),(6,[(1,1,4)]),(0,[(3,1,3)]),(8,[(2,1,3),(2,4,5)]),(46,[(1,0,3)]),(32,[(1,2,3)]),(8,[(2,1,3)]),(3,[(3,0,3)]),(43,[(1,0,3)]),(0,[(0,1,4),(3,1,3)]),(0,[(3,1,3),(0,1,4)]),(32,[(0,0,3),(1,2,3)]),(45,[(1,1,2)]),(0,[(2,0,1)]),(34,[(1,1,2)]),(8,[(2,0,3)]),(7,[(1,0,3)]),(2,[(1,2,3)]),(8,[(0,3,4)]),(0,[(0,0,3)]),(8,[(0,0,1)]),(6,[(2,1,4)]),(51,[]),(8,[(0,0,1),(2,4,5)]),(0,[(3,0,4),(0,0,3)]),(32,[(3,1,3),(1,2,3)]),(11,[(3,2,3)]),(8,[(3,0,4)]),(5,[(2,2,3)]),(12,[(3,2,3)]),(50,[(3,1,2)]),(41,[(2,0,1)]),(12,[(0,1,3)]),(27,[(3,1,3)]),(27,[(2,0,1)]),(34,[(3,1,2)]),(27,[(0,0,3)]),(4,[(2,1,2),(2,4,5)]),(5,[(3,2,3)]),(4,[(2,1,2)]),(48,[(2,0,1)]),(1,[(1,0,4)]),(3,[(3,1,2)]),(1,[(3,0,4)]),(39,[]),(33,[(2,0,1),(1,4,5)]),(3,[(1,1,2),(3,0,5)]),(50,[(0,2,3)]),(39,[(2,0,1)]),(41,[(0,0,2)]),(27,[(1,2,3),(0,0,3)]),(39,[(0,0,2)]),(18,[(2,0,1)]),(4,[(3,2,4)]),(6,[(1,2,3),(3,4,5)]),(18,[(2,1,3),(2,0,1)]),(50,[(3,2,3)]),(41,[(3,0,2)]),(18,[(2,3,4),(2,0,1)]),(18,[(2,0,1),(0,1,4)]),(12,[(2,1,3)]),(1,[(1,0,4),(0,1,5)]),(1,[(3,0,4),(0,0,3)]),(3,[(1,1,2),(0,3,5)]),(3,[(1,1,2),(3,3,5)]),(40,[(3,1,2)]),(28,[(3,2,3)]),(43,[(1,1,2),(3,3,4)]),(46,[(1,1,2),(3,3,4)]),(6,[(1,2,3),(3,1,5)]),(8,[(1,1,2),(2,1,3)]),(1,[(2,0,3)]),(4,[(3,1,4),(0,0,1)]),(4,[(2,0,1)]),(4,[(2,0,1),(1,3,5)]),(1,[(2,0,3),(1,1,5)]),(8,[(1,1,2),(1,0,3)]),(8,[(1,0,3),(1,1,2)]),(1,[(0,1,4)]),(6,[(1,2,3),(0,1,5)]),(8,[(1,1,2),(0,0,1)]),(52,[(3,1,2)]),(1,[(3,1,3),(0,1,4)]),(36,[(3,1,2)]),(1,[(0,1,4),(3,1,3)]),(1,[(2,1,4),(1,0,5)]),(1,[(2,1,4)]),(4,[(0,1,4),(1,2,5)]),(4,[(0,1,4)]),(4,[(3,1,4)]),(50,[(3,1,3)]),(41,[(3,1,2)]),(1,[(1,1,3)]),(4,[(3,1,4),(2,1,3)]),(4,[(1,1,3)]),(4,[(1,1,3),(0,0,5)]),(1,[(1,1,3),(0,0,5)]),(8,[(0,0,3),(1,1,2)]),(44,[(2,1,2)]),(47,[(3,1,2)]),(33,[]),(4,[(0,0,3)]),(8,[(1,0,3)]),(4,[(1,0,3)]),(8,[(0,1,3)]),(4,[(3,0,1)]),(4,[(0,1,3)]),(8,[(3,0,1)]),(8,[(0,0,3)])]
def n62_t : Tabs := (n62_C.map (mkCut true n62_Z),[],[[]],[1,2,5,6,8,10,12,14,17,18,21,22,24,25,26,27,28,30,33,36,37,38,39,44,45,46,47,49,53,56,57,58,59],[0,3,4,7,9,11,13,15,16,19,20,23,29,31,32,34,35,40,41,42,43,48,50,51,52,54,55,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_tp : TabsP true n62_R n62_T n62_t :=
  mkTabsP (cutsGood n62_Z_ok (by decide +kernel)) (by decide +kernel)
def n62_PM : List Nat := [2,4,32,64,0x100,0x400,0x1000,0x4000,0x20000,0x40000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x40000000,0x200000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x2000000000000,0x20000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000]
def n62_QM : List Nat := [1,8,16,0x80,0x200,0x800,0x2000,0x8000,0x10000,0x80000,0x100000,0x800000,0x20000000,0x80000000,0x100000000,0x400000000,0x800000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x1000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x40000000000000,0x80000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n62_C16 := toC16 n62_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_cfg : DagCfg true n62_R n62_T n62_E n62_t 249 249 2147483647 33 31 2147483648 0x100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n62_PM n62_QM n62_C16 [] := mkDagCfg n62_B n62_tp (by decide +kernel)
def n62_h : List Nat := [7,13,11,10,14,15,12,19,58,24,28,1,55,22,25,0,16,17,30,57,8,66,6,80,61,4,0x75,2,5,62,59]
def n62_d6 := [[FY,JS,JX,MD,ML,MV],[BH,FY,JO,MD,ML,MY],[AI,FY,JS,MD,ML,MV],[R,FY,JS,LM,MD,MY],[E,BH,FY,JO,MD,ML],[E,R,FY,JS,LM,MD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l6 : LevelN true n62_T 6 n62_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 256 64 [0x888873887777735f7c7c8784828286866e8477827773070774747d7d7d7d74747e7e7d7a7d7d7b707c7c7b715b707070787872727777727271766e7170747472,0xdfdfd0d0de87d1ddcfcfdb8388882727d0d0ca76cfcfcecccdcccb7928287d7d88888888898988887e7e8888]) n62_cfg (LevelN_nil true n62_T 5) rfl rfl (by decide +kernel)
def n62_x6 := toC16 n62_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len6 : 6 = n62_d6.length := by decide +kernel
def n62_d7 := [[V,HN,JO,JS,LP,ML,MY],[R,V,HN,JS,LP,ML,MY],[FY,HN,JS,JT,LP,ML,MV],[Y,FY,HN,JS,LP,ML,MV],[BH,FY,JS,MD,ML,MV,MY],[FY,JO,JS,LP,MD,ML,MY],[FY,JP,LP,MD,ML,MV],[FY,JS,LM,MD,ML,MV,MY],[R,FY,JS,LP,MD,ML,MY],[S,FY,JS,LP,MD,MV],[FY,HN,JS,JX,LP,ML,MV],[BH,FY,HN,JO,LP,ML,MY],[AI,FY,HN,JS,LP,ML,MV],[R,FY,HN,JS,LM,LP,MY],[A,BH,FY,JS,MD,ML,MV],[A,FY,JS,LM,MD,ML,MV],[BI,FY,HN,JS,LP,ML,MV],[FY,HN,JS,LN,LP,ML,MV],[FS,FY,JS,LP,ML,MV],[DX,FY,JS,LP,ML,MV],[BL,FY,HN,JS,LP,ML,MV],[BH,FR,FY,JS,MD,ML,MV],[M,FR,FY,JS,LP,MD,ML,MV],[FR,FY,JS,LM,MD,ML,MV],[BH,DS,FY,JS,MD,ML,MV],[M,DS,FY,JS,LP,MD,ML,MV],[DS,FY,JS,LM,MD,ML,MV],[FY,JS,MD,MF,MV],[FY,JM,JS,MD,ML,MV],[BH,FY,JO,MD,ML,MV],[E,BH,FY,JS,MD,ML,MV],[FY,JS,LP,LY,MD,ML,MV],[BL,FY,JS,LP,MD,ML,MV],[E,FY,JO,JS,LP,MD,ML],[FY,JS,LP,MD,MM,MV],[AB,FY,JS,MD,ML,MV],[E,FY,JS,LM,MD,ML,MV],[R,FY,JS,LM,MD,MV],[FY,JW,MD,ML,MV],[JS,LP,MD,ME,ML,MV],[U,JS,LP,MD,ML,MV],[E,R,FY,JS,LP,MD,ML],[FY,JR,LP,MD,ML,MV],[FY,JS,LP,LX,MD,ML,MV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l7 : LevelN true n62_T 7 n62_d7 :=
  levelStep_fast (nl := 6) (nx := n62_x6) (hintWords 256 64 [0x373701520501010101010101085e08605e5e5f085f5f5e0808080208085d0303080808080101454545015b015c0104010108010101015b5b450102010101015a,0x7272f972707470757074707073707271707070705050080803010908030808010008020001040401520805080108080104010901030108010001020101010101,0xfa5c70705c5a5b5b5b5a5a5b5b7f5b5a5a5a5a5b5a48480000747467723e273e7572277e7e0572057272727570743a7437723a7070fa79706e70727a72747974,0x3e3e3a3a0a0a0a373a373a3a3a3a3a1c3a483a37813a37373a0a480a483a3e3e3a0a480a480a480a483a480a3a5a5a5a5a5a5a7c7c8080065a28285a5b5b5a5a,0x58205828282fb827300823a82007373857382847582283a283a823a7c7c6e737070828282008300828273823e3a3e3a481c1c481c1c3a3e3e3a378137813a3a,0x766070a075d273b5d275d5d5d5d5d5d7360fc736089895d5d5f5f7e7e5d5d66665d5d5f5d5d5f8a5f5d5d5f5f5b5b0000000050820777073a8277fc83737373,0x2010201661c1c661c1c508b508b070707673e673e673e673e67673e67673e0a660a660a660a660a660a663e67673e500750071c076607508b075050073e073e,0x90907d5cfa5c7d96935c5c9796958c949401015b8c8c8c6a018c8c0190900401090203080803005202018c8f468c558c8c0401040b8e017255f9557205520552,0x888d8da4a160606a8d088d08a5a403038d5f9494a38d8d559494468d8255fb5582000109020307089f08038d0052020001040401520505520102020196960404,0x3a002800000074796e747974747474a97774a97474747474707427743e74a97405743774747475747474747474747474a48d0808a4a490908860fc60,0x100010000040402040204030408040101000401040401020402040104040183777700ac006e7774748300000000ac000082003a77000050770000ac000500,0xb2b10a0d0a0d0a0d0a0d0a0d0a0d0a0d0a0d1c1c0d0d1c1c1c1c0a070a1c1c1c1c1c1c1c0d0a0a0d020002000301030000010000040104010000000202000000,0x270a0a27050a0a050a28280a050a050a05270527050a050d050505280528050a050a3d3d3d3c3d3d3db13db16eb2b1b26eb13d3c3d3d3d3d6e6e6e6e6eb1b26e,0x2f3a3a5a5a2f1e02090504030808030152520001040401013a000d052f52010202014f274f274f054f0527052705284f284f28b42827052828050a4f0a0a0a0a,0x3a0028000000bdbbbb000f0007750076a974bcbb74747405747274727427743e74ba747474747474747774a97474747474747474743a3a2f1e3a3a1e,0x76c4bac305740574a972a972273e3e2774743a74743a0505c2baa9babababababa74ba74bf77beac7700ac00bd7774740000050000008200820077007700ac00,0x6e6b6f6e3a67673a0fc9c90f3a75753a87c2c8c2acc2c5c2babac705000500ac82ac82ac827707077700000007ac003a28283a0505c5c4c4c6c10f75077507ba,0x28051e051e3a0527053a2775750505072875052872a972a927676727a90505a906282806720505a9673a673ac90fc90f3a67673a753a753a3a3a3a3a753a753a,0xfa79793a3e3e3a76cacabc3a37373a067506753a3a75753a3a1e0606370606067506756727672705b705b705270527062806281e06281e750628277528057505,0xb776ccccd1ccb7cccccc0505273e3e27cb79373a76747574cc3a7472727474cccc743e3a3e3acafd79ca79793a3e3e3a7575753a673a673a3a373aca3a797979,0xe00373a28053a000a0a006e2407073d753c750528072707073a3a070707075200527575003a3a283a0527757575000a00d0d0b70505d2ccccfdd2cc6ecc7272,0x2ffdd4ccccd4cdcd0505cd520f52cdd3cd2f3c48481c1c2f3d283c28cd28285a5a2f3d3a3a3a3a1e1e3a3acccc5a5a2fb8060d0528270707273a3a0007521e52,0x3a07073a37d637d63a3a07073a3a070707673a673a3a07073a673a673a67673a67673a3cd83c3c3cd83a07073a3cd7d73cd63737d63a67673acfcfcececdcd2f,0x27283a283a280707283b272805052882ac82ac27070727ac0505ac3a28283a050705070705270507273a070505072875052805070507073a073ad73c3cd73fd9,0xfedcd1d1d1da0505dcd1d1d1d1dad1cfcf6ed1cccc8282da8705053a77d10750078777db830007d1003a28283a00828200070727073b2705da05da0705270507,0xfe83de83833b3a3b3a070707753a753a753a753a673a3a673a3a838383fc838387dedebf3a3b3b3a3a75753a3a3a3a5007e0073b503b3a3a07753a0750075007,0x3c3d3d3d3d6e6e6e6e1c0a0a1c1c0d0d1c6ee3545454e3673a673ae10fe10f3a67673a753a753a3a3a3a3a753a753a6e6b6f6e3a67673a0fe1e10f3a75753ade,0xd000d000d000d000d00000000000d000d003d3d3d3c3d3d0a0d0a1c0a1c0a1c0d1c0d1c0d1c0d1c0d0a0a1c3de33de35454e3546ee31c1c0a0a1c1c0a0a0a3d,0xddcdcd1c1c27dd273c353d5d5d27273d3d3d3d0d3d0d0d0d0d0d0d0d0d3d003d00a8a800a86e000d4f0d3d3d3d3d6e6e6e6e0d0d0d0d6e00a8a8a8000d0d000d,0x3a673a3a07073a673a673a67673a67673a3ced3c3c3ced3a07073a3cecec3ceb3737eb3a67673a3535d1e9fed1e9dfdfddddd0d06666353ce8dd0505dd520f52,0x527050707270707d1d1070707075200520e50006767283a283a67675d5d35b80a000a00073a073aec3c3cec3fed3a07073a37eb37eb3a3a07073a3a07070767,0x353d07073b0d]) n62_cfg n62_l6 n62_len6 rfl (by decide +kernel)
def n62_x7 := toC16 n62_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len7 : 44 = n62_d7.length := by decide +kernel
def n62_d8_0 := [[M,FY,HN,JE,JS,LP,ML,MV],[M,BX,FY,HN,JS,LP,ML,MV],[BX,FY,HN,JO,JS,LP,ML,MV],[R,BX,FY,HN,JS,LP,ML,MV],[FE,FY,JS,LP,MD,ML,MV],[FY,HN,JS,LP,ML,MW],[FY,HN,JS,KM,LP,ML],[AP,FY,HN,JO,LP,ML,MV],[DM,FY,JS,LP,MD,ML,MV],[Z,DM,FY,JS,LP,ML,MV],[FY,JA,JS,LP,ML,MV],[DH,FY,JS,LP,ML,MV],[M,FY,HN,JS,LP,LV,ML,MV],[V,HN,JS,LP,ML,MV,MY],[M,V,FY,HN,JS,LP,ML,MV],[V,FY,HN,JO,JS,LP,ML,MV],[R,V,FY,HN,JS,LP,ML,MV],[FY,II,JS,LP,ML,MV],[EU,FY,JS,LP,ML,MV],[FY,HN,JS,LP,ML,MX],[DW,FY,HN,JS,LP,ML],[R,FU,FY,HN,JS,LP,MV],[FY,JS,LP,MD,ML,MP,MV],[Z,FY,JS,LP,ML,MP,MV],[K,FY,JS,LP,MD,ML,MV],[FX,FY,JS,LP,MD,ML,MV],[FY,JS,LP,MD,ML,MV,MY],[BH,FY,HN,JS,LP,ML,MV,MY],[BM,FY,HN,JS,LP,ML,MV,MY],[FY,HN,JO,JS,LP,ML,MY],[FY,HN,JP,LP,ML,MV],[BO,FY,HN,LP,ML,MV],[FY,HN,JS,LM,LP,ML,MV,MY],[R,FY,HN,JS,LP,ML,MY],[FY,HN,JS,LP,MJ,MV],[S,FY,HN,JS,LP,MV],[A,FY,JS,LP,MD,ML,MV],[A,BH,FY,HN,JS,LP,ML,MV],[A,BM,FY,HN,JS,LP,ML,MV],[A,FY,HN,JS,LM,LP,ML,MV],[FY,IL,JS,LP,ML,MV],[ES,FY,JS,LP,ML,MV],[DV,FY,JS,LP,MD,ML,MV],[Z,DV,FY,JS,LP,ML,MV],[FY,HN,JS,LW,ML,MV],[DD,FY,HN,JS,ML,MV],[Z,FY,JS,MD,ML,MV],[M,FY,HN,JS,LP,MD,ML,MV],[FY,HN,JO,JS,LP,MD,ML,MV],[R,FY,HN,JS,LP,MD,ML,MV],[FR,FY,JS,LP,MD,ML,MV],[DS,FY,JS,LP,MD,ML,MV],[FY,JS,MD,MG,ML,MV],[BH,FY,JS,MD,ML,MV],[FY,JL,JS,LP,MD,ML,MV],[M,FY,JS,LP,MD,ML,MV],[FY,JO,JS,LP,MD,ML,MV],[C,FY,JS,LP,MD,ML,MV],[FY,JS,LM,MD,ML,MV],[AE,FY,JS,MD,ML,MV],[P,FY,JS,LP,MD,ML,MV],[FY,JS,LP,MB,MD,ML,MV],[E,FY,JS,LP,MD,ML,MV],[FY,JS,LP,MD,ML,MV,NC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l8_0 : LevelN true n62_T 8 n62_d8_0 :=
  levelStep_fast (nl := 44) (nx := n62_x7) (hintZip n62_h 5694 (hintWords 32 102 [0x17f5b9795bd655ad605f16b5ad665ac0b5996b02d7fffffffffffffffffd29ffffff5ffeb07d6bffffffac0bdfffbfff9f2f3ff37fe0dacdbf83eb0739ffef7f,0x3eb1ac015f16b5ffeb5ad615ac6b5ae4b5ad3b5addf5ac4bfafebfad6b5ac4b5856b1ad625af6b5ae9fffd6b5fd60f83ebf816b5fd7f5d1745fd7f5ad6b5fd6b,0x1f07e94ffe94a0294a2774a3bf4a5294a7e9fa7e86a6e94a7ff4a3e857af3958c14a0794a0574a0e945857405283a500ba2d7f5fd7f5e57f5d16f5956b5cbf2,0x1087f50f0c83fb22cc4210845916459e8b59e1785e87f5e1785ef7bde1459f60db010bfe10bfc80bd880bc210bc210bc840bc2f2b02f0bd4145acfffe9fa7ff4,0xd5a9be1f87e1f84e631c21085d5355c6739ce356a6398e671cc6318c731c2e0b8d5a983fffc3f398c7f87e1356a6f87e1398c708421ea3a808421477a863d8f,0x24b97d7fdaffb5ed7b5ed7b58d6b1ad7b5ed67d9d6ef9feb17d7f12fff5fcebf9d7f5fd6212cd5a98d5a99294a4c6318c731cc731cd5a983fffc3f0a429398c7,0x10308c28ef50308c2308c360dad60a30a523ea523c8521885214a0a02152084529482b14a5202145ad6dfffbdb3fb17fe231b7f5fd6c5b17b97f62ffc5ffcbff,0x3ff18fff18ffff83e0f8fe418fec18ff21fffff8c631fffffa863fffff18c631fc0318c1fea3a80a82a477a867d9f423bd420631d9164210842ac8b2916b22d6,0x2ec2108421084fb3ec6318c210840c4310c43109084090310c54150541505415054150421087ffffd9f67ffffffffffffffffffffc6318fffffc6318fe3fffe3,0x3fffafebdfffbffccff836b36fe07adfffbfffffc3f7ef6f0300c2108420004fcbf26001224892184611800118461184610802000000090040802008060182ec,0x21f739dffffffffffff8c631846118461187e3f846118470ffd3f0ffe1f87e118c7f0fc23505411ffffffc14fd05ffffeb5ffffffcdffafe2faffffffe0633ff,0x18c5ffeb5afebfac545ac145afeb12d6b32d6b02feb5afeb72f2b7afeb5afeb0ad6b5accb5816b32d605ac210c2031c21ffb9cefc3e31fffffffffffff080c70,0x2805d16bfad8bfaf2bfae8b23d6b2fd6b5ad8c5fc2b5afff5fd6b5ad6b0ad705ad69dad6efad625fd7b5896b59d6b5896b0ad7f5ac4b5c97f5ad74fffeb5afeb,0x2308c2308c2308c2318c7ffd3f4fde97bd29ffd294fd2944ee9477e946d29405294dd3f435014fd294ffe9423e942fe8f5e72bfd0340ae948528b0ae80a53f4,0x842100023a4e930009124490e0380c0080fe3f8e039280a00000028802280a0280300c1765d84210842108e6398c6318421081184611846120c811846118c23,0x3f088c610421089ad13129608c612421487ff0b9a26b44e639826b44e308ce1084211846105c1709a1107fff85823185f0fc220b45f0fc22318410842060184,0x3ffdd3fba6e9ba6e9ba6e9ba376da3bedfd3ffa7db4fd695fd3f4fd000a085b652f4fd3f405014a0e83a51bfa09ad1084211846109a1107fff8582318420b45f,0x2ffbfcaaba9405008a22bde003de0001feffb6ea816033bd003bfeffbfff7ffe8c230a94350c20f042308c2308c3dfffbb67f7bfff66f9bfb07f7ff83ff07c06,0x3fffffe00000090000003ffffc6318c03000000006018c63fffff0000000000000000000050000000000000a07d4a06140f03c10802a0a821500205282a0014a,0x3efeffef0bc2ff0421005e1785ef7bdfd7fdf8085ff085ea080210bc210bc840bc2f2dc2f0bd9db3edd0bc217801f0001f0000000000bfeffb80000008000000,0x3ef0842fc0421785e1785ef7bde1785ea087c10bee10bc210bc210bc8f0bcaf0bd81b3ec10bc217dc1e07fc108421000377ddfef3c1e78000ff7fde801dff7fd,0x156528761fd4c563fffff1ffffea0855fffffffa94350c21c042308c235054308fe150c2308c38c630108421084387e1fffbfff787e1c6318fffff08421fbfff,0x37f37f29dffeefff7fffffffffe31ffea0ffff0ff63dffe1087eaba94350feaf2bf8ffff80854308d4a0a9415282a0a8aa2a94350c8a22b1fffffffffff18c7f,0x33fffff3fcc5bccf7317f29dffeefff7fffffffffe3f87e1deff9cd7f3fccdffffff7fde6fe45967c5ffffffffffffff9fe7fffffffffff3fcfffffffff36f23,0x17fdeffffffffffffffafff5afff5fffbdaf6bdfd7fdad7f5afeb5856b0af7f5ff6bce67f07c02fffffffffffffe6fe45917c5ffffffffffffffffffffffff3f,0x262f89c2108426098250d4314e6257c7f50c43508701c053988701c05f1886318fffdeffffef7ffffff3fcdf59b7f5ffebffd7ffafff5fd3bfa57ffafebfafe9,0x3ff08fe357c23fffeffbfffdffe11ff61ffea6a9bee77cd5a994350cd5a995f1fd431c070356a61c07018c6339cc7398c6318e6398e6398e639a6298bec73053,0x37fa7f74fa77f4d3f4fd3ffa7d34fd3f40d2940d1efbfc1f00bfffffffffdff7fffffffff16de3dfc5f7a77ffbbffdfffff9bff17c5f17ffffffffff3fcfffff,0x15f1fd43118c21c070134621c070118c218c63fd05ba37e2fff7bffff4a7ffffef7fffff4fd3fffffffdefffa53ffffffffffffffffba7e94fd37fa7f74dd374,0x217842ffddd7aceb3aceb35014057c1f50260a80701c0701c275acc03183e0702e0b82609800000200181ad135a2fb1cc135a2308c210842308c250d4310d42,0x31ffe021084210870ffbfff7ffef0fc38fff1ffffe10843f7ffff7e0210842f0bc2f085e10bde17fdef0bc2f5043e085f7085e1085e1085e4785e5785ec0d9f6,0x33fce722ce6795cf3916579fff2f5e56f7fdfffe739cbf3fde7f9fe6995af39f8f39087390af398672bfe7f99e5f97e599ce4d9ce7f9e673936721caff9c9b2b,0x1eb7ffef17defbfdef7bdef13de17afef789eb13feffbf8f7bfffcffff5e57ffff39ce7f9fef3fcad6fcff39c8f21caf395ff22fe733fe73fcff22ce726ce73f,0x13ffffe94a53fffffffffe1184611846128e211846118d2180c2308c2308c2308c2318c7ffbdff7edff7fdef7fff95e56f7fdff7fde30bc2ffbdef7bde17ae0f,0x143fa94a08e2150543229432a94362ac3b294352860481294a525000a99265f002459164380e030020380e0380e4a028000000a280aa0280a00c03025294a529,0x6318c6318c63194601fc6318078c63f8c054a0a94150558fe3ffffffff8c63c7f18c63ffffd410abfffffffc042a1842308c2308c2308c2308c21087ca50eea,0x10ca360ad61006307fffffffffffffffffffffffffffffffffffc6318c6318c6318c6318c63f8c7f1806018c6418c6518c721fc7f18c6318c6318c6318d43,0x17c1f000000081f00fe3f880010bff10063010842080010bff110042100418c8010045615820005615842000561585f07c000001fb00bf00ac0b5803f8fe2,0x2c9c07cbf073ff2fc01e003c033e00806007c1f0c43108011fcbf2f80128843218461180011846118461280a0f0000f008424ac0b480300c001005f17c42,0x3e197188ffffb5ed7ff8c230cbff97ffff801405040f83ff07c00ffffff9be6598525fffad7fe0f8000003e0f800000100d03ebfac1ff8300f83ff37c00e2cdc,0x1e003c05fe008060dbbfffa77f17fe242252fcb1f648ff32cc292fffb5a5fffc00ffff217161e485259392f97f2e4a5f97e48ef51f97e5294a48b5901470b2,0x2f085f8f83fb77fff4efe005014683e007c1f002e037cdffffe0f8000003e0f8000003a0f83ff07f74dd01ff83ff003ff003940f0000509c07cbf0725ff80bf,0x3fff87e10842108425795e52bcbf784a1ffffffffff08421fbca52bc2f0bc2f0bc210bc210bc2f53de1785ea085ea085ea085ea085e10854f0bd4f0bd41b3ec1,0x21084212fcbf297e5ffc631ffffffffff84210ffe5297e308c2308c3f08421184230854308c230842a1842a1842a1842a184210854308543086c3b05430847f,0x3ffffedad5adab6bdad6adafdad6b6adab6bfafeb56d5adab6b5ff5b5f2fcbafff56b6b45b6adab6b5ad5adab6ada2dbfffff5ffeadad58bff96dad5bffffc21,0x3ffc7d88ffd88f7d8867fc8b5bf6b5becf958cf93e10fd415051dea03ff87ffffd48fabe85203f57c28febfafffffd7ffab6adafdb5fd5b5ad5b56fffffd7ffa,0x3ff633e8d6918d301fd3016b03fa0803a60084d69802b35a203de4074a02b410751d47e3f8ffbf47ffffa3fffa3f297fff47d88fb10cfa2df0fc36fdbecf9596,0x188c631fc611dea3fffffec67d1fb59885202c5302802008fffff45c006219f67d08f801f47d0000348d23feb22c0f23fa46988fff5a46b5f47ffffa00047fff,0x18c2218c4058a429814751d47ff8fe308ef50cfb3e8477a844a52b5988c5acc4210c47ec8b311ffdac8b5be8b5ade4310c4791f60501fb104233ec4158c6110c,0x11d4751ffffffc23bd433ecfa11dea11294b16b5acc421084591645ac8b591fc7fffc23bd47fffffd8cfa2d645ad6ff988623ec623c8fb0280fd882119f620ac,0x3e8f7905ffca8d691e4791ef20be47bc8f22c8fdbc84791e47fc8f791ffffe8f791e4791ef23fef691a423e84791a46916422c847ffffa3de47ffffa3de4235a,0x3ffefffffffea0a82af8140f87ff0ffffff7ffee3f707ff70043ff7bfef7bf7f96f7f93ecfd816fb001fa80af841e4791f2fca82fbde4691a421084691a47fff,0x318fffff88431b6198b6198ffca52fd4a0a941505410842152bf8087f8528215054150541b83e0ffff1fc7c1f87feffffff97d7ffefff7c00fffbfefee005fff,0x141505410843efdff7ffbf1c449f294a527d9fb7edf67c215294a08718c7f18087118842188621087d8be2f8f62388e31f2e3e52fcbffc7f1c609f2e09fc7f18,0x3fd55c2050037fe3fffe3c007bffffff7bffbfff7f8ffff8884210e22188625c7ca5f94bf2fff12c71fffff8fffff88431ffca52fd4a0a941505410c421f8541,0xf7bd7b82e0f7b1ef07f70041fbfffffff1e003c5bdee405c04b93f7fdffef001ef0000fdedd602c0fdd9dff7fde801dff7fdfffbf]) (hintWords 512 56 [0x170b4501d0189c4824160881225130885623140744622110884e221102412221108c4426110944422120884422110884422118884422110884422110884422,0x241148a4711088442e110888e22110843e430f9148a45228844243109108844220fc782b0180c6c1d1a8d4542b1a0cc64220180c56311800c5e2f150ac1223,0x2512c944b25128984c2512c964b259289e4a271289a4a25128944a25128964b25928984c25128964b251289449248f046232388c4623119204623240848648,0x11894a22311088442211088442511090442211088442211094442211888442211148442229088441f2710c784c25130944924928984c2512c944b25128944a,0x2880c4a5830888122212164a4527d164b2150a94cb25529954a8552a154b2f92c958b0572b154a8542a950a8532994ca6532994ca653110241222110884622,0x3288c66231188846231188844650e874a25e2f178bc1d0e944c864321902a152c80c06337d164c634110d4060329149f8591700ca4527c964c40911bec5e25,0x371b4a2673399cce673399cce3c2713cd06834930d24c259a4986926130d269260f0d0683399cce673399cce673399cca2211088446633074a26611088bc5e,0x46024128c46231188c461a9188c46408a3011e0f078552a154de542a952005521bfc783c1e3f8ac3f2b959fa552a1bca8552a1b8da6d3713cdc6e371b8dc6d,0x4615118341a231188c4709d1c2748240a45246239188c82249184646154128c04948a4722abf4aa724724d1c922a955228e81a39188c462301209462346834,0x22915f2452291454454c80d1a032088930981114850521423132234a1b04694208d01234048a0a42829268ac9949a6536564ca6932994626012094c0241255,0x46a453e4723884869e4f0a9fe142288c8a2322915282311a508a09229b128234ec11188c4e914469c1196cb64440201282311a50b42a403f8b48046231005a,0x1a340706502351a8d512891a341a1560a9f46a351a8d048251a8d468d0689f140a13e944a1191a8c04a3012a251208ab002aa091a8d4fa853ea02a954d48d,0x32874a25e2f0d0bc5e46a720c8d2f088bc2220a6082224808920225322512892e8a913012ea24448948088bc5e2f179f45e15178bc642f97d3a2211225129f,0x5108806232080d5eaa4dab95c0954230060314148a4284911a0ea9492b41203352304e52848f078a835aa15108270f078aa1faad5507541ad50a8538aa04a7,0x27934964b860f166b3372c966b2372cc786e371b8dc6e59ac8dcb259c2c8c20100804046231188c201008040a00180c12032300e10ac35281608d0180e1428,0x2909c4e52290743a1f108756cb65badd6c411c2d96cb65b2d56ab55a904704f2793c9c4f2793d664f59ac966b25993c9c4f2793c9eb45a2d168b3592c9664f,0x118a0502f108b850281389e1a2f291485e2f170b8a4522d1689048178bc44090488848280e8a03a27140a04e242889c4e24120944a2211090483c140a04852,0x60b0580b81e0f1763c882f4783c5c2ee1ebd5dc384e271a0d468351a87466221119cce351a8cc66672e974cc351a89c4eb91a948a42814148a409178245e23,0x140a0ce675bc5d6e6e3399e2c513741dfa6e3399e22b75bc3a2a6733c516ab53399cdc6b379b8ce675aad4783c1e0f182c160c4d823c1e0f078c4893158911,0x370fc7e6e89090490f128947918140a05028290a0a428290a0a428140fc5028140a05028140a05028140a07828140a05028140a05028140a05052290a05028,0x698f078d31fb55aa3c1e0f0783c69b4c78d56a94636b869b545f1a178b85c438b0b85d19178b9fc3c178bd702e1710c483f121b84a251290c4a51219444a25,0x3389c4e6713a88cea21389c4e271389d44a21399cce271e09c4e271389c4e271389c4e2771388dc6b379b9c4e28fc79b51d6d1ba384337422006e89b69b510,0x73b9a2ee5728f0783c1e0f1cae51e0f0783c5c391c8e4373909ee4720fcdc6e371b8dce47248640272889c4e271389c4ea213a884e271389c4e273399c4e27,0x3a170e81e0f1d0b8753a9d4439199cce673399cce67338f0783c1e0f1d0e81e3a9d46733c88783c1e395cae58eb94783c1e469cc3f])) n62_cfg n62_l7 n62_len7 rfl (by decide +kernel)
def n62_d8_1 := [[R,FY,JS,LP,MD,ML,MV],[M,Z,FY,JS,LP,ML,MV],[Z,FY,JO,JS,LP,ML,MV],[R,Z,FY,JS,LP,ML,MV],[HN,JD,JS,LP,ML,MV],[BY,HN,JS,LP,ML,MV],[FY,JS,LE,LP,ML,MV],[BA,FY,JS,LP,ML,MV],[FY,HN,JS,LP,MF,MV],[Q,FY,HN,JS,LP,MV],[FY,HX,JS,LP,ML,MV],[FY,GX,JS,LP,ML,MV],[BH,FY,HN,JO,LP,ML,MV],[M,BM,FY,HN,LP,MV],[FY,HN,JS,LP,MM,MV],[FY,HN,JS,LP,MI,MV],[R,FY,HN,JS,LM,LP,MV],[FY,HN,JW,LP,ML,MV],[FY,HN,JH,LP,ML,MV],[HN,JS,LP,LU,ML,MV],[X,HN,JS,LP,ML,MV],[FY,JS,LP,MC,ML,MV],[AA,FY,JS,LP,ML,MV],[FY,HN,JQ,LP,ML,MV],[BP,FY,HN,LP,ML,MV],[FY,HN,JS,LP,MK,MV],[T,FY,HN,JS,LP,MV],[FY,HO,JS,LP,ML,MV],[FY,HM,JS,LP,ML,MV],[FY,HN,JR,LP,ML,MV],[BQ,FY,HN,LP,ML,MV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l8_1 : LevelN true n62_T 8 n62_d8_1 :=
  levelStep_fast (nl := 44) (nx := n62_x7) (hintZip n62_h 2227 (hintWords 32 102 [0x2ffbffdef801ff7fc0003fdff6fd05c1dff7fdfffbfff718c7f18f5c00ffbffffff7bffbfff7def5ee0fdc200fee0212ffb80b7bdc80676c0b75800dd4055c20,0x3ffffe5ffffff00000fb19ffffff00000000000018000000000000001f0001f0000000080001800024007c0000c000000000000063deb83defff1fc63d7003fe,0x3ff07c1f97c9297d9297e52fffffffffffffff633ffffff2f8fff90e52fca5297ffffb25297ff2ffe5f04a5207e52948000019f67c00003e0ffffff83e000000,0x1fbdffffffe0000000000005c000000000000f800000080002e000240003e0003e0000600000000000003ffffd9f67ffffffff97ffffb3fffcbffffff2fffff,0x94a529280054c932f80122c8b21c070180101c0701c0725014000000514055014050060183e00000005ff7f800007c1fffff70000007fffffffffffe00001f,0x2c210842b5856b0ac2b094150453989415042108456b0809025294a4a0015324cbe0048b22c82902420000000940508020080611846000461184611840318009,0x3e52fc46308a529402008842104000be2f884000be2f887f1fc40008641905ff88a0280000008401080103e01806098a622108414e620c83214e62b12440cac2,0x507ca0294130181ffffff297f331a6029406018060180601800000060181515445f97e2ad446118421084611845294a2ad445f94bf294bf118c2fffff156a2,0x701803f8fe6000c320c87318e018c15354c421086ad4c6398e6318c6398e188626ad4c12108121cc63a82a09ab53282a09cc638421097e5f9a6699cd337e65,0x3f2fffff90a5217ffffffe29cc5ffffe263052ffe4739be730846308421098739ce639cdf398e7300c03108421800318e639800318e6394050000001084010a4,0x3ecfb3e0f819f07fe0fffff67fec07fe098a62fcc53388029826298be601be0300c000000300c03fc5314c5ffffe29cc463185515442ffc5ff8bf2fc85398bff,0x3f2748539899f97ff2118c2fb9df14e62639cc118c2939d200802fb1cc10002a8aa210002a8aa2f81c00000067c1ff8040a81df739df10002639cc156a2039c0,0x2a217c1f07fff07ffff804d035a0100c0ffffffffffffc5f6b5a2118c207fe01085ff83ff036ed1080610000002e0b826298bec7305398be611be210842308c2,0x5f297e2318522965515445f97e2ad446118421084611845294a2ad445f94bf294bf118c2fffff156a2f94bf118c2294a5fffff6b45f68800018461184615442,0x204210842109f18fe96258c6319018e042108a1a86a1a86318c6a20c8a1a86a1cc53117e5f8bf39b446118421084611845916429cc5f2c8a5908c617ffff8a73,0x191086242108a0a82a0a8210842a0a82a0a83765d8421084210896258c631842108148521b858121081207e1624290b037090240b03f084210dd9760e0380e03,0x1ce148a590180610842100022649930009124490d2348c0060c8320fe3924090000001080210120480300c1765d818862188624210842108420481225896318c,0x3e6ad4df294a5ffdcef9ab537ca5f94a529cc7318c631cc731cc731cc734c5317fe5f8a7317c4e1084217c4c17e4590a7317cb2296429485f73be29cc5f297e2,0x2602941f0381f05c1304c000000e0380d1345ff97e26b44611842108461185f297e26b45f294a5f88c617dcef89ad17ca5f88c6114a52d4d537fe5f9ab537ca5,0x6305d9761084210842618e6318c61084206218862188484204818862a0a82a0a82a0a82a0a8210843ff97f59d6759d67f0141f280a504c1507dceffca5fceb5,0x5517c0e00000033e0ffc020540efb9cef8800131ce60ab5101ce00180610842100027e4e930009124497c050000001080210120480370fe30018320c8370e40,0x1f0181f37eeeb980037c0e0000005fe0ffc1f73be6000d773ae07381334cc6000d334cc034c1334cc01005f63982000551544200055]) (hintWords 512 56 [0x12895dc4a771283a4b12bb894ee252d1deef5a0944a4a773b8944f271a86b221a944663319c7866673399cce673399ccf01288f06a355c0cc666733c906a33,0x259289e4b25928944a250b8964a25928964b25934944a25128944a2513c9e4f1513c9e4a26130942e17128424b25928946a25128984c25128964b251289425,0x231acde4678bc4964b2592c82382592c96462313c6633199a49869261a498692613c9e4f1513c9e1d198cc9869349309a4b35130944c250b85c4a26130944b,0x289443a1d12a6d3612170b85c2e170b85c2e492485c2e174585c2117249249282249242e170b85c3056a48d46a230944a2512918d66f230944af178bc628f1,0x198cd40a0500cc66338f0cc3a33502814106502806633198ccd436580cc663319a6d369b4d874a21d4da6de4f21546d70f279118a2460e874a21d231048246,0x7b3d940a07b3d924f57aa4924f57aa4924f57abd05c2e7a0b9e82e7a3d05c2e232a08c150a8944a25129188241230944af379bce3ef3231acde4679bcc6633,0x26d369b4d88486214da6df0f81548d70f87c13c9e4f7b8cc66f719bddee3319bdc66a07b3d940a0])) n62_cfg n62_l7 n62_len7 rfl (by decide +kernel)
def n62_d8 : List (List Nat) := (n62_d8_0 ++ n62_d8_1)
theorem n62_l8 : LevelN true n62_T 8 n62_d8 := (LevelN_append n62_l8_0 n62_l8_1)
def n62_x8 := toC16 n62_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len8 : 95 = n62_d8.length := by decide +kernel
def n62_d9 := [[ER,FY,HN,JS,LP,ML,MV],[FY,HN,JE,JS,LP,ML,MV],[BX,FY,HN,JS,LP,ML,MV],[DG,FY,HN,JS,LP,ML,MV],[FE,FY,HN,JS,LP,ML,MV],[FY,HN,JS,KY,LP,ML,MV],[AP,FY,HN,JS,LP,ML,MV],[DM,FY,HN,JS,LP,ML,MV],[FP,FY,HN,JS,LP,ML,MV],[FY,HN,JS,LP,LV,ML,MV],[V,FY,HN,JS,LP,ML,MV],[DR,FY,HN,JS,LP,ML,MV],[FU,FY,HN,JS,LP,ML,MV],[FY,HN,JS,LP,ML,MP,MV],[K,FY,HN,JS,LP,ML,MV],[DU,FY,HN,JS,LP,ML,MV],[FX,FY,HN,JS,LP,ML,MV],[FY,HN,JS,LP,ML,MV,MY],[A,FY,HN,JS,LP,ML,MV],[DV,FY,HN,JS,LP,ML,MV],[FY,GV,HN,JS,LP,ML,MV],[FY,HN,JS,LH,LP,ML,MV],[AX,FY,HN,JS,LP,ML,MV],[CL,FY,HN,JS,LP,ML,MV],[FY,HF,HN,JS,LP,ML,MV],[FY,HN,JS,LP,MD,ML,MV],[FY,JS,LP,MD,ML,MV],[Z,FY,HN,JS,LP,ML,MV],[Z,FY,JS,LP,ML,MV],[CR,FY,HN,JS,LP,ML,MV],[FY,HL,HN,JS,LP,ML,MV],[FY,HN,JS,LP,ML,MV,MZ],[B,FY,HN,JS,LP,ML,MV],[CW,FY,HN,JS,LP,ML,MV],[FY,HN,JG,JS,LP,ML,MV],[FY,HN,JS,LP,MG,ML,MV],[AD,FY,HN,JS,LP,ML,MV],[BH,FY,HN,JS,LP,ML,MV],[FY,HN,JN,JS,LP,ML,MV],[FY,HN,JS,LP,ML,MS,MV],[M,FY,HN,JS,LP,ML,MV],[BM,FY,HN,JS,LP,ML,MV],[FY,HN,JO,JS,LP,ML,MV],[FY,HN,JS,LP,ML,MV,NA],[C,FY,HN,JS,LP,ML,MV],[BN,FY,HN,JS,LP,ML,MV],[FY,HN,JS,LM,LP,ML,MV],[FY,HN,JS,LP,ML,MT,MV],[N,FY,HN,JS,LP,ML,MV],[AE,FY,HN,JS,LP,ML,MV],[FY,HN,JS,LO,LP,ML,MV],[FY,HN,JS,LP,ML,MV,NB],[D,FY,HN,JS,LP,ML,MV],[AH,FY,HN,JS,LP,ML,MV],[FY,HN,JS,LP,MH,ML,MV],[FY,HN,JS,LP,ML,MV,NC],[F,FY,HN,JS,LP,ML,MV],[R,FY,HN,JS,LP,ML,MV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l9 : LevelN true n62_T 9 n62_d9 :=
  levelStep_fast (nl := 95) (nx := n62_x8) (hintZip n62_h 6134 (hintWords 32 102 [0x3e5294a5000bf93a5f0024591641281c100000004a0284010040308c230002308c2308c300447180d2a281ca481a0283e06808af80aa203ea380ea2821004623,0xae2fcbf739ceffffff94bf80dd080d3068ff080db0f8cb080c90f8cf038ff008c2308c230fc7108c2308e1118dc180c2308c2308c2308c3080e0380e30181c0,0x3ff73bfffffff297e170e2118461187e38846118463f87e308c2308c2308c230ffe380e2348e2170e2168e21f8da120fe128c81f8ce138e218406588dce738ae,0x1d274be0048b22c8200800000025014200802018461180011846118461ffc701c0090c00e0c00d0401f034040c0050fc1f09c070fc05802101fdcef95c5f97e5,0xff1084211c471064190a73107f2f864239c500c0229cc500c03f11ce781c210853f709ce489a2f8be26888cf88ac20bff114311442511ce70380e294a528005,0xe649ce6f98e6698e629ce621cc731cc6318c731ce73286a19ab532be3fa87139cc7314e7318e380e06ad4c380e07f9ce7398f038c631cc5317d8e60a7317ce2,0xe6385c1f9ab5307fff87e7318f00c026ad4d00c027f9ce639c21087e939ce6fb8e7399a639be639887398a7398e7314e7344e737ce7a9aa6739ce356a6399c7,0x14350c539895f1fd4311ce21c07014e621c0703fce73fc4318c69ffc4effc4d17c5f17c44ffc45ffc5ff88a3f8a23f88e73d4d537dcef9ab531cc737ce6318c6,0x2e16048420481285900c0300c03fffc24812018042108524205c4205a4207e4687ffffc8709c840fca40903f890240ffe198a62731cc14e62388e210842388e2,0x1ce77ffff9e1f19c7f810a52286a1a86a1c4701c0651a8a32a86a1a8637420380e0387fe3f8fff2408380e0318c7765d84210842109f6398c6318421081284a1,0xa1204a12c3e1fc0300c03fffffff8601804210853ff85dff85bff87ff6861ffffe709fff0943f0c43f093e1739ce80dd080d3068ff080db0290a4290a4fffee,0x1431c0701c070fffff1ffe380e0318c69ffc6effc6dffc7ffb464fffff38cfff8fe5f8fe3fc7e3f8e1f1fdcef94852148527dceffffff90a5204a1284a1284a5,0x2d1342d836018044630821087e96b5a2fb9ad689ad111ad115ad17c4711c4d1142d1442d17da1bb2ec2108421084731cc6318c2108450d4350d435106450d43,0x2759a80a04410040050000002be0fa8130540380e0d68da3801b068e0384eb59806307da26b45f639826b446118421084611841707e268441fffe1608c614030,0x2006860180675acc010813f701ce48210012ff016e407e6701e7f0141104405035a1801d0801300340d87c0ebbae587c100120d001b59d6679fc0707e7300275,0x4380e023184318c696b44e6b44d6888d688ad68be2388e2f88a368a2368a0d1fc0d07dbfbbaed001b59d673002759d6610040000001f83e104c15040300b60d,0x201806018042108610835290b92d0913f095240b92709d29094310c4290b921689a2731cc135a2308c210842308c250d4310d4257c7f50c46308701c1b06b46d,0x6a1a86a1a86af8fea1a86a1c20380e104c20380e03fc20380e0380fe380c694a5294a53ffffe94a53fffffffffe148521f87e1fffe1f87e1fc2090a61080601,0x3f7342477c257103f71c27738250c431094294860e87e1f834701fe0d87d2e7392587c70192097393ffffff81e1f19c7f87e09739df4ffffffffffc4701c065,0xb0f8ff038cf0f8fe580e03fc60380e101a5ce4a5ce4fffffa5ce4ffffffffff85c1487e1f87fff87e1f87e984210486018061f0ba01806010fc2e08610835ce,0x6c11ce200c60f83e380ca04a52e4a5294a7ffffd2e4a529ffffffffff50d4350d4357c7f50d4350d308407080e0380e0380e0380c631a6106c203fc1a324203,0xc737ce7318e10842010045615820004711c420004711c510440000011280b10444701e27494a071520680a0f81a0f90ac283e52b0808c4473807f1fc4000865,0xc5383e738207382a6a98bf2fcd5a98e671ce649ce6f98e6698e629ce621cc731cc6318c731ce73064191ab5307f28864789ce7398f13a82a09ab53282a0c0e7,0xe73fc3f14031100c0314a529800318e639800318e63c41100000044a02c40789ce63807f1fcc001865194e631c0318127381c7381a0383e038087380a7380e7,0x60f83e380c8098a622b0ac14e62388e210842388e20c83214e620fe510c8f139cf11282a08a731282a088e7104210a63113a311345117c4d112311162411622,0x14128621884a10300c2108420004fcbf2600122489288220000002108024492048092100e2100d0101f03404213f2380f2203e52007f1fc60030641907f1c803,0x22d0fe310b62521485290bf244b1ffffffffff3c621387f1f90a5292212c6212c6212c6212c4840903f2c624892212c6212c5415054150601f8601f854150541,0xa0f81a08c63f91c0791404203e380203f83ffffe3f8fe3f8fca4293e5217e4ffcbfffffffffff8c7ff217e527ffffffffffe31f90a527fffffffffc42e8c429,0x3ff2fcbf2fcbf283e0f94852140027e5f97c009124597e2507e2507c0507c0501224f9631203f2283f22807f1fc6007c651907f1c8a0f8fe328125281c5481a0,0x2a0a82a0a82a084210a484094840b4840948d09084290e139081fc481287e180481fffff290a4290a4ffffffffff214a4ffffffffff214a4ffffff97e5f97e5,0x1290152407e4701e49015201a4691801f194651fc7200c60803e9f8fe980d20bb2ec2108429084213ecfb18c63084214840c4310c43124484090818862a0a82a,0x22188621fc621886218c0310c02e0a82a0a82a0a82a0a82a086210b820481294a525000a99265f00245916518a4098c4000022501620902408c62d0241f03404,0x63282318b40507c0d010a5014a407e4701e450252070e0080ca08963f8b4310b62973925890310922971525f97e78c4270fe297393ffffff297f1886218c531,0x298c5b1887f168491884b1207f1384f1886310fc300c031081c04a4a5494002a64e97c0091645926318c5200000089405882409006e1a460038651946e1c80e,0x3e42cbe48c882fffff14e622108411ce2f8be48108297ff24a5294a5292fcbf4a529ffffff94bf4c6310c62188621fc621886218a82a0a82a0a82a0a82a08421,0xfffffe6ad4d039cc737ce429487318e5294b314c44210829cc5f388ff10be2f88473904439d24209c4209a220be2688e739482fcbf214e62212442484738882,0xe721045944519145f2fc502fc55354c7338e7324e737fe731cdf69cc521486ad4c729cc731cc6318e731cc7390e7294a5356a689ce6398a7290a5f94a521cc6,0x3e539ce6fc4e739be739a0739a62988a429053988e2388421088739ce41164590a73110b22964239c5ffffe29cc442948239c52296492944e2a44d1145f13447,0x21568a5ffcaa6a9884210d5a98e639be737cc73188739cc73fcbf29ab53108427c9f210e631fffffcd5a9884210e631cbff9527399c7399a639be63988739ce6,0x3ff04c5317d9f60bf39b45f308df11c4d134e2308c24d5a2755a239c44ab445ab45f68bf2fc8539899f97ff2118c2688b58d5a2fffff14e6267fec118c2f8bf5,0x1c238122f8040f88ff07d9f6144701c04108001184611ce2388e069c47308df17c1f0440701c0500000033e0ffc020181fffff011c0707c420004cffd8231840,0x5f003e2308c2fb4e2381a2f9846f8be0f80000019f07fe0100c0fffff1000267fec118c207fe0499c07192039c04314053100d688a088220283e6f8206f80e0,0xe611be2fb4e2388e2308c2fffff14e6267ffffb04630bffffc539899ffb04630bffffd33389d3389a7112671166711ce22cce28cce2fcce284ce200802fb3ec,0x3e2f9c47f88e73b44917c4d1118911584139224c93214e6267e5ffc84738a222ca32489294fd2914e6267dcc17ce7f8be2fa60948a5f74bf314da2fb3ec14e62,0x1ce49ab531ce6398e749ce6318c6398f139cc7314e973926ad4dfffffff9cc63c0e731cce3a5ce49ab5339ce71cc63b9ce74c531258960a7311ce9124e7f8842,0x539899f97ff211ce2725ce724539898e7304738a4e748e73fdae1385ffb84d1118511584125222ca228c8a273be2839c23b8ff31cc7334d5354c539cc7310e9,0xdfffffff9cc63a52949ab533beef9ce637ceefbbe939da639be639887398a7398e7314e7344e737ce7340e734c531258e60a73124e739d2210842388e24c9d2,0x4d17cbf289ad1108427c9f211a2fb4adfb62d6884630bffffc4d68884211a2fb60d68846308bff96a6a99294a4d5a992739cc739cc637cc731cdf3a52949ab5,0xa0880a0880a0000002140528260a83ffffe0cf8200fb1a00348529275acc05283ed135a221084689ad691a96b44e6b44d6888d6984610be2134461184717c47,0x93ad660ffc092100e21005201ad6fe6701e6407ca40101f8900407c9f040840240e61409601a069080290a46b5ad6900d236b3accf3280e0fce6004eb3acca0,0x12d689cd689ad115adffda238be7689a22b5a28b5a2fb5a2835a2f81a0fb484211a46900d6d6759cfe007e759d67f07c00000042008404c1507ffffb40069084,0x3ec4a52965eec21084f93e4f93e48108467dcc2fdc5689a2290a4691ad6b446118421084611845294a26b445214bf294a4118c2fffff135a2214a4118c2294a5,0xb02b8a97392e739c42948e739c5294b765d842108921084211242348427c8d210844b12c6318c21084393e4390844a52965eec2108421084f90a4f922421185,0x84fc484211c4f92042108427cbf2b4a52fcad2a5ce4a5294a484490852149f29ca529cbf2fca97393ffffe429491294b1294a929525294a4294a5214a52c0bf,0x1294fd304c13f4dd976248421084210844b1cc6318c21084495c965eec2108421185fb12e72597bb0842118e730ae714a42348427c8d21084f90e439084f9484,0x1cc118c277ddf4a5294908949085214894a53ffffe4294894a525294a4294a5214a52a5294bbeef90a523beef94a5290846a529fa5a92a53f49d274a5254c531,0x1ce035ad125ad4b5ad6892c4b05f6b5a26888d2b5a2308c26885f108e2f88e2688c2309294a44d689a22b62d6899ffffec118c24a52917dad689a2fb60d6899f,0x120481ad4b5a5b9005012e9bbaed001bf71e6e01c1f77e759d673002759d67101411014090380000017f83ff04c15041ce0400e7392e7392d001b773af3ad660,0x1a24b1cc135a2308c210842308c24b9c9135a267ffffb0463092e7244d6898e73046309ce739cd6b5a2235a22b5a2f88e2389a22b5a28b5a2735a2835a26b5a9,0x1f6d6759fe60f82759d6690240000017f83ff04c1502529fa52df801f6dfeebceb5983ee035ad72404ba405b901f99c079a405044110241f4c0104a4096b5ad,0x12d6a40d6a6e9bb7e0]) (hintWords 512 56 [0x203f428380905c2a140a07452290e85424147e074402010085f61d7d0843a2010080542a148a42e1509080401d7c8843a201005c2a14090803a1f0e8742a12,0xa8542a15218542a15288542a150941206150ac0a02140a05028140a0502e140a05028140905028142311a00461088486210a3fdfc170905c42430a0e08212,0xa8482a150a42c2a15850542a1584944870828c1c8651204182a150a8542a150a8542a150a8542e150a85424150a8542a150a85c2a150a9460a43288502415,0x1c118701f231003f120f91870150e94424140b9b0d640889a82a120905c2a14094421f0e231183a1d28c3618120b8542a150a8542a150a8542a150a9442a15,0x8f904d8418f104d641351a8546a8e9a8d441200a82e15094702f1b8d054de6c37c6630148b84a2d15209b08314209bc822a89c185446361ac8c46231188c46,0xa9003e2110080366a0f8842a20100844214351183a40100802e20200764d25208e02840231b0de46231188c46230e08c389248c2e15090524521359b0d720,0xace4a33828cde6d3528cd267270d90e64439894660432890e5f2e96c8e3b1389146230f28cb257012190dfb2a0eae03a170e88570219487650210e8484327,0xacf03a2a0e88454219d87674210ec90542a2007481100ec084221200a8541d0e86a4e2110900801d0e87c421d10080402093880406a0f8744220100742440,0x23100821228944a220105027e38209047014200804020101188c4623080402015048541d0e8482e20100483a41108744020101183a122311a7c409e884421a,0x2190c422123144a241090488c1d0e9443a46209048c5128850801d0ed14a220104b842468f4508c20101468943200e082411c10c86140ad082f4196918d66f,0xe9183a1d288748d1f8a918a2510e8743a1d20118824321d18a2512310675309411882412341e0afa7c9002812209042446219448c211090c4246361b08c40,0x8c91880201010482211087c86210f90c86411087c2e40154c97148a385c284110884424310884d812a28482f3b98ca62d088004828407d9048c51365188c1d,0xa944254fa70802b4d205308c209a118d66f2352c254a2005ca24328880406c361b0d82010049e01a20054a26f359bcd61528d24861210082661d0dbc08d20,0x87425f812200743a510e84aaf56090aa70b828904241d0e9443a6c201443a1d231188c46359188c380b8488015101442555aa056a617a9546a012289048651,0x17a4904833c9ccaa3417])) n62_cfg n62_l8 n62_len8 rfl (by decide +kernel)
def n62_x9 := toC16 n62_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len9 : 58 = n62_d9.length := by decide +kernel
def n62_d10 := [[FY,HN,JS,LP,ML,MV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l10 : LevelN true n62_T 10 n62_d10 :=
  levelStep_fast (nl := 58) (nx := n62_x9) (hintWords 512 56 [0x964ae55299449e4d259248e45219047e3d1d8e46e35198c45de0f0783c22d158a44e25118843e1d0d8642e15098441e0d058240e0501803fdfcfd7e3edf4f9,0x26531984be5d2d]) n62_cfg n62_l9 n62_len9 rfl (by decide +kernel)
def n62_x10 := toC16 n62_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len10 : 1 = n62_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_L : LowN true n62_R n62_T 11 :=
  lowSearch n62_B n62_l10 (by decide +kernel)

def raw : Nat := 1090698983550375270
def wit : Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.and, [4, 2]⟩, ⟨.and, [5, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [10, 6]⟩, ⟨.not, [11]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [14, 8]⟩, ⟨.and, [16, 9]⟩, ⟨.or, [17, 15]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n62_T) (V := 13) (p0 := 1) (p1 := 3) (p2 := 27) (p3 := 31)
    (by decide +kernel) (by decide +kernel) n62_B n62_L h hlt
end PEqualNP.Outside.V_meta_127816__k13
theorem PEqualNP.Outside.V_meta_127816__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1090698983550375270 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1090698983550375270 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127816__k13.upper, PEqualNP.Outside.V_meta_127816__k13.lower⟩
