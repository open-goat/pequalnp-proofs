import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127789__k13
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


def w0 : Nat := 0xcccccccc

def w1 : Nat := 0xff00ff00

def w2 : Nat := 0xffaaffaa

def w3 : Nat := 0xffff0000

def w4 : Nat := 0xcccc0000cccc

def w5 : Nat := 0xf0f00000f0f0

def w6 : Nat := 0xf4f40000f4f4

def w7 : Nat := 0xff000000ff00

def w8 : Nat := 0xfff00000fff0

def w9 : Nat := 0xffff00000000

def w10 : Nat := 0x33002200ff00aa

def w11 : Nat := 0x54545400545454

def w12 : Nat := 0x55005500500050

def w13 : Nat := 0xa8a8a800a8a8a8

def w14 : Nat := 0xaa00aa00aa00aa

def w15 : Nat := 0xaaaaaa00aaaaaa

def w16 : Nat := 0xcc00cc00cc00cc

def w17 : Nat := 0xcccccc00cccccc

def w18 : Nat := 0xee00ee00ee00ee

def w19 : Nat := 0xf000f000f000f0

def w20 : Nat := 0xf0f0f000f0f0f0

def w21 : Nat := 0xf300f000ff00f0

def w22 : Nat := 0xf300f200ff00fa

def w23 : Nat := 0xf4f4f400f4f4f4

def w24 : Nat := 0xf500f000f500f0

def w25 : Nat := 0xfa00fa00fa00fa

def w26 : Nat := 0xfafafa00fafafa

def w27 : Nat := 0xfc00fc00f000f0

def w28 : Nat := 0xfc00fc00fc00fc

def w29 : Nat := 0xfcfcfc00fcfcfc

def w30 : Nat := 0xff000000ff0000

def w31 : Nat := 0xff0000ffff0000

def w32 : Nat := 0xff00aa00ff00aa

def w33 : Nat := 0xff00cc00ff00cc

def w34 : Nat := 0xff00f000ff00f0

def w35 : Nat := 0xff00ff00000000

def w36 : Nat := 0xff00ff00f000f0

def w37 : Nat := 0xff00ff00ff0000

def w38 : Nat := 0x30302020f0f0a0a

def w39 : Nat := 0x33302220fff0aaa

def w40 : Nat := 0xa0a0a0a0a0a0a0a

def w41 : Nat := 0xc0c0c0c0c0c0c0c

def w42 : Nat := 0xf000f000f000f00

def w43 : Nat := 0xf00ff000f00ff00

def w44 : Nat := 0xf0a0a0a0f0a0a0a

def w45 : Nat := 0xf0a0f0a0f0a0f0a

def w46 : Nat := 0xf0c0c0c0f0c0c0c

def w47 : Nat := 0xf0c0f0c0f0c0f0c

def w48 : Nat := 0xf0f00000f0f0000

def w49 : Nat := 0xf0f0a0a0f0f0a0a

def w50 : Nat := 0xf0f0c0c0f0f0c0c

def w51 : Nat := 0xf0f0f000f0f0f00

def w52 : Nat := 0xf0f0f0f00000000

def w53 : Nat := 0xf0f0f0f05050000

def w54 : Nat := 0xf0f0f0f0f000f00

def w55 : Nat := 0xf0f0f0f0f0f0000

def w56 : Nat := 0x2222222222222222

def w57 : Nat := 0x22332222aaffaaaa

def w58 : Nat := 0x2a2a2a2a2a2a2a2a

def w59 : Nat := 0x30302020f0f0a0a0

def w60 : Nat := 0x3030303030303030

def w61 : Nat := 0x3232323232323232

def w62 : Nat := 0x33002200ff00aa00

def w63 : Nat := 0x3300330033003300

def w64 : Nat := 0x33003300ff00ff00

def w65 : Nat := 0x3333000033330000

def w66 : Nat := 0x33330000ffff0000

def w67 : Nat := 0x3333222233332222

def w68 : Nat := 0x33332222ffffaaaa

def w69 : Nat := 0x3333333300000000

def w70 : Nat := 0x3333333322222222

def w71 : Nat := 0x3333333330303030

def w72 : Nat := 0x3333333333003300

def w73 : Nat := 0x3333333333330000

def w74 : Nat := 0x33333333f0f0f0f0

def w75 : Nat := 0x4444444444444444

def w76 : Nat := 0x4c4c4c4c4c4c4c4c

def w77 : Nat := 0x5050505050505050

def w78 : Nat := 0x5500550055005500

def w79 : Nat := 0x5555000055550000

def w80 : Nat := 0x5555505055555050

def w81 : Nat := 0x5555550055555500

def w82 : Nat := 0x5555555500000000

def w83 : Nat := 0x5555555550505050

def w84 : Nat := 0x5555555555005500

def w85 : Nat := 0x5555555555550000

def w86 : Nat := 0x7733773355005500

def w87 : Nat := 0x8888888888888888

def w88 : Nat := 0x88cc88cc88cc88cc

def w89 : Nat := 0x8c8c8c8c8c8c8c8c

def w90 : Nat := 0xa0a0a0a0a0a0a0a0

def w91 : Nat := 0xa2a2a2a2a2a2a2a2

def w92 : Nat := 0xa8a8a8a8a8a8a8a8

def w93 : Nat := 0xaa00aa00aa00aa00

def w94 : Nat := 0xaa00ff00aa00ff00

def w95 : Nat := 0xaaaaaaaaaaaaaaaa

def w96 : Nat := 0xaaaaaaaaffaaffaa

def w97 : Nat := 0xaaaaaaaaffffaaaa

def w98 : Nat := 0xaaaaffaaaaaaffaa

def w99 : Nat := 0xaaaaffffa0a0f0f0

def w100 : Nat := 0xaaffaaaaaaffaaaa

def w101 : Nat := 0xafaaafaaafaaafaa

def w102 : Nat := 0xafafaaaaafafaaaa

def w103 : Nat := 0xb0b0b0b0b0b0b0b0

def w104 : Nat := 0xbbaaaaaaffaaaaaa

def w105 : Nat := 0xc0c0c0c0c0c0c0c0

def w106 : Nat := 0xc0c0d0d000005050

def w107 : Nat := 0xcc00cc00cc00cc00

def w108 : Nat := 0xcc00cc00ff00ff00

def w109 : Nat := 0xcc00dd0000005500

def w110 : Nat := 0xcc00ff000000ff00

def w111 : Nat := 0xcccc0000cccc0000

def w112 : Nat := 0xcccc8888cccc8888

def w113 : Nat := 0xcccccccc00000000

def w114 : Nat := 0xcccccccc0000cccc

def w115 : Nat := 0xcccccccc00cc00cc

def w116 : Nat := 0xcccccccc88888888

def w117 : Nat := 0xccccccccc0c0c0c0

def w118 : Nat := 0xcccccccccc00cc00

def w119 : Nat := 0xcccccccccccc0000

def w120 : Nat := 0xcccccccccccccccc

def w121 : Nat := 0xccccccccffccffcc

def w122 : Nat := 0xccccccccffffcccc

def w123 : Nat := 0xccccdddd00000000

def w124 : Nat := 0xccccffff00000000

def w125 : Nat := 0xccccffff0000f0f0

def w126 : Nat := 0xccffcccc00ff0000

def w127 : Nat := 0xcfcccfcc0f000f00

def w128 : Nat := 0xcfcfcccc0f0f0000

def w129 : Nat := 0xdcdcdcdcdcdcdcdc

def w130 : Nat := 0xddccddcc55005500

def w131 : Nat := 0xddccddccddccddcc

def w132 : Nat := 0xeaeaeaeaeaeaeaea

def w133 : Nat := 0xecececececececec

def w134 : Nat := 0xeeeeeeeeeeeeeeee

def w135 : Nat := 0xf000f000f000f000

def w136 : Nat := 0xf000ff00f000ff00

def w137 : Nat := 0xf030f030f030f030

def w138 : Nat := 0xf0c0f0d0f000f050

def w139 : Nat := 0xf0f00000f0f00000

def w140 : Nat := 0xf0f0f0f0f0f0f0f0

def w141 : Nat := 0xf0f0f0f0fffff0f0

def w142 : Nat := 0xf0f0fffff0f0f0f0

def w143 : Nat := 0xf0f3f0f2f0fff0fa

def w144 : Nat := 0xf0f8f8f8f0f8f8f8

def w145 : Nat := 0xf0faf0faf0faf0fa

def w146 : Nat := 0xf0fcf0fcf0fcf0fc

def w147 : Nat := 0xf0fcfcfcf0fcfcfc

def w148 : Nat := 0xf0fff0f0f0fff0f0

def w149 : Nat := 0xf0fff0faf0fff0fa

def w150 : Nat := 0xf0fff0fff0f0f0f0

def w151 : Nat := 0xf0fff0fff0fff0f0

def w152 : Nat := 0xf2f2f2f2f2f2f2f2

def w153 : Nat := 0xf300f000ff00f000

def w154 : Nat := 0xf300f200ff00fa00

def w155 : Nat := 0xf333f222fffffaaa

def w156 : Nat := 0xf3f3f0f0f3f3f0f0

def w157 : Nat := 0xf3f3f0f0fffff0f0

def w158 : Nat := 0xf3f3f2f2fffffafa

def w159 : Nat := 0xf3f3f3f3f0f0f0f0

def w160 : Nat := 0xf444f444f444f444

def w161 : Nat := 0xf4f40000f4f40000

def w162 : Nat := 0xf4f44444f4f44444

def w163 : Nat := 0xf4f4f4f4f4f4f4f4

def w164 : Nat := 0xf500f000f500f000

def w165 : Nat := 0xf5f5f0f0f5f5f0f0

def w166 : Nat := 0xf5f5f5f5f0f0f0f0

def w167 : Nat := 0xfaaafaaafaaafaaa

def w168 : Nat := 0xfafafafafafafafa

def w169 : Nat := 0xfcfcfcfcf0f0f0f0

def w170 : Nat := 0xfcfcfcfcfcfcfcfc

def w171 : Nat := 0xfefefefefefefefe

def w172 : Nat := 0xff000000ff000000

def w173 : Nat := 0xff000b00ff000b00

def w174 : Nat := 0xff00aa00ff00aa00

def w175 : Nat := 0xff00f000ff00f000

def w176 : Nat := 0xff00ff0000000000

def w177 : Nat := 0xff00ff00ff00ff00

def w178 : Nat := 0xff00ff00ffffff00

def w179 : Nat := 0xff00fff0ff00fff0

def w180 : Nat := 0xff00ffffff00ff00

def w181 : Nat := 0xff03ff02ff0fff0a

def w182 : Nat := 0xff0c0c0cff0c0c0c

def w183 : Nat := 0xff0cff0cff0cff0c

def w184 : Nat := 0xff0eff0eff0eff0e

def w185 : Nat := 0xff0f0000ff0f0000

def w186 : Nat := 0xff0fff00ff0fff00

def w187 : Nat := 0xff0fff0fff00ff00

def w188 : Nat := 0xff33ff00ff33ff00

def w189 : Nat := 0xff33ff00ffffff00

def w190 : Nat := 0xff33ff22ffffffaa

def w191 : Nat := 0xff33ff33ff00ff00

def w192 : Nat := 0xff444444ff444444

def w193 : Nat := 0xff555555ff000000

def w194 : Nat := 0xff55ff00ff55ff00

def w195 : Nat := 0xff55ff55ff00ff00

def w196 : Nat := 0xffaaaaaaffaaaaaa

def w197 : Nat := 0xffaaffaaf0a0f0a0

def w198 : Nat := 0xffaaffaaffaa0000

def w199 : Nat := 0xffaaffaaffaaffaa

def w200 : Nat := 0xffccccccff000000

def w201 : Nat := 0xffccccccffcccccc

def w202 : Nat := 0xffccffccff00ff00

def w203 : Nat := 0xffccffccffccffcc

def w204 : Nat := 0xfff0f0f0fff0f0f0

def w205 : Nat := 0xfff0ff00fff0ff00

def w206 : Nat := 0xfff0fff0fff0fff0

def w207 : Nat := 0xfffafffafffafffa

def w208 : Nat := 0xffff000000000000

def w209 : Nat := 0xffff0000ffff0000

def w210 : Nat := 0xffff00f0ffff00f0

def w211 : Nat := 0xffff0f00ffff0f00

def w212 : Nat := 0xffffaaaaffffaaaa

def w213 : Nat := 0xffffccccffff0000

def w214 : Nat := 0xffffccccffffcccc

def w215 : Nat := 0xfffff000fffff000

def w216 : Nat := 0xfffff0f0fffff0f0

def w217 : Nat := 0xffffff00ffff0000

def w218 : Nat := 0xffffff00ffffff00

def w219 : Nat := 0xffffffff00000000

def w220 : Nat := 0xffffffff33330000

def w221 : Nat := 0xffffffff55550000

def w222 : Nat := 0xffffffffaaaaaaaa

def w223 : Nat := 0xffffffffcccccccc

def w224 : Nat := 0xfffffffff0f0f0f0

def w225 : Nat := 0xffffffffff00ff00

def w226 : Nat := 0xffffffffffff0000

def n3_T : Nat := 0x1818181818181818
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := []
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by simp [n3_Z]
def n3_C : List (Nat × List (Nat × Nat × Nat)) := []
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t :=
  mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [8,16]
def n3_QM : List Nat := [1,2,4,32,64,0x80]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 0 0 63 2 6 64 65 0xfff n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_d2_0 : List (List Nat) := [[w87,w134,w140],[w95,w120,w152],[w95,w103,w120],[w95,w133,w140],[w58,w120,w140],[w92,w120,w140],[w61,w95,w140],[w40,w77,w120]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l2_0 : LevelN true n3_T 2 n3_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n3_cfg (LevelN_nil true n3_T 1) rfl rfl (by decide +kernel)
def n3_d2 : List (List Nat) := n3_d2_0
theorem n3_l2 : LevelN true n3_T 2 n3_d2 := n3_l2_0
def n3_x2 := toC16 n3_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len2 : 8 = n3_d2.length := by decide +kernel
def n3_d3_0 : List (List Nat) := [[w87,w95,w120,w140],[w95,w120,w134,w140],[w56,w95,w120,w140],[w90,w95,w120,w140],[w95,w120,w140,w168],[w40,w95,w120,w140],[w60,w95,w120,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3_0 : LevelN true n3_T 3 n3_d3_0 :=
  levelStep_fast (nl := 8) (nx := n3_x2) (hintWords 16 16 [0xf76dc3a100]) n3_cfg n3_l2 n3_len2 rfl (by decide +kernel)
def n3_d3 : List (List Nat) := n3_d3_0
theorem n3_l3 : LevelN true n3_T 3 n3_d3 := n3_l3_0
def n3_x3 := toC16 n3_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len3 : 7 = n3_d3.length := by decide +kernel
def n3_d4_0 : List (List Nat) := [[w95,w120,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l4_0 : LevelN true n3_T 4 n3_d4_0 :=
  levelStep_fast (nl := 7) (nx := n3_x3) (hintWords 16 16 [0x6cbad5439210]) n3_cfg n3_l3 n3_len3 rfl (by decide +kernel)
def n3_d4 : List (List Nat) := n3_d4_0
theorem n3_l4 : LevelN true n3_T 4 n3_d4 := n3_l4_0
def n3_x4 := toC16 n3_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len4 : 1 = n3_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 5 :=
  lowSearch n3_B n3_l4 (by decide +kernel)

def n6_T : Nat := 0x2e2e2e2e2e2e2e2e
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,4,8,32]
def n6_QM : List Nat := [1,16,64,0x80]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 15 4 4 16 0x1111 0xffff n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_d2_0 : List (List Nat) := [[w95,w120,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l2_0 : LevelN true n6_T 2 n6_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n6_cfg (LevelN_nil true n6_T 1) rfl rfl (by decide +kernel)
def n6_d2 : List (List Nat) := n6_d2_0
theorem n6_l2 : LevelN true n6_T 2 n6_d2 := n6_l2_0
def n6_x2 := toC16 n6_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len2 : 1 = n6_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 3 :=
  lowSearch n6_B n6_l2 (by decide +kernel)

def n7_T : Nat := 0xacacacacacacacac
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := []
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by simp [n7_Z]
def n7_C : List (Nat × List (Nat × Nat × Nat)) := []
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [4,8,32,0x80]
def n7_QM : List Nat := [1,2,16,64]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 0 0 15 4 4 16 0x1111 0xffff n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_d2_0 : List (List Nat) := [[w95,w120,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l2_0 : LevelN true n7_T 2 n7_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n7_cfg (LevelN_nil true n7_T 1) rfl rfl (by decide +kernel)
def n7_d2 : List (List Nat) := n7_d2_0
theorem n7_l2 : LevelN true n7_T 2 n7_d2 := n7_l2_0
def n7_x2 := toC16 n7_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len2 : 1 = n7_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 3 :=
  lowSearch n7_B n7_l2 (by decide +kernel)

def n8_T : Nat := 0x88b888b888b888b8
def n8_R : List Nat := [0,1,2,3]
def n8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s0 : SliceProp true n8_R n8_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n8_B n6_B n6_L (by decide +kernel)
def n8_Z : List SliceD := [(0xf0f0,3,[3,1,0],true)]
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by
  simp only [n8_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n8_s0
def n8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [8,16,32,0x80,0x800,0x8000]
def n8_QM : List Nat := [1,2,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_d3_0 : List (List Nat) := [[w95,w120,w140,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3_0 : LevelN true n8_T 3 n8_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n8_cfg (LevelN_nil true n8_T 2) rfl rfl (by decide +kernel)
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

def n10_T : Nat := 0x3ca03ca03ca03ca
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s0 : SliceProp true n10_R n10_T (0x5555,5,[1,2,3],false) :=
  mkSlice (w := 0) n10_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s1 : SliceProp true n10_R n10_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n10_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s2 : SliceProp true n10_R n10_T (0xf0f,3,[0,3,1],false) :=
  mkSlice (w := 0) n10_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s3 : SliceProp true n10_R n10_T (0xff,3,[1,0,2],false) :=
  mkSlice (w := 0) n10_B n7_B n7_L (by decide +kernel)
def n10_Z : List SliceD := [(0x5555,5,[1,2,3],false),(0xaaaa,3,[3,2,1],true),(0xf0f,3,[0,3,1],false),(0xff,3,[1,0,2],false)]
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by
  simp only [n10_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n10_s0
  · exact n10_s1
  · exact n10_s2
  · exact n10_s3
def n10_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)])]
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[],[1,3,6,7,8,9],[0,2,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [2,8,64,0x80,0x100,0x200]
def n10_QM : List Nat := [1,4,16,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n10_C16 := toC16 n10_t.cuts
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 9 9 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_d5_0 : List (List Nat) := [[w95,w120,w140,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l5_0 : LevelN true n10_T 5 n10_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x333020333010303,0x218127621541]) n10_cfg (LevelN_nil true n10_T 4) rfl rfl (by decide +kernel)
def n10_d5 : List (List Nat) := n10_d5_0
theorem n10_l5 : LevelN true n10_T 5 n10_d5 := n10_l5_0
def n10_x5 := toC16 n10_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len5 : 1 = n10_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 6 :=
  lowSearch n10_B n10_l5 (by decide +kernel)

def n12_T : Nat := 0xbea0bea0bea0bea
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s0 : SliceProp true n12_R n12_T (0x5555,5,[1,2,3],false) :=
  mkSlice (w := 0) n12_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s1 : SliceProp true n12_R n12_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n12_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s2 : SliceProp true n12_R n12_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n12_B n6_B n6_L (by decide +kernel)
def n12_Z : List SliceD := [(0x5555,5,[1,2,3],false),(0x3333,3,[0,3,2],false),(0xcccc,3,[0,2,3],false)]
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n12_s0
  · exact n12_s1
  · exact n12_s2
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[],[1,3,5,6,7,8,9,11],[0,2,4,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,8,32,64,0x80,0x100,0x200,0x800]
def n12_QM : List Nat := [1,4,16,0x400,0x1000,0x2000,0x4000,0x8000]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 7 7 255 8 8 256 0x101010101010101 0xffffffffffffffff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_d5_0 : List (List Nat) := [[w95,w120,w140,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l5_0 : LevelN true n12_T 5 n12_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x1041052492491081,0x6b18]) n12_cfg (LevelN_nil true n12_T 4) rfl rfl (by decide +kernel)
def n12_d5 : List (List Nat) := n12_d5_0
theorem n12_l5 : LevelN true n12_T 5 n12_d5 := n12_l5_0
def n12_x5 := toC16 n12_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len5 : 1 = n12_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 6 :=
  lowSearch n12_B n12_l5 (by decide +kernel)

def n14_T : Nat := 0x8f808f808f808f8
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s0 : SliceProp true n14_R n14_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n14_B n6_B n6_L (by decide +kernel)
def n14_Z : List SliceD := [(0xaaaa,3,[1,2,3],false)]
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by
  simp only [n14_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n14_s0
def n14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [8,16,32,64,0x80,0x800]
def n14_QM : List Nat := [1,2,4,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_d3_0 : List (List Nat) := [[w95,w120,w140,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l3_0 : LevelN true n14_T 3 n14_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n14_cfg (LevelN_nil true n14_T 2) rfl rfl (by decide +kernel)
def n14_d3 : List (List Nat) := n14_d3_0
theorem n14_l3 : LevelN true n14_T 3 n14_d3 := n14_l3_0
def n14_x3 := toC16 n14_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len3 : 1 = n14_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 4 :=
  lowSearch n14_B n14_l3 (by decide +kernel)

def n17_T : Nat := 0x88fa88fa88fa88fa
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := []
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by simp [n17_Z]
def n17_C : List (Nat × List (Nat × Nat × Nat)) := []
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,8,16,32,64,0x80,0x800,0x8000]
def n17_QM : List Nat := [1,4,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_d3_0 : List (List Nat) := [[w95,w120,w140,w177]]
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

def n18_T : Nat := 0xeacaeacaeacaeaca
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
def n18_Z : List SliceD := []
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by simp [n18_Z]
def n18_C : List (Nat × List (Nat × Nat × Nat)) := []
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [2,8,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n18_QM : List Nat := [1,4,16,32,0x100,0x400,0x1000]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_d3_0 : List (List Nat) := [[w95,w120,w140,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l3_0 : LevelN true n18_T 3 n18_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n18_cfg (LevelN_nil true n18_T 2) rfl rfl (by decide +kernel)
def n18_d3 : List (List Nat) := n18_d3_0
theorem n18_l3 : LevelN true n18_T 3 n18_d3 := n18_l3_0
def n18_x3 := toC16 n18_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len3 : 1 = n18_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 4 :=
  lowSearch n18_B n18_l3 (by decide +kernel)

def n20_T : Nat := 0x8ffa8a008ffa8a
def n20_R : List Nat := [0,1,2,3,4]
def n20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,4,12),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s0 : SliceProp true n20_R n20_T (0x11111111,5,[2,3,4],false) :=
  mkSlice (w := 0) n20_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s1 : SliceProp true n20_R n20_T (0xaaaaaaaa,4,[4,3,2,1],true) :=
  mkSlice (w := 1) n20_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s2 : SliceProp true n20_R n20_T (0x33333333,6,[0,3,2,4],false) :=
  mkSlice (w := 0) n20_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s3 : SliceProp true n20_R n20_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n20_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s4 : SliceProp true n20_R n20_T (0x3030303,3,[0,4,3],false) :=
  mkSlice (w := 0) n20_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s5 : SliceProp true n20_R n20_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n20_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s6 : SliceProp true n20_R n20_T (0xff00ff,4,[0,1,4,2],false) :=
  mkSlice (w := 0) n20_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s7 : SliceProp true n20_R n20_T (0xffff,4,[0,3,2,1],false) :=
  mkSlice (w := 0) n20_B n18_B n18_L (by decide +kernel)
def n20_Z : List SliceD := [(0x11111111,5,[2,3,4],false),(0xaaaaaaaa,4,[4,3,2,1],true),(0x33333333,6,[0,3,2,4],false),(0xcccccccc,6,[0,2,3,4],false),(0x3030303,3,[0,4,3],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff,4,[0,1,4,2],false),(0xffff,4,[0,3,2,1],false)]
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n20_s0
  · exact n20_s1
  · exact n20_s2
  · exact n20_s3
  · exact n20_s4
  · exact n20_s5
  · exact n20_s6
  · exact n20_s7
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(5,[]),(6,[]),(4,[]),(3,[]),(7,[]),(3,[(1,2,3)]),(2,[]),(0,[]),(3,[(0,1,2)]),(2,[(1,1,2)]),(3,[(1,1,2)]),(0,[(1,0,1)]),(3,[(2,1,2),(1,3,4)]),(3,[(2,1,2),(2,3,4)]),(3,[(2,1,2)]),(0,[(2,0,1)]),(2,[(2,1,2)]),(3,[(3,1,2)]),(3,[(0,1,3)]),(2,[(1,2,3)]),(3,[(1,1,3)]),(2,[(1,2,3),(0,1,4)]),(3,[(1,1,3),(0,2,4)]),(3,[(1,1,3),(3,2,4)]),(2,[(1,2,3),(3,1,4)]),(3,[(2,1,3)]),(3,[(3,1,3),(1,0,4)]),(2,[(3,2,3),(1,0,4)]),(2,[(3,2,3)]),(3,[(3,1,3)]),(2,[(0,1,3)]),(3,[(0,2,3)]),(2,[(0,1,3),(1,0,4)]),(3,[(0,2,3),(1,0,4)]),(0,[(0,1,2)]),(2,[(0,1,3),(1,2,4)]),(3,[(0,2,3),(1,1,4)]),(3,[(0,2,3),(2,1,4)]),(2,[(1,1,3)]),(2,[(2,1,3)]),(3,[(2,2,3)]),(0,[(2,1,2)]),(2,[(3,1,3)]),(3,[(3,2,3)])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[[]],[1,3,7,9,11,12,13,14,15,16,17,18,19,23],[0,2,4,5,6,8,10,20,21,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [2,8,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x800000]
def n20_QM : List Nat := [1,4,16,32,64,0x100,0x400,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 45 45 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_d4_0 : List (List Nat) := [[w95,w120,w140,w172,w210],[w34,w95,w120,w140,w210],[w19,w95,w120,w172,w216],[w34,w95,w120,w140,w172],[w7,w102,w120,w140,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l4_0 : LevelN true n20_T 4 n20_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n20_cfg (LevelN_nil true n20_T 3) rfl rfl (by decide +kernel)
def n20_d4 : List (List Nat) := n20_d4_0
theorem n20_l4 : LevelN true n20_T 4 n20_d4 := n20_l4_0
def n20_x4 := toC16 n20_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len4 : 5 = n20_d4.length := by decide +kernel
def n20_d5_0 : List (List Nat) := [[w120,w140,w167,w177,w209],[w95,w120,w140,w177,w209,w215],[w30,w95,w120,w135,w140,w209],[w5,w95,w120,w177,w206,w209],[w8,w95,w120,w140,w177,w209],[w95,w120,w140,w177,w209,w210],[w95,w120,w140,w177,w210],[w95,w120,w140,w177,w185],[w19,w95,w120,w177,w209,w216],[w19,w95,w120,w140,w172,w209],[w19,w30,w95,w120,w140,w209],[w95,w120,w140,w177,w209,w211]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l5_0 : LevelN true n20_T 5 n20_d5_0 :=
  levelStep_fast (nl := 5) (nx := n20_x4) (hintWords 64 10 [0xc10820820000c3,0xc33430cd0c1b44,0x3830c514e0eeb4d,0x6d0af143143143,0x6f]) n20_cfg n20_l4 n20_len4 rfl (by decide +kernel)
def n20_d5_1 : List (List Nat) := [[w95,w120,w140,w177,w205,w209],[w95,w120,w140,w172,w177,w216],[w7,w95,w120,w140,w177,w216],[w95,w120,w140,w175,w209],[w34,w95,w120,w140,w177,w209],[w34,w95,w120,w140,w209],[w95,w120,w140,w177,w179,w209],[w102,w120,w140,w177,w209],[w95,w120,w140,w177,w186,w209],[w7,w48,w95,w120,w140,w177],[w120,w140,w177,w196,w209],[w95,w120,w177,w204,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l5_1 : LevelN true n20_T 5 n20_d5_1 :=
  levelStep_fast (nl := 5) (nx := n20_x4) (hintWords 64 10 [0x42097583c2f0c3,0x6580c40c2042081,0x1058670b98670,0xc313115c6c1040,0xa59000020a2871,0x1041042]) n20_cfg n20_l4 n20_len4 rfl (by decide +kernel)
def n20_d5_2 : List (List Nat) := [[w20,w95,w120,w177,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l5_2 : LevelN true n20_T 5 n20_d5_2 :=
  levelStep_fast (nl := 5) (nx := n20_x4) (hintWords 64 10 [0x829830c30c3]) n20_cfg n20_l4 n20_len4 rfl (by decide +kernel)
def n20_d5 : List (List Nat) := (n20_d5_0 ++ (n20_d5_1 ++ n20_d5_2))
theorem n20_l5 : LevelN true n20_T 5 n20_d5 := (LevelN_append n20_l5_0 (LevelN_append n20_l5_1 n20_l5_2))
def n20_x5 := toC16 n20_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len5 : 25 = n20_d5.length := by decide +kernel
def n20_d6_0 : List (List Nat) := [[w95,w120,w135,w140,w177,w209],[w95,w120,w140,w177,w206,w209],[w19,w95,w120,w140,w177,w209],[w42,w95,w120,w140,w177,w209],[w95,w120,w139,w140,w177,w209],[w95,w120,w140,w177,w209,w216],[w5,w95,w120,w140,w177,w209],[w48,w95,w120,w140,w177,w209],[w95,w120,w140,w172,w177,w209],[w95,w120,w140,w177,w209,w218],[w7,w95,w120,w140,w177,w209],[w30,w95,w120,w140,w177,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l6_0 : LevelN true n20_T 6 n20_d6_0 :=
  levelStep_fast (nl := 25) (nx := n20_x5) (hintWords 128 9 [0x804216820008483,0x20e08184040c100,0x202041820408183,0x2f0404102021412e,0x10004008180458a,0x402043810628581,0x102040810404201,0x6058810a041b0,0x4060c187060c400,0x33640c1810208103,0x306407836814183,0x36a08081040c783,0x402044000005bb6,0x202040870604084,0x202049110a05c01,0x64c1820204082,0x13060c183060c008,0x102081b9040c183,0x10020a94020c281,0x10e041942a04080,0x10a05a810804201,0x1780413b7404081,0xc0837c05e81,0x3f040c183060c188,0x1a060cd030204103,0x10214081060d803,0x402044080202000,0x4102040870604084,0x1e0204f1d0604101,0x203f08285020409d,0x2300201088608002,0x206101040480f85,0x388080820408107,0x20415d360406282,0x80c9c1020a08282,0x4069c3064e00400,0x20a08083020c203,0x800001020414285,0x20e0c1020810102,0x295018102040c081,0x284ec10252a152a,0x406200000a14102,0x20c14181020c185,0x375ead62c56b1582,0xa08282]) n20_cfg n20_l5 n20_len5 rfl (by decide +kernel)
def n20_d6 : List (List Nat) := n20_d6_0
theorem n20_l6 : LevelN true n20_T 6 n20_d6 := n20_l6_0
def n20_x6 := toC16 n20_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len6 : 12 = n20_d6.length := by decide +kernel
def n20_d7_0 : List (List Nat) := [[w95,w120,w140,w177,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l7_0 : LevelN true n20_T 7 n20_d7_0 :=
  levelStep_fast (nl := 12) (nx := n20_x6) (hintWords 64 10 [0x2082081041041c4,0x1c4208208208208,0x107104104104104,0xcb1c2fbad104104,0xe37db5d33]) n20_cfg n20_l6 n20_len6 rfl (by decide +kernel)
def n20_d7 : List (List Nat) := n20_d7_0
theorem n20_l7 : LevelN true n20_T 7 n20_d7 := n20_l7_0
def n20_x7 := toC16 n20_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len7 : 1 = n20_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 8 :=
  lowSearch n20_B n20_l7 (by decide +kernel)

def n23_T : Nat := 0xefe0efe0efe0efe
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s0 : SliceProp true n23_R n23_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n23_B n6_B n6_L (by decide +kernel)
def n23_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n23_s0
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800]
def n23_QM : List Nat := [1,0x100,0x1000,0x2000,0x4000,0x8000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_d3_0 : List (List Nat) := [[w95,w120,w140,w177]]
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

def n26_T : Nat := 0xeefaeefaeefaeefa
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := []
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by simp [n26_Z]
def n26_C : List (Nat × List (Nat × Nat × Nat)) := []
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n26_QM : List Nat := [1,4,0x100,0x1000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_d3_0 : List (List Nat) := [[w95,w120,w140,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l3_0 : LevelN true n26_T 3 n26_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n26_cfg (LevelN_nil true n26_T 2) rfl rfl (by decide +kernel)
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

def n29_T : Nat := 0x3e3e3e3e3e3e3e3e
def n29_R : List Nat := [0,1,2]
def n29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := []
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by simp [n29_Z]
def n29_C : List (Nat × List (Nat × Nat × Nat)) := []
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [2,4,8,16,32]
def n29_QM : List Nat := [1,64,0x80]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 0 0 7 5 3 8 0x1249 0x7fff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_d1_0 : List (List Nat) := [[w120,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l1_0 : LevelN true n29_T 1 n29_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n29_cfg (LevelN_nil true n29_T 0) rfl rfl (by decide +kernel)
def n29_d1 : List (List Nat) := n29_d1_0
theorem n29_l1 : LevelN true n29_T 1 n29_d1 := n29_l1_0
def n29_x1 := toC16 n29_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len1 : 1 = n29_d1.length := by decide +kernel
def n29_d2_0 : List (List Nat) := [[w120,w134,w140],[w40,w120,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l2_0 : LevelN true n29_T 2 n29_d2_0 :=
  levelStep_fast (nl := 1) (nx := n29_x1) (hintWords 2 64 [1]) n29_cfg n29_l1 n29_len1 rfl (by decide +kernel)
def n29_d2 : List (List Nat) := n29_d2_0
theorem n29_l2 : LevelN true n29_T 2 n29_d2 := n29_l2_0
def n29_x2 := toC16 n29_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len2 : 2 = n29_d2.length := by decide +kernel
def n29_d3_0 : List (List Nat) := [[w95,w120,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3_0 : LevelN true n29_T 3 n29_d3_0 :=
  levelStep_fast (nl := 2) (nx := n29_x2) (hintWords 4 32 [0x6c]) n29_cfg n29_l2 n29_len2 rfl (by decide +kernel)
def n29_d3 : List (List Nat) := n29_d3_0
theorem n29_l3 : LevelN true n29_T 3 n29_d3 := n29_l3_0
def n29_x3 := toC16 n29_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len3 : 1 = n29_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 4 :=
  lowSearch n29_B n29_l3 (by decide +kernel)

def n30_T : Nat := 0x606060606060606
def n30_R : List Nat := [0,1,2]
def n30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
def n30_Z : List SliceD := []
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by simp [n30_Z]
def n30_C : List (Nat × List (Nat × Nat × Nat)) := []
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [2,4]
def n30_QM : List Nat := [1,8,16,32,64,0x80]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 0 0 63 2 6 64 65 0xfff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_d1_0 : List (List Nat) := [[w168,w170],[w40,w41]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l1_0 : LevelN true n30_T 1 n30_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n30_cfg (LevelN_nil true n30_T 0) rfl rfl (by decide +kernel)
def n30_d1 : List (List Nat) := n30_d1_0
theorem n30_l1 : LevelN true n30_T 1 n30_d1 := n30_l1_0
def n30_x1 := toC16 n30_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len1 : 2 = n30_d1.length := by decide +kernel
def n30_d2_0 : List (List Nat) := [[w95,w140,w170],[w40,w120,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l2_0 : LevelN true n30_T 2 n30_d2_0 :=
  levelStep_fast (nl := 2) (nx := n30_x1) (hintWords 2 64 [2]) n30_cfg n30_l1 n30_len1 rfl (by decide +kernel)
def n30_d2 : List (List Nat) := n30_d2_0
theorem n30_l2 : LevelN true n30_T 2 n30_d2 := n30_l2_0
def n30_x2 := toC16 n30_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len2 : 2 = n30_d2.length := by decide +kernel
def n30_d3_0 : List (List Nat) := [[w95,w120,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l3_0 : LevelN true n30_T 3 n30_d3_0 :=
  levelStep_fast (nl := 2) (nx := n30_x2) (hintWords 4 32 [0xc6]) n30_cfg n30_l2 n30_len2 rfl (by decide +kernel)
def n30_d3 : List (List Nat) := n30_d3_0
theorem n30_l3 : LevelN true n30_T 3 n30_d3 := n30_l3_0
def n30_x3 := toC16 n30_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len3 : 1 = n30_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 4 :=
  lowSearch n30_B n30_l3 (by decide +kernel)

def n31_T : Nat := 0x676067606760676
def n31_R : List Nat := [0,1,2,3]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s0 : SliceProp true n31_R n31_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n31_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s1 : SliceProp true n31_R n31_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n31_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s2 : SliceProp true n31_R n31_T (0xff,4,[2,0,1],false) :=
  mkSlice (w := 0) n31_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s3 : SliceProp true n31_R n31_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n31_B n30_B n30_L (by decide +kernel)
def n31_Z : List SliceD := [(0x5555,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xff,4,[2,0,1],false),(0xff00,4,[0,1,2],false)]
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n31_s0
  · exact n31_s1
  · exact n31_s2
  · exact n31_s3
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(1,[]),(2,[(1,0,1)]),(2,[]),(2,[(2,0,1),(1,2,3)]),(2,[(2,0,2)])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[[],[0]],[1,2,4,5,6,9,10],[0,3,7,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,4,16,32,64,0x200,0x400]
def n31_QM : List Nat := [1,8,0x80,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 7 7 511 7 9 512 0x40201008040201 0x7fffffffffffffff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_d3_0 : List (List Nat) := [[w95,w129,w140,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l3_0 : LevelN true n31_T 3 n31_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [5]) n31_cfg (LevelN_nil true n31_T 2) rfl rfl (by decide +kernel)
def n31_d3 : List (List Nat) := n31_d3_0
theorem n31_l3 : LevelN true n31_T 3 n31_d3 := n31_l3_0
def n31_x3 := toC16 n31_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len3 : 1 = n31_d3.length := by decide +kernel
def n31_d4_0 : List (List Nat) := [[w95,w120,w134,w140,w177],[w95,w120,w140,w168,w177],[w60,w95,w120,w140,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l4_0 : LevelN true n31_T 4 n31_d4_0 :=
  levelStep_fast (nl := 1) (nx := n31_x3) (hintWords 16 16 [0x6180431]) n31_cfg n31_l3 n31_len3 rfl (by decide +kernel)
def n31_d4 : List (List Nat) := n31_d4_0
theorem n31_l4 : LevelN true n31_T 4 n31_d4 := n31_l4_0
def n31_x4 := toC16 n31_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len4 : 3 = n31_d4.length := by decide +kernel
def n31_d5_0 : List (List Nat) := [[w95,w120,w140,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l5_0 : LevelN true n31_T 5 n31_d5_0 :=
  levelStep_fast (nl := 3) (nx := n31_x4) (hintWords 16 16 [0x92b20101c1812171,0x400202]) n31_cfg n31_l4 n31_len4 rfl (by decide +kernel)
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

def n32_T : Nat := 0x9898989898989898
def n32_R : List Nat := [0,1,2]
def n32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := []
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by simp [n32_Z]
def n32_C : List (Nat × List (Nat × Nat × Nat)) := []
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [8,16,0x80]
def n32_QM : List Nat := [1,2,4,32,64]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 0 0 31 3 5 32 0x421 0x7fff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_d1_0 : List (List Nat) := [[w61,w95]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l1_0 : LevelN true n32_T 1 n32_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n32_cfg (LevelN_nil true n32_T 0) rfl rfl (by decide +kernel)
def n32_d1 : List (List Nat) := n32_d1_0
theorem n32_l1 : LevelN true n32_T 1 n32_d1 := n32_l1_0
def n32_x1 := toC16 n32_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len1 : 1 = n32_d1.length := by decide +kernel
def n32_d2_0 : List (List Nat) := [[w95,w120,w168],[w60,w95,w120]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l2_0 : LevelN true n32_T 2 n32_d2_0 :=
  levelStep_fast (nl := 1) (nx := n32_x1) (hintWords 2 64 [0]) n32_cfg n32_l1 n32_len1 rfl (by decide +kernel)
def n32_d2 : List (List Nat) := n32_d2_0
theorem n32_l2 : LevelN true n32_T 2 n32_d2 := n32_l2_0
def n32_x2 := toC16 n32_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len2 : 2 = n32_d2.length := by decide +kernel
def n32_d3_0 : List (List Nat) := [[w95,w120,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l3_0 : LevelN true n32_T 3 n32_d3_0 :=
  levelStep_fast (nl := 2) (nx := n32_x2) (hintWords 4 32 [0x6c]) n32_cfg n32_l2 n32_len2 rfl (by decide +kernel)
def n32_d3 : List (List Nat) := n32_d3_0
theorem n32_l3 : LevelN true n32_T 3 n32_d3 := n32_l3_0
def n32_x3 := toC16 n32_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len3 : 1 = n32_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 4 :=
  lowSearch n32_B n32_l3 (by decide +kernel)

def n33_T : Nat := 0xff20ff20ff20ff2
def n33_R : List Nat := [0,1,2,3]
def n33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0xaaaa,4,[2,3,1],true) :=
  mkSlice (w := 1) n33_B n32_B n32_L (by decide +kernel)
def n33_Z : List SliceD := [(0xaaaa,4,[2,3,1],true)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n33_s0
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[],[1,4,5,6,7,8,9,10,11],[0,2,3,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [2,16,32,64,0x80,0x100,0x200,0x400,0x800]
def n33_QM : List Nat := [1,4,8,0x1000,0x2000,0x4000,0x8000]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_d4_0 : List (List Nat) := [[w95,w120,w140,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4_0 : LevelN true n33_T 4 n33_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n33_cfg (LevelN_nil true n33_T 3) rfl rfl (by decide +kernel)
def n33_d4 : List (List Nat) := n33_d4_0
theorem n33_l4 : LevelN true n33_T 4 n33_d4 := n33_l4_0
def n33_x4 := toC16 n33_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len4 : 1 = n33_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 5 :=
  lowSearch n33_B n33_l4 (by decide +kernel)

def n34_T : Nat := 0x3e003e003e003e
def n34_R : List Nat := [0,1,2,3]
def n34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s0 : SliceProp true n34_R n34_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n34_B n30_B n30_L (by decide +kernel)
def n34_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n34_s0
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[1,2,3,4,5],[0,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [2,4,8,16,32]
def n34_QM : List Nat := [1,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_d4_0 : List (List Nat) := [[w95,w120,w140,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l4_0 : LevelN true n34_T 4 n34_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n34_cfg (LevelN_nil true n34_T 3) rfl rfl (by decide +kernel)
def n34_d4 : List (List Nat) := n34_d4_0
theorem n34_l4 : LevelN true n34_T 4 n34_d4 := n34_l4_0
def n34_x4 := toC16 n34_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len4 : 1 = n34_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 5 :=
  lowSearch n34_B n34_l4 (by decide +kernel)

def n35_T : Nat := 0xff80ff80ff80ff8
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n35_B n29_B n29_L (by decide +kernel)
def n35_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n35_s0
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[],[3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x400,0x800]
def n35_QM : List Nat := [1,2,4,0x1000,0x2000,0x4000,0x8000]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_d4_0 : List (List Nat) := [[w95,w120,w140,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l4_0 : LevelN true n35_T 4 n35_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n35_cfg (LevelN_nil true n35_T 3) rfl rfl (by decide +kernel)
def n35_d4 : List (List Nat) := n35_d4_0
theorem n35_l4 : LevelN true n35_T 4 n35_d4 := n35_l4_0
def n35_x4 := toC16 n35_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len4 : 1 = n35_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 5 :=
  lowSearch n35_B n35_l4 (by decide +kernel)

def n36_T : Nat := 0xebeaebeaebeaebea
def n36_R : List Nat := [0,1,2,3]
def n36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s0 : SliceProp true n36_R n36_T (0xff00,4,[1,2,0],true) :=
  mkSlice (w := 8) n36_B n30_B n30_L (by decide +kernel)
def n36_Z : List SliceD := [(0xff00,4,[1,2,0],true)]
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n36_s0
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[],[1,3,5,6,7,8,9,11,13,14,15],[0,2,4,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [2,8,32,64,0x80,0x100,0x200,0x800,0x2000,0x4000,0x8000]
def n36_QM : List Nat := [1,4,16,0x400,0x1000]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 5 5 31 11 5 32 0x4210842108421 0x7fffffffffffff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_d4_0 : List (List Nat) := [[w95,w120,w140,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_0 : LevelN true n36_T 4 n36_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x24924688]) n36_cfg (LevelN_nil true n36_T 3) rfl rfl (by decide +kernel)
def n36_d4 : List (List Nat) := n36_d4_0
theorem n36_l4 : LevelN true n36_T 4 n36_d4 := n36_l4_0
def n36_x4 := toC16 n36_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len4 : 1 = n36_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 5 :=
  lowSearch n36_B n36_l4 (by decide +kernel)

def n38_T : Nat := 0x6e6e6e6e6e6e6e6e
def n38_R : List Nat := [0,1,2]
def n38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
def n38_Z : List SliceD := []
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by simp [n38_Z]
def n38_C : List (Nat × List (Nat × Nat × Nat)) := []
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [2,4,8,32,64]
def n38_QM : List Nat := [1,16,0x80]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 0 0 7 5 3 8 0x1249 0x7fff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_d1_0 : List (List Nat) := [[w91,w120]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l1_0 : LevelN true n38_T 1 n38_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n38_cfg (LevelN_nil true n38_T 0) rfl rfl (by decide +kernel)
def n38_d1 : List (List Nat) := n38_d1_0
theorem n38_l1 : LevelN true n38_T 1 n38_d1 := n38_l1_0
def n38_x1 := toC16 n38_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len1 : 1 = n38_d1.length := by decide +kernel
def n38_d2_0 : List (List Nat) := [[w90,w95,w120],[w40,w95,w120]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l2_0 : LevelN true n38_T 2 n38_d2_0 :=
  levelStep_fast (nl := 1) (nx := n38_x1) (hintWords 2 64 [1]) n38_cfg n38_l1 n38_len1 rfl (by decide +kernel)
def n38_d2 : List (List Nat) := n38_d2_0
theorem n38_l2 : LevelN true n38_T 2 n38_d2 := n38_l2_0
def n38_x2 := toC16 n38_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len2 : 2 = n38_d2.length := by decide +kernel
def n38_d3_0 : List (List Nat) := [[w95,w120,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l3_0 : LevelN true n38_T 3 n38_d3_0 :=
  levelStep_fast (nl := 2) (nx := n38_x2) (hintWords 4 32 [0xe4]) n38_cfg n38_l2 n38_len2 rfl (by decide +kernel)
def n38_d3 : List (List Nat) := n38_d3_0
theorem n38_l3 : LevelN true n38_T 3 n38_d3 := n38_l3_0
def n38_x3 := toC16 n38_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len3 : 1 = n38_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 4 :=
  lowSearch n38_B n38_l3 (by decide +kernel)

def n39_T : Nat := 0x6a6a6a6a6a6a6a6a
def n39_R : List Nat := [0,1,2]
def n39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
def n39_Z : List SliceD := []
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by simp [n39_Z]
def n39_C : List (Nat × List (Nat × Nat × Nat)) := []
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [2,8,32,64]
def n39_QM : List Nat := [1,4,16,0x80]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 0 0 15 4 4 16 0x1111 0xffff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_d1_0 : List (List Nat) := [[w95,w105]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l1_0 : LevelN true n39_T 1 n39_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n39_cfg (LevelN_nil true n39_T 0) rfl rfl (by decide +kernel)
def n39_d1 : List (List Nat) := n39_d1_0
theorem n39_l1 : LevelN true n39_T 1 n39_d1 := n39_l1_0
def n39_x1 := toC16 n39_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len1 : 1 = n39_d1.length := by decide +kernel
def n39_d2_0 : List (List Nat) := [[w95,w105,w120],[w95,w105],[w41,w95,w120]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l2_0 : LevelN true n39_T 2 n39_d2_0 :=
  levelStep_fast (nl := 1) (nx := n39_x1) (hintWords 2 64 [0]) n39_cfg n39_l1 n39_len1 rfl (by decide +kernel)
def n39_d2 : List (List Nat) := n39_d2_0
theorem n39_l2 : LevelN true n39_T 2 n39_d2 := n39_l2_0
def n39_x2 := toC16 n39_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len2 : 3 = n39_d2.length := by decide +kernel
def n39_d3_0 : List (List Nat) := [[w95,w120,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l3_0 : LevelN true n39_T 3 n39_d3_0 :=
  levelStep_fast (nl := 3) (nx := n39_x2) (hintWords 8 21 [0x5458]) n39_cfg n39_l2 n39_len2 rfl (by decide +kernel)
def n39_d3 : List (List Nat) := n39_d3_0
theorem n39_l3 : LevelN true n39_T 3 n39_d3 := n39_l3_0
def n39_x3 := toC16 n39_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len3 : 1 = n39_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 4 :=
  lowSearch n39_B n39_l3 (by decide +kernel)

def n40_T : Nat := 0x3cdc3cdc3cdc3cdc
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n40_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s1 : SliceProp true n40_R n40_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n40_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s2 : SliceProp true n40_R n40_T (0xf0f0,4,[1,3,0],true) :=
  mkSlice (w := 4) n40_B n32_B n32_L (by decide +kernel)
def n40_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xf0f0,4,[1,3,0],true)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n40_s0
  · exact n40_s1
  · exact n40_s2
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,0,2)]),(0,[(2,0,2),(2,1,3)]),(0,[(2,0,2)])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[[]],[2,3,4,6,7,10,11,12,13],[0,1,5,8,9,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [4,8,16,64,0x80,0x400,0x800,0x1000,0x2000]
def n40_QM : List Nat := [1,2,32,0x100,0x200,0x4000,0x8000]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 6 6 127 9 7 128 0x102040810204081 0x7fffffffffffffff n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_d3_0 : List (List Nat) := [[w95,w120,w137,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l3_0 : LevelN true n40_T 3 n40_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n40_cfg (LevelN_nil true n40_T 2) rfl rfl (by decide +kernel)
def n40_d3 : List (List Nat) := n40_d3_0
theorem n40_l3 : LevelN true n40_T 3 n40_d3 := n40_l3_0
def n40_x3 := toC16 n40_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len3 : 1 = n40_d3.length := by decide +kernel
def n40_d4_0 : List (List Nat) := [[w95,w107,w120,w140,w177],[w95,w120,w140,w177,w203],[w16,w95,w120,w140,w177],[w63,w95,w120,w140,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l4_0 : LevelN true n40_T 4 n40_d4_0 :=
  levelStep_fast (nl := 1) (nx := n40_x3) (hintWords 8 21 [0x6e4082c1]) n40_cfg n40_l3 n40_len3 rfl (by decide +kernel)
def n40_d4 : List (List Nat) := n40_d4_0
theorem n40_l4 : LevelN true n40_T 4 n40_d4 := n40_l4_0
def n40_x4 := toC16 n40_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len4 : 4 = n40_d4.length := by decide +kernel
def n40_d5_0 : List (List Nat) := [[w95,w120,w140,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l5_0 : LevelN true n40_T 5 n40_d5_0 :=
  levelStep_fast (nl := 4) (nx := n40_x4) (hintWords 16 16 [0x100200000000100,0x2222229876222200]) n40_cfg n40_l4 n40_len4 rfl (by decide +kernel)
def n40_d5 : List (List Nat) := n40_d5_0
theorem n40_l5 : LevelN true n40_T 5 n40_d5 := n40_l5_0
def n40_x5 := toC16 n40_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len5 : 1 = n40_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 6 :=
  lowSearch n40_B n40_l5 (by decide +kernel)

def n42_T : Nat := 0x3efe3efe3efe3efe
def n42_R : List Nat := [0,1,2,3]
def n42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n42_B n38_B n38_L (by decide +kernel)
def n42_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n42_s0
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n42_QM : List Nat := [1,0x100,0x4000,0x8000]
def n42_C16 := toC16 n42_t.cuts
def n42_K16 := toC16 (n42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 5 5 15 12 4 16 0x111111111111 0xffffffffffff n42_PM n42_QM n42_C16 n42_K16 := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_d4_0 : List (List Nat) := [[w95,w120,w140,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l4_0 : LevelN true n42_T 4 n42_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8d1000]) n42_cfg (LevelN_nil true n42_T 3) rfl rfl (by decide +kernel)
def n42_d4 : List (List Nat) := n42_d4_0
theorem n42_l4 : LevelN true n42_T 4 n42_d4 := n42_l4_0
def n42_x4 := toC16 n42_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len4 : 1 = n42_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 5 :=
  lowSearch n42_B n42_l4 (by decide +kernel)

def n43_T : Nat := 0x3eee3eee3eee3eee
def n43_R : List Nat := [0,1,2,3]
def n43_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s0 : SliceProp true n43_R n43_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n43_B n29_B n29_L (by decide +kernel)
def n43_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n43_s0
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n43_QM : List Nat := [1,16,0x100,0x4000,0x8000]
def n43_C16 := toC16 n43_t.cuts
def n43_K16 := toC16 (n43_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n43_PM n43_QM n43_C16 n43_K16 := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_d4_0 : List (List Nat) := [[w95,w120,w140,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l4_0 : LevelN true n43_T 4 n43_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [9]) n43_cfg (LevelN_nil true n43_T 3) rfl rfl (by decide +kernel)
def n43_d4 : List (List Nat) := n43_d4_0
theorem n43_l4 : LevelN true n43_T 4 n43_d4 := n43_l4_0
def n43_x4 := toC16 n43_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len4 : 1 = n43_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 5 :=
  lowSearch n43_B n43_l4 (by decide +kernel)

def n44_T : Nat := 0x8898889888988898
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n44_B n32_B n32_L (by decide +kernel)
def n44_Z : List SliceD := [(0xff,4,[0,1,2],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n44_s0
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[],[3,4,7,11,15],[0,1,2,5,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [8,16,0x80,0x800,0x8000]
def n44_QM : List Nat := [1,2,4,32,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d4_0 : List (List Nat) := [[w95,w120,w140,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4_0 : LevelN true n44_T 4 n44_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23011]) n44_cfg (LevelN_nil true n44_T 3) rfl rfl (by decide +kernel)
def n44_d4 : List (List Nat) := n44_d4_0
theorem n44_l4 : LevelN true n44_T 4 n44_d4 := n44_l4_0
def n44_x4 := toC16 n44_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len4 : 1 = n44_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 5 :=
  lowSearch n44_B n44_l4 (by decide +kernel)

def n45_T : Nat := 0xff8fbf80ff8fbf8
def n45_R : List Nat := [0,1,2,3,4]
def n45_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,10,26)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n45_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s1 : SliceProp true n45_R n45_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n45_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s2 : SliceProp true n45_R n45_T (0x11111111,4,[2,3,4],false) :=
  mkSlice (w := 0) n45_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s3 : SliceProp true n45_R n45_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n45_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s4 : SliceProp true n45_R n45_T (0xf0f0f0f,4,[3,0,1,4],false) :=
  mkSlice (w := 0) n45_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s5 : SliceProp true n45_R n45_T (0xff00ff00,5,[2,4,1,0],true) :=
  mkSlice (w := 8) n45_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s6 : SliceProp true n45_R n45_T (0xffff,4,[2,0,3,1],false) :=
  mkSlice (w := 0) n45_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s7 : SliceProp true n45_R n45_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n45_B n35_B n35_L (by decide +kernel)
def n45_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x11111111,4,[2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,4,[3,0,1,4],false),(0xff00ff00,5,[2,4,1,0],true),(0xffff,4,[2,0,3,1],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by
  simp only [n45_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n45_s0
  · exact n45_s1
  · exact n45_s2
  · exact n45_s3
  · exact n45_s4
  · exact n45_s5
  · exact n45_s6
  · exact n45_s7
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(1,[(1,0,1)]),(1,[(2,0,1)]),(6,[]),(1,[(2,2,3)]),(3,[]),(2,[]),(4,[]),(5,[]),(7,[]),(0,[]),(3,[(2,0,1)]),(5,[(2,2,3),(1,0,4)]),(2,[(0,0,2)]),(2,[(2,0,2),(2,1,3)]),(2,[(2,0,2)]),(2,[(0,1,2)]),(3,[(2,0,1),(0,2,3)]),(2,[(2,1,2)]),(5,[(2,2,3)]),(3,[(0,2,3)]),(7,[(3,0,1)]),(1,[(0,2,3)]),(3,[(0,2,3),(2,0,4)]),(3,[(2,2,3)]),(3,[(1,0,1)]),(5,[(1,0,3)]),(7,[(1,0,2)]),(3,[(1,0,1),(0,2,3)]),(5,[(3,0,3)]),(0,[(1,0,1)]),(5,[(1,0,2)]),(7,[(1,1,2)]),(0,[(1,0,1),(0,2,3)]),(5,[(3,0,2)]),(5,[(1,0,2),(3,1,4)]),(0,[(2,2,3),(1,0,1)]),(7,[(2,1,2)]),(0,[(0,1,2)]),(0,[(3,1,2)]),(0,[(3,1,2),(0,2,3)]),(1,[(2,1,3),(2,2,4)]),(0,[(0,1,3)]),(1,[(0,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(3,[(0,2,3),(1,0,4)]),(5,[(3,0,3),(1,1,4)]),(5,[(1,1,3)]),(0,[(0,2,3),(1,0,4)]),(5,[(1,1,2)]),(5,[(1,1,2),(3,0,4)]),(5,[(3,1,2)]),(0,[(2,2,3)])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[[]],[3,4,5,6,7,8,9,11,12,13,14,15,19,20,21,22,23,24,25,26,27],[0,1,2,10,16,17,18,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000]
def n45_QM : List Nat := [1,2,4,0x400,0x10000,0x20000,0x40000,0x10000000,0x20000000,0x40000000,0x80000000]
def n45_C16 := toC16 n45_t.cuts
def n45_K16 := toC16 (n45_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 54 54 2047 21 11 2048 0x10020040080100200400801002004008010020040080100200400801 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n45_PM n45_QM n45_C16 n45_K16 := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_d1_0 : List (List Nat) := [[w23,w47]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l1_0 : LevelN true n45_T 1 n45_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n45_cfg (LevelN_nil true n45_T 0) rfl rfl (by decide +kernel)
def n45_d1 : List (List Nat) := n45_d1_0
theorem n45_l1 : LevelN true n45_T 1 n45_d1 := n45_l1_0
def n45_x1 := toC16 n45_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len1 : 1 = n45_d1.length := by decide +kernel
def n45_d2_0 : List (List Nat) := [[w23,w140,w203],[w29,w42,w168],[w26,w147,w177],[w29,w144,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l2_0 : LevelN true n45_T 2 n45_d2_0 :=
  levelStep_fast (nl := 1) (nx := n45_x1) (hintWords 64 10 [0xed8e]) n45_cfg n45_l1 n45_len1 rfl (by decide +kernel)
def n45_d2 : List (List Nat) := n45_d2_0
theorem n45_l2 : LevelN true n45_T 2 n45_d2 := n45_l2_0
def n45_x2 := toC16 n45_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len2 : 4 = n45_d2.length := by decide +kernel
def n45_d3_0 : List (List Nat) := [[w120,w140,w163,w173],[w23,w120,w140,w177],[w42,w168,w170,w172],[w29,w140,w168,w177],[w147,w168,w172,w177],[w17,w26,w140,w177],[w29,w42,w95,w140],[w29,w140,w177,w196],[w15,w29,w140,w177],[w13,w29,w140,w177],[w11,w29,w140,w177],[w29,w40,w140,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l3_0 : LevelN true n45_T 3 n45_d3_0 :=
  levelStep_fast (nl := 4) (nx := n45_x2) (hintWords 64 10 [0x5f9df8e37df638e]) n45_cfg n45_l2 n45_len2 rfl (by decide +kernel)
def n45_d3_1 : List (List Nat) := [[w140,w177,w182,w196],[w17,w20,w42,w95]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l3_1 : LevelN true n45_T 3 n45_d3_1 :=
  levelStep_fast (nl := 4) (nx := n45_x2) (hintWords 2 64 []) n45_cfg n45_l2 n45_len2 rfl (by decide +kernel)
def n45_d3 : List (List Nat) := (n45_d3_0 ++ n45_d3_1)
theorem n45_l3 : LevelN true n45_T 3 n45_d3 := (LevelN_append n45_l3_0 n45_l3_1)
def n45_x3 := toC16 n45_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len3 : 14 = n45_d3.length := by decide +kernel
def n45_d4_0 : List (List Nat) := [[w120,w140,w161,w163,w177],[w6,w120,w140,w163,w177],[w120,w140,w163,w172,w177],[w7,w120,w140,w163,w177],[w120,w140,w160,w177,w209],[w42,w75,w120,w140,w172],[w120,w140,w162,w177,w209],[w120,w140,w177,w192,w209],[w120,w140,w172,w177,w192],[w42,w168,w170,w177,w209],[w48,w168,w170,w177,w209],[w140,w168,w170,w172,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l4_0 : LevelN true n45_T 4 n45_d4_0 :=
  levelStep_fast (nl := 14) (nx := n45_x3) (hintWords 64 10 [0x4144b74503cfd8d,0xe78e17]) n45_cfg n45_l3 n45_len3 rfl (by decide +kernel)
def n45_d4_1 : List (List Nat) := [[w7,w140,w168,w170,w177],[w41,w140,w168,w172,w177],[w7,w41,w140,w168,w177],[w42,w120,w140,w168,w172],[w26,w120,w140,w177,w209],[w140,w168,w172,w177,w201],[w17,w140,w168,w172,w177],[w26,w120,w140,w172,w177],[w42,w95,w140,w170,w172],[w29,w95,w140,w177,w209],[w140,w170,w172,w177,w196],[w29,w95,w140,w172,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l4_1 : LevelN true n45_T 4 n45_d4_1 :=
  levelStep_fast (nl := 14) (nx := n45_x3) (hintWords 64 10 [0x3ef7df38efbeb8]) n45_cfg n45_l3 n45_len3 rfl (by decide +kernel)
def n45_d4_2 : List (List Nat) := [[w29,w95,w140,w177],[w41,w42,w95,w140,w172],[w95,w140,w177,w182,w209],[w95,w140,w172,w177,w182],[w41,w140,w172,w177,w196],[w42,w120,w140,w172,w196],[w42,w95,w140,w172,w201],[w17,w42,w95,w140,w172],[w42,w95,w120,w172,w204],[w20,w42,w95,w120,w172],[w20,w120,w140,w177,w196],[w44,w120,w140,w172,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l4_2 : LevelN true n45_T 4 n45_d4_2 :=
  levelStep_fast (nl := 14) (nx := n45_x3) (hintWords 128 9 [0x42788e0b9285203f,0x5ebd4c386394c2]) n45_cfg n45_l3 n45_len3 rfl (by decide +kernel)
def n45_d4_3 : List (List Nat) := [[w46,w95,w140,w172,w177],[w95,w140,w147,w172,w177],[w17,w20,w95,w140,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l4_3 : LevelN true n45_T 4 n45_d4_3 :=
  levelStep_fast (nl := 14) (nx := n45_x3) (hintWords 128 9 [0x218e2851d33]) n45_cfg n45_l3 n45_len3 rfl (by decide +kernel)
def n45_d4 : List (List Nat) := ((n45_d4_0 ++ n45_d4_1) ++ (n45_d4_2 ++ n45_d4_3))
theorem n45_l4 : LevelN true n45_T 4 n45_d4 := (LevelN_append (LevelN_append n45_l4_0 n45_l4_1) (LevelN_append n45_l4_2 n45_l4_3))
def n45_x4 := toC16 n45_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len4 : 39 = n45_d4.length := by decide +kernel
def n45_d5_0 : List (List Nat) := [[w120,w140,w163,w177,w209],[w75,w120,w135,w140,w177,w209],[w42,w75,w120,w140,w177,w209],[w75,w120,w139,w140,w177,w209],[w48,w75,w120,w140,w177,w209],[w75,w120,w140,w172,w177,w209],[w75,w120,w140,w172,w177],[w7,w75,w120,w140,w177],[w140,w168,w170,w177,w209],[w41,w140,w168,w177,w209],[w42,w120,w140,w168,w177,w209],[w48,w120,w140,w168,w177,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l5_0 : LevelN true n45_T 5 n45_d5_0 :=
  levelStep_fast (nl := 39) (nx := n45_x4) (hintWords 128 9 [0x6162c5860c2c58b,0x3a72e1bb6000060b,0x500f1d860a18280,0x142c54a060a01e86,0x142050b162cf8b38,0x15764ca132850a10,0x472602162a48c04,0x7320808b2660918,0x428264c8133003bf,0x3f890c1070418099,0x2045]) n45_cfg n45_l4 n45_len4 rfl (by decide +kernel)
def n45_d5_1 : List (List Nat) := [[w120,w140,w168,w172,w177,w209],[w120,w140,w168,w172,w177],[w7,w120,w140,w168,w177],[w42,w95,w140,w170,w177,w209],[w48,w95,w140,w170,w177,w209],[w95,w140,w170,w172,w177,w209],[w95,w140,w170,w172,w177],[w7,w95,w140,w170,w177],[w41,w42,w95,w140,w177,w209],[w41,w48,w95,w140,w177,w209],[w41,w95,w140,w172,w177,w209],[w41,w95,w140,w172,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l5_1 : LevelN true n45_T 5 n45_d5_1 :=
  levelStep_fast (nl := 39) (nx := n45_x4) (hintWords 128 9 [0x16210e09b8c00319,0x168a68b1d3872447,0x448458d9b3610dc9,0x6030253f0874212,0x219850a218282585,0x4e9a50a14947ca22,0x422880c183080a14,0x20d427984460c24,0x222144a142041286,0x224b3d110a442190]) n45_cfg n45_l4 n45_len4 rfl (by decide +kernel)
def n45_d5_2 : List (List Nat) := [[w7,w41,w95,w140,w177],[w42,w95,w120,w140,w172,w209],[w42,w95,w120,w140,w172],[w43,w95,w120,w140,w177,w209],[w95,w120,w136,w140,w177,w209],[w95,w120,w140,w177,w204,w209],[w120,w140,w172,w177,w196],[w95,w140,w172,w177,w201],[w17,w95,w140,w172,w177],[w95,w120,w140,w172,w177,w204],[w20,w95,w120,w140,w172,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l5_2 : LevelN true n45_T 5 n45_d5_2 :=
  levelStep_fast (nl := 39) (nx := n45_x4) (hintWords 128 9 [0x44306091244952a5,0x912204142824392,0x549f294535115da8,0x6000c203095eb55,0x2e060e94c060c305,0x592d4d858065882e,0x14060d8c72c0c203,0x1406601da2951914,0x14065085b2040a14,0x5569701830642410,0x8ac0c8142059a03,0x5cb0244102840b09,87]) n45_cfg n45_l4 n45_len4 rfl (by decide +kernel)
def n45_d5 : List (List Nat) := (n45_d5_0 ++ (n45_d5_1 ++ n45_d5_2))
theorem n45_l5 : LevelN true n45_T 5 n45_d5 := (LevelN_append n45_l5_0 (LevelN_append n45_l5_1 n45_l5_2))
def n45_x5 := toC16 n45_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len5 : 35 = n45_d5.length := by decide +kernel
def n45_d6_0 : List (List Nat) := [[w75,w120,w140,w177,w209],[w120,w140,w168,w177,w209],[w95,w140,w170,w177,w209],[w41,w95,w140,w177,w209],[w95,w120,w135,w140,w177,w209],[w42,w95,w120,w140,w177,w209],[w95,w120,w139,w140,w177,w209],[w48,w95,w120,w140,w177,w209],[w95,w120,w140,w172,w177,w209],[w95,w120,w140,w172,w177],[w7,w95,w120,w140,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l6_0 : LevelN true n45_T 6 n45_d6_0 :=
  levelStep_fast (nl := 35) (nx := n45_x5) (hintWords 128 9 [0x1b000014000,0x500000000000000,0x50a142850c14285,0x1326dc2850a14293,0x1526f1dba2a55cb8,0x32fc33e321c9bd,0x1934643000000006,0x1a0e003003218c86,0x2087361e007,0x1b350e1000000000,0x5027833e021cd44,0x13e043050214085,0x1f0e143050218086,0x50a16307401e287,0x488e142850a14285,0x604083063f2501f,0x60c891060a14286,0x20c19f820e18306,0x704181060488106,0x4d992c3a50f283a2,0x7001dba645392a2,0x50e1c3800c1c300,0x70e1c2860e18287,0x80e0c3890620387,0x60c000061020387,0x9061c3881018285,0x795153c0709c189,0x2a102284f1020388,0x30c0c30006001b9,0x60a0c28306ac387,0x706341870e0c303,0x3061c183a20c403,0x506181800624183,0x3a40c403120c303,0x3072e32c82e9603,0x35b09dad120c187,0x16060c3030c00180,0x60a0c283991c190,0x32050194280c303,0x9120e788061e983,0x3100c4030620183,0x107858a165a40189,0x10a8581965a42196,0x482840b082c201ad,0x3ac42a940652690,0x58ae0ca141050a08,0x911404081020403,0x1230609120810908,0x3524204881224489,0x3525102127a10c04,0x1292609041010404,0x81020c083020c4e,8]) n45_cfg n45_l5 n45_len5 rfl (by decide +kernel)
def n45_d6 : List (List Nat) := n45_d6_0
theorem n45_l6 : LevelN true n45_T 6 n45_d6 := n45_l6_0
def n45_x6 := toC16 n45_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len6 : 11 = n45_d6.length := by decide +kernel
def n45_d7_0 : List (List Nat) := [[w95,w120,w140,w177,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l7_0 : LevelN true n45_T 7 n45_d7_0 :=
  levelStep_fast (nl := 11) (nx := n45_x6) (hintWords 128 9 [0x370019b000a00506,0xc004000c00506,0x60ae43380a18006,0x874143050c14405,0x87ef9e8912f1d88,0x22009]) n45_cfg n45_l6 n45_len6 rfl (by decide +kernel)
def n45_d7 : List (List Nat) := n45_d7_0
theorem n45_l7 : LevelN true n45_T 7 n45_d7 := n45_l7_0
def n45_x7 := toC16 n45_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len7 : 1 = n45_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 8 :=
  lowSearch n45_B n45_l7 (by decide +kernel)

def n46_T : Nat := 0x8780878087808780
def n46_R : List Nat := [0,1,2,3]
def n46_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s0 : SliceProp true n46_R n46_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n46_B n32_B n32_L (by decide +kernel)
def n46_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by
  simp only [n46_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n46_s0
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[],[7,8,9,10,15],[0,1,2,3,4,5,6,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [0x80,0x100,0x200,0x400,0x8000]
def n46_QM : List Nat := [1,2,4,8,16,32,64,0x800,0x1000,0x2000,0x4000]
def n46_C16 := toC16 n46_t.cuts
def n46_K16 := toC16 (n46_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n46_PM n46_QM n46_C16 n46_K16 := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_d4_0 : List (List Nat) := [[w95,w120,w140,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l4_0 : LevelN true n46_T 4 n46_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x2400]) n46_cfg (LevelN_nil true n46_T 3) rfl rfl (by decide +kernel)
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

def n48_T : Nat := 0x6a006a006a006a
def n48_R : List Nat := [0,1,2,3]
def n48_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n48_B n30_B n30_L (by decide +kernel)
def n48_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n48_s0
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[],[1,3,5,6],[0,2,4,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [2,8,32,64]
def n48_QM : List Nat := [1,4,16,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n48_C16 := toC16 n48_t.cuts
def n48_K16 := toC16 (n48_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n48_PM n48_QM n48_C16 n48_K16 := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_d4_0 : List (List Nat) := [[w95,w120,w140,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l4_0 : LevelN true n48_T 4 n48_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x118000011]) n48_cfg (LevelN_nil true n48_T 3) rfl rfl (by decide +kernel)
def n48_d4 : List (List Nat) := n48_d4_0
theorem n48_l4 : LevelN true n48_T 4 n48_d4 := n48_l4_0
def n48_x4 := toC16 n48_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len4 : 1 = n48_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 5 :=
  lowSearch n48_B n48_l4 (by decide +kernel)

def n49_T : Nat := 0xeabfeaaaeabfeaaa
def n49_R : List Nat := [0,1,2,3,4]
def n49_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,10,14),(3,6,14),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s0 : SliceProp true n49_R n49_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n49_B n36_B n36_L (by decide +kernel)
def n49_Z : List SliceD := [(0xcccccccc,5,[0,2,3,4],false)]
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by
  simp only [n49_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n49_s0
def n49_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,0,3)]),(0,[(3,0,3)]),(0,[(1,2,3)]),(0,[(3,2,3)])]
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[],[1,3,5,7,9,11,13,14,15,16,17,18,19,20,21,23,25,27,29,30,31],[0,2,4,6,8,10,12,22,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [2,8,32,0x80,0x200,0x800,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def n49_QM : List Nat := [1,4,16,64,0x100,0x400,0x1000,0x400000,0x1000000,0x4000000,0x10000000]
def n49_C16 := toC16 n49_t.cuts
def n49_K16 := toC16 (n49_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 9 9 2047 21 11 2048 0x10020040080100200400801002004008010020040080100200400801 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n49_PM n49_QM n49_C16 n49_K16 := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_d5_0 : List (List Nat) := [[w95,w120,w140,w177,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l5_0 : LevelN true n49_T 5 n49_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x870000065432100]) n49_cfg (LevelN_nil true n49_T 4) rfl rfl (by decide +kernel)
def n49_d5 : List (List Nat) := n49_d5_0
theorem n49_l5 : LevelN true n49_T 5 n49_d5 := n49_l5_0
def n49_x5 := toC16 n49_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len5 : 1 = n49_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 6 :=
  lowSearch n49_B n49_l5 (by decide +kernel)

def n51_T : Nat := 0x6e006e006e006e
def n51_R : List Nat := [0,1,2,3]
def n51_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s0 : SliceProp true n51_R n51_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n51_B n38_B n38_L (by decide +kernel)
def n51_Z : List SliceD := [(0xff,4,[0,1,2],false)]
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by
  simp only [n51_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n51_s0
def n51_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[],[1,2,3,5,6],[0,4,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [2,4,8,32,64]
def n51_QM : List Nat := [1,16,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n51_C16 := toC16 n51_t.cuts
def n51_K16 := toC16 (n51_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n51_PM n51_QM n51_C16 n51_K16 := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_d4_0 : List (List Nat) := [[w95,w120,w140,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_0 : LevelN true n51_T 4 n51_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x124a3488]) n51_cfg (LevelN_nil true n51_T 3) rfl rfl (by decide +kernel)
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

def n52_T : Nat := 0x3efe00003efe
def n52_R : List Nat := [0,1,2,3,4]
def n52_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s0 : SliceProp true n52_R n52_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n52_B n51_B n51_L (by decide +kernel)
def n52_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false)]
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by
  simp only [n52_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n52_s0
def n52_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(1,2,3)]),(0,[(2,2,3)])]
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n52_QM : List Nat := [1,0x100,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n52_C16 := toC16 n52_t.cuts
def n52_K16 := toC16 (n52_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 11 11 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n52_PM n52_QM n52_C16 n52_K16 := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_d5_0 : List (List Nat) := [[w95,w120,w140,w177,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l5_0 : LevelN true n52_T 5 n52_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0xa987654321000000]) n52_cfg (LevelN_nil true n52_T 4) rfl rfl (by decide +kernel)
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

def n53_T : Nat := 0x6e7f6e006e7f6e
def n53_R : List Nat := [0,1,2,3,4]
def n53_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,0,8),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s0 : SliceProp true n53_R n53_T (0x5050505,3,[1,3,4],false) :=
  mkSlice (w := 0) n53_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s1 : SliceProp true n53_R n53_T (0x3030303,3,[0,3,4],false) :=
  mkSlice (w := 0) n53_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s2 : SliceProp true n53_R n53_T (0xf0f0f0f,4,[0,1,3,4],false) :=
  mkSlice (w := 0) n53_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s3 : SliceProp true n53_R n53_T (0xf0f0f0f0,6,[0,1,3,4],false) :=
  mkSlice (w := 4) n53_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s4 : SliceProp true n53_R n53_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n53_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s5 : SliceProp true n53_R n53_T (0xffff,5,[3,0,1,2],false) :=
  mkSlice (w := 0) n53_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s6 : SliceProp true n53_R n53_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n53_B n51_B n51_L (by decide +kernel)
def n53_Z : List SliceD := [(0x5050505,3,[1,3,4],false),(0x3030303,3,[0,3,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0,6,[0,1,3,4],false),(0xff,4,[0,1,2],false),(0xffff,5,[3,0,1,2],false),(0xffff0000,5,[0,1,2,3],false)]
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
def n53_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(5,[]),(3,[(1,0,1)]),(3,[]),(4,[]),(6,[])]
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[],[],[1,2,3,5,6,8,9,10,11,12,13,14,17,18,19,21,22],[0,4,7,15,16,20,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t :=
  mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [2,4,8,32,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x20000,0x40000,0x80000,0x200000,0x400000]
def n53_QM : List Nat := [1,16,0x80,0x8000,0x10000,0x100000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n53_C16 := toC16 n53_t.cuts
def n53_K16 := toC16 (n53_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 8 8 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n53_PM n53_QM n53_C16 n53_K16 := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_d6_0 : List (List Nat) := [[w95,w120,w140,w177,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l6_0 : LevelN true n53_T 6 n53_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x2a19671c45268461,0x36c31860d359642a,0x7db]) n53_cfg (LevelN_nil true n53_T 5) rfl rfl (by decide +kernel)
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

def n54_T : Nat := 0x6a7f6a006a7f6a
def n54_R : List Nat := [0,1,2,3,4]
def n54_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0x55555555,4,[1,2,3,4],false) :=
  mkSlice (w := 0) n54_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s1 : SliceProp true n54_R n54_T (0x3030303,3,[0,3,4],false) :=
  mkSlice (w := 0) n54_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s2 : SliceProp true n54_R n54_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n54_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s3 : SliceProp true n54_R n54_T (0xffff,5,[3,0,1,2],false) :=
  mkSlice (w := 0) n54_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s4 : SliceProp true n54_R n54_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n54_B n48_B n48_L (by decide +kernel)
def n54_Z : List SliceD := [(0x55555555,4,[1,2,3,4],false),(0x3030303,3,[0,3,4],false),(0xcccccccc,6,[0,2,3,4],false),(0xffff,5,[3,0,1,2],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n54_s0
  · exact n54_s1
  · exact n54_s2
  · exact n54_s3
  · exact n54_s4
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(3,[]),(0,[]),(2,[]),(2,[(1,0,1)]),(2,[(1,0,2)]),(2,[(3,0,2)]),(2,[(1,1,2)]),(2,[(3,1,2)]),(4,[])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[],[1,3,5,6,8,9,10,11,12,13,14,17,19,21,22],[0,2,4,7,15,16,18,20,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [2,8,32,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x20000,0x80000,0x200000,0x400000]
def n54_QM : List Nat := [1,4,16,0x80,0x8000,0x10000,0x40000,0x100000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 10 10 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_d6_0 : List (List Nat) := [[w95,w120,w140,w177,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_0 : LevelN true n54_T 6 n54_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x1212625202420232,0x103030303003330,0x191111101080701]) n54_cfg (LevelN_nil true n54_T 5) rfl rfl (by decide +kernel)
def n54_d6 : List (List Nat) := n54_d6_0
theorem n54_l6 : LevelN true n54_T 6 n54_d6 := n54_l6_0
def n54_x6 := toC16 n54_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len6 : 1 = n54_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 7 :=
  lowSearch n54_B n54_l6 (by decide +kernel)

def n55_T : Nat := 0xeac3eac0eac3eac0
def n55_R : List Nat := [0,1,2,3,4]
def n55_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_B : baseOK n55_T n55_R n55_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s0 : SliceProp true n55_R n55_T (0x55555555,5,[1,2,4,3],false) :=
  mkSlice (w := 0) n55_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s1 : SliceProp true n55_R n55_T (0xaaaaaaaa,5,[3,1,2,4],false) :=
  mkSlice (w := 1) n55_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s2 : SliceProp true n55_R n55_T (0x33333333,4,[0,3,4,2],false) :=
  mkSlice (w := 0) n55_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s3 : SliceProp true n55_R n55_T (0xf0f0f0f,4,[0,3,4,1],false) :=
  mkSlice (w := 0) n55_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s4 : SliceProp true n55_R n55_T (0x550055,4,[1,2,4],false) :=
  mkSlice (w := 0) n55_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s5 : SliceProp true n55_R n55_T (0xffff0000,6,[1,2,3,0],true) :=
  mkSlice (w := 16) n55_B n31_B n31_L (by decide +kernel)
def n55_Z : List SliceD := [(0x55555555,5,[1,2,4,3],false),(0xaaaaaaaa,5,[3,1,2,4],false),(0x33333333,4,[0,3,4,2],false),(0xf0f0f0f,4,[0,3,4,1],false),(0x550055,4,[1,2,4],false),(0xffff0000,6,[1,2,3,0],true)]
theorem n55_Z_ok : ∀ s ∈ n55_Z, SliceProp true n55_R n55_T s := by
  simp only [n55_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n55_s0
  · exact n55_s1
  · exact n55_s2
  · exact n55_s3
  · exact n55_s4
  · exact n55_s5
def n55_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(0,[]),(5,[(1,0,1)]),(4,[]),(5,[])]
def n55_t : Tabs := (n55_C.map (mkCut true n55_Z),[],[],[6,7,9,11,13,14,15,16,17,22,23,25,27,29,30,31],[0,1,2,3,4,5,8,10,12,18,19,20,21,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_tp : TabsP true n55_R n55_T n55_t :=
  mkTabsP (cutsGood n55_Z_ok (by decide +kernel)) (by decide +kernel)
def n55_PM : List Nat := [64,0x80,0x200,0x800,0x2000,0x4000,0x8000,0x10000,0x20000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def n55_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x40000,0x80000,0x100000,0x200000,0x1000000,0x4000000,0x10000000]
def n55_C16 := toC16 n55_t.cuts
def n55_K16 := toC16 (n55_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_cfg : DagCfg true n55_R n55_T n55_E n55_t 7 7 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n55_PM n55_QM n55_C16 n55_K16 := mkDagCfg n55_B n55_tp (by decide +kernel)
def n55_d6_0 : List (List Nat) := [[w95,w120,w140,w177,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l6_0 : LevelN true n55_T 6 n55_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x1840000018402201,0x6cb65555b1d8d34a,0x2db6d]) n55_cfg (LevelN_nil true n55_T 5) rfl rfl (by decide +kernel)
def n55_d6 : List (List Nat) := n55_d6_0
theorem n55_l6 : LevelN true n55_T 6 n55_d6 := n55_l6_0
def n55_x6 := toC16 n55_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len6 : 1 = n55_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_L : LowN true n55_R n55_T 7 :=
  lowSearch n55_B n55_l6 (by decide +kernel)

def n62_T : Nat := 0x7aa07aa07aa07aa
def n62_R : List Nat := [0,1,2,3]
def n62_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_B : baseOK n62_T n62_R n62_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s0 : SliceProp true n62_R n62_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n62_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s1 : SliceProp true n62_R n62_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n62_B n38_B n38_L (by decide +kernel)
def n62_Z : List SliceD := [(0x3333,3,[0,3,2],false),(0xf0f,4,[0,3,1],false)]
theorem n62_Z_ok : ∀ s ∈ n62_Z, SliceProp true n62_R n62_T s := by
  simp only [n62_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n62_s0
  · exact n62_s1
def n62_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,0,2)]),(1,[]),(1,[(2,1,2)])]
def n62_t : Tabs := (n62_C.map (mkCut true n62_Z),[],[],[1,3,5,7,8,9,10],[0,2,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_tp : TabsP true n62_R n62_T n62_t :=
  mkTabsP (cutsGood n62_Z_ok (by decide +kernel)) (by decide +kernel)
def n62_PM : List Nat := [2,8,32,0x80,0x100,0x200,0x400]
def n62_QM : List Nat := [1,4,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n62_C16 := toC16 n62_t.cuts
def n62_K16 := toC16 (n62_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_cfg : DagCfg true n62_R n62_T n62_E n62_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n62_PM n62_QM n62_C16 n62_K16 := mkDagCfg n62_B n62_tp (by decide +kernel)
def n62_d4_0 : List (List Nat) := [[w95,w120,w140,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l4_0 : LevelN true n62_T 4 n62_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xac24]) n62_cfg (LevelN_nil true n62_T 3) rfl rfl (by decide +kernel)
def n62_d4 : List (List Nat) := n62_d4_0
theorem n62_l4 : LevelN true n62_T 4 n62_d4 := n62_l4_0
def n62_x4 := toC16 n62_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len4 : 1 = n62_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_L : LowN true n62_R n62_T 5 :=
  lowSearch n62_B n62_l4 (by decide +kernel)

def n63_T : Nat := 0x1e1e1e1e1e1e1e1e
def n63_R : List Nat := [0,1,2]
def n63_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_B : baseOK n63_T n63_R n63_E = true := by decide +kernel
def n63_Z : List SliceD := []
theorem n63_Z_ok : ∀ s ∈ n63_Z, SliceProp true n63_R n63_T s := by simp [n63_Z]
def n63_C : List (Nat × List (Nat × Nat × Nat)) := []
def n63_t : Tabs := (n63_C.map (mkCut true n63_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_tp : TabsP true n63_R n63_T n63_t :=
  mkTabsP (cutsGood n63_Z_ok (by decide +kernel)) (by decide +kernel)
def n63_PM : List Nat := [2,4,8,16]
def n63_QM : List Nat := [1,32,64,0x80]
def n63_C16 := toC16 n63_t.cuts
def n63_K16 := toC16 (n63_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_cfg : DagCfg true n63_R n63_T n63_E n63_t 0 0 15 4 4 16 0x1111 0xffff n63_PM n63_QM n63_C16 n63_K16 := mkDagCfg n63_B n63_tp (by decide +kernel)
def n63_d1_0 : List (List Nat) := [[w134,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l1_0 : LevelN true n63_T 1 n63_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n63_cfg (LevelN_nil true n63_T 0) rfl rfl (by decide +kernel)
def n63_d1 : List (List Nat) := n63_d1_0
theorem n63_l1 : LevelN true n63_T 1 n63_d1 := n63_l1_0
def n63_x1 := toC16 n63_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len1 : 1 = n63_d1.length := by decide +kernel
def n63_d2_0 : List (List Nat) := [[w95,w134,w140],[w134,w140],[w56,w120,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l2_0 : LevelN true n63_T 2 n63_d2_0 :=
  levelStep_fast (nl := 1) (nx := n63_x1) (hintWords 2 64 [0]) n63_cfg n63_l1 n63_len1 rfl (by decide +kernel)
def n63_d2 : List (List Nat) := n63_d2_0
theorem n63_l2 : LevelN true n63_T 2 n63_d2 := n63_l2_0
def n63_x2 := toC16 n63_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len2 : 3 = n63_d2.length := by decide +kernel
def n63_d3_0 : List (List Nat) := [[w95,w120,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l3_0 : LevelN true n63_T 3 n63_d3_0 :=
  levelStep_fast (nl := 3) (nx := n63_x2) (hintWords 8 21 [0x5458]) n63_cfg n63_l2 n63_len2 rfl (by decide +kernel)
def n63_d3 : List (List Nat) := n63_d3_0
theorem n63_l3 : LevelN true n63_T 3 n63_d3 := n63_l3_0
def n63_x3 := toC16 n63_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len3 : 1 = n63_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_L : LowN true n63_R n63_T 4 :=
  lowSearch n63_B n63_l3 (by decide +kernel)

def n70_T : Nat := 0x7fa07fa07fa07fa
def n70_R : List Nat := [0,1,2,3]
def n70_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_B : baseOK n70_T n70_R n70_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_s0 : SliceProp true n70_R n70_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n70_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_s1 : SliceProp true n70_R n70_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n70_B n63_B n63_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_s2 : SliceProp true n70_R n70_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n70_B n38_B n38_L (by decide +kernel)
def n70_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,3,1],false)]
theorem n70_Z_ok : ∀ s ∈ n70_Z, SliceProp true n70_R n70_T s := by
  simp only [n70_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n70_s0
  · exact n70_s1
  · exact n70_s2
def n70_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(0,[(1,0,2)]),(0,[(2,0,2),(1,1,3)]),(0,[(2,0,2)])]
def n70_t : Tabs := (n70_C.map (mkCut true n70_Z),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_tp : TabsP true n70_R n70_T n70_t :=
  mkTabsP (cutsGood n70_Z_ok (by decide +kernel)) (by decide +kernel)
def n70_PM : List Nat := [2,8,16,32,64,0x80,0x100,0x200,0x400]
def n70_QM : List Nat := [1,4,0x800,0x1000,0x2000,0x4000,0x8000]
def n70_C16 := toC16 n70_t.cuts
def n70_K16 := toC16 (n70_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_cfg : DagCfg true n70_R n70_T n70_E n70_t 6 6 127 9 7 128 0x102040810204081 0x7fffffffffffffff n70_PM n70_QM n70_C16 n70_K16 := mkDagCfg n70_B n70_tp (by decide +kernel)
def n70_d3_0 : List (List Nat) := [[w95,w120,w145,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_l3_0 : LevelN true n70_T 3 n70_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n70_cfg (LevelN_nil true n70_T 2) rfl rfl (by decide +kernel)
def n70_d3 : List (List Nat) := n70_d3_0
theorem n70_l3 : LevelN true n70_T 3 n70_d3 := n70_l3_0
def n70_x3 := toC16 n70_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_len3 : 1 = n70_d3.length := by decide +kernel
def n70_d4_0 : List (List Nat) := [[w93,w95,w120,w140,w177],[w95,w120,w140,w177,w199],[w14,w95,w120,w140,w177],[w78,w95,w120,w140,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_l4_0 : LevelN true n70_T 4 n70_d4_0 :=
  levelStep_fast (nl := 1) (nx := n70_x3) (hintWords 8 21 [0x2a8c522d1]) n70_cfg n70_l3 n70_len3 rfl (by decide +kernel)
def n70_d4 : List (List Nat) := n70_d4_0
theorem n70_l4 : LevelN true n70_T 4 n70_d4 := n70_l4_0
def n70_x4 := toC16 n70_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_len4 : 4 = n70_d4.length := by decide +kernel
def n70_d5_0 : List (List Nat) := [[w95,w120,w140,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_l5_0 : LevelN true n70_T 5 n70_d5_0 :=
  levelStep_fast (nl := 4) (nx := n70_x4) (hintWords 16 16 [0x9876000000121111,0x211111000000]) n70_cfg n70_l4 n70_len4 rfl (by decide +kernel)
def n70_d5 : List (List Nat) := n70_d5_0
theorem n70_l5 : LevelN true n70_T 5 n70_d5 := n70_l5_0
def n70_x5 := toC16 n70_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_len5 : 1 = n70_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_L : LowN true n70_R n70_T 6 :=
  lowSearch n70_B n70_l5 (by decide +kernel)

def n97_T : Nat := 0x3cdc00003cdc
def n97_R : List Nat := [0,1,2,3,4]
def n97_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,5,13),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_B : baseOK n97_T n97_R n97_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_s0 : SliceProp true n97_R n97_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n97_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_s1 : SliceProp true n97_R n97_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n97_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_s2 : SliceProp true n97_R n97_T (0xf0f0f0f0,5,[4,1,3,0],true) :=
  mkSlice (w := 4) n97_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_s3 : SliceProp true n97_R n97_T (0x55005500,4,[1,2,4],false) :=
  mkSlice (w := 8) n97_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_s4 : SliceProp true n97_R n97_T (0xffff,6,[0,1,2,3],false) :=
  mkSlice (w := 0) n97_B n40_B n40_L (by decide +kernel)
def n97_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0xf0f0f0f0,5,[4,1,3,0],true),(0x55005500,4,[1,2,4],false),(0xffff,6,[0,1,2,3],false)]
theorem n97_Z_ok : ∀ s ∈ n97_Z, SliceProp true n97_R n97_T s := by
  simp only [n97_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n97_s0
  · exact n97_s1
  · exact n97_s2
  · exact n97_s3
  · exact n97_s4
def n97_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def n97_t : Tabs := (n97_C.map (mkCut true n97_Z),[],[],[2,3,4,6,7,10,11,12,13],[0,1,5,8,9,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_tp : TabsP true n97_R n97_T n97_t :=
  mkTabsP (cutsGood n97_Z_ok (by decide +kernel)) (by decide +kernel)
def n97_PM : List Nat := [4,8,16,64,0x80,0x400,0x800,0x1000,0x2000]
def n97_QM : List Nat := [1,2,32,0x100,0x200,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n97_C16 := toC16 n97_t.cuts
def n97_K16 := toC16 (n97_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_cfg : DagCfg true n97_R n97_T n97_E n97_t 5 5 8388607 9 23 8388608 0x10000020000040000080000100000200000400000800001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff n97_PM n97_QM n97_C16 n97_K16 := mkDagCfg n97_B n97_tp (by decide +kernel)
def n97_d6_0 : List (List Nat) := [[w95,w120,w140,w177,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_l6_0 : LevelN true n97_T 6 n97_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x1000040200000040,0x24949248db692400,0x1c6db512492]) n97_cfg (LevelN_nil true n97_T 5) rfl rfl (by decide +kernel)
def n97_d6 : List (List Nat) := n97_d6_0
theorem n97_l6 : LevelN true n97_T 6 n97_d6 := n97_l6_0
def n97_x6 := toC16 n97_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_len6 : 1 = n97_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_L : LowN true n97_R n97_T 7 :=
  lowSearch n97_B n97_l6 (by decide +kernel)

def n99_T : Nat := 0xeac2eac2eac2eac2
def n99_R : List Nat := [0,1,2,3]
def n99_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_B : baseOK n99_T n99_R n99_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_s0 : SliceProp true n99_R n99_T (0xaaaa,4,[1,2,3],true) :=
  mkSlice (w := 1) n99_B n30_B n30_L (by decide +kernel)
def n99_Z : List SliceD := [(0xaaaa,4,[1,2,3],true)]
theorem n99_Z_ok : ∀ s ∈ n99_Z, SliceProp true n99_R n99_T s := by
  simp only [n99_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n99_s0
def n99_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n99_t : Tabs := (n99_C.map (mkCut true n99_Z),[],[],[1,6,7,9,11,13,14,15],[0,2,3,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_tp : TabsP true n99_R n99_T n99_t :=
  mkTabsP (cutsGood n99_Z_ok (by decide +kernel)) (by decide +kernel)
def n99_PM : List Nat := [2,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n99_QM : List Nat := [1,4,8,16,32,0x100,0x400,0x1000]
def n99_C16 := toC16 n99_t.cuts
def n99_K16 := toC16 (n99_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_cfg : DagCfg true n99_R n99_T n99_E n99_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n99_PM n99_QM n99_C16 n99_K16 := mkDagCfg n99_B n99_tp (by decide +kernel)
def n99_d4_0 : List (List Nat) := [[w95,w120,w140,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_l4_0 : LevelN true n99_T 4 n99_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n99_cfg (LevelN_nil true n99_T 3) rfl rfl (by decide +kernel)
def n99_d4 : List (List Nat) := n99_d4_0
theorem n99_l4 : LevelN true n99_T 4 n99_d4 := n99_l4_0
def n99_x4 := toC16 n99_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_len4 : 1 = n99_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_L : LowN true n99_R n99_T 5 :=
  lowSearch n99_B n99_l4 (by decide +kernel)

def n100_T : Nat := 0xaee0aee0aee0aee
def n100_R : List Nat := [0,1,2,3]
def n100_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_B : baseOK n100_T n100_R n100_E = true := by decide +kernel
def n100_Z : List SliceD := []
theorem n100_Z_ok : ∀ s ∈ n100_Z, SliceProp true n100_R n100_T s := by simp [n100_Z]
def n100_C : List (Nat × List (Nat × Nat × Nat)) := []
def n100_t : Tabs := (n100_C.map (mkCut true n100_Z),[],[],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_tp : TabsP true n100_R n100_T n100_t :=
  mkTabsP (cutsGood n100_Z_ok (by decide +kernel)) (by decide +kernel)
def n100_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x800]
def n100_QM : List Nat := [1,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n100_C16 := toC16 n100_t.cuts
def n100_K16 := toC16 (n100_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_cfg : DagCfg true n100_R n100_T n100_E n100_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n100_PM n100_QM n100_C16 n100_K16 := mkDagCfg n100_B n100_tp (by decide +kernel)
def n100_d3_0 : List (List Nat) := [[w95,w120,w140,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l3_0 : LevelN true n100_T 3 n100_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n100_cfg (LevelN_nil true n100_T 2) rfl rfl (by decide +kernel)
def n100_d3 : List (List Nat) := n100_d3_0
theorem n100_l3 : LevelN true n100_T 3 n100_d3 := n100_l3_0
def n100_x3 := toC16 n100_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_len3 : 1 = n100_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_L : LowN true n100_R n100_T 4 :=
  lowSearch n100_B n100_l3 (by decide +kernel)

def n101_T : Nat := 0x666066606660666
def n101_R : List Nat := [0,1,2,3]
def n101_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_B : baseOK n101_T n101_R n101_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_s0 : SliceProp true n101_R n101_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n101_B n30_B n30_L (by decide +kernel)
def n101_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n101_Z_ok : ∀ s ∈ n101_Z, SliceProp true n101_R n101_T s := by
  simp only [n101_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n101_s0
def n101_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n101_t : Tabs := (n101_C.map (mkCut true n101_Z),[],[],[1,2,5,6,9,10],[0,3,4,7,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_tp : TabsP true n101_R n101_T n101_t :=
  mkTabsP (cutsGood n101_Z_ok (by decide +kernel)) (by decide +kernel)
def n101_PM : List Nat := [2,4,32,64,0x200,0x400]
def n101_QM : List Nat := [1,8,16,0x80,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n101_C16 := toC16 n101_t.cuts
def n101_K16 := toC16 (n101_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_cfg : DagCfg true n101_R n101_T n101_E n101_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n101_PM n101_QM n101_C16 n101_K16 := mkDagCfg n101_B n101_tp (by decide +kernel)
def n101_d4_0 : List (List Nat) := [[w95,w120,w140,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l4_0 : LevelN true n101_T 4 n101_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n101_cfg (LevelN_nil true n101_T 3) rfl rfl (by decide +kernel)
def n101_d4 : List (List Nat) := n101_d4_0
theorem n101_l4 : LevelN true n101_T 4 n101_d4 := n101_l4_0
def n101_x4 := toC16 n101_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_len4 : 1 = n101_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_L : LowN true n101_R n101_T 5 :=
  lowSearch n101_B n101_l4 (by decide +kernel)

def n102_T : Nat := 0x6a6e6e006a6e6e
def n102_R : List Nat := [0,1,2,3,4]
def n102_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,17,25),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_B : baseOK n102_T n102_R n102_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_s0 : SliceProp true n102_R n102_T (0xcccccccc,5,[4,0,2,3],true) :=
  mkSlice (w := 2) n102_B n99_B n99_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_s1 : SliceProp true n102_R n102_T (0xf0f0f0f,4,[0,1,3,4],false) :=
  mkSlice (w := 0) n102_B n100_B n100_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_s2 : SliceProp true n102_R n102_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n102_B n101_B n101_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_s3 : SliceProp true n102_R n102_T (0xff00ff,6,[4,0,1,2],false) :=
  mkSlice (w := 0) n102_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_s4 : SliceProp true n102_R n102_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n102_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_s5 : SliceProp true n102_R n102_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n102_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_s6 : SliceProp true n102_R n102_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n102_B n48_B n48_L (by decide +kernel)
def n102_Z : List SliceD := [(0xcccccccc,5,[4,0,2,3],true),(0xf0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff,6,[4,0,1,2],false),(0xff00ff00,5,[0,1,2,4],false),(0xff,4,[0,1,2],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n102_Z_ok : ∀ s ∈ n102_Z, SliceProp true n102_R n102_T s := by
  simp only [n102_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n102_s0
  · exact n102_s1
  · exact n102_s2
  · exact n102_s3
  · exact n102_s4
  · exact n102_s5
  · exact n102_s6
def n102_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(4,[(2,1,2)]),(4,[]),(0,[]),(2,[]),(6,[]),(5,[]),(3,[(0,1,2)]),(6,[(0,1,2)]),(3,[(3,1,2),(0,2,3)]),(3,[(3,1,2)]),(4,[(0,0,2)]),(3,[(0,1,3)]),(3,[(3,1,3)]),(4,[(0,1,2)]),(3,[(0,2,3)]),(2,[(3,2,3)]),(5,[(0,1,2)]),(0,[(2,0,3)]),(6,[(2,1,2)]),(5,[(2,1,2)]),(3,[(2,2,3)]),(3,[])]
def n102_t : Tabs := (n102_C.map (mkCut true n102_Z),[],[[]],[1,2,3,5,6,9,10,11,13,14,17,19,21,22],[0,4,7,8,12,15,16,18,20,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_tp : TabsP true n102_R n102_T n102_t :=
  mkTabsP (cutsGood n102_Z_ok (by decide +kernel)) (by decide +kernel)
def n102_PM : List Nat := [2,4,8,32,64,0x200,0x400,0x800,0x2000,0x4000,0x20000,0x80000,0x200000,0x400000]
def n102_QM : List Nat := [1,16,0x80,0x100,0x1000,0x8000,0x10000,0x40000,0x100000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n102_C16 := toC16 n102_t.cuts
def n102_K16 := toC16 (n102_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_cfg : DagCfg true n102_R n102_T n102_E n102_t 23 23 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n102_PM n102_QM n102_C16 n102_K16 := mkDagCfg n102_B n102_tp (by decide +kernel)
def n102_d4_0 : List (List Nat) := [[w58,w75,w140,w177,w209],[w75,w105,w132,w177,w209],[w58,w75,w105,w177,w209],[w30,w75,w95,w105,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_l4_0 : LevelN true n102_T 4 n102_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n102_cfg (LevelN_nil true n102_T 3) rfl rfl (by decide +kernel)
def n102_d4 : List (List Nat) := n102_d4_0
theorem n102_l4 : LevelN true n102_T 4 n102_d4 := n102_l4_0
def n102_x4 := toC16 n102_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_len4 : 4 = n102_d4.length := by decide +kernel
def n102_d5_0 : List (List Nat) := [[w75,w87,w95,w140,w177,w209],[w30,w87,w95,w120,w140,w209],[w75,w95,w105,w140,w177,w209],[w75,w95,w105,w177,w209],[w30,w75,w95,w120,w140,w209],[w76,w95,w120,w140,w177,w209],[w30,w90,w95,w120,w140,w209],[w89,w95,w120,w140,w177,w209],[w30,w77,w95,w120,w140,w209],[w95,w120,w132,w140,w177,w209],[w58,w95,w120,w140,w177,w209],[w30,w95,w105,w120,w140,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_l5_0 : LevelN true n102_T 5 n102_d5_0 :=
  levelStep_fast (nl := 4) (nx := n102_x4) (hintWords 32 12 [0xce10821063b9080,0x208c0000200eb49,0x42e0]) n102_cfg n102_l4 n102_len4 rfl (by decide +kernel)
def n102_d5_1 : List (List Nat) := [[w95,w105,w120,w132,w177,w209],[w58,w95,w105,w120,w177,w209],[w30,w95,w105,w120,w209],[w30,w41,w95,w120,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_l5_1 : LevelN true n102_T 5 n102_d5_1 :=
  levelStep_fast (nl := 4) (nx := n102_x4) (hintWords 32 12 [0x739d920dd120f00,0x3a130a10186a48]) n102_cfg n102_l4 n102_len4 rfl (by decide +kernel)
def n102_d5 : List (List Nat) := (n102_d5_0 ++ n102_d5_1)
theorem n102_l5 : LevelN true n102_T 5 n102_d5 := (LevelN_append n102_l5_0 n102_l5_1)
def n102_x5 := toC16 n102_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_len5 : 16 = n102_d5.length := by decide +kernel
def n102_d6_0 : List (List Nat) := [[w87,w95,w120,w140,w177,w209],[w75,w95,w120,w140,w177,w209],[w90,w95,w120,w140,w177,w209],[w77,w95,w120,w140,w177,w209],[w95,w105,w120,w140,w177,w209],[w95,w105,w120,w177,w209],[w41,w95,w120,w177,w209],[w30,w95,w120,w140,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_l6_0 : LevelN true n102_T 6 n102_d6_0 :=
  levelStep_fast (nl := 16) (nx := n102_x5) (hintWords 64 10 [0x860041000d70c3,0x5c30c3185146182,0x1000d70c36070c3,0x185146182086004,0x2830da6430c30d7,0x1c00300401b,0x106005006002,0x1d3040002c4000,0x200001e003004,0x100006005006,0x190c086001f344,0x2000003000104,0x1000c00c6005006,0x800400e008200,0xc30c09230223c4,0x20845138e45a0c3,0x2004403800c40d1,0x2082030ce383440,0x10494e20e3d10c8,0x104041103103104,0x415030c30c44d3,0xc30410d44d3514,0xa60530555034d3,0x82082082082082,0x41d6d2498142082,0x4129621451457d0,0x1451451451454a6]) n102_cfg n102_l5 n102_len5 rfl (by decide +kernel)
def n102_d6 : List (List Nat) := n102_d6_0
theorem n102_l6 : LevelN true n102_T 6 n102_d6 := n102_l6_0
def n102_x6 := toC16 n102_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_len6 : 8 = n102_d6.length := by decide +kernel
def n102_d7_0 : List (List Nat) := [[w95,w120,w140,w177,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_l7_0 : LevelN true n102_T 7 n102_d7_0 :=
  levelStep_fast (nl := 8) (nx := n102_x6) (hintWords 32 12 [0x30846d1099c0c77,0x1187d20f9b314a6,0x298821186529862,0xf08a2b1885]) n102_cfg n102_l6 n102_len6 rfl (by decide +kernel)
def n102_d7 : List (List Nat) := n102_d7_0
theorem n102_l7 : LevelN true n102_T 7 n102_d7 := n102_l7_0
def n102_x7 := toC16 n102_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_len7 : 1 = n102_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_L : LowN true n102_R n102_T 8 :=
  lowSearch n102_B n102_l7 (by decide +kernel)

def n105_T : Nat := 0xffe0ffe0ffe0ffe
def n105_R : List Nat := [0,1,2,3]
def n105_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_B : baseOK n105_T n105_R n105_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_s0 : SliceProp true n105_R n105_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n105_B n29_B n29_L (by decide +kernel)
def n105_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n105_Z_ok : ∀ s ∈ n105_Z, SliceProp true n105_R n105_T s := by
  simp only [n105_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n105_s0
def n105_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n105_t : Tabs := (n105_C.map (mkCut true n105_Z),[],[],[1,2,3,4,5,6,7,8,9,10,11],[0,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_tp : TabsP true n105_R n105_T n105_t :=
  mkTabsP (cutsGood n105_Z_ok (by decide +kernel)) (by decide +kernel)
def n105_PM : List Nat := [2,4,8,16,32,64,0x80,0x100,0x200,0x400,0x800]
def n105_QM : List Nat := [1,0x1000,0x2000,0x4000,0x8000]
def n105_C16 := toC16 n105_t.cuts
def n105_K16 := toC16 (n105_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_cfg : DagCfg true n105_R n105_T n105_E n105_t 5 5 31 11 5 32 0x4210842108421 0x7fffffffffffff n105_PM n105_QM n105_C16 n105_K16 := mkDagCfg n105_B n105_tp (by decide +kernel)
def n105_d4_0 : List (List Nat) := [[w95,w120,w140,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_l4_0 : LevelN true n105_T 4 n105_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n105_cfg (LevelN_nil true n105_T 3) rfl rfl (by decide +kernel)
def n105_d4 : List (List Nat) := n105_d4_0
theorem n105_l4 : LevelN true n105_T 4 n105_d4 := n105_l4_0
def n105_x4 := toC16 n105_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_len4 : 1 = n105_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_L : LowN true n105_R n105_T 5 :=
  lowSearch n105_B n105_l4 (by decide +kernel)

def n106_T : Nat := 0x776077607760776
def n106_R : List Nat := [0,1,2,3]
def n106_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_B : baseOK n106_T n106_R n106_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s0 : SliceProp true n106_R n106_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n106_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s1 : SliceProp true n106_R n106_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n106_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s2 : SliceProp true n106_R n106_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n106_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s3 : SliceProp true n106_R n106_T (0xff,4,[2,0,1],false) :=
  mkSlice (w := 0) n106_B n29_B n29_L (by decide +kernel)
def n106_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[3,0,1],false),(0xff,4,[2,0,1],false)]
theorem n106_Z_ok : ∀ s ∈ n106_Z, SliceProp true n106_R n106_T s := by
  simp only [n106_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n106_s0
  · exact n106_s1
  · exact n106_s2
  · exact n106_s3
def n106_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(1,0,1)]),(0,[(2,0,1),(1,2,3)]),(0,[(2,0,2)]),(3,[]),(1,[(1,0,1)]),(0,[(1,0,2)]),(3,[(1,0,1)])]
def n106_t : Tabs := (n106_C.map (mkCut true n106_Z),[],[[],[2],[0],[0,2],[1,0,2,1],[1,0,2,1,2]],[1,2,4,5,6,8,9,10],[0,3,7,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_tp : TabsP true n106_R n106_T n106_t :=
  mkTabsP (cutsGood n106_Z_ok (by decide +kernel)) (by decide +kernel)
def n106_PM : List Nat := [2,4,16,32,64,0x100,0x200,0x400]
def n106_QM : List Nat := [1,8,0x80,0x800,0x1000,0x2000,0x4000,0x8000]
def n106_C16 := toC16 n106_t.cuts
def n106_K16 := toC16 (n106_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_cfg : DagCfg true n106_R n106_T n106_E n106_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n106_PM n106_QM n106_C16 n106_K16 := mkDagCfg n106_B n106_tp (by decide +kernel)
def n106_d3_0 : List (List Nat) := [[w95,w120,w140,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l3_0 : LevelN true n106_T 3 n106_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n106_cfg (LevelN_nil true n106_T 2) rfl rfl (by decide +kernel)
def n106_d3 : List (List Nat) := n106_d3_0
theorem n106_l3 : LevelN true n106_T 3 n106_d3 := n106_l3_0
def n106_x3 := toC16 n106_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_len3 : 1 = n106_d3.length := by decide +kernel
def n106_d4_0 : List (List Nat) := [[w95,w120,w140,w171,w177],[w18,w95,w120,w140,w177],[w95,w120,w140,w199,w203],[w25,w95,w120,w140,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l4_0 : LevelN true n106_T 4 n106_d4_0 :=
  levelStep_fast (nl := 1) (nx := n106_x3) (hintWords 16 16 [0x852b3]) n106_cfg n106_l3 n106_len3 rfl (by decide +kernel)
def n106_d4 : List (List Nat) := n106_d4_0
theorem n106_l4 : LevelN true n106_T 4 n106_d4 := n106_l4_0
def n106_x4 := toC16 n106_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_len4 : 4 = n106_d4.length := by decide +kernel
def n106_d5_0 : List (List Nat) := [[w95,w120,w134,w140,w177],[w95,w120,w140,w168,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l5_0 : LevelN true n106_T 5 n106_d5_0 :=
  levelStep_fast (nl := 4) (nx := n106_x4) (hintWords 64 10 [0x80001001000000,0x70062ce1823ca,0x42400802002000,0x35a18908001d04a,6]) n106_cfg n106_l4 n106_len4 rfl (by decide +kernel)
def n106_d5 : List (List Nat) := n106_d5_0
theorem n106_l5 : LevelN true n106_T 5 n106_d5 := n106_l5_0
def n106_x5 := toC16 n106_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_len5 : 2 = n106_d5.length := by decide +kernel
def n106_d6_0 : List (List Nat) := [[w95,w120,w140,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l6_0 : LevelN true n106_T 6 n106_d6_0 :=
  levelStep_fast (nl := 2) (nx := n106_x5) (hintWords 32 12 [0x301a01016008140,0x30a4230621105e1]) n106_cfg n106_l5 n106_len5 rfl (by decide +kernel)
def n106_d6 : List (List Nat) := n106_d6_0
theorem n106_l6 : LevelN true n106_T 6 n106_d6 := n106_l6_0
def n106_x6 := toC16 n106_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_len6 : 1 = n106_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_L : LowN true n106_R n106_T 7 :=
  lowSearch n106_B n106_l6 (by decide +kernel)

def n107_T : Nat := 0x7f7f6e007f7f6e
def n107_R : List Nat := [0,1,2,3,4]
def n107_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,0,8),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_B : baseOK n107_T n107_R n107_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s0 : SliceProp true n107_R n107_T (0x5050505,4,[1,3,4],false) :=
  mkSlice (w := 0) n107_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s1 : SliceProp true n107_R n107_T (0x3030303,4,[0,3,4],false) :=
  mkSlice (w := 0) n107_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s2 : SliceProp true n107_R n107_T (0xf0f0f0f,5,[0,1,3,4],false) :=
  mkSlice (w := 0) n107_B n105_B n105_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s3 : SliceProp true n107_R n107_T (0xf0f0f0f0,7,[0,1,3,4],false) :=
  mkSlice (w := 4) n107_B n106_B n106_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s4 : SliceProp true n107_R n107_T (0xff00ff,5,[4,0,1,2],false) :=
  mkSlice (w := 0) n107_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s5 : SliceProp true n107_R n107_T (0xffff,5,[3,0,1,2],false) :=
  mkSlice (w := 0) n107_B n42_B n42_L (by decide +kernel)
def n107_Z : List SliceD := [(0x5050505,4,[1,3,4],false),(0x3030303,4,[0,3,4],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xf0f0f0f0,7,[0,1,3,4],false),(0xff00ff,5,[4,0,1,2],false),(0xffff,5,[3,0,1,2],false)]
theorem n107_Z_ok : ∀ s ∈ n107_Z, SliceProp true n107_R n107_T s := by
  simp only [n107_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n107_s0
  · exact n107_s1
  · exact n107_s2
  · exact n107_s3
  · exact n107_s4
  · exact n107_s5
def n107_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(4,[]),(5,[]),(1,[]),(3,[(1,0,1)]),(3,[]),(3,[(1,0,2)]),(3,[(1,0,3)]),(3,[(1,1,2)]),(3,[(1,1,3)]),(3,[(1,2,3)])]
def n107_t : Tabs := (n107_C.map (mkCut true n107_Z),[],[],[1,2,3,5,6,8,9,10,11,12,13,14,16,17,18,19,20,21,22],[0,4,7,15,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_tp : TabsP true n107_R n107_T n107_t :=
  mkTabsP (cutsGood n107_Z_ok (by decide +kernel)) (by decide +kernel)
def n107_PM : List Nat := [2,4,8,32,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000]
def n107_QM : List Nat := [1,16,0x80,0x8000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n107_C16 := toC16 n107_t.cuts
def n107_K16 := toC16 (n107_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_cfg : DagCfg true n107_R n107_T n107_E n107_t 12 12 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n107_PM n107_QM n107_C16 n107_K16 := mkDagCfg n107_B n107_tp (by decide +kernel)
def n107_d7_0 : List (List Nat) := [[w95,w120,w140,w177,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l7_0 : LevelN true n107_T 7 n107_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x8320721600614050,0x34a3249216446130,0x32b231632162]) n107_cfg (LevelN_nil true n107_T 6) rfl rfl (by decide +kernel)
def n107_d7 : List (List Nat) := n107_d7_0
theorem n107_l7 : LevelN true n107_T 7 n107_d7 := n107_l7_0
def n107_x7 := toC16 n107_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_len7 : 1 = n107_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_L : LowN true n107_R n107_T 8 :=
  lowSearch n107_B n107_l7 (by decide +kernel)

def n108_T : Nat := 0xbfa0bfa0bfa0bfa
def n108_R : List Nat := [0,1,2,3]
def n108_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_B : baseOK n108_T n108_R n108_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s0 : SliceProp true n108_R n108_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n108_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s1 : SliceProp true n108_R n108_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n108_B n6_B n6_L (by decide +kernel)
def n108_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,3,[0,2,3],false)]
theorem n108_Z_ok : ∀ s ∈ n108_Z, SliceProp true n108_R n108_T s := by
  simp only [n108_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n108_s0
  · exact n108_s1
def n108_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n108_t : Tabs := (n108_C.map (mkCut true n108_Z),[],[],[1,3,4,5,6,7,8,9,11],[0,2,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_tp : TabsP true n108_R n108_T n108_t :=
  mkTabsP (cutsGood n108_Z_ok (by decide +kernel)) (by decide +kernel)
def n108_PM : List Nat := [2,8,16,32,64,0x80,0x100,0x200,0x800]
def n108_QM : List Nat := [1,4,0x400,0x1000,0x2000,0x4000,0x8000]
def n108_C16 := toC16 n108_t.cuts
def n108_K16 := toC16 (n108_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_cfg : DagCfg true n108_R n108_T n108_E n108_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n108_PM n108_QM n108_C16 n108_K16 := mkDagCfg n108_B n108_tp (by decide +kernel)
def n108_d4_0 : List (List Nat) := [[w95,w120,w140,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l4_0 : LevelN true n108_T 4 n108_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x14e4]) n108_cfg (LevelN_nil true n108_T 3) rfl rfl (by decide +kernel)
def n108_d4 : List (List Nat) := n108_d4_0
theorem n108_l4 : LevelN true n108_T 4 n108_d4 := n108_l4_0
def n108_x4 := toC16 n108_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_len4 : 1 = n108_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_L : LowN true n108_R n108_T 5 :=
  lowSearch n108_B n108_l4 (by decide +kernel)

def n109_T : Nat := 0x3fddcc003fddcc
def n109_R : List Nat := [0,1,2,3,4]
def n109_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,18,22),(3,0,8),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_B : baseOK n109_T n109_R n109_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s0 : SliceProp true n109_R n109_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n109_B n70_B n70_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s1 : SliceProp true n109_R n109_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n109_B n62_B n62_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s2 : SliceProp true n109_R n109_T (0xf0f0f0f,5,[1,0,4,3],false) :=
  mkSlice (w := 0) n109_B n108_B n108_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s3 : SliceProp true n109_R n109_T (0x550055,4,[1,4,2],false) :=
  mkSlice (w := 0) n109_B n38_B n38_L (by decide +kernel)
def n109_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0xf0f0f0f,5,[1,0,4,3],false),(0x550055,4,[1,4,2],false)]
theorem n109_Z_ok : ∀ s ∈ n109_Z, SliceProp true n109_R n109_T s := by
  simp only [n109_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n109_s0
  · exact n109_s1
  · exact n109_s2
  · exact n109_s3
def n109_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(3,[]),(2,[]),(0,[(2,0,1)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(3,1,3)])]
def n109_t : Tabs := (n109_C.map (mkCut true n109_Z),[],[],[2,3,6,7,8,10,11,12,14,15,16,17,18,19,20,21],[0,1,4,5,9,13,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_tp : TabsP true n109_R n109_T n109_t :=
  mkTabsP (cutsGood n109_Z_ok (by decide +kernel)) (by decide +kernel)
def n109_PM : List Nat := [4,8,64,0x80,0x100,0x400,0x800,0x1000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000]
def n109_QM : List Nat := [1,2,16,32,0x200,0x2000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n109_C16 := toC16 n109_t.cuts
def n109_K16 := toC16 (n109_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_cfg : DagCfg true n109_R n109_T n109_E n109_t 9 9 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n109_PM n109_QM n109_C16 n109_K16 := mkDagCfg n109_B n109_tp (by decide +kernel)
def n109_d6_0 : List (List Nat) := [[w95,w120,w140,w177,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l6_0 : LevelN true n109_T 6 n109_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x100000010000,0x1111232222010000,0x8222222221227654,0x1111]) n109_cfg (LevelN_nil true n109_T 5) rfl rfl (by decide +kernel)
def n109_d6 : List (List Nat) := n109_d6_0
theorem n109_l6 : LevelN true n109_T 6 n109_d6 := n109_l6_0
def n109_x6 := toC16 n109_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_len6 : 1 = n109_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_L : LowN true n109_R n109_T 7 :=
  lowSearch n109_B n109_l6 (by decide +kernel)

def n114_T : Nat := 0x76607770faa0afa
def n114_R : List Nat := [0,1,2,3,4,5]
def n114_E : List (Nat × Nat × Nat) := [(0,0,1),(1,33,35),(2,0,4),(3,4,12),(4,4,20),(5,0,32)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_B : baseOK n114_T n114_R n114_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s0 : SliceProp true n114_R n114_T (0x5555555555555555,8,[5,1,4,3,2],false) :=
  mkSlice (w := 0) n114_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s1 : SliceProp true n114_R n114_T (0xf0f0f0f0f0f0f0f,8,[3,4,0,5,1],false) :=
  mkSlice (w := 0) n114_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s2 : SliceProp true n114_R n114_T (0xf0f0f0f0f0f0f0f0,6,[3,1,5,0,4],true) :=
  mkSlice (w := 4) n114_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s3 : SliceProp true n114_R n114_T (0xff00ff00ff00ff00,6,[4,0,5,1,2],false) :=
  mkSlice (w := 8) n114_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s4 : SliceProp true n114_R n114_T (0xffff0000ffff,7,[0,5,1,2,3],false) :=
  mkSlice (w := 0) n114_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s5 : SliceProp true n114_R n114_T (0xffff0000ffff0000,7,[0,1,5,3,2],false) :=
  mkSlice (w := 16) n114_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s6 : SliceProp true n114_R n114_T (0x33333333,6,[0,4,3,2],false) :=
  mkSlice (w := 0) n114_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s7 : SliceProp true n114_R n114_T (0xffffffff00000000,7,[2,0,1,3,4],true) :=
  mkSlice (w := 32) n114_B n55_B n55_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s8 : SliceProp true n114_R n114_T (0x1111111111111111,6,[5,3,4,2],false) :=
  mkSlice (w := 0) n114_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s9 : SliceProp true n114_R n114_T (0x4444444444444444,6,[5,4,3,2],false) :=
  mkSlice (w := 2) n114_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s10 : SliceProp true n114_R n114_T (0x505050505050505,4,[5,3,4,1],false) :=
  mkSlice (w := 0) n114_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s11 : SliceProp true n114_R n114_T (0x55005500550055,4,[5,1,2,4],false) :=
  mkSlice (w := 0) n114_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s12 : SliceProp true n114_R n114_T (0xaaaa5555aaaa5555,7,[0,5,1,2,3],false) :=
  mkEqSlice (src := 0) (dst := 4) n114_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s13 : SliceProp true n114_R n114_T (0x111100001111,3,[5,2,3],false) :=
  mkSlice (w := 0) n114_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s14 : SliceProp true n114_R n114_T (0x5555000055550000,4,[1,5,3,2],false) :=
  mkSlice (w := 16) n114_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s15 : SliceProp true n114_R n114_T (0x11111111,5,[3,4,2],false) :=
  mkSlice (w := 0) n114_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s16 : SliceProp true n114_R n114_T (0x5555555500000000,4,[2,3,4,1],true) :=
  mkSlice (w := 32) n114_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s17 : SliceProp true n114_R n114_T (0x303030303030303,4,[0,3,5,4],false) :=
  mkSlice (w := 0) n114_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s18 : SliceProp true n114_R n114_T (0xc0c0c0c0c0c0c0c,5,[3,4,0,5],false) :=
  mkSlice (w := 2) n114_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s19 : SliceProp true n114_R n114_T (0xc0c0c0c0c0c0c0c0,5,[3,0,5,4],true) :=
  mkSlice (w := 6) n114_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s20 : SliceProp true n114_R n114_T (0xcc00cc00cc00cc,5,[2,4,0,5],false) :=
  mkSlice (w := 2) n114_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s21 : SliceProp true n114_R n114_T (0xcc00cc00cc00cc00,5,[4,0,5,2],false) :=
  mkSlice (w := 10) n114_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s22 : SliceProp true n114_R n114_T (0x333300003333,4,[0,5,2,3],false) :=
  mkSlice (w := 0) n114_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s23 : SliceProp true n114_R n114_T (0xcccc0000cccc,6,[0,5,2,3],false) :=
  mkSlice (w := 2) n114_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s24 : SliceProp true n114_R n114_T (0x33330000,3,[0,3,2],false) :=
  mkSlice (w := 16) n114_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s25 : SliceProp true n114_R n114_T (0xcccc0000cccc0000,6,[0,5,3,2],false) :=
  mkSlice (w := 18) n114_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s26 : SliceProp true n114_R n114_T (0xcccccccc,6,[0,4,3,2],false) :=
  mkSlice (w := 2) n114_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s27 : SliceProp true n114_R n114_T (0x3333333300000000,4,[2,3,4,0],true) :=
  mkSlice (w := 32) n114_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s28 : SliceProp true n114_R n114_T (0xf00ff00ff00ff00f,7,[4,0,5,1,2],false) :=
  mkEqSlice (src := 2) (dst := 3) n114_B n97_B n97_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s29 : SliceProp true n114_R n114_T (0xf000f000f000f,6,[4,0,5,1],false) :=
  mkSlice (w := 0) n114_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s30 : SliceProp true n114_R n114_T (0xf000f000f000f0,5,[1,5,0,4],true) :=
  mkSlice (w := 4) n114_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s31 : SliceProp true n114_R n114_T (0xf000f000f000f00,5,[4,0,5,1],false) :=
  mkSlice (w := 8) n114_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s32 : SliceProp true n114_R n114_T (0xf0f00f0ff0f00f0f,8,[0,5,1,3,2],false) :=
  mkEqSlice (src := 2) (dst := 4) n114_B n102_B n102_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s33 : SliceProp true n114_R n114_T (0xf0000000f,4,[0,5,1],false) :=
  mkSlice (w := 0) n114_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s34 : SliceProp true n114_R n114_T (0xf0f00000f0f0000,5,[3,0,1,5],false) :=
  mkSlice (w := 16) n114_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s35 : SliceProp true n114_R n114_T (0xf0f00000f0f00000,5,[0,1,5,3],false) :=
  mkSlice (w := 20) n114_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s36 : SliceProp true n114_R n114_T (0xf0f0f0f00000000,5,[0,1,4,3],true) :=
  mkSlice (w := 32) n114_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s37 : SliceProp true n114_R n114_T (0xf0f0f0f000000000,5,[3,0,1,4],true) :=
  mkSlice (w := 36) n114_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s38 : SliceProp true n114_R n114_T (0xff0000ffff0000ff,8,[0,5,1,2,3],false) :=
  mkEqSlice (src := 3) (dst := 4) n114_B n107_B n107_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s39 : SliceProp true n114_R n114_T (0xff000000ff,5,[2,0,5,1],false) :=
  mkSlice (w := 0) n114_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s40 : SliceProp true n114_R n114_T (0xff000000ff00,5,[0,5,1,2],false) :=
  mkSlice (w := 8) n114_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s41 : SliceProp true n114_R n114_T (0xf0000000f0000,4,[0,1,5],false) :=
  mkSlice (w := 16) n114_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s42 : SliceProp true n114_R n114_T (0xff00ff0000ff00ff,7,[4,0,1,2,3],false) :=
  mkEqSlice (src := 3) (dst := 5) n114_B n109_B n109_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s43 : SliceProp true n114_R n114_T (0xf000f00000000,4,[0,1,4],true) :=
  mkSlice (w := 32) n114_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s44 : SliceProp true n114_R n114_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n114_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s45 : SliceProp true n114_R n114_T (0xffff000000000000,6,[0,1,3,2],false) :=
  mkSlice (w := 48) n114_B n31_B n31_L (by decide +kernel)
def n114_Z : List SliceD := [(0x5555555555555555,8,[5,1,4,3,2],false),(0xf0f0f0f0f0f0f0f,8,[3,4,0,5,1],false),(0xf0f0f0f0f0f0f0f0,6,[3,1,5,0,4],true),(0xff00ff00ff00ff00,6,[4,0,5,1,2],false),(0xffff0000ffff,7,[0,5,1,2,3],false),(0xffff0000ffff0000,7,[0,1,5,3,2],false),(0x33333333,6,[0,4,3,2],false),(0xffffffff00000000,7,[2,0,1,3,4],true),(0x1111111111111111,6,[5,3,4,2],false),(0x4444444444444444,6,[5,4,3,2],false),(0x505050505050505,4,[5,3,4,1],false),(0x55005500550055,4,[5,1,2,4],false),(0xaaaa5555aaaa5555,7,[0,5,1,2,3],false),(0x111100001111,3,[5,2,3],false),(0x5555000055550000,4,[1,5,3,2],false),(0x11111111,5,[3,4,2],false),(0x5555555500000000,4,[2,3,4,1],true),(0x303030303030303,4,[0,3,5,4],false),(0xc0c0c0c0c0c0c0c,5,[3,4,0,5],false),(0xc0c0c0c0c0c0c0c0,5,[3,0,5,4],true),(0xcc00cc00cc00cc,5,[2,4,0,5],false),(0xcc00cc00cc00cc00,5,[4,0,5,2],false),(0x333300003333,4,[0,5,2,3],false),(0xcccc0000cccc,6,[0,5,2,3],false),(0x33330000,3,[0,3,2],false),(0xcccc0000cccc0000,6,[0,5,3,2],false),(0xcccccccc,6,[0,4,3,2],false),(0x3333333300000000,4,[2,3,4,0],true),(0xf00ff00ff00ff00f,7,[4,0,5,1,2],false),(0xf000f000f000f,6,[4,0,5,1],false),(0xf000f000f000f0,5,[1,5,0,4],true),(0xf000f000f000f00,5,[4,0,5,1],false),(0xf0f00f0ff0f00f0f,8,[0,5,1,3,2],false),(0xf0000000f,4,[0,5,1],false),(0xf0f00000f0f0000,5,[3,0,1,5],false),(0xf0f00000f0f00000,5,[0,1,5,3],false),(0xf0f0f0f00000000,5,[0,1,4,3],true),(0xf0f0f0f000000000,5,[3,0,1,4],true),(0xff0000ffff0000ff,8,[0,5,1,2,3],false),(0xff000000ff,5,[2,0,5,1],false),(0xff000000ff00,5,[0,5,1,2],false),(0xf0000000f0000,4,[0,1,5],false),(0xff00ff0000ff00ff,7,[4,0,1,2,3],false),(0xf000f00000000,4,[0,1,4],true),(0x3333,3,[0,2,3],false),(0xffff000000000000,6,[0,1,3,2],false)]
theorem n114_Z_ok : ∀ s ∈ n114_Z, SliceProp true n114_R n114_T s := by
  simp only [n114_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n114_s0
  · exact n114_s1
  · exact n114_s2
  · exact n114_s3
  · exact n114_s4
  · exact n114_s5
  · exact n114_s6
  · exact n114_s7
  · exact n114_s8
  · exact n114_s9
  · exact n114_s10
  · exact n114_s11
  · exact n114_s12
  · exact n114_s13
  · exact n114_s14
  · exact n114_s15
  · exact n114_s16
  · exact n114_s17
  · exact n114_s18
  · exact n114_s19
  · exact n114_s20
  · exact n114_s21
  · exact n114_s22
  · exact n114_s23
  · exact n114_s24
  · exact n114_s25
  · exact n114_s26
  · exact n114_s27
  · exact n114_s28
  · exact n114_s29
  · exact n114_s30
  · exact n114_s31
  · exact n114_s32
  · exact n114_s33
  · exact n114_s34
  · exact n114_s35
  · exact n114_s36
  · exact n114_s37
  · exact n114_s38
  · exact n114_s39
  · exact n114_s40
  · exact n114_s41
  · exact n114_s42
  · exact n114_s43
  · exact n114_s44
  · exact n114_s45
def n114_C : List (Nat × List (Nat × Nat × Nat)) := [(11,[]),(16,[]),(13,[]),(17,[]),(2,[]),(14,[]),(34,[]),(39,[]),(3,[]),(22,[]),(37,[]),(27,[]),(19,[]),(24,[]),(6,[]),(31,[]),(9,[]),(4,[]),(7,[]),(21,[]),(0,[]),(5,[]),(36,[]),(8,[]),(43,[]),(4,[(0,1,2)]),(5,[(0,1,2)]),(4,[(2,1,2)]),(5,[(3,1,2)]),(29,[]),(26,[]),(18,[]),(20,[]),(1,[(3,2,4)]),(6,[(1,2,3)]),(9,[(1,2,3)]),(6,[(2,2,3)]),(9,[(2,2,3)]),(25,[(2,2,3)]),(23,[]),(25,[]),(30,[]),(19,[(1,0,1)]),(2,[(1,0,3)]),(21,[(1,1,3)]),(3,[(1,1,4)]),(40,[(1,0,3)]),(35,[(1,0,3)]),(37,[(1,0,1)]),(31,[(0,2,3)]),(30,[(0,0,1)]),(1,[(0,3,4),(1,0,2)]),(2,[(0,1,2),(1,0,3)]),(35,[(0,1,2),(1,0,3)]),(1,[(2,3,4),(1,0,2)]),(19,[(3,0,1)]),(1,[(1,0,2)]),(35,[]),(15,[]),(6,[(1,0,3)]),(2,[(0,1,2)]),(35,[(0,1,2)]),(1,[(0,3,4)]),(3,[(0,2,3)]),(8,[(3,1,3)]),(40,[(0,1,2)]),(3,[(2,2,3)]),(41,[(0,1,2)]),(1,[(3,0,1),(0,3,4)]),(39,[(0,2,3)]),(37,[(3,0,3)]),(44,[]),(2,[(3,1,2)]),(30,[(3,0,1)]),(35,[(3,1,2)]),(1,[(2,3,4)]),(23,[(1,0,2)]),(1,[]),(0,[(2,3,4)]),(33,[]),(40,[]),(0,[(3,3,4)]),(10,[]),(15,[(3,0,2)]),(41,[]),(4,[(1,0,3)]),(1,[(3,0,1)]),(2,[(3,0,4)]),(7,[(3,3,4)]),(6,[(1,0,2)]),(7,[(1,1,3)]),(45,[(1,0,2)]),(7,[(3,1,3)]),(8,[(1,0,3)]),(31,[(2,2,3)]),(4,[(0,1,2),(1,1,3)]),(34,[(0,2,3)]),(5,[(0,1,2),(1,0,3)]),(14,[(0,0,1)]),(8,[(1,0,2)]),(5,[(1,0,3),(0,1,2)]),(40,[(2,1,2)]),(34,[(0,2,3),(1,0,1)]),(3,[(0,2,3),(1,0,2)]),(25,[(1,0,2)]),(5,[(1,0,3)]),(3,[(1,0,4)]),(3,[(1,2,4)]),(4,[(1,1,3)]),(9,[(1,0,1)]),(21,[(1,0,2)]),(34,[(1,0,1)]),(3,[(1,0,2)]),(6,[(3,0,2)]),(9,[(1,0,2)]),(33,[(0,1,2)]),(7,[(3,1,3),(1,2,5)]),(45,[(3,0,2),(1,1,4)]),(33,[(2,1,2)]),(39,[(2,2,3)]),(45,[]),(4,[(0,0,2)]),(4,[(2,0,2)]),(4,[(2,0,2),(2,1,5)]),(1,[(1,1,2)]),(2,[(1,3,4)]),(37,[(1,1,3)]),(19,[(1,1,3)]),(0,[(2,2,4)]),(0,[(0,2,3)]),(43,[(1,0,2)]),(6,[(1,0,1)]),(9,[(0,1,2)]),(7,[(1,1,4)]),(31,[(1,0,1)]),(3,[(1,0,1)]),(45,[(2,2,3)]),(21,[(1,0,1)]),(26,[(1,0,1)]),(9,[(3,0,1)]),(16,[(2,2,3)]),(43,[(1,0,2),(3,1,3)]),(8,[(1,2,3)]),(37,[(1,1,3),(3,2,4)]),(19,[(1,1,3),(3,2,4)]),(8,[(3,2,3)]),(36,[(1,0,2),(3,1,4)]),(7,[(1,1,4),(3,2,5)]),(8,[(1,1,2)]),(45,[(2,1,2)]),(45,[(1,1,2),(0,2,3)]),(45,[(1,1,2)]),(15,[(3,0,1)]),(8,[(2,1,2)]),(8,[(0,1,3)]),(15,[(0,0,2)]),(45,[(0,2,3)]),(8,[(1,1,3)]),(8,[(2,1,3)]),(1,[(0,3,4),(1,1,2)]),(37,[(3,1,3)]),(2,[(0,1,2),(1,3,4)]),(1,[(2,3,4),(1,1,2)]),(19,[(3,1,3)]),(34,[(3,2,3)]),(30,[(1,2,3)]),(15,[(1,0,2)]),(15,[(2,0,2)]),(0,[(2,2,3)]),(0,[(1,2,3)]),(45,[(2,0,2)]),(15,[(1,0,1)]),(7,[(3,1,4),(1,3,5)]),(21,[(2,0,2)]),(31,[(0,2,3),(1,0,2)]),(19,[(1,2,3)]),(31,[(1,0,2)]),(3,[(2,0,2)]),(12,[]),(12,[(0,1,2)]),(7,[(3,1,4)]),(6,[(3,0,1)]),(31,[(1,0,2),(0,2,3)]),(2,[(3,3,4)]),(9,[(1,1,3)]),(9,[(1,1,3),(0,2,4)]),(8,[(1,2,3),(0,1,4)]),(23,[(0,2,3)]),(3,[(2,0,1)]),(21,[(2,0,1)]),(31,[(2,0,1)]),(9,[(1,1,3),(3,2,4)]),(8,[(1,2,3),(3,1,4)]),(23,[(2,2,3)]),(1,[(2,1,2)]),(7,[(1,3,4)]),(9,[(1,1,2)]),(9,[(3,1,2)]),(43,[(3,0,2)]),(0,[(1,2,4)]),(15,[(1,1,2)]),(2,[(3,3,4),(0,1,2)]),(0,[(1,2,4),(0,3,5)]),(15,[(1,1,2),(0,0,3)]),(15,[(1,1,2),(3,0,3)]),(8,[(1,1,2),(1,0,2)]),(30,[(0,0,1),(3,2,3)]),(30,[(3,2,3)]),(3,[(2,0,1),(1,2,5)]),(15,[(2,0,1)]),(30,[(3,2,3),(0,0,1)]),(36,[(3,0,2)]),(1,[(0,3,4),(2,1,2)]),(1,[(2,1,2),(0,3,4)]),(39,[(0,2,3),(1,0,2)]),(8,[(2,1,3),(1,0,3)]),(39,[(1,0,2),(0,2,3)]),(2,[(0,1,2),(3,3,4)]),(4,[(1,1,3),(0,1,2)]),(1,[(2,3,4),(2,1,2)]),(39,[(1,0,2)]),(8,[(1,0,3),(3,2,4)]),(40,[(1,1,3)]),(9,[(3,0,2)]),(1,[(3,2,3),(0,3,4)]),(6,[(3,2,3)]),(6,[(0,2,3)]),(1,[(3,2,3)]),(15,[(2,1,2)]),(7,[(0,3,4)]),(15,[(0,0,1)]),(1,[(3,0,1),(3,2,3)]),(3,[(1,3,4)]),(2,[(3,0,1)]),(40,[(1,2,3)]),(35,[(2,1,3)]),(37,[(3,0,2)]),(2,[(1,0,1)]),(3,[(2,3,4)]),(40,[(2,2,3)]),(35,[(1,1,3)]),(37,[(1,0,2)]),(7,[(1,2,3)]),(7,[(1,2,4)]),(7,[(3,2,4)]),(9,[(1,0,3)]),(23,[(1,1,2)]),(1,[(0,3,4),(1,0,5)]),(2,[(0,1,2),(1,0,5)]),(35,[(0,1,2),(1,3,4)]),(7,[(3,2,3)]),(5,[(0,1,2),(1,3,5)]),(34,[(0,2,3),(1,0,4)]),(1,[(0,3,4),(1,1,5)]),(43,[(1,1,2)]),(37,[(1,2,3)]),(37,[(3,2,3)]),(2,[(0,1,2),(1,4,5)]),(8,[(1,0,2),(3,3,4)]),(2,[(0,1,2),(2,4,5)]),(1,[(0,3,4),(2,1,5)]),(43,[(3,1,2)]),(30,[(0,0,1),(2,3,4)]),(19,[(3,2,3)]),(7,[(0,0,3)]),(6,[(3,0,3)]),(9,[(3,0,3)]),(23,[(3,1,2)]),(8,[(2,0,3)]),(9,[(2,0,3)]),(2,[(3,0,4),(0,1,2)]),(45,[(3,0,2)]),(7,[(3,3,4),(1,1,5)]),(45,[(3,1,2)]),(3,[(1,0,2),(0,2,3)]),(8,[(2,0,2)]),(0,[(1,3,4)]),(28,[]),(4,[(3,0,3)]),(19,[(3,0,3)]),(21,[(1,0,3)]),(38,[]),(0,[(2,2,4),(1,3,5)]),(32,[]),(2,[(1,0,4)]),(19,[(1,0,3)]),(3,[(2,0,4)]),(37,[(1,0,3)]),(21,[(2,0,3)]),(19,[(3,0,2)]),(21,[(1,2,3)]),(2,[(3,0,2)]),(35,[(2,2,3)]),(3,[(2,2,4)]),(2,[(1,0,2)]),(19,[(1,0,2)]),(35,[(1,2,3)]),(40,[(2,1,3)]),(21,[(2,2,3)]),(0,[(2,2,3),(1,4,5)]),(42,[])]
def n114_t : Tabs := (n114_C.map (mkCut true n114_Z),[],[[]],[1,3,4,5,6,7,9,11,17,19,21,23,24,25,26,27,32,33,34,36,37,38,40,41,42,49,50,53,54,56,57,58],[0,2,8,10,12,13,14,15,16,18,20,22,28,29,30,31,35,39,43,44,45,46,47,48,51,52,55,59,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_tp : TabsP true n114_R n114_T n114_t :=
  mkTabsP (cutsGood n114_Z_ok (by decide +kernel)) (by decide +kernel)
def n114_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x800,0x20000,0x80000,0x200000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x100000000,0x200000000,0x400000000,0x1000000000,0x2000000000,0x4000000000,0x10000000000,0x20000000000,0x40000000000,0x2000000000000,0x4000000000000,0x20000000000000,0x40000000000000,0x100000000000000,0x200000000000000,0x400000000000000]
def n114_QM : List Nat := [1,4,0x100,0x400,0x1000,0x2000,0x4000,0x8000,0x10000,0x40000,0x100000,0x400000,0x10000000,0x20000000,0x40000000,0x80000000,0x800000000,0x8000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x8000000000000,0x10000000000000,0x80000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n114_C16 := toC16 n114_t.cuts
def n114_K16 := toC16 (n114_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_cfg : DagCfg true n114_R n114_T n114_E n114_t 301 301 4294967295 32 32 4294967296 0x100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n114_PM n114_QM n114_C16 n114_K16 := mkDagCfg n114_B n114_tp (by decide +kernel)
def n114_d4_0 : List (List Nat) := [[w22,w68,w95,w135,w219],[w10,w68,w140,w167,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l4_0 : LevelN true n114_T 4 n114_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n114_cfg (LevelN_nil true n114_T 3) rfl rfl (by decide +kernel)
def n114_d4 : List (List Nat) := n114_d4_0
theorem n114_l4 : LevelN true n114_T 4 n114_d4 := n114_l4_0
def n114_x4 := toC16 n114_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_len4 : 2 = n114_d4.length := by decide +kernel
def n114_d5_0 : List (List Nat) := [[w10,w95,w140,w158,w177,w219],[w68,w95,w135,w158,w177,w219],[w68,w95,w140,w154,w219],[w22,w68,w95,w140,w177,w219],[w22,w68,w95,w140,w219],[w68,w95,w140,w177,w181,w219],[w38,w95,w140,w177,w190,w219],[w68,w104,w140,w177,w219],[w68,w95,w143,w177,w219],[w68,w95,w138,w177,w219],[w10,w68,w95,w135,w140,w219],[w10,w19,w68,w95,w140,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l5_0 : LevelN true n114_T 5 n114_d5_0 :=
  levelStep_fast (nl := 2) (nx := n114_x4) (hintWords 512 7 [0x2341a60968091a60,0x2401a8f46a341a0d,0x4b41a8c010351e0d,0x23c1a0d06a3e5a3d,0x8040201035200d,0x8040246a351a8d,0x8c090480f47a02,0x1800402010080402,0x1a96970347a60]) n114_cfg n114_l4 n114_len4 rfl (by decide +kernel)
def n114_d5_1 : List (List Nat) := [[w95,w140,w155,w177,w219],[w39,w95,w140,w177,w219],[w68,w140,w167,w177,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l5_1 : LevelN true n114_T 5 n114_d5_1 :=
  levelStep_fast (nl := 2) (nx := n114_x4) (hintWords 512 7 [0x341a0d069801a92,0x8040201008040d,0x234c060010080402,0x26d246030180c12e]) n114_cfg n114_l4 n114_len4 rfl (by decide +kernel)
def n114_d5 : List (List Nat) := (n114_d5_0 ++ n114_d5_1)
theorem n114_l5 : LevelN true n114_T 5 n114_d5 := (LevelN_append n114_l5_0 n114_l5_1)
def n114_x5 := toC16 n114_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_len5 : 15 = n114_d5.length := by decide +kernel
def n114_d6_0 : List (List Nat) := [[w59,w68,w95,w140,w177,w219],[w68,w95,w140,w158,w177,w219],[w38,w68,w95,w140,w177,w219],[w68,w95,w106,w140,w177,w219],[w62,w68,w95,w140,w177,w219],[w68,w95,w140,w177,w190,w219],[w10,w68,w95,w140,w177,w219],[w68,w95,w109,w140,w177,w219],[w68,w95,w135,w140,w177,w219],[w68,w95,w140,w177,w206,w219],[w19,w68,w95,w140,w177,w219],[w42,w68,w95,w140,w177,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l6_0 : LevelN true n114_T 6 n114_d6_0 :=
  levelStep_fast (nl := 15) (nx := n114_x5) (hintWords 512 7 [0x91802012300402,0x8048d01234040d,0x9060d012307a8c,0x80402010080460,0x8c002301800402,0x341b2d068341a0d,0x81a8f472301a8c,0x2341a0d480f65c02,0x341b31980341b2f,0xf41a0d46181180d,0x91802012300402,0x8048d014c8040d,0x9060d01230c08c,0x80402999800402,0x352090010080402,0x341a6001034040d,0x81a9206a31228c,0x341a8d06a341a02,0x181060d06a31268c,0x9180201034c08d,0x9168c0100a6802,0x8040d01180043d,0x9060d01231268c,0x8040201008048d,0x351a8d46a340402,0x341a0d012340533,0x251288c06a301a0d,0x352a3d06834c00d,0x81a8c460340402,0x8048c010091802,0xa6c600100a6a3d,0x9189346008040d,0x80402014b5060d,0x8040201008048d,0x81a0d4c25e7137,0x265180d06a34040d,0x347a0d06a341a8c,0x35188c068080460,0xa7260068081a8d,0x4dd1a60970367460,0x23276604d230c060,0x23534604d1811660,0x347a60301813492,0x20c1a604624d1860,0x2712460301811a60,0x1801a0206808c060,0x2751e8d460f5183d,0x2407a3d1e9811a60,0x35188c06980c090,0x180808c010341a02,0x1801a3d30180c08c,0x235060d30231268c,0x101248d20180c138,0x8c06046980c060,0x2307a9e460081a0d,0x231180d301807a3d,0x2347a3d302347a0d,0x2411a601e9813c8f,0x4823c7a3d]) n114_cfg n114_l5 n114_len5 rfl (by decide +kernel)
def n114_d6_1 : List (List Nat) := [[w95,w113,w140,w177,w194,w226],[w55,w79,w95,w113,w140,w177],[w79,w95,w113,w140,w164,w219],[w24,w79,w95,w113,w140,w219],[w95,w113,w140,w177,w194,w221],[w53,w79,w95,w113,w140,w177],[w42,w79,w95,w113,w177,w224],[w79,w95,w99,w113,w140,w177],[w82,w95,w113,w140,w177,w186,w209],[w95,w113,w140,w177,w193,w209],[w82,w113,w140,w177,w196,w209],[w82,w95,w113,w148,w177,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l6_1 : LevelN true n114_T 6 n114_d6_1 :=
  levelStep_fast (nl := 15) (nx := n114_x5) (hintWords 256 8 [0x4562626262626262,0x62626209ae6262ad,0x4747476062626262,0x62624747a1476262,0x45ba3d3d474747b6,0x454573a062624545,0xc9c9a3a34545baa0,0x3d3d41a045a045a0,0xa3a3c0a0626241c0,0x626262626262c9c9,0x6209ce6262cd4562,0x4760626262626262,0x4747a14762624747,0xd6c9474747ce6262,0xd6d9d8d7a13dc947,0x6262c9c9c9d7d7c9,0x62d2c962da626262,0xd8d862c962da6262,0x202020101010101,0x4735626202184701,0x1818020202020101,0x202024702020218,0x20202020202473c,0xa0a0202]) n114_cfg n114_l5 n114_len5 rfl (by decide +kernel)
def n114_d6_2 : List (List Nat) := [[w30,w82,w95,w113,w135,w140,w209],[w19,w30,w82,w95,w113,w140,w209],[w95,w113,w140,w177,w189,w226],[w55,w66,w95,w113,w140,w177],[w66,w95,w113,w140,w153,w219],[w21,w66,w95,w113,w140,w219],[w42,w66,w95,w113,w177,w224],[w66,w95,w113,w125,w140,w177],[w42,w83,w95,w113,w177,w209],[w42,w74,w95,w113,w177,w209],[w12,w83,w95,w113,w140,w177,w209],[w57,w95,w140,w177,w209,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l6_2 : LevelN true n114_T 6 n114_d6_2 :=
  levelStep_fast (nl := 15) (nx := n114_x5) (hintWords 512 7 [0x1801a9c069807a0a,0x359a0d228359a0d,0x2b81a0d06834c40d,0x341a0d068341209,0x2c16472391cc00d,0x2d81a0d2391c8f02,0x1141a4723c088e47,0x341a0d228341a0d,0x341a0d801148aba,0x4001b03068341a45,0x1041a0d80116000d,0x401800d068341a0d,0xc060d818341a0d,0x40e023d6b35e060d,0x40c48d781b5c48d6,0x1801a0d2f8360703,0x341b0681834160b,0x36060d06835badd,0x35c783c840f1acd6,0x35c7ad76b980c01f,0xf03ed70180dae3d,0x907ad71e980c03c,0x8040201058785c,0x80402010301a02,0x93075011d48643,0x40221a34048d]) n114_cfg n114_l5 n114_len5 rfl (by decide +kernel)
def n114_d6_3 : List (List Nat) := [[w30,w85,w95,w113,w140,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l6_3 : LevelN true n114_T 6 n114_d6_3 :=
  levelStep_fast (nl := 15) (nx := n114_x5) (hintWords 512 7 [0x10c0402238080402,0x1880402010080402,0x11e1c02010088e62,0xc060010f40402]) n114_cfg n114_l5 n114_len5 rfl (by decide +kernel)
def n114_d6 : List (List Nat) := ((n114_d6_0 ++ n114_d6_1) ++ (n114_d6_2 ++ n114_d6_3))
theorem n114_l6 : LevelN true n114_T 6 n114_d6 := (LevelN_append (LevelN_append n114_l6_0 n114_l6_1) (LevelN_append n114_l6_2 n114_l6_3))
def n114_x6 := toC16 n114_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_len6 : 37 = n114_d6.length := by decide +kernel
def n114_d7_0 : List (List Nat) := [[w113,w140,w168,w177,w199,w209,w219],[w69,w140,w168,w177,w199,w209,w219],[w25,w95,w113,w140,w177,w209,w219],[w30,w95,w113,w140,w168,w177,w209,w219],[w95,w113,w140,w177,w199,w209,w224],[w95,w113,w140,w177,w199,w209,w226],[w95,w120,w140,w177,w197,w209,w219],[w95,w120,w140,w177,w198,w209,w219],[w95,w130,w140,w177,w209,w219],[w86,w95,w140,w177,w209,w219],[w95,w123,w140,w177,w209],[w95,w120,w148,w177,w212,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l7_0 : LevelN true n114_T 7 n114_d7_0 :=
  levelStep_fast (nl := 37) (nx := n114_x6) (hintWords 256 8 [0x2a2a171732313130,0x331313331313031,0x3131303434310331,0x3434310316313031,0x312a2a2a35353131,0x2a2a2a362c2a2a2a,0x2a2a2a2c2a2a2a2c,0x32012c372a2a162c,0x3f03033f32030103,0x93c3c033f010a3c,0x10a013f0d090d0d,0xa4140323f320d3f,0x3f420c4140323f40,0x3d3f413c3c3f3c3c,0xa43093c09163c3d,0x473d09463f45443b,0x5c3101310134343d,0x332315d5a5d5d31,0x315e5d5d5d5d0331,0x3c16310331313331,0x1015a313c313c03,0x15a3160315f315a,0x45623535615a3101,0x635a416145454562,0x4164630941091841,0x3d603d6066666563,0x670967676262325a,0x6247190967626062,0x2b5a414762,0x30c0000000000,0x304005a5a,0x605000000000000,0xd00010007090000,47,0x6f00474700034700,0x30400,0x60500000000,0x7217710d00010009,0x7218457332327217,0x7117457217174545,0x3232731771741874,0x7575454571184573,0x450c7145740e7145,0x7332454518323218,0x4532327432747145,0x4571457445454545,0x100b133a71451874,0x130b770b490b760b,0xb0e0b0b200b770b,0x77104949100e0b0b,0x1010777713131313,0x77710b0b71107710,0x7177764977771313,0x7713771377490b0b,0xe710b0b77130b0b,0x10600c0c600e0e0e,0x7b6010607b101313,0x13130e600c0c6010,0x600e7b600e607b0e,0x7b0c600c600c130c,0x202020202136013,0x20702870286027d,0x7d0288027e023907,0x39027f0287027f02,0x27f880239020202,0x7d39877d0686277f,0x7d867d8602867d02,0x877e870702068702,0x6020602]) n114_cfg n114_l6 n114_len6 rfl (by decide +kernel)
def n114_d7_1 : List (List Nat) := [[w95,w120,w149,w177,w209,w219],[w95,w123,w140,w177,w212],[w68,w95,w140,w177,w219],[w95,w113,w140,w177,w206,w212,w219],[w42,w95,w113,w140,w177,w212,w219],[w69,w95,w140,w177,w206,w212,w219],[w42,w69,w95,w140,w177,w212,w219],[w95,w120,w149,w177,w212,w219],[w24,w95,w120,w140,w209,w219],[w95,w113,w140,w177,w194,w209,w219],[w95,w120,w140,w177,w194,w219,w226],[w79,w95,w113,w140,w177,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l7_1 : LevelN true n114_T 7 n114_d7_1 :=
  levelStep_fast (nl := 37) (nx := n114_x6) (hintWords 512 7 [0x80802010080402,0x80408010200404,0x81402280080439,0x20040401010040a,0x80402010081002,0x10080c06008180a,0x100802020100804,0x200404020100802,0x81008040200408,0x20c2010418180406,0x402010300f47a60,0xf47a600d0402010,0x181063a418e90660,0x1807a601d068c01a,0x180346030180c03d,0x4b506170ba2c3460,0x4d2673298cc25f2e,0x22c7483498692683,0x5d16174585d1617,0x4d42e834985d2683,0x24cf09341ce26f36,0x5069349a0c7483,0x274fc3d50208023d,0x2747a3d410087a02,0x18104603f9fe6c3d,0x180c0a1508f47a3d,0x4020d010341a02,0x47a9e00980c00d,0x1807a3d010f53c02,0x41a02068340460,0x1f87aa0410f41a01,0xf53c3d1ea087a9e,0x208c03d301fcff38,0x284fc3d1ea847a3d,0x1fcfe0d3f834c060,0x8c027f008f4fe4a,0x1fcfe7f449fc94a3,0x1fc1a0d251fd127f,0x1fcfe0d06804020d,0x1fcfe013f894020d,0x34940d069fd487f,0x128fe7f3f8340201,0x1fc94a3129fc7a7f,0x1f8fe4a3fa24fe7f,0x8fa02010080402,0x14004a50121c0486,0x1f40488011f80439,0x8fe0243808fe02,0x2200439010080439,0x1f40c86131fc047f,0x90c7d011f47287,0x190e023ea18fa86,0x1804873f21d4a02,0x200a08040140c02,0x100804020201008,0x201005028201004,0x300a0c028201008,0xe40a05020140805,0x280a0a029400a05,0x140a0c020100804,0x30180c06028180c,0x100804020140a04,0x1147e051c8147204,0x2508a94228041a01,0x1152845018fc0694,0xc478031e00c8413,0x247e09048c46231,0xfc1a19048fc123f,0x1881a0100834020d,0x140a053111672ac,0x2b0dcaf028140a05,0x2c00a05029b8dd39,0x140007028000a47,0x140007028140a0d,0x1881260301880ab1,0x24c409310641263,0x18832099c9881262,0x24c402312d03262,0x1888262301887a62,0x18cc4625a188c445,0x248209300247a09,0x1807a605a18c8e45,0x4e88e625a1888e3d,0x23988c447]) n114_cfg n114_l6 n114_len6 rfl (by decide +kernel)
def n114_d7_2 : List (List Nat) := [[w79,w95,w120,w140,w175,w219],[w34,w79,w95,w120,w140,w219],[w55,w79,w95,w120,w140,w177,w219],[w79,w95,w113,w140,w165,w177,w219],[w79,w95,w120,w140,w164,w219],[w24,w79,w95,w120,w140,w219],[w95,w120,w140,w177,w194,w219,w221],[w79,w95,w113,w140,w177,w194,w219],[w79,w94,w95,w113,w140,w177,w219],[w79,w95,w113,w140,w177,w221],[w53,w79,w95,w120,w140,w177,w219],[w79,w95,w113,w140,w177,w206,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l7_2 : LevelN true n114_T 7 n114_d7_2 :=
  levelStep_fast (nl := 37) (nx := n114_x6) (hintWords 512 7 [0x154605038180c05,0x1c0a0002adc0a06,0x154005038001e07,0x16e005c8014600,0xe00038000006,0x2dd6ea33c0014000,0x1e1740003a8c00a3,0x196e005da8d40a3,0x28000b7032dc0c00,0x140e0502af00e00,0x2f578a35e0157850,0x2f00ebe5b9416ebc,0x1c0c060294178a0,0x156e055f0154605,0x15460502a800a07,0x2800abe02adc0abf,0x30146b75ba8cf005,0x2dd7cc151a814678,0x1205028256ebe,0x248e47048008e06,0x11c00475e0000a05,0x140a7d2391c0201,0x11c8f3a2391c8eb0,0x24328e1e8f40201,0x64e6a00ca8012a0,0x5400139a80c462,0x1cc12a004a394073,0x32540450482546a3,0x10540a09d91540c9,0x568013111d413c,0x1c723902ad48e62,0x156e05038154605,0x1c00070381c0a00,0x2e400a3000154005,0x9e4f003296e00,0x2800000038000e00,0x146b75ba8d9600,0x4ed74000381c0ea3,0x1d6e005da8d40a3,0x28000b7502dd4000,0x140abc0381c0007,0x28d78055e1400a07,0x2f96e505baf17abc,0xe40a505e2817807,0x157c05518140e39,0x140aa00281c0ab7,0x2f80ab702afc0aa3,0x2dd6ea3660154005,0x30546a051cf180a3,0x140a055baf96ebe,0x1c0a05028140a05,0x140aac564f558cd,0x1a0d00291d9e05,0x148e05028000e05,0x1c0a00038140a05,0x114e6454a2508a05,0x1888a45228248a09,0x48a41311167aac,0x10412944a1140241,0x10540455eaf48a09,0x48e09049cce6a0,0x2650445229148e01,0x188c445049141245,0x1148209009148201,0x241241502808a09,0x3188a41238040247,0x64c4d2691dd8a99,0x1883209319881285,0x4f4c40931024c409,0x1896819311883209,0x34cc4a031024c402,0x2d0c462229888262,0x34c12a00498cc462,0x2d0c647228248209,0x2d0c447501054045,0x11cc46223cf88e62,0x11c0c00048140a09,0x140a092391c1200,0x402470011d7800,0x11d9e05029f48e47,0x4024723cf88e47,0x24829d1e8f48ea0,0x28002415010412a0,0x2540094ea80e601,0x28140455028d4673,0x11d404164b2540a0,0x11c0201]) n114_cfg n114_l6 n114_len6 rfl (by decide +kernel)
def n114_d7_3 : List (List Nat) := [[w42,w79,w95,w113,w140,w177,w219],[w79,w95,w113,w140,w177,w224],[w69,w79,w95,w140,w177,w206,w219],[w42,w69,w79,w95,w140,w177,w219],[w42,w79,w95,w120,w177,w219,w224],[w79,w95,w99,w120,w140,w177,w219],[w54,w79,w95,w120,w140,w177,w219],[w95,w113,w140,w166,w177,w209],[w82,w95,w113,w140,w177,w206,w209],[w42,w82,w95,w113,w140,w177,w209],[w48,w82,w95,w113,w140,w177,w209],[w82,w95,w113,w140,w172,w177,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l7_3 : LevelN true n114_T 7 n114_d7_3 :=
  levelStep_fast (nl := 37) (nx := n114_x6) (hintWords 512 7 [0x2813c0104a808a09,0x2814009502781201,0xf48e010091c8aa0,0x1154045501153c3d,0x28ce6a04f280e6a0,0x28192455028140a3,0x3687a3d1eb25413f,0x364beb52eb68ba5d,0x2d19c5f39b39a6d9,0x17403405a0056801,0x5a601648056a01,0x5680100b48025d,0x349a6c964ad4ba01,0x349685d5a3496a5d,0x2d5933f64b4992d5,0x28d46b40080568b4,0x12940a35191d4647,0x28c026523a8c8e7f,0x28d46a35ea8c4601,0x11c020123a8d7aa3,0x28cee4723a8d4647,0x28d4601518940247,0x28c8e010091ceea3,0x1fc94a051a8d46a3,0x28d46a312a8ceea3,0x2dc8edc5ba8146bd,0x1416eb75b91c8eb7,0x28d4eb76e2dcfa39,0x2f96eb751a8e7ea0,0x2dd7cb75e2dd6ebe,0x33d6e05028140a05,0x140005000040a05,0x156e05048154605,0x40a0002af00009,0x2d169405a3741205,0x140a096f379b8dc,0x28c12005baf80009,0x11d78000080412b7,0x1f47247000048e00,0x2dd46a05f2dd7cb7,0x38020e0080402bc,0x4ba3c008f07801,0xc80212008047801,0xf4023d1e8046401,0x4783c1e0f0785d,0xc86432070f0023c,0x387a3d1e8f47a32,0xf078321e0f0783c,0xf0783c1e0f0783c,0xf078011e0047801,0x287a3d1e8f40260,0x41a3c1e030180a,0x4442230180020d,0x28049d4e860020a,0x28300a110884402,0x34040a70828140a,0x41a0100834040d,0x8142401004149e,0x341a0271028140a,0xf0140c060281402,0x90486030090783c,0x90480a4f278300a,0x601418050281424,0x340401300040402,0x80401010080260,0xa8202068080402,0x80402238080418,0x80402010088e3c,0x81402010080402,0xf404020111c0478,0x81b42010040447,0x4040201008020e,0x8200200d0c0402,0x80402010080402,0x6030020b0280402,0x80418010081a02,2]) n114_cfg n114_l6 n114_len6 rfl (by decide +kernel)
def n114_d7_4 : List (List Nat) := [[w30,w82,w95,w113,w140,w177,w209],[w82,w95,w120,w140,w177,w186,w209,w219],[w95,w120,w140,w177,w193,w209,w219],[w82,w120,w140,w177,w196,w209,w219],[w82,w95,w120,w148,w177,w209,w219],[w95,w113,w140,w159,w177,w209],[w95,w140,w169,w177,w202,w209,w219],[w27,w95,w113,w140,w177,w209,w219],[w30,w95,w113,w140,w169,w177,w209,w219],[w95,w113,w140,w177,w202,w209,w224],[w95,w113,w140,w177,w202,w209,w226],[w95,w113,w140,w177,w206,w213,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l7_4 : LevelN true n114_T 7 n114_d7_4 :=
  levelStep_fast (nl := 37) (nx := n114_x6) (hintWords 512 7 [0x340401218040402,0x8040101008020e,0xa880a010080402,0x8040d013802c02,0x11c8e3d010080447,0x80402010083402,0x8f146a28080402,0x34020d010600402,0x40200008028201,0x11c0201018000001,0x4060100d080202,0x601a00008008e01,0x40201028141247,0x8e2f048240000,0x241400008040000,0xa8647010000009,0x11cb6470c0603047,0x241447008000200,0x3c8e04238248e47,0x11c8e090391c1047,0x11c0447440080409,0x11c0544238088e02,0xc060e0700c140a,0x2c780b1e00c783c,0xf46413098c8203c,0xc06101e8f47a3d,0xf016030700c063c,0xc80613018481603,0xf01c3d018f47a03,0xf0063c1900c783c,0x2c783c018f0063c,0x180783c058f0163c,0xc5e2131e84c7a0b,0x3c42e17190c5e272,0xdee3101bc4620e,0x3e06231018c40631,0xc40631018c9e2f8,0x3e02631018586203,0x3062f10180c26f8,0x4063200be5f20c,0xc06030180c0603,0xc78030180c060a,0x28020301824060d,0x100643f190340601,0xc060301b841441,0xc7e030180c8403,0xc783d1e8fc8203,0x1101c0a018247803,0x11c6209230fc8a47,0xc40232189741c3d,0x3e0baf22e974ba01,0xc5f431018c406f8,0x3dc62032f0381c0e,0xc78161880c6203,0xc06f2188f0623c,0x3c862601897c62f2,0x18c1cfb790c40201,0x3ecc662209883041,0x11412f97c98de441,0x38820e229148a09,0xf4c03d303f1f865,0x11cce670482464f2,0x19cc4603119c1247,0x1048e623111c3209,0x2747afe010f404f2,0x40044031e80c44ff,0xf406fe01abd5e3d,0x24060380c047a3d,0x34160b068241a0d,0x15e60]) n114_cfg n114_l6 n114_len6 rfl (by decide +kernel)
def n114_d7_5 : List (List Nat) := [[w42,w95,w113,w140,w177,w213,w219],[w95,w113,w140,w177,w189,w209,w219],[w66,w95,w113,w140,w177,w226],[w66,w95,w113,w140,w157,w177,w219],[w66,w95,w113,w140,w177,w189,w219],[w66,w95,w110,w113,w140,w177,w219],[w66,w95,w113,w140,w177,w206,w219],[w42,w66,w95,w113,w140,w177,w219],[w66,w95,w113,w140,w177,w224],[w95,w101,w113,w140,w177,w209,w219],[w95,w113,w127,w140,w177,w209,w219],[w42,w95,w113,w177,w209,w224]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l7_5 : LevelN true n114_T 7 n114_d7_5 :=
  levelStep_fast (nl := 37) (nx := n114_x6) (hintWords 512 7 [0xf44803010f53c02,0x341203018f47a03,0xf41a0b05834120d,0x907a247fa787afe,0xc7a0357abc7b00,0x3fc7a3d808f47afe,0x34029406abcc101,0x341a94228348a01,0x341a0d01834060d,0x3478030680c1a0d,0x247e09048346231,0x341a1904834120d,0x341a0100834060d,0x18c0409068368e0d,0x24c060048083209,0x268e0d04834120d,0x3812f40c8341a19,0x87a020498c0402,0x2c0445011040460,0x247a093191c16f4,0x381645049041260,0x2c8e3d300f4c0f4,0x2c1647a411c16f4,0xc120d068641a47,0x34320d0180c0609,0x1cc040d012381a0d,0xc1a03068341b00,0x4008a09048341a0d,0x341b49228341b03,0x3d0160d068369441,0x348a0d070341a0b,0x341245049141a0d,0x341b47068341a0d,0x2508a0206809280d,0x34060d018341a0d,0x1ce00030680c1a0d,0x34160b06824120d,0x241a0d068348a0d,0x104040d06914120d,0xc1b054c8341a02,0xc1b000180c1a0d,0x341a0b058341209,0x1053a0d830341a0d,0xf41a09068247a3d,0x1cc0500012744441,0x41c44038000c4500,0x4020100019140707,0x2c160d0180e0703,0x278040906834120d,0x40007001200c0500,0x34160b0680c0700,0xf48b001e8f48a9e,0x920073802784845,0xe000383c1c4900,0x17e0700a5c020645,0xf47a5d2e97cba5d,0x1ce0c0381c0c063d,0x3d016f405bd20c5f,0xcba0e07038074c,0x174bb0601c0e0603,0x175e80b7a02de906,0xc1c030180c0603,0x40e08037a0381706,0x3d1e80e81d2e0603,0xf0783c1e3d0160b,0xd3c0a4f2786231,0xc783c0080d3c31,0x341a09018047e31,0xc4140d008041a09,0xf06231060313c9e,0xc4029e120f47a3c,0x293c9e188293c01,0xc4623c1e0f07824,0xf07803060304824,0x341203018fc6203,0xc1a0100834120d,0xf0783d1e8f07803,0xf0783c1e0f0783c,0xf0783c1e0f2103c,0x35c483c1e0f0783c,0xf5ac3118b5848d7,0xf0793f1e8f47a3d,0xc462d8a68f0783c,0x52c7a3d1e8f47ad8,0xc47a311e8f29c3c,0xf0783c1e0f0783c,0x3d1e0f0783c]) n114_cfg n114_l6 n114_len6 rfl (by decide +kernel)
def n114_d7_6 : List (List Nat) := [[w95,w102,w113,w140,w177,w209,w219],[w95,w113,w128,w140,w177,w209,w219],[w95,w113,w140,w177,w186,w209,w219],[w83,w95,w113,w140,w177,w209],[w74,w95,w113,w140,w177,w209],[w30,w52,w95,w113,w140,w177,w209],[w95,w113,w140,w177,w196,w209,w219],[w95,w113,w140,w177,w200,w209,w219],[w95,w100,w113,w140,w177,w209,w219],[w95,w113,w126,w140,w177,w209,w219],[w95,w113,w148,w177,w209,w219],[w30,w95,w113,w140,w177,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l7_6 : LevelN true n114_T 7 n114_d7_6 :=
  levelStep_fast (nl := 37) (nx := n114_x6) (hintWords 512 7 [0x80409010f01209,0x80403010083209,0xfc0403010340203,0x50a0201024c002,0x4c001010080602,0x300402011801a02,0x804601e0f0c002,0x240409008080202,0x24123c048240402,0xc8e090c8241209,0x180123f0480c120d,0xc0603798241209,0x341201300041209,0x24c0471e00c060c,0x47e01228fc1209,0x1147f4105114c045,0x308a602280c7e03,0xf0060d018f07842,0x24120904824783c,0x3402010680c1a0d,0x6123c1e004c060,0xf002160087cba5d,0x69e0119004783c,0x402601e9800278,0xf003092e804ba5d,0x4ba010b0f0023c,0x174ba012e8f40232,0x424ba320b0f07909,0x174ba3d2e8f61232,0xf69a3c190f1c032,0x1e07a3d190f07a3c,0x2c161f0f974170a,0xf0783c0580c783c,0x2c3e0b0f82c6403,0x381c03059807a60,0x17464031e0f00603,0x1747a5d1ec28650a,0xc78031e00c065d,0x387a031900c1c03,0xc781f018381c03,0xc878031e00e9c3c,0x588e4706c2c7a3d,0x11d30471e0348e47,0x11c06032391c070d,0x342c032391c783c,0x11c8e470c11c8e0d,0x688e472391c6247,0x11c8e47238f48e47,0x348e47870c46247,0x80432048241a31,0x240402048241245,0xe8647010080419,0x6c0402010080602,0xc804031e00c3018,0x83001068fc0432,0x240401428080409,0x340401050040402,0x8020204808040e,0xc80402048081201,0x241209049141209,0x603047048641209,0x248e320480c7803,0x2412090c00c1a3f,0x2412090480de609,0x24180d048041401,0x812021f8241209,0xc0402010641202,0xc075001008040e,0x114040d0080c043c,0x240401428080409,0x340401050040402,0x10c861301008040e,0x904024c43c050f,0x40401010088710,0x241202010240409,0x64120904824123f,0xc06091e00c8e09,0x3cc120904914120d,0x280209048241203,0x4448643060341201,0x11c12fe0491e2209,0x240402048241243,0x87e02188087802,0x641202440081245,0x268847010281402,0x114123f048c4123c,0x11c320904a201209,0x287e3c050c4180c,0xf08e09188f0123c,0xf47e091e11c623c,0x11c1247050fc8e09,0x10c04091e91c123d,0x248609048083209,0x2b81219570241219,0x160324730180ce19,0x87a02048080409,0x18004450119c04ae,0x247a09a891c0458,0x9c8e4504c4812b6,0x2b8c067339815c58,0x11c644757160c047,0x11cc067]) n114_cfg n114_l6 n114_len6 rfl (by decide +kernel)
def n114_d7_7 : List (List Nat) := [[w85,w95,w113,w140,w177,w209],[w55,w95,w113,w140,w177,w209],[w95,w113,w140,w142,w177,w209],[w95,w140,w159,w177,w191,w209,w219],[w69,w95,w101,w140,w177,w209,w219],[w42,w83,w95,w120,w177,w209,w219],[w34,w95,w120,w148,w209,w219],[w12,w83,w95,w120,w140,w177,w209,w219],[w30,w85,w95,w120,w140,w177,w219],[w95,w120,w151,w177,w209,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l7_7 : LevelN true n114_T 7 n114_d7_7 :=
  levelStep_fast (nl := 37) (nx := n114_x6) (hintWords 512 7 [0x11cc66201180c062,0xf08e3c3111cc463,0x18cc462239888e62,0x188c4605a988c062,0xf4c40231988c602,0x188c662300f4c43d,0x18834600d188c418,0x180043d0118cc460,0x68c4020c008c602,0xf4c03d3018c0462,0x68c40201188c402,0x11cc03c23d440462,0xf08e602391c783c,0x11c78471e0f07847,0x11c78473011c8e3c,0xf0783c23c0a0447,0x1808e32190c8643c,0xf078479d11cc060,0xc88e32239807847,0xf29047239808e47,0xf0783c238f0783c,0x11cc0603011c8e60,0xf0780e070381c32,0xf0783c1e0f0783c,0x180c032190c86460,0xf0783c1d180c060,0x180783c1e0f0783c,0x180c060190c86432,0xf0783c1e038c060,0xf0783c1e0f07860,0xf0783c1e180783c,0xf0c03c1e0f0783c,0x40161030180c060,0x2c180c0982c1810,0x2c260b0582c160b,0x2c160b0b02c160b,0x2c160b0582c180b,0x30160d05834180c,0x178bc48241209031,0x1781848240044a25,0x11c1a0d239780242,0x10180c06804020d,0x201004024200804,0x294e390783c0c06,0x20180ca6828180a,0x201008040201008,0x201008040101004,0x30180c040201008,0x18720402010080c,0x28140a280e40c39,0x30180402010080a,0x30180c05030180c,0x10080402010080c,0xc39030e40804,0x11e9e0100858085c,0x11ca8982391c8e47,0x140a472391c8e47,0x8e570311c8e47,0x11c8e391c8248e00,0x180c47015448e02,0x100804238301847,0x188e08040201004,0x2814472811c0c39,0x208e04238108e47,0x11c8e472391c1047,0x10080c2391c8e0a,0x100847020100804,0x208e47020108e47,0x11c8e080411c8e08,0x11c8e47]) n114_cfg n114_l6 n114_len6 rfl (by decide +kernel)
def n114_d7 : List (List Nat) := (((n114_d7_0 ++ n114_d7_1) ++ (n114_d7_2 ++ n114_d7_3)) ++ ((n114_d7_4 ++ n114_d7_5) ++ (n114_d7_6 ++ n114_d7_7)))
theorem n114_l7 : LevelN true n114_T 7 n114_d7 := (LevelN_append (LevelN_append (LevelN_append n114_l7_0 n114_l7_1) (LevelN_append n114_l7_2 n114_l7_3)) (LevelN_append (LevelN_append n114_l7_4 n114_l7_5) (LevelN_append n114_l7_6 n114_l7_7)))
def n114_x7 := toC16 n114_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_len7 : 94 = n114_d7.length := by decide +kernel
def n114_d8_0 : List (List Nat) := [[w95,w113,w140,w177,w209,w219],[w69,w95,w140,w177,w209,w219],[w75,w95,w120,w140,w177,w206,w209,w219],[w42,w75,w95,w120,w140,w177,w209,w219],[w120,w140,w168,w177,w199,w209,w219],[w95,w113,w140,w168,w177,w209,w219],[w69,w95,w140,w168,w177,w209,w219],[w42,w95,w120,w168,w177,w209,w219],[w95,w120,w140,w177,w207,w209,w219],[w25,w95,w120,w140,w177,w209,w219],[w30,w95,w120,w140,w168,w177,w209,w219],[w95,w113,w140,w177,w199,w209,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l8_0 : LevelN true n114_T 8 n114_d8_0 :=
  levelStep_fast (nl := 94) (nx := n114_x7) (hintWords 512 7 [0x281410070381c0e,0x6832180805c2016,0x4814120b8642017,0x38140a07038240a,0x381c19070381c0e,0x58240e09038320e,0x28340a0c8282c0a,0x641c0a05048140a,0x48140a09064341a,0x301c12050481412,0x30180c06038180e,0x301c0c09830260c,0x30181009038241b,0x4036100984c2010,0x2814120806c2010,0x30360c098302c12,0x6c180a06028181c,0x4c14130904c3813,0x88180c090281412,0x20260c02010180c,0x10180e0600c2608,0x401822020100604,0x281422038180c07,0x30040c060304422,0xc18031188c4602,0x30061301830440c,0x341a090180c180c,0xc000d0582c1a09,0x101800078901804,0x818250103c060c,0xc180c018301803,0x2c1a09068341203,0x300000060301a0b,0x1008000300804,0x281424038180c07,0x94180c000300024,0xc1803060904a25,0xac5424060981813,0xb0542b158a8542b,0xa85a2d160a85a2d,0xaa5a17150bc542e,0x3c520f15cb85430,0xac1e2d158e01e0f,0x3c5a2b0783c1e0f,0x3c560f1583c1e2b,0xac1e29078ac1e2b,0x3c520f078ac1e2d,0xbc1e2b078b4561d,0xac602b180ac5e2b,0xb41e2d0783c1e2d,0x3c5a0f1683c5a0f,0xbc5c2d078b41e2d,0x2876100b8ec5e30,0x28140a050f01410,0x5c212d0b8c81416,0x5c2e3d0b8f42032,0x282e0a05028140a,0x381417050f0143c,0xc82e0a050f0143c,0xf42e3d1d8c87617,0x28780c060302e17,0x28780a1e0f8140a,0xf0780a1e0f4783d,0x287818050f0780a,0xf0323d050f25e0a,0x28140a1e0687a0a,0xf0140a09028783c,0x4c07a3d19038143c,0xf47a0a05028140a,0x30180c060f47a0a,0x120180c06120900c,0x30180c06030900c,0x30180c06030180c,0x30900c08030140c,0x40920c08030180c,0x40941024840212e,0x28140a05040204a,0x30904b060301848,0x30900c240301848,0x309020061201848,0x120360c06120260c,0x28180c24070180c,0x1241848050301848,0x28140a05130944a,0x80025028940a,0x100010020000004,0x804020000800,0xa40800080100804,0x800020000800,0x3c080c000300004,0x1e00078000004,0x9c39000e47200,0x10080402028000a,0x30180c000301800,0x30180c06028180c,0x200804020100800,0x107204020100800,0x80a020100804,0x3c000f0003c000f,0x30180c1c8e47239,0x20100402010080c,0xe47204278101008,0x28140a280e47239,0x20100402010080a,0x100804060101008,0x30180c060300804,0x10180c06030140c,0x100804020101004,0x100804020100804,0x101004020100804,0x201008040201008,0x180804020e40808,0x100804050100804,0xe472391c810080a,0x201008148201008,0x20100c040201007,0x101004040202608,0x101e08040100810,0x200c08040200804,0x2810080401c1008,0x301813148201008,0x20100f020101e13,0x1447250148201008,0x14c140a29140a039,0x20100806010080c,0x4bc260c098302608,0x10100809830260c,0x101e08020101004,0x20080f0203c080f,0x201008040201050,0x3c720a1c9401008,0xec180c079481e54,0x3c1e04020101e0f,0x10080f0403c121d,0x3ca839078100809,0xec1e0a078e41e0f,0xb41e0f078081e02,0x4c121304954722d,0x1581e0f010089930,0x1c1e392b95c1e0f,0x15c120f040201e08,0x11c0e092b8185206,0x181e0f0791cb039,0xc4b2100b9648c39,0x4020310b8425a17,0x6030180c0407e18,0x5c82100b85c8218,0xc42e592d05cb459,0xfc2e3f2c8c4b217,0xfc2e3f071642e18,0x1642e172085c2e0e,0xcc62130984c2e41,0xfc2c31188cc7e3f,0x16c620a188587e0a,0x16463312d0c48231,0x1047e41080407e3a,0x64823f2d0fcb23f,0x164323f0d104343f,0x387e0a2d0287e0e,0x745920cc8b441]) n114_cfg n114_l7 n114_len7 rfl (by decide +kernel)
def n114_d8_1 : List (List Nat) := [[w69,w95,w140,w177,w199,w209,w219],[w45,w95,w120,w140,w177,w209,w219],[w95,w120,w140,w177,w199,w209,w216,w219],[w95,w120,w140,w177,w199,w209,w219,w224],[w2,w95,w120,w140,w177,w199,w209,w219],[w95,w120,w140,w177,w199,w209,w219,w226],[w95,w131,w140,w177,w209,w219],[w88,w95,w140,w177,w209,w219],[w78,w95,w113,w140,w177,w209,w219],[w69,w78,w95,w140,w177,w209,w219],[w79,w120,w140,w177,w212,w219],[w95,w112,w140,w177,w209,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l8_1 : LevelN true n114_T 8 n114_d8_1 :=
  levelStep_fast (nl := 94) (nx := n114_x7) (hintWords 512 7 [0x4c26130984c2613,0x4c84420984c2613,0x4c1842099081813,0x4c26130984c2613,0x178201097040bc17,0x4c26132104c2013,0x4020103284c2013,0x4cb25a2d1642065,0x582613099088436,0x1781813099081842,0x164bc5a2f194bc68,0x10826420984c2642,0x10836132104c8413,0x382613210702613,0x19426420504c2642,0x3c000400164ca5a,0x100800078000800,0x10080c02010000c,0x401004000100004,0x10000f020000800,0x1e04020001e04,0x3c08040003c0804,0x100800060001800,0x3c0800,0x9c39000e47200,0x10080402028000a,0x30180c000201000,0x30180c06028180c,0x200804020100800,0x101e04020100800,0x80f020100804,0x200008000200008,0x14562b1c8e47239,0x140d20f0383c0a0f,0x34180d278005200,0x1a0b6131484cb20c,0x3c1e0f078e01e0f,0x3c080f0203c0806,0x140a070781c1e0f,0x101d14800d46a,0x3c0a6a038201e08,0x13c52000783cd405,0x200805000100a08,0x3c1a0a07834100f,0xac56292d168b20f,0x16c1e5c078041e01,0x30163a00168003a,0x168b5312d174180b,0x168265a0985cb459,0x3c1e0f1c03c1e13,0x101e04078102c0f,0x4b40f2d03c1e0f,0x203a5a001acd601,0x181e6c0403c1000,0x168000f00804b40f,0x100200020041133,0x1a40e5a038201e08,0x1e0f,0x5c26000004c2600,0x78001e00,0xa000070000000,0x78200007,0,0x4cb400058200000,0x8040001000,0x200008000000000,0x201000040040000,0x1c0e05038145e2f,0xe8005a00140d207,0x18cdc6e3682ca00b,0x5cb4592d16a645a,0x1bcde132d04cb413,0x3cb40f1c8187206,0x200070380140a29,0x140c053811c1000,0x340201068448e70,0x1005044d08e00,0x1400e08238200c05,0x400e072d140b407,0x40180c08040180c,0x4020070384c2607,0x402010080400e10,0x4c181306030180c,0x38200c080300e0c,0x4c180707030200c,0x303c0c278300e0c,0x1c26070981c181e,0x780e1e0384c0e13,0xa4520e070381c0e,0x380e07070380e0e,0x381c0e070380e0e,0x5c0e4f148a4200e,0x1c20170b81c0e10,0xa40e0e070381c17,0x380e4f1481c0e29,0x1c0e07038a41c29,0x1c1c070701c1c07,0x601c450b860300e,0x60e21822cd42e18,0x11414320b1141c0e,0x114201022858640a,0x648a1a228688a19,0x1c41445051701c45,0xc820710805ce20e,0x40301808114e632,0x11420170b9143010,0x5ce25c0c170e217,0x5c3045398c86471,0x1c42e17228608a71,0x608a10081c42e45,0x1cc6445228606432,0xc8645c19170e245,0x114b845229148a45,0xe8e2450c1708a71,0x4e6c20080401813,0x4026103b838200c,0x4c20132484c2013,0x1dc26100984c2613,0x1dc2613098602071,0x58920c3b8309216,0x70ee1b3b8402077,0x1701c770d9dc3877,0x124200e38828ee0a,0x4c2613081dc2049,0x1dc2010081dc2610,0x80ee712e170e210,0x1d892773b8602613,0x4cee492e170e277,0x1dc2677099dc2677,0x440e11039c4ee5c,0x1c0e07030e47206,0x1c2207080442207,0x1400e061c8e40c11,0x400c060a8540e50,0x9c2017081e02e15,0x180c061c8187206,0x180e39030e40c06,0x54a0072801ca006,0x1e41c0e070182a06,0x402e10030e47206,0x5cf2060a818f217,0xe47206070381c0e,0x18f20e070381c06,0x381c0e071e40c0e,0xe40c39030381c0e,0x187206030180c06,0x381c7903018f239,0xc79031e41c0e]) n114_cfg n114_l7 n114_len7 rfl (by decide +kernel)
def n114_d8_2 : List (List Nat) := [[w67,w95,w140,w177,w209,w219],[w48,w95,w120,w140,w177,w212,w219],[w49,w95,w120,w140,w177,w209,w219],[w95,w120,w140,w172,w177,w212,w219],[w30,w95,w120,w140,w177,w212,w219],[w32,w95,w120,w140,w177,w209,w219],[w95,w112,w140,w177,w212,w219],[w67,w95,w140,w177,w212,w219],[w95,w113,w140,w177,w212,w219],[w69,w95,w140,w177,w212,w219],[w95,w120,w140,w177,w206,w212,w219],[w42,w95,w120,w140,w177,w212,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l8_2 : LevelN true n114_T 8 n114_d8_2 :=
  levelStep_fast (nl := 94) (nx := n114_x7) (hintWords 512 7 [0x30180c08030200c,0x1818130604c180c,0x401c0c081e81810,0x1a6e0e080401810,0x40261308018180c,0x40207a030400c7a,0x30260c030402010,0x181806060181806,0x4c3c130304cf40c,0x78f41e031e8261e,0xe40406010e40406,0x80c021c8080c02,0x80c063e8180439,0x180c39010180c39,0x180c39010180c02,0x80402030187202,0x1400406011f40402,0x1f80406038080e02,0x8fe023e808f002,0x80406011fc047f,0x1fc047f3c0080c02,0x3c047d031f40c27,0x18fa060103c0c7d,0x3c040607818047d,0x80c02281f8fc07,0x100406010100406,0x81802020081e02,0x80804020300404,0x180804010200804,0x82006020080802,0x100802078100404,0x80406020100406,0x100404020080402,0x80429010a40406,0x81402400080406,0x30040401010040a,0x80402010081802,0x10080c06008180a,0x100804020080804,0x100804020080c04,0x285202030180c02,0x18040601028140a,0x7200010000400,0x400081000440006,0x80000000002200,0x8f000410000e07,0x400411000180439,0x8a000088010602,0x540402010540400,0x4e8401210f002,0xe40006030e47206,0x80006030e40c00,0xe40c39030080c06,0x2a11010180c00,0x20c2285002142211,0x1002000200c00,0x180406011400050,0x822022a0082202,0x440410010440410,0xe42286030090602,0x1f00c11430e40538,0x82a11010180c87,0x20c2285012142211,0x87202010080402,0x1c04070121c0486,0x2240478011e00407,0x91202438091202,0x1e00415010080415,0x21c0c8613a240489,0x2185206012180c87,0x872861ca185202,0x21c0e02038190e07,0x1600458030090e07,0x200411010200406,0x81802040080e02,0x2010080104c0408,0x3c10080200a7204,0x8100204020101d,0x200408010400c08,0x20040a040200407,0x80402010081c08,0x810080103c040f,0x8041501008a808,0x4c0478011e00450,0x81002040082602,0x82678010080402,0x201008078202613,0x3c040f0783c0408,0x2010020783c1e0f,0x201002030201008,0x1400415030081008,0xe40c830805d0606,0x542e100b8400c39,0x1906100ba0c2a17,0x5d0617418187239,0x20d0617418402010,0x1872061c8185083,0xe40c39030180c06,0x1e0f0830a8180c15,0x4020060a8190683,0x400c391c8182010,0x402a10080402010,0x1e02010080402010,0x4020061c8e40d3a,0x402015080402010,0x1872061c8182010,0xe40c39030180c06,0x1e0f08a0a8180c15,0x18f0150a819148a,0x402e10418402e83,0x5c2e170805c2017,0x5d06850ba150678,0x20c2e830ba0c2e83,0x5d06170d05d0617,0x27c201041cecf017,0x1e0341a3c4f53f3c,0x1e07483429e10a83,0x20d0a85419e0341a,0x20c3483428690a83,0x410610418410610,0x4020830820c2083,0x402e10418a02083,0x402010080402010,0x20d0a854189c2010,0x7038289fa8a7ca2,0x70508342a150628,0x20d068542a0c501c,0x8cfe7f11a0d0a85,0x21d0ea5431f4fa86,0xe4fa393e84072a5,0x1f84639280e4a839,0x224fe7d3e9fd4c7e,0xe4fa833f9fd0e87,0x1fc7239081fc727d,0x1f8ff3c4e8e4fe06,0x190e540321a7c7f,0x1f50c391c9f4727d,0x21cfa863ea18fa86,0x2950e06438e40c06,0x18fa391ca1cfc87,0x1f506391c9f40c06,0x1872393ea147239,0x9c001c8000c39,0x40fe39000400039,0xe4727d419fc7200,0x190c39000180c00,0x21872001ca180c00,0x1fc0083430e40085,0x21800393e8004a00,0x1c7200000000054,0x1f4fea7001f80039,0xe400863f800fe7d,0x4f53c393f818fe39,0x1f40c009f9fcfc7f,0xe4fa862a0190c39,0x218727d431f47286,0x10c0043000fa88,0x1872061ca180086]) n114_cfg n114_l7 n114_len7 rfl (by decide +kernel)
def n114_d8_3 : List (List Nat) := [[w49,w95,w120,w140,w177,w212,w219],[w95,w120,w140,w174,w177,w212,w219],[w32,w95,w120,w140,w177,w212,w219],[w95,w120,w140,w165,w177,w209,w219],[w95,w120,w140,w177,w194,w209,w219],[w79,w95,w113,w140,w177,w209,w219],[w79,w95,w120,w140,w177,w216,w219],[w79,w95,w120,w140,w177,w218,w219],[w7,w79,w95,w120,w140,w177,w219],[w79,w95,w120,w140,w177,w219,w226],[w79,w95,w120,w140,w165,w177,w219],[w79,w95,w120,w140,w177,w194,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l8_3 : LevelN true n114_T 8 n114_d8_3 :=
  levelStep_fast (nl := 94) (nx := n114_x7) (hintWords 512 7 [0x87202030087202,0xe40406010e40406,0xe40406031f40c02,0x80c061c8080c06,0x80c061c8080c06,0x80402010180c39,0x80c06010e4fa02,0x80c80012940454,0x1fc047d011e0047e,0x80c023f808fe02,0x8fe78010180402,0x8fa063e818507f,0x180c0603018fa06,0x180c06011f40c7d,0x8f07e3f294a802,0x80002000180406,0x2000030007200,0x11000400081,0x1c0e022a0000081,0x872023c0010400,0x20c04100120c0006,0x80002420002000,0x1e00415010080415,0xe40c00142100484,0x180039000180c39,0x180c02000180c39,0x180039030e40c02,0x20906000a9500406,0x540c83412140085,0x2080054010180006,0x80c02030090400,0x400411011500410,0x82002080090602,0x5007254430180483,0x21cf8062a2187202,0x20c04152a0080c06,0x90678428090a78,0x2180439010080402,0x8a854012a10e02,0x8f0023c008a050,0x2240487012240489,0x82a02010082a02,0x190c28448091278,0x540c02430190e87,0xe50c39431500486,0x182a060321ca802,0x540c02439e10e78,0x300a0c02818f002,0x149e04028100805,0x540a04028100a0f,0xe40a0503814a005,0x280a0a028440a05,0x141804020100804,0x30180c020100a04,0x30180502830180c,0x10080c06030180a,0x1008040201c0804,0x100805028e40804,0x100804020100804,0x200804020143a07,0x447204028100b41,0x100a0f020140805,0x141404020141404,0xa472051c8147204,0xe40a3905028140a,0x3c0a130284c0a05,0x200a08040141e05,0x200a080281c0a07,0x140aa9028140e05,0x4c26ab02aa80a07,0x201008040202613,0x301008028200a13,0x4e8413098140a13,0x2010080404c2613,0x201005020141e08,0x3c1e05078141e04,0x2010080783c1e0f,0x2010050281c1008,0x200a08040201008,0x181005040142207,0x201005038201005,0x1e8605038200a0a,0x64121a0c8080a07,0x241c090c8242e09,0x58320a048283219,0x1143209a11143209,0x11c32090c8641218,0x648e0a048481419,0x81202010241c0e,0x1140441011cc0417,0x8f0190b8083209,0x11c04175a00832b3,0x10412730485c1217,0x242e090c8248a09,0x11436102386412b5,0x1e03219049148241,0x1e168470c824f019,0x1e08a19048e88eb4,0x11482470c824f045,0x5116819238641247,0x1474b50c91d6809,0x180aa30281c0c06,0x140e0f02adc0a0f,0x5422050283c0e0f,0x15460502a800a07,0x1400a0602adc0ab8,0x142a05590140e05,0x1e00aa00293c0ab2,0x141460751add6ea3,0x2d40a1002ad546a3,0x28d40a33c23820a3,0x1d6e065b81c0c27,0x2dc0cb70301c0eb7,0x14a005a28540e07,0x2800f460a940a007,0x28168055aa80a0a0,0x1c0c0602ad40ab4,0xe472055f0157a05,0x1578050381c0a39,0x30c0a070381c0a07,0x3100abd028140e07,0x1578055f0147205,0x1400a500281c0a07,0x2f8f0053c0140e05,0x2f578bc5eaf472bd,0x2f4a005280140ebd,0x9d7a945e9e12807,0x140ebe5f2f178be,0xe57c075f1400a50,0x2f00e0703af072be,0x1ca0050381d7807,0xe07029400a07,0x1400007001400007,0x1c0e002801c0e00,0x1c00500301c0050,0x1c000703800a006,0x14a00703800a007,0x180a070281c0c06,0x1c1005000147205,0xa070281c0008,0x1800390031400c5,0x18c00000000000,0x1c00061c8e40c78,0x3158cc53c2640007,0xe40c00030e40027,0x140e00038007206,0x448e6d0291c0c06,0x148e05238148e05,0x156847028448f43,0x15681102ad00a01,0x180a390291c0a6d,0x14020503814a005,0x2d00ab402ac80a01,0x11c0c471c91c7405,0x51168632381c8e50,0x2d48eb423ad00201,0x11d68055a0142eb4,0xe40c39030416810,0x149e47238040247,0x48f4723ad00ab4,0x14a0050391c8e01,0x140e07009408e07,0x1c0aa30281c7239,0x149e0503adc2207,0x440e4f0281c9e11,0x28c0a05500140e05,0x13c0ac75b8157005,0x400a15028400a4f,0x140e05280149e05,0x28d6eb751b200aa0,0x28d6a05080156aa3,0x5211ca32828c0e10,0x1c0eb713a8d40a3,0x2800eb7282dc0e07,0x5240e4f03add40b7,0x16945027940a005,0x2d140b402ad54007,0x14a0a05001d6a05,0x2f80abd0281d5207,0x1c0e050381c9e05,0x1c0a070281d7807,0x140e07a58140e07,0x149e05620157a05,0x1c0e05282f00abe,0x14a005280140e05,0x2f57cab02aac0a07,0x2f57abc5e2f57a4f,0x1d7a50029400a07,0x2f84ebd4a2f69894,0x1400a075f2f978bc,0x2f89ebe03af8a005,0x1d78070381d784f,0x1c0e500281c0ebc,0xa005]) n114_cfg n114_l7 n114_len7 rfl (by decide +kernel)
def n114_d8_4 : List (List Nat) := [[w79,w94,w95,w120,w140,w177,w219],[w79,w95,w120,w140,w177,w219,w221],[w79,w95,w113,w140,w177,w219],[w69,w79,w95,w140,w177,w219],[w79,w95,w120,w140,w177,w206,w219],[w42,w79,w95,w120,w140,w177,w219],[w79,w95,w120,w140,w177,w219,w224],[w79,w95,w120,w140,w177,w219,w225],[w1,w79,w95,w120,w140,w177,w219],[w95,w113,w140,w177,w209,w222],[w95,w116,w140,w177,w209,w219],[w70,w95,w140,w177,w209,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l8_4 : LevelN true n114_T 8 n114_d8_4 :=
  levelStep_fast (nl := 94) (nx := n114_x7) (hintWords 512 7 [0x1ca8070281c0e05,0x140e05038140e05,0x1c0e07038140e00,0xe000281c0a07,0x1c00500001c0050,0xa00703800a007,0x1400e07001400e07,0x1400e070001c0e00,0x18a002801c0e00,0x4f0033c00c5,0x18c00038000050,0x1c00c567b3c9ed1,0x3158cc5a6a640007,0x33c9e000381c0027,0x140e00038019e4f,0x448e6d0291d0a11,0x148e05238148e05,0x2d00e47028448f4b,0x2d022055a0140e01,0x15400523814da05,0x40a07029400ad3,0x156a051d0040ab4,0x2808e3a02ad00ab4,0x11c0e472811cda47,0x11d680100d396863,0x2d00a175a2d48eb4,0x1c20b40811d6805,0x11c020123a80a0a0,0x11d68055a0149e47,0x1408e01280048f4f,0x11c0e05280140e47,0x5cf0170381c0250,0x656a170c85c2e19,0x534334c0cb503348,0x2d474b55a5396819,0x5c2017082d42017,0x5d68b50b8402e10,0x5d6a175a85d6ab4,0x4020b50bad42eb5,0x54968b5a8b56a0d5,0x2d568b45a8e96ab4,0x4020b50dad4201b,0x416a105a84020b5,0x5c20b5082d420b5,0x9c36270d8404e10,0x2d1681b1386c4e1b,0x4020100804020b5,0x36d6ab45a2d42010,0x2d568b45ad51b753,0xe472395aad168b5,0x2dd6ebe2828d4607,0x1c0e075e2f00ebe,0x1ca05003adca0b7,0x8d46a31194140a0,0x2f178075f2dd6ebe,0x1416e505b840a007,0x28d4ca05008c9e50,0x28d78bc5ea8d6eb7,0x28ca0b7282dd6aa3,0x54d46a051d413a10,0x1d6e505e01c9ebe,0x2dd7cb75f01c0eb7,0x2f140bc03940a0bc,0x2dd68a0282dd6aa0,0x1c00075f01c0050,0x9c00038000ebe,0x414607000400007,0x1400eb75aa8c0e00,0x2d17c070001c0e00,0xe472395aaf80e00,0x1d6ebe03a8d4607,0x17cbe0001d7cb7,0x1460003a814007,0x13d7c00272dc0025,0x14000000000000,0x28c00a35badd46a7,0x28d40a3a8a7800be,0x13d7c075b81c0154,0x2dc9ebeaaadd7c07,0xe472395f0017c00,0x2dd6e6c5aa8d466c,0x568cf3613d9ed3,0x5680103ad16801,0x2d402a300d596807,0x47401698056e01,0x4002010080402cf,0x28c74015a0056801,0x28d6aa367a8d6eb7,0x2d00201a92d0bab4,0x42eb45aa8d68a3,0x41681051ad002b4,0x282aab767add84cf,0x2dd68b75a005684f,0x2d002b400ad168b5,0x1c02500081d683a,0x140a0b45a004a0b4,0x2817c505eaf40e85,0x1c0ebc5e01d7ca0,0x1c0e5028004a001,0x4a05003804a001,0x2f802a000ad402bd,0x40201038057801,0x1400250008400201,0x2f57aa05eaf87401,0x402b45a2f578bc,0x42e505aaf568bd,0x40a0105e9400250,0x2d002be5f2f178be,0x140024f5f0e94001,0x2d00e07abaf8a001,0x140a0bc282f00e01,0x1c0e070001c0e01,0xe000381c0e00,0x1c00100001c003a,0x1c0e00080400e07,0x13d40070005d6a07,0x1c0e0027a800e00,0x1d0a07039400e01,0x1d40a00381c0e07,0x402070001c0e00,0x28000b50037c0007,0x1a600,0x37d40a05a8040001,0x568b40001c0e00,0xea0002d16801,0x40e005000402a0,0x402e0e5a01c0e07,0x5c201605028200e,0x5c20170b8403010,0x28140e090382417,0x5c1c180705c1c16,0x4820120b85c1c17,0x581416050581416,0xe8140a09028140a,0x2814123c060f018,0x68240a090282412,0x281410070381c0e,0x5c20180805c2016,0x2814120b85c2017,0x381c0e050281c12,0x381c0e070381c0e,0x48240a05048240e,0x581416050581416,0x1e0300a05028140a,0x48240a05048f018,0x38181006048140a,0x30260c06030180c,0x481810060401813,0x40241009030240a,0x40261308040180c,0x482010080402010,0x30260c0b048140a,0x28180a060581816,0x4c24131004c400c,0x240a05048260a]) n114_cfg n114_l7 n114_len7 rfl (by decide +kernel)
def n114_d8_5 : List (List Nat) := [[w95,w120,w140,w166,w177,w209,w219],[w95,w120,w140,w177,w195,w209,w219],[w82,w95,w113,w140,w177,w209],[w82,w95,w120,w140,w177,w206,w209,w219],[w42,w82,w95,w120,w140,w177,w209,w219],[w48,w82,w95,w120,w140,w177,w209,w219],[w82,w95,w120,w140,w172,w177,w209,w219],[w30,w82,w95,w120,w140,w177,w209,w219],[w16,w95,w140,w170,w177,w209,w219],[w28,w95,w120,w140,w177,w209,w219],[w95,w120,w140,w177,w183,w209,w219],[w41,w95,w140,w177,w203,w209,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l8_5 : LevelN true n114_T 8 n114_d8_5 :=
  levelStep_fast (nl := 94) (nx := n114_x7) (hintWords 512 7 [0x100801060041801,0x10020f008e80801,0x45201090040801,0xe872011c8e40229,0x100804008040201,0x100204008300804,0x30180c060301804,0x560140c06030180c,0x10080c060300201,0x100804020a40804,0x41404020100804,0x100207020100801,0x47204020041004,0x280204008180804,0xe40801078040801,0x280201050e47239,0x426011c8040239,0x20020f0083c0213,0x40e011d0200208,0x1400212008200208,0x4020128140023a,0x2010130984c2601,0x41001098201008,0x4c2613098301008,0x202613008041c13,0x10020f040201008,0x3c1e0f020201001,0x20100f008041e0f,0x381008040201008,0x40e08040200201,0x380208008181008,0x1401001050041001,0x382412091400201,0x381c0e070381c0e,0x381c0e070381d58,0x381c0e0d0381c0e,0x401c0e070381c0e,0x5c20170805c2017,0x382e170805c2e10,0x381c0e070381c0e,0x3801c0e070381c0e,0x56cf07870569c159,0x88140aae9e0f15c,0x3c080407888180c,0x38140d038201007,0x40804068100801,0x880e060301c9e0a,0x2994c1800828020a,0x34140d050281422,0x28140aac8284422,0x29c20a050281418,0x4020d238341a47,0x3c020f02034000d,0x41e0d078100200,0x3414240680414a7,0x341a4771028140a,0x28140d008041a47,0x10140f120301824,0x20000f078900804,0xe060301c0008,0x2800a7538601400,0x28155a050901400,0x28300a0c028140a,0x18024702034120a,0x40c0d238100209,0x348e47068048ee4,0x11c3047af11c1a0d,0x288e0d008041a47,0x11c08470491c8e09,0x11c12072383c8e0f,0x88e78010081247,0xab6470111c0447,0x11cf00d050348e47,0x11c124723825ca47,0x40e000683c8e39,0x20e23836be47,0x11c1200238200007,0x11dcc01000001247,0x11cf0470811c0360,0x348e0d238008e00,0x11c8e02ae11c0447,0x341a180c11c2c0a,0x601a01008348e47,0x11c100d0491c1a0d,0x348e0800824a801,0x11c1a0123a60020e,0x11ec20a2391c1a47,0x11c8e0d06b8c2c47,0x24b04706804020d,0x3c8e39238248e47,0x11c8e090391c1047,0x804070491c8e15,0x88e02238088e78,0x1e1cee72380aba47,0x11c8e0d0c0348e47,0xc26030980c2603,0x3a026130183c0603,0xc26030980c180c,0x3a4060e0980c2613,0x4dd2e90800c06e9,0x3add413743a02603,0x3b1d80e083a9d610,0xdd2030983c060e,0x3a406e901ba406e9,0x3a406e90980dd203,0x3806e901ba40613,0x4dd01309ba406e9,0x3add4e809ba026e8,0xc52080400dd6ec,0x300608018a41008,0xc10030980c1003,0x10080f018100604,0x200606040200604,0xc14080400c0e08,0xc180c018a41008,0x201008018100803,0xe42039280a41008,0xdc20a05384a050,0xc10080180c0603,0xc18030600c1808,0x1006130600c181e,0xc0803020100604,0x1401004018100604,0x201008040201008,0x302639050e4a008,0x201e040203c260c,0xa41029040201008,0x1405208040201008,0x281c50280e42e39,0x201804020301c0a,0x4c1008040201013,0x4c1808040201008,0x4c180e09830260c,0x10100402020260c,0x2010040203c1004,0x3c080f0203c0804,0x200804020101e04,0x201008040201050,0x200e08040281008,0xa41008040181008,0x1401008050201008,0x3b4180c768e41439,0x31da0c063b4200c,0x30180c07831daee,0x3018ed063b418ed,0x31daed0603818ed,0x3b9dc0c07bb9dc0f,0x41def0083c1de0c,0x3b9da0c073c5e20e,0x3b418ee7683018ed,0x31da0c76831da0c,0x3ddc0f0603ddced,0x3b818ee07bb81eee,0x3b818ee07031dc0c,0xf078bc1de0c]) n114_cfg n114_l7 n114_len7 rfl (by decide +kernel)
def n114_d8_6 : List (List Nat) := [[w47,w95,w120,w140,w177,w209,w219],[w95,w120,w140,w146,w177,w209,w219],[w50,w95,w120,w140,w177,w209,w219],[w33,w95,w120,w140,w177,w209,w219],[w95,w120,w140,w156,w177,w209,w219],[w95,w120,w140,w177,w188,w209,w219],[w95,w120,w140,w177,w209,w220],[w95,w120,w124,w140,w177,w209],[w95,w120,w140,w169,w177,w209,w219],[w95,w120,w140,w177,w202,w209,w219],[w95,w120,w140,w177,w213,w219],[w66,w95,w120,w140,w177,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l8_6 : LevelN true n114_T 8 n114_d8_6 :=
  levelStep_fast (nl := 94) (nx := n114_x7) (hintWords 256 8 [0xf0404040f040404,0xc0404040c040404,0x408040404040404,0x40f0404040f0404,0x40f0404040f0404,0x40c0c0c0c0f0404,0x8080f0f04040404,0xa1039393939390f,0x4040404040a0a0a,0xc0c0c0c08080c0c,0x40c0c0c0c0a0c0c,0x404040408040404,0xf04040404040f04,0xf080f080f080f04,0xc0c033939393908,0x30f030404040303,0xf0f03040404040f,0x39393939390f0808,0x30c030a0a0a0a17,0x304030c03030403,0x30c0308030c0304,0xc030c0a030c030c,0x30404030404030c,0x40f030404030408,0xf03040f03040403,0xf03040408030404,0xf0304040f030404,0x80f04040f030404,0x3939080f080f080f,0x409060204093939,0x4090c0904090602,0x404090404040c09,0x904090604040908,0x4704090f09040906,0x202090647040906,0x213020402040209,0x210090206020929,0x40904040947020a,0x909090c090c090c,0x40c4709470a0909,0x604040409040404,0x613094704044709,0x94709470a134709,0x208091002080947,0x908090c09080910,0x804090408080913,0x60908090808080f,0xa47080907090809,0x90202090e470809,0x80208020f020c02,0x1002500902100209,0x8090c090c094702,0x90909090c080908,0xf08134709471e09,0x90f0c0908080808,0x8080809470f0c47,0x4709470808470906,0xd0c0c0d4750091e,0x40d100404040404,0x71313071004040d,0xa0d11390d390d39,0xc040d04040d0d0a,0xc0d040d040d0c0d,0xd0d0d0d0c0d0c0d,0x4040c0d0d0d0a0d,0x404040404070404,0x4040d04040d0d39,0xd0804040d07040d,0xd0f0d040d390d04,0xd0a0d040d0a0d04,0xa130d130d0d3904,0xc100d0d0d0d0d0d,0x80f0c0c0f0d130c,0xd080d0708080808,0x70d100d07070808,0xd0c0d0d10100d07,0xd0c080d08080d0c,0xd0c0d080d080d13,0xd0d0d1e0d0d0d0d,0xd0f080808080813,0xd0d0f0408080d04,0x808080d0f0c0d0c,0x80d08080d0d0708,0x60d080d070d0d08,0xa0d080d070d080d,0xd070d1e0d0d080d,0x100c0c100e0c0c0e,0x1110110707131307,0xc0c120a0a121107,0xc070c130c130c0c,0x120c0a0c12120c11,0xc110c070c130c07,0x130713070c0a0c0a,0x120a0a07130a1307,0xe0e0e100c0c0e0e,0x1307100c0c100e0e,0x1107111011070713,0xc0c0e0c0e0c0e0e,0xc070c130c130c0c,0xe0c0c0e0c111111,0x110e110707131307,0xc070c130c071107,0xc03130713070c11,0x170304040403030c,0x1703040404041003,0x3939393929292929,0xc030a0a0a0a1739,0xc03040304030304,0xc03040304031204,0x30c29030c0c0304,0xc030c0a030c030c,0x30429030404030c,0xa03040304030404,0x404070304040304,0x404390304040803,0x4040a0304040603,0x3939393904040f03,0x393939390a0a0a0a,0xf0f131313130e13,0x1708080808080f0f,0x1708080808081008,0xf20e505050175050,0x130f131313130ef2,0x808080808081308,0x808080812081308,0x1313131313080c08,0x80f08131313130e,0x804080f08080808,0xf0f0f0f0f040808,0x808080f0f0f0f0f,0x8080e0808080808,0x608080807080808,0xa0808080e080808,0xe0e505050500808,0x176d063939060e0e,0x17150615066d176d,0x63939060ef3f30e,0x6060e0e0e0e0e0e,0xe0ef3f30e0e1e0e,0x606060639063906,0x1506061539063906,0x6f3060e0ef3f30e,0x1107111107171107,0x1107110711110711,0x711f40707070707,0xe1e0e0e0e0e1111,0x75050074f8b178b,0xe0e0e0e0ef4f40e,0xf4f40e0e07505007,0xf40e075050070e0e,0x500750070ef4]) n114_cfg n114_l7 n114_len7 rfl (by decide +kernel)
def n114_d8_7 : List (List Nat) := [[w69,w95,w113,w140,w177,w209],[w95,w113,w120,w140,w177,w206,w209,w219],[w42,w95,w113,w120,w140,w177,w209,w219],[w95,w113,w120,w140,w177,w209,w224],[w95,w113,w140,w169,w177,w209,w219],[w95,w113,w140,w177,w202,w209,w219],[w64,w95,w113,w140,w177,w209,w219],[w95,w113,w140,w177,w213,w219],[w66,w95,w113,w140,w177,w209,w219],[w66,w95,w113,w140,w177,w219],[w95,w113,w140,w177,w206,w209,w219],[w42,w95,w113,w140,w177,w209,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l8_7 : LevelN true n114_T 8 n114_d8_7 :=
  levelStep_fast (nl := 94) (nx := n114_x7) (hintWords 512 7 [0x481c0e060401c0c,0x381962060302412,0x3818130604c180c,0x381c0e07038181a,0x4c201006030200e,0x402010080402013,0x4c1c0e060301c10,0x381c0e070381c13,0x303e0c098303e0e,0x88262009880181f,0x88180c11088469d,0x293a9d0c0081802,0x300804060301422,0x381803098201013,0x88080401810080c,0x1872061101c9e0c,0xf0180c061400e22,0xc183f1f84c183c,0xf0060a1e0301c0c,0xf4184108030180a,0x30180c05030180c,0xf0180c0600c2603,0x241a0d0480c063c,0x87a3d0682c160d,0x30080300008189e,0xc1804060001e24,0x40180c0500c780f,0x301c0306028183c,0x241a0d0480c060c,0x13c000682c160d,0x601824060304824,0x30180a120293c9e,0x3c182402010080c,0x184807000201000,0x301807038900c39,0xc41845060f0780c,0x30180c1e8308a0c,0xc180306030180a,0x28180c1e0601813,0xc1c0e018f47a3c,0xc180c060301c03,0x17464031e0f0060e,0x1747a5d1ebd464f5,0x174180b0602c185d,0xc060c018301403,0x3c060f0700c1803,0x381c03070f40632,0xf0060c018301c0b,0x3064030600c7803,0x38060c06038060c,0xc180c1e80c180c,0x2c78031e030160c,0xc783e01840180c,0xf078031e00c183c,0x31ec3d1e8c8180c,0x2c180b06030160b,0xc060e0700c340c,0x400617018f0143c,0xc82e03050f0143c,0xf42e3d0b8c82e17,0x28140a050282e17,0xc140305038060e,0x58c1c0305038060a,0xc1c3d018c81c03,0x28060c060301c0e,0x2878031e0f8060a,0xf014031e00c7803,0xc1c0a1e0f0063c,0x287964018287818,0xf03403050f03203,0x48143c1e028060a,0xc81c0a1e0f01403,0x28140a055947a3d,0x387a3d050f47a0a,0x5c620e0b8381c0e,0x607e171f8606217,0x407e171f8402e17,0x1042e170b9042e17,0x381cf20bbc81c17,0x38620e0758c1c31,0x38300e070fc1c0e,0x1041c0e07104300e,0xfdee310984c260e,0x287e16188c5ee3f,0xc52e31050c42c3f,0x381c31b33c86241,0xfc823f208381c3f,0x1041c3f790fc1c0e,0x647e1a208687e19,0xfc14f2050fc1c0e,0x381c41b3bc8820e,0x6030450b8602045,0xc82c45070601c10,0x388a16190288a0a,0x688a1a228648a0e,0x11414fa071143245,0x381c0e070381c0a,0x5c3045398c86473,0x5c2e17228608a18,0x39f4187d0382e45,0x388a0e190c81c0e,0x388a0e07038300e,0x381c0e071141c0e,0x1148a18190c83045,0x3e864fa07114e632,0x1148a45229146432,0x3e88a0e07115f40e,0x381c0e070388a18,0x5c2e170b85c2e0e,0x5c34170d05c2e17,0x381cf30bbcc1c17,0x381c0e070381c0e,0x381c0e3c0381c0e,0x683478b4bf6d0fd,0x381cf33c3cc1c78,0x3cde60e3c0683478,0x381cf30d3cc1c0e,0x832090b8083209,0x343209070641210,0x64121606828120a,0x24300d0c826d40d,0x28320d0c8243219,0x381c19068281212,0x81217010081c09,0x1140441011cc0417,0x242e020b8083209,0x381a020bbd00419,0x248209070241c09,0x1e0320e048641245,0x114360e068641c09,0x1e01a19049148241,0x1e1e80d0c824f00d,0x1e01a19048381af4,0x114820d0c824f00d,0x5ade81906864120d,0x641c0e0c835e809,0x1e01c170b8642e17,0x5b433040cdb0320e,0x39e96b7a066dc19,0x382e0e070381c0e,0x5c2e170b85c2e17,0x381cf40bbd01c17,0x381c0e070381c0e,0x412df04070381c0e,0x381cf4b8bd01d70,0x2753a22073d1e80e,0xfc64311e0f06222,0xf0143c08028643f,0xf6783d20860140a,0x28140a0502aa041,0xfc64311e0f06359,0xf0143c07028643f,0xf6d03d20860140a,0x28620c06032de41,0x28780a1e0287e18,0xf0623c188f0620a,0x282c3f1e0f0623c,0x287e0a1f8f47e41,0x687a0a1e0647a3f,0x28143c05028143c,0x287a3d05028780a,0xf2e431050f07a3d,0x5cc620a1e040620a,0x28143c070c4143c,0x68620a1e0581431,0xc4143c0c8c4143c,0x278480a18828780a,0xc4780a1e0c4489e,0xf48a45188c48a18,0x28140aa89147b3d,0xf0143c18d68140a,0x1148a31189143031,0x301970228f6d23d,0x28620a1e028620c,0xf03031050f06218,0x286374050f07831,0x28623d18914783c,0x287a3d050c41431,0x7a3d]) n114_cfg n114_l7 n114_len7 rfl (by decide +kernel)
def n114_d8_8 : List (List Nat) := [[w48,w95,w113,w140,w177,w209,w219],[w95,w113,w140,w177,w209,w224],[w52,w95,w113,w140,w177,w209],[w95,w113,w140,w172,w177,w209,w219],[w30,w95,w113,w140,w177,w209,w219],[w95,w113,w140,w177,w209,w226],[w9,w95,w113,w140,w177,w209],[w95,w120,w140,w159,w177,w209,w219],[w95,w120,w140,w177,w191,w209,w219],[w69,w95,w140,w159,w177,w209,w219],[w69,w95,w140,w177,w191,w209,w219],[w69,w95,w108,w140,w177,w209,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l8_8 : LevelN true n114_T 8 n114_d8_8 :=
  levelStep_fast (nl := 94) (nx := n114_x7) (hintWords 512 7 [0x81409ba8081409,0x281376048281210,0x28120a050f01c09,0x24306005026ee60,0x28c04705024320a,0x381460238281212,0x87802048080409,0x81245011040460,0x2814020c8240478,0x180123c04d6c8e02,0x1e01209228248209,0x180180c238641209,0x28780a048f0c03c,0x180783c238641460,0x24c078300247847,0x11c1247050288e19,0x174ba0e3011c1260,0x4c464161e0f02c0e,0x1e07a781e974645d,0x5e0243c090f02552,0x3acc320b0f0780e,0x5c4f03d3c0f41c32,0xc8783e1904af212,0xf0783d1e0f6e83c,0x48f03d1e8c8240e,0xf0243c1e848783c,0x38783a070f0343d,0x381c3c07038780e,0xc878321e048243c,0x387a0e1e0687a3c,0x58783c0b0381c0e,0xe87b0c194307432,0xf01c3c070e8743d,0x38640e070c81c0e,0xf0640e070f41c3d,0xc8783d1e0f47832,0x24040204de87a3d,0x83209398086402,0x104041904840057b,0x240478010248a02,0x5708e020c3940419,0x243209398246409,0x104121904838137c,0x241278048248a09,0xc832090d8808e19,0x608a0a04858640a,0x646409228608241,0xc88ee5193948e09,0x243219048683245,0x281212050648e19,0x643045070383247,0x11482470c8243245,0x648e090c91c1247,0x83209be8083209,0x64137e048641210,0x2832310c8241c09,0xf82c1918828137f,0x24321904868323f,0x281212050648e19,0x80409070383247,0xfc0431014c00409,0x240478010248a02,0x5748e023c1600419,0x247e0918826ca09,0x6412093c0241245,0xfc7e441884c2647,0x2462780c8246244,0x5e88e313c1608e19,0x6430450c8fc3209,0x648e09239147e47,0x3832472c0270058,0x1807a3d30038c663,0x68c0190c18e6418,0x1802460095103260,0x38c03d1e9830212,0x18034600c8601d67,0xf4c0121384ad619,0x180c060301807a60,0x1803382301802460,0x180c012c0064c01a,0xe81c6009038c012,0x1801c0e300381c60,0x38c18330180320e,0x48c00e30038c060,0xf4c00e070381c12,0x6475131d44cc03d,0xf4c03a0c9803460,0x641c0e07038c03d,0xf4c00e0c9801c60,0x64c060301807a60,0x2c180c05864c060,0x2c2004020100804,0x4c5210020101604,0xe472391c8e45213,0x10160a0582c1410,0x2c080c0202c0804,0x2c080b0202c080c,0x2c180c05848080c,0x2c180b0602c1829,0x2c180b05d88140c,0x10520402010080c,0x100804020100804,0x1008040582c1404,0x101608020101607,0x2c0c040202c7204,0x3c1604058281604,0x282639098e4080b,0xe4160b1c84c160b,0x3c1613060301c0b,0x2010080403c180c,0x20100b0402c2008,0x140a05008140a010,0x4c180b0702c160e,0x201008058301e0b,0x20260b04030100b,0x20180b0402c100b,0x38160c058301612,0x2010080982c160b,0x2016040583c1008,0x3c180f0603c0808,0x20100804030160b,0x2c160e040201008,0x20100b038201008,0x20160e058201606,0x2c16500402c140b,0x30180b0602c1850,0x30160c05830900c,0x2c180cc202c180c,0x28180b05830160c,0x40180c241201962,0x124200c0602c180b,0x128204a081242613,0x120140b058282010,0x12018480f830180c,0x28184806120180c,0x2c3e0c06120160b,0x6c180c0584c180c,0x2c180b0e030180b,0x30160a05830160a,0x2c160a099282649,0x4c184a0582c1413,0x610160c0802c180b,0x108260c0602c260c,0x3026130584c160c,0x1781c130582c180b,0x4c844209978180c,0x4c260b0982c2013,0x40ca1008040ca10,0x10884130702c160e,0x4c160c05858260c,0x178185e06178180c,0x4c180c21030160b,0x2c160e099082642,0x4c260b0d84c2642,0x4c160e0584c161c,0x2c16650982c140b,0x4c160b0602c180e,0x30180b0602c1813,0x2c181306030260b,0x40160e0982c160c,0x40200b0984c2613,0x4c261309840180c,0x382077080402077,0x30181605838160b,0x30180c0984c180b,0x4c380b0984c360b,0x281613058381613,0x1dc18130604c260b,0x30160b07030ec0c,0x2c1c130984c2613,0x38160b3b84c260b]) n114_cfg n114_l7 n114_len7 rfl (by decide +kernel)
def n114_d8_9 : List (List Nat) := [[w69,w95,w140,w177,w206,w209,w219],[w42,w69,w95,w140,w177,w209,w219],[w95,w101,w120,w140,w177,w209,w219],[w42,w95,w120,w177,w209,w216,w219],[w42,w95,w120,w177,w209,w219,w224],[w80,w95,w120,w140,w177,w209,w219],[w30,w95,w120,w140,w177,w216,w219],[w95,w120,w140,w175,w209,w219],[w34,w95,w120,w140,w177,w209,w219],[w34,w95,w120,w140,w209,w219],[w95,w102,w120,w140,w177,w209,w219],[w95,w120,w140,w177,w186,w209,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l8_9 : LevelN true n114_T 8 n114_d8_9 :=
  levelStep_fast (nl := 94) (nx := n114_x7) (hintWords 512 7 [0x120900c06030180c,0x30180c21108180c,0x30180c061201848,0x30140c06030180c,0x4c8442098309048,0x30184806120200c,0x54cca4a9f128ca18,0x4c180c05028140a,0x301848061201842,0x30900c24030900c,0x4c84130604c8448,0x6c1842099082642,0x3018480e0301848,0x30900a06030900a,0x30184825028940a,0x30900c06030900c,0x120200c061230a0c,0x30901606030180c,0x120360c06120380c,0x28180c24028180c,0x30900c06030180c,0x30180c060301848,0x28180c06030180c,0x1dc300c24030900c,0x12a7e4a3b9dc2613,0x30140a0502aa877,0x30260c06030900c,0x12018480c0301848,0x128267724028180c,0x12814130504c1413,0x30000402000940a,0x100004020004a00,0x3c00000003c000f,0x9c07001387200,0x30180e0029c000a,0x101e000783c1800,0x3c000f078100004,0x1e00040001000,0x3c1e060003c1e07,0x3c14000783c1c00,0x30000c02010180f,0x27818390601c000f,0x3c0185060281972,0x3c080f0003c1e04,0x3c0004078101e04,0x1c1e00078001e00,0x100804020e41439,0x180804020100804,0x100804020100804,0x100804020100839,0x100804020440804,0x3c1e0706030180c,0x1c72061c8187207,0x289e04020100804,0x30180c06028140a,0x10080406030180c,0x30180c060281804,0x101e0f0303c1e39,0x101004020100804,0x101e04078281e0a,0x100804030e40c39,0x100804020101404,0x4200804020100804,0x100804020100804,0x10080a020100804,0x380804020100804,0x3c1edc06030180c,0x55472391c8e472dc,0x10080405028140a,0x30180c066180804,0x28180c06030180c,0x10180c060301974,0x3c7204020100804,0x3c140f078281e39,0x10080402010080f,0x1072391c8e40808,0x3c0839020100804,0x141c4f020100a04,0x3c0c0e02830180c,0xa41e05020100805,0x1c0a08278200a07,0x140c050881c9e05,0x141c4f038141e15,0x300a0e02828140a,0x100a04020157005,0x140a290293c0a06,0x13c0a06028540c15,0x10080c3c0141405,0x162c0c27830520c,0x30140c3c2381805,0x13c08060213c0c28,0x180815028149e06,0x142a05148100c04,0x4589e0a050a49f16,0x1a8a80f350141405,0x1aa306a8b9a81e0f,0x3c1e0f2b83cae0f,0xa41e0f0783cd41d,0x45e2e27079a81e6a,0x1a81e0f2b95c1e27,0xa4ae292b8a41e6a,0x15e2e7823118f04f,0x45e2e6a354622e57,0x11a2e7813c5cae57,0x15cac0f0783c4f17,0x1c1e570795c1e6a,0xa41e0f2b83cae0f,0x3c1e6a0795caf19,0x118b057231a81e6a,0x18500c060a0ae58,0x1d941d038180804,0x1e28a07030540c07,0x300804061e0140a,0x181807060801807,0xa0180a061e0500c,0x180806020180806,0x180e04030100c04,0x2814078c81c0c15,0x201006050180e18,0x205208040205208,0x4c1008040301008,0x102204040101008,0x100804078201004,0x201008030201008,0x20100a040201007,0x3c260c0604c5208,0x2010290403c0804,0x540c07148201008,0x1e0140a3c1400e06,0x20260806010080c,0x30260c040201008,0x30260c3c04c1813,0x1008560403c1013,0x101e08020101008,0x20080f0203c080f,0x201006040201050,0x201408040205208,0xa41006050180e08,0x202608060205208,0x181056078130e04,0xa0520805020a008,0x3c0804078a0180c,0x1e28c50030540c50,0x300804061e0140a,0x30f028060181850,0x101e04078a0180a,0x280c500203c080f,0x80402020100406,0x180802020100402,0x80c0203808a002,0x82206088080406,0x30040e01390040a,0x101e02030081802,0x1c040f030100404,0x80c06040081006,0x180410030180406,0x180c0e0103c0c02,0x80802030181402,0x8040c01030040c,0x30040cba8080402,0x180404030100c27,0x180806010180c04,0x440406030180404,0x80c02280281407,0x101e13060302606,0x201008040201e04,0x2010080401c1007,0x180c06030180e08,0x10195e0502a3407,0x201008040201804,0x301008040201013,0x32ee130604c1813,0x2008040404c1813,0x200804078200804,0x101e04078100808,0x1008040203c080f,0x201008040200c08,0x201006040201008,0x200e08040200c08,0x180c08040281008,0xc06]) n114_cfg n114_l7 n114_len7 rfl (by decide +kernel)
def n114_d8_10 : List (List Nat) := [[w48,w95,w120,w140,w177,w218,w219],[w83,w95,w120,w140,w177,w209,w219],[w95,w117,w140,w177,w209,w219],[w71,w95,w140,w177,w209,w219],[w35,w95,w120,w140,w177,w209,w224],[w36,w95,w120,w140,w177,w209,w219],[w95,w120,w140,w177,w187,w209,w219],[w30,w52,w95,w120,w140,w177,w209,w219],[w52,w95,w120,w140,w177,w209,w225],[w95,w120,w140,w177,w196,w209,w219],[w81,w95,w120,w140,w177,w209,w219],[w51,w95,w120,w140,w177,w209,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l8_10 : LevelN true n114_T 8 n114_d8_10 :=
  levelStep_fast (nl := 94) (nx := n114_x7) (hintWords 512 7 [0x4700c398e0180d1c,0x4701e068e476391d,0x181e0f07c723c0f,0x18731c0301a380f,0x472380f13c763a27,0x4781e0f8f4781e0f,0x47e3e780383e3c0f,0x47a411d8e4723a78,0x9e3b1e8f4823b1e,0x4701e278ec7e3a78,0x3e3d1c0783e391e,0x3e3d1c07c701f1c,0x4781f1e07c781e0f,0x3a1204020063c0f,0x581c01060301801,0x3c020402010020f,0x41188040040e29,0x1872060081cf007,0x41401090040e01,0x424020c00848020f,0x42c04008100801,0x4f039008a4023a,0x28020a008047478,0x30520c020101801,0x481839064241909,0x30240100de0245d,0x61808290238c5212,0x4020a020e40839,0x424781c8e45204,0x387201008482401,0x5808040b038180c,0x5c72171485c2e29,0x48140a0905c2e39,0x38182906010080c,0x48240c1c8301c0c,0xa4082909030140c,0x1014041c8107204,0x48f0391c8a4080a,0xe4143909048140a,0x10080c08030200c,0xe418130604c180c,0x30240a09030200c,0x400804080482012,0x4072101484c2629,0x48140a090402039,0xe408390204c0829,0x4c5204050101404,0x48260a098482639,0x3cd60f358e41439,0x1ac1d2235c841e6b,0x3c1e0f9183e460f,0x1ac1e6b0783cd61d,0x486420e0903c1e0f,0x1ac1e0f91c8c1e0e,0x37a4878923781e6b,0x48e421291c8c243a,0x37a426b35c8a4323,0x48e461290c864921,0x48cd7230783c2521,0x3e472307c8c1e0f,0x3c1e6b079ac1e12,0x48e47243583e4723,0x201029040201124,0x201808040205208,0x2008080404c1008,0x3c1008020101c04,0x181008040100804,0x201008038201008,0x30260704020100a,0x201e040203c260c,0xe4a029040201008,0x281412281407278,0x20100c020101812,0x4c18130604c1008,0x2010130604c1812,0x3c1004020200804,0x101e04078101e04,0x20100804020a008,0xe4a008050201008,0x3c260c0604c720a,0x2010080403c0804,0x201008148205208,0xe47439280a41008,0x301c0a05038a050,0x201008040300804,0x201008098201808,0x30260c098301008,0x20260c098301c13,0x3c1004020200804,0x3c0804040200804,0x101e04078101e04,0x201050040100804,0x201008148201008,0x1810080401c1008,0x201008148201008,0xe4143928020100a,0x242c47238101a09,0x2608e040691c1047,0x11c1a47238361a47,0x581e47238100847,0x11c8e0d2391c1a0d,0x11c120223860040d,0x208e470791c1247,0x11c12070791c8e08,0x11c0e092391c2a47,0x11ef4472391c7247,0x11c8e472b83c1e47,0x4941a0f0691c8e0f,0x2a4c0a9311c8e47,0x3c152693c9a4f26,0x4981e0f934941f26,0x381e0a07ca24d28,0x3e4d260783a4f27,0x1e2512907c964a0f,0x3e4b25078ea5328,0x4964b2a93c9a4d27,0x3a55279449e5327,0x3e4e0f92c941c0f,0x3e4c0f934964c0f,0x4981f259303c1f26,0x3c1f259283e4a0f,0x84e0007c964a0f,0x52290009c0400,0x38009e29,0x80e000381c0007,0x2207088080081,0xa40560730003081,0x2280010802,0x30000e01030040e,0x212f602010080402,0x140a01d0009d0802,0x13c082907800001d,0x8222901010000f,0xe001493c524f,0x1c0008000180008,0xa00008808001d,0x400c810101c0050,0x380008088080c00,0x81ce6050001418,0x1c1008028440411,0x380a0c098300a07,0x140839020141e0f,0x2010080281c0e0f,0x142207038140e05,0x1c0e050301c0a06,0x380a0a038280a07,0x147205620142605,0x1c1005040200a0f,0x180a15030540a05,0x3cf0053c0140e05,0x4c10080984c7213,0x4cf094098140a07,0x3c1008078a02694,0x3c0e06028540a0f,0x140a07038e41e39,0x1c10070401c1007,0x1008050381c2a05,0x101e04020101e04,0x300804020300804,0x200804020100804,0x100804078100804,0x10080f02010080f,0x301e04020101e04,0x10080402030180c,0x181e080403c1e04,0x281407030180c06,0x30080402010140a,0x30180c060301008,0x10180c06030140c,0x100804040100804,0x1008040203c0804,0x201e08078101e04,0x180c060403c100f,6]) n114_cfg n114_l7 n114_len7 rfl (by decide +kernel)
def n114_d8_11 : List (List Nat) := [[w95,w98,w120,w140,w177,w209,w219],[w95,w100,w120,w140,w177,w209,w219],[w95,w120,w140,w148,w177,w209,w219],[w95,w120,w148,w177,w209,w219],[w30,w95,w120,w140,w177,w219,w226],[w95,w120,w140,w177,w217,w219],[w31,w95,w120,w140,w177,w219],[w84,w95,w120,w140,w177,w209,w219],[w95,w118,w140,w177,w209,w219],[w72,w95,w140,w177,w209,w219],[w54,w95,w120,w140,w177,w209,w219],[w95,w96,w120,w140,w177,w209,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l8_11 : LevelN true n114_T 8 n114_d8_11 :=
  levelStep_fast (nl := 94) (nx := n114_x7) (hintWords 512 7 [0x31400c5000180c00,0xc39000e47200,0x140007000000007,0x1400a06000540c15,0x1401c003c0003000,0x3c005028030000c,0x1e06020000839,0x1c0008000200007,0x180008280140e00,0x1401c000881ca005,0xe40c5028028000a,0x1c0050280000c39,0x618a784c81c0a05,0x1800061c80050c5,0xe40c39030180a05,0xa007001400a00,0x140e05039400050,0x80402010201002,0x20100207808a802,0x15004070101c1002,0x43c0411038440402,0x81c0e2a0093002,0x3804100609c040c,0x3c0802021501e02,0x2004080401c040f,0x18a802038080e07,0x80e11010180410,0x39300a0102a1e0e,0x81002098082602,0x5f40402010080413,0x20a80f1384c0413,0x3ca8110103ca808,0x9300f8783c2202,0x200e028c81c1011,0x440454088081007,0x3c080c060301811,0x101e04020100804,0x3c080402010080f,0xe40c3907820100f,0x28140a050447206,0x100804020101804,0x10080402030080c,0x301808040301804,0x30180a06030180c,0x10080402010180c,0x20080402010ac0f,0x100804078100804,0x10080f02010080f,0x3c0804020101e04,0x102a08020100804,0x3c08040203c0804,0x100804078100804,0x201e0807810080f,0xe40c390403c100f,0x101e27060304e06,0x1c0e080401c1e04,0x2a5611038e67039,0x4c180402032c20a,0x30720c038301008,0x3c4e0c05032fe27,0x101e04c38200856,0x1c080f0203c080f,0x201408038207208,0x15022471c8287207,0x11cda47238442247,0x2c08e115811c8e11,0x11cb04703018e011,0x11cb011239608e47,0x2c072395811cdc6e,0x1188c47039c0e007,0x6248e062c0188e47,0x11ce0473711cdc47,0x11c8f802c09c8e6e,0x11c8e58239608e58,0x18e070032c0b047,0x188e47580e48eb0,0x118e0471491d6058,0x11c0e063801c8e47,0x381c0e0701c0e47,0xe87407030e47206,0xe80e060a8180e07,0xe472060730d860e,0x180e07070380e06,0x3986c3070380e06,0x180c39030e40c0e,0x1c72061c8180c06,0x380ec30381c0c06,0xe822070301c0c07,0x440e11038442207,0x1c0e070881c5207,0x381c11039600e07,0x1c9e291493c1c0e,0x38b0580701ca050,0x140a007070a4520e,0x381c582c0381c07,0x160b00e03940a007,0x200250039400e29,0x30260c00838e208,0x2808010783c1c01,0x2002070c03c0204,0x40e50038041008,0x48020700818f006,0x42401050041401,0x3c020a009c40213,0x43008008201001,0x4023a28004f078,0x28260f00828020a,0x4ca013040202613,0x4c0201090482671,0x281e0f040201e12,0x14014010083c140f,0x20020109020a008,0x4c260e090040250,0x20300f050281e0e,0x1402e170b9403008,0x4c1e12050282417,0x14026080404c260a,0x2826120904c1c13,0x3c1e080403c2413,0x3c240a078281e0a,0x481050041401c0a,0x48140a280201408,0x30180c08030200c,0x40181304020180c,0x48180a09030a00c,0x20200f060301e12,0x1402010081402008,0x201e12050282410,0x3c180f0603c1808,0x20a008280301e0c,0x281450040281012,0x10080f020100812,0x101804020101e04,0x100804020300804,0x3c0804020200804,0x100804078100804,0x10080f02010080f,0x10180c060301e04,0x201e0f020100804,0xe472391c8e41e08,0x10080a050281557,0x301808040300804,0x30180a06030180c,0x20080402010180c,0x101e04020100804,0x3c080f020100804,0x201e08078201e08,0x2814001c8e47239,0x2814002c801be00,0x7000581400,0x1e0f0783c0000e00,0x2802001d01cf000,0x31be0e000041400,0x281e00071641800,0x1c000f0b0100004,0xe00040001000,0x1c0e0600018f007,0x41400040042400,0x37c00df05028b212,0x480e596f81c0059,0x280012090040212,0x2814160501c0029,0x1c0007000280201,0x40207090000200,18]) n114_cfg n114_l7 n114_len7 rfl (by decide +kernel)
def n114_d8_12 : List (List Nat) := [[w95,w121,w140,w177,w209,w219],[w95,w115,w140,w177,w209,w219],[w95,w120,w140,w150,w177,w209,w219],[w95,w120,w150,w177,w209,w219],[w85,w95,w120,w140,w177,w209,w219],[w95,w119,w140,w177,w209,w219],[w73,w95,w140,w177,w209,w219],[w55,w95,w120,w140,w177,w209,w219],[w37,w95,w120,w140,w177,w209,w219],[w95,w97,w120,w140,w177,w209,w219],[w95,w122,w140,w177,w209,w219],[w95,w114,w140,w177,w209,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l8_12 : LevelN true n114_T 8 n114_d8_12 :=
  levelStep_fast (nl := 94) (nx := n114_x7) (hintWords 512 7 [0x301810080301810,0x400e070984c0e10,0x2814120801c2010,0x30260c060301812,0x4818100601c1813,0x300e12060281812,0x2818160601c1813,0x4c0e1303830140c,0x281407098282607,0x282c0e070381c12,0x1c0e170b81c2c0a,0x2824170385c2e17,0x1c1c0a05038240a,0x1c1c0e0381c1c0e,0x1c2412050282412,0x282c0a03828520a,0x1c0e0705028140a,0x280e12050280e07,0x10180c06030240a,0x3c080402010080f,0x100804020101e04,0xe4720f040201e0f,0x28140a1d0e47239,0x10080402030080a,0x100804060101804,0x301008060300804,0x30140c06030180c,0x10080402030180c,0x10080802010080f,0x101e04020101e04,0x3c08040203c0804,0x100804078100804,0x10080f020100808,0x101e04020101e04,0x201e040203c0804,0xe4100f0403c100f,0x38180c070e47239,0x20102907810080f,0xe8a0391d0e4a029,0x10080c07028140e,0x30a00c04020260c,0x30140c070381839,0x101e04040101e0e,0x140080f0203c080f,0x201408148207208,0x180c051c8287250,0x141847060141c47,0x108e040283c8e0e,0x11c10050391c1e05,0x440e3a0281c0a08,0x1c0a065a8140c05,0x141401050142401,0xe40a47029b40a12,0x147405030e40a39,0x142a060a8140a18,0x141401028e80a06,0x11c0c471c91c020a,0x14da05239b48e6d,0x702123191cda47,0x1872060911c2401,0x48e47028148e39,0x11c0a150291c8e01,0x488e47008048f89,0x381c0e090140205,0x5c30061c8e40c0e,0x640c15030643017,0xe40c12050282417,0x641c0e070380c39,0x48240e0c8181c06,0x18720609048140a,0xe40c06030180c39,0x483206030647206,0x18140609048140a,0x30180c08030200c,0x1818130604c180c,0x30240a09030360c,0x18180c030482012,0x400c1b0804c2610,0x48140a090403606,0x1818060604c1806,0x4c360c030300c0c,0x48260a098482606,0x180804238181406,0x11c0847030100847,0x10080c238108e0c,0x108e08020108e04,0x11c0c470211c0c04,0x188e042383c8e04,0x3018470791c0847,0xa45204020100847,0x11c0c060311c5229,0x108e47050288f47,0x11c18470611c0847,0x608140c2391c8e47,0x10080c238308e47,0x1808040211c0804,0x11c0c04020108e47,0x11c5247030180c47,0x11c8e472391c140a,0x2010470c0201047,0x208e0c238208e10,0x1010080411c2647,0x741e08040108f8a,0x188e08238201008,0x11c10470391c1047,0x4c8e07238208e0a,0x201e0f0783c8e13,0x182a06238201008,0x11c8e0a0511ca047,0x208e082384c8e13,0x11c24472391c8e47,0x20100f0404c8e47,0x11c8e0f0791c1008,0x2010082391c1e0f,0x2810080411c8e06,0x2802472391c8e47,0x28020200808020a,0x1400250280042c01,0x802780101c0207,0x41401008440e11,0x4180207004020a,0x101a0f00838040c,0x340e01078340801,0x1c0207068200208,0x80c0108018f002,0x40c01090040e11,0x22c040a01048020a,0x22c040203808a002,0x40212010440402,0x814500501c240d,0x340201068081a0d,0x342202069e01a02,0x40212010340201,0x40200c06040240d,0x1c261303840180c,0x482207088402207,0x30180c06048140a,0x4418070604c1813,0x48180a06048240c,0x4418070604c1807,0x4c0e0c05030140c,0x1c260a0981c2607,0x381c0e07048140a,0x140a0070b0281416,0x440e110b8440e07,0x28140e090281412,0x440e07281400e0e,0x2824120881c220e,0x28a00a03848240a,0x28140a050441407,0x280e070381c0e0a,0x4814120501ca00a,17]) n114_cfg n114_l7 n114_len7 rfl (by decide +kernel)
def n114_d8_13 : List (List Nat) := [[w95,w120,w140,w141,w177,w209,w219],[w95,w120,w140,w177,w178,w209,w219],[w95,w120,w140,w142,w177,w209,w219],[w95,w120,w140,w177,w180,w209,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l8_13 : LevelN true n114_T 8 n114_d8_13 :=
  levelStep_fast (nl := 94) (nx := n114_x7) (hintWords 512 7 [0x10080406830180d,0x101a04068400804,0xe40e502801c2c04,0x281a111c834720d,0x34080d020341a0a,0x301a04068101a0c,0x341a0d06034180d,0x301a0d068281a0d,0x100807020100804,0x101a0d1c8100804,0x341404020101a04,0x341004020340e04,0x3c1a04068e41a04,0x34080d07834080d,0x34720d1c8101a0a,0x341a0a050345239,0x342613068341a0d,0x2010080783c1e0f,0x201a080681c1008,0x1c1a780681c0e08,0x4c1a0d050281a07,0x34100d04034260d,0x301a08068201a13,0x34240d068341a0d,0x2010080404c1a0d,0x20100d020341e08,0x3c1a0f068341e04,0x1c1008040201a0f,0x20100d040201a0d,0x201a07068341408,0x340e0d040340c0d,0x341a08068281a08,0x10180c060301a0d,0x100806020100804,0xa45229030100804,0xe80c06030180c29,0x10080405028140a,0x100804020300804,0x30180c060301804,0x60c140c06030180c,0x10080c06030180c,0x100804020180804,0x100806020100804,0x180804020100806,0x100804040100804,0x10080602010080f,0x101e04020100c04,0x281406030180c04,0x4c0c0603018140a,0x3c1e0f0784c2613,0x202008040201008,0x180e3a040201008,0x160b00e2801c0c15,0x2010130984c260e,0x201008098201008,0x4c2613098301008,0x2026130984c1c13,0x3c100804020100f,0x3c0808040200808,0x3c1e0f0783c1e0f,0x201008040201008,0x201008070201006,0x1810080401c1008,0x201008088201008,0x1cb00603820100a,0xc50]) n114_cfg n114_l7 n114_len7 rfl (by decide +kernel)
def n114_d8 : List (List Nat) := (((n114_d8_0 ++ (n114_d8_1 ++ n114_d8_2)) ++ ((n114_d8_3 ++ n114_d8_4) ++ (n114_d8_5 ++ n114_d8_6))) ++ ((n114_d8_7 ++ (n114_d8_8 ++ n114_d8_9)) ++ ((n114_d8_10 ++ n114_d8_11) ++ (n114_d8_12 ++ n114_d8_13))))
theorem n114_l8 : LevelN true n114_T 8 n114_d8 := (LevelN_append (LevelN_append (LevelN_append n114_l8_0 (LevelN_append n114_l8_1 n114_l8_2)) (LevelN_append (LevelN_append n114_l8_3 n114_l8_4) (LevelN_append n114_l8_5 n114_l8_6))) (LevelN_append (LevelN_append n114_l8_7 (LevelN_append n114_l8_8 n114_l8_9)) (LevelN_append (LevelN_append n114_l8_10 n114_l8_11) (LevelN_append n114_l8_12 n114_l8_13))))
def n114_x8 := toC16 n114_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_len8 : 160 = n114_d8.length := by decide +kernel
def n114_d9_0 : List (List Nat) := [[w95,w120,w134,w140,w177,w209,w219],[w75,w95,w120,w140,w177,w209,w219],[w95,w120,w140,w168,w177,w209,w219],[w95,w120,w140,w177,w199,w209,w219],[w78,w95,w120,w140,w177,w209,w219],[w95,w120,w140,w177,w209,w212,w219],[w95,w120,w140,w177,w212,w219],[w79,w95,w120,w140,w177,w209,w219],[w79,w95,w120,w140,w177,w219],[w95,w120,w140,w177,w209,w219,w222],[w82,w95,w120,w140,w177,w209,w219],[w95,w120,w140,w170,w177,w209,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l9_0 : LevelN true n114_T 9 n114_d9_0 :=
  levelStep_fast (nl := 160) (nx := n114_x8) (hintWords 512 7 [0x381c1006038200e,0x40180c080381c0e,0x4020100804c2610,0x382010070402010,0x30180c06040200c,0x38180e0604c1813,0x40180e060781c0c,0x302e0c080302e0c,0x5c26100605c2610,0x40200c08840200c,0x48180e070441815,0x4c181f070302410,0x301c0c0f8303e0c,0x38262009880181e,0x383c1e0704c3c13,0x381c0e070401c0e,0x401c0e070401c0e,0x381c0e080381c0e,0x381c10070441c10,0x38240e07038220e,0x381c0e070381c12,0x40201008038200e,0x402010080402010,0x381c0e070402010,0x381c0e070381c0e,0x381c0e070381c0e,0x865e21070381c0e,0x381c27140a04f30,0x384e281409c1c0e,0x381c0e070381c0e,0x502010080301810,0x7428140e8502004,0x405214084c42829,0x2820140a0e42839,0x30180402030740a,0x40180e02040080e,0xe418170605c1829,0x4cc180a064c82e0c,0xa4084d148402004,0x280839020e66804,0x4d4081d148101404,0x1022390e8126c29,0x381411020547215,0xa41c04090282404,0xe8140a14cdc7239,0x4c26101c828723a,0x3c2810988501e10,0x742810040502010,0x402814280742814,0x3c74101d0402850,0x4c10080984c2e13,0x4c1c08080201c13,0x4e02e130b84ca010,0x20700f9c84c2e13,0x4d4101d0783c7008,0x3e760f9d03c3a08,0x40103a07cf01e50,0x20740828020a010,0x1402a0808940101d,0x48100e1d0441015,0x1427c5007020253d,0x401c070a074283a,0x74401003cfc201d,0x1c3a290e81e800e,0x1c201003874521d,0x440e15038540e11,0x602407090601c07,0xa4201008040200e,0x403a140801c9e29,0x1c20142a01c2810,0xa49e3a080602014,0x1c0e200801c2029,0x6021410b81c2e10,0x7452290e81e8410,0xa49e07278a40e07,0x1c0e070381c524f,0xe80e18038600e18,0xe47206080402010,0x402254080502006,0x50c2214088400c11,0x1e02078080442211,0x5c2017030e47206,0x540c100305c2210,0x1a8815070542011,0x5142a10080380c10,0x1850100b840f017,0x540c7c030e40c39,0x183a06a30182a06,0xe40d47030540c15,0x182a06a40447206,0x540c1d0ad242215,0x1e0f078a50542a06,0x18f011080400c78,0x382a15031e02215,0x401c06090542406,0x502014080402010,0x50c28140a0402810,0x5c20171d040f010,0x52c2e100b8402e10,0x429a17a60402a10,0x540f94f3e5382017,0x1e0f03aa88542a7c,0x1e075530a856a43a,0x442a780a9e07478,0x1c20110881c2a11,0x5502211038382211,0x1c22070e8442207,0x440e1d038440f55,0x480e12088440e11,0x402010080401c11,0x1ca0500393c2014,0x4686110a0442207,0x13c74103c04022b2,0x1ca050038402e10,0x1c2e11080442207,0x9c2017085582e11,0x44220703940a007,0x1e09e1103b082357,0x1eb0070881c744f,0x1400e50038440f59,0x442207ad0442207,0x4420110a50c283a,0x57022c208d6c2217,0x407411af046ba11,0x502014080402010,0x4074100a0402810,0x402e100b8402e3a,0x402e10af85c2017,0x58c7562615858560,0x387565b20e874c2,0x58140a080382010,0x1e0f0100c0407410,0x282410090e8f010,0x38240e090482412,0x401c1007040140a,0x482e1208038200e,0x482412090281566,0x4814120559c240e,0x581416b40482012,0x28140a0b0282c0a,0x28240a1d028140a,0x1e030780c0e81412,0x287412090281412,0x28243a090481412,0x28240a08848240a,0x482412050542412,0x381c0e070382412,0x5a41c0e070381c0e,0x381c0e0e8381c0e,0x441c1d070381d6a,0x38220e070382a0e,0x401c0e070381c0e,0xe8203a080e8203a,0x38743a080e8f010,0x38241009048240e,0x381c0e070381c0e,0x381c0e070381c0e,0x38c1c0e07048256b,0x5b8f07871db5c76c,0x1e0f16f07048240e,0x481c0e090481d70,0x401c0c060381c12,0x400810080400804,0x4c2629080402004,0x402039080e42029,0x741c0c07028140e,0x40200c080301c04,0x381971098401813,0x28181e07030720c,0x10520e07010200c,0x280839020e40813,0x40081d098101404,0x10223908012e413,0x381411020547210,0xa41c04090282404,0x4c14131484c7213,0x1c828720e]) n114_cfg n114_l8 n114_len8 rfl (by decide +kernel)
def n114_d9_1 : List (List Nat) := [[w41,w95,w120,w140,w177,w209,w219],[w95,w107,w120,w140,w177,w209,w219],[w95,w120,w140,w177,w203,w209,w219],[w16,w95,w120,w140,w177,w209,w219],[w63,w95,w120,w140,w177,w209,w219],[w95,w111,w120,w140,w177,w209,w219],[w95,w120,w140,w177,w209,w214,w219],[w4,w95,w120,w140,w177,w209,w219],[w65,w95,w120,w140,w177,w209,w219],[w95,w113,w120,w140,w177,w209,w219],[w95,w113,w140,w177,w209,w219],[w95,w120,w140,w177,w209,w219,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l9_1 : LevelN true n114_T 9 n114_d9_1 :=
  levelStep_fast (nl := 160) (nx := n114_x8) (hintWords 512 7 [0x381c040b8381c04,0x401c04070381810,0xa41c04b98a41c04,0x3808151c844081d,0x10240a070102239,0x38180c070381412,0x402e290f8100810,0x5c2e390b8e42029,0x101c0c07028140e,0x5d018290e838180e,0x30720c070301c0e,0xa41c0c050301c0e,0x1072041c8105204,0xe4722902028080a,0xe41c0e050285227,0x4c2e130701c720a,0x382613070380e10,0x4c2607278a45210,0x5c0e100b85c0e07,0x381c13070381c0e,0x4c1c070e84c1c07,0x4c220708038261d,0x380e11098380e15,0x381c130901c2413,0x4c3a0e0984c5213,0x4c1c1303838260e,0x1c1c130704c1c0e,0x1c9e290381c2613,0x1c260714838520e,0x380e130384c0e13,0x40180c080381c07,0x20200f060301e0e,0x202008080402008,0x402010280402010,0x301c10080382050,0x38260cba030200c,0x40181006038101d,0x781c0c07030a010,0x20100f080301c0c,0x40101004074180c,0x3c180f0603eea0c,0x1401c0e040301e0c,0x203c0807020a008,0x202a50080202250,0x482012040381c11,0x201c500f1401c08,0x401c0e0405c1c0e,0x5d81e0e040381c13,0x401c080e83c1c08,0x1401c080a9402208,0x481012070381011,0x5c2613070381c0e,0x20200f0805c1e0e,0x14020170b9404008,0x4c1e0e070381c17,0x201c13098381d71,0x3826500e838260e,0x38260e098381c13,0x3c500f07820100f,0x20a00e078381e50,0x140100e040381050,0x40201006038a00e,0x40200c08040200c,0x30200c0e830200c,0x1c220c07038261d,0x381811038401815,0x381c0e090302410,0x40180c08038180c,0x4020070384c2607,0x382010070400e10,0x301c1306030180c,0x3818070e8382610,0x40180e060781c0c,0x13c18070604c1807,0x4c0e0c0f0301c0c,0x1c26070981c2607,0x5c2211038380e1e,0x381c0e0881c2011,0x13c2017080382e0e,0x5c220703940a007,0x381c0e070440e11,0xa02211038382211,0x1c2207140442207,0x440e28038440e28,0x480e12088440e11,0x1c1c0e070381c11,0x44220e0881ca050,0x381c0e070440e11,0x1c0e502801c1c0e,0x381c0e0701c2211,0x1ca0070381c0e07,0x301c11038440e50,0x400c0c060181c0c,0x182006088402613,0x30200c080402011,0x382010070402010,0x4c181306030180c,0x301c0608838220c,0x303c0e088441811,0x30260c03040180e,0x303a0c060181806,0x300d77060401810,0x4c2606098441806,0x5e0261006040181d,0x381c0609878260e,0x380c1e088780c11,0x38181208048180e,0x381c060b8381c06,0x181c06088442210,0x380c27030380c27,0x184e0e070184e0e,0x18240e07018200e,0x381c0e070381c12,0x402e10030e47206,0x5c22060a8182217,0xe47206070381c0e,0x44220e070381c06,0x381c11070441c06,0x187206070381c0e,0xe40c06030180c39,0x382206030447206,0x182206088381c0e,0x44220c08044220c,0x30220c080441810,0x44181d060441979,0x1c3a1308832f413,0x482211088302211,0x5f01c1108848197b,0x401c1006030200e,0x1c261303840180c,0x382207088402207,0x30180c060382010,0x3022070604c1813,0x303c0e088382211,0x30260c03840180e,0x78180e060441807,0x4c0e130384c0e0c,0x440e1e0881c2607,0x401c17070381c11,0x383c0e070381c0e,0x5c2017080381c1e,0x5c2e100b8402e10,0x482e120705c2e10,0x381c12090481c0e,0x383a0e0703afa0e,0x741c0e075f81c0e,0x3afe1507038220e,0x381d80088381c0e,0x381c1e070381c0e,0x383c0e070383c0e,0x781c0e070781c0e,0x481c120f0381c0e,0xfb020e070382412,0x9c502813e0c7d82,0x9c1c0e09610240e,0x3824120709c5028,0x381c0e090a0240e,0xf82f320b8382e17,0x534f017a085e7017,0x4acc120757eac17,0x387c0ec283ad60e,0x3b10780761c1d86,0x62c7d2ec083b1589,0x3b1a783c0fb183e,0x1e3218f0704b1c12,0x381c120903b2278,0x301d930704b2412,0x40200c060401c0c,0x402010080402613,0x48240a050482010,0x38241206048180e,0x4c181306030180c,0x38240c070301c0c,0x381812060481412,0x5818130605a5c12,0x30140c050302c0c,0x30240c090301c0c,0x4c24131004c400e,0x30240c0704c260a,0x48140a090382612,0x48240c090302212,0x9048140e]) n114_cfg n114_l8 n114_len8 rfl (by decide +kernel)
def n114_d9_2 : List (List Nat) := [[w0,w95,w120,w140,w177,w209,w219],[w69,w95,w120,w140,w177,w209,w219],[w69,w95,w140,w177,w209,w219],[w95,w120,w140,w177,w206,w209,w219],[w42,w95,w120,w140,w177,w209,w219],[w95,w120,w140,w177,w209,w216,w219],[w48,w95,w120,w140,w177,w209,w219],[w95,w120,w140,w177,w209,w219,w224],[w52,w95,w120,w140,w177,w209,w219],[w95,w120,w140,w172,w177,w209,w219],[w95,w120,w140,w177,w209,w218,w219],[w7,w95,w120,w140,w177,w209,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l9_2 : LevelN true n114_T 9 n114_d9_2 :=
  levelStep_fast (nl := 160) (nx := n114_x8) (hintWords 512 7 [0x48240a0f048240a,0x48152d070482410,0x283c0a090283c0a,0x782412050782412,0x48240a0f048240a,0x381c0e090481411,0x5c201605028200e,0x5c20170b8403010,0x38240a090282417,0x381c0e07028140e,0x48240e070381c0e,0x282c1207048240a,0x281416050581416,0xa0300e05028240a,0x48240a050484e18,0x38180e09028240a,0x30200e07030200e,0x33280c070302412,0x654260e06074180e,0x38220c0e84c1c0c,0x381c11070381815,0x401810060381c0e,0x40200c060401c0e,0x402010080402613,0x301c12090382010,0x40180e06040180e,0x301c13080301c13,0x381c10060381c10,0x33020e07038200c,0x4c181f090382412,0x301c0c0f8303e0c,0x382620098801812,0x3824120704c2413,0x3b2c0e08038200e,0x9c1d980765c1c4b,0x4cc212dc08384e0e,0x4284109c8409610,0x481d60138429c28,0x9f344bcc92c1c12,0x3824120709c5028,0x48240e138a05027,0x32280e090481c0e,0xa41e040203e5e0c,0x4d40810278a41008,0x53c72500e93c2004,0x5b0140a8a584a039,0x20101306010080c,0x38081002038180c,0x608183906140200c,0x741f9906028198b,0x74081d02074101d,0x101e04078101e1d,0x20a01d0e820080f,0xe4100a040a41039,0x4408151c8540811,0x10240a090101c0a,0x400839050e4a00e,0x10200f0e813360f,0x38181002040180e,0x103a1d078743a04,0x441e15020541e11,0x3c24040903c1c04,0x101f30060309c0e,0x3c1e070e83c0934,0x5880e39a80e40e07,0x10080cb6828144e,0x300e0c078300e0c,0x30140cc660c1839,0x4541e1d020741f9a,0x103a0fce0101f15,0x1c081d07e74080f,0x3c140f0383c720f,0x3018281c8287207,0x4ec5206020100c28,0x440c150304452c7,0x400815020402b57,0x30f00a051e33c15,0x30500c148300804,0x101c0c060181811,0x1e05010060380810,0x109a0614030140c,0x18221d036700806,0x182211020440815,0x182a06148100c04,0x1340150e8a73e11,0x6882ba1148540815,0x542a063c0281429,0x101c0a030280c11,0x44080e020481412,0x102006088134606,0x381811020401811,0x6900c11020542204,0x4422060e8182204,0x182404090182204,0x100c27060304e0e,0x1c0e502801c0c04,0x2900110381a8c06,0x1c180402032dc0a,0x300c0c03830a00c,0x184e0c050331a27,0x440811030100c04,0x100c04030463606,0x1c2207036940c07,0x18140603940140a,0x10081607030180e,0xe4f0291d4f05216,0x281412b19e07278,0x480812020402412,0xa41804020334c12,0x30720c070301c0c,0x48140cc704b0812,0x134e1207030240c,0x6a02410060480812,0xe73a04148109a29,0x28241d050107204,0xa4240e020480812,0x28240a091e07239,0x1024040e84b5212,0xe41439096a82412,0xe42404090102239,0x381c04090481415,0x38081007038083a,0x101c0c070101c0c,0x135629070102412,0x54721102074520e,0x381c0a088e41c04,0x10081607030180e,0xe474291d0e85216,0x28140e1d0e8723a,0x30520c02010180e,0x38183906038180e,0x301c0a0663c1c0e,0x10720414810520e,0x282404070280839,0xa758391c8a4241d,0xe41c0e0702b5a0a,0x13c4e201009c720a,0x6b822110393c5229,0x140a0070881c2011,0x440e11a40440e07,0xa4524fb78603081,0x382210088440e4f,0x1c0e502801c2207,0x6041901381c2211,0xa43a290881c4e20,0x140a01d038440e1d,0x13c0e111481c0e1d,0x1c2a11038a49e29,0x1c24110881c2211,0x1c221d038382212,0x1400e50038440e11,0x4c26280881c2207,0x200e0f1c8e41e28,0x1c0c150301c0e08,0x401015040400f58,0x3cf0783c1e35e07,0x4c10080984c7213,0x201c13098182607,0x1e05010098381010,0x20100f1404c5013,0x6940c0f0a8181e0f,0x3c2a080a8203a0f,0x740e39078e41fb0,0x441011040540c11,0x540c08038200e11,0x18f0070a8180e15,0x202407090201c07,0x540db1280400c0e,0x182050070182050,0x740c1503038a010,0x4422070e8182a06,0x48a00e030542a06,0x804028071402406,0x1400e061c8e40c28,0x1c0c150301c0e50,0xe40c780c060f159,0x1c0e502801c0c39,0x6040781401c0c06,0x1872061c8185020,0xe40c39030180c06,0x4632070a8182207,0x1c0c072801ca007,6]) n114_cfg n114_l8 n114_len8 rfl (by decide +kernel)
def n114_d9_3 : List (List Nat) := [[w30,w95,w120,w140,w177,w209,w219],[w95,w120,w140,w176,w177,w209,w219],[w95,w120,w140,w177,w209,w219,w225],[w1,w95,w120,w140,w177,w209,w219],[w35,w95,w120,w140,w177,w209,w219],[w95,w120,w140,w177,w208,w209,w219],[w95,w120,w140,w177,w209,w219,w226],[w3,w95,w120,w140,w177,w209,w219],[w9,w95,w120,w140,w177,w209,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l9_3 : LevelN true n114_T 9 n114_d9_3 :=
  levelStep_fast (nl := 160) (nx := n114_x8) (hintWords 512 7 [0x442208d90442208,0x441010098441010,0x6cc220f088201c13,0x1343a110784411b4,0x202211038542208,0x382212040482211,0x2a26e0f1384c2627,0x440e07040200e0f,0x1e0f0a80881c2349,0x2026131384c1f70,0x9c26110981c2608,0x1581e270989c2791,0x67c220f079581008,0x6b01e78078440e0f,0x463207088202207,0x6d422070401c1007,0x381c0e070442207,0x381c07278a4524f,0xe80e0e038401c3a,0x1cf03a3c01c0e3a,0xa41c0e090481c3a,0x381c0e0701c1c29,0x1c1c0e038380e0e,0x481c0e038381c07,0x74520e038381c12,0xa452070701c3a29,0x481c07278a40e07,0x440e120901c5212,0x1c1c07db0541c07,0x1c1c0e076dc220e,0x1c241d0901c0e07,0x380e12038381c12,0x28140f0704c260e,0x1e0a01804020300f,0x281412b2140f078,0x481012040402412,0x4c260a0983f7012,0x4c1c132804c1008,0x4c24130504c2412,0x481012046e4240e,0x20100fdd0482013,0x281e0a078281e0f,0x203a0fd68281e12,0x20a1bb078481012,0x4814120e8481050,0x28a012070202408,0x20240808940240a,0x28241205054a012,0x402412056f02412,0x2b7a1009048240a,0x4815be070482412,0x1c3a0a090283a0a,0x282a07090281c12,0x382412050440e12,0x58140a0b0383c1e,0x1e0f007038e83a07,0x48140a095940e78,0x383c070f028140e,0x482407070780e07,0xa4140709048140a,0x28140a0b0280e0a,0x1c0e070381c140a,0x1c252c090481412,0xe81c0e04048140a,0x4c1c08080381c08,0x38100e09838100e,0x3c1c08e06fc1c0f,0x202412041343a0e,0x44a00e04054a011,0x382613070381c0e,0x201018078e8740f,0xe8a0781d1e0a018,0x38260f07048240e,0x4ca013040202613,0x4c241307038260e,0x1e01e0f040201e0e,0x381fa90903ca00f,0x381c0828020a00e,0x48a012960482408,0x13c1c0e070381c50,0x1ca0500393c743a,0x1c20113c0442207,0x440e113c0440e11,0x381c0e07048240e,0x440e07281400e0e,0x1c2207070441c11,0x48240e0701c2211,0x1c0e502801c1c0e,0x440e78089e02211,0x48240e038442207,0x1e00e78038440e0e,0x1c0e070381c2207,0x442412039400e50,0x480e12088481c11,0x181c1e0f0382211,0x60753e0c0187239,0x4ab411030540c11,0x480c1009048140a,0xe47206e08482406,0x18221e070781c06,0x4850120f0440c1e,0x482412090281592,0x480c1203708240e,0x187206e18482012,0xe40c06030180c39,0x1824060e8187206,0x182a0608f100c12,0x48240a0504b6a11,0x7142412030480c1d,0x480c12050482212,0x282412050481c06,0x402412057182412,0x2b8e1009048240a,0x4815c8070482412,0x283a0a0902b920a,0x740e12057280e12,0x382412050442407,0x58140a0b0383c1e,0x1e0220703940a007,0x48140a090440e11,0x140a0070f028140e,0x440e110f0440e07,0x1c2412050282412,0x28220a03828a00a,0x1e00e0705028140a,0x140140a038440e07,0x482212090282407,0x381c061d0381c06,0x380c0e070380c10,0x1b9606070181c0e,0x7301c0e030740c0e,0x4824060e8381c06,0x381c0e070442211,0xe8743a030e47206,0xe822060a818223a,0xe4720607048240e,0x18220e070381c06,0x4b260e070382206,0x187206070381c12,0xe40c06030180c39,0x382206030447206,0x480c11088382412,0x482212]) n114_cfg n114_l8 n114_len8 rfl (by decide +kernel)
def n114_d9 : List (List Nat) := ((n114_d9_0 ++ n114_d9_1) ++ (n114_d9_2 ++ n114_d9_3))
theorem n114_l9 : LevelN true n114_T 9 n114_d9 := (LevelN_append (LevelN_append n114_l9_0 n114_l9_1) (LevelN_append n114_l9_2 n114_l9_3))
def n114_x9 := toC16 n114_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_len9 : 45 = n114_d9.length := by decide +kernel
def n114_d10_0 : List (List Nat) := [[w95,w120,w140,w177,w209,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l10_0 : LevelN true n114_T 10 n114_d10_0 :=
  levelStep_fast (nl := 45) (nx := n114_x9) (hintWords 512 7 [0x525e14970525a14,0x4c829310a4c0284d,0x526c149acd02933,0x4ee744d9cce09b37,0x50a83409fcfa7b3c,0x5209b47a35168943,0x136964da5136924d,0x546a14fa75349b4c,0x562af56aad52a752,0x159]) n114_cfg n114_l9 n114_len9 rfl (by decide +kernel)
def n114_d10 : List (List Nat) := n114_d10_0
theorem n114_l10 : LevelN true n114_T 10 n114_d10 := n114_l10_0
def n114_x10 := toC16 n114_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_len10 : 1 = n114_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_L : LowN true n114_R n114_T 11 :=
  lowSearch n114_B n114_l10 (by decide +kernel)


def raw : Nat := 17913622259874264325
def wit : Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [11]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [15, 13]⟩, ⟨.or, [17, 16]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n114_T) (V := 13) (p0 := 0) (p1 := 4) (p2 := 20) (p3 := 21)
    (by decide +kernel) (by decide +kernel) n114_B n114_L h hlt

end PEqualNP.Outside.V_meta_127789__k13

theorem PEqualNP.Outside.V_meta_127789__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17913622259874264325 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17913622259874264325 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127789__k13.upper, PEqualNP.Outside.V_meta_127789__k13.lower⟩
