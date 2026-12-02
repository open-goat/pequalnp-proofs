import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127836__k13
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


def w0 : Nat := 0xaaaaaaaa

def w1 : Nat := 0xcccccccc

def w2 : Nat := 0xff00ff00

def w3 : Nat := 0xfff0f0f0

def w4 : Nat := 0xfffcfcfc

def w5 : Nat := 0xfffff0f0

def w6 : Nat := 0xaaaa0000aaaa

def w7 : Nat := 0xcccc0000cccc

def w8 : Nat := 0xff000000ff00

def w9 : Nat := 0xffff00000000

def w10 : Nat := 0xa0a0a000a0a0a

def w11 : Nat := 0xc0c0c000c0c0c

def w12 : Nat := 0xf0f0f00000000

def w13 : Nat := 0x2a0a2a222a2a2a

def w14 : Nat := 0x88008800880088

def w15 : Nat := 0xaa00aa00aa00aa

def w16 : Nat := 0xaa00aaaaaaa0aa

def w17 : Nat := 0xaa00aaaaaaaaaa

def w18 : Nat := 0xaa0aaaaaaaaaaa

def w19 : Nat := 0xcc00cc00cc00cc

def w20 : Nat := 0xcc00ccccccc0cc

def w21 : Nat := 0xf000f000f000f0

def w22 : Nat := 0xfa00fa00fa00fa

def w23 : Nat := 0xfc00fc00fc00fc

def w24 : Nat := 0x808080808080808

def w25 : Nat := 0xa0a0a0a0a0a0a0a

def w26 : Nat := 0xaaa0aaa0aaa0aaa

def w27 : Nat := 0xc0c0c0c0c0c0c0c

def w28 : Nat := 0xccc0ccc0ccc0ccc

def w29 : Nat := 0xf000f000f000f00

def w30 : Nat := 0xf00ff000f00ff00

def w31 : Nat := 0xf0f00000f0f0000

def w32 : Nat := 0xf0f0c0c0f0f0c0c

def w33 : Nat := 0xf0f0f0f00000000

def w34 : Nat := 0xf0f0f0f0f0f0000

def w35 : Nat := 0x2200220022002200

def w36 : Nat := 0x2220202022202020

def w37 : Nat := 0x2222222222222222

def w38 : Nat := 0x22222222aaaaaaaa

def w39 : Nat := 0x22222a2a22222a2a

def w40 : Nat := 0x222a222a222a222a

def w41 : Nat := 0x222a2a2a000a0a0a

def w42 : Nat := 0x222a2a2a222a2a2a

def w43 : Nat := 0x22aa22aa22aa22aa

def w44 : Nat := 0x22aa22aaaaaaa2aa

def w45 : Nat := 0x2a2a2a2a2a2a2a2a

def w46 : Nat := 0x3030303030303030

def w47 : Nat := 0x30f030f030f030f0

def w48 : Nat := 0x3232323232323232

def w49 : Nat := 0x3300330000000300

def w50 : Nat := 0x3300330033003300

def w51 : Nat := 0x33003300ff00ff00

def w52 : Nat := 0x33003f0000000f00

def w53 : Nat := 0x3330303033303030

def w54 : Nat := 0x33303030fff0f0f0

def w55 : Nat := 0x3333303000000000

def w56 : Nat := 0x3333303033333030

def w57 : Nat := 0x33333030fffff0f0

def w58 : Nat := 0x3333333300000000

def w59 : Nat := 0x3333333330303030

def w60 : Nat := 0x3333333333303030

def w61 : Nat := 0x3333333333330000

def w62 : Nat := 0x33f030f0fff0f0f0

def w63 : Nat := 0x4444444444444444

def w64 : Nat := 0x44cc44cc44cc44cc

def w65 : Nat := 0x4c4c4c4c4c4c4c4c

def w66 : Nat := 0x5050505050505050

def w67 : Nat := 0x50f050f050f050f0

def w68 : Nat := 0x5500550055005500

def w69 : Nat := 0x5550555055505550

def w70 : Nat := 0x7070707070707070

def w71 : Nat := 0x7700770000000700

def w72 : Nat := 0x7700770077007700

def w73 : Nat := 0x7770707077707070

def w74 : Nat := 0x8080808080808080

def w75 : Nat := 0x8800880088008800

def w76 : Nat := 0x88008800aa00aa00

def w77 : Nat := 0x88808080aaa0a0a0

def w78 : Nat := 0x8888888888888888

def w79 : Nat := 0x88888888aaaaaaaa

def w80 : Nat := 0x888a8a8a000a0a0a

def w81 : Nat := 0x888a8a8a888a8a8a

def w82 : Nat := 0x88aa88aa88aa88aa

def w83 : Nat := 0x88aa88aaaaaaa8aa

def w84 : Nat := 0xa0a0a0a0a0a0a0a0

def w85 : Nat := 0xa0a0a0a0aaaaaaaa

def w86 : Nat := 0xa0aaa0aaa0aaa0aa

def w87 : Nat := 0xa0f0a0f0a0f0a0f0

def w88 : Nat := 0xa2a2a2a2a2a2a2a2

def w89 : Nat := 0xa8a8a8a8a8a8a8a8

def w90 : Nat := 0xaa00aa0000000000

def w91 : Nat := 0xaa00aa0000000a00

def w92 : Nat := 0xaa00aa00aa00aa00

def w93 : Nat := 0xaa20aa2022202a20

def w94 : Nat := 0xaa22aa2222222a22

def w95 : Nat := 0xaa22aa22aa22aa22

def w96 : Nat := 0xaa88aa8888888a88

def w97 : Nat := 0xaaa0a0a0aaa0a0a0

def w98 : Nat := 0xaaa0aaa0aaa0aaa0

def w99 : Nat := 0xaaaaaaaa00000000

def w100 : Nat := 0xaaaaaaaaaaaaaaaa

def w101 : Nat := 0xb0b0b0b0b0b0b0b0

def w102 : Nat := 0xbbbababa33303030

def w103 : Nat := 0xc0c0c0c0c0c0c0c0

def w104 : Nat := 0xc0ccc0ccc0ccc0cc

def w105 : Nat := 0xc4c4c4c4c4c4c4c4

def w106 : Nat := 0xcc00c000ff00f000

def w107 : Nat := 0xcc00cc0000000800

def w108 : Nat := 0xcc00cc0000000c00

def w109 : Nat := 0xcc00cc0000000f00

def w110 : Nat := 0xcc00cc00cc00cc00

def w111 : Nat := 0xcc00cc00ee00ee00

def w112 : Nat := 0xcc00cc00ff00ff00

def w113 : Nat := 0xcc00cf0000000f00

def w114 : Nat := 0xcc44cc44cc44cc44

def w115 : Nat := 0xccc0c0c0ccc0c0c0

def w116 : Nat := 0xccc0c0c0cccccccc

def w117 : Nat := 0xccc0c0c0fff0f0f0

def w118 : Nat := 0xccc0ccc0ccc0ccc0

def w119 : Nat := 0xccc4c4c4ccc4c4c4

def w120 : Nat := 0xccccc0c0ccccc0c0

def w121 : Nat := 0xccccc0c0fffff0f0

def w122 : Nat := 0xcccccccc00000000

def w123 : Nat := 0xcccccccc00000c0c

def w124 : Nat := 0xcccccccc000c0c0c

def w125 : Nat := 0xcccccccc00cc00cc

def w126 : Nat := 0xccccccccccc0c0c0

def w127 : Nat := 0xcccccccccccccccc

def w128 : Nat := 0xcccccccceeeeeeee

def w129 : Nat := 0xccccccccffccffcc

def w130 : Nat := 0xccccccccfffcfcfc

def w131 : Nat := 0xccccccccfffffcfc

def w132 : Nat := 0xcccccfcf00000000

def w133 : Nat := 0xcccecececccecece

def w134 : Nat := 0xcccfcfcf00000000

def w135 : Nat := 0xcccfcfcfcccccccc

def w136 : Nat := 0xccf0c0f0fff0f0f0

def w137 : Nat := 0xcececececececece

def w138 : Nat := 0xcf00cf00cf00cf00

def w139 : Nat := 0xdcdcdcdcdcdcdcdc

def w140 : Nat := 0xdd00dd0000000d00

def w141 : Nat := 0xdd00dd0055005500

def w142 : Nat := 0xdd00dd00dd00dd00

def w143 : Nat := 0xddd0d0d055505050

def w144 : Nat := 0xddd0d0d0ddd0d0d0

def w145 : Nat := 0xe0e0e0e0e0e0e0e0

def w146 : Nat := 0xeaeaeaeaeaeaeaea

def w147 : Nat := 0xeeaaeeaaeeaaeeaa

def w148 : Nat := 0xeecceecceecceecc

def w149 : Nat := 0xeeeaeaeaeeeaeaea

def w150 : Nat := 0xeeeeeeeeeeeeeeee

def w151 : Nat := 0xf000f000f000f000

def w152 : Nat := 0xf0f00000f0f00000

def w153 : Nat := 0xf0f0f0f0f0f0f0f0

def w154 : Nat := 0xf0f0f0f0fafafafa

def w155 : Nat := 0xf0f0f0f0fcfcfcfc

def w156 : Nat := 0xf0f0fcfcf0f0fcfc

def w157 : Nat := 0xf0f0fffff0f0f0f0

def w158 : Nat := 0xf0fcf0fcf0fcf0fc

def w159 : Nat := 0xf2f2f2f2f2f2f2f2

def w160 : Nat := 0xf2f2fafaf2f2fafa

def w161 : Nat := 0xf3f3f3f3f0f0f0f0

def w162 : Nat := 0xf5f0f5f0f5f0f5f0

def w163 : Nat := 0xf8f8f8f8f8f8f8f8

def w164 : Nat := 0xfa00fa00fa00fa00

def w165 : Nat := 0xfaaafaaafaaafaaa

def w166 : Nat := 0xfafafafafafafafa

def w167 : Nat := 0xfcf0fcf0fcf0fcf0

def w168 : Nat := 0xfcfcfcfcf0f0f0f0

def w169 : Nat := 0xfcfcfcfcfcfcfcfc

def w170 : Nat := 0xff000000ff000000

def w171 : Nat := 0xff00f00000000000

def w172 : Nat := 0xff00ff0000000000

def w173 : Nat := 0xff00ff0000000a00

def w174 : Nat := 0xff00ff0000000f00

def w175 : Nat := 0xff00ff0033003300

def w176 : Nat := 0xff00ff0055005500

def w177 : Nat := 0xff00ff00ff00ff00

def w178 : Nat := 0xff30f03033303030

def w179 : Nat := 0xff30ff3033303f30

def w180 : Nat := 0xffaaffaaffaaffaa

def w181 : Nat := 0xffc0f0c0ccc0c0c0

def w182 : Nat := 0xffc0ffc0ccc0cfc0

def w183 : Nat := 0xffccffcccccccfcc

def w184 : Nat := 0xfff0f0f000000000

def w185 : Nat := 0xfff0f0f0fff0f0f0

def w186 : Nat := 0xfff0fff0fff0fff0

def w187 : Nat := 0xfff3f3f300000000

def w188 : Nat := 0xfff5f5f500000000

def w189 : Nat := 0xfffcfcfc00000000

def w190 : Nat := 0xfffcfcfcfffcfcfc

def w191 : Nat := 0xffff0000ffff0000

def w192 : Nat := 0xffffccccffffcccc

def w193 : Nat := 0xfffff0f000000000

def w194 : Nat := 0xfffff0f0fffff0f0

def w195 : Nat := 0xffffffff00000000

def w196 : Nat := 0xffffffff000a0a0a

def w197 : Nat := 0xffffffff000c0c0c

def w198 : Nat := 0xffffffffcccccccc

def w199 : Nat := 0xfffffffff0f0f0f0

def w200 : Nat := 0xfffffffffff0f0f0

def w201 : Nat := 0xffffffffffff0000

def n8_T : Nat := 0x2e2e2e2e2e2e2e2e
def n8_R : List Nat := [0,1,2]
def n8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := []
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by simp [n8_Z]
def n8_C : List (Nat × List (Nat × Nat × Nat)) := []
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [2,4,8,32]
def n8_QM : List Nat := [1,16,64,0x80]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 0 0 15 4 4 16 0x1111 0xffff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_d2_0 : List (List Nat) := [[w100,w127,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l2_0 : LevelN true n8_T 2 n8_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n8_cfg (LevelN_nil true n8_T 1) rfl rfl (by decide +kernel)
def n8_d2 : List (List Nat) := n8_d2_0
theorem n8_l2 : LevelN true n8_T 2 n8_d2 := n8_l2_0
def n8_x2 := toC16 n8_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len2 : 1 = n8_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 3 :=
  lowSearch n8_B n8_l2 (by decide +kernel)

def n9_T : Nat := 0x2eee2eee2eee2eee
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s0 : SliceProp true n9_R n9_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n9_B n8_B n8_L (by decide +kernel)
def n9_Z : List SliceD := [(0xf0f0,3,[0,1,3],false)]
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by
  simp only [n9_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n9_s0
def n9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000]
def n9_QM : List Nat := [1,16,0x100,0x1000,0x4000,0x8000]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_d3_0 : List (List Nat) := [[w100,w127,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3_0 : LevelN true n9_T 3 n9_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n9_cfg (LevelN_nil true n9_T 2) rfl rfl (by decide +kernel)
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
def n13_d3_0 : List (List Nat) := [[w100,w127,w153,w177]]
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

def n16_T : Nat := 0x8282828282828282
def n16_R : List Nat := [0,1,2]
def n16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := []
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by simp [n16_Z]
def n16_C : List (Nat × List (Nat × Nat × Nat)) := []
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[[],[1]],[1,7],[0,2,3,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [2,0x80]
def n16_QM : List Nat := [1,4,8,16,32,64]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 0 0 63 2 6 64 65 0xfff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_d1_0 : List (List Nat) := [[w25,w78]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l1_0 : LevelN true n16_T 1 n16_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n16_cfg (LevelN_nil true n16_T 0) rfl rfl (by decide +kernel)
def n16_d1 : List (List Nat) := n16_d1_0
theorem n16_l1 : LevelN true n16_T 1 n16_d1 := n16_l1_0
def n16_x1 := toC16 n16_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len1 : 1 = n16_d1.length := by decide +kernel
def n16_d2_0 : List (List Nat) := [[w78,w100,w153],[w25,w100,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l2_0 : LevelN true n16_T 2 n16_d2_0 :=
  levelStep_fast (nl := 1) (nx := n16_x1) (hintWords 2 64 [0]) n16_cfg n16_l1 n16_len1 rfl (by decide +kernel)
def n16_d2 : List (List Nat) := n16_d2_0
theorem n16_l2 : LevelN true n16_T 2 n16_d2 := n16_l2_0
def n16_x2 := toC16 n16_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len2 : 2 = n16_d2.length := by decide +kernel
def n16_d3_0 : List (List Nat) := [[w100,w127,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3_0 : LevelN true n16_T 3 n16_d3_0 :=
  levelStep_fast (nl := 2) (nx := n16_x2) (hintWords 4 32 [0x6c]) n16_cfg n16_l2 n16_len2 rfl (by decide +kernel)
def n16_d3 : List (List Nat) := n16_d3_0
theorem n16_l3 : LevelN true n16_T 3 n16_d3 := n16_l3_0
def n16_x3 := toC16 n16_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len3 : 1 = n16_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 4 :=
  lowSearch n16_B n16_l3 (by decide +kernel)

def n18_T : Nat := 0x2828282828282828
def n18_R : List Nat := [0,1,2]
def n18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
def n18_Z : List SliceD := []
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by simp [n18_Z]
def n18_C : List (Nat × List (Nat × Nat × Nat)) := []
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [8,32]
def n18_QM : List Nat := [1,2,4,16,64,0x80]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 0 0 63 2 6 64 65 0xfff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_d1_0 : List (List Nat) := [[w78,w84],[w25,w37]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l1_0 : LevelN true n18_T 1 n18_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n18_cfg (LevelN_nil true n18_T 0) rfl rfl (by decide +kernel)
def n18_d1 : List (List Nat) := n18_d1_0
theorem n18_l1 : LevelN true n18_T 1 n18_d1 := n18_l1_0
def n18_x1 := toC16 n18_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len1 : 2 = n18_d1.length := by decide +kernel
def n18_d2_0 : List (List Nat) := [[w78,w100,w153],[w25,w100,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l2_0 : LevelN true n18_T 2 n18_d2_0 :=
  levelStep_fast (nl := 2) (nx := n18_x1) (hintWords 2 64 [2]) n18_cfg n18_l1 n18_len1 rfl (by decide +kernel)
def n18_d2 : List (List Nat) := n18_d2_0
theorem n18_l2 : LevelN true n18_T 2 n18_d2 := n18_l2_0
def n18_x2 := toC16 n18_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len2 : 2 = n18_d2.length := by decide +kernel
def n18_d3_0 : List (List Nat) := [[w100,w127,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l3_0 : LevelN true n18_T 3 n18_d3_0 :=
  levelStep_fast (nl := 2) (nx := n18_x2) (hintWords 4 32 [0x6c]) n18_cfg n18_l2 n18_len2 rfl (by decide +kernel)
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

def n19_T : Nat := 0x28aa28aa28aa28aa
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,9,13),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s0 : SliceProp true n19_R n19_T (0xaaaa,4,[3,1,2],true) :=
  mkSlice (w := 1) n19_B n16_B n16_L (by decide +kernel)
def n19_Z : List SliceD := [(0xaaaa,4,[3,1,2],true)]
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n19_s0
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(2,0,2)])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[],[1,3,5,7,11,13],[0,2,4,6,8,9,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,8,32,0x80,0x800,0x2000]
def n19_QM : List Nat := [1,4,16,64,0x100,0x200,0x400,0x1000,0x4000,0x8000]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 5 5 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_d4_0 : List (List Nat) := [[w100,w127,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l4_0 : LevelN true n19_T 4 n19_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n19_cfg (LevelN_nil true n19_T 3) rfl rfl (by decide +kernel)
def n19_d4 : List (List Nat) := n19_d4_0
theorem n19_l4 : LevelN true n19_T 4 n19_d4 := n19_l4_0
def n19_x4 := toC16 n19_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len4 : 1 = n19_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 5 :=
  lowSearch n19_B n19_l4 (by decide +kernel)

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
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 0 0 15 4 4 16 0x1111 0xffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_d1_0 : List (List Nat) := [[w100,w103]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l1_0 : LevelN true n20_T 1 n20_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n20_cfg (LevelN_nil true n20_T 0) rfl rfl (by decide +kernel)
def n20_d1 : List (List Nat) := n20_d1_0
theorem n20_l1 : LevelN true n20_T 1 n20_d1 := n20_l1_0
def n20_x1 := toC16 n20_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len1 : 1 = n20_d1.length := by decide +kernel
def n20_d2_0 : List (List Nat) := [[w100,w103,w127],[w100,w103],[w27,w100,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l2_0 : LevelN true n20_T 2 n20_d2_0 :=
  levelStep_fast (nl := 1) (nx := n20_x1) (hintWords 2 64 [0]) n20_cfg n20_l1 n20_len1 rfl (by decide +kernel)
def n20_d2 : List (List Nat) := n20_d2_0
theorem n20_l2 : LevelN true n20_T 2 n20_d2 := n20_l2_0
def n20_x2 := toC16 n20_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len2 : 3 = n20_d2.length := by decide +kernel
def n20_d3_0 : List (List Nat) := [[w100,w127,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l3_0 : LevelN true n20_T 3 n20_d3_0 :=
  levelStep_fast (nl := 3) (nx := n20_x2) (hintWords 8 21 [0x5458]) n20_cfg n20_l2 n20_len2 rfl (by decide +kernel)
def n20_d3 : List (List Nat) := n20_d3_0
theorem n20_l3 : LevelN true n20_T 3 n20_d3 := n20_l3_0
def n20_x3 := toC16 n20_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len3 : 1 = n20_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 4 :=
  lowSearch n20_B n20_l3 (by decide +kernel)

def n21_T : Nat := 0x6e6e6e6e6e6e6e6e
def n21_R : List Nat := [0,1,2]
def n21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
def n21_Z : List SliceD := []
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by simp [n21_Z]
def n21_C : List (Nat × List (Nat × Nat × Nat)) := []
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [2,4,8,32,64]
def n21_QM : List Nat := [1,16,0x80]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 0 0 7 5 3 8 0x1249 0x7fff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_d1_0 : List (List Nat) := [[w88,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l1_0 : LevelN true n21_T 1 n21_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n21_cfg (LevelN_nil true n21_T 0) rfl rfl (by decide +kernel)
def n21_d1 : List (List Nat) := n21_d1_0
theorem n21_l1 : LevelN true n21_T 1 n21_d1 := n21_l1_0
def n21_x1 := toC16 n21_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len1 : 1 = n21_d1.length := by decide +kernel
def n21_d2_0 : List (List Nat) := [[w84,w100,w127],[w25,w100,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l2_0 : LevelN true n21_T 2 n21_d2_0 :=
  levelStep_fast (nl := 1) (nx := n21_x1) (hintWords 2 64 [1]) n21_cfg n21_l1 n21_len1 rfl (by decide +kernel)
def n21_d2 : List (List Nat) := n21_d2_0
theorem n21_l2 : LevelN true n21_T 2 n21_d2 := n21_l2_0
def n21_x2 := toC16 n21_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len2 : 2 = n21_d2.length := by decide +kernel
def n21_d3_0 : List (List Nat) := [[w100,w127,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l3_0 : LevelN true n21_T 3 n21_d3_0 :=
  levelStep_fast (nl := 2) (nx := n21_x2) (hintWords 4 32 [0xe4]) n21_cfg n21_l2 n21_len2 rfl (by decide +kernel)
def n21_d3 : List (List Nat) := n21_d3_0
theorem n21_l3 : LevelN true n21_T 3 n21_d3 := n21_l3_0
def n21_x3 := toC16 n21_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len3 : 1 = n21_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 4 :=
  lowSearch n21_B n21_l3 (by decide +kernel)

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
def n22_d2_0 : List (List Nat) := [[w100,w127,w153]]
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

def n23_T : Nat := 0x6aca6aca6aca6aca
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s0 : SliceProp true n23_R n23_T (0xaaaa,4,[2,1,3],true) :=
  mkSlice (w := 1) n23_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s1 : SliceProp true n23_R n23_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n23_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s2 : SliceProp true n23_R n23_T (0xf0f0,4,[1,0,3],false) :=
  mkSlice (w := 4) n23_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s3 : SliceProp true n23_R n23_T (0xff,3,[1,0,2],false) :=
  mkSlice (w := 0) n23_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s4 : SliceProp true n23_R n23_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n23_B n20_B n20_L (by decide +kernel)
def n23_Z : List SliceD := [(0xaaaa,4,[2,1,3],true),(0xcccc,4,[0,2,3],false),(0xf0f0,4,[1,0,3],false),(0xff,3,[1,0,2],false),(0xff00,4,[0,1,2],false)]
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n23_s0
  · exact n23_s1
  · exact n23_s2
  · exact n23_s3
  · exact n23_s4
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(1,[]),(2,[]),(0,[]),(4,[])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[],[1,3,6,7,9,11,13,14],[0,2,4,5,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [2,8,64,0x80,0x200,0x800,0x2000,0x4000]
def n23_QM : List Nat := [1,4,16,32,0x100,0x400,0x1000,0x8000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 5 5 255 8 8 256 0x101010101010101 0xffffffffffffffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_d5_0 : List (List Nat) := [[w100,w127,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_0 : LevelN true n23_T 5 n23_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x249444918492249,0x492009]) n23_cfg (LevelN_nil true n23_T 4) rfl rfl (by decide +kernel)
def n23_d5 : List (List Nat) := n23_d5_0
theorem n23_l5 : LevelN true n23_T 5 n23_d5 := n23_l5_0
def n23_x5 := toC16 n23_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len5 : 1 = n23_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 6 :=
  lowSearch n23_B n23_l5 (by decide +kernel)

def n25_T : Nat := 0x2c2c2c2c2c2c2c2c
def n25_R : List Nat := [0,1,2]
def n25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := []
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by simp [n25_Z]
def n25_C : List (Nat × List (Nat × Nat × Nat)) := []
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [4,8,32]
def n25_QM : List Nat := [1,2,16,64,0x80]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 0 0 31 3 5 32 0x421 0x7fff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_d1_0 : List (List Nat) := [[w127,w145],[w139,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l1_0 : LevelN true n25_T 1 n25_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n25_cfg (LevelN_nil true n25_T 0) rfl rfl (by decide +kernel)
def n25_d1 : List (List Nat) := n25_d1_0
theorem n25_l1 : LevelN true n25_T 1 n25_d1 := n25_l1_0
def n25_x1 := toC16 n25_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len1 : 2 = n25_d1.length := by decide +kernel
def n25_d2_0 : List (List Nat) := [[w127,w150,w153],[w37,w127,w153],[w84,w127,w153],[w66,w127,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l2_0 : LevelN true n25_T 2 n25_d2_0 :=
  levelStep_fast (nl := 2) (nx := n25_x1) (hintWords 2 64 [2]) n25_cfg n25_l1 n25_len1 rfl (by decide +kernel)
def n25_d2 : List (List Nat) := n25_d2_0
theorem n25_l2 : LevelN true n25_T 2 n25_d2 := n25_l2_0
def n25_x2 := toC16 n25_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len2 : 4 = n25_d2.length := by decide +kernel
def n25_d3_0 : List (List Nat) := [[w100,w127,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l3_0 : LevelN true n25_T 3 n25_d3_0 :=
  levelStep_fast (nl := 4) (nx := n25_x2) (hintWords 4 32 [0xe4]) n25_cfg n25_l2 n25_len2 rfl (by decide +kernel)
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

def n26_T : Nat := 0x2ce02ce02ce02ce0
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s0 : SliceProp true n26_R n26_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n26_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s1 : SliceProp true n26_R n26_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n26_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s2 : SliceProp true n26_R n26_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n26_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s3 : SliceProp true n26_R n26_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n26_B n25_B n25_L (by decide +kernel)
def n26_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,1,3],false),(0xf0f0,3,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n26_s0
  · exact n26_s1
  · exact n26_s2
  · exact n26_s3
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[]),(0,[(0,0,1)]),(1,[(0,1,2)]),(0,[(0,0,1),(0,0,2)]),(0,[(0,0,2)])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[[]],[5,6,7,10,11,13],[0,1,2,3,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [32,64,0x80,0x400,0x800,0x2000]
def n26_QM : List Nat := [1,2,4,8,16,0x100,0x200,0x1000,0x4000,0x8000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 8 8 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_d3_0 : List (List Nat) := [[w100,w103,w110,w153],[w100,w127,w138,w153],[w46,w100,w110,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l3_0 : LevelN true n26_T 3 n26_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x175]) n26_cfg (LevelN_nil true n26_T 2) rfl rfl (by decide +kernel)
def n26_d3 : List (List Nat) := n26_d3_0
theorem n26_l3 : LevelN true n26_T 3 n26_d3 := n26_l3_0
def n26_x3 := toC16 n26_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len3 : 3 = n26_d3.length := by decide +kernel
def n26_d4_0 : List (List Nat) := [[w100,w103,w127,w153,w177],[w46,w100,w127,w153,w177],[w100,w110,w127,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4_0 : LevelN true n26_T 4 n26_d4_0 :=
  levelStep_fast (nl := 3) (nx := n26_x3) (hintWords 16 16 [0x5755575a91238432,0xa81157]) n26_cfg n26_l3 n26_len3 rfl (by decide +kernel)
def n26_d4 : List (List Nat) := n26_d4_0
theorem n26_l4 : LevelN true n26_T 4 n26_d4 := n26_l4_0
def n26_x4 := toC16 n26_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len4 : 3 = n26_d4.length := by decide +kernel
def n26_d5_0 : List (List Nat) := [[w100,w127,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5_0 : LevelN true n26_T 5 n26_d5_0 :=
  levelStep_fast (nl := 3) (nx := n26_x4) (hintWords 16 16 [0x1111220032232222,0x1011111a19008]) n26_cfg n26_l4 n26_len4 rfl (by decide +kernel)
def n26_d5 : List (List Nat) := n26_d5_0
theorem n26_l5 : LevelN true n26_T 5 n26_d5 := n26_l5_0
def n26_x5 := toC16 n26_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len5 : 1 = n26_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 6 :=
  lowSearch n26_B n26_l5 (by decide +kernel)

def n27_T : Nat := 0x9990999099909990
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n27_B n16_B n16_L (by decide +kernel)
def n27_Z : List SliceD := [(0xf0f,4,[3,0,1],false)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n27_s0
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[],[4,7,8,11,12,15],[0,1,2,3,5,6,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [16,0x80,0x100,0x800,0x1000,0x8000]
def n27_QM : List Nat := [1,2,4,8,32,64,0x200,0x400,0x2000,0x4000]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_d4_0 : List (List Nat) := [[w100,w127,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4_0 : LevelN true n27_T 4 n27_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n27_cfg (LevelN_nil true n27_T 3) rfl rfl (by decide +kernel)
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

def n30_T : Nat := 0x1a1a1a1a1a1a1a1a
def n30_R : List Nat := [0,1,2]
def n30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
def n30_Z : List SliceD := []
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by simp [n30_Z]
def n30_C : List (Nat × List (Nat × Nat × Nat)) := []
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [2,8,16]
def n30_QM : List Nat := [1,4,32,64,0x80]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 0 0 31 3 5 32 0x421 0x7fff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_d1_0 : List (List Nat) := [[w100,w101],[w146,w153]]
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
def n30_d2_0 : List (List Nat) := [[w100,w150,w153],[w63,w100,w153],[w100,w103,w153],[w46,w100,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l2_0 : LevelN true n30_T 2 n30_d2_0 :=
  levelStep_fast (nl := 2) (nx := n30_x1) (hintWords 2 64 [2]) n30_cfg n30_l1 n30_len1 rfl (by decide +kernel)
def n30_d2 : List (List Nat) := n30_d2_0
theorem n30_l2 : LevelN true n30_T 2 n30_d2 := n30_l2_0
def n30_x2 := toC16 n30_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len2 : 4 = n30_d2.length := by decide +kernel
def n30_d3_0 : List (List Nat) := [[w100,w127,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l3_0 : LevelN true n30_T 3 n30_d3_0 :=
  levelStep_fast (nl := 4) (nx := n30_x2) (hintWords 4 32 [0xe4]) n30_cfg n30_l2 n30_len2 rfl (by decide +kernel)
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

def n31_T : Nat := 0x1afa1afa1afa1afa
def n31_R : List Nat := [0,1,2,3]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s0 : SliceProp true n31_R n31_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n31_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s1 : SliceProp true n31_R n31_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n31_B n8_B n8_L (by decide +kernel)
def n31_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,3,[0,2,3],false)]
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n31_s0
  · exact n31_s1
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x800,0x1000]
def n31_QM : List Nat := [1,4,0x100,0x400,0x2000,0x4000,0x8000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_d4_0 : List (List Nat) := [[w100,w127,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l4_0 : LevelN true n31_T 4 n31_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xe114]) n31_cfg (LevelN_nil true n31_T 3) rfl rfl (by decide +kernel)
def n31_d4 : List (List Nat) := n31_d4_0
theorem n31_l4 : LevelN true n31_T 4 n31_d4 := n31_l4_0
def n31_x4 := toC16 n31_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len4 : 1 = n31_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 5 :=
  lowSearch n31_B n31_l4 (by decide +kernel)

def n32_T : Nat := 0xa8aca8aca8aca8ac
def n32_R : List Nat := [0,1,2,3]
def n32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := []
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by simp [n32_Z]
def n32_C : List (Nat × List (Nat × Nat × Nat)) := []
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [4,8,32,0x80,0x800,0x2000,0x8000]
def n32_QM : List Nat := [1,2,16,64,0x100,0x200,0x400,0x1000,0x4000]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_d3_0 : List (List Nat) := [[w100,w127,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l3_0 : LevelN true n32_T 3 n32_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n32_cfg (LevelN_nil true n32_T 2) rfl rfl (by decide +kernel)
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

def n33_T : Nat := 0x1af01af01af01af0
def n33_R : List Nat := [0,1,2,3]
def n33_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0x3333,4,[2,0,3],false) :=
  mkSlice (w := 0) n33_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s1 : SliceProp true n33_R n33_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n33_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s2 : SliceProp true n33_R n33_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n33_B n30_B n30_L (by decide +kernel)
def n33_Z : List SliceD := [(0x3333,4,[2,0,3],false),(0xcccc,4,[0,2,3],false),(0xff00,4,[0,1,2],false)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n33_s0
  · exact n33_s1
  · exact n33_s2
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(1,[(1,0,1)]),(1,[(1,0,1),(0,2,3)]),(1,[(2,0,1)])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[[]],[4,5,6,7,9,11,12],[0,1,2,3,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [16,32,64,0x80,0x200,0x800,0x1000]
def n33_QM : List Nat := [1,2,4,8,0x100,0x400,0x2000,0x4000,0x8000]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_d3_0 : List (List Nat) := [[w100,w127,w153,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l3_0 : LevelN true n33_T 3 n33_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n33_cfg (LevelN_nil true n33_T 2) rfl rfl (by decide +kernel)
def n33_d3 : List (List Nat) := n33_d3_0
theorem n33_l3 : LevelN true n33_T 3 n33_d3 := n33_l3_0
def n33_x3 := toC16 n33_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len3 : 1 = n33_d3.length := by decide +kernel
def n33_d4_0 : List (List Nat) := [[w84,w100,w127,w153,w177],[w100,w127,w153,w166,w177],[w25,w100,w127,w153,w177],[w66,w100,w127,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4_0 : LevelN true n33_T 4 n33_d4_0 :=
  levelStep_fast (nl := 1) (nx := n33_x3) (hintWords 8 21 [0x2aa2314d1]) n33_cfg n33_l3 n33_len3 rfl (by decide +kernel)
def n33_d4 : List (List Nat) := n33_d4_0
theorem n33_l4 : LevelN true n33_T 4 n33_d4 := n33_l4_0
def n33_x4 := toC16 n33_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len4 : 4 = n33_d4.length := by decide +kernel
def n33_d5_0 : List (List Nat) := [[w100,w127,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l5_0 : LevelN true n33_T 5 n33_d5_0 :=
  levelStep_fast (nl := 4) (nx := n33_x4) (hintWords 16 16 [0x9876211111,0x111121]) n33_cfg n33_l4 n33_len4 rfl (by decide +kernel)
def n33_d5 : List (List Nat) := n33_d5_0
theorem n33_l5 : LevelN true n33_T 5 n33_d5 := n33_l5_0
def n33_x5 := toC16 n33_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len5 : 1 = n33_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 6 :=
  lowSearch n33_B n33_l5 (by decide +kernel)

def n34_T : Nat := 0x1af0fa101af0fa10
def n34_R : List Nat := [0,1,2,3,4]
def n34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,1,9),(4,5,21)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s0 : SliceProp true n34_R n34_T (0x55555555,5,[2,3,4,1],false) :=
  mkSlice (w := 0) n34_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s1 : SliceProp true n34_R n34_T (0x22222222,4,[3,2,4],false) :=
  mkSlice (w := 1) n34_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s2 : SliceProp true n34_R n34_T (0x33333333,6,[2,3,0,4],false) :=
  mkSlice (w := 0) n34_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s3 : SliceProp true n34_R n34_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n34_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s4 : SliceProp true n34_R n34_T (0xf0f0f0f0,5,[3,4,0,1],true) :=
  mkSlice (w := 4) n34_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s5 : SliceProp true n34_R n34_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n34_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s6 : SliceProp true n34_R n34_T (0xffff,4,[3,2,0,1],false) :=
  mkSlice (w := 0) n34_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s7 : SliceProp true n34_R n34_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n34_B n33_B n33_L (by decide +kernel)
def n34_Z : List SliceD := [(0x55555555,5,[2,3,4,1],false),(0x22222222,4,[3,2,4],false),(0x33333333,6,[2,3,0,4],false),(0xcccccccc,6,[0,2,3,4],false),(0xf0f0f0f0,5,[3,4,0,1],true),(0xff00ff00,5,[0,1,2,4],false),(0xffff,4,[3,2,0,1],false),(0xffff0000,6,[0,1,2,3],false)]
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
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(4,[]),(5,[]),(6,[]),(1,[]),(3,[]),(2,[]),(7,[]),(3,[(0,1,2)]),(2,[(0,0,1)]),(0,[(0,0,1)]),(1,[(0,1,2)]),(3,[(0,1,3)]),(2,[(0,0,3)]),(5,[(0,2,3)])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[[]],[4,9,11,12,13,14,15,20,21,22,23,25,27,28],[0,1,2,3,5,6,7,8,10,16,17,18,19,24,26,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [16,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x10000000]
def n34_QM : List Nat := [1,2,4,8,32,64,0x80,0x100,0x400,0x10000,0x20000,0x40000,0x80000,0x1000000,0x4000000,0x20000000,0x40000000,0x80000000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 16 16 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_d5_0 : List (List Nat) := [[w30,w100,w127,w152,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l5_0 : LevelN true n34_T 5 n34_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0xfcd]) n34_cfg (LevelN_nil true n34_T 4) rfl rfl (by decide +kernel)
def n34_d5 : List (List Nat) := n34_d5_0
theorem n34_l5 : LevelN true n34_T 5 n34_d5 := n34_l5_0
def n34_x5 := toC16 n34_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len5 : 1 = n34_d5.length := by decide +kernel
def n34_d6_0 : List (List Nat) := [[w100,w127,w151,w153,w177,w191],[w100,w127,w152,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l6_0 : LevelN true n34_T 6 n34_d6_0 :=
  levelStep_fast (nl := 1) (nx := n34_x5) (hintWords 32 12 [0x314c55aca028149,0x108884104210c42,0x605cc0b58110843,0x605e16082210481,0x7b04210842231a4,0x108507bc82409af,2]) n34_cfg n34_l5 n34_len5 rfl (by decide +kernel)
def n34_d6 : List (List Nat) := n34_d6_0
theorem n34_l6 : LevelN true n34_T 6 n34_d6 := n34_l6_0
def n34_x6 := toC16 n34_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len6 : 2 = n34_d6.length := by decide +kernel
def n34_d7_0 : List (List Nat) := [[w100,w127,w153,w177,w191]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l7_0 : LevelN true n34_T 7 n34_d7_0 :=
  levelStep_fast (nl := 2) (nx := n34_x6) (hintWords 32 12 [0x180a0100e5018a0,0x31842394a0280a0,0x10c504150530c65,0x681a04840a28]) n34_cfg n34_l6 n34_len6 rfl (by decide +kernel)
def n34_d7 : List (List Nat) := n34_d7_0
theorem n34_l7 : LevelN true n34_T 7 n34_d7 := n34_l7_0
def n34_x7 := toC16 n34_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len7 : 1 = n34_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 8 :=
  lowSearch n34_B n34_l7 (by decide +kernel)

def n35_T : Nat := 0x1e1e1e1e1e1e1e1e
def n35_R : List Nat := [0,1,2]
def n35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
def n35_Z : List SliceD := []
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by simp [n35_Z]
def n35_C : List (Nat × List (Nat × Nat × Nat)) := []
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [2,4,8,16]
def n35_QM : List Nat := [1,32,64,0x80]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 0 0 15 4 4 16 0x1111 0xffff n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_d1_0 : List (List Nat) := [[w150,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l1_0 : LevelN true n35_T 1 n35_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n35_cfg (LevelN_nil true n35_T 0) rfl rfl (by decide +kernel)
def n35_d1 : List (List Nat) := n35_d1_0
theorem n35_l1 : LevelN true n35_T 1 n35_d1 := n35_l1_0
def n35_x1 := toC16 n35_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len1 : 1 = n35_d1.length := by decide +kernel
def n35_d2_0 : List (List Nat) := [[w100,w150,w153],[w150,w153],[w37,w127,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l2_0 : LevelN true n35_T 2 n35_d2_0 :=
  levelStep_fast (nl := 1) (nx := n35_x1) (hintWords 2 64 [0]) n35_cfg n35_l1 n35_len1 rfl (by decide +kernel)
def n35_d2 : List (List Nat) := n35_d2_0
theorem n35_l2 : LevelN true n35_T 2 n35_d2 := n35_l2_0
def n35_x2 := toC16 n35_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len2 : 3 = n35_d2.length := by decide +kernel
def n35_d3_0 : List (List Nat) := [[w100,w127,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3_0 : LevelN true n35_T 3 n35_d3_0 :=
  levelStep_fast (nl := 3) (nx := n35_x2) (hintWords 8 21 [0x5458]) n35_cfg n35_l2 n35_len2 rfl (by decide +kernel)
def n35_d3 : List (List Nat) := n35_d3_0
theorem n35_l3 : LevelN true n35_T 3 n35_d3 := n35_l3_0
def n35_x3 := toC16 n35_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len3 : 1 = n35_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 4 :=
  lowSearch n35_B n35_l3 (by decide +kernel)

def n37_T : Nat := 0xbcbcbcbcbcbcbcbc
def n37_R : List Nat := [0,1,2]
def n37_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
def n37_Z : List SliceD := []
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by simp [n37_Z]
def n37_C : List (Nat × List (Nat × Nat × Nat)) := []
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [4,8,16,32,0x80]
def n37_QM : List Nat := [1,2,64]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 0 0 7 5 3 8 0x1249 0x7fff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_d1_0 : List (List Nat) := [[w65,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l1_0 : LevelN true n37_T 1 n37_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n37_cfg (LevelN_nil true n37_T 0) rfl rfl (by decide +kernel)
def n37_d1 : List (List Nat) := n37_d1_0
theorem n37_l1 : LevelN true n37_T 1 n37_d1 := n37_l1_0
def n37_x1 := toC16 n37_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len1 : 1 = n37_d1.length := by decide +kernel
def n37_d2_0 : List (List Nat) := [[w78,w127,w153],[w63,w127,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l2_0 : LevelN true n37_T 2 n37_d2_0 :=
  levelStep_fast (nl := 1) (nx := n37_x1) (hintWords 2 64 [1]) n37_cfg n37_l1 n37_len1 rfl (by decide +kernel)
def n37_d2 : List (List Nat) := n37_d2_0
theorem n37_l2 : LevelN true n37_T 2 n37_d2 := n37_l2_0
def n37_x2 := toC16 n37_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len2 : 2 = n37_d2.length := by decide +kernel
def n37_d3_0 : List (List Nat) := [[w100,w127,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l3_0 : LevelN true n37_T 3 n37_d3_0 :=
  levelStep_fast (nl := 2) (nx := n37_x2) (hintWords 4 32 [0xe4]) n37_cfg n37_l2 n37_len2 rfl (by decide +kernel)
def n37_d3 : List (List Nat) := n37_d3_0
theorem n37_l3 : LevelN true n37_T 3 n37_d3 := n37_l3_0
def n37_x3 := toC16 n37_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len3 : 1 = n37_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 4 :=
  lowSearch n37_B n37_l3 (by decide +kernel)

def n38_T : Nat := 0xabfcabfcabfcabfc
def n38_R : List Nat := [0,1,2,3]
def n38_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n38_B n35_B n35_L (by decide +kernel)
def n38_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n38_s0
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[],[2,3,4,5,6,7,8,9,11,13,15],[0,1,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [4,8,16,32,64,0x80,0x100,0x200,0x800,0x2000,0x8000]
def n38_QM : List Nat := [1,2,0x400,0x1000,0x4000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 4 4 31 11 5 32 0x4210842108421 0x7fffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_d4_0 : List (List Nat) := [[w100,w127,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4_0 : LevelN true n38_T 4 n38_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x3805]) n38_cfg (LevelN_nil true n38_T 3) rfl rfl (by decide +kernel)
def n38_d4 : List (List Nat) := n38_d4_0
theorem n38_l4 : LevelN true n38_T 4 n38_d4 := n38_l4_0
def n38_x4 := toC16 n38_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len4 : 1 = n38_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 5 :=
  lowSearch n38_B n38_l4 (by decide +kernel)

def n39_T : Nat := 0x2ec02ec02ec02ec
def n39_R : List Nat := [0,1,2,3]
def n39_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s0 : SliceProp true n39_R n39_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n39_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s1 : SliceProp true n39_R n39_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n39_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s2 : SliceProp true n39_R n39_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n39_B n25_B n25_L (by decide +kernel)
def n39_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false)]
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n39_s0
  · exact n39_s1
  · exact n39_s2
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[],[2,3,5,6,7,9],[0,1,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [4,8,32,64,0x80,0x200]
def n39_QM : List Nat := [1,2,16,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 3 3 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_d5_0 : List (List Nat) := [[w100,w127,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l5_0 : LevelN true n39_T 5 n39_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xaa55a9a00000100]) n39_cfg (LevelN_nil true n39_T 4) rfl rfl (by decide +kernel)
def n39_d5 : List (List Nat) := n39_d5_0
theorem n39_l5 : LevelN true n39_T 5 n39_d5 := n39_l5_0
def n39_x5 := toC16 n39_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len5 : 1 = n39_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 6 :=
  lowSearch n39_B n39_l5 (by decide +kernel)

def n41_T : Nat := 0xaaecaaecaaecaaec
def n41_R : List Nat := [0,1,2,3]
def n41_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
def n41_Z : List SliceD := []
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by simp [n41_Z]
def n41_C : List (Nat × List (Nat × Nat × Nat)) := []
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [4,8,32,64,0x80,0x200,0x800,0x2000,0x8000]
def n41_QM : List Nat := [1,2,16,0x100,0x400,0x1000,0x4000]
def n41_C16 := toC16 n41_t.cuts
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_d3_0 : List (List Nat) := [[w100,w127,w153,w177]]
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

def n42_T : Nat := 0x8aa08aa08aa08aa0
def n42_R : List Nat := [0,1,2,3]
def n42_E : List (Nat × Nat × Nat) := [(0,4,5),(1,13,15),(2,1,5),(3,1,9)]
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
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[],[5,7,9,11,15],[0,1,2,3,4,6,8,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [32,0x80,0x200,0x800,0x8000]
def n42_QM : List Nat := [1,2,4,8,16,64,0x100,0x400,0x1000,0x2000,0x4000]
def n42_C16 := toC16 n42_t.cuts
def n42_K16 := toC16 (n42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n42_PM n42_QM n42_C16 n42_K16 := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_d4_0 : List (List Nat) := [[w100,w127,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l4_0 : LevelN true n42_T 4 n42_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n42_cfg (LevelN_nil true n42_T 3) rfl rfl (by decide +kernel)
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

def n43_T : Nat := 0x8af08af08af08af0
def n43_R : List Nat := [0,1,2,3]
def n43_E : List (Nat × Nat × Nat) := [(0,8,9),(1,13,15),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s0 : SliceProp true n43_R n43_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n43_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s1 : SliceProp true n43_R n43_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n43_B n22_B n22_L (by decide +kernel)
def n43_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xcccc,3,[0,2,3],false)]
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n43_s0
  · exact n43_s1
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,1)]),(0,[(0,0,2)])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[],[4,5,6,7,9,11,15],[0,1,2,3,8,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [16,32,64,0x80,0x200,0x800,0x8000]
def n43_QM : List Nat := [1,2,4,8,0x100,0x400,0x1000,0x2000,0x4000]
def n43_C16 := toC16 n43_t.cuts
def n43_K16 := toC16 (n43_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n43_PM n43_QM n43_C16 n43_K16 := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_d4_0 : List (List Nat) := [[w100,w127,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l4_0 : LevelN true n43_T 4 n43_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x7604]) n43_cfg (LevelN_nil true n43_T 3) rfl rfl (by decide +kernel)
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

def n44_T : Nat := 0x88fa88fa88fa88fa
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
def n44_Z : List SliceD := []
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by simp [n44_Z]
def n44_C : List (Nat × List (Nat × Nat × Nat)) := []
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [2,8,16,32,64,0x80,0x800,0x8000]
def n44_QM : List Nat := [1,4,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d3_0 : List (List Nat) := [[w100,w127,w153,w177]]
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
def n46_K16 := toC16 (n46_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n46_PM n46_QM n46_C16 n46_K16 := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_d3_0 : List (List Nat) := [[w100,w127,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l3_0 : LevelN true n46_T 3 n46_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n46_cfg (LevelN_nil true n46_T 2) rfl rfl (by decide +kernel)
def n46_d3 : List (List Nat) := n46_d3_0
theorem n46_l3 : LevelN true n46_T 3 n46_d3 := n46_l3_0
def n46_x3 := toC16 n46_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len3 : 1 = n46_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 4 :=
  lowSearch n46_B n46_l3 (by decide +kernel)

def n47_T : Nat := 0x2cec2cec2cec2cec
def n47_R : List Nat := [0,1,2,3]
def n47_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s0 : SliceProp true n47_R n47_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n47_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s1 : SliceProp true n47_R n47_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n47_B n8_B n8_L (by decide +kernel)
def n47_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xf0f0,3,[0,1,3],false)]
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by
  simp only [n47_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n47_s0
  · exact n47_s1
def n47_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,2)]),(0,[(2,0,2)])]
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x2000]
def n47_QM : List Nat := [1,2,16,0x100,0x200,0x1000,0x4000,0x8000]
def n47_C16 := toC16 n47_t.cuts
def n47_K16 := toC16 (n47_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n47_PM n47_QM n47_C16 n47_K16 := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_d4_0 : List (List Nat) := [[w100,w127,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l4_0 : LevelN true n47_T 4 n47_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x5e50]) n47_cfg (LevelN_nil true n47_T 3) rfl rfl (by decide +kernel)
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

def n48_T : Nat := 0x2fe02fe02fe02fe
def n48_R : List Nat := [0,1,2,3]
def n48_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n48_B n8_B n8_L (by decide +kernel)
def n48_Z : List SliceD := [(0x3333,3,[0,2,3],false)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n48_s0
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [2,4,8,16,32,64,0x80,0x200]
def n48_QM : List Nat := [1,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n48_C16 := toC16 n48_t.cuts
def n48_K16 := toC16 (n48_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n48_PM n48_QM n48_C16 n48_K16 := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_d3_0 : List (List Nat) := [[w100,w127,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l3_0 : LevelN true n48_T 3 n48_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n48_cfg (LevelN_nil true n48_T 2) rfl rfl (by decide +kernel)
def n48_d3 : List (List Nat) := n48_d3_0
theorem n48_l3 : LevelN true n48_T 3 n48_d3 := n48_l3_0
def n48_x3 := toC16 n48_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len3 : 1 = n48_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 4 :=
  lowSearch n48_B n48_l3 (by decide +kernel)

def n50_T : Nat := 0x2cc02cc02cc02cc
def n50_R : List Nat := [0,1,2,3]
def n50_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s0 : SliceProp true n50_R n50_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n50_B n30_B n30_L (by decide +kernel)
def n50_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by
  simp only [n50_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n50_s0
def n50_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[],[2,3,6,7,9],[0,1,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [4,8,64,0x80,0x200]
def n50_QM : List Nat := [1,2,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n50_C16 := toC16 n50_t.cuts
def n50_K16 := toC16 (n50_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n50_PM n50_QM n50_C16 n50_K16 := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_d4_0 : List (List Nat) := [[w100,w127,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l4_0 : LevelN true n50_T 4 n50_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n50_cfg (LevelN_nil true n50_T 3) rfl rfl (by decide +kernel)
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
def n52_K16 := toC16 (n52_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 0 0 31 3 5 32 0x421 0x7fff n52_PM n52_QM n52_C16 n52_K16 := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_d1_0 : List (List Nat) := [[w48,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l1_0 : LevelN true n52_T 1 n52_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n52_cfg (LevelN_nil true n52_T 0) rfl rfl (by decide +kernel)
def n52_d1 : List (List Nat) := n52_d1_0
theorem n52_l1 : LevelN true n52_T 1 n52_d1 := n52_l1_0
def n52_x1 := toC16 n52_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len1 : 1 = n52_d1.length := by decide +kernel
def n52_d2_0 : List (List Nat) := [[w100,w127,w166],[w46,w100,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l2_0 : LevelN true n52_T 2 n52_d2_0 :=
  levelStep_fast (nl := 1) (nx := n52_x1) (hintWords 2 64 [0]) n52_cfg n52_l1 n52_len1 rfl (by decide +kernel)
def n52_d2 : List (List Nat) := n52_d2_0
theorem n52_l2 : LevelN true n52_T 2 n52_d2 := n52_l2_0
def n52_x2 := toC16 n52_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len2 : 2 = n52_d2.length := by decide +kernel
def n52_d3_0 : List (List Nat) := [[w100,w127,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l3_0 : LevelN true n52_T 3 n52_d3_0 :=
  levelStep_fast (nl := 2) (nx := n52_x2) (hintWords 4 32 [0x6c]) n52_cfg n52_l2 n52_len2 rfl (by decide +kernel)
def n52_d3 : List (List Nat) := n52_d3_0
theorem n52_l3 : LevelN true n52_T 3 n52_d3 := n52_l3_0
def n52_x3 := toC16 n52_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len3 : 1 = n52_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_L : LowN true n52_R n52_T 4 :=
  lowSearch n52_B n52_l3 (by decide +kernel)

def n53_T : Nat := 0x2ee62ee62ee62ee6
def n53_R : List Nat := [0,1,2,3]
def n53_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s0 : SliceProp true n53_R n53_T (0xaaaa,4,[1,2,3],true) :=
  mkSlice (w := 1) n53_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s1 : SliceProp true n53_R n53_T (0xcccc,4,[2,3,0],true) :=
  mkSlice (w := 2) n53_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s2 : SliceProp true n53_R n53_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n53_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s3 : SliceProp true n53_R n53_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n53_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s4 : SliceProp true n53_R n53_T (0xff,4,[2,0,1],false) :=
  mkSlice (w := 0) n53_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s5 : SliceProp true n53_R n53_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n53_B n8_B n8_L (by decide +kernel)
def n53_Z : List SliceD := [(0xaaaa,4,[1,2,3],true),(0xcccc,4,[2,3,0],true),(0xf0f,4,[3,0,1],false),(0xf0f0,3,[0,1,3],false),(0xff,4,[2,0,1],false),(0xff00,3,[0,1,2],false)]
theorem n53_Z_ok : ∀ s ∈ n53_Z, SliceProp true n53_R n53_T s := by
  simp only [n53_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n53_s0
  · exact n53_s1
  · exact n53_s2
  · exact n53_s3
  · exact n53_s4
  · exact n53_s5
def n53_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(3,[]),(5,[]),(2,[]),(4,[]),(0,[]),(1,[(3,0,2)]),(1,[(3,1,2)]),(2,[(3,0,1)]),(4,[(0,0,2)]),(0,[(0,0,1)]),(2,[(3,0,2)]),(0,[(2,0,2)]),(2,[(0,0,1)]),(2,[(0,0,2),(2,1,3)]),(2,[(0,0,2)])]
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[],[[],[2]],[1,2,5,6,7,9,10,11,13],[0,3,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t :=
  mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [2,4,32,64,0x80,0x200,0x400,0x800,0x2000]
def n53_QM : List Nat := [1,8,16,0x100,0x1000,0x4000,0x8000]
def n53_C16 := toC16 n53_t.cuts
def n53_K16 := toC16 (n53_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 16 16 127 9 7 128 0x102040810204081 0x7fffffffffffffff n53_PM n53_QM n53_C16 n53_K16 := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_d3_0 : List (List Nat) := [[w19,w100,w105,w153],[w40,w127,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l3_0 : LevelN true n53_T 3 n53_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [14]) n53_cfg (LevelN_nil true n53_T 2) rfl rfl (by decide +kernel)
def n53_d3 : List (List Nat) := n53_d3_0
theorem n53_l3 : LevelN true n53_T 3 n53_d3 := n53_l3_0
def n53_x3 := toC16 n53_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len3 : 2 = n53_d3.length := by decide +kernel
def n53_d4_0 : List (List Nat) := [[w100,w105,w127,w153,w177],[w15,w100,w103,w127,w177],[w15,w27,w100,w127,w177],[w88,w100,w127,w153,w177],[w19,w95,w100,w127,w153],[w19,w100,w127,w153,w158],[w98,w100,w127,w153,w177],[w100,w118,w127,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l4_0 : LevelN true n53_T 4 n53_d4_0 :=
  levelStep_fast (nl := 2) (nx := n53_x3) (hintWords 32 12 [0x2256864080406,0x3c41]) n53_cfg n53_l3 n53_len3 rfl (by decide +kernel)
def n53_d4 : List (List Nat) := n53_d4_0
theorem n53_l4 : LevelN true n53_T 4 n53_d4 := n53_l4_0
def n53_x4 := toC16 n53_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len4 : 8 = n53_d4.length := by decide +kernel
def n53_d5_0 : List (List Nat) := [[w78,w100,w127,w153,w177],[w15,w100,w127,w153,w177],[w100,w103,w127,w177],[w19,w100,w127,w153,w177],[w19,w100,w127,w153],[w100,w127,w153,w177,w186]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l5_0 : LevelN true n53_T 5 n53_d5_0 :=
  levelStep_fast (nl := 8) (nx := n53_x4) (hintWords 32 12 [0x208441842301400,0x8820000028000,0x108e71086108b02,0x18c631204494444,0x181315240000063,0x100000000318c60,0x208430844016c45,0x588022080001042,0xa88040504c11042,0x17a62c0000162,0x110232843600000,0x1042108c4100437,1]) n53_cfg n53_l4 n53_len4 rfl (by decide +kernel)
def n53_d5 : List (List Nat) := n53_d5_0
theorem n53_l5 : LevelN true n53_T 5 n53_d5 := n53_l5_0
def n53_x5 := toC16 n53_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len5 : 6 = n53_d5.length := by decide +kernel
def n53_d6_0 : List (List Nat) := [[w100,w127,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l6_0 : LevelN true n53_T 6 n53_d6_0 :=
  levelStep_fast (nl := 6) (nx := n53_x5) (hintWords 32 12 [0x244a41dca328010,0x5260c101ac8243,0x20ea3]) n53_cfg n53_l5 n53_len5 rfl (by decide +kernel)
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

def n54_T : Nat := 0xaa20aa20aa20aa2
def n54_R : List Nat := [0,1,2,3]
def n54_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0xaaaa,4,[2,3,1],true) :=
  mkSlice (w := 1) n54_B n52_B n52_L (by decide +kernel)
def n54_Z : List SliceD := [(0xaaaa,4,[2,3,1],true)]
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n54_s0
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[],[1,5,7,9,11],[0,2,3,4,6,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [2,32,0x80,0x200,0x800]
def n54_QM : List Nat := [1,4,8,16,64,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_d4_0 : List (List Nat) := [[w100,w127,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_0 : LevelN true n54_T 4 n54_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n54_cfg (LevelN_nil true n54_T 3) rfl rfl (by decide +kernel)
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

def n56_T : Nat := 0x8780878087808780
def n56_R : List Nat := [0,1,2,3]
def n56_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_B : baseOK n56_T n56_R n56_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s0 : SliceProp true n56_R n56_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n56_B n52_B n52_L (by decide +kernel)
def n56_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n56_Z_ok : ∀ s ∈ n56_Z, SliceProp true n56_R n56_T s := by
  simp only [n56_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n56_s0
def n56_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n56_t : Tabs := (n56_C.map (mkCut true n56_Z),[],[],[7,8,9,10,15],[0,1,2,3,4,5,6,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_tp : TabsP true n56_R n56_T n56_t :=
  mkTabsP (cutsGood n56_Z_ok (by decide +kernel)) (by decide +kernel)
def n56_PM : List Nat := [0x80,0x100,0x200,0x400,0x8000]
def n56_QM : List Nat := [1,2,4,8,16,32,64,0x800,0x1000,0x2000,0x4000]
def n56_C16 := toC16 n56_t.cuts
def n56_K16 := toC16 (n56_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_cfg : DagCfg true n56_R n56_T n56_E n56_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n56_PM n56_QM n56_C16 n56_K16 := mkDagCfg n56_B n56_tp (by decide +kernel)
def n56_d4_0 : List (List Nat) := [[w100,w127,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l4_0 : LevelN true n56_T 4 n56_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x2400]) n56_cfg (LevelN_nil true n56_T 3) rfl rfl (by decide +kernel)
def n56_d4 : List (List Nat) := n56_d4_0
theorem n56_l4 : LevelN true n56_T 4 n56_d4 := n56_l4_0
def n56_x4 := toC16 n56_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len4 : 1 = n56_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_L : LowN true n56_R n56_T 5 :=
  lowSearch n56_B n56_l4 (by decide +kernel)

def n58_T : Nat := 0xacf0acf0acf0acf0
def n58_R : List Nat := [0,1,2,3]
def n58_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_B : baseOK n58_T n58_R n58_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s0 : SliceProp true n58_R n58_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n58_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s1 : SliceProp true n58_R n58_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n58_B n22_B n22_L (by decide +kernel)
def n58_Z : List SliceD := [(0xcccc,4,[0,2,3],false),(0xff00,3,[0,1,2],false)]
theorem n58_Z_ok : ∀ s ∈ n58_Z, SliceProp true n58_R n58_T s := by
  simp only [n58_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n58_s0
  · exact n58_s1
def n58_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[(3,0,1)]),(1,[]),(0,[])]
def n58_t : Tabs := (n58_C.map (mkCut true n58_Z),[],[],[4,5,6,7,10,11,13,15],[0,1,2,3,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_tp : TabsP true n58_R n58_T n58_t :=
  mkTabsP (cutsGood n58_Z_ok (by decide +kernel)) (by decide +kernel)
def n58_PM : List Nat := [16,32,64,0x80,0x400,0x800,0x2000,0x8000]
def n58_QM : List Nat := [1,2,4,8,0x100,0x200,0x1000,0x4000]
def n58_C16 := toC16 n58_t.cuts
def n58_K16 := toC16 (n58_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_cfg : DagCfg true n58_R n58_T n58_E n58_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n58_PM n58_QM n58_C16 n58_K16 := mkDagCfg n58_B n58_tp (by decide +kernel)
def n58_d4_0 : List (List Nat) := [[w100,w127,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l4_0 : LevelN true n58_T 4 n58_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xafa4]) n58_cfg (LevelN_nil true n58_T 3) rfl rfl (by decide +kernel)
def n58_d4 : List (List Nat) := n58_d4_0
theorem n58_l4 : LevelN true n58_T 4 n58_d4 := n58_l4_0
def n58_x4 := toC16 n58_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_len4 : 1 = n58_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_L : LowN true n58_R n58_T 5 :=
  lowSearch n58_B n58_l4 (by decide +kernel)

def n59_T : Nat := 0x2ce42ce42ce42ce4
def n59_R : List Nat := [0,1,2,3]
def n59_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_B : baseOK n59_T n59_R n59_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s0 : SliceProp true n59_R n59_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n59_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s1 : SliceProp true n59_R n59_T (0xcccc,4,[2,3,0],true) :=
  mkSlice (w := 2) n59_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s2 : SliceProp true n59_R n59_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n59_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s3 : SliceProp true n59_R n59_T (0xff,3,[2,1,0],false) :=
  mkSlice (w := 0) n59_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s4 : SliceProp true n59_R n59_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n59_B n25_B n25_L (by decide +kernel)
def n59_Z : List SliceD := [(0xaaaa,4,[2,1,3],false),(0xcccc,4,[2,3,0],true),(0xf0f0,3,[0,1,3],false),(0xff,3,[2,1,0],false),(0xff00,4,[0,1,2],false)]
theorem n59_Z_ok : ∀ s ∈ n59_Z, SliceProp true n59_R n59_T s := by
  simp only [n59_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n59_s0
  · exact n59_s1
  · exact n59_s2
  · exact n59_s3
  · exact n59_s4
def n59_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(1,[]),(0,[]),(2,[]),(4,[]),(1,[(3,0,2)]),(4,[(0,0,2)]),(0,[(0,1,2)]),(1,[(1,0,2)]),(1,[(3,1,2)]),(4,[(2,0,1)]),(1,[(1,1,2)]),(4,[(1,0,1)]),(0,[(2,1,2)])]
def n59_t : Tabs := (n59_C.map (mkCut true n59_Z),[],[[]],[2,5,6,7,10,11,13],[0,1,3,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_tp : TabsP true n59_R n59_T n59_t :=
  mkTabsP (cutsGood n59_Z_ok (by decide +kernel)) (by decide +kernel)
def n59_PM : List Nat := [4,32,64,0x80,0x400,0x800,0x2000]
def n59_QM : List Nat := [1,2,8,16,0x100,0x200,0x1000,0x4000,0x8000]
def n59_C16 := toC16 n59_t.cuts
def n59_K16 := toC16 (n59_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_cfg : DagCfg true n59_R n59_T n59_E n59_t 14 14 511 7 9 512 0x40201008040201 0x7fffffffffffffff n59_PM n59_QM n59_C16 n59_K16 := mkDagCfg n59_B n59_tp (by decide +kernel)
def n59_d3_0 : List (List Nat) := [[w65,w100,w110,w153],[w100,w105,w110,w153],[w43,w110,w114,w153],[w43,w47,w127,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l3_0 : LevelN true n59_T 3 n59_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [12]) n59_cfg (LevelN_nil true n59_T 2) rfl rfl (by decide +kernel)
def n59_d3 : List (List Nat) := n59_d3_0
theorem n59_l3 : LevelN true n59_T 3 n59_d3 := n59_l3_0
def n59_x3 := toC16 n59_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len3 : 4 = n59_d3.length := by decide +kernel
def n59_d4_0 : List (List Nat) := [[w74,w100,w127,w153,w177],[w70,w100,w127,w153,w177],[w78,w84,w127,w153,w177],[w65,w100,w127,w153,w177],[w84,w100,w103,w127,w177],[w27,w84,w100,w127,w177],[w84,w100,w110,w127,w153],[w19,w84,w100,w127,w153],[w84,w100,w127,w151,w177],[w29,w84,w100,w127,w177],[w100,w105,w127,w153,w177],[w25,w100,w103,w127,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l4_0 : LevelN true n59_T 4 n59_d4_0 :=
  levelStep_fast (nl := 4) (nx := n59_x3) (hintWords 16 16 [0x2f52647e11e35]) n59_cfg n59_l3 n59_len3 rfl (by decide +kernel)
def n59_d4_1 : List (List Nat) := [[w25,w100,w110,w127,w153],[w19,w25,w100,w127,w153],[w25,w100,w127,w151,w177],[w64,w100,w127,w153,w177],[w67,w100,w127,w153,w177],[w103,w127,w146,w153,w177],[w45,w100,w127,w153,w177],[w45,w103,w127,w153,w177],[w45,w127,w153,w177],[w88,w100,w127,w153,w177],[w43,w100,w127,w153,w177],[w43,w127,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l4_1 : LevelN true n59_T 4 n59_d4_1 :=
  levelStep_fast (nl := 4) (nx := n59_x3) (hintWords 16 16 [0xaa9a9045585015f1,0xa0900]) n59_cfg n59_l3 n59_len3 rfl (by decide +kernel)
def n59_d4_2 : List (List Nat) := [[w47,w100,w127,w153,w177],[w110,w127,w147,w153],[w43,w100,w110,w127,w153],[w43,w110,w127,w153],[w100,w110,w127,w153,w167],[w47,w100,w110,w127,w153],[w26,w100,w127,w153,w177],[w28,w100,w127,w153,w177],[w86,w100,w127,w153,w177],[w86,w127,w153,w177],[w100,w104,w127,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l4_2 : LevelN true n59_T 4 n59_d4_2 :=
  levelStep_fast (nl := 4) (nx := n59_x3) (hintWords 32 12 [0x390273b16702c00,0x882204820901ce9,0x46330001]) n59_cfg n59_l3 n59_len3 rfl (by decide +kernel)
def n59_d4 : List (List Nat) := (n59_d4_0 ++ (n59_d4_1 ++ n59_d4_2))
theorem n59_l4 : LevelN true n59_T 4 n59_d4 := (LevelN_append n59_l4_0 (LevelN_append n59_l4_1 n59_l4_2))
def n59_x4 := toC16 n59_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len4 : 35 = n59_d4.length := by decide +kernel
def n59_d5_0 : List (List Nat) := [[w78,w100,w127,w153,w177],[w84,w100,w127,w153,w177],[w25,w100,w127,w153,w177],[w92,w100,w127,w153,w177],[w100,w103,w127,w153,w177],[w27,w100,w127,w153,w177],[w100,w110,w127,w153,w177],[w100,w110,w127,w153],[w19,w100,w127,w153],[w100,w127,w151,w153,w177],[w29,w100,w127,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l5_0 : LevelN true n59_T 5 n59_d5_0 :=
  levelStep_fast (nl := 35) (nx := n59_x4) (hintWords 64 10 [0x1003c30ce042041,0x41090081041004,0x10008244104e0c3,0x1860830c2090004,0x430835d65544d2,0x1450031030c3603,0xdc6da0d90c20c3,0x7830c0740040100,0x100100000004000,0x6520a286009f08e,0xc10041000410c3,0x438c3083041043,0xc30d30031030c3,0x240800800410c1,0x400041001c1025,0x10010009830c0,0xa271c0004100004,0x1d41c1041041029,0x6b02a0011011da,0x44044104101041,0x355041041104104,0x2c08004104135b,0x10002d040100716,0xc30c00030c3100,0xc03043bee0c3082,0xc31000d70030c3,3]) n59_cfg n59_l4 n59_len4 rfl (by decide +kernel)
def n59_d5 : List (List Nat) := n59_d5_0
theorem n59_l5 : LevelN true n59_T 5 n59_d5 := n59_l5_0
def n59_x5 := toC16 n59_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len5 : 11 = n59_d5.length := by decide +kernel
def n59_d6_0 : List (List Nat) := [[w100,w127,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l6_0 : LevelN true n59_T 6 n59_d6_0 :=
  levelStep_fast (nl := 11) (nx := n59_x5) (hintWords 32 12 [0x110911404f1042e,0x25c36206b40cc32,0x304]) n59_cfg n59_l5 n59_len5 rfl (by decide +kernel)
def n59_d6 : List (List Nat) := n59_d6_0
theorem n59_l6 : LevelN true n59_T 6 n59_d6 := n59_l6_0
def n59_x6 := toC16 n59_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len6 : 1 = n59_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_L : LowN true n59_R n59_T 7 :=
  lowSearch n59_B n59_l6 (by decide +kernel)

def n62_T : Nat := 0xaf20af20af20af2
def n62_R : List Nat := [0,1,2,3]
def n62_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_B : baseOK n62_T n62_R n62_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s0 : SliceProp true n62_R n62_T (0xaaaa,4,[2,3,1],true) :=
  mkSlice (w := 1) n62_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s1 : SliceProp true n62_R n62_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n62_B n8_B n8_L (by decide +kernel)
def n62_Z : List SliceD := [(0xaaaa,4,[2,3,1],true),(0x3333,3,[0,2,3],false)]
theorem n62_Z_ok : ∀ s ∈ n62_Z, SliceProp true n62_R n62_T s := by
  simp only [n62_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n62_s0
  · exact n62_s1
def n62_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(1,0,2)]),(0,[(1,1,2)])]
def n62_t : Tabs := (n62_C.map (mkCut true n62_Z),[],[],[1,4,5,6,7,9,11],[0,2,3,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_tp : TabsP true n62_R n62_T n62_t :=
  mkTabsP (cutsGood n62_Z_ok (by decide +kernel)) (by decide +kernel)
def n62_PM : List Nat := [2,16,32,64,0x80,0x200,0x800]
def n62_QM : List Nat := [1,4,8,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n62_C16 := toC16 n62_t.cuts
def n62_K16 := toC16 (n62_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_cfg : DagCfg true n62_R n62_T n62_E n62_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n62_PM n62_QM n62_C16 n62_K16 := mkDagCfg n62_B n62_tp (by decide +kernel)
def n62_d4_0 : List (List Nat) := [[w100,w127,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l4_0 : LevelN true n62_T 4 n62_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x3254]) n62_cfg (LevelN_nil true n62_T 3) rfl rfl (by decide +kernel)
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

def n63_T : Nat := 0xaf2fa320af2fa32
def n63_R : List Nat := [0,1,2,3,4]
def n63_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,3,11),(4,6,22)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_B : baseOK n63_T n63_R n63_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s0 : SliceProp true n63_R n63_T (0x55555555,5,[2,1,3,4],false) :=
  mkSlice (w := 0) n63_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s1 : SliceProp true n63_R n63_T (0xaaaaaaaa,5,[2,4,3,1],true) :=
  mkSlice (w := 1) n63_B n56_B n56_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s2 : SliceProp true n63_R n63_T (0x33333333,4,[0,2,3,4],false) :=
  mkSlice (w := 0) n63_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s3 : SliceProp true n63_R n63_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n63_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s4 : SliceProp true n63_R n63_T (0x50505050,4,[3,4,1],true) :=
  mkSlice (w := 4) n63_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s5 : SliceProp true n63_R n63_T (0xff00ff,4,[2,4,0,1],false) :=
  mkSlice (w := 0) n63_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s6 : SliceProp true n63_R n63_T (0x33003300,3,[0,2,4],false) :=
  mkSlice (w := 8) n63_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s7 : SliceProp true n63_R n63_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n63_B n62_B n62_L (by decide +kernel)
def n63_Z : List SliceD := [(0x55555555,5,[2,1,3,4],false),(0xaaaaaaaa,5,[2,4,3,1],true),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,6,[0,2,3,4],false),(0x50505050,4,[3,4,1],true),(0xff00ff,4,[2,4,0,1],false),(0x33003300,3,[0,2,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n63_Z_ok : ∀ s ∈ n63_Z, SliceProp true n63_R n63_T s := by
  simp only [n63_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n63_s0
  · exact n63_s1
  · exact n63_s2
  · exact n63_s3
  · exact n63_s4
  · exact n63_s5
  · exact n63_s6
  · exact n63_s7
def n63_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(5,[]),(2,[]),(1,[]),(6,[]),(4,[]),(3,[]),(7,[])]
def n63_t : Tabs := (n63_C.map (mkCut true n63_Z),[],[],[1,4,5,9,11,12,13,14,15,17,20,21,22,23,25,27],[0,2,3,6,7,8,10,16,18,19,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_tp : TabsP true n63_R n63_T n63_t :=
  mkTabsP (cutsGood n63_Z_ok (by decide +kernel)) (by decide +kernel)
def n63_PM : List Nat := [2,16,32,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x8000000]
def n63_QM : List Nat := [1,4,8,64,0x80,0x100,0x400,0x10000,0x40000,0x80000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n63_C16 := toC16 n63_t.cuts
def n63_K16 := toC16 (n63_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_cfg : DagCfg true n63_R n63_T n63_E n63_t 8 8 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n63_PM n63_QM n63_C16 n63_K16 := mkDagCfg n63_B n63_tp (by decide +kernel)
def n63_d6_0 : List (List Nat) := [[w100,w127,w153,w177,w191]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l6_0 : LevelN true n63_T 6 n63_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x2a8000c8400c0402,0x7ffde643d7472d15,0x861]) n63_cfg (LevelN_nil true n63_T 5) rfl rfl (by decide +kernel)
def n63_d6 : List (List Nat) := n63_d6_0
theorem n63_l6 : LevelN true n63_T 6 n63_d6 := n63_l6_0
def n63_x6 := toC16 n63_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len6 : 1 = n63_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_L : LowN true n63_R n63_T 7 :=
  lowSearch n63_B n63_l6 (by decide +kernel)

def n71_T : Nat := 0x2888288828882888
def n71_R : List Nat := [0,1,2,3]
def n71_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_B : baseOK n71_T n71_R n71_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s0 : SliceProp true n71_R n71_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n71_B n20_B n20_L (by decide +kernel)
def n71_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n71_Z_ok : ∀ s ∈ n71_Z, SliceProp true n71_R n71_T s := by
  simp only [n71_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n71_s0
def n71_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(0,[]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n71_t : Tabs := (n71_C.map (mkCut true n71_Z),[],[],[3,7,11,13],[0,1,2,4,5,6,8,9,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_tp : TabsP true n71_R n71_T n71_t :=
  mkTabsP (cutsGood n71_Z_ok (by decide +kernel)) (by decide +kernel)
def n71_PM : List Nat := [8,0x80,0x800,0x2000]
def n71_QM : List Nat := [1,2,4,16,32,64,0x100,0x200,0x400,0x1000,0x4000,0x8000]
def n71_C16 := toC16 n71_t.cuts
def n71_K16 := toC16 (n71_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_cfg : DagCfg true n71_R n71_T n71_E n71_t 4 4 4095 4 12 4096 0x1001001001 0xffffffffffff n71_PM n71_QM n71_C16 n71_K16 := mkDagCfg n71_B n71_tp (by decide +kernel)
def n71_d4_0 : List (List Nat) := [[w100,w127,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l4_0 : LevelN true n71_T 4 n71_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x380555]) n71_cfg (LevelN_nil true n71_T 3) rfl rfl (by decide +kernel)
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

def n72_T : Nat := 0xee20ee20ee20ee2
def n72_R : List Nat := [0,1,2,3]
def n72_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_B : baseOK n72_T n72_R n72_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_s0 : SliceProp true n72_R n72_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n72_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_s1 : SliceProp true n72_R n72_T (0xaaaa,4,[2,3,1],true) :=
  mkSlice (w := 1) n72_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_s2 : SliceProp true n72_R n72_T (0xf0f,3,[3,0,1],false) :=
  mkSlice (w := 0) n72_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_s3 : SliceProp true n72_R n72_T (0xff,3,[2,0,1],false) :=
  mkSlice (w := 0) n72_B n22_B n22_L (by decide +kernel)
def n72_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,3,1],true),(0xf0f,3,[3,0,1],false),(0xff,3,[2,0,1],false)]
theorem n72_Z_ok : ∀ s ∈ n72_Z, SliceProp true n72_R n72_T s := by
  simp only [n72_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n72_s0
  · exact n72_s1
  · exact n72_s2
  · exact n72_s3
def n72_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(3,[]),(1,[(1,0,2)]),(1,[(1,0,2),(3,1,3)]),(1,[(3,1,2)])]
def n72_t : Tabs := (n72_C.map (mkCut true n72_Z),[],[[],[2]],[1,5,6,7,9,10,11],[0,2,3,4,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_tp : TabsP true n72_R n72_T n72_t :=
  mkTabsP (cutsGood n72_Z_ok (by decide +kernel)) (by decide +kernel)
def n72_PM : List Nat := [2,32,64,0x80,0x200,0x400,0x800]
def n72_QM : List Nat := [1,4,8,16,0x100,0x1000,0x2000,0x4000,0x8000]
def n72_C16 := toC16 n72_t.cuts
def n72_K16 := toC16 (n72_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_cfg : DagCfg true n72_R n72_T n72_E n72_t 7 7 511 7 9 512 0x40201008040201 0x7fffffffffffffff n72_PM n72_QM n72_C16 n72_K16 := mkDagCfg n72_B n72_tp (by decide +kernel)
def n72_d3_0 : List (List Nat) := [[w23,w100,w127,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l3_0 : LevelN true n72_T 3 n72_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [5]) n72_cfg (LevelN_nil true n72_T 2) rfl rfl (by decide +kernel)
def n72_d3 : List (List Nat) := n72_d3_0
theorem n72_l3 : LevelN true n72_T 3 n72_d3 := n72_l3_0
def n72_x3 := toC16 n72_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_len3 : 1 = n72_d3.length := by decide +kernel
def n72_d4_0 : List (List Nat) := [[w100,w127,w153,w169,w177],[w19,w100,w127,w153,w177],[w100,w127,w153,w177,w186]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l4_0 : LevelN true n72_T 4 n72_d4_0 :=
  levelStep_fast (nl := 1) (nx := n72_x3) (hintWords 8 21 [0xb11dc]) n72_cfg n72_l3 n72_len3 rfl (by decide +kernel)
def n72_d4 : List (List Nat) := n72_d4_0
theorem n72_l4 : LevelN true n72_T 4 n72_d4 := n72_l4_0
def n72_x4 := toC16 n72_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_len4 : 3 = n72_d4.length := by decide +kernel
def n72_d5_0 : List (List Nat) := [[w100,w127,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l5_0 : LevelN true n72_T 5 n72_d5_0 :=
  levelStep_fast (nl := 3) (nx := n72_x4) (hintWords 16 16 [0x7230032002010000,0x329238a32b]) n72_cfg n72_l4 n72_len4 rfl (by decide +kernel)
def n72_d5 : List (List Nat) := n72_d5_0
theorem n72_l5 : LevelN true n72_T 5 n72_d5 := n72_l5_0
def n72_x5 := toC16 n72_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_len5 : 1 = n72_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_L : LowN true n72_R n72_T 6 :=
  lowSearch n72_B n72_l5 (by decide +kernel)

def n75_T : Nat := 0xae00ae00ae00ae0
def n75_R : List Nat := [0,1,2,3]
def n75_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_B : baseOK n75_T n75_R n75_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_s0 : SliceProp true n75_R n75_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n75_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_s1 : SliceProp true n75_R n75_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n75_B n25_B n25_L (by decide +kernel)
def n75_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
theorem n75_Z_ok : ∀ s ∈ n75_Z, SliceProp true n75_R n75_T s := by
  simp only [n75_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n75_s0
  · exact n75_s1
def n75_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,0,1)]),(1,[(1,0,1)]),(1,[(1,0,1),(0,2,3)]),(1,[(2,0,1)]),(0,[(2,0,1)]),(1,[(0,0,2)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(1,[(3,0,2),(1,1,3)]),(1,[(3,0,2)])]
def n75_t : Tabs := (n75_C.map (mkCut true n75_Z),[],[[]],[5,6,7,9,11],[0,1,2,3,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_tp : TabsP true n75_R n75_T n75_t :=
  mkTabsP (cutsGood n75_Z_ok (by decide +kernel)) (by decide +kernel)
def n75_PM : List Nat := [32,64,0x80,0x200,0x800]
def n75_QM : List Nat := [1,2,4,8,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n75_C16 := toC16 n75_t.cuts
def n75_K16 := toC16 (n75_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_cfg : DagCfg true n75_R n75_T n75_E n75_t 12 12 2047 5 11 2048 0x100200400801 0x7fffffffffffff n75_PM n75_QM n75_C16 n75_K16 := mkDagCfg n75_B n75_tp (by decide +kernel)
def n75_d3_0 : List (List Nat) := [[w100,w127,w153,w164],[w22,w100,w127,w153],[w100,w127,w162,w177],[w87,w100,w127,w177],[w127,w153,w165,w177],[w26,w127,w153,w177],[w98,w127,w153,w177],[w69,w127,w153,w177],[w21,w29,w100,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_l3_0 : LevelN true n75_T 3 n75_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0xa4]) n75_cfg (LevelN_nil true n75_T 2) rfl rfl (by decide +kernel)
def n75_d3 : List (List Nat) := n75_d3_0
theorem n75_l3 : LevelN true n75_T 3 n75_d3 := n75_l3_0
def n75_x3 := toC16 n75_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_len3 : 9 = n75_d3.length := by decide +kernel
def n75_d4_0 : List (List Nat) := [[w84,w100,w127,w153,w177],[w100,w127,w153,w166,w177],[w25,w100,w127,w153,w177],[w66,w100,w127,w153,w177],[w92,w100,w127,w153,w177],[w100,w127,w153,w177,w180],[w15,w100,w127,w153,w177],[w68,w100,w127,w153,w177],[w100,w127,w151,w153,w177],[w100,w127,w153,w177,w186],[w21,w100,w127,w153,w177],[w29,w100,w127,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_l4_0 : LevelN true n75_T 4 n75_d4_0 :=
  levelStep_fast (nl := 9) (nx := n75_x3) (hintWords 32 12 [0x314206b00118820,0x24200810708001,0x672082305bdc1,0x28105001]) n75_cfg n75_l3 n75_len3 rfl (by decide +kernel)
def n75_d4 : List (List Nat) := n75_d4_0
theorem n75_l4 : LevelN true n75_T 4 n75_d4 := n75_l4_0
def n75_x4 := toC16 n75_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_len4 : 12 = n75_d4.length := by decide +kernel
def n75_d5_0 : List (List Nat) := [[w100,w127,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_l5_0 : LevelN true n75_T 5 n75_d5_0 :=
  levelStep_fast (nl := 12) (nx := n75_x4) (hintWords 32 12 [0x8c1ee6b02000000,0x8272,0x2f6ad001]) n75_cfg n75_l4 n75_len4 rfl (by decide +kernel)
def n75_d5 : List (List Nat) := n75_d5_0
theorem n75_l5 : LevelN true n75_T 5 n75_d5 := n75_l5_0
def n75_x5 := toC16 n75_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_len5 : 1 = n75_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_L : LowN true n75_R n75_T 6 :=
  lowSearch n75_B n75_l5 (by decide +kernel)

def n76_T : Nat := 0xae0ea400ae0ea40
def n76_R : List Nat := [0,1,2,3,4]
def n76_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9),(4,5,21)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_B : baseOK n76_T n76_R n76_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s0 : SliceProp true n76_R n76_T (0x22222222,4,[3,2,4],false) :=
  mkSlice (w := 1) n76_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s1 : SliceProp true n76_R n76_T (0x33333333,5,[0,3,2,4],false) :=
  mkSlice (w := 0) n76_B n71_B n71_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s2 : SliceProp true n76_R n76_T (0xcccccccc,7,[0,2,3,4],false) :=
  mkSlice (w := 2) n76_B n59_B n59_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s3 : SliceProp true n76_R n76_T (0xf0f0f0f0,6,[1,0,3,4],false) :=
  mkSlice (w := 4) n76_B n72_B n72_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s4 : SliceProp true n76_R n76_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n76_B n75_B n75_L (by decide +kernel)
def n76_Z : List SliceD := [(0x22222222,4,[3,2,4],false),(0x33333333,5,[0,3,2,4],false),(0xcccccccc,7,[0,2,3,4],false),(0xf0f0f0f0,6,[1,0,3,4],false),(0xffff0000,6,[0,1,2,3],false)]
theorem n76_Z_ok : ∀ s ∈ n76_Z, SliceProp true n76_R n76_T s := by
  simp only [n76_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n76_s0
  · exact n76_s1
  · exact n76_s2
  · exact n76_s3
  · exact n76_s4
def n76_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(3,[]),(2,[]),(2,[(0,0,2)]),(2,[(2,0,2)]),(4,[])]
def n76_t : Tabs := (n76_C.map (mkCut true n76_Z),[],[],[6,9,11,13,14,15,21,22,23,25,27],[0,1,2,3,4,5,7,8,10,12,16,17,18,19,20,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_tp : TabsP true n76_R n76_T n76_t :=
  mkTabsP (cutsGood n76_Z_ok (by decide +kernel)) (by decide +kernel)
def n76_PM : List Nat := [64,0x200,0x800,0x2000,0x4000,0x8000,0x200000,0x400000,0x800000,0x2000000,0x8000000]
def n76_QM : List Nat := [1,2,4,8,16,32,0x80,0x100,0x400,0x1000,0x10000,0x20000,0x40000,0x80000,0x100000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n76_C16 := toC16 n76_t.cuts
def n76_K16 := toC16 (n76_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_cfg : DagCfg true n76_R n76_T n76_E n76_t 7 7 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n76_PM n76_QM n76_C16 n76_K16 := mkDagCfg n76_B n76_tp (by decide +kernel)
def n76_d7_0 : List (List Nat) := [[w100,w127,w153,w177,w191]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l7_0 : LevelN true n76_T 7 n76_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x240e38d30a2982c8,0x24924925860c3090,0xdb6]) n76_cfg (LevelN_nil true n76_T 6) rfl rfl (by decide +kernel)
def n76_d7 : List (List Nat) := n76_d7_0
theorem n76_l7 : LevelN true n76_T 7 n76_d7 := n76_l7_0
def n76_x7 := toC16 n76_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_len7 : 1 = n76_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_L : LowN true n76_R n76_T 8 :=
  lowSearch n76_B n76_l7 (by decide +kernel)

def n77_T : Nat := 0x6ee66ee66ee66ee6
def n77_R : List Nat := [0,1,2,3]
def n77_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_B : baseOK n77_T n77_R n77_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_s0 : SliceProp true n77_R n77_T (0xaaaa,4,[1,2,3],true) :=
  mkSlice (w := 1) n77_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_s1 : SliceProp true n77_R n77_T (0xcccc,4,[0,2,3],true) :=
  mkSlice (w := 2) n77_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_s2 : SliceProp true n77_R n77_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n77_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_s3 : SliceProp true n77_R n77_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n77_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_s4 : SliceProp true n77_R n77_T (0xff,4,[2,0,1],false) :=
  mkSlice (w := 0) n77_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_s5 : SliceProp true n77_R n77_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n77_B n21_B n21_L (by decide +kernel)
def n77_Z : List SliceD := [(0xaaaa,4,[1,2,3],true),(0xcccc,4,[0,2,3],true),(0xf0f,4,[3,0,1],false),(0xf0f0,4,[0,1,3],false),(0xff,4,[2,0,1],false),(0xff00,4,[0,1,2],false)]
theorem n77_Z_ok : ∀ s ∈ n77_Z, SliceProp true n77_R n77_T s := by
  simp only [n77_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n77_s0
  · exact n77_s1
  · exact n77_s2
  · exact n77_s3
  · exact n77_s4
  · exact n77_s5
def n77_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(3,[(0,0,2)]),(3,[(2,0,2)]),(3,[(0,1,2)]),(0,[]),(2,[]),(5,[]),(4,[]),(1,[]),(1,[(2,0,1)]),(0,[(2,0,1)]),(4,[(0,0,2),(2,1,3)]),(4,[(0,0,1),(2,2,3)]),(2,[(0,0,2),(2,1,3)]),(2,[(0,0,1),(2,2,3)]),(0,[(2,0,2),(0,0,1)]),(0,[(0,0,1)]),(1,[(0,0,2)]),(0,[(0,0,2)]),(3,[(2,1,2),(2,0,3)]),(3,[(2,0,2),(2,1,3)]),(5,[(2,1,2),(2,0,3)]),(5,[(2,0,2),(2,1,3)]),(0,[(2,0,2)]),(1,[(2,0,2)]),(1,[(2,0,2),(0,0,1)]),(5,[(0,0,2)]),(4,[(0,0,1)]),(2,[(0,0,2)]),(1,[(0,0,1)]),(5,[(0,1,2)]),(2,[(0,0,1)]),(2,[(3,0,1)]),(1,[(0,0,1),(2,0,2)]),(5,[(2,1,2)])]
def n77_t : Tabs := (n77_C.map (mkCut true n77_Z),[],[[],[2],[0],[0,2]],[1,2,5,6,7,9,10,11,13,14],[0,3,4,8,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_tp : TabsP true n77_R n77_T n77_t :=
  mkTabsP (cutsGood n77_Z_ok (by decide +kernel)) (by decide +kernel)
def n77_PM : List Nat := [2,4,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000]
def n77_QM : List Nat := [1,8,16,0x100,0x1000,0x8000]
def n77_C16 := toC16 n77_t.cuts
def n77_K16 := toC16 (n77_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_cfg : DagCfg true n77_R n77_T n77_E n77_t 35 35 63 10 6 64 0x41041041041041 0xfffffffffffffff n77_PM n77_QM n77_C16 n77_K16 := mkDagCfg n77_B n77_tp (by decide +kernel)
def n77_d2_0 : List (List Nat) := [[w43,w65],[w88,w114]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_l2_0 : LevelN true n77_T 2 n77_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n77_cfg (LevelN_nil true n77_T 1) rfl rfl (by decide +kernel)
def n77_d2 : List (List Nat) := n77_d2_0
theorem n77_l2 : LevelN true n77_T 2 n77_d2 := n77_l2_0
def n77_x2 := toC16 n77_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_len2 : 2 = n77_d2.length := by decide +kernel
def n77_d3_0 : List (List Nat) := [[w74,w75,w100,w127],[w14,w74,w100,w127],[w14,w24,w100,w127],[w43,w84,w127],[w15,w88,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_l3_0 : LevelN true n77_T 3 n77_d3_0 :=
  levelStep_fast (nl := 2) (nx := n77_x2) (hintWords 64 10 [0x3565544cf38d30b,0x248555558d934d]) n77_cfg n77_l2 n77_len2 rfl (by decide +kernel)
def n77_d3 : List (List Nat) := n77_d3_0
theorem n77_l3 : LevelN true n77_T 3 n77_d3 := n77_l3_0
def n77_x3 := toC16 n77_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_len3 : 5 = n77_d3.length := by decide +kernel
def n77_d4_0 : List (List Nat) := [[w74,w78,w100,w127,w177],[w14,w78,w100,w127,w153],[w43,w100,w127,w153],[w84,w100,w110,w127],[w15,w100,w103,w127],[w88,w100,w127,w177],[w15,w27,w100,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_l4_0 : LevelN true n77_T 4 n77_d4_0 :=
  levelStep_fast (nl := 5) (nx := n77_x3) (hintWords 64 10 [0x9124474248ca240,0x3524981861c75e5,0x71c7030d860d4a6,0x79a6a66d26dbd5d,0x14000209081879f,0x75d9d529528a745,0x820b66228a2062,0x7829ca]) n77_cfg n77_l3 n77_len3 rfl (by decide +kernel)
def n77_d4 : List (List Nat) := n77_d4_0
theorem n77_l4 : LevelN true n77_T 4 n77_d4 := n77_l4_0
def n77_x4 := toC16 n77_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_len4 : 7 = n77_d4.length := by decide +kernel
def n77_d5_0 : List (List Nat) := [[w78,w100,w127,w153,w177],[w84,w100,w127,w177],[w15,w100,w127,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_l5_0 : LevelN true n77_T 5 n77_d5_0 :=
  levelStep_fast (nl := 7) (nx := n77_x4) (hintWords 64 10 [0x2b005163104108,0x1c61a41871ea140,0x204104104204104,0x145145000008208,0x10410415a685e85,0x69a99b6c469a11b,0x1861861871866f5,0x8041041060821bd,0xa420a7820102084,32]) n77_cfg n77_l4 n77_len4 rfl (by decide +kernel)
def n77_d5 : List (List Nat) := n77_d5_0
theorem n77_l5 : LevelN true n77_T 5 n77_d5 := n77_l5_0
def n77_x5 := toC16 n77_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_len5 : 3 = n77_d5.length := by decide +kernel
def n77_d6_0 : List (List Nat) := [[w100,w127,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_l6_0 : LevelN true n77_T 6 n77_d6_0 :=
  levelStep_fast (nl := 3) (nx := n77_x5) (hintWords 64 10 [0x168000905108123,0xa851e51869c7,0x51eb186b4716e,6]) n77_cfg n77_l5 n77_len5 rfl (by decide +kernel)
def n77_d6 : List (List Nat) := n77_d6_0
theorem n77_l6 : LevelN true n77_T 6 n77_d6 := n77_l6_0
def n77_x6 := toC16 n77_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_len6 : 1 = n77_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_L : LowN true n77_R n77_T 7 :=
  lowSearch n77_B n77_l6 (by decide +kernel)

def n78_T : Nat := 0x2ee22ee22ee22ee2
def n78_R : List Nat := [0,1,2,3]
def n78_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_B : baseOK n78_T n78_R n78_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_s0 : SliceProp true n78_R n78_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n78_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_s1 : SliceProp true n78_R n78_T (0xaaaa,4,[1,2,3],true) :=
  mkSlice (w := 1) n78_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_s2 : SliceProp true n78_R n78_T (0xf0f,3,[3,0,1],false) :=
  mkSlice (w := 0) n78_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_s3 : SliceProp true n78_R n78_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n78_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_s4 : SliceProp true n78_R n78_T (0xff,3,[2,0,1],false) :=
  mkSlice (w := 0) n78_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_s5 : SliceProp true n78_R n78_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n78_B n8_B n8_L (by decide +kernel)
def n78_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],true),(0xf0f,3,[3,0,1],false),(0xf0f0,3,[0,1,3],false),(0xff,3,[2,0,1],false),(0xff00,3,[0,1,2],false)]
theorem n78_Z_ok : ∀ s ∈ n78_Z, SliceProp true n78_R n78_T s := by
  simp only [n78_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n78_s0
  · exact n78_s1
  · exact n78_s2
  · exact n78_s3
  · exact n78_s4
  · exact n78_s5
def n78_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[]),(1,[(0,0,1)]),(0,[(0,0,1)]),(0,[(0,0,1),(0,0,2)]),(1,[(2,0,2),(0,0,1)]),(1,[(2,0,2)]),(0,[(2,0,2)]),(0,[(2,0,2),(2,0,1)])]
def n78_t : Tabs := (n78_C.map (mkCut true n78_Z),[],[[],[2]],[1,5,6,7,9,10,11,13],[0,2,3,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_tp : TabsP true n78_R n78_T n78_t :=
  mkTabsP (cutsGood n78_Z_ok (by decide +kernel)) (by decide +kernel)
def n78_PM : List Nat := [2,32,64,0x80,0x200,0x400,0x800,0x2000]
def n78_QM : List Nat := [1,4,8,16,0x100,0x1000,0x4000,0x8000]
def n78_C16 := toC16 n78_t.cuts
def n78_K16 := toC16 (n78_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_cfg : DagCfg true n78_R n78_T n78_E n78_t 13 13 255 8 8 256 0x101010101010101 0xffffffffffffffff n78_PM n78_QM n78_C16 n78_K16 := mkDagCfg n78_B n78_tp (by decide +kernel)
def n78_d3_0 : List (List Nat) := [[w100,w103,w110,w127],[w19,w100,w103,w127],[w19,w27,w100,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l3_0 : LevelN true n78_T 3 n78_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0xc98]) n78_cfg (LevelN_nil true n78_T 2) rfl rfl (by decide +kernel)
def n78_d3 : List (List Nat) := n78_d3_0
theorem n78_l3 : LevelN true n78_T 3 n78_d3 := n78_l3_0
def n78_x3 := toC16 n78_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_len3 : 3 = n78_d3.length := by decide +kernel
def n78_d4_0 : List (List Nat) := [[w100,w103,w127,w177],[w19,w100,w127,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l4_0 : LevelN true n78_T 4 n78_d4_0 :=
  levelStep_fast (nl := 3) (nx := n78_x3) (hintWords 16 16 [0xfeba3344ed217611]) n78_cfg n78_l3 n78_len3 rfl (by decide +kernel)
def n78_d4 : List (List Nat) := n78_d4_0
theorem n78_l4 : LevelN true n78_T 4 n78_d4 := n78_l4_0
def n78_x4 := toC16 n78_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_len4 : 2 = n78_d4.length := by decide +kernel
def n78_d5_0 : List (List Nat) := [[w100,w127,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_0 : LevelN true n78_T 5 n78_d5_0 :=
  levelStep_fast (nl := 2) (nx := n78_x4) (hintWords 32 12 [0x20c221040500000,0x211e30c04268464,0x411046e]) n78_cfg n78_l4 n78_len4 rfl (by decide +kernel)
def n78_d5 : List (List Nat) := n78_d5_0
theorem n78_l5 : LevelN true n78_T 5 n78_d5 := n78_l5_0
def n78_x5 := toC16 n78_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_len5 : 1 = n78_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_L : LowN true n78_R n78_T 6 :=
  lowSearch n78_B n78_l5 (by decide +kernel)

def n79_T : Nat := 0xabccabccabccabcc
def n79_R : List Nat := [0,1,2,3]
def n79_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_B : baseOK n79_T n79_R n79_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_s0 : SliceProp true n79_R n79_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n79_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_s1 : SliceProp true n79_R n79_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n79_B n22_B n22_L (by decide +kernel)
def n79_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xf0f0,3,[0,1,3],false)]
theorem n79_Z_ok : ∀ s ∈ n79_Z, SliceProp true n79_R n79_T s := by
  simp only [n79_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n79_s0
  · exact n79_s1
def n79_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(3,0,1)]),(0,[(0,1,2)])]
def n79_t : Tabs := (n79_C.map (mkCut true n79_Z),[],[],[2,3,6,7,8,9,11,13,15],[0,1,4,5,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_tp : TabsP true n79_R n79_T n79_t :=
  mkTabsP (cutsGood n79_Z_ok (by decide +kernel)) (by decide +kernel)
def n79_PM : List Nat := [4,8,64,0x80,0x100,0x200,0x800,0x2000,0x8000]
def n79_QM : List Nat := [1,2,16,32,0x400,0x1000,0x4000]
def n79_C16 := toC16 n79_t.cuts
def n79_K16 := toC16 (n79_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_cfg : DagCfg true n79_R n79_T n79_E n79_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n79_PM n79_QM n79_C16 n79_K16 := mkDagCfg n79_B n79_tp (by decide +kernel)
def n79_d4_0 : List (List Nat) := [[w100,w127,w153,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_l4_0 : LevelN true n79_T 4 n79_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x3854]) n79_cfg (LevelN_nil true n79_T 3) rfl rfl (by decide +kernel)
def n79_d4 : List (List Nat) := n79_d4_0
theorem n79_l4 : LevelN true n79_T 4 n79_d4 := n79_l4_0
def n79_x4 := toC16 n79_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_len4 : 1 = n79_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_L : LowN true n79_R n79_T 5 :=
  lowSearch n79_B n79_l4 (by decide +kernel)

def n80_T : Nat := 0x1afafa1a1afafa1a
def n80_R : List Nat := [0,1,2,3,4]
def n80_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13),(4,5,21)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_B : baseOK n80_T n80_R n80_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s0 : SliceProp true n80_R n80_T (0x55555555,5,[2,3,4,1],false) :=
  mkSlice (w := 0) n80_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s1 : SliceProp true n80_R n80_T (0x22222222,4,[2,3,4],true) :=
  mkSlice (w := 1) n80_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s2 : SliceProp true n80_R n80_T (0x33333333,7,[0,2,3,4],false) :=
  mkSlice (w := 0) n80_B n77_B n77_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s3 : SliceProp true n80_R n80_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n80_B n78_B n78_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s4 : SliceProp true n80_R n80_T (0xf0f0f0f0,5,[3,4,0,1],true) :=
  mkSlice (w := 4) n80_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s5 : SliceProp true n80_R n80_T (0xff00ff,5,[4,0,1,2],false) :=
  mkSlice (w := 0) n80_B n79_B n79_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s6 : SliceProp true n80_R n80_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n80_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s7 : SliceProp true n80_R n80_T (0xffff,5,[3,0,1,2],false) :=
  mkSlice (w := 0) n80_B n79_B n79_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s8 : SliceProp true n80_R n80_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n80_B n31_B n31_L (by decide +kernel)
def n80_Z : List SliceD := [(0x55555555,5,[2,3,4,1],false),(0x22222222,4,[2,3,4],true),(0x33333333,7,[0,2,3,4],false),(0xcccccccc,6,[0,2,3,4],false),(0xf0f0f0f0,5,[3,4,0,1],true),(0xff00ff,5,[4,0,1,2],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff,5,[3,0,1,2],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n80_Z_ok : ∀ s ∈ n80_Z, SliceProp true n80_R n80_T s := by
  simp only [n80_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n80_s0
  · exact n80_s1
  · exact n80_s2
  · exact n80_s3
  · exact n80_s4
  · exact n80_s5
  · exact n80_s6
  · exact n80_s7
  · exact n80_s8
def n80_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(4,[]),(6,[]),(8,[]),(1,[]),(3,[]),(2,[]),(5,[]),(7,[]),(2,[(0,1,2)]),(2,[(2,1,2)]),(2,[(0,1,3)]),(2,[(2,1,3)])]
def n80_t : Tabs := (n80_C.map (mkCut true n80_Z),[],[],[1,3,4,9,11,12,13,14,15,17,19,20,21,22,23,25,27,28],[0,2,5,6,7,8,10,16,18,24,26,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_tp : TabsP true n80_R n80_T n80_t :=
  mkTabsP (cutsGood n80_Z_ok (by decide +kernel)) (by decide +kernel)
def n80_PM : List Nat := [2,8,16,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x10000000]
def n80_QM : List Nat := [1,4,32,64,0x80,0x100,0x400,0x10000,0x40000,0x1000000,0x4000000,0x20000000,0x40000000,0x80000000]
def n80_C16 := toC16 n80_t.cuts
def n80_K16 := toC16 (n80_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_cfg : DagCfg true n80_R n80_T n80_E n80_t 13 13 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n80_PM n80_QM n80_C16 n80_K16 := mkDagCfg n80_B n80_tp (by decide +kernel)
def n80_d7_0 : List (List Nat) := [[w100,w127,w153,w177,w191]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l7_0 : LevelN true n80_T 7 n80_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x3070204010640540,0x8338722755116480,0x23271c31b81a2197]) n80_cfg (LevelN_nil true n80_T 6) rfl rfl (by decide +kernel)
def n80_d7 : List (List Nat) := n80_d7_0
theorem n80_l7 : LevelN true n80_T 7 n80_d7 := n80_l7_0
def n80_x7 := toC16 n80_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_len7 : 1 = n80_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_L : LowN true n80_R n80_T 8 :=
  lowSearch n80_B n80_l7 (by decide +kernel)

def n117_T : Nat := 0x33d03ad0ddd0dad0
def n117_R : List Nat := [0,1,2,3,4,5]
def n117_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,1,9),(4,8,24),(5,13,45)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_B : baseOK n117_T n117_R n117_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s0 : SliceProp true n117_R n117_T (0xaaaaaaaaaaaaaaaa,8,[2,4,3,1,5],false) :=
  mkSlice (w := 1) n117_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s1 : SliceProp true n117_R n117_T (0xf0f00000f0f0,5,[3,5,1,0],true) :=
  mkSlice (w := 4) n117_B n56_B n56_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s2 : SliceProp true n117_R n117_T (0xffff0000ffff0000,7,[2,0,3,1,5],false) :=
  mkSlice (w := 16) n117_B n63_B n63_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s3 : SliceProp true n117_R n117_T (0x8888888888888888,5,[2,4,3,5],false) :=
  mkSlice (w := 3) n117_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s4 : SliceProp true n117_R n117_T (0xa5a5a5a5a5a5a5a5,8,[0,4,3,1,5],false) :=
  mkEqSlice (src := 0) (dst := 2) n117_B n76_B n76_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s5 : SliceProp true n117_R n117_T (0xa0a0a0a0a0a0a0a,5,[3,1,5,4],false) :=
  mkSlice (w := 1) n117_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s6 : SliceProp true n117_R n117_T (0xa0a00000a0a0,4,[1,3,5],false) :=
  mkSlice (w := 5) n117_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s7 : SliceProp true n117_R n117_T (0xaa55aa55aa55aa55,8,[2,4,0,1,5],false) :=
  mkEqSlice (src := 0) (dst := 3) n117_B n80_B n80_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s8 : SliceProp true n117_R n117_T (0xaa00aa00aa00aa00,5,[1,5,2,4],true) :=
  mkSlice (w := 9) n117_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s9 : SliceProp true n117_R n117_T (0xaaaa0000aaaa,6,[3,1,2,5],false) :=
  mkSlice (w := 1) n117_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s10 : SliceProp true n117_R n117_T (0x5555000055550000,4,[2,3,1,5],false) :=
  mkSlice (w := 16) n117_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s11 : SliceProp true n117_R n117_T (0xaaaa0000aaaa0000,6,[2,3,1,5],false) :=
  mkSlice (w := 17) n117_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s12 : SliceProp true n117_R n117_T (0xaaaaaaaa,4,[1,3,2,4],false) :=
  mkSlice (w := 1) n117_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s13 : SliceProp true n117_R n117_T (0x5555555500000000,4,[2,4,3,1],false) :=
  mkSlice (w := 32) n117_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s14 : SliceProp true n117_R n117_T (0xaaaaaaaa00000000,6,[2,4,3,1],false) :=
  mkSlice (w := 33) n117_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s15 : SliceProp true n117_R n117_T (0x303030303030303,5,[3,5,0,4],false) :=
  mkSlice (w := 0) n117_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s16 : SliceProp true n117_R n117_T (0xc0c0c0c0c0c0c0c,4,[3,0,4,5],false) :=
  mkSlice (w := 2) n117_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s17 : SliceProp true n117_R n117_T (0x3300330033003300,5,[5,2,4,0],false) :=
  mkSlice (w := 8) n117_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s18 : SliceProp true n117_R n117_T (0xcc00cc00cc00cc00,4,[0,2,4,5],false) :=
  mkSlice (w := 10) n117_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s19 : SliceProp true n117_R n117_T (0x333300003333,5,[3,5,2,0],false) :=
  mkSlice (w := 0) n117_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s20 : SliceProp true n117_R n117_T (0xcccc0000cccc,5,[0,2,3,5],false) :=
  mkSlice (w := 2) n117_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s21 : SliceProp true n117_R n117_T (0x3333000033330000,4,[3,5,2,0],false) :=
  mkSlice (w := 16) n117_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s22 : SliceProp true n117_R n117_T (0x4444000044440000,3,[2,3,5],false) :=
  mkSlice (w := 18) n117_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s23 : SliceProp true n117_R n117_T (0x33333333,6,[3,2,4,0],false) :=
  mkSlice (w := 0) n117_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s24 : SliceProp true n117_R n117_T (0x3333333300000000,4,[3,2,4,0],false) :=
  mkSlice (w := 32) n117_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s25 : SliceProp true n117_R n117_T (0xcccccccc00000000,5,[0,2,4,3],false) :=
  mkSlice (w := 34) n117_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s26 : SliceProp true n117_R n117_T (0xf000f000f000f00,7,[0,4,1,5],false) :=
  mkSlice (w := 8) n117_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s27 : SliceProp true n117_R n117_T (0xf0000000f000,4,[1,5,0],true) :=
  mkSlice (w := 12) n117_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s28 : SliceProp true n117_R n117_T (0xf0f00000f0f0000,5,[3,0,1,5],false) :=
  mkSlice (w := 16) n117_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s29 : SliceProp true n117_R n117_T (0xf0f00000f0f00000,5,[3,5,1,0],true) :=
  mkSlice (w := 20) n117_B n56_B n56_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s30 : SliceProp true n117_R n117_T (0xf0f0f0f,5,[3,1,0,4],false) :=
  mkSlice (w := 0) n117_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s31 : SliceProp true n117_R n117_T (0xf0f0f0f00000000,4,[3,0,4,1],false) :=
  mkSlice (w := 32) n117_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s32 : SliceProp true n117_R n117_T (0xf0f000000000,4,[1,3,0],true) :=
  mkSlice (w := 36) n117_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s33 : SliceProp true n117_R n117_T (0xff000000ff00,7,[0,2,1,5],false) :=
  mkSlice (w := 8) n117_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s34 : SliceProp true n117_R n117_T (0xf0000000f000000,4,[1,5,0],true) :=
  mkSlice (w := 24) n117_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s35 : SliceProp true n117_R n117_T (0xff00ff00,5,[1,2,4,0],false) :=
  mkSlice (w := 8) n117_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s36 : SliceProp true n117_R n117_T (0xff00ff0000000000,4,[0,2,4,1],false) :=
  mkSlice (w := 40) n117_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s37 : SliceProp true n117_R n117_T (0xffff,5,[1,3,2,0],false) :=
  mkSlice (w := 0) n117_B n58_B n58_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s38 : SliceProp true n117_R n117_T (0xffff000000000000,5,[2,0,3,1],false) :=
  mkSlice (w := 48) n117_B n62_B n62_L (by decide +kernel)
def n117_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,8,[2,4,3,1,5],false),(0xf0f00000f0f0,5,[3,5,1,0],true),(0xffff0000ffff0000,7,[2,0,3,1,5],false),(0x8888888888888888,5,[2,4,3,5],false),(0xa5a5a5a5a5a5a5a5,8,[0,4,3,1,5],false),(0xa0a0a0a0a0a0a0a,5,[3,1,5,4],false),(0xa0a00000a0a0,4,[1,3,5],false),(0xaa55aa55aa55aa55,8,[2,4,0,1,5],false),(0xaa00aa00aa00aa00,5,[1,5,2,4],true),(0xaaaa0000aaaa,6,[3,1,2,5],false),(0x5555000055550000,4,[2,3,1,5],false),(0xaaaa0000aaaa0000,6,[2,3,1,5],false),(0xaaaaaaaa,4,[1,3,2,4],false),(0x5555555500000000,4,[2,4,3,1],false),(0xaaaaaaaa00000000,6,[2,4,3,1],false),(0x303030303030303,5,[3,5,0,4],false),(0xc0c0c0c0c0c0c0c,4,[3,0,4,5],false),(0x3300330033003300,5,[5,2,4,0],false),(0xcc00cc00cc00cc00,4,[0,2,4,5],false),(0x333300003333,5,[3,5,2,0],false),(0xcccc0000cccc,5,[0,2,3,5],false),(0x3333000033330000,4,[3,5,2,0],false),(0x4444000044440000,3,[2,3,5],false),(0x33333333,6,[3,2,4,0],false),(0x3333333300000000,4,[3,2,4,0],false),(0xcccccccc00000000,5,[0,2,4,3],false),(0xf000f000f000f00,7,[0,4,1,5],false),(0xf0000000f000,4,[1,5,0],true),(0xf0f00000f0f0000,5,[3,0,1,5],false),(0xf0f00000f0f00000,5,[3,5,1,0],true),(0xf0f0f0f,5,[3,1,0,4],false),(0xf0f0f0f00000000,4,[3,0,4,1],false),(0xf0f000000000,4,[1,3,0],true),(0xff000000ff00,7,[0,2,1,5],false),(0xf0000000f000000,4,[1,5,0],true),(0xff00ff00,5,[1,2,4,0],false),(0xff00ff0000000000,4,[0,2,4,1],false),(0xffff,5,[1,3,2,0],false),(0xffff000000000000,5,[2,0,3,1],false)]
theorem n117_Z_ok : ∀ s ∈ n117_Z, SliceProp true n117_R n117_T s := by
  simp only [n117_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n117_s0
  · exact n117_s1
  · exact n117_s2
  · exact n117_s3
  · exact n117_s4
  · exact n117_s5
  · exact n117_s6
  · exact n117_s7
  · exact n117_s8
  · exact n117_s9
  · exact n117_s10
  · exact n117_s11
  · exact n117_s12
  · exact n117_s13
  · exact n117_s14
  · exact n117_s15
  · exact n117_s16
  · exact n117_s17
  · exact n117_s18
  · exact n117_s19
  · exact n117_s20
  · exact n117_s21
  · exact n117_s22
  · exact n117_s23
  · exact n117_s24
  · exact n117_s25
  · exact n117_s26
  · exact n117_s27
  · exact n117_s28
  · exact n117_s29
  · exact n117_s30
  · exact n117_s31
  · exact n117_s32
  · exact n117_s33
  · exact n117_s34
  · exact n117_s35
  · exact n117_s36
  · exact n117_s37
  · exact n117_s38
def n117_C : List (Nat × List (Nat × Nat × Nat)) := [(10,[]),(16,[]),(18,[]),(21,[]),(3,[]),(31,[]),(5,[]),(8,[]),(36,[]),(20,[]),(28,[]),(30,[]),(38,[]),(15,[]),(1,[]),(2,[]),(0,[(3,0,1)]),(0,[(0,1,2)]),(23,[]),(35,[]),(0,[(2,2,4)]),(0,[]),(4,[]),(26,[]),(9,[]),(14,[]),(17,[]),(29,[]),(27,[]),(11,[(2,1,2)]),(26,[(0,0,2)]),(19,[]),(22,[]),(25,[]),(11,[]),(0,[(1,0,1)]),(3,[(1,0,1)]),(23,[(1,1,2)]),(17,[(1,1,2)]),(3,[(3,0,1)]),(17,[(3,1,2)]),(23,[(3,1,2)]),(3,[(0,1,2)]),(15,[(0,0,3)]),(34,[]),(23,[(0,0,2)]),(3,[(0,1,2),(1,0,4)]),(8,[(1,2,3)]),(18,[(1,1,2)]),(36,[(1,1,2)]),(30,[(0,0,3)]),(23,[(0,0,2),(1,1,4)]),(6,[]),(35,[(1,1,2)]),(0,[(0,1,2),(1,0,5)]),(35,[(0,0,3),(1,1,2)]),(14,[(0,1,2),(1,0,4)]),(17,[(1,1,2),(3,0,4)]),(20,[(2,1,3),(2,2,4)]),(8,[(1,2,3),(3,1,4)]),(1,[(0,0,1)]),(6,[(0,1,2)]),(17,[(1,1,2),(0,0,4)]),(20,[(2,1,3)]),(15,[(2,0,3)]),(23,[(2,0,2)]),(0,[(3,1,2)]),(3,[(3,1,2)]),(15,[(2,0,1)]),(3,[(2,2,3)]),(13,[]),(19,[(2,0,1)]),(11,[(2,1,3)]),(26,[(2,0,2)]),(4,[(2,0,3)]),(25,[(1,1,2)]),(23,[(1,1,3)]),(23,[(1,1,3),(1,1,2)]),(0,[(0,2,3)]),(7,[]),(20,[(0,0,2)]),(23,[(2,0,3)]),(11,[(0,1,2)]),(2,[(2,1,3)]),(27,[(3,0,2)]),(26,[(2,0,2),(0,2,3)]),(10,[(0,2,3)]),(25,[(2,0,1)]),(32,[(3,0,2)]),(30,[(3,1,2)]),(26,[(2,0,2),(3,2,3)]),(20,[(2,0,1)]),(1,[(3,2,3)]),(23,[(3,1,3)]),(23,[(0,0,3)]),(28,[(2,1,2)]),(34,[(3,0,2)]),(33,[(2,0,2)]),(9,[(0,1,3)]),(25,[(2,0,2)]),(37,[(3,0,3)]),(29,[(3,2,3)]),(23,[(3,2,3)]),(12,[]),(0,[(0,3,4)]),(11,[(0,2,3)]),(0,[(0,3,4),(1,0,1)]),(0,[(3,0,1),(0,3,4)]),(25,[(3,1,2)]),(35,[(3,0,3)]),(25,[(0,2,3)]),(25,[(0,2,3),(1,1,4)]),(35,[(3,0,3),(1,1,2)]),(25,[(3,2,3)]),(0,[(3,1,2),(0,3,4)]),(32,[]),(8,[(1,2,3),(0,0,4)]),(26,[(2,0,2),(2,1,4)]),(1,[(0,0,1),(3,2,3)]),(35,[(1,1,2),(0,0,4)]),(8,[(1,2,3),(0,1,4)]),(20,[(0,1,3)]),(26,[(0,1,3),(2,0,2)]),(26,[(2,0,2),(0,1,3)]),(26,[(2,0,2),(2,1,3)]),(1,[(3,2,3),(0,0,1)]),(26,[(2,1,3),(2,0,2)]),(3,[(0,2,3)]),(37,[]),(20,[(0,2,3)]),(0,[(0,2,4)]),(11,[(0,1,3)]),(20,[(2,2,3)]),(26,[(1,0,2)]),(26,[(0,2,3)]),(26,[(0,2,3),(2,0,4)]),(26,[(3,2,3)]),(26,[(2,0,3)]),(26,[(0,0,3)]),(15,[(0,0,2)]),(26,[(3,2,3),(2,0,4)]),(33,[]),(33,[(0,2,3)]),(9,[(3,1,3)]),(33,[(3,2,3)]),(14,[(1,0,1)]),(35,[(3,1,2)]),(14,[(3,0,1)]),(35,[(1,1,2),(3,0,4)]),(30,[(2,0,3)]),(26,[(2,0,3),(1,2,4)]),(5,[(2,0,3)]),(17,[(3,0,3)]),(26,[(0,2,3),(2,0,3)]),(15,[(3,1,2)]),(19,[(3,1,3)]),(17,[(3,0,3),(1,1,2)]),(26,[(2,0,3),(0,2,3)]),(15,[(0,1,2)]),(17,[(0,0,3)]),(17,[(1,1,2),(0,0,3)]),(17,[(1,1,2),(3,0,3)]),(38,[(1,0,2)]),(23,[(0,1,3)]),(0,[(3,0,3)]),(23,[(3,0,3)]),(0,[(3,1,3)]),(8,[(3,2,3)]),(5,[(0,0,3)]),(0,[(0,3,4),(2,2,5)]),(26,[(0,2,3),(2,1,4)]),(26,[(2,1,2),(0,2,3)]),(30,[(3,1,3)]),(26,[(0,2,3),(2,1,3)]),(5,[(3,2,3)]),(15,[(3,1,3)]),(26,[(2,1,3),(0,2,3)]),(0,[(0,3,4),(3,1,2)]),(26,[(1,2,3)]),(14,[(0,1,2)]),(26,[(2,2,3)]),(0,[(2,3,4)]),(0,[(2,3,4),(1,0,1)]),(0,[(2,3,4),(3,0,1)]),(14,[(3,1,2)]),(24,[]),(26,[(3,2,3),(2,1,4)]),(26,[(2,1,2),(3,2,3)]),(26,[(3,2,3),(2,1,3)]),(26,[(2,1,3),(3,2,3)]),(0,[(1,0,1),(0,3,5)]),(26,[(0,1,2)]),(26,[(2,1,2)]),(33,[(2,1,2)]),(0,[(1,0,1),(0,4,5)]),(26,[(0,1,3)]),(0,[(1,0,1),(3,4,5)]),(26,[(2,1,3)]),(26,[(0,1,2),(2,0,4)]),(38,[(2,1,3)]),(26,[(0,1,2),(2,1,2)]),(26,[(2,1,2),(0,1,2)]),(0,[(1,0,1),(3,3,5)]),(26,[(2,1,2),(0,3,4)]),(26,[(2,1,2),(2,3,4)]),(26,[(0,1,3),(2,1,3)]),(26,[(2,1,3),(1,2,4)]),(26,[(2,1,3),(2,2,4)]),(0,[(1,0,4)]),(0,[(3,0,4)]),(26,[(0,0,1)]),(8,[(1,2,3),(3,0,4)]),(28,[(0,0,3)]),(37,[(0,0,2),(2,3,4)]),(1,[(1,2,3)]),(26,[(2,1,2),(2,0,4)]),(1,[(0,0,1),(2,3,4)]),(33,[(2,0,3)]),(0,[(1,1,4)]),(0,[(3,1,4)])]
def n117_t : Tabs := (n117_C.map (mkCut true n117_Z),[],[[]],[4,6,7,9,11,12,14,15,20,22,23,24,26,27,28,30,31,36,38,39,41,43,44,45,52,54,55,56,57,60,61],[0,1,2,3,5,8,10,13,16,17,18,19,21,25,29,32,33,34,35,37,40,42,46,47,48,49,50,51,53,58,59,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_tp : TabsP true n117_R n117_T n117_t :=
  mkTabsP (cutsGood n117_Z_ok (by decide +kernel)) (by decide +kernel)
def n117_PM : List Nat := [16,64,0x80,0x200,0x800,0x1000,0x4000,0x8000,0x100000,0x400000,0x800000,0x1000000,0x4000000,0x8000000,0x10000000,0x40000000,0x80000000,0x1000000000,0x4000000000,0x8000000000,0x20000000000,0x80000000000,0x100000000000,0x200000000000,0x10000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x1000000000000000,0x2000000000000000]
def n117_QM : List Nat := [1,2,4,8,32,0x100,0x400,0x2000,0x10000,0x20000,0x40000,0x80000,0x200000,0x2000000,0x20000000,0x100000000,0x200000000,0x400000000,0x800000000,0x2000000000,0x10000000000,0x40000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x20000000000000,0x400000000000000,0x800000000000000,0x4000000000000000,0x8000000000000000]
def n117_C16 := toC16 n117_t.cuts
def n117_K16 := toC16 (n117_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_cfg : DagCfg true n117_R n117_T n117_E n117_t 220 220 8589934591 31 33 8589934592 0x40000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n117_PM n117_QM n117_C16 n117_K16 := mkDagCfg n117_B n117_tp (by decide +kernel)
def n117_d2_0 : List (List Nat) := [[w91,w108,w144]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l2_0 : LevelN true n117_T 2 n117_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n117_cfg (LevelN_nil true n117_T 1) rfl rfl (by decide +kernel)
def n117_d2 : List (List Nat) := n117_d2_0
theorem n117_l2 : LevelN true n117_T 2 n117_d2 := n117_l2_0
def n117_x2 := toC16 n117_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_len2 : 1 = n117_d2.length := by decide +kernel
def n117_d3_0 : List (List Nat) := [[w42,w127,w144,w174],[w92,w127,w144,w174],[w100,w110,w144,w174],[w91,w127,w144,w174],[w100,w108,w144,w174],[w3,w92,w110,w144],[w37,w91,w108,w185],[w42,w49,w174,w185],[w42,w115,w144,w174],[w42,w52,w174,w185],[w53,w94,w174,w185],[w53,w93,w174,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l3_0 : LevelN true n117_T 3 n117_d3_0 :=
  levelStep_fast (nl := 1) (nx := n117_x2) (hintWords 256 8 [0x3ddcdcdc]) n117_cfg n117_l2 n117_len2 rfl (by decide +kernel)
def n117_d3_1 : List (List Nat) := [[w13,w127,w174,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l3_1 : LevelN true n117_T 3 n117_d3_1 :=
  levelStep_fast (nl := 1) (nx := n117_x2) (hintWords 2 64 []) n117_cfg n117_l2 n117_len2 rfl (by decide +kernel)
def n117_d3 : List (List Nat) := (n117_d3_0 ++ n117_d3_1)
theorem n117_l3 : LevelN true n117_T 3 n117_d3 := (LevelN_append n117_l3_0 n117_l3_1)
def n117_x3 := toC16 n117_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_len3 : 13 = n117_d3.length := by decide +kernel
def n117_d4_0 : List (List Nat) := [[w71,w100,w127,w174,w185],[w49,w78,w100,w174,w185],[w3,w42,w127,w144,w177],[w100,w127,w144,w174,w177],[w100,w127,w144,w174],[w3,w92,w127,w144,w177],[w3,w100,w110,w144,w177],[w100,w127,w140,w174,w185],[w37,w91,w127,w174,w185],[w37,w100,w108,w174,w185],[w100,w109,w127,w174,w185],[w100,w107,w127,w173,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l4_0 : LevelN true n117_T 4 n117_d4_0 :=
  levelStep_fast (nl := 13) (nx := n117_x3) (hintWords 256 8 [0x763d3a3ade3ddddc,0xdd3ae03a3d3ddfdc,0xe2e0e2df31e1dee1,49]) n117_cfg n117_l3 n117_len3 rfl (by decide +kernel)
def n117_d4_1 : List (List Nat) := [[w42,w127,w174,w185],[w53,w100,w115,w174],[w52,w100,w127,w174,w185],[w100,w115,w174,w183,w185],[w49,w100,w115,w174,w185],[w3,w42,w115,w144,w177],[w42,w115,w174,w185],[w100,w115,w174,w182,w185],[w52,w100,w115,w174,w185],[w100,w113,w127,w174,w185],[w53,w100,w108,w174,w185],[w20,w53,w100,w174,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l4_1 : LevelN true n117_T 4 n117_d4_1 :=
  levelStep_fast (nl := 13) (nx := n117_x3) (hintWords 256 8 [0x7d39e339dc76393d,0xe3393939393a3a3d,0xe539e476393d34e4,0xe63d3a3ae5397d39]) n117_cfg n117_l3 n117_len3 rfl (by decide +kernel)
def n117_d4_2 : List (List Nat) := [[w53,w100,w174,w179,w185],[w53,w100,w113,w174,w185],[w91,w100,w108,w127,w185],[w20,w91,w100,w127,w185],[w16,w100,w108,w127,w185],[w44,w100,w127,w174,w185],[w62,w100,w127,w174,w185],[w96,w100,w127,w174,w185],[w100,w127,w174,w181,w185],[w94,w100,w127,w174,w185],[w94,w127,w174,w185],[w100,w127,w174,w178,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l4_2 : LevelN true n117_T 4 n117_d4_2 :=
  levelStep_fast (nl := 13) (nx := n117_x3) (hintWords 256 8 [0x393a3be23b3a3de7,0xe63931313a39e83b,0x393a]) n117_cfg n117_l3 n117_len3 rfl (by decide +kernel)
def n117_d4_3 : List (List Nat) := [[w83,w100,w127,w174,w185],[w100,w127,w136,w174,w185],[w18,w127,w174,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l4_3 : LevelN true n117_T 4 n117_d4_3 :=
  levelStep_fast (nl := 13) (nx := n117_x3) (hintWords 256 8 [0xd8d83a39]) n117_cfg n117_l3 n117_len3 rfl (by decide +kernel)
def n117_d4 : List (List Nat) := ((n117_d4_0 ++ n117_d4_1) ++ (n117_d4_2 ++ n117_d4_3))
theorem n117_l4 : LevelN true n117_T 4 n117_d4 := (LevelN_append (LevelN_append n117_l4_0 n117_l4_1) (LevelN_append n117_l4_2 n117_l4_3))
def n117_x4 := toC16 n117_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_len4 : 39 = n117_d4.length := by decide +kernel
def n117_d5_0 : List (List Nat) := [[w78,w100,w127,w174,w185],[w100,w122,w144,w177,w185,w195],[w42,w127,w144,w177,w185,w195],[w3,w100,w127,w144,w177],[w37,w100,w127,w174,w185],[w53,w100,w102,w177,w185,w195],[w100,w127,w143,w177,w185,w195],[w80,w100,w127,w177,w185,w195],[w81,w100,w122,w177,w185,w195],[w100,w122,w127,w174,w185],[w77,w100,w127,w177,w185,w195],[w56,w100,w106,w153,w177,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l5_0 : LevelN true n117_T 5 n117_d5_0 :=
  levelStep_fast (nl := 39) (nx := n117_x4) (hintWords 256 8 [0xdc3131393b3b3a39,0x3b39393b3d393c39,0x2b6f6f2b3d39dd39,0x3f6f3f6f6fde5b74,0x343fe0df6f6f6f32,0x3fe23f3434e1de5c,0xe331313a3b3b3939,0xe03d3a3a3c3c3a3a,0x7d7d3de4393b3b39,0x306f2b333a3d3ae5,0x6f393b6f3b392e31,0x3c396f3131393131,0x306f3931316f39]) n117_cfg n117_l4 n117_len4 rfl (by decide +kernel)
def n117_d5_1 : List (List Nat) := [[w41,w100,w127,w177,w185,w195],[w58,w100,w127,w174,w185],[w100,w127,w173,w185],[w42,w53,w177,w185,w195],[w3,w42,w127,w177,w185],[w3,w53,w100,w115,w177],[w100,w115,w127,w174,w185],[w36,w42,w115,w177,w185,w195],[w42,w115,w144,w177,w185,w195],[w3,w42,w115,w177,w185],[w100,w115,w174,w185],[w53,w100,w127,w174,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l5_1 : LevelN true n117_T 5 n117_d5_1 :=
  levelStep_fast (nl := 39) (nx := n117_x4) (hintWords 256 8 [0x31383b3b3a313074,0x3a3c3ae631313a31,0x3d3a7331313a3873,0x3c3b31313d3b6f3b,0x3c6f3131e73b3c3b,0xd4313c3c3c3c3c3c,0x2b26265b2e745c31,0x585c5c2626d55b2b,0x3e33e83958393939,0x5c393939de5c3934,0x396f3939393f3f39,0x393939393f3f34e9,0x393be8393d3d393b,0x3939393d3c393d3d,0x39eb393a39ea3131,0x34e93c39393c39ec,0x393958ed5b74742e,0x39343e33ee395839,0x3d395c393939ed5c,0x3d3d3d3d39ee3d3d,0xef393d3c3c3c3c3c,0x3c393c3ce93cf039,0x3a3a3a3d3b3b3a3c,0x3a3a3d3939f13131,0xe93c393af33af23d,0x3c393a]) n117_cfg n117_l4 n117_len4 rfl (by decide +kernel)
def n117_d5_2 : List (List Nat) := [[w81,w100,w134,w177,w185,w195],[w53,w100,w174,w185],[w100,w108,w127,w174,w185,w195],[w100,w127,w130,w174,w185],[w100,w124,w127,w174,w185],[w3,w100,w108,w127,w174,w185],[w91,w100,w127,w174,w185],[w16,w100,w127,w174,w185],[w100,w108,w127,w174,w185],[w100,w127,w174,w183,w185],[w20,w100,w127,w174,w185],[w49,w100,w127,w174,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l5_2 : LevelN true n117_T 5 n117_d5_2 :=
  levelStep_fast (nl := 39) (nx := n117_x4) (hintWords 512 7 [0x3d0743d1d0f4742e,0xf47a3c748f1ea3a,0xf0783c1e0f07a3d,0xd462311c8f0783c,0xc4763a1d8e07438,0xc4723a398c46231,0xe474391d1cc7431,0xc4626f1c8ecde3b,0xe474391d0c46239,0xc59c6f1c8c4626f,0xec76391d0e87231,0xedc83d1eb507635,0x3ddec3d1e8ec6231,0xc47a311e8f47a3d,0xf06231188e4623a,0x360623b188c47a31,0xc47a3d1e8c5f0d8,0x3d9ca391dbe47639,0xf0723a1c8c462f8,0xe47231188e5f439,0xc4723b188c5f6f2,0xc474eb188e86231,0xc462311e0c5f831,0xc5fcfd188c47a3b,0x3fc623c188c46239,0xe46239188c462f7,0xc463001d8ec74f3,0x376023a1c8e87239,0xe9d8311c8c4723a]) n117_cfg n117_l4 n117_len4 rfl (by decide +kernel)
def n117_d5_3 : List (List Nat) := [[w100,w127,w171,w174,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l5_3 : LevelN true n117_T 5 n117_d5_3 :=
  levelStep_fast (nl := 39) (nx := n117_x4) (hintWords 512 7 [0x4086a3d1e8d47635,0xe8723a1c8f47a3b,0xc462316a350783c,0xc5a878]) n117_cfg n117_l4 n117_len4 rfl (by decide +kernel)
def n117_d5 : List (List Nat) := ((n117_d5_0 ++ n117_d5_1) ++ (n117_d5_2 ++ n117_d5_3))
theorem n117_l5 : LevelN true n117_T 5 n117_d5 := (LevelN_append (LevelN_append n117_l5_0 n117_l5_1) (LevelN_append n117_l5_2 n117_l5_3))
def n117_x5 := toC16 n117_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_len5 : 37 = n117_d5.length := by decide +kernel
def n117_d6_0 : List (List Nat) := [[w73,w100,w127,w177,w185,w195],[w53,w78,w100,w177,w185,w195],[w3,w78,w100,w127,w177,w185],[w37,w100,w122,w177,w185,w195],[w100,w127,w144,w177,w185,w195],[w10,w37,w127,w177,w185,w195],[w37,w100,w115,w177,w185,w195],[w37,w100,w127,w177,w184,w185],[w3,w37,w100,w127,w177,w185],[w53,w99,w100,w177,w185,w195],[w0,w100,w122,w127,w177,w185],[w38,w100,w127,w177,w185,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l6_0 : LevelN true n117_T 6 n117_d6_0 :=
  levelStep_fast (nl := 37) (nx := n117_x5) (hintWords 256 8 [0x2e302e2e2e2e2e30,0x2e2630302e2e0930,0x2e2e2e3231312e2b,0x2e2e26262e2e262e,0x2e2e343326262e26,0x372e2b2e262e2e2e,0x2e262e3030263030,0x26262e262e262e26,0x3938393138313433,0x393e33dc39383939,0x39393131393b3b3f,0x393b39393b34390e,0x926092b2b343939,0x262e2e31303130dd,0x2626266f70585826,0x746f70262630306f,0x2e26de265c2e2b74,0x342b5c345c343475,0x34097574302b3026,0x307509dd09093030,0x3231313230307530,0x6f346f3475753475,0x5b2b5b2b26265cdf,0x5c5c2e2e545c2b5c,0x5b545c5b5b5b2f2f,0x5c5c54545b585b5c,0x2674742626092b2b,0x7709330934090e09,0x5c26262e262f262e,0x267026303026265c,0x7978783e3e343326,0x79327933797a7878,0x7b3e78783e34790e,0x7079335c5c333334,0x313f6f7b33793379,0x6f6f3f6f6f3f316f,0x3939796fe07c6f6f,0x3f3f7e31313f3b3b,0x3b39df343f3f0e0e,0x3f7e5c5c347e393b,0x77339430e1303f34,0x943030946f949473,0x942e2e2e73940e94,0xa032739494942e94,0xa1a1303130312e2e,0x31316f9c2e2e736f,0x2b2b6f9c6f9c9c9c,0x263030262b303031,0x9313130e20e0e6f,0x3232585826262b2b,0x6f3526266f26]) n117_cfg n117_l5 n117_len5 rfl (by decide +kernel)
def n117_d6_1 : List (List Nat) := [[w97,w100,w122,w127,w177,w185,w195],[w54,w100,w127,w177,w185,w195],[w53,w100,w122,w177,w185,w195],[w3,w100,w122,w127,w177,w185],[w79,w100,w127,w177,w185,w195],[w56,w100,w121,w153,w177,w195],[w100,w117,w127,w177,w185,w195],[w58,w97,w100,w127,w177,w185,w195],[w3,w58,w100,w127,w177,w185],[w39,w127,w160,w177,w194,w195],[w39,w120,w160,w177,w194,w195],[w100,w133,w177,w185,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l6_1 : LevelN true n117_T 6 n117_d6_1 :=
  levelStep_fast (nl := 37) (nx := n117_x5) (hintWords 256 8 [0x6f32092b2b6f6f2b,0x6f303126e32e2e6f,0x2b263030262b0930,0x90e316f31303f2b,0x2b26262b6f356f26,0x352626262635266f,0x2609e409326f3532,0x2e26313031302b2b,0x263030266f942e6f,0x262630306f260e26,0x3031396f386f6f94,0x32e5396f39393031,0x316f393b6f3b393e,0x390e393931313931,0x30302e30306f396f,0xe2ee62e3030352e,0x3230302e31312b2e,0x3535352e2e2e332e,0xe701010101010038,0xe60cac0130200320,0x332e2e09332ee82e,0x30352b300930262b,0x73312b3930303530,0x909303033260e31,0x3235353535390939,0x26e6303430327335,0x352b312b313f6f30,0x3b3f7932e9356f35,0x3531313f3131383b,0x3f333f33733f0e3f,0xd0000002000,0x2626200d0000200d,0x544d00540000,0x200d00000d002000,0x2626200d0020,0x302e0000544d0054,0x2e0e2e3030d32e30,0x30302e6f2e732e0e,0x930093026093030,0x300e300e30093009,0xe0e301c6f301c1c,0xe0e0e0e]) n117_cfg n117_l5 n117_len5 rfl (by decide +kernel)
def n117_d6_2 : List (List Nat) := [[w100,w119,w177,w185,w195],[w100,w127,w177,w185,w196],[w100,w127,w177,w185,w188],[w42,w100,w127,w177,w185,w195],[w42,w127,w177,w185,w195],[w53,w100,w115,w177,w185,w195],[w53,w100,w115,w177,w195],[w3,w100,w115,w127,w177,w185],[w115,w149,w177,w185,w195],[w42,w100,w115,w177,w185,w195],[w42,w115,w177,w185,w195],[w100,w115,w177,w184,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l6_2 : LevelN true n117_T 6 n117_d6_2 :=
  levelStep_fast (nl := 37) (nx := n117_x5) (hintWords 256 8 [0x747474262626742b,0x7433740e740e7474,0x262b2674742b7433,0x262b262b09267426,0x2674262674267426,0xe0e0e0e0e0e7426,0x3b31313b3b6f3b34,0x3b3131733b0e3b0e,0xe0e0e0e6f31311c,0x310e6f31316f0e0e,0x3131ea731c31310e,0xe3131350e1c311c,0x787878783378330e,0x357832780e780e78,0xe0e0e3578783578,0x35323535320e0e0e,0x3535783532783578,0x2b780e3535353278,0x262b263030742b2b,0x92f2e3026303026,0x3426742b32313132,0x34262626262b7426,0x2633333333345c5c,0x3326263326342626,0x26262b2634262b34,0x33de5c5c5b262626,0x262b26262b333333,0x2beb262b26262b26,0x26262633262b2626,0x332626262626262b,0x7474095cec335c33,0x933092674742634,0xeb263434262e2677,0x3030262e0e2e342e,0x26302694266f2626,0xe0e33330e262630,0x262e302e300eed6f,0x930303030302609,0x2e2626262e2b0930,0x2e6f2e332e303026,0x262b262b2630302b,0x7331302626302626,0x3939397373393931,0x393b393e33ee3973,0x3434393bec393434,0x3131393939340e39,0x39393939393f3939,0x342626ed0e39390e,0x2b3426262674742b,0x2674743474262b26,0x74333374d6743474,0x2674267426743433,0xd633337426267426,0x2674742b2bd63433,0x77340e7409267474,0x743426742b773333,0x5c5c34262626262b,0x2626263333333334,0x2634332626332634,0x5cef262626262634,0x262b33333333f05c,0x2beb262626262b26,0x26262633262b2626,0x332626262626262b,0x33333e5cf1335c33,0x771c3e3e1c3e3333,0x3e0e0e0e0e773333,0xe773e333e3e3e3e,0x3e1c773e33770e33,0xe330e3e0e3e0e]) n117_cfg n117_l5 n117_len5 rfl (by decide +kernel)
def n117_d6_3 : List (List Nat) := [[w3,w100,w115,w177,w185],[w100,w127,w177,w185,w189],[w4,w100,w127,w177,w185],[w100,w127,w177,w185,w197],[w100,w127,w177,w185,w187],[w81,w100,w127,w177,w185,w195],[w53,w100,w127,w177,w184,w185],[w3,w53,w100,w127,w177,w185],[w53,w81,w100,w177,w185,w195],[w53,w100,w134,w177,w185,w195],[w53,w100,w177,w184,w185],[w3,w53,w100,w177,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l6_3 : LevelN true n117_T 6 n117_d6_3 :=
  levelStep_fast (nl := 37) (nx := n117_x5) (hintWords 256 8 [0x3973733973737373,0x1c731c391c391c1c,0x343434390e330ef2,0xe0e1c39391c39f1,0x39393939340e0e0e,0x2e390e390e0eed0e,0xe2e3030352e3030,0x302e352e322e0e2e,0x303e300e3e303030,0x353035303e303e09,0x3230353530353230,0x312e313e0e353535,0x301c313930303173,0xe310e0e311c3130,0x30301c2e30302e35,0x3030302e0e2e0e2e,0xe093039300e3930,0x262b26262b300e30,0x330e0e0e0e263131,0x2b2631312b333131,0x31312b0e262b2626,0x3126313126312626,0xe3131350e312631,0x2626262b26262b0e,0x3535320e0e0e0e26,0x26262b262b262b32,0x26262b262b0e262b,0x26262626262b2626,0x30790e3535353226,0x2e2e3009302e2e30,0x2e2f2e2b2e3030d7,0x2e30302e2e313132,0x2ee42e342ed72e34,0x347878793434d7d7,0x33791c7878797979,0x337979333e3e3e79,0x7933799479947933,0x1c330e3e79330e3e,0x3f6f3f316f313f6f,0x6ff31c6f6f6f6f3f,0x3f3f3f343b3b3f79,0x3f3f3439391c3131,0xed0e393f1c3f1c34,0x302e302e2e0e393f,0x30f42e342ed72e2e,0xe2e262e3030d730,0xd72e342e6f2e942e,0x99409f4093434d7,0x6f2e940930943077,0x26943030946f942e,0x94949430306f940e,0x799479347934796f,0xe330e947973791c,0x947373941c94941c,0x94941c940e0e0e0e,0x730e940e940e941c,0x6f736f3f6f6f3f0e,0x731c6f1c1c1c6f73,0x3f343f0e730ef51c,0xeed0e1c3f1c3f34,0xe0e0e0e1c1c1c1c,0xe0e0e0e]) n117_cfg n117_l5 n117_len5 rfl (by decide +kernel)
def n117_d6_4 : List (List Nat) := [[w3,w100,w127,w177,w184],[w100,w126,w177,w185,w195],[w60,w100,w177,w185,w195],[w100,w127,w174,w185,w195],[w3,w100,w127,w130,w177,w185],[w3,w100,w124,w127,w177,w185],[w3,w100,w127,w174,w185],[w100,w127,w174,w185],[w100,w135,w177,w185,w195],[w100,w116,w177,w185,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l6_4 : LevelN true n117_T 6 n117_d6_4 :=
  levelStep_fast (nl := 37) (nx := n117_x5) (hintWords 512 7 [0xc4de31398c4e631,0x1cc62311a8c4626f,0xccde6f198d41c35,0xd46a321a8c46235,0xd46435188c46a32,0xac6235188c86435,0x986231130ac4c26,0xc46277070381c0e,0x985626188c45677,0xc4622b048985626,0x986231130c44c26,0xc41c77188986231,0xb8602e181dc1c31,0x241230180c06030,0x246031180981230,0x385c0e170c0601c,0xc01c2e188c5282e,0x7062300e0c4600e,0x2501c31188392830,0xc462381e9bcde38,0xe06a731e0f0e63d,0x3d87a35398c4e631,0xf07873399bc6231,0xc4e631728d4e66f,0xc478311aba46a73,0xc47831398c58a31,0x1cc623c189cc6a1c,0xe472311c8c47835,0x1bdeece379bcde39,0xec7e3b1c0fc7079,0xc462ce1f9cc6231,0xe0de3f1c8fce63f,0xe472311c8c4723f,0xe47c6f7c0e4de39,0xc4626f1c8ecde3b,0xe47e391c8c46239,0xf4e673189bc726f,0x1bce6311c1cce631,0x7062f8379cc62f7,0x1bcde38399cce61c,0xf0e63d188c4703d,0x1ccde3118be4e63c,0xc4e673378f07873,0x3e87ae01eb70623c,0xf4783c1e8f5f63d,0xf1e4ee7fbf9fafc,0x314783c803d5e63c,0xc06035170c0602e,0xb8642e070b81c2e,0x246030180c05c35,0xc01209180246026,0xc86035180d46009,0xd464301a8d46035,0x984c2b190386a35,0x381c26130984c2b,0xac64351a8c81c0e,0xac4c26158985626,0x984c2b130ac1226,0x984c26130ac4c26,0x386a351a8c84c26,50]) n117_cfg n117_l5 n117_len5 rfl (by decide +kernel)
def n117_d6 : List (List Nat) := ((n117_d6_0 ++ n117_d6_1) ++ (n117_d6_2 ++ (n117_d6_3 ++ n117_d6_4)))
theorem n117_l6 : LevelN true n117_T 6 n117_d6 := (LevelN_append (LevelN_append n117_l6_0 n117_l6_1) (LevelN_append n117_l6_2 (LevelN_append n117_l6_3 n117_l6_4)))
def n117_x6 := toC16 n117_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_len6 : 58 = n117_d6.length := by decide +kernel
def n117_d7_0 : List (List Nat) := [[w78,w100,w127,w177,w185,w195],[w37,w100,w127,w159,w177,w194,w195],[w100,w127,w159,w177,w194,w195],[w37,w92,w127,w142,w153,w191,w195],[w25,w37,w122,w153,w177,w191,w195],[w25,w37,w58,w153,w177,w191,w195],[w37,w92,w122,w153,w177,w191,w195],[w37,w58,w92,w153,w177,w191,w195],[w6,w37,w122,w153,w177,w191,w195],[w37,w100,w122,w153,w177,w194,w195],[w31,w37,w100,w122,w153,w177,w195],[w37,w100,w122,w153,w170,w177,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_0 : LevelN true n117_T 7 n117_d7_0 :=
  levelStep_fast (nl := 58) (nx := n117_x6) (hintWords 256 8 [0x262b2f2f2e09262e,0x262b262e2f2f2f2e,0x262bdc2e262b0e2e,0x2f2e352e262b332e,0x2f2e2f2f2e262e26,0x332e332e362e362e,0x2b262e2f2e262b2e,0x2e262bdd2e2b2e26,0x262f262f26332e2b,0x3333332f26262f26,0x100000033de33,0x49001c000601,0x4b004b000000,0x240000010100,0x130014b00000149,0x4b4900490000,0x100240020000100,0x24002400,0x101010124002400,0xe20010d010d,0xe01010d010d0e01,0xe010e2f012f,0x1c0e0e010e010909,0x4b4b1c4d0e0e0000,0xe0e000e0e4d1c,0x4900020002000000,0x246020200000000,0x4040606030d5000,0xd460d4603035546,0xd0d0101570d5656,0x120010146595558,0x20205a2001200101,0x5a01010101010101,0x4659205b01010d01,0x5656461a1a46030d,0x303040446580707,0x555502021a1a5656,0x20202021a1a1a1a,0x202200202020202,0x22020581a020202,0x202020250202020,0x620303580303030d,0x5656090303090303,0x903200303036303,0xd4b030346640309,0x5560556694b0d4b,0x3036a550d0d2424,0x1014b0d4b0d5656,0x4b596955090d0d26,0x55090d0909094b59,0x50105010d090d0d,0x6c596b550d0d2727,0x2b2b6c5901016c0d,0x2a2a080208021a09,0x6e6d1a1a09095858,0x9df095502021a1a,0x1a1a1a0909]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7_1 : List (List Nat) := [[w8,w37,w100,w122,w153,w177,w195],[w37,w100,w112,w153,w177,w191,w195],[w37,w58,w100,w153,w177,w194,w195],[w8,w37,w58,w100,w153,w177,w195],[w37,w100,w127,w177,w185,w195],[w25,w38,w127,w153,w177,w191,w195],[w38,w92,w127,w153,w177,w191,w195],[w76,w100,w127,w153,w177,w191,w195],[w6,w38,w127,w153,w177,w191,w195],[w99,w100,w127,w177,w185,w195],[w100,w111,w127,w153,w177,w191,w195],[w100,w127,w128,w153,w177,w194,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_1 : LevelN true n117_T 7 n117_d7_1 :=
  levelStep_fast (nl := 58) (nx := n117_x6) (hintWords 256 8 [0x3031a0969550303,0x4343085608561a71,0x1a1a56561a1a5572,0x20204021a1a0202,0x5a04020402020202,0xd02010109040202,0x59020202095a0202,0x101060101020212,0x501200101012001,0x5a01010120010101,0x242001010d012001,0x205a200101302020,0x205a202020204b59,0x202020702020220,0x220020202080220,0x220431a02020202,0x2f3026262e020202,0x302f302f3009302f,0x909300e09093049,0x9093073090930e0,0x262f2e2f30262e35,0x2e36362e3030492f,0x2e6f2e332ee13636,0xe226093030304930,0x2630df2609302630,0x4933303430490930,0x6f6fe33330496f30,0x6000033e4,0x8700040003,0x100000000010b,0x70000460b00580d,0x200060000020000,0x400005803000000,0x1a87000b000000,0x300010000001a1a,0x40001000e00,0x20d0005000000,0x131300138c002020,0x58030000000d0000,0x30b000000620000,0x1f1f000000000000,0x2632733535468000,0x3532263509320935,0x353235352f2f2f2f,0x2f2f383535320e35,0x2f2f2f2f332f332f,0x352f2f2f732f362f,0x352f2f352f2f3535,0x3532e53333333333,0x2f352f3532333535,0x35322f35352f3532,0x300020032383535,0x201020001020204,0x20000090101010e,0x102070502020302,0x202020996020201,0x3000100000002,0x105010101012000,0x20012f0196010101,0x501010301010000,0x2096200101300106,0x20200c25]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7_2 : List (List Nat) := [[w8,w100,w127,w128,w153,w177,w195],[w100,w122,w127,w153,w176,w177,w191],[w0,w100,w122,w127,w153,w177,w194],[w0,w31,w100,w122,w127,w153,w177],[w0,w100,w122,w127,w153,w170,w177],[w0,w8,w100,w122,w127,w153,w177],[w0,w100,w127,w177,w185,w195],[w100,w127,w141,w153,w177,w191,w195],[w38,w100,w127,w153,w177,w194,w195],[w31,w38,w100,w127,w153,w177,w195],[w38,w100,w127,w153,w170,w177,w195],[w8,w38,w100,w127,w153,w177,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_2 : LevelN true n117_T 7 n117_d7_2 :=
  levelStep_fast (nl := 58) (nx := n117_x6) (hintWords 256 8 [0x220207320000200,0x30002000000,0x20e029708020202,0x202030202020202,0x987f7f0202020708,0x9808082020202067,0x21989898987f0404,0x9973980108040801,0x2020209898202099,0x2099200156015624,0x9a05055656202020,0x9a9a9c202020204b,0x527279e0b209d20,0x209b9b996c010501,0x56c9a27279d9b20,0x82a2a9f326c9a05,0x982a2a9898020802,0x73989808089b9b6e,0x202020209b9be69b,0x9820025602564320,0x5656202098202073,0x3135353598980808,0x31266f0931096f26,0x3189312f312f3173,0x3173730e310e7373,0x312f2f6f2f332f2f,0x35352f732f732f31,0x313133352f2f2f31,0x35736f336f73336f,0xa2317335733131e6,0x3531733131893131,0x2003573313173,0x101030103000004,0x9000001670e,0x1a87870205050b09,0x10000001a1a1a,0x2f0001000d0003,0x5000000000087,0x6a00000d03000b,0xd0d2600000b0000,0x900004b0b008700,0x1f00001f1f0a090a,0x10d0101050d0d87,0x187a7a76c010d0d,0x870d0d0d0d090505,0x82b2b6c0b0b0b6b,0x9a80e0ea82b0202,0x21a02021a091f1f,0x1f58582b2b090808,0xe71f8732321a1a1f,0x1a1a00001f1f,0x1a00008700000000,0xe00030002000000,0x8001a0002009700,0x1a00007203009500,0x1a1a9500]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7_3 : List (List Nat) := [[w57,w100,w127,w153,w177,w194,w195],[w56,w100,w122,w153,w177,w194,w195],[w5,w100,w122,w127,w153,w177,w194],[w100,w122,w127,w177,w185,w195],[w100,w127,w177,w185,w195,w198],[w1,w100,w127,w177,w185,w195],[w79,w100,w127,w153,w177,w194,w195],[w31,w79,w100,w127,w153,w177,w195],[w79,w100,w127,w153,w170,w177,w195],[w8,w79,w100,w127,w153,w177,w195],[w100,w121,w127,w153,w177,w191,w195],[w100,w121,w127,w153,w177,w194,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_3 : LevelN true n117_T 7 n117_d7_3 :=
  levelStep_fast (nl := 58) (nx := n117_x6) (hintWords 256 8 [0x300030300240300,0x4b010d0301030a01,0x1030303032f03,0x3694b03030a0503,0x303030d03032020,0xaa030d0d2603030b,0x3030b0b030c0b03,0x30103030303034b,0x2020030024000501,0x4b034b0301030d01,0xd26010103000003,0x3030cac03ab030d,0x105010303202020,0x300ae00030bad0c,0x503af0303034b03,0x30000034b034b03,0x3b003afaf390303,0x2f2be7262f26262b,0x26262bdf2626262b,0x3532387373e82626,0x2b26262b32e63535,0x2b26262f2b2f2626,0x26e926262b0e2626,0x262b262b262b0926,0x2b352626ea262b26,0x262b262626262626,0x3535322626262626,0x382e30302e32eb35,0x352e732e732e3030,0x302f30332e2e3131,0x26303030302f2e09,0x3526260930263033,0x7309093009302631,0x733130333130a230,0x3009302f30333030,0x93573313133352f,0x310e090930093033,0x2f312f2626312626,0x31263126262b3826,0x26263126312f312f,0x92631732626310e,0x263131262b26262b,0x3131333573737373,0x262b2631312b3573,0x2631262b73262b26,0x3131263126352626,0x3133353126313126,0x1000000357331,0x24000100240003,0x5000000000024,0x2000002400000124,0xb008c00270b3520,0x2709272709000091,0x2701018c09000009,0x8c010b2701270101,0x12705050d27a727,0x2930b2727270b01,0xe2aa82a02022a02,0x202132a092a092a,0x2a02022a08082b2a,0xec098c2a2a2a3209,0x131300000909,0x2a00008c0000,0x4300430003000200,0x4300080043000200,0x1313202043000002,0x2020202020002000,0x1000120010d0320,0x20200202b9010920,0x303010100060020,0x30101200a052000,0xb200909200b0320,0x202000200020090c,0x20010d0320202020,0x20ba010920010001,0x200003030101202f,0xed20010120200a05,0x20090b350b032003,0x200b0b200c0b20ba,32]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7_4 : List (List Nat) := [[w56,w58,w100,w153,w177,w194,w195],[w5,w58,w100,w127,w153,w177,w194],[w58,w100,w127,w177,w185,w195],[w39,w127,w153,w177,w194,w195],[w56,w100,w120,w153,w177,w195],[w39,w120,w153,w177,w194,w195],[w55,w56,w100,w153,w177,w194,w195],[w56,w100,w132,w153,w177,w194,w195],[w5,w100,w127,w153,w177,w193],[w100,w127,w131,w153,w177,w194,w195],[w5,w100,w127,w131,w153,w177,w194],[w5,w100,w123,w127,w153,w177,w194]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_4 : LevelN true n117_T 7 n117_d7_4 :=
  levelStep_fast (nl := 58) (nx := n117_x6) (hintWords 256 8 [0x10001010a010101,0x1010501200120,0x101010101000120,0x100000101bb011c,0x200101300301ed20,0x30320200cac20bb,0x200bbc0c03050305,0xb05050500202000,0x20bd201c200520,0xb35202020202000,0x2f2e093020bd203f,0x30090930ec2e2f30,0x3035302f302f3009,0x26ee0909300e0909,0x2e093030332e2626,0x2e732eef2e303035,0x303030302e352e32,0x2626093026303326,0x3530353526260930,0x3230353530353230,0xbe200032f0353535,0xd00f10d000d0300,0xc60026000d,0x320032500c70000,0x3c62003200d0320,0x200d03530300000d,0xd0d260d0d252003,0xd0d0d0d1f0d0d0d,0x252526530000c654,0xc70025c726c6c726,0xa03030103010053,0x1010d010d01010d,0x10301c8030103c8,0x1030d200d200303,0x2024202420012024,0xd030d2001242024,0x3c92003200d0301,0xd01260d01200320,0x2625250d010d010d,0xd000dbe2026c90c,0xc60026000d0d00f2,0x2500c70000000000,0x3200d0320032003,0x200d03530d03c620,0xd0d260d0d252003,0xd0d0d0d1f0d0d0d,0x252526530000c654,0xc70025c726c6c726,0x1200001010053,0xcb011c0101010101,0x120010301ed2001,0x101300101ac0120,0x4b20200cac20cb20,0x103010303030303,0x1202003002400ac,0x34b034b030103ac,0x9ac940101030000,0x503030cac03cc03,0x50c050c050c050c,0x350c05050b050b05,0x4b250a0a0acd0c05,0x3591050b0b05254b,0xb050b0b0b0b3435,0xb0b4b353525050b,0xb0b05350b050b0b,0xb0b0b0b050b0b05,0x10001200b0c0b0b,0x101012001012000,0x1ce010101010501,0x30101000020012f,0x10130010a050100,0x520200c2520ce20,0xcce0c0303030503,0x520002000202020,0xce050e2005202005,0x7320000020201c20,0x20202020ce203fce,0xccf0c0305030303,0x34b030300ae0003,0x34b030503af0303,0x390303030000034b,0x3cf03afaf]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7_5 : List (List Nat) := [[w97,w100,w127,w177,w185,w195],[w10,w100,w127,w177,w185,w195],[w100,w115,w127,w177,w185,w195],[w100,w115,w177,w185,w195],[w100,w127,w177,w185,w190,w195],[w11,w100,w127,w177,w185,w195],[w53,w100,w127,w177,w185,w195],[w53,w100,w177,w185,w195],[w100,w127,w177,w184,w185,w195],[w100,w127,w177,w184,w185],[w100,w127,w177,w185,w195,w200],[w3,w100,w127,w177,w185,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_5 : LevelN true n117_T 7 n117_d7_5 :=
  levelStep_fast (nl := 58) (nx := n117_x6) (hintWords 512 7 [0x2468261a0381c0e,0xbda434130d01234,0xbc5e341a0bc5e2f,0x1cce673398d4682f,0xbc5e36178d86a34,0xbc5e36178bc5ed2,0xbc6c2f178381c0e,0xd1a42f17b485e73,0x1cdd0341a0381c34,0x3485e0e17871de73,0xd0e62f691cc5ed2,0xd81c0e070d0e60e,0x39e609070384c0e,0x381cf4130381c09,0xbc380e178bc5e2f,0x1cc1c0e1a8385e2f,0x3d86a0e070381cf5,0xbc5ee11b0d85e36,0xbc5e0e070bc5e2f,0xbce62f398385e2f,0x381c0e0e0bc5e1c,0x1cce673398381c0e,0xbc381c178385e0e,0x381c0e070bc381c,0x985e26130ac1c0e,0xbc56f8133dc4c36,0xadc4261a0984c2b,0x386826130984c26,0xac6633198cc680e,0xac5e26130ac4c26,0xac1226130984c2f,0xd44c26158cc4c26,0x984c2b130984c2b,0x984c2b070984c26,0xcc4c2615be9f226,0x984c26198984c2b,0x984c26130984c2b,0x981cfb198386633,0x997e267f3f5f834,0xcc680e070d06826,0x984c26130cce673,0xcc4c3313301f4f9,0x997e33130384c1c,0x1cc1cff198997e73,0x705c30180b81d00,0xb81c2e070b86030,0xb81230178c0682e,0xc0602e378b8662f,0x984c0e130986030,0x998009048c01230,0xc01c30070c04c30,0xc01230178c03830,0xc0386f18070662f,0x381c0e070984c26,0xc20235048241c0e,0x246102398241209,0x985e2b178984c2b,0x9856bf130985634,0x984c26178ac5e26,0xcc4c26130ac1226,0x4106a26130985703,0x984c26158984c2b,0xcc660e070381c26,0xac4c2b130ac6633,0xac1c26130984c26,0xac4c26130985626,0x384c26130984c26,0x24600e070381c0e,0xc20a2e178c05e2e,0xc05e30048c01209,0xc04c2613300602f,0xd41209181cc1209,0xb81230048c1ba2e,0xb8682e180c18034,0xc05c6f170cc5c0e,0x24601c1802460c0,0x9812307d3e44c26,0x981230750981c26,0xc01c300e0246073,0xcc60c0378c18033,0xd0120e839bc1d06,0x3e580090e0261009,0x3021209398257efa,0xd01c0e1a0d0381c,0x381c1c1a1cce6e5,0x7180730e301801c,0xcc1d0b3983a1473,0xd46a351a8cc6633,0xc8e635178d46a32,0xd4647307038e62f,0xd46a32398d4e635,0x246a26190d46a35,0x386633048c84c35,0xcc6a35191cc660e,0xd46a321a8c86635,0xd46a2f190d46a2f,0xd46a351a8c86435,0xc8e6351a8d46435,0x1cc6a35070d46a35,0x38c68331a8ca1835,0x1cc6a341a8d58633,0xcc680e070d06a73,0xd466331ab0c6a35,0xd6150607039fe33,0xd43835618d46ac3,0x1bc66c5861cc6a0e,0x38383118870666f,0xd462311a8381c0e,0x381c31178c4680e,0x381c6f188c4662f,0xc46235070381c0e,0x24630d070981c35,0x3a1c0e048384c31,0xc4621c188c41c31,0xc45e310e0c4621c,0xc46a0e1a8bc620e,0xc46a351a8d46a0e,0xbce67318b141c73,0x1bc4c311c1cc5e31,0x1cc6226378246209,0xc45e310b8bce631,0xc46a351ac3d8a73,0xe0666f378cc1c0e,0x1cc1c0e398d06231,0xd4e631398c47035,0x1cc666f188c46634,0xc5d635399bc1c0e,0xc438f01a9cc6273,0xc43831628c4620e,0x4306a731a8706273,0x35070d41c31]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7_6 : List (List Nat) := [[w3,w100,w127,w177,w185],[w12,w100,w127,w177,w185,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_6 : LevelN true n117_T 7 n117_d7_6 :=
  levelStep_fast (nl := 58) (nx := n117_x6) (hintWords 512 7 [0x1ce20731c1cc6873,0x31438c50e314e711,0x379870c39c4d8b12,0xd0381c628d1c834,0x7038c51a0381c34,0x42e0e0e07401f6c5,0xd46a320e0381c1c,0x9864341a8bc642f,0xd412328a0246a35,0xbc6a35194544c35,0x386a351a8d45e32,0xcc6633618d46a32,0x381c351a8d46a33,0xd464351a8c81c0e,0x381c0e070d46a35,0xd464351a8c81c0e,0xd46a35190c86a35,0xd46a351a8c86435,0x6a0e]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7 : List (List Nat) := ((n117_d7_0 ++ (n117_d7_1 ++ n117_d7_2)) ++ ((n117_d7_3 ++ n117_d7_4) ++ (n117_d7_5 ++ n117_d7_6)))
theorem n117_l7 : LevelN true n117_T 7 n117_d7 := (LevelN_append (LevelN_append n117_l7_0 (LevelN_append n117_l7_1 n117_l7_2)) (LevelN_append (LevelN_append n117_l7_3 n117_l7_4) (LevelN_append n117_l7_5 n117_l7_6)))
def n117_x7 := toC16 n117_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_len7 : 74 = n117_d7.length := by decide +kernel
def n117_d8_0 : List (List Nat) := [[w100,w127,w153,w163,w177,w191,w195],[w72,w100,w127,w153,w177,w191,w195],[w50,w78,w100,w153,w177,w191,w195],[w78,w100,w127,w153,w177,w194,w195],[w31,w78,w100,w127,w153,w177,w195],[w78,w100,w127,w153,w170,w177,w195],[w8,w78,w100,w127,w153,w177,w195],[w2,w78,w100,w127,w153,w177,w191],[w37,w100,w127,w153,w159,w177,w191,w195],[w100,w127,w153,w159,w177,w191,w195],[w35,w100,w127,w153,w177,w191,w195],[w37,w100,w127,w142,w153,w177,w191,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_0 : LevelN true n117_T 8 n117_d8_0 :=
  levelStep_fast (nl := 74) (nx := n117_x7) (hintWords 256 8 [0x404040404040404,0x404040404040404,0x404040404040404,0x404040404040404,0x404040404040404,0x404040404040404,0x404040404040404,0x60d06040d040404,0x60d0d060d0d060d,0x404040d040d060d,0x404040d04040407,0x404040d0404040d,0x1b0e1a0e0e04040d,0xe1a1c121a12121a,0x4040404040e0e0e,0x404040404040404,0x41a040404040404,0x4040d0404060404,0x4041a0404041a04,0x4041a0404041a04,0x404040404040404,0x404040404040404,0x404040404040404,0x404040404040404,0x404040404040404,0xd1e1d0d1a07070d,0x1a1a120d120d1e1f,0x1a071a1a071a1a07,0x420121f121f071a,0x2020042004202004,0x20200d0404042004,0x1a04200404202020,0x420041a20040420,0x2004072004042004,0x2004200420202020,0x2004200420042004,0xd04200420202020,0x9201e200d1a0707,0x201a1a120d210d1e,0x1a1a071a1a071a20,0x230d002009200907,0xd240600060603,0x1c240d0006240d,0xa000d001e240d,0xc240d0022000d,0xd000d06200b240d,0x2400240024000603,0x2400000000002400,0xd03200320032400,0xd031e200320,0x252003200d032203,0xd0d0d0d06260d06,0x1e220d060d061f,0x1e25262525262200,0xd00222500252526,0x90d0d09270a270d,0xd0d27270d1f2727,0x1e1f28281f090d1f,0x27090d271f091f09,0xd0d0d2706060606,0xd0d1c270d0d0627,0xd0d29270d0d1e27,0x270d270d06270b27,0x2827102706270606,0xd27062729272927,0xd1e270d270d0d27,0x60d0629270d270d,0x2829290d060d060d,0x72a091a2a281e29,0x2a1a2b0e2a1a2b07,0x2a1a2b1f2a1a2b2c,0x2a0707072a1a2b09,0x2a1a2b2d2a1a2b1a,0x72a1a2a1a072a13,0x2a1f2a092a112a2b,0x2a2d2a2d2a072a07,0x2a2b2a2b2a2b2a2b,0x1a2b1a2a072a1a2b,0x1f1e1f2b2d2a2b2a,0x7072b1f091f2bdc,0x1a1f1a2d2b2d2b1a,0x1a071a1a1f091f09,0xa001c001a00071a,0x300000000001a00,0x4022001e22000300,0x410041001a1f1a,0x431a00070703421a,0x431a000a431a001b,0x431a001a43070007,0x1a072013431a000c,0x4300430007031a00,0x4300430043004300,0x3201a0320032003,0x412003201a031a20,0x414041401a070740,0x1a44071a1a071a1a,0x45461a440c451345,0x1a44451945444645,0x461a121a44461944,0x745211a45474619,0x451a441c451a4407,0x45070707451a442c,0x451a440c451a441a,0x7451a451a07451c,0x4507450745464544,0x4544454445464546,0x45441a4507451a44,0x48441a0707444544,0x1a071a1a1e47441e,0x10001010401071a,0x601010104010004,0x901090149011c01,0x104010121012101,0x104004a01000100,0x40449010d010004,0x4901010101010109,0x134010000012101,0x20101460100dd00,0x4601090000013401,0x104214949092101,0x10e060416010401,0x4010d0d04041201,0x40e0409041c041c,0x10401010421044c,0xd01040106010401,0x10d010d010d0401,0x401010d010d010d,0x10e0e010e1c0104,0xe090e01de0e0e0e,0x1c010e21010e0e01,0x9010e0e0701070e,0xb0109090a010a0e,0xe090b0e0c010e0e,0x21211c4c091b0e0e,0x4000e090e094c1c,0xe01040004040104,0x4e040206010400,0x9000400090004,0xb0404000c0404,0x1000400200001,0x40002,0x201010101040004,0x401000020010201,0x149010201010401,0x146010909004900,0x2102490000090921,0x900090221460249,0x702020202040200,0x204020049024902,0x209020902040200,0x2040202210221,0x404020400020d02,0x9040200df020049,0x402010201120202,0x102210402010102,0x90000013402,0x209490246022102,0x20202]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8_1 : List (List Nat) := [[w100,w127,w142,w153,w177,w191,w195],[w25,w37,w127,w153,w177,w191,w195],[w37,w92,w127,w153,w177,w191,w195],[w6,w37,w127,w153,w177,w191,w195],[w37,w100,w110,w153,w177,w191,w195],[w37,w50,w100,w153,w177,w191,w195],[w37,w100,w122,w153,w177,w191,w195],[w37,w58,w100,w153,w177,w191,w195],[w37,w100,w127,w153,w177,w194,w195],[w31,w37,w100,w127,w153,w177,w195],[w37,w100,w127,w153,w170,w177,w195],[w8,w37,w100,w127,w153,w177,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_1 : LevelN true n117_T 8 n117_d8_1 :=
  levelStep_fast (nl := 74) (nx := n117_x7) (hintWords 256 8 [0x4020d1a04020204,0x44e044e04041202,0x409044e02024e07,0xd0204210451044e,0x21a040207020402,0x40202040202021a,0x21a021a021a021a,0x6020e490e020649,0x520a020909040402,0x210c020b5109020a,0x9490202490b020c,0x2121514909524952,0x5102495202490951,0x921090249210249,0xd00121206000051,0x200006010d000600,0x64a000404040d06,0x4a00530000490600,0x606010600060000,0x64901004a010600,0x49005400,0x101010146004600,0x2049010d01490d,0xe1010d01e00d0100,0x4900015c015c01,0x495b5c014601495b,0x4646495d5b490000,0x5b005b5d49,0x20d000700120712,0x2c4900492c000707,0xdf02070007490200,0x4600460000000000,0xd07200007020d00,0x404074a00490700,0x530053000004,0x2021a021a070007,0x204902020249,0x49e3021a02e21a02,0x5000490050490202,0x49505e46465e49,0x494602495e024900,0x5300000050005002,0xd0009000d001209,0x5f000d5303000903,0x6053005f4a0018,0x46000404001860,0x900090009092046,0x900090009000900,0x900090009090000,0x320610320032003,0xe403030000030920,0x655f655f09200320,0x465f090900530009,0x95300000909655f,0x9666146466166,0x707020d0d040009,0x2020d0d02490d02,0x902090202070207,0x4020d0d21022102,0x4e4e040d0d040402,0x4e04020249070449,0x41204614e4e0409,0x402020d020d0421,0x2120d020d020d04,0xd4902020d12020d,0xd210d49090d4952,0x1202495202490912,0x921090249210212,0x401150404010112,0x104010404200401,0x1070402012c0101,0x120012001040204,0x104042001040104,0x201010101042004,0x401200120011204,0x2004040121040104,0x404020249200149,0x420200920042020,0x2001490102010420,0x2101210109090149,0x4921024920020909,0x2009200902212102,0x21042121210d0d04,0x90421041a040d04,0x4040c4604040904,0x4046704040d590c,0xe24604e04668040d,0x4668040968041a04,0x4216704125904e4,0xd1a120d0d0d0d0d,0x404090d1f0d211a,0xe5690d550d1a0d04,0x9590d590de6090d,0x1a12591ae8691ae7,0x1590946091a216d,0x401040115040401,0x101010101040420,0x120012001020102,0x1040404010c0404,0x104200401040420,0x201020401010101,0x21040420012001e9,0xe32001e120040401,0x2004202004040202,0x201042004202009,0x90901ea20015a01,0x2002090959015901,0x2216d02125902eb,0x10d0d0020092009,0xde0edd0106000606,0x4900170649010e00,0x220049491c001c49,0xb0022000a000a00,0xd000b4b0c000c4b,0x2324000d06200601,0x2400244900014900,0x530053000023,0xd01010101240024,0x222049010d0149,0x10d01e50d220100,0x9344901493401ea,0x492225014b010909,0x4b4b492522220000,0x224b0022252549,0x901090909090901,0x10d090927092709,0x909092309090d01,0x2709090909490909,0x106010606010d0d,0x90901060109010e,0x90901490909011c,0x10d270b09090173,0x61027010d062706,0x1027102749100149,0x1010101276c2729,0xe60d09010d01490d,0x3401340109010d01,0x6c6c492929016c01,0x707021a1a2a2949,0x2c0909020e090902,0x909090209090902,0x4902070207020902,0x1309090273090902,0x111a072a07021a2a,0x92a092a4911112a,0x2a020249072a0909,0x1a021a2a6e2a2d11,0x24902021a021a02,0x21a02e71a090202,0x909ec0949090909,0x6e2d340202490909,0x909094209092d6e,0x2496e02492d09,0x1c000a001c000a,0x2000053000053,0x922220049220020,0x1a00410071000909,0x1b490a000707021a,0x70249000a491b00,0xc71130049020700,0x7021a0013710c00,0x49004243001a0720,0x42430002490043,0x2021a021a430043,0x2e81a4902020249,0x4149020249eb021a,0x4971024941417171,2]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8_2 : List (List Nat) := [[w37,w100,w127,w153,w172,w177,w191],[w2,w37,w100,w127,w153,w177,w191],[w100,w127,w137,w153,w177,w191,w195],[w25,w100,w122,w127,w153,w177,w191,w195],[w25,w58,w100,w127,w153,w177,w191,w195],[w75,w92,w100,w127,w153,w177,w191,w195],[w100,w127,w148,w153,w177,w191,w195],[w35,w92,w100,w127,w153,w177,w191,w195],[w90,w92,w100,w127,w153,w177,w191,w195],[w92,w100,w122,w127,w153,w177,w191,w195],[w58,w92,w100,w127,w153,w177,w191,w195],[w6,w100,w122,w127,w153,w177,w191,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_2 : LevelN true n117_T 8 n117_d8_2 :=
  levelStep_fast (nl := 74) (nx := n117_x7) (hintWords 256 8 [0xb020707021a1a7f,0xb020b491c021c49,0x49020b1212021212,0x8002490207020702,0x1a7f80812c022c81,0x827f821a077f0702,0x77f127f127f4982,0x827f81827f020249,0x1a021a021a7f6182,0x2120212021a0212,0x12021a021a490202,0x4902490249121212,0x2149818349838149,0x4981811212812121,0x13460c0202498302,0x4645454613020c46,0x2146211a0221021a,0x4621841221212146,0x20707021a1a4584,0x22c2121021c2121,0x249020702070221,0x451c840c020c8421,0x45461a074507021a,0x202490745494614,0x4561461445841445,0x2024902021a021a,0x249021a021a2102,0x4984484948844902,0x420024948024984,0x401042020040101,0x120040104200401,0x2020202004020220,0x104040104200420,0x185020106010401,0x120010920040102,0x106010104010404,0x185020401060104,0x109200401070204,0x10b040401092004,0x1020104010c0404,0x106060106200106,0x8520020909060106,0x902212102852102,0xd03000d0d200920,0x3060e0d00060d06,0x7304040304040306,0xb09030309861a1a,0x60d04000b0b0b,0xe00d460d0d04ed0d,0xd0d20200d04040d,0x8607070d060d0d06,0xb2020200e00000d,0x730b86730d0d200d,0x2000062020040100,0x12001010401200e,0x8802022004202001,0xb200b2020202020,0xb20202000202000,0x20882007200620,0x12001200d202000,0x20202001202001e1,0x730b20730b200b,0x20004900000400,0x4040006001c,0x130046000000,0x7030000072000,0x400070007,0x200700070000,0x71e000000070007,0x401010420070700,0x2004010401042020,0x202200120040104,0x2004202020202004,0x101010104040104,0x120040102010702,0x601010401040120,0x70204010e010401,0x920040107020401,0x404040109200401,0x190c04040401120b,0x2001070102010401,0x2101210109090185,0x707020720020707,0x2009200902070702,0x20001a00000d0000,0x4e070006001c00,0x13004600000000,0x720000401000000,0x40001000700,0x2070007000000,0x4900000002000400,0xc000007070007,0x1c00200020008900,0x1407000600,0x20000000070000,0x7000700070020,0x70700000000,0x700070000200707,0x8a00202000000000,0x3001a1a07070007,0x7211a00071a070d,0x730d030404030703,0x903030904040d73,0xb211320130b0b20,0x4ee1a00071a0400,0x48b8be21a461a1a,0x61a1a2020041a1a,0x1a1a07071a061a1c,0x1a132020201c0000,0x11a1a1a1a868620,0x420010720200400,0x2000202000ef0020,0x20072006201c2020,0x21a202000002013,0x2073012001012002,0x2020202020042001,0xe3022002200b2013,0x2020200202200420,0x1313201388201320,0x2103030d03000903,0x3030d03030a0300,0x1a030d0373030303,0xb03800303036203,0x3f0030015030400,0x40303e403460303,0x30e030303202003,0x3038e03070306,0x32003340303000a,0x80031f1f03030346,12]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8_3 : List (List Nat) := [[w6,w58,w100,w127,w153,w177,w191,w195],[w99,w100,w127,w153,w177,w194,w195],[w31,w99,w100,w127,w153,w177,w195],[w99,w100,w127,w153,w170,w177,w195],[w8,w99,w100,w127,w153,w177,w195],[w100,w127,w128,w153,w177,w191,w195],[w100,w127,w153,w154,w177,w191,w195],[w100,w127,w153,w176,w177,w191,w195],[w0,w100,w122,w127,w153,w177,w191],[w0,w100,w127,w153,w177,w194,w195],[w0,w31,w100,w127,w153,w177,w195],[w0,w100,w127,w153,w170,w177,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_3 : LevelN true n117_T 8 n117_d8_3 :=
  levelStep_fast (nl := 74) (nx := n117_x7) (hintWords 256 8 [0x2000342020040100,0x12020200401200a,0x220012073012001,0xb20802020208f02,0xe20202000202000,0x20902007200620,0x2020202003032000,0x320032020202009,0xc802009092046,0xb0025200d000c0b,0xb000b0b06000d20,0xb001c0b0b000606,0xa000a000b00910b,0x20000606069100,0x6000600060020,0xb06060000000006,0x200b200606060b00,0x252020352025,0x20250b200b0b2220,0xb0b0b0b06350b06,0x8a220b060b0680,0x910b0b0b0b352200,0xb00910b000b0b0b,0x800a0b090b0a0b09,0xb80808080800606,0x8a80929280800b80,0xb730b0b0b0b0b0b,0x60d0b090b090b0d,0xb06060b0b0b0b06,0x6930b0b0b1c0b0b,0x606062906290606,0x606069206100606,0xb0b0606060b0b0b,0xb0b0b2992922906,0x60b060b060b290b,0x930b0b0b0b0b060b,0x9131a327313130b,0xe3213321a130932,0x801309322c321332,0x707133209131332,0x2d07070713130707,0x8007730732072d07,0x707070707078007,0x2d32070713131307,0x71380808080322d,0x322d131313321307,0x808032f1808a8032,0x3232321307073280,0x3213133213801332,0xa00071313071332,0x13000a001c00,0x2200200020000000,0x1380139522008a,0x1a000c1300950013,0xa001a2013004120,0x13000a9513001b95,0x707131307000707,0x7002000200007,0x1307070700070007,0x2041209507071300,0x1320139520072013,0x9595130707952041,0x713130713959595,0x420200401010420,0x401042004010401,0x2020040202200120,0x401042004202020,0x201020101010104,0x104040120012001,0x10601010c040404,0x1f20204010e0104,0x109200401070204,0xd04040401092004,0x401150c04040401,0x1f3200173010201,0x90967010c010909,0xc02126702f42002,0x64c200920090221,0x50e060616050621,0x4050b0b04061205,0x60e060e061c061c,0x50e0e050605050b,0x4050d6704670d05,0xe0e0e0e214c214c,0x50e0e050b05050b,0xe050e0e050e050e,0x5050c050e05050e,0x50e67070507671c,0x509670a050a6709,0xe0b050c05040506,0x51c0b0e1b0e0e0e,0x510b05050b0b1c05,0x1307730782072107,0x70407120804080b,0xc07730782080882,0x5107070807081307,0x804080d67215121,0x512108085104670d,0x190808f513210c0c,0x6706080e08066713,0x737373087308890e,0x8081389730c890c,0xa0809670c0c0813,0x120b820809080a67,0x7307080407080c08,0x8820808890c0889,0x81308190c19080c,0x404040b0b201308,0x20040c2004200c20,0x209821209a206720,0x42020202020f567,0x2020122004042004,0x420042004202021,0xc9a202020200420,0x98129a9a9a9a9a0c,0x9a9b20209a21989a,0x20209a209a209a20,0x9a739a989a202020,0x20f89bf79b20f620,0xd000b0b0098f920,0x6000d200c00f320,0xc0006050e000e05,0xc00890c0c001c0c,0x6050c000a000a00,0x6002000200006,0x600060005,0xb060606050b0000,0x2025202505252005,0xf60b0c2000000c20,0x5737305200c0505,0x505050c730c7389,0xb0c0c0000890c05,0xc0b0b0c050589,0x50a730905000c05,0xd050b0b0b09800a,0x6050d6c0905096c,0x730506050e050e05,0x60589731c051c73,0x8073730673068006,0x73800c0c0c29806c,0xb05050b89738073,0x5060605066c0629,0x6050b0b06100610,0x2905296c050b0606,0x730505f70b6c296c,0x50505730573050b,0x130b730505890b05,0x908096e1a081313,0xe080e7373081a6e,0x7308737309087373,0x708070873080980,0x6e072d0707088908,0x7307800773077307,0x1307080807077373,0x6e2d130707070813,0x82d802d6e806e2d,0x13730808f8136e08,0x807373fa73737380,0x808137308087373,0x130808130c0c0c13,0x87308088908]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8_4 : List (List Nat) := [[w0,w8,w100,w127,w153,w177,w195],[w0,w100,w127,w153,w172,w177,w191],[w89,w100,w127,w153,w177,w191,w195],[w88,w100,w127,w153,w177,w191,w195],[w43,w100,w127,w153,w177,w191,w195],[w82,w100,w127,w153,w177,w191,w195],[w32,w100,w127,w153,w177,w191,w195],[w100,w127,w153,w156,w177,w191,w195],[w38,w100,w127,w153,w177,w191,w195],[w100,w127,w153,w168,w177,w191,w195],[w51,w100,w127,w153,w177,w191,w195],[w100,w122,w127,w153,w177,w191,w194,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_4 : LevelN true n117_T 8 n117_d8_4 :=
  levelStep_fast (nl := 74) (nx := n117_x7) (hintWords 256 8 [0xa000c000c000a00,0xf4201a00131300,0x1b0c0a001a200c,0x7080c000a0c1b,0x70708890807,0xc00200020000000,0x730c0c0c0c0073,0x20002000130008,0x7000800070007,0x2041130707070813,0xf913200808412041,0x73080889200c0808,0x808890813080813,0x671a080b0b0b080c,0x670b081a67120812,0x707080b0b1c081c,0x8208070807081908,0x80672c082c678008,0x773070b07210712,0x80704070804080b,0x210b070c07800708,0xb120808120b0b12,0x800c0c8021080812,0x873080b0b08080b,0x89800b890c0b7373,0x80080b080b0c0c08,0x4040008890c0889,0x420040004200400,0x4040d0004040600,0x404070004040d00,0x4000d0004000d00,0x4040d0004040d00,0x400200400042000,0x41e00040d0004,0x400000000000404,0x2004200420040400,0x2004200000202004,0x60d060d062004,0xd060d060d0d000d,0x1ea3091e00003409,0x90009a31e4646,0x40106000d0d00,0xe0106000d0104,0x71a4900040104,0xa000900343407,0xc460b0009000a,0x2000010d000b460c,0x10e000e04000d,0x1b0000a404000449,0x104000400001b00,0x20010d010d010101,0x1010d010d010000,0xe003400010e011a,0x340e0e01460134,0x49461a12121a4900,0xd0d000046000e1a,0xd02040004020700,0x60d0e000e490600,0x4e02070004020400,0x9000a000a000900,0xb460c000c460b00,0x4000d2000020d00,0x249000449004e,0x61004e00004e04,0x20d020d04000400,0x200002002020202,0x4902020d020d020d,0x460d491f0049000d,0x2490000491f120d,0x1f024946021212,0x2004000404000046,0x406000420040004,0x40d0004041a0004,0x1a000404070004,0x41a0004001a0004,0x4200004041a0004,0x4000400200400,0x40400041a,0x420040400040000,0x202004200420,0x7071a2004200420,0xa51e09001e00091a,0x1a00001a1aa54646,0x9071a1a071a1a07,0x404010e0a000900,0x104010d010a0104,0xe0a040401060104,0xa090a01070a0701,0x10d0d0d0a011009,0x10e0a0a010b0a06,0xa0401040101040a,0xa0409041c041c01,0x40101040c042904,0xd010d010d040101,0xd010d010d0d010d,0xa0a010a010a0101,0xa010a090a010f0a,0x90a0a0a0e090a01,0xa09291c0c0c1c29,0xd0d0d0d0d0d0a09,0x90d040d0d0d0d0d,0x9091c1a1a1c040d,0xd0d120c0c120909,0x40d0d0d0d0d0d0d,0xd0d0d0d040d0d0d,0xd0d0d0d0d0d0d0d,0xd0d0d0d0d0d0d0d,0xd0d0f090d0d0d0d,0xd0d0d0d0d0d0d0d,0x60d090d070d070d,0x90d0d0d0d040d0d,0xd0d0d090d0d0d10,0x121a0a091a090909,0x909091a1c0c1a12,0x4200d000d0d0009,0xe6706000d200400,0x71a2100060d0e00,0xa000900fb670700,0x404040009000a00,0x200d000b0b0c00,0x4ed006804000d20,0x68040004ee00,0x40b0000f00068,0x200d200d200d0b04,0x200d20000020200d,0xd870d1a0d200d,0xb0d0b0dfd1f00fc,0x120b1aff0000fe1f,0x46000b1a21131a,0xd0d0d0d0d0d0d0d,0x40d0e0d040d0d0d,0xe0e0e0e1c1a1a1c,0xd0d0d0d0b0b0b0b,0xd0d040d0d0d0d0d,0xd0d0d0d0d0d040d,0xd0d0d0d0d0d0d0d,0xd0d0d0d0d0d0d0d,0xd0d0d0d0d0d0d0d,0xd070d070d0d0d0b,0xd0d0d0a0d0d0d0e,0xd060d0b0d0d0d09,0xb1a1b0e1a0e0e04,0xb0b0b1a210b1a0b,0x1a041a041a211a0b,0xd041a041a0d0d1a,0xd0e1a1a1a060d0d,0x1a1a091a0d0d0d06,0x1a041a1a1a1a0a1a,0xd1a1a14131a1a07,0x86a90d0d211a1a1a,0x8ea91f1a1a1a1a0d,0xd0b211313130b1f,0xd0d1a0d0d0d0d0d,0x1a1a0d1a0d1a0d1a,0xd1a0d1a0d1a1a0d,0xd0b0d861f0d8686,0x1a1a1a1a1a1a1a0b,0x1a1a1a1a1a120b1a,0x30006000b13130b,0x3691f03031f6903,0xd03030320200403,0x30386031c030603,0x30d00030a00030d,0xa00030d03030e03,0x20032103030d0003,0x30d030303030303,0x3030b0321030303,0x1f030d03030d0d26,0x3862603031f030d,0x30b03030c0b1a03,0xb03030b0b03030b,0x321]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8_5 : List (List Nat) := [[w100,w122,w127,w153,w177,w194,w195],[w31,w100,w122,w127,w153,w177,w195],[w100,w122,w127,w153,w170,w177,w195],[w8,w100,w122,w127,w153,w177,w195],[w2,w100,w122,w127,w153,w177,w191],[w100,w127,w153,w177,w194,w195,w198],[w31,w100,w127,w153,w177,w195,w198],[w100,w127,w153,w170,w177,w195,w198],[w8,w100,w127,w153,w177,w195,w198],[w100,w127,w153,w155,w177,w191,w195],[w100,w127,w153,w175,w177,w191,w195],[w1,w100,w127,w153,w177,w194,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_5 : LevelN true n117_T 8 n117_d8_5 :=
  levelStep_fast (nl := 74) (nx := n117_x7) (hintWords 512 7 [0xdf80d030341a03,0xdca0d068340606,0x984c86068341a0d,0x2c166a0180cd26a,0x341a0305bd8160b,0x341a03068340c03,0x34061c068340606,0xc14030680d0c0d,0xc160d06c00060d,0x34060d01834060d,0x3602030180c1a03,0x341a0d0680c160d,0x341a0d068344c0d,0x2190c0d068341a1f,0x98160b132180603,0x2c060b058990c0b,0x343e090f8240702,0x341a09068281a0d,0x343e0d068341a0d,0x250c1f140a03e09,0x181a0d0682c120b,0x341a0d03035fa0d,0x341a0d06835cc0d,0x2c160b358a05086,0x341a0d0682dee0b,0x181a0d068341a06,0x341a0d0e0341a0d,0x341a0d048341a86,0x341a0d068341a0d,0x341a0d068341a0b,0x2c1a0d068341a0d,0x6856284302c500b,0xac0e2b7f0680e1a,0x1cc562b73868341a,0x68121f0f8245673,0x4c261319068341a,0x68561a0d0ac64f8,0xac582b0d0ac1c2b,0x24341a1587c341a,0x680e2b03868342b,0xac562b04868341a,0x68561a15868562b,0x6856130d068342b,0x40c3e860f8ac341a,0xac342b0f8243e2b,0x7c3432158c8561a,0x6834320484c121a,0xd62030d068341a,0x28061c018680669,0xc06030180c3403,0x7c34404300d0c86,0x6806950184c061a,0xc0e037f8680e1a,0x1c8800374068341a,0x254341a0d0688086,0x6806957c84c2613,0x68061b20068061a,0xc0e1a0d00c1440,0xc261a0d0683407,0x68061a019000640,0x68341a0184c341a,0x1012a400d1003440,0x68341a0d0683495,0x6826130984c4213,0x1034040d1103413,0x2c34440984c8844,0x6888130984c261a,0x1100e44108680e1a,0x1cc884410868341a,0x11c341a0d0688873,0x110341a2211c180c,0x84881a22084881a,0x680e44038683444,0x68880c0d068881a,0x110884422110421a,0x68881a22068881a,0x21818440d1103444,0x68341a0d2188e44,0x4400100880341a,0x904024100044024,0x140a20100804020,0x300206008944024,0x340201008040c20,0x80020c100041a01,0x340a0b068341801,0x1cc020b058041601,0x24120939ac80273,0x40c01028040a01,0x2c8180e00818020e,0x144a0b060304020,0x3002250602c1805,0x14180b128301801,0x28020c100801805,0x341a05050801801,0x4020d0489c4e09,0x24120906024120d,0x240a0504ac81209,0x241201048041209,0x9c0227008044e09,0x2c4e9313a4c0273,0x1802291389c0a05,0x402010309c1201,0x341a01068041a01,0x240209008340a0b,0x140273009cc0209,0x41201030040a01,0x140a29058380206,0x41201148241673,0xa81a0d028a41209,0xa8e62a398a80402,0x804b3150245409,0xb4542a04020262a,0x680e2a048080e02,0x834020d0083402,0x4c341a010080402,0x241202048083408,0x241304049cc1209,0x4ce602011cc1209,0x24042d0484c1008,0x301209070241202,0x81209048201009,0xb41009048240409,0x85a02011cc1002,0x681007010240407,0x8402010080401a,0x304073060804002,0x20102004824120c,0x28040c010284013,0x804002010801820,0x10c04021010c4043,0x88220218201020,0x83407100300407,0x68040201008041a,0x826020d020261a,0x4ce602012c82613,0x6c040a0604c1008,0x882080d8301402,0x1c0441010081808,0x683408038081802,0x341a05068341a0d,0x381a04068340a05,0x38381a0d0700805,0x2c0a05058381c0e,0x140a0d068341a05,0x100a0d068101a0d,0x341a0d068341a0d,0x340a0d028141a0d,0x340a0d028340a0d,0x380a05068340a0d,0x1c1a0d028141a05,0x341a05070340e05,0x180a09068340a0a,0x381605068140805,0x48161a0d838340e,0x140a0b0d0700a05,0x1cc1a0d0d0681a0b,0x2008080c8681a73,0x6810080d010341a,0x2024130f830181f,0x341a0d0684c3208,0x681a08020201a0d,0x681a08040341a04,0x68100d0d034340d,0x681006068683408,0x68100d070680c08,0x35680c069cc3408,0x20260804035681f,0x683408048681a0d,0x48161a04068100a,0x1c10040d0203408,0x20101a0d020341a,0x64181a04068101a,0x340613040202608,0xd220d0300c0c0d,0xc1a050300c1a0d,0x701a0d018180a0d,0xc1a035a0341a03,0x340a0c01834060a,0x340a0306834060c,0x316c26132440a0d,0x140a25058300603,0xc0a030680c160c,0xc060d01834060d,0x341a050680c1803,0x340a2606814160d,0x140a050f8341a0d,0x98180301ad01805,0x2c4c0c028144a0b,0x306014060c]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8_6 : List (List Nat) := [[w1,w31,w100,w127,w153,w177,w195],[w1,w100,w127,w153,w170,w177,w195],[w1,w8,w100,w127,w153,w177,w195],[w79,w100,w127,w153,w177,w191,w195],[w100,w127,w153,w161,w177,w191,w195],[w100,w112,w127,w153,w177,w191,w195],[w58,w100,w127,w153,w177,w191,w194,w195],[w58,w100,w127,w153,w177,w194,w195],[w31,w58,w100,w127,w153,w177,w195],[w58,w100,w127,w153,w170,w177,w195],[w8,w58,w100,w127,w153,w177,w195],[w2,w58,w100,w127,w153,w177,w191]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_6 : LevelN true n117_T 8 n117_d8_6 :=
  levelStep_fast (nl := 74) (nx := n117_x7) (hintWords 512 7 [0x341a05050341a05,0x180a06068340a09,0x180a0d06835260d,0x140c05068141a05,0x2d01a0d028701a0d,0x7c121f048241a05,0x343e0d068341a0d,0x25681f140a03e09,0x341a0d0682c0a05,0xa05093028341a05,0x2ce605028a416b7,0x341a0d028341a05,0x341a0d028341a0d,0x140a0d028340a0b,0x1cc0a051482c0a05,0x1c10070d0681028,0x68101a0d0ad661a,0x20e62b0d0201c2b,0x24341a0407c341a,0x200e08038203408,0x68342b04868101a,0x7c122b399cc562b,0x4c340804068121f,0xac561339820102d,0xac342b0d0ac562b,0x68101a158681008,0x7ce61f1584c341a,0x20561f0487c5705,0x682608040ac3408,0x20260804024341f,0x6806080d020101a,0xc14030d00c1803,0x2e034070181c341a,0x6c801a018683403,0x203403051003403,0x68101a0401c0607,0xc060c01830060c,0x3006730600c0603,0xc10030d07c3440,0x1cc80030d0680613,0x4c3408040688073,0x1000613060201041,0xc34030400c8003,0x100261a0d068101a,0x4c1008200681008,0x101a040203408,0x820020000804,0x100806000104004,0x11de00020101c00,0x2400040201c0004,0x800050000800,0x10080c00010080d,0x4004000104000,0x100004000100004,0x101600000000000,0x800820020100800,0x20100104004,0x800804100100820,0x41800094602c260b,0x2c160b05c1c1200,0x2c1309000021009,0x120b0c84c2612,0x40801008100009,0x2c02040082c0804,0x7008010702c0804,0x101c04048102604,0x1002010202c080b,0x100206008100201,0x34020d020041a01,0x41a01068041a01,0x2c020402004020d,0x24020b058041601,0x2c16010582c020b,0x2c0e010382c1601,0x28020a05824020e,0x4160b058041209,0x38260e048341a06,0x70160b0582c121b,0x3bc260b0482c120b,0x100804098080802,0x101604748080412,0x2408020104c0888,0x102604058112004,0x80802020081a02,0x382613010181607,0x241204020080c02,0x6812020504c1402,0x4c2613038081a1a,0x834020d02c0414,0x680802010100402,0x68041a0d0083402,0x2426020102c041a,0x2c16880482d1088,0x4c260209824160b,0x4c04120584c1602,0x2c12130482c0413,0x804020000804000,0x220401c10018400b,0x414001002c4001,0x80020e100801400,0x100001050004004,0x80400301c284020,0x804020100804020,0x804001100044020,0xc0820008800212,0x80020b1a82c0620,0x244009048801201,0x84002440244020,0x24400900804180b,0x2c40200582c4020,0x40c20058044021,0x4180b00c184006,0x18020b0082c0206,0x2c16010e02c1601,0x28020a1002c0288,0x94400d068361620,0x804801103a80201,0x804024100904001,0x44820120804020,0x41a01068040201,0x361801100044a20,0x4160d0682c020d,0x24120b058046a0b,0x221100b0082c0209,0x2c160b1aa204020,0x2c400b0582d100b,0x24120904804410d,0x244e27048240209,0x2c120906804020d,0x251009048241209,0x184e09008241209,0x2412018389c0c01,0x41201058040c01,0x24021c048240206,0xa44e0d068351009,0x2c4e01138240201,0x9c16274909d1001,0x340201008044e0b,0x24020d068041a01,0x2c020b0082c1a0d,0x2c160b058041601,0x1c54090102d100b,0x241202840a80e02,0x241202070241202,0x24040904824042c,0x80e02048081209,0xa8341a0d04c0407,0xa8642a04808042d,0x4c5409150245473,0xa8262a190a80402,0x68041a01068041a,0x683402010080402,0x2412130d0681202,0x24120904c381288,0xc86432098080432,0x241209098241232,0x826130104c6409,0x814200e0801402,0x84020100804013,0x2204088440804002,0x802620048241295,0x1c04071004c0495,0x28040c0980a1220,0x81495098083695,0x4c04070101c0413,0x8044110068341a,0x8086202188040eb,0x10c40431010c0402,0x8040201068041a,0x683413010683402,0x2552a13010092a13,0x4c260209a552a95,0x1148a130d0683402,0x343402010343413,0x2c160b0584c260b,0x11426024204c2684,0x4c04192281c0407,0x4c041c0584c040c,0x80e0209808580b,0x3108130104c0407,0x824450e2102602,0x114e645059144202,0x308a84228080413,0x804020d0083445,0x2c041a010680402,0x2d100c4204c0402,0x4c260209a111084,2]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8_7 : List (List Nat) := [[w100,w120,w153,w177,w191,w195],[w56,w100,w127,w153,w177,w191,w195],[w56,w100,w153,w177,w191,w195],[w100,w127,w153,w177,w191,w193],[w5,w100,w127,w153,w177,w191],[w100,w120,w127,w153,w177,w194,w195],[w100,w120,w153,w177,w194,w195],[w56,w100,w127,w153,w177,w194,w195],[w56,w100,w153,w177,w194,w195],[w100,w127,w153,w177,w193,w194,w195],[w100,w127,w153,w177,w193,w194],[w5,w100,w127,w153,w177,w194,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_7 : LevelN true n117_T 8 n117_d8_7 :=
  levelStep_fast (nl := 74) (nx := n117_x7) (hintWords 512 7 [0x341a1209048240d,0x2f8341a110341c0e,0x30181207028140e,0x681a0d068341a12,0x381a1205034340d,0x681a12068301a12,0x281a0f050341c0d,0x2fc1c0e068381abf,0x6824120d03c141a,0x281c0a070697e0c,0xc08010200c0801,0x40801020100204,0x10020600810020e,0x58002020040e02,0x10020f048100604,0x300604008340803,0x408030580c0801,0x100204018100204,0x800802010800220,0x104004100800603,0x41c01020041401,0x70040400b000404,0x582090200c0801,0xc0801048100604,0x10020c018100221,0x3c0601070040401,0x38020e008241201,0x84040f018081209,0xc12021083004c0,0x100804020100609,0x300081c02028080e,0x1182090203c1204,0x101c0405084080c,0x280809020700822,0x381404060104404,0x24140f050241c0a,0x300120e0503814c0,0x3180c00483c140a,0x28120a04871800c,0x381c0a090482412,0x281cc20984c440a,0x28160c0602c1c0a,0x482613090281c0e,0x30180b07028140e,0x28140e0504c140b,0x28160a61828140f,0x4c1e0a0530c1c0b,0x2c16c30984c240b,0x310180a09038240a,0x28420c10830320c,0x303819060281c0e,0x38140f050398a19,0x3814c4108843219,0x39881c0e064140e,0x281c0e05038140a,0x28140e1087042c5,0x28140e05038140e,0x298a0e62828140f,0x18400d018381e0a,0xe1e0d11080460d,0x8840be100340606,0x801a20068801a03,0x800603102f84026,0x341a03128801820,0x801a03068800c03,0x34061c100340606,0x34060f0680d7e20,0xc16200680c1820,0x34400d01834400d,0x801a030e0801a03,0xc1a030503406bf,0x30400d01c401e0d,0x981a0d128801a03,0x343e0d068341a0d,0xc06bf0e0341a0d,0x2fc1826128944c0f,0xc1e0c018941826,0x341b11110897c0d,0x2f8381c110341c0e,0x30182507828140f,0x701a0d068341a25,0x301a0f8803d7e0d,0x2fc1abf070344a0d,0x341c0d07afc140e,0x701e0a052fc380e,0x304abf060317e25,0x88020a07830140f,0x44403030040c03,0x41c0103004140a,0x7006c000818020e,0x341a036000c3801,0xc18010600c1601,0x8802ca00888060b,0x800220120059403,0x800603100904024,0x41401120804820,0x300060a00838020e,0xd80010e00c3801,0x34060a00c401e0d,0x30060c00c04060a,0x30002c0070061801,0x41c0104824120e,0x701e0301b00380e,0x304ac0060318025,0x328440307830060f,0x300140e0702844ca,0x4481f1007b00381c,0x281c0e0544c180c,0x28140f650703822,0x3814ca06030440f,0x3d800a0730014c0,0x29801c070281c0a,0x3018c0600701e0a,0x3c180a0783038c0,0x2c1425128944a0a,0x2d84351a888140b,0x18160c05818160b,0x2c160b06028140c,0x2c140b05830160c,0x2c4a351a894140b,0x2c160d05830160d,0x2c180c05028180c,0x2c160c05830160b,0x28160b050d4160a,0x2c16060502c1606,0x2c160a05200160a,0x2c160b0582c140a,0x30c180b05830160c,0x2c160b1a830140a,0x2c160b05830160c,0x2c140a05028140c,0x94140a8a02c180b,0x281c0e0509444c2,0x30180b610703822,0x38140f050281e0b,0x2d86250e094140e,0x28140f1282c180c,0x30c14c3070281e0f,0x30c140b0502c140e,0x2d860c0630c160f,0x30380f05029861c,0x140c0c060141f14,0x454180d02a441806,0x140c05068301805,0x300a06028380a0e,0x2d8a0c06014380c,0x12c4a0a05014160b,0x2440a0e070144a4b,0x30140a06310381c,0x2c180506015220b,0x12c4a05070380ac4,0x30140a060309625,0x300a0c02c08160c,0x3140a73070161a0b,0x141405061cc140e,0x314180e028280a0e,0x158a0b06030140a,0x30161c058300a0c,0x2c140a05016280b]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8_8 : List (List Nat) := [[w5,w100,w127,w153,w177,w194],[w59,w100,w127,w153,w177,w191,w195],[w85,w100,w127,w153,w177,w191,w195],[w100,w127,w177,w185,w195],[w17,w100,w127,w153,w177,w191,w195],[w2,w100,w127,w153,w172,w191],[w17,w100,w127,w153,w172,w177,w191],[w100,w127,w129,w153,w177,w191,w195],[w2,w100,w127,w129,w153,w177,w191],[w2,w100,w125,w127,w153,w177,w191],[w61,w100,w127,w153,w177,w191,w195],[w34,w100,w127,w153,w177,w191,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_8 : LevelN true n117_T 8 n117_d8_8 :=
  levelStep_fast (nl := 74) (nx := n117_x7) (hintWords 512 7 [0x322c0c48831880c,0x314180a070381517,0x3e280c62b14181c,0x381c0a620898822,0x281ec40e070440a,0x314140e070281e0a,0x28140f07b14381c,0x31414c5070281e0f,0x298a1c07b14140e,0x104004008701e0a,0x100801020800801,0x40801058040801,0x100207010100206,0x41220020051002,0x2c0804008244004,0x40820068100801,0x44004008800801,0x804020020080420,0x40204100104020,0x424020082c0204,0x800209100100202,0x2c0804008100801,0x80020b008080201,0x4160104824020b,0x9102001024120b,0x24042105808160b,0x160b000801220,0x34400400010400d,0x141c00070140c00,0x1c000709a240004,0x1400048006867,0x100a0600024000a,0x4000058141800,0x141c00070180020,0x1a206000191200,0x2c00000d8003600,0x384005058180005,0x4020098802405,0x1440050282c4000,0x6800028380a13,0x380a0502814680e,0x481613448000034,0x14000b058640a05,0xd82e36760d9b800,0x3c46d191b4606c17,0x5c2e170b8d9f436,0x40e3f1e8ec72371a,0x5c2e170bc3a0b04,0x4802e170b85c2e17,0x2c01259248e4521,0x10000410034000b,0x1c67030001a20,0x10100c00018160e,0x1200410200e00,0x1c000900028000a,0x48100c000100e08,0x400010000240b,0x2240007448010407,0x20800004101c0008,0x1c100b00001b200,0x48400b0581c0e00,0x4020040202420,0x4810080902c4000,0x1689040201620,0x20100b44a000089,0x21120000225000b,0x2c1019040202408,0x4c1813060001000,0x5c260b09830260c,0x20024140982c320c,0x4842210904c1813,0x48240b059cce60b,0x84168006031000b,0x20016121082c1612,0x2c160b05a00180c,0x2c2e800585c180b,0x20160b05a001680,0x68ce1204048ce1a,0x2c38080e19c1608,0x2032080381c100b,0x20010820401c1007,0x490067160205867,0x20904070581c2407,0x1c0e080582c0e89,0x1c10084481c1607,0x1db2824101d0082,0x20240b05848240b,0x4810080902c2408,0x20100b400482480,0x225120844820160b,0x21128005a25060b,0x200100b0402c3212,0x10400844a0c1089,0x40820100100201,0x100204100100204,0x800802010800220,0x104004100804020,0x40201008100801,0x800801010042602,0x100204020044001,0x40c010084c0804,0x4c0404008380204,0x800801038080801,0x100209100100209,0x100804008340804,0x40401020043213,0x241201440800213,0x81209098042601,0x4c0413098082620,0x4c4009100240413,0x834130d04c8a45,0x4c341a0d0683413,0x21026130984c2613,0x8041922a102613,0x80e020c9148a21,0x114e6450c81c8a13,0x308a84228080413,0x68041a098300445,0x4c04020104c0402,0x8581301068041a,0x4c0413010702613,0x2102602038080e02,0x4c040c4204c041c,0x2201884098080413,0x4c041342221080c,0x4c26131084c0413,0x6834440d04c3413,0x4c88190d04c341a,0x4c261a098688813,0x680e1a0d1102613,0x68341a2201c8821,0x688873399108821,0x11c180c23868341a,0x84881a220683444,0x683444109103444,0x68881a0d01c8807,0x110421a0d110181a,0x110341a221108844,0x11034440d110341a,0x1110c0c22068881a,0x68341a0d0690c47,0x10020401810021a,0x100204020040803,0x40c01020041c01,0x24004040081c0404,0xc08010480c0801,0x10028001810020d,0x1002010200c1a03,0x84001100100203,0x804003018800802,0x4020a008104004,0xc0202008080801,0x406010480c0801,0x4040100a000604,0x2412010780c021b,0x812090d8043601,0x2000480400081e03,0x280609018240421,0x280a04050100a0e,0x14080a020141a0a,0x141c0a050280a0d,0x28140a0281c1407,0x28140a050142009,0x141405058140c05,0xa44221148180a09,0x70381c028281405,0x14160a05028141c,0xa40a0a050141605,0x28140a050845221,0x141405058140a0b,0x141e0a050280a0a,0x141c0502828140a,0x28140a070280a0a,0x2c380502a00160a,0x140a02814160a]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8_9 : List (List Nat) := [[w100,w127,w153,w157,w177,w191,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_9 : LevelN true n117_T 8 n117_d8_9 :=
  levelStep_fast (nl := 74) (nx := n117_x7) (hintWords 32 12 [0x2294a5294a94a52,0x5294ae4e7c229ca,0x229aa5294a5ad6b,0x5294a94e72229aa,0x5294a5294a5ad6b,0x5294a5294a7a94a,0x329ca3a8ea5296a,0x529504a94a5294a,0x5a94a539495194b,0x296a5294be2d6b]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8 : List (List Nat) := (((n117_d8_0 ++ n117_d8_1) ++ (n117_d8_2 ++ (n117_d8_3 ++ n117_d8_4))) ++ ((n117_d8_5 ++ n117_d8_6) ++ (n117_d8_7 ++ (n117_d8_8 ++ n117_d8_9))))
theorem n117_l8 : LevelN true n117_T 8 n117_d8 := (LevelN_append (LevelN_append (LevelN_append n117_l8_0 n117_l8_1) (LevelN_append n117_l8_2 (LevelN_append n117_l8_3 n117_l8_4))) (LevelN_append (LevelN_append n117_l8_5 n117_l8_6) (LevelN_append n117_l8_7 (LevelN_append n117_l8_8 n117_l8_9))))
def n117_x8 := toC16 n117_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_len8 : 109 = n117_d8.length := by decide +kernel
def n117_d9_0 : List (List Nat) := [[w78,w100,w127,w153,w177,w191,w195],[w37,w100,w127,w153,w177,w191,w195],[w25,w100,w127,w153,w177,w191,w195],[w92,w100,w127,w153,w177,w191,w195],[w6,w100,w127,w153,w177,w191,w195],[w99,w100,w127,w153,w177,w191,w195],[w0,w100,w127,w153,w177,w191,w195],[w100,w127,w153,w169,w177,w191,w195],[w27,w100,w127,w153,w177,w191,w195],[w100,w110,w127,w153,w177,w191,w195],[w50,w100,w127,w153,w177,w191,w195],[w100,w127,w153,w177,w191,w192,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l9_0 : LevelN true n117_T 9 n117_d9_0 :=
  levelStep_fast (nl := 109) (nx := n117_x8) (hintWords 512 7 [0x342412020542404,0x5c081206b700812,0x10240d0b810240d,0x481a0f020481add,0x342404090343004,0x102415020480812,0x102a04068480812,0x54081f020680815,0x101a04090102404,0x101a0409034080d,0x481a04068101ade,0x34340d090101a04,0x3803e0d6f8881a1e,0x69c21f09034240d,0x48341209069c422,0x10241f0907c34e3,0x5c08150a8102412,0x102e490b011cae4,0x3a1ce4f0205c92e6,0x241e04078243004,0x640819108480818,0x102a04090102421,0x3a42a15020542415,0x540815023a82a04,0x4808eb0a8540809,0x102404090104204,0x25da0409011d812,0x8408ee108101204,0x24924924925de04,0x8424f104889e022,0x3cc4422790242421,0x49ea2110bd02409,0x542c06090244209,0x182c0e7b018240e,0x182c0e0a8580c12,0x581c17030581c17,0x3830060b0381e06,0x480c16070640c12,0x180ce90a8540c15,0x542c16030580c16,0x183606070183806,0x381c06031cc0c15,0x6c1c170e0702e06,0x19f07339bdc1c1b,0x182e0e030380c0e,0x381c06070182e0e,0x5c2e0e0b86c3617,0x38360e0e05ce61c,0x1c24f90a93c0e1b,0x5c2e1203b99f6fa,0x1c2e070b05c2e07,0x881e070c0602a15,0x640e127e0600e0f,0x540e150901c3219,0x540e170a81dd415,0x13c0e150a81c2a07,0x540e15038542a07,0x5c2e170b81c2a07,0x8844180b81c0e17,0x1c2efe0c865fa18,0x604417110602e07,0x5c30170c8642e17,0x1c2e170385c4407,0x8832190c01c2e19,0x601e12050541e0f,0x281e0a0903c1e0a,0x3c1418050581418,0x28302c07828302c,0x28320c090281e0f,0x542a150a848180f,0x54141b0d8282aeb,0x3c140f07854582c,0x54180c0a83c2a0f,0xb0588d0506c360a,0x31fe0f050281e8d,0x28360a0d82a000c,0x6c1418050281e0a,0x3c140a0c0b0360a,0xb11a0c062351a2c,0x54241205030140c,0x48240b09048240b,0x481619058481612,0x2c32130902c320b,0x3d0012058642612,0x48240b0ca00240b,0x542a0b090482412,0x5500150984c2a0b,0x4824120a8490015,0x4816120902c240b,0x2002412400482613,0x2c161209048240b,0x2e022205a281613,0x200160b0582e0480,0x481613820882703,0x201000b058642613,0x84240c09048240b,0x641812108641905,0x302e730b0320c73,0x41c32190605c3219,0x301e0c07830320c,0x8442120a8541818,0x542a15399cc2a12,0x48e60c061cc2a15,0x482415090541812,0x842421090842421,0x321021108301812,0x1cd127344884320c,0x4a1473064241873,0x30190b39848180c,0x64180c86848e70c,0x10080c060301812,0x10080e020340804,0x54081602054090e,0x6c0809020700817,0x481a04108102404,0x5c0817020481a17,0x101a04068101a17,0x34080d02034080d,0x341c0d070342412,0x381a17048342e0e,0x342e040b8341c0d,0x3c08180685c0817,0x10240d0c0101e0d,0x5c1212020641a19,0x842e120485c361b,0x6c121b048482e21,0x48240d0a848240d,0x5c240d090481b0f,0x68240d0b868240d,0x481a0f070481a17,0x34241209034300e,0x342412068482412,0x683417068381c0d,0x48240e0d86c1ca4,0x34240d090342412,0x34340d0d0342e12,0x481a12068381a1f,0x5c1c0d07034340d,0x381a0e0685c1c0d,0x4834170d8682e0e,0x6c1c1a0b8483412,0x482a1209034360e,0x482412068481b10,0x5c1a17270341aec,0x7d1a4e0f938341a,0x48240d090482412,0x34240d0b834240d,0x7c240d0b8483417,0x481a180f8481a0f,0x342412090342412,0x483417068341a12,0x7c1a120d0481a17,0x34240d090343e0d,0x342e170685c1a1a,0x7c240d090342e1f,0x48241a0b85c3417,0x7c241f0d05c241a,0x540815023980812,0x5c08170b8122204,0x682e1a0b8102e1a,0x101e1a0c0102412,0x64341202060340f,0x11bc04090683204,0x102e040b811da04,0x2340809020680817,0x5c3404108102404,0x10241a0b8103404,0x68081a0b8483417,0x682e040d0103404,0x242e170b8242e1a,0x5c1212108842417,0x682e120d05c2e1a,0x481221048682e21,0x6c080a020100804,0x101204160104404,0x101e0411010080a,0x10180409054080f,0x7c081f0207c080a,0x102409078481204,0x7c081f07860080f,0x28121b0506c1404,0x102e0a46824140f,0x6c15120503c080f,0x3c140a46824360a,0x3c080f022343e09,0x234180c468482e1f,0x241409090481212,0x643e0f020483e0a,0x2404]) n117_cfg n117_l8 n117_len8 rfl (by decide +kernel)
def n117_d9_1 : List (List Nat) := [[w7,w100,w127,w153,w177,w191,w195],[w100,w122,w127,w153,w177,w191,w195],[w100,w127,w153,w177,w191,w195,w198],[w1,w100,w127,w153,w177,w191,w195],[w58,w100,w127,w153,w177,w191,w195],[w100,w127,w153,w177,w191,w194,w195],[w100,w127,w153,w177,w194,w195],[w31,w100,w127,w153,w177,w195],[w100,w127,w153,w177,w191,w195,w199],[w33,w100,w127,w153,w177,w191,w195],[w100,w127,w153,w170,w177,w195],[w8,w100,w127,w153,w177,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l9_1 : LevelN true n117_T 9 n117_d9_1 :=
  levelStep_fast (nl := 109) (nx := n117_x8) (hintWords 512 7 [0x24240d0a824240d,0x34240d090481a22,0x481a17068481b13,0x251a1a090342e1a,0x342409090341e12,0x341209068481212,0x6834220686c360d,0x3024090502812a6,0x341a0d06834240c,0x481212068681a1a,0x241a090683c2409,0x3c140d0d834340d,0x6c1a1b06a34120d,0x48340f050691a09,0x28121a468303412,0x842a21090341409,0x844212068481b14,0x3f41af7340341aee,0x7dfe680f9a0341a,0x34170810884240b,0x362a0d090342412,0x5c34120685c1a12,0x7c240d8b068240d,0x4816180f8481a0f,0x681a0d068341a12,0x843e0d0f834340d,0x34240b090342412,0x36311706a181a1a,0x7c160d05836321f,0x48161a8da38351a,0x7d000b0d470261a,0x10320402010080b,0x240819020640873,0x101804090101804,0x1032040a8102404,0x102404090102412,0x840809020240812,0x102404090302412,0x24e6b239ac82412,0x30251e048323a0c,0x10320409048240c,0x30191f048482419,0x64180c090481320,0x640819020482412,0x241809060242412,0x4812190203c0812,0x54241206848240c,0x48240d0c848240d,0x34240d90834240d,0x481a170d0481a17,0x341e1f09036441a,0x342412060603e12,0x34e673068344221,0x30181f5a8683419,0x48320c06048241f,0x34340d068341a0d,0x481a1f0687c1a1a,0x681a1209084240c,0x7c1b2306034e60d,0x4943e12068301b24,0x6824120d498181a,0x303e0c0f868320c,0x1024040a8102404,0x2c2404090480927,0x480817058480928,0x125213090102e13,0x6012120203c1212,0x10081202048240b,0x3f808f80202c08ef,0x120004048102604,0x48080b02084080b,0x101204098102404,0x8424040902c0809,0x25100b0982c2412,0x2c172c0482e572a,0x4b9201396824160b,0x2e5e13098481609,0x884622058250009,0x70440a070381423,0x281e0a11038461c,0x3c14220788c1c0f,0x3018220a83c2c0a,0x702e0a070381423,0x281e0a468382e1c,0x4c01e1207a341c0f,0x3e620f090281e0a,0x38152a060322f32,0x3c2e0a0705c1417,0x291a0f0b8281e0a,0x381c0a070281e18,0x5c1c0f0503c1417,0x701e0a078282e1c,0x702e0c0605c2e17,0x3c148d0703c1e0a,0x481e0c078291a0e,0x4d0320f0603c1533,0x5c46f011b7c240a,0x8c2e230b88c2e23,0x42447011183c1e22,0x5c2e170b85c2e23,0x4dc1e0f9b4d42e17,0x5c2f2b91c763138,0x2342e170b85c2e17,0x3c2e170b85c2e17,0x5c2e170b85c2e0f,0x4f2760f9d4e42e17,0x234301808040300f,0x5c30174685d1a18,0x611a180b85c3017,0x402e1078841c08d,0x40820170805c2017,0x5c2e170b8421410,0x4923d190b85c2e17,0x5c2e170b85c2f2c,0x5c2e170b85c2e17,0x381612108842417,0x39a01c0e064160e,0x2c180c05838361b,0x2c2c0e0a838320b,0x84240b070381615,0x2c1c1b0d8384212,0x641c120582c180c,0x2c1c0b9e82c240e,0x5c1c0b0b838160e,0x481619058482e0b,0x6c361707048240b,0x64180c0b82c1c17,0x641c190705c160b,0x2c160e0d82c2e0b,0x3c16190703c1c18,0x54241205864320b,0x48240b9f048240b,0x481612090481612,0x481617098481619,0x2c1e0e0902c2e13,0x482412058601c12,0x2c1c0e058482412,0x6c360e6884c2617,0x38160b09048160e,0x38241309848160e,0x2c241205838361b,0x5c1c0b0702c260b,0x4816120585c1c0b,0x6c2617070482e0b,0x5c26130902c2617,0x45c20b0706c160b,0x6022170885c22f2,0x442e110b8443011,0x5c2e1708c2c2303,0x5c2e1846a343017,0x625b258fc682e17,0x602e179fa342e17,0x5c2e170b85c2e17,0x23430174685c2e17,0x5c2e170b85d1a18,0x2341e22079081e17,0x5c1e170b83d1a0f,0x3d1a0f0ba342e17,0x1082e4279909c48d,0x41084172105c8417,0x5c2e170b90a1842,0x49a411b0b85c2e17,0x5c2e170b85c2f2e,0x5c2e170b85c2e17,23]) n117_cfg n117_l8 n117_len8 rfl (by decide +kernel)
def n117_d9_2 : List (List Nat) := [[w100,w127,w153,w172,w177,w191,w195],[w100,w127,w153,w172,w177,w191],[w2,w100,w127,w153,w177,w191,w195],[w2,w100,w127,w153,w177,w191],[w100,w127,w153,w177,w191,w195,w201],[w9,w100,w127,w153,w177,w191,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l9_2 : LevelN true n117_T 9 n117_d9_2 :=
  levelStep_fast (nl := 109) (nx := n117_x8) (hintWords 512 7 [0x5d040b090482412,0x500241509048160b,0x20104130985c240b,0x208241205a011a82,0x48240b0902e1a12,0x48241209048160b,0x200241309848240b,0x48241205a002412,0x2c240b0902c2412,0x4c16120585c1617,0x5c2e0b0b85c1617,0x5c16120585d000b,0x6424130902c2e0b,0x200240b07a00240b,0x4c2e80090481618,0x4c24170984c2e17,0x48161205d042417,0x48240b46a011a80,0x2082e820b849e882,0x5d0417095090412,0x5c248246a091a82,0x482412090482e12,0x234248d0905c2417,0x5c2e170905c2e12,0x5c2e170b85c2e17,0x2342417a085c2e17,0x5c2e170b85d1a12,0x541815098641817,0x328613090303213,0x5c2619060482619,0x4824130b84c320c,0x4c1e0c0784c320c,0x8442120c8642618,0x4c3214399cc3212,0x4ce60c061cc2813,0x502619060501819,0x4c2612108484212,0x4702621060302421,0x5e5e130c830320c,0x302e0c399cc2613,0x30320c0b84c2e73,0x3026173985c2619,0x4e82120b84c2617,0x311a130905c2619,0x50328d098641819,0x668a19a20643214,0x642f410b85c3217,0x51ea1471a34328d,0x5c28170a05c2817,0x5c2e14468511a14,0x2342e170b85c2e17,0x5c2e170ba351a8d,0x5c2e170b85c2e17,0x8424170b85c2e17,0x64141b0d8282421,0x200140a40368582c,0x283280400301880,0x6c14154003c140f,0x200421210848141b,0x200180c40200140a,0x200240a078282480,0x28141b0506c1546,0x28360a46828140f,0x3c140f0505c141b,0x3c140a46a028e0a,0x200320c062350080,0x2001e0a078291a80,0x281e800903d0017,0x3c3280090481412,0x48240a0a848240a,0x481412090481422,0x2a900a090282412,0x5c26120505c1412,0x3c240a4684c240a,0x48241209048240b,0x4c26220506c360a,0x3016800502900db,0x48141b0d828160c,0x200140a400482613,0x28260a05830180b,0x234140a07828141b,0x291a8005828160a,0x4c26120584c1e0a,0x200240a0902c168d,0x240f]) n117_cfg n117_l8 n117_len8 rfl (by decide +kernel)
def n117_d9 : List (List Nat) := (n117_d9_0 ++ (n117_d9_1 ++ n117_d9_2))
theorem n117_l9 : LevelN true n117_T 9 n117_d9 := (LevelN_append n117_l9_0 (LevelN_append n117_l9_1 n117_l9_2))
def n117_x9 := toC16 n117_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_len9 : 30 = n117_d9.length := by decide +kernel
def n117_d10_0 : List (List Nat) := [[w100,w127,w153,w177,w191,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l10_0 : LevelN true n117_T 10 n117_d10_0 :=
  levelStep_fast (nl := 30) (nx := n117_x9) (hintWords 256 8 [0x15de151715dd15dc,0x15e0158d151715df,0x17e4e31715e215e1,0x8de8e78de61717e5,0x17171717ecebeae9,0xf017ef8d17eeed17,0x17f38d17f28df117,0xf88d17f7f617f5f4,0xf98d]) n117_cfg n117_l9 n117_len9 rfl (by decide +kernel)
def n117_d10 : List (List Nat) := n117_d10_0
theorem n117_l10 : LevelN true n117_T 10 n117_d10 := n117_l10_0
def n117_x10 := toC16 n117_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_len10 : 1 = n117_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_L : LowN true n117_R n117_T 11 :=
  lowSearch n117_B n117_l10 (by decide +kernel)


def raw : Nat := 3733548759839202000
def wit : Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [12, 2]⟩, ⟨.not, [15]⟩, ⟨.and, [17, 16]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n117_T) (V := 13) (p0 := 4) (p1 := 5) (p2 := 7) (p3 := 47)
    (by decide +kernel) (by decide +kernel) n117_B n117_L h hlt

end PEqualNP.Outside.V_meta_127836__k13

theorem PEqualNP.Outside.V_meta_127836__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3733548759839202000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3733548759839202000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127836__k13.upper, PEqualNP.Outside.V_meta_127836__k13.lower⟩
