import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127484__k13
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


def w0 : Nat := 0xc0c0c0c

def w1 : Nat := 0xf000f00

def w2 : Nat := 0xf0f0000

def w3 : Nat := 0xf0f0a0a

def w4 : Nat := 0x30f030f0

def w5 : Nat := 0x55550000

def w6 : Nat := 0xaaaaaaaa

def w7 : Nat := 0xb0b0b0b0

def w8 : Nat := 0xbbbbaaaa

def w9 : Nat := 0xcccccccc

def w10 : Nat := 0xeeaaeeaa

def w11 : Nat := 0xeeeeeeee

def w12 : Nat := 0xf0f0f0f0

def w13 : Nat := 0xf4f4f4f4

def w14 : Nat := 0xfcf0fcf0

def w15 : Nat := 0xfcfcf0f0

def w16 : Nat := 0xff00ff00

def w17 : Nat := 0xffff0000

def w18 : Nat := 0xffffaaaa

def w19 : Nat := 0xffffcccc

def w20 : Nat := 0xaaaa0000aaaa

def w21 : Nat := 0xcccc0000cccc

def w22 : Nat := 0xff000000ff00

def w23 : Nat := 0xffff0000fcfc

def w24 : Nat := 0xaa00aa00aa00aa

def w25 : Nat := 0xcc00cc00cc00cc

def w26 : Nat := 0xf000f000f000f0

def w27 : Nat := 0xfc00fc00fc00fc

def w28 : Nat := 0x300030003000300

def w29 : Nat := 0x303000003030000

def w30 : Nat := 0x333000003330000

def w31 : Nat := 0x500050005000500

def w32 : Nat := 0x555000005550000

def w33 : Nat := 0xa000a000a000a00

def w34 : Nat := 0xa0a0a0a0a0a0a0a

def w35 : Nat := 0xa0a0a0a0f0f0a0a

def w36 : Nat := 0xaaa00000aaa0000

def w37 : Nat := 0xaaa0aaa0aaa0aaa

def w38 : Nat := 0xafa0afa0afa0afa

def w39 : Nat := 0xb0b0a0a0b0b0a0a

def w40 : Nat := 0xc000c000c000c00

def w41 : Nat := 0xc0c0c0c0c0c0c0c

def w42 : Nat := 0xccc00000ccc0000

def w43 : Nat := 0xccc0ccc0ccc0ccc

def w44 : Nat := 0xe0a0e0a0e0a0e0a

def w45 : Nat := 0xe0eeeee0e0eeeee

def w46 : Nat := 0xeee0eee0eee0eee

def w47 : Nat := 0xf000f000f000f00

def w48 : Nat := 0xf00ff000f00ff00

def w49 : Nat := 0xf0f00000f0f0000

def w50 : Nat := 0xf0f0a0a0f0f0a0a

def w51 : Nat := 0xfff00000fff0000

def w52 : Nat := 0x1050f0f01050f0f0

def w53 : Nat := 0x1111000011110000

def w54 : Nat := 0x1111ffff1010f0f0

def w55 : Nat := 0x2222222222222222

def w56 : Nat := 0x22aa22aa22aa22aa

def w57 : Nat := 0x22ee000022ee0000

def w58 : Nat := 0x22ee22ee22ee22ee

def w59 : Nat := 0x2323000023230000

def w60 : Nat := 0x3030303030303030

def w61 : Nat := 0x3222322232223222

def w62 : Nat := 0x3232323232323232

def w63 : Nat := 0x32fe30f032fe30f0

def w64 : Nat := 0x3300330033003300

def w65 : Nat := 0x3333000033330000

def w66 : Nat := 0x33ff000030fc0000

def w67 : Nat := 0x33ff000033ff0000

def w68 : Nat := 0x33ff33ff00000000

def w69 : Nat := 0x33ff33ff30f030f0

def w70 : Nat := 0x33ff33ff30fc30fc

def w71 : Nat := 0x4444444444444444

def w72 : Nat := 0x44444444ffff4444

def w73 : Nat := 0x5050505050505050

def w74 : Nat := 0x5444544454445444

def w75 : Nat := 0x5500550055005500

def w76 : Nat := 0x5555000055550000

def w77 : Nat := 0x5555000077ff0000

def w78 : Nat := 0x5555444455554444

def w79 : Nat := 0x5555555544004400

def w80 : Nat := 0x5555555544444444

def w81 : Nat := 0x5555555555550000

def w82 : Nat := 0x55ff000055ff0000

def w83 : Nat := 0x7373505073735050

def w84 : Nat := 0x7575303075753030

def w85 : Nat := 0x7777000077770000

def w86 : Nat := 0x8888000088880000

def w87 : Nat := 0x8888888888888888

def w88 : Nat := 0x8a8a00008a8a0000

def w89 : Nat := 0xa0a0a0a0a0a0a0a0

def w90 : Nat := 0xa0a0f0f0a0a0f0f0

def w91 : Nat := 0xa8a8fcfca8a8fcfc

def w92 : Nat := 0xaa00aa00aa00aa00

def w93 : Nat := 0xaa88aa88aa88aa88

def w94 : Nat := 0xaaaa0000aaaa0000

def w95 : Nat := 0xaaaaaaaa88008800

def w96 : Nat := 0xaaaaaaaaaaaaaaaa

def w97 : Nat := 0xaaaaaaaaeeeeeeee

def w98 : Nat := 0xaaaaaaaaffffaaaa

def w99 : Nat := 0xaaaaeeeeaaaaeeee

def w100 : Nat := 0xaaaaffaaaaaaffaa

def w101 : Nat := 0xaaff0000aaff0000

def w102 : Nat := 0xaeaeaeaeaeaeaeae

def w103 : Nat := 0xafaf0000afaf0000

def w104 : Nat := 0xafffaaaaafffaaaa

def w105 : Nat := 0xb0b0b0b0b0b0b0b0

def w106 : Nat := 0xbaba0000baba0000

def w107 : Nat := 0xbabababababababa

def w108 : Nat := 0xbb00bb00bb00bb00

def w109 : Nat := 0xbbbb0000bbbb0000

def w110 : Nat := 0xbbbbaaaabbbbaaaa

def w111 : Nat := 0xc0c0c0c0c0c0c0c0

def w112 : Nat := 0xc0c0f0f0c0c0f0f0

def w113 : Nat := 0xc8c8c8c8c8c8c8c8

def w114 : Nat := 0xc8c8fafac8c8fafa

def w115 : Nat := 0xcc000000cf030000

def w116 : Nat := 0xcc000000eeaa0000

def w117 : Nat := 0xcc00cc00cc00cc00

def w118 : Nat := 0xcc00cc00eeaaeeaa

def w119 : Nat := 0xcc00cc00fcf0fcf0

def w120 : Nat := 0xcc00cc00ffffcc00

def w121 : Nat := 0xcc00ff00cc00ff00

def w122 : Nat := 0xcccc0000cccc0000

def w123 : Nat := 0xcccccccccccccccc

def w124 : Nat := 0xce0ace0ace0ace0a

def w125 : Nat := 0xcf00cf00cf00cf00

def w126 : Nat := 0xcfcf0000cfcf0000

def w127 : Nat := 0xdcdc0000dcdc0000

def w128 : Nat := 0xdcdc5050dcdc5050

def w129 : Nat := 0xdcdcdcdcdcdcdcdc

def w130 : Nat := 0xdd00dd00dd00dd00

def w131 : Nat := 0xdd110000dd110000

def w132 : Nat := 0xdd550000dd550000

def w133 : Nat := 0xdd55cc00dd55cc00

def w134 : Nat := 0xdddd0000dddd0000

def w135 : Nat := 0xddddccccddddcccc

def w136 : Nat := 0xe0e0e0e0e0e0e0e0

def w137 : Nat := 0xe0e0eeeee0e0eeee

def w138 : Nat := 0xeaeaeaeaeaeaeaea

def w139 : Nat := 0xee00ee00ee00ee00

def w140 : Nat := 0xeeaa0000eeaa0000

def w141 : Nat := 0xeeaa0000fefaf0f0

def w142 : Nat := 0xeeaacc00eeaacc00

def w143 : Nat := 0xeeaaeeaa0000eeaa

def w144 : Nat := 0xeeaaeeaaeeaaeeaa

def w145 : Nat := 0xeeee0000eeee0000

def w146 : Nat := 0xeeeeaaaaeeeeaaaa

def w147 : Nat := 0xeeeecc00eeeecc00

def w148 : Nat := 0xeeeeeeeeeeeeeeee

def w149 : Nat := 0xf000f000f000f000

def w150 : Nat := 0xf000ff00f000ff00

def w151 : Nat := 0xf0f00000f0f00000

def w152 : Nat := 0xf0f0f0f0f0f0f0f0

def w153 : Nat := 0xf2f2f2f2f2f2f2f2

def w154 : Nat := 0xf300f000f300f000

def w155 : Nat := 0xf300f300f300f300

def w156 : Nat := 0xf303f000f303f000

def w157 : Nat := 0xf3330000f3330000

def w158 : Nat := 0xf333f000f333f000

def w159 : Nat := 0xf3f0f3f0f3f0f3f0

def w160 : Nat := 0xf3f3f0f0f3f3f0f0

def w161 : Nat := 0xf400f400f400f400

def w162 : Nat := 0xf4f4f4f4f4f4f4f4

def w163 : Nat := 0xf500f500f500f500

def w164 : Nat := 0xf5550000f5550000

def w165 : Nat := 0xf555f000f555f000

def w166 : Nat := 0xf5f0f5f0f5f0f5f0

def w167 : Nat := 0xf5f5f5f5f4f0f4f0

def w168 : Nat := 0xf5f5f5f5f4f4f4f4

def w169 : Nat := 0xf888f000f888f000

def w170 : Nat := 0xfa00fa00fa00fa00

def w171 : Nat := 0xfa8af000fa8af000

def w172 : Nat := 0xfaaa0000faaa0000

def w173 : Nat := 0xfaaaf000faaaf000

def w174 : Nat := 0xfaaafaaafaaafaaa

def w175 : Nat := 0xfaf0faf0faf0faf0

def w176 : Nat := 0xfafa0000fafa0000

def w177 : Nat := 0xfafaaaaafafaaaaa

def w178 : Nat := 0xfafafafafafafafa

def w179 : Nat := 0xfc00fc00fc00fc00

def w180 : Nat := 0xfc8cf000fc8cf000

def w181 : Nat := 0xfccc0000fccc0000

def w182 : Nat := 0xfcccf000fcccf000

def w183 : Nat := 0xfcccfcccfcccfccc

def w184 : Nat := 0xfcf0fcf0fcf0fcf0

def w185 : Nat := 0xfcfc0000fcfc0000

def w186 : Nat := 0xfcfcccccfcfccccc

def w187 : Nat := 0xfcfcf0f0fcfcf0f0

def w188 : Nat := 0xfcfcfcfcfcfcfcfc

def w189 : Nat := 0xfeeefeeefeeefeee

def w190 : Nat := 0xfefaf0f0fefaf0f0

def w191 : Nat := 0xfefafcf0fefafcf0

def w192 : Nat := 0xfefe0000fefe0000

def w193 : Nat := 0xfefef0f0fefef0f0

def w194 : Nat := 0xfefefcf0fefefcf0

def w195 : Nat := 0xff000000ff000000

def w196 : Nat := 0xff00cc00ff00cc00

def w197 : Nat := 0xff00ff00cc00cc00

def w198 : Nat := 0xff00ff00fc00fc00

def w199 : Nat := 0xff00ff00ff00ff00

def w200 : Nat := 0xff0aff0aff0aff0a

def w201 : Nat := 0xff33cc00ff33cc00

def w202 : Nat := 0xffaaaaaaffaaaaaa

def w203 : Nat := 0xffccffccffccffcc

def w204 : Nat := 0xfff0ff00fff0ff00

def w205 : Nat := 0xfff0fff0fff0fff0

def w206 : Nat := 0xffff000033330000

def w207 : Nat := 0xffff000055550000

def w208 : Nat := 0xffff0000cc000000

def w209 : Nat := 0xffff0000cccc0000

def w210 : Nat := 0xffff0000f0ff0000

def w211 : Nat := 0xffff0000f3f30000

def w212 : Nat := 0xffff0000fafa0000

def w213 : Nat := 0xffff0000fcfc0000

def w214 : Nat := 0xffff0000ffff0000

def w215 : Nat := 0xffff33fffefe30f0

def w216 : Nat := 0xffffaaaaffffaaaa

def w217 : Nat := 0xffffcc00dd55cc00

def w218 : Nat := 0xffffcc00fcfccc00

def w219 : Nat := 0xffffcc00ffffcc00

def w220 : Nat := 0xffffccccffffcccc

def w221 : Nat := 0xfffff0f0fcf0f0f0

def w222 : Nat := 0xfffff0f0fcfcf0f0

def w223 : Nat := 0xffffffff00000000

def w224 : Nat := 0xffffffff0000cccc

def w225 : Nat := 0xffffffff0000ff00

def w226 : Nat := 0xffffffff1050f0f0

def w227 : Nat := 0xffffffff33330000

def w228 : Nat := 0xffffffff44444444

def w229 : Nat := 0xffffffff55005500

def w230 : Nat := 0xffffffff55550000

def w231 : Nat := 0xffffffffaaaaaaaa

def w232 : Nat := 0xffffffffcc00cc00

def w233 : Nat := 0xffffffffcccc0000

def w234 : Nat := 0xffffffffcccccccc

def w235 : Nat := 0xfffffffff0f0f0f0

def w236 : Nat := 0xfffffffff4f4f4f4

def w237 : Nat := 0xfffffffffafafafa

def w238 : Nat := 0xfffffffffcf0fcf0

def w239 : Nat := 0xfffffffffcfcf0f0

def w240 : Nat := 0xfffffffffcfcfcfc

def w241 : Nat := 0xffffffffff000000

def w242 : Nat := 0xffffffffffff0000

def w243 : Nat := 0xfffffffffffff0f0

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
def n3_K16 := toC16 (n3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 0 0 63 2 6 64 65 0xfff n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_d1_0 : List (List Nat) := [[w87,w89],[w34,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l1_0 : LevelN true n3_T 1 n3_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n3_cfg (LevelN_nil true n3_T 0) rfl rfl (by decide +kernel)
def n3_d1 : List (List Nat) := n3_d1_0
theorem n3_l1 : LevelN true n3_T 1 n3_d1 := n3_l1_0
def n3_x1 := toC16 n3_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len1 : 2 = n3_d1.length := by decide +kernel
def n3_d2_0 : List (List Nat) := [[w87,w96,w152],[w34,w96,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l2_0 : LevelN true n3_T 2 n3_d2_0 :=
  levelStep_fast (nl := 2) (nx := n3_x1) (hintWords 2 64 [2]) n3_cfg n3_l1 n3_len1 rfl (by decide +kernel)
def n3_d2 : List (List Nat) := n3_d2_0
theorem n3_l2 : LevelN true n3_T 2 n3_d2 := n3_l2_0
def n3_x2 := toC16 n3_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len2 : 2 = n3_d2.length := by decide +kernel
def n3_d3_0 : List (List Nat) := [[w96,w123,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3_0 : LevelN true n3_T 3 n3_d3_0 :=
  levelStep_fast (nl := 2) (nx := n3_x2) (hintWords 4 32 [0x6c]) n3_cfg n3_l2 n3_len2 rfl (by decide +kernel)
def n3_d3 : List (List Nat) := n3_d3_0
theorem n3_l3 : LevelN true n3_T 3 n3_d3 := n3_l3_0
def n3_x3 := toC16 n3_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len3 : 1 = n3_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 4 :=
  lowSearch n3_B n3_l3 (by decide +kernel)

def n4_T : Nat := 0x6a6a6a6a6a6a6a6a
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := []
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by simp [n4_Z]
def n4_C : List (Nat × List (Nat × Nat × Nat)) := []
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t :=
  mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [2,8,32,64]
def n4_QM : List Nat := [1,4,16,0x80]
def n4_C16 := toC16 n4_t.cuts
def n4_K16 := toC16 (n4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 0 0 15 4 4 16 0x1111 0xffff n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_d1_0 : List (List Nat) := [[w96,w111]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l1_0 : LevelN true n4_T 1 n4_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n4_cfg (LevelN_nil true n4_T 0) rfl rfl (by decide +kernel)
def n4_d1 : List (List Nat) := n4_d1_0
theorem n4_l1 : LevelN true n4_T 1 n4_d1 := n4_l1_0
def n4_x1 := toC16 n4_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len1 : 1 = n4_d1.length := by decide +kernel
def n4_d2_0 : List (List Nat) := [[w96,w111,w123],[w96,w111],[w41,w96,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l2_0 : LevelN true n4_T 2 n4_d2_0 :=
  levelStep_fast (nl := 1) (nx := n4_x1) (hintWords 2 64 [0]) n4_cfg n4_l1 n4_len1 rfl (by decide +kernel)
def n4_d2 : List (List Nat) := n4_d2_0
theorem n4_l2 : LevelN true n4_T 2 n4_d2 := n4_l2_0
def n4_x2 := toC16 n4_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len2 : 3 = n4_d2.length := by decide +kernel
def n4_d3_0 : List (List Nat) := [[w96,w123,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l3_0 : LevelN true n4_T 3 n4_d3_0 :=
  levelStep_fast (nl := 3) (nx := n4_x2) (hintWords 8 21 [0x5458]) n4_cfg n4_l2 n4_len2 rfl (by decide +kernel)
def n4_d3 : List (List Nat) := n4_d3_0
theorem n4_l3 : LevelN true n4_T 3 n4_d3 := n4_l3_0
def n4_x3 := toC16 n4_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len3 : 1 = n4_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 4 :=
  lowSearch n4_B n4_l3 (by decide +kernel)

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
def n6_d2_0 : List (List Nat) := [[w96,w123,w152]]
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
def n8_d1_0 : List (List Nat) := [[w123,w136],[w129,w152]]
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
def n8_d2_0 : List (List Nat) := [[w123,w148,w152],[w55,w123,w152],[w89,w123,w152],[w73,w123,w152]]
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
def n8_d3_0 : List (List Nat) := [[w96,w123,w152]]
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

def n9_T : Nat := 0x2ce02ce02ce02ce0
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s0 : SliceProp true n9_R n9_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n9_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s1 : SliceProp true n9_R n9_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n9_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s2 : SliceProp true n9_R n9_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n9_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s3 : SliceProp true n9_R n9_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n9_B n8_B n8_L (by decide +kernel)
def n9_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,1,3],false),(0xf0f0,3,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by
  simp only [n9_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n9_s0
  · exact n9_s1
  · exact n9_s2
  · exact n9_s3
def n9_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[]),(0,[(0,0,1)]),(1,[(0,1,2)]),(0,[(0,0,1),(0,0,2)]),(0,[(0,0,2)])]
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[]],[5,6,7,10,11,13],[0,1,2,3,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [32,64,0x80,0x400,0x800,0x2000]
def n9_QM : List Nat := [1,2,4,8,16,0x100,0x200,0x1000,0x4000,0x8000]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 8 8 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_d3_0 : List (List Nat) := [[w96,w111,w117,w152],[w96,w123,w125,w152],[w60,w96,w117,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3_0 : LevelN true n9_T 3 n9_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x175]) n9_cfg (LevelN_nil true n9_T 2) rfl rfl (by decide +kernel)
def n9_d3 : List (List Nat) := n9_d3_0
theorem n9_l3 : LevelN true n9_T 3 n9_d3 := n9_l3_0
def n9_x3 := toC16 n9_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len3 : 3 = n9_d3.length := by decide +kernel
def n9_d4_0 : List (List Nat) := [[w96,w111,w123,w152,w199],[w60,w96,w123,w152,w199],[w96,w117,w123,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l4_0 : LevelN true n9_T 4 n9_d4_0 :=
  levelStep_fast (nl := 3) (nx := n9_x3) (hintWords 16 16 [0x5755575a91238432,0xa81157]) n9_cfg n9_l3 n9_len3 rfl (by decide +kernel)
def n9_d4 : List (List Nat) := n9_d4_0
theorem n9_l4 : LevelN true n9_T 4 n9_d4 := n9_l4_0
def n9_x4 := toC16 n9_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len4 : 3 = n9_d4.length := by decide +kernel
def n9_d5_0 : List (List Nat) := [[w96,w123,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l5_0 : LevelN true n9_T 5 n9_d5_0 :=
  levelStep_fast (nl := 3) (nx := n9_x4) (hintWords 16 16 [0x1111220032232222,0x1011111a19008]) n9_cfg n9_l4 n9_len4 rfl (by decide +kernel)
def n9_d5 : List (List Nat) := n9_d5_0
theorem n9_l5 : LevelN true n9_T 5 n9_d5 := n9_l5_0
def n9_x5 := toC16 n9_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len5 : 1 = n9_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 6 :=
  lowSearch n9_B n9_l5 (by decide +kernel)

def n12_T : Nat := 0xefe0efe0efe0efe
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s0 : SliceProp true n12_R n12_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n12_B n6_B n6_L (by decide +kernel)
def n12_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n12_s0
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800]
def n12_QM : List Nat := [1,0x100,0x1000,0x2000,0x4000,0x8000]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_d3_0 : List (List Nat) := [[w96,w123,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3_0 : LevelN true n12_T 3 n12_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n12_cfg (LevelN_nil true n12_T 2) rfl rfl (by decide +kernel)
def n12_d3 : List (List Nat) := n12_d3_0
theorem n12_l3 : LevelN true n12_T 3 n12_d3 := n12_l3_0
def n12_x3 := toC16 n12_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len3 : 1 = n12_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 4 :=
  lowSearch n12_B n12_l3 (by decide +kernel)

def n14_T : Nat := 0xef00ef00ef00ef0
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s0 : SliceProp true n14_R n14_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n14_B n8_B n8_L (by decide +kernel)
def n14_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by
  simp only [n14_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n14_s0
def n14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[],[4,5,6,7,9,10,11],[0,1,2,3,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [16,32,64,0x80,0x200,0x400,0x800]
def n14_QM : List Nat := [1,2,4,8,0x100,0x1000,0x2000,0x4000,0x8000]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_d4_0 : List (List Nat) := [[w96,w123,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l4_0 : LevelN true n14_T 4 n14_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n14_cfg (LevelN_nil true n14_T 3) rfl rfl (by decide +kernel)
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

def n19_T : Nat := 0x9898989898989898
def n19_R : List Nat := [0,1,2]
def n19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := []
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by simp [n19_Z]
def n19_C : List (Nat × List (Nat × Nat × Nat)) := []
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [8,16,0x80]
def n19_QM : List Nat := [1,2,4,32,64]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 0 0 31 3 5 32 0x421 0x7fff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_d1_0 : List (List Nat) := [[w62,w96]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l1_0 : LevelN true n19_T 1 n19_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n19_cfg (LevelN_nil true n19_T 0) rfl rfl (by decide +kernel)
def n19_d1 : List (List Nat) := n19_d1_0
theorem n19_l1 : LevelN true n19_T 1 n19_d1 := n19_l1_0
def n19_x1 := toC16 n19_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len1 : 1 = n19_d1.length := by decide +kernel
def n19_d2_0 : List (List Nat) := [[w96,w123,w178],[w60,w96,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l2_0 : LevelN true n19_T 2 n19_d2_0 :=
  levelStep_fast (nl := 1) (nx := n19_x1) (hintWords 2 64 [0]) n19_cfg n19_l1 n19_len1 rfl (by decide +kernel)
def n19_d2 : List (List Nat) := n19_d2_0
theorem n19_l2 : LevelN true n19_T 2 n19_d2 := n19_l2_0
def n19_x2 := toC16 n19_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len2 : 2 = n19_d2.length := by decide +kernel
def n19_d3_0 : List (List Nat) := [[w96,w123,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l3_0 : LevelN true n19_T 3 n19_d3_0 :=
  levelStep_fast (nl := 2) (nx := n19_x2) (hintWords 4 32 [0x6c]) n19_cfg n19_l2 n19_len2 rfl (by decide +kernel)
def n19_d3 : List (List Nat) := n19_d3_0
theorem n19_l3 : LevelN true n19_T 3 n19_d3 := n19_l3_0
def n19_x3 := toC16 n19_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len3 : 1 = n19_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 4 :=
  lowSearch n19_B n19_l3 (by decide +kernel)

def n21_T : Nat := 0x8780878087808780
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s0 : SliceProp true n21_R n21_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n21_B n19_B n19_L (by decide +kernel)
def n21_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n21_s0
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[],[7,8,9,10,15],[0,1,2,3,4,5,6,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [0x80,0x100,0x200,0x400,0x8000]
def n21_QM : List Nat := [1,2,4,8,16,32,64,0x800,0x1000,0x2000,0x4000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_d4_0 : List (List Nat) := [[w96,w123,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l4_0 : LevelN true n21_T 4 n21_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x2400]) n21_cfg (LevelN_nil true n21_T 3) rfl rfl (by decide +kernel)
def n21_d4 : List (List Nat) := n21_d4_0
theorem n21_l4 : LevelN true n21_T 4 n21_d4 := n21_l4_0
def n21_x4 := toC16 n21_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len4 : 1 = n21_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 5 :=
  lowSearch n21_B n21_l4 (by decide +kernel)

def n23_T : Nat := 0xacacacacacacacac
def n23_R : List Nat := [0,1,2]
def n23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := []
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by simp [n23_Z]
def n23_C : List (Nat × List (Nat × Nat × Nat)) := []
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [4,8,32,0x80]
def n23_QM : List Nat := [1,2,16,64]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 0 0 15 4 4 16 0x1111 0xffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_d2_0 : List (List Nat) := [[w96,w123,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l2_0 : LevelN true n23_T 2 n23_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n23_cfg (LevelN_nil true n23_T 1) rfl rfl (by decide +kernel)
def n23_d2 : List (List Nat) := n23_d2_0
theorem n23_l2 : LevelN true n23_T 2 n23_d2 := n23_l2_0
def n23_x2 := toC16 n23_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len2 : 1 = n23_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 3 :=
  lowSearch n23_B n23_l2 (by decide +kernel)

def n24_T : Nat := 0xacccacccacccaccc
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s0 : SliceProp true n24_R n24_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n24_B n23_B n23_L (by decide +kernel)
def n24_Z : List SliceD := [(0xf0f0,3,[0,1,3],false)]
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n24_s0
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [4,8,64,0x80,0x400,0x800,0x2000,0x8000]
def n24_QM : List Nat := [1,2,16,32,0x100,0x200,0x1000,0x4000]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_d3_0 : List (List Nat) := [[w96,w123,w152,w199]]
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

def n25_T : Nat := 0x1a1a1a1a1a1a1a1a
def n25_R : List Nat := [0,1,2]
def n25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := []
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by simp [n25_Z]
def n25_C : List (Nat × List (Nat × Nat × Nat)) := []
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [2,8,16]
def n25_QM : List Nat := [1,4,32,64,0x80]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 0 0 31 3 5 32 0x421 0x7fff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_d1_0 : List (List Nat) := [[w96,w105],[w138,w152]]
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
def n25_d2_0 : List (List Nat) := [[w96,w148,w152],[w71,w96,w152],[w96,w111,w152],[w60,w96,w152]]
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
def n25_d3_0 : List (List Nat) := [[w96,w123,w152]]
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

def n26_T : Nat := 0x788078807880788
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s0 : SliceProp true n26_R n26_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n26_B n25_B n25_L (by decide +kernel)
def n26_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n26_s0
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[3,7,8,9,10],[0,1,2,4,5,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [8,0x80,0x100,0x200,0x400]
def n26_QM : List Nat := [1,2,4,16,32,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_d4_0 : List (List Nat) := [[w96,w123,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4_0 : LevelN true n26_T 4 n26_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x2400]) n26_cfg (LevelN_nil true n26_T 3) rfl rfl (by decide +kernel)
def n26_d4 : List (List Nat) := n26_d4_0
theorem n26_l4 : LevelN true n26_T 4 n26_d4 := n26_l4_0
def n26_x4 := toC16 n26_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len4 : 1 = n26_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 5 :=
  lowSearch n26_B n26_l4 (by decide +kernel)

def n28_T : Nat := 0xaadcaadcaadcaadc
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s0 : SliceProp true n28_R n28_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n28_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s1 : SliceProp true n28_R n28_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n28_B n23_B n23_L (by decide +kernel)
def n28_Z : List SliceD := [(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false)]
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n28_s0
  · exact n28_s1
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(1,[]),(0,[]),(0,[(1,1,2)])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[2,3,4,6,7,9,11,13,15],[0,1,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [4,8,16,64,0x80,0x200,0x800,0x2000,0x8000]
def n28_QM : List Nat := [1,2,32,0x100,0x400,0x1000,0x4000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_d4_0 : List (List Nat) := [[w96,w123,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l4_0 : LevelN true n28_T 4 n28_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x7a64]) n28_cfg (LevelN_nil true n28_T 3) rfl rfl (by decide +kernel)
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

def n29_T : Nat := 0xaadcdcdcaadcdcdc
def n29_R : List Nat := [0,1,2,3,4]
def n29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,17,25),(4,9,25)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s0 : SliceProp true n29_R n29_T (0xf0f0f0f,4,[0,1,3,4],false) :=
  mkSlice (w := 0) n29_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s1 : SliceProp true n29_R n29_T (0xf0f0f0f0,5,[3,4,1,0],true) :=
  mkSlice (w := 4) n29_B n26_B n26_L (by decide +kernel)
def n29_Z : List SliceD := [(0xf0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0,5,[3,4,1,0],true)]
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n29_s0
  · exact n29_s1
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(0,0,1)]),(1,[(2,0,1)]),(1,[(3,0,1)])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[],[2,3,4,6,7,10,11,12,14,15,18,19,20,22,23,25,27,29,31],[0,1,5,8,9,13,16,17,21,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [4,8,16,64,0x80,0x400,0x800,0x1000,0x4000,0x8000,0x40000,0x80000,0x100000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def n29_QM : List Nat := [1,2,32,0x100,0x200,0x2000,0x10000,0x20000,0x200000,0x1000000,0x4000000,0x10000000,0x40000000]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 5 5 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_d5_0 : List (List Nat) := [[w96,w123,w152,w199,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_0 : LevelN true n29_T 5 n29_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4692208]) n29_cfg (LevelN_nil true n29_T 4) rfl rfl (by decide +kernel)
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

def n31_T : Nat := 0x3e3e3e3e3e3e3e3e
def n31_R : List Nat := [0,1,2]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := []
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by simp [n31_Z]
def n31_C : List (Nat × List (Nat × Nat × Nat)) := []
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,4,8,16,32]
def n31_QM : List Nat := [1,64,0x80]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 0 0 7 5 3 8 0x1249 0x7fff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_d1_0 : List (List Nat) := [[w123,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l1_0 : LevelN true n31_T 1 n31_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n31_cfg (LevelN_nil true n31_T 0) rfl rfl (by decide +kernel)
def n31_d1 : List (List Nat) := n31_d1_0
theorem n31_l1 : LevelN true n31_T 1 n31_d1 := n31_l1_0
def n31_x1 := toC16 n31_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len1 : 1 = n31_d1.length := by decide +kernel
def n31_d2_0 : List (List Nat) := [[w123,w148,w152],[w34,w123,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l2_0 : LevelN true n31_T 2 n31_d2_0 :=
  levelStep_fast (nl := 1) (nx := n31_x1) (hintWords 2 64 [1]) n31_cfg n31_l1 n31_len1 rfl (by decide +kernel)
def n31_d2 : List (List Nat) := n31_d2_0
theorem n31_l2 : LevelN true n31_T 2 n31_d2 := n31_l2_0
def n31_x2 := toC16 n31_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len2 : 2 = n31_d2.length := by decide +kernel
def n31_d3_0 : List (List Nat) := [[w96,w123,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l3_0 : LevelN true n31_T 3 n31_d3_0 :=
  levelStep_fast (nl := 2) (nx := n31_x2) (hintWords 4 32 [0x6c]) n31_cfg n31_l2 n31_len2 rfl (by decide +kernel)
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

def n32_T : Nat := 0xab80ab80ab80ab8
def n32_R : List Nat := [0,1,2,3]
def n32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s0 : SliceProp true n32_R n32_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n32_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s1 : SliceProp true n32_R n32_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n32_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s2 : SliceProp true n32_R n32_T (0xff,3,[0,2,1],false) :=
  mkSlice (w := 0) n32_B n23_B n23_L (by decide +kernel)
def n32_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xff,3,[0,2,1],false)]
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n32_s0
  · exact n32_s1
  · exact n32_s2
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(0,[(1,0,2)])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[[]],[3,4,5,7,9,11],[0,1,2,6,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [8,16,32,0x80,0x200,0x800]
def n32_QM : List Nat := [1,2,4,64,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_d3_0 : List (List Nat) := [[w93,w152,w199,w203],[w26,w96,w152,w203]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l3_0 : LevelN true n32_T 3 n32_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n32_cfg (LevelN_nil true n32_T 2) rfl rfl (by decide +kernel)
def n32_d3 : List (List Nat) := n32_d3_0
theorem n32_l3 : LevelN true n32_T 3 n32_d3 := n32_l3_0
def n32_x3 := toC16 n32_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len3 : 2 = n32_d3.length := by decide +kernel
def n32_d4_0 : List (List Nat) := [[w96,w152,w199,w203],[w96,w123,w152,w199,w205],[w26,w96,w123,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l4_0 : LevelN true n32_T 4 n32_d4_0 :=
  levelStep_fast (nl := 2) (nx := n32_x3) (hintWords 8 21 [0x5428718]) n32_cfg n32_l3 n32_len3 rfl (by decide +kernel)
def n32_d4 : List (List Nat) := n32_d4_0
theorem n32_l4 : LevelN true n32_T 4 n32_d4 := n32_l4_0
def n32_x4 := toC16 n32_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len4 : 3 = n32_d4.length := by decide +kernel
def n32_d5_0 : List (List Nat) := [[w96,w123,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l5_0 : LevelN true n32_T 5 n32_d5_0 :=
  levelStep_fast (nl := 3) (nx := n32_x4) (hintWords 8 21 [0x2510492048249249,0xd40]) n32_cfg n32_l4 n32_len4 rfl (by decide +kernel)
def n32_d5 : List (List Nat) := n32_d5_0
theorem n32_l5 : LevelN true n32_T 5 n32_d5 := n32_l5_0
def n32_x5 := toC16 n32_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len5 : 1 = n32_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 6 :=
  lowSearch n32_B n32_l5 (by decide +kernel)

def n33_T : Nat := 0x7f207f207f207f2
def n33_R : List Nat := [0,1,2,3]
def n33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0xaaaa,3,[3,1,2],true) :=
  mkSlice (w := 1) n33_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s1 : SliceProp true n33_R n33_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n33_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s2 : SliceProp true n33_R n33_T (0xcccc,4,[2,0,3],false) :=
  mkSlice (w := 2) n33_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s3 : SliceProp true n33_R n33_T (0xf0f,3,[3,0,1],false) :=
  mkSlice (w := 0) n33_B n6_B n6_L (by decide +kernel)
def n33_Z : List SliceD := [(0xaaaa,3,[3,1,2],true),(0x3333,4,[0,2,3],false),(0xcccc,4,[2,0,3],false),(0xf0f,3,[3,0,1],false)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n33_s0
  · exact n33_s1
  · exact n33_s2
  · exact n33_s3
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[]),(2,[]),(1,[(2,0,1),(1,2,3)]),(2,[(3,0,1),(2,2,3)]),(1,[(2,0,1)]),(2,[(3,0,1)]),(2,[(0,1,2)]),(1,[(2,0,2)])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[[]],[1,4,5,6,7,8,9,10],[0,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [2,16,32,64,0x80,0x100,0x200,0x400]
def n33_QM : List Nat := [1,4,8,0x800,0x1000,0x2000,0x4000,0x8000]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_d3_0 : List (List Nat) := [[w96,w123,w152,w200],[w96,w123,w152,w163],[w34,w123,w152,w200],[w34,w123,w152,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l3_0 : LevelN true n33_T 3 n33_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0xb2c]) n33_cfg (LevelN_nil true n33_T 2) rfl rfl (by decide +kernel)
def n33_d3 : List (List Nat) := n33_d3_0
theorem n33_l3 : LevelN true n33_T 3 n33_d3 := n33_l3_0
def n33_x3 := toC16 n33_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len3 : 4 = n33_d3.length := by decide +kernel
def n33_d4_0 : List (List Nat) := [[w123,w152,w178,w199],[w34,w96,w123,w152,w199],[w34,w123,w152,w199],[w92,w96,w123,w152,w199],[w24,w96,w123,w152,w199],[w96,w123,w152,w199,w205],[w47,w96,w123,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4_0 : LevelN true n33_T 4 n33_d4_0 :=
  levelStep_fast (nl := 4) (nx := n33_x3) (hintWords 16 16 [0x76076ba32010011,0x9811dc0]) n33_cfg n33_l3 n33_len3 rfl (by decide +kernel)
def n33_d4 : List (List Nat) := n33_d4_0
theorem n33_l4 : LevelN true n33_T 4 n33_d4 := n33_l4_0
def n33_x4 := toC16 n33_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len4 : 7 = n33_d4.length := by decide +kernel
def n33_d5_0 : List (List Nat) := [[w96,w123,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l5_0 : LevelN true n33_T 5 n33_d5_0 :=
  levelStep_fast (nl := 7) (nx := n33_x4) (hintWords 32 12 [0x316a0040310042,0x1082210c410380d,0x20178442]) n33_cfg n33_l4 n33_len4 rfl (by decide +kernel)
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

def n34_T : Nat := 0x7f007f007f007f0
def n34_R : List Nat := [0,1,2,3]
def n34_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s0 : SliceProp true n34_R n34_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n34_B n25_B n25_L (by decide +kernel)
def n34_Z : List SliceD := [(0xaaaa,4,[2,1,3],false)]
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n34_s0
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[4,5,6,7,8,9,10],[0,1,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x400]
def n34_QM : List Nat := [1,2,4,8,0x800,0x1000,0x2000,0x4000,0x8000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_d4_0 : List (List Nat) := [[w96,w123,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l4_0 : LevelN true n34_T 4 n34_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n34_cfg (LevelN_nil true n34_T 3) rfl rfl (by decide +kernel)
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

def n35_T : Nat := 0xff20ff20ff20ff2
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0xaaaa,4,[2,3,1],true) :=
  mkSlice (w := 1) n35_B n19_B n19_L (by decide +kernel)
def n35_Z : List SliceD := [(0xaaaa,4,[2,3,1],true)]
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n35_s0
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[],[1,4,5,6,7,8,9,10,11],[0,2,3,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [2,16,32,64,0x80,0x100,0x200,0x400,0x800]
def n35_QM : List Nat := [1,4,8,0x1000,0x2000,0x4000,0x8000]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_d4_0 : List (List Nat) := [[w96,w123,w152,w199]]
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

def n36_T : Nat := 0xaba0aba0aba0aba
def n36_R : List Nat := [0,1,2,3]
def n36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
def n36_Z : List SliceD := []
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by simp [n36_Z]
def n36_C : List (Nat × List (Nat × Nat × Nat)) := []
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[],[1,3,4,5,7,9,11],[0,2,6,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [2,8,16,32,0x80,0x200,0x800]
def n36_QM : List Nat := [1,4,64,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_d3_0 : List (List Nat) := [[w96,w123,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l3_0 : LevelN true n36_T 3 n36_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n36_cfg (LevelN_nil true n36_T 2) rfl rfl (by decide +kernel)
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

def n38_T : Nat := 0x3fff04003fff04
def n38_R : List Nat := [0,1,2,3,4]
def n38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,0,8),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n38_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s1 : SliceProp true n38_R n38_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n38_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s2 : SliceProp true n38_R n38_T (0xcccccccc,5,[4,2,0,3],true) :=
  mkSlice (w := 2) n38_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s3 : SliceProp true n38_R n38_T (0xf0f0f0f,5,[1,0,3,4],false) :=
  mkSlice (w := 0) n38_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s4 : SliceProp true n38_R n38_T (0x50505050,4,[3,1,4],false) :=
  mkSlice (w := 4) n38_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s5 : SliceProp true n38_R n38_T (0xff00ff,4,[4,0,1,2],false) :=
  mkSlice (w := 0) n38_B n36_B n36_L (by decide +kernel)
def n38_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0xcccccccc,5,[4,2,0,3],true),(0xf0f0f0f,5,[1,0,3,4],false),(0x50505050,4,[3,1,4],false),(0xff00ff,4,[4,0,1,2],false)]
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
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(3,[]),(5,[]),(4,[]),(0,[(2,0,2)]),(0,[(1,2,3)]),(0,[(3,2,3)])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[],[2,8,9,10,11,12,13,14,15,16,17,18,19,20,21],[0,1,3,4,5,6,7,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [4,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000]
def n38_QM : List Nat := [1,2,8,16,32,64,0x80,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 8 8 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_d6_0 : List (List Nat) := [[w96,w123,w152,w199,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_0 : LevelN true n38_T 6 n38_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x125c24b289240000,0x2600028000000061,0xef3492694]) n38_cfg (LevelN_nil true n38_T 5) rfl rfl (by decide +kernel)
def n38_d6 : List (List Nat) := n38_d6_0
theorem n38_l6 : LevelN true n38_T 6 n38_d6 := n38_l6_0
def n38_x6 := toC16 n38_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len6 : 1 = n38_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 7 :=
  lowSearch n38_B n38_l6 (by decide +kernel)

def n39_T : Nat := 0x2eea2eea2eea2eea
def n39_R : List Nat := [0,1,2,3]
def n39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s0 : SliceProp true n39_R n39_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n39_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s1 : SliceProp true n39_R n39_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n39_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s2 : SliceProp true n39_R n39_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n39_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s3 : SliceProp true n39_R n39_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n39_B n6_B n6_L (by decide +kernel)
def n39_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f0,3,[0,1,3],false),(0xff00,3,[0,1,2],false)]
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n39_s0
  · exact n39_s1
  · exact n39_s2
  · exact n39_s3
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(0,[])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[[]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [2,8,32,64,0x80,0x200,0x400,0x800,0x2000]
def n39_QM : List Nat := [1,4,16,0x100,0x1000,0x4000,0x8000]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_d4_0 : List (List Nat) := [[w96,w123,w149,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l4_0 : LevelN true n39_T 4 n39_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [1]) n39_cfg (LevelN_nil true n39_T 3) rfl rfl (by decide +kernel)
def n39_d4 : List (List Nat) := n39_d4_0
theorem n39_l4 : LevelN true n39_T 4 n39_d4 := n39_l4_0
def n39_x4 := toC16 n39_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len4 : 1 = n39_d4.length := by decide +kernel
def n39_d5_0 : List (List Nat) := [[w96,w123,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l5_0 : LevelN true n39_T 5 n39_d5_0 :=
  levelStep_fast (nl := 1) (nx := n39_x4) (hintWords 8 21 [0x200024069364b000,0x51802]) n39_cfg n39_l4 n39_len4 rfl (by decide +kernel)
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

def n40_T : Nat := 0xaf80af80af80af8
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n40_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s1 : SliceProp true n40_R n40_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n40_B n6_B n6_L (by decide +kernel)
def n40_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xcccc,3,[0,2,3],false)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n40_s0
  · exact n40_s1
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(2,0,1)]),(0,[(2,0,2)])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [8,16,32,64,0x80,0x200,0x800]
def n40_QM : List Nat := [1,2,4,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_d4_0 : List (List Nat) := [[w96,w123,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l4_0 : LevelN true n40_T 4 n40_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xd904]) n40_cfg (LevelN_nil true n40_T 3) rfl rfl (by decide +kernel)
def n40_d4 : List (List Nat) := n40_d4_0
theorem n40_l4 : LevelN true n40_T 4 n40_d4 := n40_l4_0
def n40_x4 := toC16 n40_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len4 : 1 = n40_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 5 :=
  lowSearch n40_B n40_l4 (by decide +kernel)

def n41_T : Nat := 0x606060606060606
def n41_R : List Nat := [0,1,2]
def n41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
def n41_Z : List SliceD := []
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by simp [n41_Z]
def n41_C : List (Nat × List (Nat × Nat × Nat)) := []
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [2,4]
def n41_QM : List Nat := [1,8,16,32,64,0x80]
def n41_C16 := toC16 n41_t.cuts
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 0 0 63 2 6 64 65 0xfff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_d1_0 : List (List Nat) := [[w178,w188],[w34,w41]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l1_0 : LevelN true n41_T 1 n41_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n41_cfg (LevelN_nil true n41_T 0) rfl rfl (by decide +kernel)
def n41_d1 : List (List Nat) := n41_d1_0
theorem n41_l1 : LevelN true n41_T 1 n41_d1 := n41_l1_0
def n41_x1 := toC16 n41_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len1 : 2 = n41_d1.length := by decide +kernel
def n41_d2_0 : List (List Nat) := [[w96,w152,w188],[w34,w123,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l2_0 : LevelN true n41_T 2 n41_d2_0 :=
  levelStep_fast (nl := 2) (nx := n41_x1) (hintWords 2 64 [2]) n41_cfg n41_l1 n41_len1 rfl (by decide +kernel)
def n41_d2 : List (List Nat) := n41_d2_0
theorem n41_l2 : LevelN true n41_T 2 n41_d2 := n41_l2_0
def n41_x2 := toC16 n41_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len2 : 2 = n41_d2.length := by decide +kernel
def n41_d3_0 : List (List Nat) := [[w96,w123,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3_0 : LevelN true n41_T 3 n41_d3_0 :=
  levelStep_fast (nl := 2) (nx := n41_x2) (hintWords 4 32 [0xc6]) n41_cfg n41_l2 n41_len2 rfl (by decide +kernel)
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

def n42_T : Nat := 0x6f206f206f206f2
def n42_R : List Nat := [0,1,2,3]
def n42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n42_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s1 : SliceProp true n42_R n42_T (0xaaaa,3,[3,1,2],true) :=
  mkSlice (w := 1) n42_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s2 : SliceProp true n42_R n42_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n42_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s3 : SliceProp true n42_R n42_T (0xcccc,4,[2,0,3],false) :=
  mkSlice (w := 2) n42_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s4 : SliceProp true n42_R n42_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n42_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s5 : SliceProp true n42_R n42_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n42_B n41_B n41_L (by decide +kernel)
def n42_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,3,[3,1,2],true),(0x3333,3,[0,2,3],false),(0xcccc,4,[2,0,3],false),(0xf0f,4,[3,0,1],false),(0xff00,4,[0,1,2],false)]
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
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(5,[(2,0,2)]),(5,[(1,1,2)]),(2,[]),(3,[]),(0,[]),(4,[]),(5,[]),(3,[(3,0,1)]),(3,[(3,0,1),(2,2,3)]),(3,[(0,1,2)]),(3,[(1,0,1)]),(5,[(1,0,2)]),(3,[(3,1,2)]),(4,[(2,0,1)]),(0,[(1,0,1)]),(5,[(2,1,2)]),(0,[(2,0,1)]),(4,[(0,0,2)])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[[]],[1,4,5,6,7,9,10],[0,2,3,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [2,16,32,64,0x80,0x200,0x400]
def n42_QM : List Nat := [1,4,8,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n42_C16 := toC16 n42_t.cuts
def n42_K16 := toC16 (n42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 19 19 511 7 9 512 0x40201008040201 0x7fffffffffffffff n42_PM n42_QM n42_C16 n42_K16 := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_d3_0 : List (List Nat) := [[w96,w123,w152,w161],[w123,w178,w184,w199],[w41,w96,w166,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l3_0 : LevelN true n42_T 3 n42_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [9]) n42_cfg (LevelN_nil true n42_T 2) rfl rfl (by decide +kernel)
def n42_d3 : List (List Nat) := n42_d3_0
theorem n42_l3 : LevelN true n42_T 3 n42_d3 := n42_l3_0
def n42_x3 := toC16 n42_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len3 : 3 = n42_d3.length := by decide +kernel
def n42_d4_0 : List (List Nat) := [[w96,w123,w152,w162,w199],[w96,w108,w123,w152,w199],[w96,w123,w152,w170,w199],[w113,w123,w152,w178,w199],[w117,w123,w152,w178,w199],[w123,w152,w170,w178,w199],[w34,w117,w123,w152,w199],[w96,w123,w152,w166,w199],[w75,w96,w152,w188,w199],[w41,w75,w96,w152,w199],[w96,w123,w152,w155,w199],[w41,w96,w102,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l4_0 : LevelN true n42_T 4 n42_d4_0 :=
  levelStep_fast (nl := 3) (nx := n42_x3) (hintWords 32 12 [0x1a8051e6218408,0x66a96a1]) n42_cfg n42_l3 n42_len3 rfl (by decide +kernel)
def n42_d4_1 : List (List Nat) := [[w41,w96,w152,w155,w199],[w96,w123,w152,w184,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l4_1 : LevelN true n42_T 4 n42_d4_1 :=
  levelStep_fast (nl := 3) (nx := n42_x3) (hintWords 32 12 [0x20874]) n42_cfg n42_l3 n42_len3 rfl (by decide +kernel)
def n42_d4 : List (List Nat) := (n42_d4_0 ++ n42_d4_1)
theorem n42_l4 : LevelN true n42_T 4 n42_d4 := (LevelN_append n42_l4_0 n42_l4_1)
def n42_x4 := toC16 n42_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len4 : 14 = n42_d4.length := by decide +kernel
def n42_d5_0 : List (List Nat) := [[w71,w96,w123,w152,w199],[w96,w123,w152,w178,w199],[w123,w152,w178,w199],[w34,w123,w152,w199],[w75,w96,w123,w152,w199],[w96,w152,w188,w199],[w41,w96,w123,w152,w199],[w41,w96,w152,w199],[w96,w117,w123,w152,w199],[w47,w96,w123,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l5_0 : LevelN true n42_T 5 n42_d5_0 :=
  levelStep_fast (nl := 14) (nx := n42_x4) (hintWords 64 10 [0x1c01804c00c0000,0x1050040c0000500,0x1450050002c0143,0xc6180300140000,0x1801c0540144000,0x5cb00058b18618b,0x18c30614514b30c,0x14514820500c018,0x188185141141146,0x41188041648186,0x1a003004000006,0x500d007006,0x18f1863c739c6c7,0x11b0823c4104106,0x82104182086106,0x1030c3140003104,0x1860c41037431c3,0x1034031031040c3,0xd00c4104443783,0x41044619118645f,0xc01400c641019c,0xc60e00c30d95c4,0x1474830c70c3107,0x1871c31040c5000,0x71c7186186187]) n42_cfg n42_l4 n42_len4 rfl (by decide +kernel)
def n42_d5 : List (List Nat) := n42_d5_0
theorem n42_l5 : LevelN true n42_T 5 n42_d5 := n42_l5_0
def n42_x5 := toC16 n42_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len5 : 10 = n42_d5.length := by decide +kernel
def n42_d6_0 : List (List Nat) := [[w96,w123,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l6_0 : LevelN true n42_T 6 n42_d6_0 :=
  levelStep_fast (nl := 10) (nx := n42_x5) (hintWords 32 12 [0x394d62d68599085,0x21cfb26b3821ae7,0xe1ce6]) n42_cfg n42_l5 n42_len5 rfl (by decide +kernel)
def n42_d6 : List (List Nat) := n42_d6_0
theorem n42_l6 : LevelN true n42_T 6 n42_d6 := n42_l6_0
def n42_x6 := toC16 n42_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len6 : 1 = n42_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 7 :=
  lowSearch n42_B n42_l6 (by decide +kernel)

def n44_T : Nat := 0x676067606760676
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n44_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s1 : SliceProp true n44_R n44_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n44_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s2 : SliceProp true n44_R n44_T (0xff,4,[2,0,1],false) :=
  mkSlice (w := 0) n44_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s3 : SliceProp true n44_R n44_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n44_B n41_B n41_L (by decide +kernel)
def n44_Z : List SliceD := [(0x5555,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xff,4,[2,0,1],false),(0xff00,4,[0,1,2],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n44_s0
  · exact n44_s1
  · exact n44_s2
  · exact n44_s3
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(1,[]),(2,[(1,0,1)]),(2,[]),(2,[(2,0,1),(1,2,3)]),(2,[(2,0,2)])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[[],[0]],[1,2,4,5,6,9,10],[0,3,7,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [2,4,16,32,64,0x200,0x400]
def n44_QM : List Nat := [1,8,0x80,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 7 7 511 7 9 512 0x40201008040201 0x7fffffffffffffff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d3_0 : List (List Nat) := [[w96,w129,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l3_0 : LevelN true n44_T 3 n44_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [5]) n44_cfg (LevelN_nil true n44_T 2) rfl rfl (by decide +kernel)
def n44_d3 : List (List Nat) := n44_d3_0
theorem n44_l3 : LevelN true n44_T 3 n44_d3 := n44_l3_0
def n44_x3 := toC16 n44_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len3 : 1 = n44_d3.length := by decide +kernel
def n44_d4_0 : List (List Nat) := [[w96,w123,w148,w152,w199],[w96,w123,w152,w178,w199],[w60,w96,w123,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4_0 : LevelN true n44_T 4 n44_d4_0 :=
  levelStep_fast (nl := 1) (nx := n44_x3) (hintWords 16 16 [0x6180431]) n44_cfg n44_l3 n44_len3 rfl (by decide +kernel)
def n44_d4 : List (List Nat) := n44_d4_0
theorem n44_l4 : LevelN true n44_T 4 n44_d4 := n44_l4_0
def n44_x4 := toC16 n44_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len4 : 3 = n44_d4.length := by decide +kernel
def n44_d5_0 : List (List Nat) := [[w96,w123,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_0 : LevelN true n44_T 5 n44_d5_0 :=
  levelStep_fast (nl := 3) (nx := n44_x4) (hintWords 16 16 [0x92b20101c1812171,0x400202]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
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

def n45_T : Nat := 0x676f2220676f222
def n45_R : List Nat := [0,1,2,3,4]
def n45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,8,12),(3,4,12),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0x55555555,6,[1,2,4,3],false) :=
  mkSlice (w := 0) n45_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s1 : SliceProp true n45_R n45_T (0xaaaaaaaa,4,[4,1,2,3],true) :=
  mkSlice (w := 1) n45_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s2 : SliceProp true n45_R n45_T (0x33333333,6,[0,2,3,4],false) :=
  mkSlice (w := 0) n45_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s3 : SliceProp true n45_R n45_T (0xcccccccc,5,[2,3,0,4],false) :=
  mkSlice (w := 2) n45_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s4 : SliceProp true n45_R n45_T (0xf000f,4,[4,0,1],false) :=
  mkSlice (w := 0) n45_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s5 : SliceProp true n45_R n45_T (0xf0f0f0f0,6,[0,1,3,4],false) :=
  mkSlice (w := 4) n45_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s6 : SliceProp true n45_R n45_T (0xff00ff,5,[4,2,0,1],false) :=
  mkSlice (w := 0) n45_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s7 : SliceProp true n45_R n45_T (0xff00ff00,7,[0,1,2,4],false) :=
  mkSlice (w := 8) n45_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s8 : SliceProp true n45_R n45_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n45_B n44_B n44_L (by decide +kernel)
def n45_Z : List SliceD := [(0x55555555,6,[1,2,4,3],false),(0xaaaaaaaa,4,[4,1,2,3],true),(0x33333333,6,[0,2,3,4],false),(0xcccccccc,5,[2,3,0,4],false),(0xf000f,4,[4,0,1],false),(0xf0f0f0f0,6,[0,1,3,4],false),(0xff00ff,5,[4,2,0,1],false),(0xff00ff00,7,[0,1,2,4],false),(0xffff0000,6,[0,1,2,3],false)]
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by
  simp only [n45_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n45_s0
  · exact n45_s1
  · exact n45_s2
  · exact n45_s3
  · exact n45_s4
  · exact n45_s5
  · exact n45_s6
  · exact n45_s7
  · exact n45_s8
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[(0,0,1)]),(3,[(2,0,1)]),(3,[]),(1,[]),(8,[(0,0,2)]),(8,[(2,0,2)]),(6,[]),(8,[]),(8,[(2,2,3)]),(7,[(3,0,1)]),(4,[]),(5,[]),(7,[]),(2,[]),(0,[]),(5,[(1,0,1)]),(7,[(1,0,1)]),(8,[(1,0,1)]),(3,[(3,2,3)]),(3,[(0,2,3)]),(2,[(0,1,2)]),(8,[(0,2,3)]),(2,[(0,1,2),(0,1,3)]),(7,[(3,0,3),(1,0,1)]),(2,[(0,1,3)]),(2,[(0,0,3)]),(1,[(0,2,3)]),(7,[(1,0,1),(0,3,4)]),(5,[(3,0,1)]),(0,[(0,1,3)]),(0,[(1,0,1)]),(8,[(3,0,2),(1,1,4)]),(6,[(2,1,2),(1,3,4)]),(0,[(1,0,1),(0,1,3)]),(8,[(3,0,2)]),(2,[(3,0,1)]),(6,[(2,1,2)]),(8,[(0,2,3),(3,0,2)]),(2,[(3,0,1),(0,1,2)]),(8,[(3,0,2),(0,2,3)]),(8,[(0,0,1)]),(2,[(3,0,3)]),(5,[(3,0,3)]),(4,[(2,0,1)]),(7,[(3,0,3)]),(6,[(2,0,2)]),(5,[(1,1,2)]),(5,[(2,1,2)]),(0,[(0,1,3),(0,1,2)]),(0,[(0,1,2)]),(8,[(3,1,2),(1,0,4)]),(0,[(3,0,1),(0,1,3)]),(8,[(0,1,2)]),(8,[(3,1,2)]),(0,[(3,0,1)]),(6,[(2,1,3)]),(8,[(3,1,2),(0,2,3)]),(5,[(3,1,3),(1,0,4)]),(8,[(3,0,1)]),(7,[(3,1,3),(1,0,4)]),(0,[(3,0,2)]),(5,[(3,1,3)]),(7,[(3,1,3)]),(3,[(0,0,1),(1,2,4)]),(3,[(0,0,1),(2,2,4)]),(2,[(0,1,2),(1,0,4)]),(5,[(1,0,2)]),(8,[(0,2,3),(1,0,4)]),(8,[(0,2,3),(1,0,2)]),(2,[(0,1,2),(2,0,4)]),(5,[(2,0,2)]),(8,[(0,2,3),(2,0,4)]),(8,[(0,2,3),(1,1,4)]),(8,[(0,2,3),(1,1,2)]),(4,[(0,0,2)]),(0,[(0,1,3),(1,0,4)]),(8,[(0,2,3),(2,1,4)]),(0,[(0,1,3),(2,0,4)]),(4,[(1,0,1)]),(5,[(3,2,3)]),(6,[(0,0,1)]),(2,[(0,1,3),(1,0,4)]),(8,[(1,0,2)])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[[]],[1,5,9,12,13,14,15,17,18,20,21,22,25,26],[0,2,3,4,6,7,8,10,11,16,19,23,24,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [2,32,0x200,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x100000,0x200000,0x400000,0x2000000,0x4000000]
def n45_QM : List Nat := [1,4,8,16,64,0x80,0x100,0x400,0x800,0x10000,0x80000,0x800000,0x1000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n45_C16 := toC16 n45_t.cuts
def n45_K16 := toC16 (n45_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 83 83 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n45_PM n45_QM n45_C16 n45_K16 := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_d4_0 : List (List Nat) := [[w76,w123,w148,w149,w151],[w96,w123,w145,w149,w151],[w46,w123,w152,w174,w214],[w123,w152,w165,w174,w214],[w96,w106,w123,w149,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l4_0 : LevelN true n45_T 4 n45_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 64 10 [0x1aada69a556]) n45_cfg (LevelN_nil true n45_T 3) rfl rfl (by decide +kernel)
def n45_d4 : List (List Nat) := n45_d4_0
theorem n45_l4 : LevelN true n45_T 4 n45_d4 := n45_l4_0
def n45_x4 := toC16 n45_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len4 : 5 = n45_d4.length := by decide +kernel
def n45_d5_0 : List (List Nat) := [[w76,w123,w148,w149,w152,w214],[w76,w123,w148,w151,w152,w199],[w96,w123,w145,w149,w152,w214],[w96,w123,w145,w151,w152,w199],[w123,w148,w149,w152,w174,w214],[w46,w96,w123,w149,w152,w214],[w96,w123,w148,w149,w151,w214],[w45,w96,w123,w152,w199,w214],[w96,w129,w149,w214],[w96,w103,w123,w149,w214],[w83,w96,w123,w152,w199,w214],[w65,w73,w96,w123,w149,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l5_0 : LevelN true n45_T 5 n45_d5_0 :=
  levelStep_fast (nl := 5) (nx := n45_x4) (hintWords 128 9 [0x54142e987314ca94,0x1a0c1831a3556a03,0x2b50d1aa602a80,0x1a142851a406801a,0xa00000003484d21,0xa40290000000000,0xa0000d1a1428d1a,0x6818a1468d0a]) n45_cfg n45_l4 n45_len4 rfl (by decide +kernel)
def n45_d5_1 : List (List Nat) := [[w84,w96,w123,w152,w199,w214],[w60,w76,w96,w123,w149,w214],[w96,w123,w149,w152,w165,w214],[w32,w96,w123,w149,w152,w214],[w76,w123,w149,w152,w174,w214],[w76,w96,w149,w152,w183,w214],[w43,w76,w96,w149,w152,w214],[w76,w96,w123,w149,w151],[w96,w106,w123,w152,w199,w214],[w96,w107,w123,w149,w214],[w96,w123,w126,w149,w214],[w96,w110,w123,w149,w152,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l5_1 : LevelN true n45_T 5 n45_d5_1 :=
  levelStep_fast (nl := 5) (nx := n45_x4) (hintWords 128 9 [0x2d566852d0d58d1a,0xa5618d1aacacd1a,0x162c54aab5e295ae,0x2b56ad85356ad5ab,0x3468d5706ad5ab,0x57146801a666851a,0x2851a342801a,0x1a000050a0000500,0x2c500]) n45_cfg n45_l4 n45_len4 rfl (by decide +kernel)
def n45_d5_2 : List (List Nat) := [[w96,w123,w149,w152,w158,w214],[w65,w123,w149,w152,w174,w214],[w37,w65,w123,w149,w152,w214],[w96,w123,w149,w152,w172,w214],[w123,w149,w152,w174,w189,w214],[w61,w123,w149,w152,w174,w214],[w123,w149,w152,w172,w174,w214],[w32,w123,w149,w152,w174,w214],[w74,w96,w123,w149,w152,w214],[w96,w123,w149,w152,w181,w214],[w74,w96,w149,w152,w183,w214],[w96,w149,w152,w181,w183,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l5_2 : LevelN true n45_T 5 n45_d5_2 :=
  levelStep_fast (nl := 5) (nx := n45_x4) (hintWords 128 9 [0x68101fbf0000300,0x427e2a11a3554544,0x142c02b346ab0a,0x942970a5d28549]) n45_cfg n45_l4 n45_len4 rfl (by decide +kernel)
def n45_d5_3 : List (List Nat) := [[w96,w104,w123,w149,w152,w214],[w96,w123,w149,w177,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l5_3 : LevelN true n45_T 5 n45_d5_3 :=
  levelStep_fast (nl := 5) (nx := n45_x4) (hintWords 128 9 [0xa346984e2a28014,0x1a006850a3510d1a,0x6a20a]) n45_cfg n45_l4 n45_len4 rfl (by decide +kernel)
def n45_d5 : List (List Nat) := ((n45_d5_0 ++ n45_d5_1) ++ (n45_d5_2 ++ n45_d5_3))
theorem n45_l5 : LevelN true n45_T 5 n45_d5 := (LevelN_append (LevelN_append n45_l5_0 n45_l5_1) (LevelN_append n45_l5_2 n45_l5_3))
def n45_x5 := toC16 n45_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len5 : 38 = n45_d5.length := by decide +kernel
def n45_d6_0 : List (List Nat) := [[w76,w123,w148,w152,w199,w214],[w96,w123,w145,w152,w199,w214],[w96,w123,w148,w149,w152,w214],[w96,w123,w148,w151,w152,w199,w214],[w96,w129,w152,w199,w214],[w96,w103,w123,w152,w199,w214],[w65,w73,w96,w123,w152,w199,w214],[w73,w96,w123,w149,w214],[w76,w96,w123,w135,w152,w199,w214],[w76,w90,w96,w123,w152,w199,w214],[w60,w76,w96,w123,w152,w199,w214],[w76,w96,w123,w149,w152,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l6_0 : LevelN true n45_T 6 n45_d6_0 :=
  levelStep_fast (nl := 38) (nx := n45_x5) (hintWords 128 9 [0x3060c18d240c183,0x7060c183244c187,0x704648972350bd3,0x20408103060c383,0xc181850b1628102,0x2846b1baa0c186,0x1d3468ed70070000,0xc000140000053,0x342c0003428058,0xfb2048002a02a80,0x2b21eb03b40c554,0x3140c503140c103,0x2040819f067818a,0x204081020408102,0xa142850ab62850a,0x7147cf8a147cf8a,0xd0408683060c383,0x30c28506441c384,0x3442850ab828503,0xb146af0d040c15d,0xa1400d5b002851a,0x25146920a342851a,0x1a4868e9a4d7051a,0x24349cd1d342850a,0x5e4e9d324142850a,0x306a018314913a4,0x5f06ac3ab060c292,0x140000a152b80182,0x1a162851a0d8b086,0x1dc6769953a2858b,0x2acb90a952a74d1a,0x15cc555ad5a21660,21]) n45_cfg n45_l5 n45_len5 rfl (by decide +kernel)
def n45_d6_1 : List (List Nat) := [[w76,w96,w123,w151,w152,w199],[w96,w107,w123,w152,w199,w214],[w96,w123,w126,w152,w199,w214],[w60,w96,w123,w149,w214],[w96,w110,w123,w152,w199,w214],[w65,w96,w123,w149,w152,w214],[w96,w123,w149,w152,w174,w214],[w123,w149,w152,w174,w214],[w37,w123,w149,w152,w214],[w96,w123,w149,w152,w183,w214],[w96,w149,w152,w183,w214],[w43,w96,w149,w152,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l6_1 : LevelN true n45_T 6 n45_d6_1 :=
  levelStep_fast (nl := 38) (nx := n45_x5) (hintWords 128 9 [0x2b562d5aa3060387,0xe56ad8d456ad5aa,0x2bccad5ad5a1c3ab,0xa060c502060c1ab,0x506281820609903,0x30e0f383140c303,0x31c0c70a15a050a,0x70ed01020408102,0xa14081061428335,0xd0000351428569,0x14000000000000,0xd2000000000000,0x37142850a6e00000,0xa0000000c0e1c33,0xa6ee1b800000000,0x3a720c103060c183,0xa06081030608183,0x3740c6030c0c583,0x3a0350077a8187,0xb000000601ac000,0x6c0050a801400000,0x140179eed,0x1daf04a9502f8a80,0x1a1418e863a18341,0x1d0c1850a342a10a,0x282a1060d8e1c3,0x1a1428e861418014,0x15dd0850a146850b,0xa0c183060c1b115,0x7083be08a142a10a,0x60c28306d90e1c1,0xa84285060c1831d,0x71842a1c3142850a,0x1d0d14e9d8bca1c3,0x473a2850a8c28506,0x60c183063a7639d,0x478a2850a8c28506,0x60c1830a0c1b6c7,0x5230a8f1c50a,0x730000e8a5c18314,0x280140c00300,0x28000000000500,0x280060218048,0xe8b850a0000000,0xa0c183060c18015,0x75000258a142970a,0x60c28306c92244b,0x5060c18314,0x765c2a4481428500,0x140c50a142802400,0x4c282850a5e28506,0xa0c183060c18a4c,0x65993268a142978a,0xa14183060c28306,0x5e2a64c]) n45_cfg n45_l5 n45_len5 rfl (by decide +kernel)
def n45_d6_2 : List (List Nat) := [[w51,w96,w123,w149,w152,w214],[w96,w123,w149,w151,w214],[w96,w123,w152,w177,w199,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l6_2 : LevelN true n45_T 6 n45_d6_2 :=
  levelStep_fast (nl := 38) (nx := n45_x5) (hintWords 128 9 [0x1528000143b8bb9d,0x152a54a951428506,0x4f0c1854f0c18306,0x1514183150c2830a,0xaa0598592c54a8a,0xa15e050aa02850a,0xaa198a952a54a8a,0xa140050aa02850a,0x15a054a952a58a80,0x15a054ad0142a815,0x306281d12a28a8a,0x2060c683a428183,0xa15e050a0a0c187,0x61c1d20628186]) n45_cfg n45_l5 n45_len5 rfl (by decide +kernel)
def n45_d6 : List (List Nat) := (n45_d6_0 ++ (n45_d6_1 ++ n45_d6_2))
theorem n45_l6 : LevelN true n45_T 6 n45_d6 := (LevelN_append n45_l6_0 (LevelN_append n45_l6_1 n45_l6_2))
def n45_x6 := toC16 n45_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len6 : 27 = n45_d6.length := by decide +kernel
def n45_d7_0 : List (List Nat) := [[w96,w123,w148,w152,w199,w214],[w73,w96,w123,w152,w199,w214],[w76,w96,w123,w152,w199,w214],[w60,w96,w123,w152,w199,w214],[w65,w96,w123,w152,w199,w214],[w96,w123,w149,w152,w214],[w96,w123,w151,w152,w199,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l7_0 : LevelN true n45_T 7 n45_d7_0 :=
  levelStep_fast (nl := 27) (nx := n45_x6) (hintWords 128 9 [0x906081820408682,0x3200c8031e0c702,0x2040a983220c70e,0x204081020408102,0xb040818a0408102,0x318081030c08103,0x2061c1020750102,0x112358790203ea90,0x31628190224480f,0xa14081d7042850a,0xa141818a142868d,0x30e885030c28503,0xa140c7034760507,0x3140c50a1628503,0xa142850a068818e,0xa1565122462850a,0x22142850a142ad0a,0x70e0c5224428522,0x31aa4103056c683,0x6062ae0b062d50a,0x71c1c32c180c62c,0x2a063818e1d4c1a9,0x70638383580d603,0x2c597552a521c387,0x2abcb03870e1d62c,0x70e1c3df0ea962c,0x204083870e1d607,0x2040810e0408160,0x204085020408502,0x6104081070408106,0xa142850a0408102,0x20575ab56c2850a,0x2040810a0408102,0xac42850a0408102,0xa14d5a8a142850a,0x2058c1020429ab5,0xb04081020408702,0x218081021408102,0x21a083820418102,0x3e7d65ebd7808102,0x204083870e1df3e,0x204081020408102,0x3d7cf9ee47c1c102,0x140e1c3870e1c387,0x6ce773650c50ed5,0x152a76d0a162c58a,0xb141b514d3a035e,0xac854a94c42858b,0x15d82b5862a1858c,0xa14618d6302c595,0xa142850a1c2b68a,0x70e1c38a142850a,0xa1a2810a142af87,0xa142850a1428502,0x70e1c3870e1cc07,0x70c2850a142830a,0xa142b60a142838a,0xa0e1c3870e1c50a,0xe1c387]) n45_cfg n45_l6 n45_len6 rfl (by decide +kernel)
def n45_d7 : List (List Nat) := n45_d7_0
theorem n45_l7 : LevelN true n45_T 7 n45_d7 := n45_l7_0
def n45_x7 := toC16 n45_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len7 : 7 = n45_d7.length := by decide +kernel
def n45_d8_0 : List (List Nat) := [[w96,w123,w152,w199,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l8_0 : LevelN true n45_T 8 n45_d8_0 :=
  levelStep_fast (nl := 7) (nx := n45_x7) (hintWords 128 9 [0xca82c58e1a3a98d,0xb1b543871c3060c,0x70e3460c1832b0b,0x7b22c60c1760657,0x6070e30587]) n45_cfg n45_l7 n45_len7 rfl (by decide +kernel)
def n45_d8 : List (List Nat) := n45_d8_0
theorem n45_l8 : LevelN true n45_T 8 n45_d8 := n45_l8_0
def n45_x8 := toC16 n45_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len8 : 1 = n45_d8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 9 :=
  lowSearch n45_B n45_l8 (by decide +kernel)

def n48_T : Nat := 0xffe0ffe0ffe0ffe
def n48_R : List Nat := [0,1,2,3]
def n48_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n48_B n31_B n31_L (by decide +kernel)
def n48_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n48_s0
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[],[1,2,3,4,5,6,7,8,9,10,11],[0,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [2,4,8,16,32,64,0x80,0x100,0x200,0x400,0x800]
def n48_QM : List Nat := [1,0x1000,0x2000,0x4000,0x8000]
def n48_C16 := toC16 n48_t.cuts
def n48_K16 := toC16 (n48_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 5 5 31 11 5 32 0x4210842108421 0x7fffffffffffff n48_PM n48_QM n48_C16 n48_K16 := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_d4_0 : List (List Nat) := [[w96,w123,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l4_0 : LevelN true n48_T 4 n48_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n48_cfg (LevelN_nil true n48_T 3) rfl rfl (by decide +kernel)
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

def n51_T : Nat := 0xef20ef20ef20ef2
def n51_R : List Nat := [0,1,2,3]
def n51_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s0 : SliceProp true n51_R n51_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n51_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s1 : SliceProp true n51_R n51_T (0xaaaa,4,[2,3,1],true) :=
  mkSlice (w := 1) n51_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s2 : SliceProp true n51_R n51_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n51_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s3 : SliceProp true n51_R n51_T (0xf0f,3,[3,0,1],false) :=
  mkSlice (w := 0) n51_B n23_B n23_L (by decide +kernel)
def n51_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,3,1],true),(0x3333,3,[0,2,3],false),(0xf0f,3,[3,0,1],false)]
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by
  simp only [n51_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n51_s0
  · exact n51_s1
  · exact n51_s2
  · exact n51_s3
def n51_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[]),(1,[(1,0,2)]),(0,[(1,0,1)]),(0,[(1,0,1),(0,2,3)]),(1,[(1,0,2),(3,1,3)]),(1,[(1,1,2)]),(0,[(3,0,2)])]
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[[]],[1,4,5,6,7,9,10,11],[0,2,3,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [2,16,32,64,0x80,0x200,0x400,0x800]
def n51_QM : List Nat := [1,4,8,0x100,0x1000,0x2000,0x4000,0x8000]
def n51_C16 := toC16 n51_t.cuts
def n51_K16 := toC16 (n51_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n51_PM n51_QM n51_C16 n51_K16 := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_d3_0 : List (List Nat) := [[w96,w123,w152,w179],[w27,w96,w123,w152],[w96,w152,w179,w188],[w27,w96,w152,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l3_0 : LevelN true n51_T 3 n51_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0xfbe]) n51_cfg (LevelN_nil true n51_T 2) rfl rfl (by decide +kernel)
def n51_d3 : List (List Nat) := n51_d3_0
theorem n51_l3 : LevelN true n51_T 3 n51_d3 := n51_l3_0
def n51_x3 := toC16 n51_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len3 : 4 = n51_d3.length := by decide +kernel
def n51_d4_0 : List (List Nat) := [[w96,w123,w152,w188,w199],[w96,w152,w188,w199],[w41,w96,w152,w199],[w96,w123,w152,w199,w203],[w64,w96,w123,w152,w199],[w96,w123,w152,w199,w205],[w47,w96,w123,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_0 : LevelN true n51_T 4 n51_d4_0 :=
  levelStep_fast (nl := 4) (nx := n51_x3) (hintWords 16 16 [0xdc005411ba03254,0x9811100]) n51_cfg n51_l3 n51_len3 rfl (by decide +kernel)
def n51_d4 : List (List Nat) := n51_d4_0
theorem n51_l4 : LevelN true n51_T 4 n51_d4 := n51_l4_0
def n51_x4 := toC16 n51_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len4 : 7 = n51_d4.length := by decide +kernel
def n51_d5_0 : List (List Nat) := [[w96,w123,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_0 : LevelN true n51_T 5 n51_d5_0 :=
  levelStep_fast (nl := 7) (nx := n51_x4) (hintWords 32 12 [0x8c421040310840,0x6802c02d4010842,0x201785c0]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5 : List (List Nat) := n51_d5_0
theorem n51_l5 : LevelN true n51_T 5 n51_d5 := n51_l5_0
def n51_x5 := toC16 n51_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len5 : 1 = n51_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 6 :=
  lowSearch n51_B n51_l5 (by decide +kernel)

def n52_T : Nat := 0x3e003e003e003e
def n52_R : List Nat := [0,1,2,3]
def n52_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s0 : SliceProp true n52_R n52_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n52_B n41_B n41_L (by decide +kernel)
def n52_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by
  simp only [n52_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n52_s0
def n52_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[],[1,2,3,4,5],[0,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [2,4,8,16,32]
def n52_QM : List Nat := [1,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n52_C16 := toC16 n52_t.cuts
def n52_K16 := toC16 (n52_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n52_PM n52_QM n52_C16 n52_K16 := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_d4_0 : List (List Nat) := [[w96,w123,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l4_0 : LevelN true n52_T 4 n52_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n52_cfg (LevelN_nil true n52_T 3) rfl rfl (by decide +kernel)
def n52_d4 : List (List Nat) := n52_d4_0
theorem n52_l4 : LevelN true n52_T 4 n52_d4 := n52_l4_0
def n52_x4 := toC16 n52_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len4 : 1 = n52_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_L : LowN true n52_R n52_T 5 :=
  lowSearch n52_B n52_l4 (by decide +kernel)

def n55_T : Nat := 0x3e3f3e003e3f3e
def n55_R : List Nat := [0,1,2,3,4]
def n55_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_B : baseOK n55_T n55_R n55_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s0 : SliceProp true n55_R n55_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n55_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s1 : SliceProp true n55_R n55_T (0x33333333,4,[0,2,3,4],false) :=
  mkSlice (w := 0) n55_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s2 : SliceProp true n55_R n55_T (0xf0f0f0f,4,[0,1,3,4],false) :=
  mkSlice (w := 0) n55_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s3 : SliceProp true n55_R n55_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n55_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s4 : SliceProp true n55_R n55_T (0xffff,5,[0,3,1,2],false) :=
  mkSlice (w := 0) n55_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s5 : SliceProp true n55_R n55_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n55_B n52_B n52_L (by decide +kernel)
def n55_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0x33333333,4,[0,2,3,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xff,4,[0,1,2],false),(0xffff,5,[0,3,1,2],false),(0xffff0000,5,[0,1,2,3],false)]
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
def n55_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(5,[]),(0,[]),(3,[]),(0,[(1,0,1)]),(4,[])]
def n55_t : Tabs := (n55_C.map (mkCut true n55_Z),[],[],[1,2,3,4,5,8,9,10,11,12,13,17,18,19,20,21],[0,6,7,14,15,16,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_tp : TabsP true n55_R n55_T n55_t :=
  mkTabsP (cutsGood n55_Z_ok (by decide +kernel)) (by decide +kernel)
def n55_PM : List Nat := [2,4,8,16,32,0x100,0x200,0x400,0x800,0x1000,0x2000,0x20000,0x40000,0x80000,0x100000,0x200000]
def n55_QM : List Nat := [1,64,0x80,0x4000,0x8000,0x10000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n55_C16 := toC16 n55_t.cuts
def n55_K16 := toC16 (n55_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_cfg : DagCfg true n55_R n55_T n55_E n55_t 7 7 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n55_PM n55_QM n55_C16 n55_K16 := mkDagCfg n55_B n55_tp (by decide +kernel)
def n55_d6_0 : List (List Nat) := [[w96,w123,w152,w199,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l6_0 : LevelN true n55_T 6 n55_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x24a49242db6436d8,0x228c30a084101142,0x124b2]) n55_cfg (LevelN_nil true n55_T 5) rfl rfl (by decide +kernel)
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

def n56_T : Nat := 0xef2fe220ef2fe22
def n56_R : List Nat := [0,1,2,3,4]
def n56_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,8,12),(3,2,10),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_B : baseOK n56_T n56_R n56_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s0 : SliceProp true n56_R n56_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n56_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s1 : SliceProp true n56_R n56_T (0xaaaaaaaa,5,[2,4,3,1],true) :=
  mkSlice (w := 1) n56_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s2 : SliceProp true n56_R n56_T (0x33333333,6,[0,2,3,4],false) :=
  mkSlice (w := 0) n56_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s3 : SliceProp true n56_R n56_T (0x44444444,4,[3,2,4],false) :=
  mkSlice (w := 2) n56_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s4 : SliceProp true n56_R n56_T (0xf0f,3,[3,0,1],false) :=
  mkSlice (w := 0) n56_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s5 : SliceProp true n56_R n56_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n56_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s6 : SliceProp true n56_R n56_T (0xff00ff00,4,[0,1,2,4],false) :=
  mkSlice (w := 8) n56_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s7 : SliceProp true n56_R n56_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n56_B n51_B n51_L (by decide +kernel)
def n56_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0xaaaaaaaa,5,[2,4,3,1],true),(0x33333333,6,[0,2,3,4],false),(0x44444444,4,[3,2,4],false),(0xf0f,3,[3,0,1],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff00,4,[0,1,2,4],false),(0xffff0000,6,[0,1,2,3],false)]
theorem n56_Z_ok : ∀ s ∈ n56_Z, SliceProp true n56_R n56_T s := by
  simp only [n56_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n56_s0
  · exact n56_s1
  · exact n56_s2
  · exact n56_s3
  · exact n56_s4
  · exact n56_s5
  · exact n56_s6
  · exact n56_s7
def n56_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(4,[]),(3,[]),(6,[]),(5,[]),(2,[]),(2,[(0,1,2)]),(2,[(0,1,2),(0,1,3)]),(1,[(0,0,1)]),(3,[(0,1,2)]),(2,[(2,1,2)]),(7,[]),(2,[(0,1,3)]),(5,[(1,0,3)]),(0,[(0,1,3)]),(1,[(0,0,1),(1,3,4)]),(5,[(1,1,3)])]
def n56_t : Tabs := (n56_C.map (mkCut true n56_Z),[],[[]],[1,5,9,10,11,12,13,14,15,17,20,21,22,23,25,26,27],[0,2,3,4,6,7,8,16,18,19,24,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_tp : TabsP true n56_R n56_T n56_t :=
  mkTabsP (cutsGood n56_Z_ok (by decide +kernel)) (by decide +kernel)
def n56_PM : List Nat := [2,32,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000]
def n56_QM : List Nat := [1,4,8,16,64,0x80,0x100,0x10000,0x40000,0x80000,0x1000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n56_C16 := toC16 n56_t.cuts
def n56_K16 := toC16 (n56_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_cfg : DagCfg true n56_R n56_T n56_E n56_t 17 17 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n56_PM n56_QM n56_C16 n56_K16 := mkDagCfg n56_B n56_tp (by decide +kernel)
def n56_d5_0 : List (List Nat) := [[w96,w123,w149,w151,w199],[w123,w151,w152,w177,w199],[w96,w151,w152,w186,w199],[w96,w123,w151,w152,w199,w204],[w48,w96,w123,w151,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l5_0 : LevelN true n56_T 5 n56_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 12 [0x48521084280a0e7,0x8481084e708421,0xa101085280b421,0x484214a42f085a1,0x4812042180430]) n56_cfg (LevelN_nil true n56_T 4) rfl rfl (by decide +kernel)
def n56_d5 : List (List Nat) := n56_d5_0
theorem n56_l5 : LevelN true n56_T 5 n56_d5 := n56_l5_0
def n56_x5 := toC16 n56_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len5 : 5 = n56_d5.length := by decide +kernel
def n56_d6_0 : List (List Nat) := [[w96,w123,w149,w152,w199,w214],[w26,w96,w123,w152,w199,w214],[w96,w123,w151,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l6_0 : LevelN true n56_T 6 n56_d6_0 :=
  levelStep_fast (nl := 5) (nx := n56_x5) (hintWords 32 12 [0x1042208801004c6,0x204633182509441,0xc42108c6108421,0x184651886218061,0x8c635294118463,0x920286258848423,0x4a12809108085c9,0x90840858c9a428,0xa868122c2962589,0x8409221]) n56_cfg n56_l5 n56_len5 rfl (by decide +kernel)
def n56_d6 : List (List Nat) := n56_d6_0
theorem n56_l6 : LevelN true n56_T 6 n56_d6 := n56_l6_0
def n56_x6 := toC16 n56_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len6 : 3 = n56_d6.length := by decide +kernel
def n56_d7_0 : List (List Nat) := [[w96,w123,w152,w199,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l7_0 : LevelN true n56_T 7 n56_d7_0 :=
  levelStep_fast (nl := 3) (nx := n56_x6) (hintWords 32 12 [0x8040080511402,0x114442140200802,0x9ac922444511445,0x5ad6b22d64]) n56_cfg n56_l6 n56_len6 rfl (by decide +kernel)
def n56_d7 : List (List Nat) := n56_d7_0
theorem n56_l7 : LevelN true n56_T 7 n56_d7 := n56_l7_0
def n56_x7 := toC16 n56_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len7 : 1 = n56_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_L : LowN true n56_R n56_T 8 :=
  lowSearch n56_B n56_l7 (by decide +kernel)

def n64_T : Nat := 0xaa80aa80aa80aa8
def n64_R : List Nat := [0,1,2,3]
def n64_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_B : baseOK n64_T n64_R n64_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s0 : SliceProp true n64_R n64_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n64_B n31_B n31_L (by decide +kernel)
def n64_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n64_Z_ok : ∀ s ∈ n64_Z, SliceProp true n64_R n64_T s := by
  simp only [n64_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n64_s0
def n64_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n64_t : Tabs := (n64_C.map (mkCut true n64_Z),[],[],[3,5,7,9,11],[0,1,2,4,6,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_tp : TabsP true n64_R n64_T n64_t :=
  mkTabsP (cutsGood n64_Z_ok (by decide +kernel)) (by decide +kernel)
def n64_PM : List Nat := [8,32,0x80,0x200,0x800]
def n64_QM : List Nat := [1,2,4,16,64,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n64_C16 := toC16 n64_t.cuts
def n64_K16 := toC16 (n64_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_cfg : DagCfg true n64_R n64_T n64_E n64_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n64_PM n64_QM n64_C16 n64_K16 := mkDagCfg n64_B n64_tp (by decide +kernel)
def n64_d4_0 : List (List Nat) := [[w96,w123,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l4_0 : LevelN true n64_T 4 n64_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n64_cfg (LevelN_nil true n64_T 3) rfl rfl (by decide +kernel)
def n64_d4 : List (List Nat) := n64_d4_0
theorem n64_l4 : LevelN true n64_T 4 n64_d4 := n64_l4_0
def n64_x4 := toC16 n64_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len4 : 1 = n64_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_L : LowN true n64_R n64_T 5 :=
  lowSearch n64_B n64_l4 (by decide +kernel)

def n65_T : Nat := 0x6f006f006f006f0
def n65_R : List Nat := [0,1,2,3]
def n65_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_B : baseOK n65_T n65_R n65_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s0 : SliceProp true n65_R n65_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n65_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s1 : SliceProp true n65_R n65_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n65_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s2 : SliceProp true n65_R n65_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n65_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s3 : SliceProp true n65_R n65_T (0xcccc,4,[2,0,3],false) :=
  mkSlice (w := 2) n65_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s4 : SliceProp true n65_R n65_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n65_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s5 : SliceProp true n65_R n65_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n65_B n41_B n41_L (by decide +kernel)
def n65_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,1,3],false),(0x3333,4,[0,2,3],false),(0xcccc,4,[2,0,3],false),(0xf0f,4,[3,0,1],false),(0xff00,4,[0,1,2],false)]
theorem n65_Z_ok : ∀ s ∈ n65_Z, SliceProp true n65_R n65_T s := by
  simp only [n65_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n65_s0
  · exact n65_s1
  · exact n65_s2
  · exact n65_s3
  · exact n65_s4
  · exact n65_s5
def n65_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[(1,0,2)]),(5,[(2,0,2)]),(5,[]),(5,[(1,1,2)]),(5,[(2,1,2)]),(1,[]),(0,[]),(3,[]),(2,[]),(0,[(1,0,1)]),(1,[(1,0,1)]),(4,[]),(4,[(0,0,1)]),(3,[(0,1,2),(1,0,3)]),(5,[(1,0,2),(1,1,2)]),(3,[(0,1,2)]),(0,[(1,0,1),(0,2,3)]),(4,[(0,0,2),(0,0,1)]),(4,[(2,0,2)]),(3,[(1,0,1)]),(1,[(3,1,2)]),(4,[(0,0,2)]),(3,[(3,0,1)]),(1,[(3,0,1),(2,2,3)]),(3,[(3,0,1),(2,2,3)]),(4,[(2,0,1),(2,0,2)]),(2,[(2,0,1)]),(1,[(0,1,2)]),(0,[(3,0,2)]),(5,[(2,1,2),(2,0,2)]),(0,[(3,0,2),(1,1,3)]),(1,[(0,1,2),(1,0,3)]),(2,[(0,0,2)]),(4,[(2,0,1)]),(5,[(2,0,2),(2,1,2)]),(5,[(1,1,2),(1,0,2)])]
def n65_t : Tabs := (n65_C.map (mkCut true n65_Z),[],[[],[0]],[4,5,6,7,9,10],[0,1,2,3,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_tp : TabsP true n65_R n65_T n65_t :=
  mkTabsP (cutsGood n65_Z_ok (by decide +kernel)) (by decide +kernel)
def n65_PM : List Nat := [16,32,64,0x80,0x200,0x400]
def n65_QM : List Nat := [1,2,4,8,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n65_C16 := toC16 n65_t.cuts
def n65_K16 := toC16 (n65_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_cfg : DagCfg true n65_R n65_T n65_E n65_t 36 36 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n65_PM n65_QM n65_C16 n65_K16 := mkDagCfg n65_B n65_tp (by decide +kernel)
def n65_d2_0 : List (List Nat) := [[w170,w184],[w155,w166]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l2_0 : LevelN true n65_T 2 n65_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n65_cfg (LevelN_nil true n65_T 1) rfl rfl (by decide +kernel)
def n65_d2 : List (List Nat) := n65_d2_0
theorem n65_l2 : LevelN true n65_T 2 n65_d2 := n65_l2_0
def n65_x2 := toC16 n65_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len2 : 2 = n65_d2.length := by decide +kernel
def n65_d3_0 : List (List Nat) := [[w175,w188,w199],[w92,w152,w179],[w64,w152,w163],[w34,w159,w199],[w33,w40,w152,w199],[w28,w33,w152,w199],[w28,w31,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l3_0 : LevelN true n65_T 3 n65_d3_0 :=
  levelStep_fast (nl := 2) (nx := n65_x2) (hintWords 64 10 [0x41099140e3a638d,0x9dd79d758627658,0x8d88d08a2]) n65_cfg n65_l2 n65_len2 rfl (by decide +kernel)
def n65_d3 : List (List Nat) := n65_d3_0
theorem n65_l3 : LevelN true n65_T 3 n65_d3 := n65_l3_0
def n65_x3 := toC16 n65_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len3 : 7 = n65_d3.length := by decide +kernel
def n65_d4_0 : List (List Nat) := [[w92,w152,w188,w199],[w64,w152,w178,w199],[w96,w152,w179,w199],[w96,w152,w155,w199],[w34,w117,w152,w199],[w34,w64,w152,w199],[w96,w152,w184,w199],[w96,w152,w159,w199],[w33,w47,w123,w152,w199],[w28,w47,w96,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_0 : LevelN true n65_T 4 n65_d4_0 :=
  levelStep_fast (nl := 7) (nx := n65_x3) (hintWords 64 10 [0x3cf103289264309,0x5010134d20c3943,0xc30e50d0555000,0x5c41124831d50c4,0x1b1084840c4b44,0x41014056695041,0x565969d25a605c,0xc81030df56b55f,0x1049d27927830c3,0xa210001041041c3,0xeaa55104069]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4 : List (List Nat) := n65_d4_0
theorem n65_l4 : LevelN true n65_T 4 n65_d4 := n65_l4_0
def n65_x4 := toC16 n65_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len4 : 10 = n65_d4.length := by decide +kernel
def n65_d5_0 : List (List Nat) := [[w96,w152,w188,w199],[w34,w123,w152,w199],[w92,w123,w152,w199],[w64,w96,w152,w199],[w47,w96,w123,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_0 : LevelN true n65_T 5 n65_d5_0 :=
  levelStep_fast (nl := 10) (nx := n65_x4) (hintWords 64 10 [0x28728728b24b289,0x2c7207bca0c3909,0x1871c30e61cb0c3,0x41186145146596,0xa1a58b68b59ac46,0x3c62c104ba56041,0x1421861b418618f,0x8208fca090f802,0x5141c2082082082,0x870871c7ac71c7,0x8208252972551c,0x1461ac082082082,0x1ed1c8236185177,0x822cb08b082207,0x208208b0822cb]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5 : List (List Nat) := n65_d5_0
theorem n65_l5 : LevelN true n65_T 5 n65_d5 := n65_l5_0
def n65_x5 := toC16 n65_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len5 : 5 = n65_d5.length := by decide +kernel
def n65_d6_0 : List (List Nat) := [[w96,w123,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l6_0 : LevelN true n65_T 6 n65_d6_0 :=
  levelStep_fast (nl := 5) (nx := n65_x5) (hintWords 64 10 [0x1651a9146147146,0x2241c8b05082986,0x8b9c7082ac81ea,0xa02]) n65_cfg n65_l5 n65_len5 rfl (by decide +kernel)
def n65_d6 : List (List Nat) := n65_d6_0
theorem n65_l6 : LevelN true n65_T 6 n65_d6 := n65_l6_0
def n65_x6 := toC16 n65_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len6 : 1 = n65_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_L : LowN true n65_R n65_T 7 :=
  lowSearch n65_B n65_l6 (by decide +kernel)

def n66_T : Nat := 0x676f0000676f000
def n66_R : List Nat := [0,1,2,3,4]
def n66_E : List (Nat × Nat × Nat) := [(0,16,17),(1,16,18),(2,8,12),(3,4,12),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_B : baseOK n66_T n66_R n66_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s0 : SliceProp true n66_R n66_T (0x55555555,6,[1,2,4,3],false) :=
  mkSlice (w := 0) n66_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s1 : SliceProp true n66_R n66_T (0xaaaaaaaa,5,[2,3,1,4],false) :=
  mkSlice (w := 1) n66_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s2 : SliceProp true n66_R n66_T (0x33333333,6,[0,2,4,3],false) :=
  mkSlice (w := 0) n66_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s3 : SliceProp true n66_R n66_T (0xcccccccc,5,[2,3,0,4],false) :=
  mkSlice (w := 2) n66_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s4 : SliceProp true n66_R n66_T (0xf000f,4,[4,0,1],false) :=
  mkSlice (w := 0) n66_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s5 : SliceProp true n66_R n66_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n66_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s6 : SliceProp true n66_R n66_T (0xff00ff,5,[4,2,0,1],false) :=
  mkSlice (w := 0) n66_B n64_B n64_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s7 : SliceProp true n66_R n66_T (0xff00ff00,7,[0,1,2,4],false) :=
  mkSlice (w := 8) n66_B n65_B n65_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s8 : SliceProp true n66_R n66_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n66_B n44_B n44_L (by decide +kernel)
def n66_Z : List SliceD := [(0x55555555,6,[1,2,4,3],false),(0xaaaaaaaa,5,[2,3,1,4],false),(0x33333333,6,[0,2,4,3],false),(0xcccccccc,5,[2,3,0,4],false),(0xf000f,4,[4,0,1],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff,5,[4,2,0,1],false),(0xff00ff00,7,[0,1,2,4],false),(0xffff0000,6,[0,1,2,3],false)]
theorem n66_Z_ok : ∀ s ∈ n66_Z, SliceProp true n66_R n66_T s := by
  simp only [n66_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n66_s0
  · exact n66_s1
  · exact n66_s2
  · exact n66_s3
  · exact n66_s4
  · exact n66_s5
  · exact n66_s6
  · exact n66_s7
  · exact n66_s8
def n66_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(1,[(0,2,3)]),(1,[(3,2,3)]),(1,[(0,0,1)]),(1,[(2,0,1)]),(8,[]),(3,[]),(6,[]),(5,[]),(4,[]),(7,[]),(0,[]),(2,[]),(0,[(0,0,2)]),(8,[(1,0,1)]),(0,[(0,0,2),(0,1,3)]),(6,[(0,0,2)]),(6,[(0,0,3)]),(3,[(0,0,1)]),(7,[(1,0,1),(0,3,4)]),(0,[(0,0,2),(0,1,2)]),(7,[(1,0,1)]),(0,[(0,1,3)]),(2,[(0,1,3)]),(0,[(0,1,3),(2,0,4)]),(8,[(0,2,3)]),(0,[(0,1,3),(0,1,2)]),(0,[(3,1,2),(0,1,3)]),(0,[(0,1,2)]),(0,[(0,1,2),(2,0,4)]),(0,[(3,1,2),(2,3,4)]),(0,[(3,1,2)]),(7,[(1,0,2)]),(2,[(1,0,1)]),(0,[(1,0,1)]),(3,[(0,2,3)]),(5,[(0,0,3)]),(3,[(3,2,3)]),(7,[(0,0,3),(1,1,2)]),(8,[(1,1,2)]),(0,[(0,1,3),(1,0,1)]),(3,[(0,0,1),(0,2,3)]),(0,[(1,0,1),(0,1,3)]),(3,[(0,0,1),(3,2,3)]),(3,[(0,2,3),(0,0,1)]),(2,[(0,0,2),(0,1,3)]),(8,[(0,2,3),(1,1,2)]),(7,[(0,0,3),(2,1,2)]),(1,[(0,2,3),(0,0,1)]),(4,[(0,0,1)]),(0,[(1,0,1),(0,3,4)]),(8,[(1,1,2),(0,3,4)]),(7,[(0,0,3)]),(0,[(1,0,1),(0,2,4)]),(2,[(0,0,2),(0,1,2)]),(8,[(1,0,2)]),(0,[(1,0,1),(3,2,4)]),(0,[(3,0,2)]),(0,[(3,0,2),(0,1,3)]),(1,[(3,2,3),(0,0,1)]),(2,[(0,1,3),(1,0,1)]),(2,[(1,0,1),(0,3,4)]),(7,[(3,1,3)]),(2,[(1,0,1),(3,2,4)]),(5,[(3,1,3)]),(7,[(3,1,3),(1,0,2)]),(1,[(0,0,1),(3,2,3)]),(0,[(0,1,3),(3,0,2)]),(1,[(0,0,1),(0,2,3)]),(8,[(0,2,3),(1,0,2)]),(7,[(3,1,3),(2,0,2)]),(6,[(2,0,3)]),(8,[(1,0,2),(0,3,4)]),(3,[(2,0,1)]),(6,[(1,1,2)]),(3,[(0,0,1),(1,2,4)]),(1,[(0,0,1),(1,2,4)]),(0,[(0,1,3),(1,0,4)]),(1,[(0,0,1),(2,2,4)]),(2,[(1,0,1),(0,1,3)]),(3,[(0,0,1),(2,2,4)]),(6,[(1,1,3)]),(2,[(0,1,3),(2,0,4)]),(7,[(2,0,2)]),(8,[(1,0,2),(0,2,3)]),(7,[(2,0,2),(0,3,4)]),(0,[(0,1,2),(0,1,3)]),(7,[(1,0,2),(0,3,4)]),(2,[(1,0,1),(0,2,4)]),(8,[(3,0,2),(1,1,4)]),(4,[(0,0,2)]),(6,[(2,1,2),(1,3,4)]),(5,[(2,0,1)]),(8,[(3,0,2)]),(8,[(3,1,2),(2,0,4)]),(4,[(0,0,1),(0,0,2)]),(8,[(0,0,2)]),(8,[(0,2,3),(3,0,2)]),(8,[(3,0,2),(0,2,3)]),(0,[(3,0,1)]),(8,[(0,1,2)]),(8,[(3,1,2)]),(0,[(0,1,3),(3,0,1)]),(8,[(0,2,3),(3,1,2)]),(0,[(3,0,1),(0,1,3)]),(8,[(3,1,2),(0,2,3)]),(5,[(3,1,3),(2,0,4)]),(8,[(3,0,2),(2,1,4)]),(4,[(2,0,2)]),(4,[(2,0,1)]),(6,[(2,0,2)]),(5,[(3,0,3)]),(3,[(3,2,3),(0,0,1)]),(6,[(2,1,3)]),(2,[(0,0,2)]),(8,[(0,2,3),(1,1,4)]),(7,[(0,1,3),(1,2,4)]),(8,[(0,2,3),(2,0,4)]),(8,[(2,2,3)]),(2,[(0,1,3),(1,0,4)]),(4,[(2,0,2),(2,0,1)]),(8,[(3,0,1)]),(7,[(3,1,3),(1,0,4)]),(0,[(3,0,2),(1,1,4)]),(7,[(3,1,3),(1,2,4)]),(5,[(0,1,3)]),(8,[(2,1,2)]),(8,[(2,1,2),(2,3,4)]),(8,[(0,2,3),(2,1,4)]),(8,[(0,2,3),(1,0,4)]),(6,[(2,0,2),(2,0,3)]),(4,[(2,0,1),(2,0,2)]),(6,[(2,0,3),(2,0,2)]),(5,[(1,0,2)]),(5,[(1,1,2)]),(6,[(2,0,1)]),(6,[(0,0,1)]),(2,[(3,1,2),(0,1,3)]),(5,[(2,0,2)]),(2,[(0,1,3),(0,1,2)]),(0,[(0,1,3),(3,1,2)]),(7,[(1,2,3)]),(2,[(0,1,2)]),(2,[(3,1,2),(2,3,4)]),(2,[(3,1,2)]),(7,[(3,2,3)])]
def n66_t : Tabs := (n66_C.map (mkCut true n66_Z),[],[[],[0]],[12,13,14,15,17,18,20,21,22,25,26],[0,1,2,3,4,5,6,7,8,9,10,11,16,19,23,24,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_tp : TabsP true n66_R n66_T n66_t :=
  mkTabsP (cutsGood n66_Z_ok (by decide +kernel)) (by decide +kernel)
def n66_PM : List Nat := [0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x100000,0x200000,0x400000,0x2000000,0x4000000]
def n66_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x10000,0x80000,0x800000,0x1000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n66_C16 := toC16 n66_t.cuts
def n66_K16 := toC16 (n66_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_cfg : DagCfg true n66_R n66_T n66_E n66_t 146 146 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n66_PM n66_QM n66_C16 n66_K16 := mkDagCfg n66_B n66_tp (by decide +kernel)
def n66_d1_0 : List (List Nat) := [[w169,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l1_0 : LevelN true n66_T 1 n66_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n66_cfg (LevelN_nil true n66_T 0) rfl rfl (by decide +kernel)
def n66_d1 : List (List Nat) := n66_d1_0
theorem n66_l1 : LevelN true n66_T 1 n66_d1 := n66_l1_0
def n66_x1 := toC16 n66_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_len1 : 1 = n66_d1.length := by decide +kernel
def n66_d2_0 : List (List Nat) := [[w173,w183,w185],[w94,w169,w185],[w173,w185,w203],[w29,w171,w214],[w65,w126,w171],[w65,w156,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l2_0 : LevelN true n66_T 2 n66_d2_0 :=
  levelStep_fast (nl := 1) (nx := n66_x1) (hintWords 256 8 [0x5f92]) n66_cfg n66_l1 n66_len1 rfl (by decide +kernel)
def n66_d2 : List (List Nat) := n66_d2_0
theorem n66_l2 : LevelN true n66_T 2 n66_d2 := n66_l2_0
def n66_x2 := toC16 n66_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_len2 : 6 = n66_d2.length := by decide +kernel
def n66_d3_0 : List (List Nat) := [[w87,w145,w149,w151],[w173,w183,w188,w214],[w96,w149,w176,w182],[w86,w94,w149,w185],[w36,w123,w149,w185],[w37,w122,w149,w176],[w96,w176,w182,w199],[w38,w96,w158,w214],[w96,w149,w176,w181],[w65,w149,w164,w188],[w87,w94,w149,w185],[w94,w127,w149,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l3_0 : LevelN true n66_T 3 n66_d3_0 :=
  levelStep_fast (nl := 6) (nx := n66_x2) (hintWords 256 8 [0x39a3093989203]) n66_cfg n66_l2 n66_len2 rfl (by decide +kernel)
def n66_d3_1 : List (List Nat) := [[w94,w127,w149],[w96,w103,w180,w214],[w94,w128,w149,w214],[w49,w173,w183,w214],[w152,w172,w182,w214],[w30,w152,w173,w214],[w29,w65,w149,w164],[w29,w76,w149,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l3_1 : LevelN true n66_T 3 n66_d3_1 :=
  levelStep_fast (nl := 6) (nx := n66_x2) (hintWords 256 8 [0x975f449c9b]) n66_cfg n66_l2 n66_len2 rfl (by decide +kernel)
def n66_d3 : List (List Nat) := (n66_d3_0 ++ n66_d3_1)
theorem n66_l3 : LevelN true n66_T 3 n66_d3 := (LevelN_append n66_l3_0 n66_l3_1)
def n66_x3 := toC16 n66_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_len3 : 20 = n66_d3.length := by decide +kernel
def n66_d4_0 : List (List Nat) := [[w96,w123,w145,w149,w151],[w96,w149,w178,w182,w214],[w94,w123,w149,w185],[w94,w123,w149,w185,w199],[w96,w149,w158,w178,w214],[w30,w96,w149,w178,w214],[w96,w149,w176,w183,w214],[w96,w149,w178,w181,w214],[w96,w149,w157,w178,w214],[w37,w123,w149,w185,w214],[w51,w96,w123,w149,w176],[w94,w96,w123,w149,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l4_0 : LevelN true n66_T 4 n66_d4_0 :=
  levelStep_fast (nl := 20) (nx := n66_x3) (hintWords 256 8 [0x96a8299594a70392,0x2cac2c2eab2c0303,0x35096af9a9a4c99,0x32c9c0312aa]) n66_cfg n66_l3 n66_len3 rfl (by decide +kernel)
def n66_d4_1 : List (List Nat) := [[w96,w127,w149,w214],[w88,w123,w126,w149,w214],[w59,w96,w103,w149,w214],[w96,w128,w149,w214],[w96,w152,w174,w182,w214],[w152,w173,w183,w214],[w65,w123,w149,w152,w164],[w65,w149,w152,w164],[w96,w149,w181,w187,w214],[w29,w96,w149,w157,w214],[w36,w42,w149,w152,w214],[w30,w36,w149,w152,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l4_1 : LevelN true n66_T 4 n66_d4_1 :=
  levelStep_fast (nl := 20) (nx := n66_x3) (hintWords 256 8 [0x5a30309e9d305a30,0x2c2c2bb30342125a,0x5a30a05a303b2944,0x93314d5aa742445a,0x82789ba3b6a13131,0x8bb9787884a48382,0x84a35fa5]) n66_cfg n66_l3 n66_len3 rfl (by decide +kernel)
def n66_d4_2 : List (List Nat) := [[w30,w32,w149,w152,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l4_2 : LevelN true n66_T 4 n66_d4_2 :=
  levelStep_fast (nl := 20) (nx := n66_x3) (hintWords 256 8 [0x7884]) n66_cfg n66_l3 n66_len3 rfl (by decide +kernel)
def n66_d4 : List (List Nat) := (n66_d4_0 ++ (n66_d4_1 ++ n66_d4_2))
theorem n66_l4 : LevelN true n66_T 4 n66_d4 := (LevelN_append n66_l4_0 (LevelN_append n66_l4_1 n66_l4_2))
def n66_x4 := toC16 n66_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_len4 : 25 = n66_d4.length := by decide +kernel
def n66_d5_0 : List (List Nat) := [[w96,w123,w145,w149,w152,w214],[w96,w123,w145,w151,w152,w199],[w46,w96,w123,w149,w152,w214],[w96,w123,w148,w149,w151,w214],[w49,w96,w123,w148,w149,w214],[w45,w96,w123,w152,w199,w214],[w96,w123,w137,w152,w199,w214],[w96,w123,w148,w150,w152,w214],[w94,w123,w149,w188,w214],[w94,w123,w152,w179,w214],[w94,w123,w152,w185,w199],[w91,w96,w123,w152,w199,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l5_0 : LevelN true n66_T 5 n66_d5_0 :=
  levelStep_fast (nl := 25) (nx := n66_x4) (hintWords 256 8 [0x920908121103100f,0x1803030707920014,0x3199203031a1203,0x2aac29281e1d1b03,0x2c2c2d2c2b282829,0x2c942e2c2c2f2c2e,0x331023253231242c,0x35242335241023,0x2436232327232400,0x380024249495]) n66_cfg n66_l4 n66_len4 rfl (by decide +kernel)
def n66_d5_1 : List (List Nat) := [[w65,w96,w123,w149,w178,w214],[w65,w96,w123,w152,w170,w214],[w65,w96,w114,w152,w199,w214],[w65,w96,w149,w178,w214],[w65,w96,w152,w170,w214],[w96,w123,w149,w174,w188,w214],[w96,w149,w178,w183,w214],[w37,w123,w149,w188,w214],[w51,w96,w123,w149,w178,w214],[w96,w123,w149,w176,w214],[w96,w127,w152,w199,w214],[w96,w129,w149,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l5_1 : LevelN true n66_T 5 n66_d5_1 :=
  levelStep_fast (nl := 25) (nx := n66_x4) (hintWords 256 8 [0x123b3b3a03121603,0x12979643423f3d3c,0x453b3b3a3b443c42,0x2013d3b453b463b,0x284b284912024847,0x4a4c030312170303,0x4c4a4c4d4c4d4c4c,0x97994c98124c4f4e,0xb32828034b2a5028,0x5051505250505150,0x355973c0316509b,0x3455603031a9c4a,0x9803030303450303,0x4545ad45b61212b4,0x590103039c545554,0x9e5a5a0206010135,0x303030303035a5a,0x3032a0303090303,0x1209121212120303,0x95b121212129e12,0x95b]) n66_cfg n66_l4 n66_len4 rfl (by decide +kernel)
def n66_d5_2 : List (List Nat) := [[w88,w123,w126,w152,w199,w214],[w59,w96,w103,w152,w199,w214],[w96,w103,w123,w149,w214],[w96,w128,w152,w199,w214],[w60,w94,w123,w149,w214],[w83,w96,w123,w152,w199,w214],[w60,w76,w96,w123,w149,w214],[w65,w83,w96,w152,w199,w214],[w83,w96,w152,w199,w214],[w60,w76,w123,w149,w214],[w96,w149,w152,w182,w214],[w94,w123,w149,w152,w183,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l5_2 : LevelN true n66_T 5 n66_d5_2 :=
  levelStep_fast (nl := 25) (nx := n66_x4) (hintWords 256 8 [0x1019f23235e2500,0x303030361a00223,0x12b8030303036209,0x9030309091212a0,0x5a02010159626209,0x29ba66295a5aa15a,0x31672c2c312c2c29,0x22c69312c2b6831,0x102680303030300,0x2b036c6c026b6a02,0x70706d707003032b,0x696d7029686d6d67,0x5a931111bc11a270,0x731117115a117373,0x2dbb121173735a74,0x2c2c2c2c]) n66_cfg n66_l4 n66_len4 rfl (by decide +kernel)
def n66_d5_3 : List (List Nat) := [[w94,w149,w152,w183,w214],[w37,w122,w149,w152,w214],[w96,w123,w149,w152,w158,w214],[w65,w123,w149,w152,w174,w214],[w37,w65,w123,w149,w152,w214],[w65,w96,w110,w149,w152,w214],[w65,w96,w152,w154,w214],[w65,w96,w149,w152,w158,w214],[w96,w149,w152,w158,w214],[w30,w96,w149,w152,w214],[w65,w96,w149,w152,w174,w214],[w65,w149,w152,w174,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l5_3 : LevelN true n66_T 5 n66_d5_3 :=
  levelStep_fast (nl := 25) (nx := n66_x4) (hintWords 256 8 [0x4d314d1010a3104d,0x732c2c2d1031106e,0x755a0f110f737373,0x1147525a52111175,0x120712121275755a,0xa4774b4b4b4b1212,0x406c3b5250505050,0x7f7f111212471212,0x12121212407f4912,0x4780806c96474712,0x80126c804712126c,0x1212124712114780,0x4773736c97474711,0x3b3b3b3b3a737349,0x6c4711774b4b4747,0x818181813b3b3a47]) n66_cfg n66_l4 n66_len4 rfl (by decide +kernel)
def n66_d5_4 : List (List Nat) := [[w37,w65,w149,w152,w214],[w49,w96,w123,w149,w174,w214],[w96,w123,w149,w152,w172,w214],[w61,w123,w149,w152,w174,w214],[w49,w96,w149,w183,w214],[w96,w149,w152,w181,w183,w214],[w96,w149,w152,w181,w214],[w96,w149,w152,w157,w214],[w37,w49,w123,w149,w214],[w36,w51,w123,w149,w152,w214],[w30,w51,w96,w149,w152,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l5_4 : LevelN true n66_T 5 n66_d5_4 :=
  levelStep_fast (nl := 25) (nx := n66_x4) (hintWords 256 8 [0x753a75756c3a473a,0x47115250504747a5,0x1b0303030375756c,0x8509080303100303,0x121287864c4c4b09,0x8987737387878886,0x1112121209867373,0x115a1173735a9911,0x1273735aa6111111,0xbd80806c9a474712,0x474712476c47be80,0x38c11178080a76c,0x878a50507575871b,0x810375758787888a,0x1131107531a9a86e,0x6c47736caaa91180]) n66_cfg n66_l4 n66_len4 rfl (by decide +kernel)
def n66_d5 : List (List Nat) := ((n66_d5_0 ++ n66_d5_1) ++ (n66_d5_2 ++ (n66_d5_3 ++ n66_d5_4)))
theorem n66_l5 : LevelN true n66_T 5 n66_d5 := (LevelN_append (LevelN_append n66_l5_0 n66_l5_1) (LevelN_append n66_l5_2 (LevelN_append n66_l5_3 n66_l5_4)))
def n66_x5 := toC16 n66_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_len5 : 59 = n66_d5.length := by decide +kernel
def n66_d6_0 : List (List Nat) := [[w96,w123,w145,w152,w199,w214],[w96,w123,w148,w149,w152,w214],[w96,w123,w148,w151,w152,w199,w214],[w49,w96,w123,w148,w152,w199,w214],[w94,w123,w152,w188,w199,w214],[w65,w96,w123,w152,w178,w199,w214],[w65,w96,w152,w178,w199,w214],[w96,w123,w149,w178,w214],[w96,w123,w152,w170,w214],[w96,w123,w152,w176,w199,w214],[w96,w129,w152,w199,w214],[w96,w103,w123,w152,w199,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l6_0 : LevelN true n66_T 6 n66_d6_0 :=
  levelStep_fast (nl := 59) (nx := n66_x5) (hintWords 256 8 [0x50e0000000d0600,0xe00000000,0x6060606050e0600,0x80809060606060e,0x920000070a0a0709,0x3031612030e9313,0x316030316030303,0x1217121217120312,0x303030903940307,0x319039203030308,0x9700091c96950415,0x9800000895059300,0x22242322961f9915,0x242325222223230b,0x2327262323232323,0x2324249a26242324,0x2323343423239b10,0x23050523239c27,0xc0239d80000060b,0x23e9f9e21060202,0x20121a002020639,0x3741020202020240,0x4040a14140024002,0x23e3e0202a24702,0x303160302050237,0x316030303030303,0x303031603030303,0x34ae04fa4de4a03,0x45d53c1203030303,0x544a035303a19e45,0x3030303a703a64a,0,0x1600000700000000,0x808080800000000,0x4848d63d07070707,0x70807070707a29f,0x707070708080808,0x537000008001c,0x375700000000,0x3758060c060c0000,0x8080808083737d7,0xa0708080808a757,0x70a,0,0x606000000002200,0xa806060606060606,0xa909090906060606,0x595c09095c09095c,0x55d00095959095c,0x5d240000000000,0xab060c0ce5000000,0x75d0808600c0606,0x95d5d0000070909,0x5d090909ac09]) n66_cfg n66_l5 n66_len5 rfl (by decide +kernel)
def n66_d6_1 : List (List Nat) := [[w60,w94,w123,w152,w199,w214],[w60,w76,w96,w123,w152,w199,w214],[w60,w76,w123,w152,w199,w214],[w60,w96,w123,w149,w214],[w94,w123,w149,w152,w214],[w65,w96,w123,w149,w152,w214],[w65,w96,w110,w152,w199,w214],[w65,w96,w152,w160,w199,w214],[w65,w96,w112,w152,w199,w214],[w65,w96,w149,w152,w214],[w96,w123,w149,w152,w174,w214],[w96,w149,w152,w183,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l6_1 : LevelN true n66_T 6 n66_d6_1 :=
  levelStep_fast (nl := 59) (nx := n66_x5) (hintWords 512 7 [0x2c46237418c4623,0xc446641188c460b,0x18cca230288c2023,0x90462311894c631,0xc462ae188c44665,0x2500019d400,0x3b5d825002c0c60b,0x944a25000004a25,0x144a6e129b44a64,0x944a251198cca25,0x1b5666d36894ca6f,0x49c80309048246d,0x482412090482403,0x482412090481212,0x482412738482412,0x1c4120904824e212,0x4966b0349a55c68,0x5c2412048482412,0x1c4d271090482412,0x5820160b0582c09,0x584831080582cef,0x4032160c8586224,0x906210790b56cb5,0x643219570c4489a,0x40ec34188643219,0x6448190c8642019,0x482c03018483224,0x482407092e02412,0x481212090481012,0x2e97217090487419,0x5c24470c865d69e,0x48801209048d812,0x4824170c8482412,0x80c190c9247c19,0x80206010180402,0x8d8023c8e40402,0x1e4043e0111c0440,0x1ec0c7a5d8080a02,0x1f08006200180c06,0x880021c9f40c06,0x1f8804003018fc7e,0xf880405e11c8040,0x188005201f88e3e,0x1900c06031000c40,0x18c864010e4046c,0x100c847361b08e06,0x48c864361b0c805,0x497cbd0910c24bb,0x482440090488ebf,0x30580470c85c326c,0x10142403611d843a,0x6432190c865dc6c,0x11c32473b0f8d819,0x648019200643219,0xc0e03018580616,0xc06030480c2c07,0x5806030180c0685,0x2546070380d0203,0x1d80f00900c0617,0xc06030480c0e04,0x31186090400c0603,0x1c0e070380c3203,0x250ca4430240e07,0x2d89b00090489a09,0x240e077e3d0e673,0x1c0e070385c0e07,0x250c12090482409,0x3218ec6431cd0c09,0x5f848e612]) n66_cfg n66_l5 n66_len5 rfl (by decide +kernel)
def n66_d6_2 : List (List Nat) := [[w37,w123,w149,w152,w214],[w51,w96,w123,w149,w152,w214],[w96,w123,w149,w151,w214],[w49,w96,w123,w149,w214],[w96,w123,w150,w152,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l6_2 : LevelN true n66_T 6 n66_d6_2 :=
  levelStep_fast (nl := 59) (nx := n66_x5) (hintWords 512 7 [0x1c2c070b0582c16,0x581209450591409,0x1c0f040b1d4ea16,0x29514090381c0e07,0x1d4eab729024128a,0x1c0e090381d84ba,0x228ea8a048240e07,0xe0e030b05996ca,0x33024170bc182cfa,0x2412070c85d7e12,0x1c3208040641009,0x6432095301c0e07,0x1c321904b840e07,0x240e07038640e09,0x692a1a0c8641219,0x220120904825108b,0x6406090480c1209,0x2510190c8643219,0x481209440241209,0x6432190c8481209,0x2510190ca203219,0x2432880c8651009,0x200608040201008,0x481012040201003,0x641008468201008,0x40586874486d2c1b,0x6432190ca1d941b,0x41512c67f21c3219,0x6432190c8643287,0x79321e0ca1c3287,0x1c0e070381c0e8f,0x643219040201008,0x1c0e07038643219,0x641008040200e07,0x1c0e190c8643219,0x1c0e070401c0e07,0x8040201007]) n66_cfg n66_l5 n66_len5 rfl (by decide +kernel)
def n66_d6 : List (List Nat) := (n66_d6_0 ++ (n66_d6_1 ++ n66_d6_2))
theorem n66_l6 : LevelN true n66_T 6 n66_d6 := (LevelN_append n66_l6_0 (LevelN_append n66_l6_1 n66_l6_2))
def n66_x6 := toC16 n66_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_len6 : 29 = n66_d6.length := by decide +kernel
def n66_d7_0 : List (List Nat) := [[w96,w123,w148,w152,w199,w214],[w96,w123,w152,w178,w199,w214],[w60,w96,w123,w152,w199,w214],[w94,w123,w152,w199,w214],[w65,w96,w123,w152,w199,w214],[w65,w96,w152,w199,w214],[w96,w123,w149,w152,w214],[w96,w123,w151,w152,w199,w214],[w49,w96,w123,w152,w199,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l7_0 : LevelN true n66_T 7 n66_d7_0 :=
  levelStep_fast (nl := 29) (nx := n66_x6) (hintWords 256 8 [0xb060000,0,0xb00000000,0x606060600060000,0x6060c0606060606,0x800000009000606,0xa00000007000000,0x500000092000000,0x1515151593150000,0x150e0e15950e0e94,0xb00,8,0xb00002000000000,0x808080800000000,0x600000000000c00,0x3737b32109202009,0x2008080008009897,0x808080808080899,0x9a0700000808,0x9b0000000a0a0000,0x3709000005000000,0xb900060606062037,0x6060b0b06060006,0x906060609060606,0x506060607060606,0x6060606ba060606,0x909090909080809,0x606a09f65659e63,0x606060806060606,0x9060606060c0606,0x908090908a10909,0x965650908650809,0xb0b0b0b0b0b0b0b,0x72050b0534343434,0x5343434349e7296,0x34a2340505050505,0x505050505343434,0x600060606050505,0x6060606060b0600,0x606090606060806,0x606070606060a06,0x606060606390605,0x3e3e3ebc3997390c,0x60505050505053e,0x606060c0606060c,0x606063e0606063e,0x5060606060c0506,0x5053e3e3e3ea33e,0xa406050505050505,0x3e06a606a5063906,0x399839050c053e06,0x505053e3e3e3ebd,0x3e3e3ea73e050505,0x50505050505053e,0xc6a8071716931605,0x90899080907aa16,0x7c4c01919a216be,0xb6080907c717a9c5,0xa31919bf17a10908,0xab0719070a0a09a7,0x941cad081908ac09,0xb09000909098e1c,0x909090808090009,0x505050505050909,0x6090c0906090909,0x909090909080809,0x505050505050505,0x909090909070905,0xac09090908080807,0x508080908090908,0x505050508080505,0xb08000800080808,0xc08060806080808,0xa08080708080808,0x8ae07080808080a,0x808901f951f0508,0x505099191090808,0x808080805050505,0x505050509919109,0x808ad9108080505,0x808080808080808,0x50505050508]) n66_cfg n66_l6 n66_len6 rfl (by decide +kernel)
def n66_d7 : List (List Nat) := n66_d7_0
theorem n66_l7 : LevelN true n66_T 7 n66_d7 := n66_l7_0
def n66_x7 := toC16 n66_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_len7 : 9 = n66_d7.length := by decide +kernel
def n66_d8_0 : List (List Nat) := [[w96,w123,w152,w199,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l8_0 : LevelN true n66_T 8 n66_d8_0 :=
  levelStep_fast (nl := 9) (nx := n66_x7) (hintWords 256 8 [0x9d0b930b0c0b920b,0x505950b0a0a0a0a,0xa0a940c9c0ca09f,0x979605059e0c0a0a,0x5990a0a0a0a980a,0xa05050a9a05]) n66_cfg n66_l7 n66_len7 rfl (by decide +kernel)
def n66_d8 : List (List Nat) := n66_d8_0
theorem n66_l8 : LevelN true n66_T 8 n66_d8 := n66_l8_0
def n66_x8 := toC16 n66_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_len8 : 1 = n66_d8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_L : LowN true n66_R n66_T 9 :=
  lowSearch n66_B n66_l8 (by decide +kernel)

def n67_T : Nat := 0x1e1e1e1e1e1e1e1e
def n67_R : List Nat := [0,1,2]
def n67_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_B : baseOK n67_T n67_R n67_E = true := by decide +kernel
def n67_Z : List SliceD := []
theorem n67_Z_ok : ∀ s ∈ n67_Z, SliceProp true n67_R n67_T s := by simp [n67_Z]
def n67_C : List (Nat × List (Nat × Nat × Nat)) := []
def n67_t : Tabs := (n67_C.map (mkCut true n67_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_tp : TabsP true n67_R n67_T n67_t :=
  mkTabsP (cutsGood n67_Z_ok (by decide +kernel)) (by decide +kernel)
def n67_PM : List Nat := [2,4,8,16]
def n67_QM : List Nat := [1,32,64,0x80]
def n67_C16 := toC16 n67_t.cuts
def n67_K16 := toC16 (n67_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_cfg : DagCfg true n67_R n67_T n67_E n67_t 0 0 15 4 4 16 0x1111 0xffff n67_PM n67_QM n67_C16 n67_K16 := mkDagCfg n67_B n67_tp (by decide +kernel)
def n67_d1_0 : List (List Nat) := [[w148,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_l1_0 : LevelN true n67_T 1 n67_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n67_cfg (LevelN_nil true n67_T 0) rfl rfl (by decide +kernel)
def n67_d1 : List (List Nat) := n67_d1_0
theorem n67_l1 : LevelN true n67_T 1 n67_d1 := n67_l1_0
def n67_x1 := toC16 n67_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_len1 : 1 = n67_d1.length := by decide +kernel
def n67_d2_0 : List (List Nat) := [[w96,w148,w152],[w148,w152],[w55,w123,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_l2_0 : LevelN true n67_T 2 n67_d2_0 :=
  levelStep_fast (nl := 1) (nx := n67_x1) (hintWords 2 64 [0]) n67_cfg n67_l1 n67_len1 rfl (by decide +kernel)
def n67_d2 : List (List Nat) := n67_d2_0
theorem n67_l2 : LevelN true n67_T 2 n67_d2 := n67_l2_0
def n67_x2 := toC16 n67_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_len2 : 3 = n67_d2.length := by decide +kernel
def n67_d3_0 : List (List Nat) := [[w96,w123,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_l3_0 : LevelN true n67_T 3 n67_d3_0 :=
  levelStep_fast (nl := 3) (nx := n67_x2) (hintWords 8 21 [0x5458]) n67_cfg n67_l2 n67_len2 rfl (by decide +kernel)
def n67_d3 : List (List Nat) := n67_d3_0
theorem n67_l3 : LevelN true n67_T 3 n67_d3 := n67_l3_0
def n67_x3 := toC16 n67_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_len3 : 1 = n67_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_L : LowN true n67_R n67_T 4 :=
  lowSearch n67_B n67_l3 (by decide +kernel)

def n72_T : Nat := 0x288028802880288
def n72_R : List Nat := [0,1,2,3]
def n72_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_B : baseOK n72_T n72_R n72_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_s0 : SliceProp true n72_R n72_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n72_B n25_B n25_L (by decide +kernel)
def n72_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n72_Z_ok : ∀ s ∈ n72_Z, SliceProp true n72_R n72_T s := by
  simp only [n72_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n72_s0
def n72_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n72_t : Tabs := (n72_C.map (mkCut true n72_Z),[],[],[3,7,9],[0,1,2,4,5,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_tp : TabsP true n72_R n72_T n72_t :=
  mkTabsP (cutsGood n72_Z_ok (by decide +kernel)) (by decide +kernel)
def n72_PM : List Nat := [8,0x80,0x200]
def n72_QM : List Nat := [1,2,4,16,32,64,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n72_C16 := toC16 n72_t.cuts
def n72_K16 := toC16 (n72_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_cfg : DagCfg true n72_R n72_T n72_E n72_t 5 5 8191 3 13 8192 0x4002001 0x7fffffffff n72_PM n72_QM n72_C16 n72_K16 := mkDagCfg n72_B n72_tp (by decide +kernel)
def n72_d4_0 : List (List Nat) := [[w96,w123,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l4_0 : LevelN true n72_T 4 n72_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n72_cfg (LevelN_nil true n72_T 3) rfl rfl (by decide +kernel)
def n72_d4 : List (List Nat) := n72_d4_0
theorem n72_l4 : LevelN true n72_T 4 n72_d4 := n72_l4_0
def n72_x4 := toC16 n72_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_len4 : 1 = n72_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_L : LowN true n72_R n72_T 5 :=
  lowSearch n72_B n72_l4 (by decide +kernel)

def n74_T : Nat := 0x2cc02cc02cc02cc
def n74_R : List Nat := [0,1,2,3]
def n74_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_B : baseOK n74_T n74_R n74_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s0 : SliceProp true n74_R n74_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n74_B n25_B n25_L (by decide +kernel)
def n74_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n74_Z_ok : ∀ s ∈ n74_Z, SliceProp true n74_R n74_T s := by
  simp only [n74_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n74_s0
def n74_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n74_t : Tabs := (n74_C.map (mkCut true n74_Z),[],[],[2,3,6,7,9],[0,1,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_tp : TabsP true n74_R n74_T n74_t :=
  mkTabsP (cutsGood n74_Z_ok (by decide +kernel)) (by decide +kernel)
def n74_PM : List Nat := [4,8,64,0x80,0x200]
def n74_QM : List Nat := [1,2,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n74_C16 := toC16 n74_t.cuts
def n74_K16 := toC16 (n74_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_cfg : DagCfg true n74_R n74_T n74_E n74_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n74_PM n74_QM n74_C16 n74_K16 := mkDagCfg n74_B n74_tp (by decide +kernel)
def n74_d4_0 : List (List Nat) := [[w96,w123,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l4_0 : LevelN true n74_T 4 n74_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n74_cfg (LevelN_nil true n74_T 3) rfl rfl (by decide +kernel)
def n74_d4 : List (List Nat) := n74_d4_0
theorem n74_l4 : LevelN true n74_T 4 n74_d4 := n74_l4_0
def n74_x4 := toC16 n74_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_len4 : 1 = n74_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_L : LowN true n74_R n74_T 5 :=
  lowSearch n74_B n74_l4 (by decide +kernel)

def n75_T : Nat := 0x2e002e002e002e
def n75_R : List Nat := [0,1,2,3]
def n75_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_B : baseOK n75_T n75_R n75_E = true := by decide +kernel
def n75_Z : List SliceD := []
theorem n75_Z_ok : ∀ s ∈ n75_Z, SliceProp true n75_R n75_T s := by simp [n75_Z]
def n75_C : List (Nat × List (Nat × Nat × Nat)) := []
def n75_t : Tabs := (n75_C.map (mkCut true n75_Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_tp : TabsP true n75_R n75_T n75_t :=
  mkTabsP (cutsGood n75_Z_ok (by decide +kernel)) (by decide +kernel)
def n75_PM : List Nat := [2,4,8,32]
def n75_QM : List Nat := [1,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n75_C16 := toC16 n75_t.cuts
def n75_K16 := toC16 (n75_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_cfg : DagCfg true n75_R n75_T n75_E n75_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n75_PM n75_QM n75_C16 n75_K16 := mkDagCfg n75_B n75_tp (by decide +kernel)
def n75_d3_0 : List (List Nat) := [[w96,w123,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_l3_0 : LevelN true n75_T 3 n75_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n75_cfg (LevelN_nil true n75_T 2) rfl rfl (by decide +kernel)
def n75_d3 : List (List Nat) := n75_d3_0
theorem n75_l3 : LevelN true n75_T 3 n75_d3 := n75_l3_0
def n75_x3 := toC16 n75_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_len3 : 1 = n75_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_L : LowN true n75_R n75_T 4 :=
  lowSearch n75_B n75_l3 (by decide +kernel)

def n76_T : Nat := 0x2ec0c0002ec0c0
def n76_R : List Nat := [0,1,2,3,4]
def n76_E : List (Nat × Nat × Nat) := [(0,16,17),(1,4,6),(2,2,6),(3,17,25),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_B : baseOK n76_T n76_R n76_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s0 : SliceProp true n76_R n76_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n76_B n72_B n72_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s1 : SliceProp true n76_R n76_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n76_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s2 : SliceProp true n76_R n76_T (0x44444444,4,[2,3,4],false) :=
  mkSlice (w := 2) n76_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s3 : SliceProp true n76_R n76_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n76_B n74_B n74_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s4 : SliceProp true n76_R n76_T (0xff00ff,6,[0,1,4,2],false) :=
  mkSlice (w := 0) n76_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s5 : SliceProp true n76_R n76_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n76_B n75_B n75_L (by decide +kernel)
def n76_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x44444444,4,[2,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff,6,[0,1,4,2],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n76_Z_ok : ∀ s ∈ n76_Z, SliceProp true n76_R n76_T s := by
  simp only [n76_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n76_s0
  · exact n76_s1
  · exact n76_s2
  · exact n76_s3
  · exact n76_s4
  · exact n76_s5
def n76_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(5,[]),(1,[]),(3,[]),(2,[]),(4,[])]
def n76_t : Tabs := (n76_C.map (mkCut true n76_Z),[],[],[6,7,14,15,17,18,19,21],[0,1,2,3,4,5,8,9,10,11,12,13,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_tp : TabsP true n76_R n76_T n76_t :=
  mkTabsP (cutsGood n76_Z_ok (by decide +kernel)) (by decide +kernel)
def n76_PM : List Nat := [64,0x80,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000]
def n76_QM : List Nat := [1,2,4,8,16,32,0x100,0x200,0x400,0x800,0x1000,0x2000,0x10000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n76_C16 := toC16 n76_t.cuts
def n76_K16 := toC16 (n76_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_cfg : DagCfg true n76_R n76_T n76_E n76_t 6 6 16777215 8 24 16777216 0x1000001000001000001000001000001000001000001 0xffffffffffffffffffffffffffffffffffffffffffffffff n76_PM n76_QM n76_C16 n76_K16 := mkDagCfg n76_B n76_tp (by decide +kernel)
def n76_d6_0 : List (List Nat) := [[w96,w123,w152,w199,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l6_0 : LevelN true n76_T 6 n76_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x240002000000080,0x16db7099248db71a,0xb49b59]) n76_cfg (LevelN_nil true n76_T 5) rfl rfl (by decide +kernel)
def n76_d6 : List (List Nat) := n76_d6_0
theorem n76_l6 : LevelN true n76_T 6 n76_d6 := n76_l6_0
def n76_x6 := toC16 n76_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_len6 : 1 = n76_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_L : LowN true n76_R n76_T 7 :=
  lowSearch n76_B n76_l6 (by decide +kernel)

def n103_T : Nat := 0x7f807f807f807f8
def n103_R : List Nat := [0,1,2,3]
def n103_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_B : baseOK n103_T n103_R n103_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s0 : SliceProp true n103_R n103_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n103_B n67_B n67_L (by decide +kernel)
def n103_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n103_Z_ok : ∀ s ∈ n103_Z, SliceProp true n103_R n103_T s := by
  simp only [n103_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n103_s0
def n103_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n103_t : Tabs := (n103_C.map (mkCut true n103_Z),[],[],[3,4,5,6,7,8,9,10],[0,1,2,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_tp : TabsP true n103_R n103_T n103_t :=
  mkTabsP (cutsGood n103_Z_ok (by decide +kernel)) (by decide +kernel)
def n103_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x400]
def n103_QM : List Nat := [1,2,4,0x800,0x1000,0x2000,0x4000,0x8000]
def n103_C16 := toC16 n103_t.cuts
def n103_K16 := toC16 (n103_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_cfg : DagCfg true n103_R n103_T n103_E n103_t 3 3 255 8 8 256 0x101010101010101 0xffffffffffffffff n103_PM n103_QM n103_C16 n103_K16 := mkDagCfg n103_B n103_tp (by decide +kernel)
def n103_d4_0 : List (List Nat) := [[w96,w123,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l4_0 : LevelN true n103_T 4 n103_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x24000]) n103_cfg (LevelN_nil true n103_T 3) rfl rfl (by decide +kernel)
def n103_d4 : List (List Nat) := n103_d4_0
theorem n103_l4 : LevelN true n103_T 4 n103_d4 := n103_l4_0
def n103_x4 := toC16 n103_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_len4 : 1 = n103_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_L : LowN true n103_R n103_T 5 :=
  lowSearch n103_B n103_l4 (by decide +kernel)

def n104_T : Nat := 0x3dc03dc03dc03dc
def n104_R : List Nat := [0,1,2,3]
def n104_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_B : baseOK n104_T n104_R n104_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s0 : SliceProp true n104_R n104_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n104_B n67_B n67_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s1 : SliceProp true n104_R n104_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n104_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s2 : SliceProp true n104_R n104_T (0x3333,4,[3,0,2],false) :=
  mkSlice (w := 0) n104_B n25_B n25_L (by decide +kernel)
def n104_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[3,0,2],false)]
theorem n104_Z_ok : ∀ s ∈ n104_Z, SliceProp true n104_R n104_T s := by
  simp only [n104_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n104_s0
  · exact n104_s1
  · exact n104_s2
def n104_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(1,[(0,1,2)]),(1,[(0,1,2),(1,0,3)]),(1,[(3,1,2)])]
def n104_t : Tabs := (n104_C.map (mkCut true n104_Z),[],[[]],[2,3,4,6,7,8,9],[0,1,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_tp : TabsP true n104_R n104_T n104_t :=
  mkTabsP (cutsGood n104_Z_ok (by decide +kernel)) (by decide +kernel)
def n104_PM : List Nat := [4,8,16,64,0x80,0x100,0x200]
def n104_QM : List Nat := [1,2,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n104_C16 := toC16 n104_t.cuts
def n104_K16 := toC16 (n104_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_cfg : DagCfg true n104_R n104_T n104_E n104_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n104_PM n104_QM n104_C16 n104_K16 := mkDagCfg n104_B n104_tp (by decide +kernel)
def n104_d3_0 : List (List Nat) := [[w96,w152,w183,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l3_0 : LevelN true n104_T 3 n104_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n104_cfg (LevelN_nil true n104_T 2) rfl rfl (by decide +kernel)
def n104_d3 : List (List Nat) := n104_d3_0
theorem n104_l3 : LevelN true n104_T 3 n104_d3 := n104_l3_0
def n104_x3 := toC16 n104_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_len3 : 1 = n104_d3.length := by decide +kernel
def n104_d4_0 : List (List Nat) := [[w96,w123,w149,w152,w199],[w96,w123,w152,w199,w205],[w26,w96,w123,w152,w199],[w47,w96,w123,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l4_0 : LevelN true n104_T 4 n104_d4_0 :=
  levelStep_fast (nl := 1) (nx := n104_x3) (hintWords 8 21 [0xa80411cd0]) n104_cfg n104_l3 n104_len3 rfl (by decide +kernel)
def n104_d4 : List (List Nat) := n104_d4_0
theorem n104_l4 : LevelN true n104_T 4 n104_d4 := n104_l4_0
def n104_x4 := toC16 n104_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_len4 : 4 = n104_d4.length := by decide +kernel
def n104_d5_0 : List (List Nat) := [[w96,w123,w152,w199]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l5_0 : LevelN true n104_T 5 n104_d5_0 :=
  levelStep_fast (nl := 4) (nx := n104_x4) (hintWords 16 16 [0x20010000,0x9876111111111102]) n104_cfg n104_l4 n104_len4 rfl (by decide +kernel)
def n104_d5 : List (List Nat) := n104_d5_0
theorem n104_l5 : LevelN true n104_T 5 n104_d5 := n104_l5_0
def n104_x5 := toC16 n104_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_len5 : 1 = n104_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_L : LowN true n104_R n104_T 6 :=
  lowSearch n104_B n104_l5 (by decide +kernel)

def n106_T : Nat := 0x3fd5c0003fd5c0
def n106_R : List Nat := [0,1,2,3,4]
def n106_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_B : baseOK n106_T n106_R n106_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s0 : SliceProp true n106_R n106_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n106_B n103_B n103_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s1 : SliceProp true n106_R n106_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n106_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s2 : SliceProp true n106_R n106_T (0x3030303,4,[4,0,3],false) :=
  mkSlice (w := 0) n106_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s3 : SliceProp true n106_R n106_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n106_B n104_B n104_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s4 : SliceProp true n106_R n106_T (0x550055,4,[4,1,2],false) :=
  mkSlice (w := 0) n106_B n4_B n4_L (by decide +kernel)
def n106_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x3030303,4,[4,0,3],false),(0xcccccccc,6,[0,2,3,4],false),(0x550055,4,[4,1,2],false)]
theorem n106_Z_ok : ∀ s ∈ n106_Z, SliceProp true n106_R n106_T s := by
  simp only [n106_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n106_s0
  · exact n106_s1
  · exact n106_s2
  · exact n106_s3
  · exact n106_s4
def n106_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(3,[]),(4,[])]
def n106_t : Tabs := (n106_C.map (mkCut true n106_Z),[],[],[6,7,8,10,12,14,15,16,17,18,19,20,21],[0,1,2,3,4,5,9,11,13,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_tp : TabsP true n106_R n106_T n106_t :=
  mkTabsP (cutsGood n106_Z_ok (by decide +kernel)) (by decide +kernel)
def n106_PM : List Nat := [64,0x80,0x100,0x400,0x1000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000]
def n106_QM : List Nat := [1,2,4,8,16,32,0x200,0x800,0x2000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n106_C16 := toC16 n106_t.cuts
def n106_K16 := toC16 (n106_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_cfg : DagCfg true n106_R n106_T n106_E n106_t 5 5 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n106_PM n106_QM n106_C16 n106_K16 := mkDagCfg n106_B n106_tp (by decide +kernel)
def n106_d6_0 : List (List Nat) := [[w96,w123,w152,w199,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l6_0 : LevelN true n106_T 6 n106_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x2040000008000000,0x24924924924924d2,0x124892]) n106_cfg (LevelN_nil true n106_T 5) rfl rfl (by decide +kernel)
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

def n107_T : Nat := 0x1155cc0032fece0a
def n107_R : List Nat := [0,1,2,3,4,5]
def n107_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,1,5),(3,2,10),(4,2,18),(5,1,33)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_B : baseOK n107_T n107_R n107_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s0 : SliceProp true n107_R n107_T (0xaaaaaaaaaaaaaaaa,6,[4,5,2,1,3],true) :=
  mkSlice (w := 1) n107_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s1 : SliceProp true n107_R n107_T (0x33003300330033,6,[4,2,0,5],false) :=
  mkSlice (w := 0) n107_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s2 : SliceProp true n107_R n107_T (0xcccccccccccccccc,7,[2,0,5,3,4],false) :=
  mkSlice (w := 2) n107_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s3 : SliceProp true n107_R n107_T (0xf0f0f0f0f0f0f0f,9,[0,5,1,3,4],false) :=
  mkSlice (w := 0) n107_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s4 : SliceProp true n107_R n107_T (0xffff0000ffff0000,7,[2,0,5,1,3],false) :=
  mkSlice (w := 16) n107_B n55_B n55_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s5 : SliceProp true n107_R n107_T (0xffffffff,8,[0,2,1,4,3],false) :=
  mkSlice (w := 0) n107_B n56_B n56_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s6 : SliceProp true n107_R n107_T (0xf0f0f0f00000000,5,[1,3,0,4],false) :=
  mkSlice (w := 32) n107_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s7 : SliceProp true n107_R n107_T (0x8888888888888888,5,[4,5,2,3],true) :=
  mkSlice (w := 3) n107_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s8 : SliceProp true n107_R n107_T (0xa5a5a5a5a5a5a5a5,9,[0,5,1,3,4],false) :=
  mkEqSlice (src := 0) (dst := 2) n107_B n66_B n66_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s9 : SliceProp true n107_R n107_T (0x505050505050505,6,[5,1,4,3],false) :=
  mkSlice (w := 0) n107_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s10 : SliceProp true n107_R n107_T (0xa0a0a0a0a0a0a0a,4,[4,5,1,3],true) :=
  mkSlice (w := 1) n107_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s11 : SliceProp true n107_R n107_T (0x50505050,4,[4,1,3],false) :=
  mkSlice (w := 4) n107_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s12 : SliceProp true n107_R n107_T (0xa0a0a0a0a0a0a0a0,5,[1,3,5,4],false) :=
  mkSlice (w := 5) n107_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s13 : SliceProp true n107_R n107_T (0x5500550055005500,5,[2,5,1,4],false) :=
  mkSlice (w := 8) n107_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s14 : SliceProp true n107_R n107_T (0xaa00aa00aa00aa00,5,[4,5,2,1],true) :=
  mkSlice (w := 9) n107_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s15 : SliceProp true n107_R n107_T (0x5555000055550000,4,[2,5,1,3],false) :=
  mkSlice (w := 16) n107_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s16 : SliceProp true n107_R n107_T (0xaaaaaaaa55555555,7,[2,1,3,0,4],false) :=
  mkEqSlice (src := 0) (dst := 5) n107_B n76_B n76_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s17 : SliceProp true n107_R n107_T (0x55555555,6,[2,1,4,3],false) :=
  mkSlice (w := 0) n107_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s18 : SliceProp true n107_R n107_T (0xaaaaaaaa,5,[1,3,4,2],true) :=
  mkSlice (w := 1) n107_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s19 : SliceProp true n107_R n107_T (0x505050500000000,4,[4,1,3],false) :=
  mkSlice (w := 32) n107_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s20 : SliceProp true n107_R n107_T (0x3000300030003,4,[4,0,5],false) :=
  mkSlice (w := 0) n107_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s21 : SliceProp true n107_R n107_T (0xc0c0c0c0c0c0c0c,6,[0,5,3,4],false) :=
  mkSlice (w := 2) n107_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s22 : SliceProp true n107_R n107_T (0xc0c0c0c0c0c0c0c0,5,[0,5,3,4],false) :=
  mkSlice (w := 6) n107_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s23 : SliceProp true n107_R n107_T (0xcc00cc00cc00cc,4,[4,2,0,5],false) :=
  mkSlice (w := 2) n107_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s24 : SliceProp true n107_R n107_T (0x3300330033003300,6,[4,2,0,5],false) :=
  mkSlice (w := 8) n107_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s25 : SliceProp true n107_R n107_T (0x33000000330000,4,[2,0,5],false) :=
  mkSlice (w := 16) n107_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s26 : SliceProp true n107_R n107_T (0x330033,3,[4,0,2],false) :=
  mkSlice (w := 0) n107_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s27 : SliceProp true n107_R n107_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n107_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s28 : SliceProp true n107_R n107_T (0xc0c0c0c00000000,4,[3,0,4],false) :=
  mkSlice (w := 34) n107_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s29 : SliceProp true n107_R n107_T (0xf000f000f000f,5,[4,1,0,5],false) :=
  mkSlice (w := 0) n107_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s30 : SliceProp true n107_R n107_T (0xf000f000f000f00,7,[0,5,1,4],false) :=
  mkSlice (w := 8) n107_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s31 : SliceProp true n107_R n107_T (0xf000f000f000f000,5,[0,5,1,4],false) :=
  mkSlice (w := 12) n107_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s32 : SliceProp true n107_R n107_T (0xf0f00000f0f0000,6,[0,5,1,3],false) :=
  mkSlice (w := 16) n107_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s33 : SliceProp true n107_R n107_T (0xf0f0f0f,6,[0,1,3,4],false) :=
  mkSlice (w := 0) n107_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s34 : SliceProp true n107_R n107_T (0xf0f0f0f000000000,5,[1,3,0,4],false) :=
  mkSlice (w := 36) n107_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s35 : SliceProp true n107_R n107_T (0xff000000ff0000,5,[1,2,0,5],false) :=
  mkSlice (w := 16) n107_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s36 : SliceProp true n107_R n107_T (0xff000000ff000000,5,[2,0,5,1],false) :=
  mkSlice (w := 24) n107_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s37 : SliceProp true n107_R n107_T (0xff00ff00,6,[0,2,1,4],false) :=
  mkSlice (w := 8) n107_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s38 : SliceProp true n107_R n107_T (0xf000f0000000000,4,[1,0,4],false) :=
  mkSlice (w := 40) n107_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s39 : SliceProp true n107_R n107_T (0xffff00000000ffff,7,[2,1,3,0,4],false) :=
  mkEqSlice (src := 4) (dst := 5) n107_B n106_B n106_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_s40 : SliceProp true n107_R n107_T (0xffff0000,4,[0,2,1,3],false) :=
  mkSlice (w := 16) n107_B n12_B n12_L (by decide +kernel)
def n107_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,6,[4,5,2,1,3],true),(0x33003300330033,6,[4,2,0,5],false),(0xcccccccccccccccc,7,[2,0,5,3,4],false),(0xf0f0f0f0f0f0f0f,9,[0,5,1,3,4],false),(0xffff0000ffff0000,7,[2,0,5,1,3],false),(0xffffffff,8,[0,2,1,4,3],false),(0xf0f0f0f00000000,5,[1,3,0,4],false),(0x8888888888888888,5,[4,5,2,3],true),(0xa5a5a5a5a5a5a5a5,9,[0,5,1,3,4],false),(0x505050505050505,6,[5,1,4,3],false),(0xa0a0a0a0a0a0a0a,4,[4,5,1,3],true),(0x50505050,4,[4,1,3],false),(0xa0a0a0a0a0a0a0a0,5,[1,3,5,4],false),(0x5500550055005500,5,[2,5,1,4],false),(0xaa00aa00aa00aa00,5,[4,5,2,1],true),(0x5555000055550000,4,[2,5,1,3],false),(0xaaaaaaaa55555555,7,[2,1,3,0,4],false),(0x55555555,6,[2,1,4,3],false),(0xaaaaaaaa,5,[1,3,4,2],true),(0x505050500000000,4,[4,1,3],false),(0x3000300030003,4,[4,0,5],false),(0xc0c0c0c0c0c0c0c,6,[0,5,3,4],false),(0xc0c0c0c0c0c0c0c0,5,[0,5,3,4],false),(0xcc00cc00cc00cc,4,[4,2,0,5],false),(0x3300330033003300,6,[4,2,0,5],false),(0x33000000330000,4,[2,0,5],false),(0x330033,3,[4,0,2],false),(0xcccccccc,5,[0,2,3,4],false),(0xc0c0c0c00000000,4,[3,0,4],false),(0xf000f000f000f,5,[4,1,0,5],false),(0xf000f000f000f00,7,[0,5,1,4],false),(0xf000f000f000f000,5,[0,5,1,4],false),(0xf0f00000f0f0000,6,[0,5,1,3],false),(0xf0f0f0f,6,[0,1,3,4],false),(0xf0f0f0f000000000,5,[1,3,0,4],false),(0xff000000ff0000,5,[1,2,0,5],false),(0xff000000ff000000,5,[2,0,5,1],false),(0xff00ff00,6,[0,2,1,4],false),(0xf000f0000000000,4,[1,0,4],false),(0xffff00000000ffff,7,[2,1,3,0,4],false),(0xffff0000,4,[0,2,1,3],false)]
theorem n107_Z_ok : ∀ s ∈ n107_Z, SliceProp true n107_R n107_T s := by
  simp only [n107_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n107_s0
  · exact n107_s1
  · exact n107_s2
  · exact n107_s3
  · exact n107_s4
  · exact n107_s5
  · exact n107_s6
  · exact n107_s7
  · exact n107_s8
  · exact n107_s9
  · exact n107_s10
  · exact n107_s11
  · exact n107_s12
  · exact n107_s13
  · exact n107_s14
  · exact n107_s15
  · exact n107_s16
  · exact n107_s17
  · exact n107_s18
  · exact n107_s19
  · exact n107_s20
  · exact n107_s21
  · exact n107_s22
  · exact n107_s23
  · exact n107_s24
  · exact n107_s25
  · exact n107_s26
  · exact n107_s27
  · exact n107_s28
  · exact n107_s29
  · exact n107_s30
  · exact n107_s31
  · exact n107_s32
  · exact n107_s33
  · exact n107_s34
  · exact n107_s35
  · exact n107_s36
  · exact n107_s37
  · exact n107_s38
  · exact n107_s39
  · exact n107_s40
def n107_C : List (Nat × List (Nat × Nat × Nat)) := [(26,[]),(40,[]),(10,[]),(15,[]),(6,[]),(7,[]),(14,[]),(0,[]),(12,[]),(4,[]),(36,[]),(18,[]),(29,[]),(2,[]),(30,[]),(32,[]),(9,[]),(1,[]),(3,[(3,0,4)]),(33,[]),(17,[]),(21,[]),(3,[(0,2,3)]),(3,[]),(3,[(3,1,4)]),(25,[]),(32,[(0,0,2)]),(11,[]),(13,[]),(20,[]),(19,[]),(30,[(1,0,2)]),(22,[]),(0,[(0,3,4)]),(12,[(0,0,1)]),(23,[]),(29,[(1,1,2)]),(35,[(1,0,2)]),(28,[]),(18,[(0,0,1)]),(31,[]),(35,[(1,0,1),(1,2,4)]),(14,[(1,0,2)]),(6,[(0,0,1)]),(14,[(1,1,2)]),(4,[(0,3,4),(1,1,3)]),(38,[]),(17,[(0,1,3)]),(0,[(0,3,4),(1,1,2)]),(13,[(1,0,1)]),(7,[(1,1,2)]),(1,[(1,1,3)]),(14,[(3,1,2)]),(9,[(0,1,3)]),(2,[(2,1,3)]),(10,[(0,2,3)]),(21,[(1,0,2)]),(6,[(0,0,1),(1,2,4)]),(28,[(3,0,1)]),(21,[(2,0,2)]),(11,[(0,1,2)]),(9,[(0,1,3),(0,1,2)]),(6,[(0,0,1),(2,2,4)]),(17,[(0,1,3),(0,1,2)]),(19,[(0,1,2)]),(36,[(2,1,3)]),(21,[(0,2,3)]),(0,[(1,1,2),(0,3,4)]),(0,[(0,3,4),(1,2,5)]),(18,[(0,0,1),(1,3,4)]),(32,[(0,2,3),(1,0,2)]),(34,[(0,0,1)]),(4,[(0,3,4),(3,1,3)]),(2,[(1,3,4)]),(4,[(1,1,3),(0,3,4)]),(13,[(2,0,2)]),(35,[(2,0,2)]),(2,[(3,3,4)]),(21,[(3,2,3)]),(0,[(0,3,4),(1,0,2)]),(0,[(0,3,4),(1,1,5)]),(12,[(0,0,1),(1,2,4)]),(0,[(0,3,4),(2,1,5)]),(12,[(0,0,1),(2,2,4)]),(21,[(2,1,2)]),(9,[(0,1,2),(0,1,3)]),(18,[(0,0,1),(1,2,3)]),(0,[(1,0,2),(0,3,4)]),(17,[(0,1,2),(0,1,3)]),(1,[(2,2,3)]),(1,[(2,2,3),(1,1,3)]),(18,[(0,0,1),(2,3,4)]),(33,[(0,1,2),(1,0,1)]),(17,[(0,1,3),(2,0,4)]),(27,[]),(35,[]),(0,[(1,1,2)]),(9,[(0,1,2)]),(4,[(1,1,3)]),(0,[(1,0,2)]),(7,[(1,0,2)]),(4,[(1,0,1),(1,3,5)]),(25,[(1,0,1)]),(18,[(1,2,3)]),(34,[]),(18,[(3,2,3)]),(4,[(1,0,2)]),(30,[(2,0,2)]),(3,[(3,0,2)]),(25,[(1,0,2)]),(30,[(2,1,2)]),(25,[(2,0,2)]),(7,[(3,1,2)]),(4,[(3,1,3)]),(4,[(3,1,3),(0,3,4)]),(36,[(1,0,2)]),(32,[(3,0,2),(0,2,3)]),(32,[(0,2,3),(3,0,2)]),(36,[(2,0,2)]),(32,[(3,0,2)]),(3,[(3,0,2),(2,4,5)]),(3,[(3,0,2),(1,1,5)]),(30,[(1,1,2)]),(5,[]),(3,[(0,2,3),(3,0,2)]),(12,[(0,0,1),(3,2,3)]),(12,[(3,2,3),(0,0,1)]),(3,[(3,0,2),(0,2,3)]),(12,[(3,2,3)]),(15,[(1,0,1)]),(22,[(3,1,3),(2,0,4)]),(35,[(1,1,3)]),(22,[(3,1,3)]),(27,[(2,0,3)]),(30,[(3,0,3)]),(30,[(0,0,3)]),(8,[]),(36,[(1,1,3)]),(30,[(0,0,3),(1,2,4)]),(8,[(0,2,3)]),(6,[(0,2,3)]),(4,[(0,3,4)]),(4,[(0,3,4),(1,1,5)]),(28,[(0,1,2),(1,0,3)]),(32,[(0,2,3)]),(8,[(0,2,3),(1,0,5)]),(28,[(1,0,1)]),(22,[(0,0,3)]),(28,[(0,1,2)]),(4,[(0,3,4),(1,0,5)]),(7,[(1,2,3)]),(4,[(0,3,4),(1,2,5)]),(7,[(1,1,3)]),(8,[(0,2,3),(1,1,5)]),(29,[(0,0,1)]),(8,[(0,2,3),(0,2,4)]),(6,[(0,2,3),(0,0,1)]),(29,[(2,0,1)]),(9,[(3,1,2),(0,1,3)]),(17,[(3,1,2),(0,1,3)]),(8,[(2,2,3)]),(17,[(2,1,3)]),(32,[(2,2,3)]),(11,[(2,1,2)]),(19,[(2,1,2)]),(24,[]),(17,[(3,1,3)]),(21,[(0,0,3)]),(8,[(0,2,4)]),(32,[(1,0,2)]),(17,[(0,1,2)]),(9,[(3,1,2),(2,3,4)]),(17,[(3,1,2),(2,3,4)]),(9,[(3,1,2)]),(17,[(3,1,2)]),(8,[(0,3,4)]),(17,[(0,2,3)]),(4,[(0,3,4),(1,0,2)]),(33,[(0,1,2)]),(5,[(0,2,4)]),(0,[(2,3,4)]),(12,[(2,0,1)]),(34,[(2,0,1)]),(18,[(2,0,1)]),(6,[(2,0,1)]),(33,[(2,1,2)]),(37,[]),(6,[(3,2,3)]),(33,[(3,0,3)]),(28,[(3,1,2)]),(6,[(3,2,3),(0,0,1)]),(38,[(3,1,2)]),(30,[(3,0,3),(1,2,4)]),(14,[(1,1,3)]),(34,[(3,2,3)]),(36,[(1,2,3)]),(7,[(2,2,3)]),(4,[(0,3,4),(2,1,5)]),(22,[(2,0,2)]),(3,[(3,0,4),(0,2,3)]),(14,[(1,2,3)]),(7,[(2,1,3)]),(22,[(2,1,2)]),(4,[(0,3,4),(2,2,5)]),(14,[(2,1,3)]),(34,[(3,2,3),(0,0,1)]),(4,[(3,2,3),(0,3,4)]),(4,[(3,2,3)]),(12,[(0,2,3)]),(29,[(2,0,2)]),(1,[(1,2,3)]),(4,[(1,1,2)]),(3,[(1,0,1)]),(12,[(0,0,1),(0,2,3)]),(16,[]),(1,[(1,1,3),(2,2,3)]),(37,[(1,0,2)]),(35,[(2,0,2),(1,3,4)]),(13,[(1,1,2)]),(9,[(0,1,3),(2,0,4)]),(22,[(2,0,1)]),(31,[(2,0,1)]),(30,[(1,0,2),(0,3,4)]),(35,[(2,1,3)]),(30,[(3,2,3)]),(37,[(3,2,3)]),(4,[(1,0,2),(0,3,4)]),(22,[(1,1,2)]),(31,[(1,1,2)]),(13,[(1,0,1),(1,2,4)]),(35,[(1,0,3)]),(4,[(0,3,4),(1,2,3)]),(3,[(0,2,3),(1,0,5)]),(5,[(0,2,4),(1,0,5)]),(7,[(3,0,2),(1,1,4)]),(25,[(2,0,1),(1,2,3)]),(7,[(3,0,2)]),(25,[(2,0,1)]),(27,[(1,0,2)]),(22,[(1,0,2)]),(34,[(0,0,1),(1,2,4)]),(35,[(1,1,2)]),(33,[(0,1,2),(1,0,4)]),(27,[(2,0,2)]),(3,[(0,2,3),(2,0,5)]),(34,[(0,0,1),(2,2,4)]),(37,[(2,0,2)]),(33,[(0,1,2),(2,0,4)]),(5,[(0,2,4),(1,1,5)]),(27,[(1,1,2)]),(37,[(1,1,2)]),(5,[(0,2,4),(1,3,5)]),(4,[(1,2,3),(0,3,4)]),(32,[(0,2,3),(1,1,2)]),(4,[(0,3,4),(3,2,3)]),(35,[(1,0,1),(1,3,4)]),(32,[(0,2,3),(3,1,2)]),(3,[(0,2,3),(2,4,5)]),(5,[(0,2,4),(2,3,5)]),(35,[(2,0,3)]),(3,[(0,2,3),(1,1,5)]),(3,[(0,2,3),(2,1,5)]),(3,[(0,2,3),(0,2,4)]),(5,[(0,2,4),(0,2,3)]),(35,[(1,0,1)]),(4,[(0,3,4),(1,0,3)]),(4,[(1,0,3),(0,3,4)]),(35,[(1,0,1),(3,3,4)]),(33,[(0,1,2),(0,1,3)]),(33,[(0,1,3),(0,1,2)]),(35,[(2,0,2),(1,1,4)]),(27,[(2,1,2)]),(37,[(2,1,2)]),(5,[(0,2,3),(0,2,4)]),(3,[(0,2,3),(3,1,2)]),(3,[(3,1,2),(0,2,3)]),(1,[(1,1,3),(0,0,4)]),(31,[(3,1,3)]),(24,[(1,1,3)]),(3,[(0,2,4)]),(30,[(0,2,3)]),(5,[(0,2,3)]),(4,[(1,0,3)]),(4,[(1,0,2),(1,3,5)]),(4,[(1,0,3),(3,2,5)]),(4,[(1,2,3)]),(33,[(0,1,3)]),(4,[(2,0,2)]),(5,[(2,2,3)]),(33,[(2,1,3)]),(3,[(3,1,2)]),(4,[(1,0,1),(1,2,5)]),(33,[(0,2,3)]),(17,[(3,2,3)]),(33,[(2,2,3)]),(39,[])]
def n107_t : Tabs := (n107_C.map (mkCut true n107_Z),[],[[]],[1,3,9,10,11,14,15,17,18,19,20,21,22,23,25,28,29,42,43,46,47,48,50,52,54,56,60],[0,2,4,5,6,7,8,12,13,16,24,26,27,30,31,32,33,34,35,36,37,38,39,40,41,44,45,49,51,53,55,57,58,59,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_tp : TabsP true n107_R n107_T n107_t :=
  mkTabsP (cutsGood n107_Z_ok (by decide +kernel)) (by decide +kernel)
def n107_PM : List Nat := [2,8,0x200,0x400,0x800,0x4000,0x8000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x10000000,0x20000000,0x40000000000,0x80000000000,0x400000000000,0x800000000000,0x1000000000000,0x4000000000000,0x10000000000000,0x40000000000000,0x100000000000000,0x1000000000000000]
def n107_QM : List Nat := [1,4,16,32,64,0x80,0x100,0x1000,0x2000,0x10000,0x1000000,0x4000000,0x8000000,0x40000000,0x80000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x20000000000,0x100000000000,0x200000000000,0x2000000000000,0x8000000000000,0x20000000000000,0x80000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n107_C16 := toC16 n107_t.cuts
def n107_K16 := toC16 (n107_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_cfg : DagCfg true n107_R n107_T n107_E n107_t 296 296 137438953471 27 37 137438953472 0x4000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n107_PM n107_QM n107_C16 n107_K16 := mkDagCfg n107_B n107_tp (by decide +kernel)
def n107_d4_0 : List (List Nat) := [[w96,w117,w214,w215,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l4_0 : LevelN true n107_T 4 n107_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n107_cfg (LevelN_nil true n107_T 3) rfl rfl (by decide +kernel)
def n107_d4 : List (List Nat) := n107_d4_0
theorem n107_l4 : LevelN true n107_T 4 n107_d4 := n107_l4_0
def n107_x4 := toC16 n107_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_len4 : 1 = n107_d4.length := by decide +kernel
def n107_d5_0 : List (List Nat) := [[w56,w117,w145,w193,w214,w223],[w96,w117,w131,w214,w223,w235],[w96,w117,w145,w193,w219,w223],[w96,w117,w145,w219,w223,w235],[w96,w117,w147,w194,w214,w223],[w96,w117,w147,w214,w223,w235],[w11,w96,w117,w214,w219,w235],[w67,w96,w145,w147,w152,w223],[w67,w96,w117,w145,w193,w223],[w67,w96,w117,w145,w223,w235],[w11,w67,w96,w117,w214,w235],[w96,w117,w145,w193,w214,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l5_0 : LevelN true n107_T 5 n107_d5_0 :=
  levelStep_fast (nl := 1) (nx := n107_x4) (hintWords 128 9 [0x2b533d3ab56ae5ab,39]) n107_cfg n107_l4 n107_len4 rfl (by decide +kernel)
def n107_d5_1 : List (List Nat) := [[w68,w96,w117,w145,w193,w214],[w96,w117,w147,w193,w214,w223],[w57,w96,w117,w193,w214,w223],[w63,w96,w117,w145,w214,w223],[w63,w96,w117,w214,w223],[w69,w96,w117,w145,w214,w223],[w54,w96,w117,w145,w214,w223],[w11,w69,w96,w117,w214],[w96,w123,w142,w191,w214,w232],[w6,w117,w123,w133,w214,w235],[w6,w76,w117,w122,w214,w235],[w6,w69,w76,w117,w123,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l5_1 : LevelN true n107_T 5 n107_d5_1 :=
  levelStep_fast (nl := 1) (nx := n107_x4) (hintWords 512 7 [0xac4422258a4444b,0x9a5029238a4442b,0x16c562b2d898562b,0x17c2720088562b]) n107_cfg n107_l4 n107_len4 rfl (by decide +kernel)
def n107_d5_2 : List (List Nat) := [[w123,w124,w133,w152,w214,w223],[w69,w76,w96,w123,w214,w232],[w76,w96,w119,w123,w214,w232],[w17,w76,w96,w117,w122,w235],[w96,w117,w123,w214,w217,w235],[w96,w117,w122,w207,w214,w235],[w69,w96,w117,w123,w207,w214],[w96,w116,w117,w123,w214,w235],[w96,w117,w118,w152,w209,w214],[w6,w117,w123,w140,w214,w235],[w6,w96,w117,w152,w209,w219],[w6,w67,w96,w117,w152,w209]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l5_2 : LevelN true n107_T 5 n107_d5_2 :=
  levelStep_fast (nl := 1) (nx := n107_x4) (hintWords 256 8 [0x2b270045005100c4,0x53400c]) n107_cfg n107_l4 n107_len4 rfl (by decide +kernel)
def n107_d5_3 : List (List Nat) := [[w96,w117,w123,w140,w214,w226],[w96,w117,w123,w143,w214,w235],[w117,w123,w140,w144,w214,w226],[w10,w117,w123,w140,w214,w235],[w117,w123,w141,w144,w214,w223],[w117,w123,w143,w144,w214,w235],[w96,w117,w168,w214,w219,w223],[w96,w117,w213,w219,w223,w235],[w96,w117,w214,w218,w223,w235],[w67,w96,w117,w168,w214,w223],[w66,w96,w117,w214,w223,w235],[w67,w96,w117,w213,w223,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l5_3 : LevelN true n107_T 5 n107_d5_3 :=
  levelStep_fast (nl := 1) (nx := n107_x4) (hintWords 256 8 [0x5e7debea7debeaea,0x5e002b002b2bff2b,0xff2b]) n107_cfg n107_l4 n107_len4 rfl (by decide +kernel)
def n107_d5_4 : List (List Nat) := [[w77,w96,w117,w123,w214,w238],[w96,w115,w117,w214,w223,w235],[w96,w117,w213,w218,w223,w235],[w66,w96,w117,w213,w223,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l5_4 : LevelN true n107_T 5 n107_d5_4 :=
  levelStep_fast (nl := 1) (nx := n107_x4) (hintWords 256 8 [0x2b5eff2b2b5e2b00,0xff2b]) n107_cfg n107_l4 n107_len4 rfl (by decide +kernel)
def n107_d5 : List (List Nat) := ((n107_d5_0 ++ n107_d5_1) ++ (n107_d5_2 ++ (n107_d5_3 ++ n107_d5_4)))
theorem n107_l5 : LevelN true n107_T 5 n107_d5 := (LevelN_append (LevelN_append n107_l5_0 n107_l5_1) (LevelN_append n107_l5_2 (LevelN_append n107_l5_3 n107_l5_4)))
def n107_x5 := toC16 n107_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_len5 : 52 = n107_d5.length := by decide +kernel
def n107_d6_0 : List (List Nat) := [[w96,w117,w145,w193,w199,w214,w223],[w96,w117,w145,w199,w214,w223,w235],[w58,w144,w152,w214,w223],[w117,w144,w145,w152,w214,w223],[w56,w117,w145,w152,w214,w223],[w96,w117,w131,w152,w214,w223],[w58,w96,w117,w214,w223,w235],[w96,w117,w145,w184,w214,w223],[w96,w117,w145,w152,w219,w223],[w96,w117,w147,w152,w214,w223],[w11,w96,w117,w152,w214,w219,w223],[w96,w117,w148,w214,w219,w223,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l6_0 : LevelN true n107_T 6 n107_d6_0 :=
  levelStep_fast (nl := 52) (nx := n107_x5) (hintWords 512 7 [0xac562c148a85429,0x884437108dc6e21,0x8c4e231288c3837,0x846e371b8dc4627,0xdc4237108dc4237,0x884437110dc4437,0x9c4e27138884e37,0x944a22128944225,0xdc6e371b89c4a25,0xdc6e38110884422,0x944221138887239,0x944a25128f44a00,0xf04528128944a25,0xfc7c3e108847622,0xdc46411b88c463b,0x8c46231188c6e21,0xac5625118884423,0x10c0000180c48529,0xac4c2b13ca46243,0xc44422180ac562b,0xcc4427130884430,0x1104a221109c4c27,0x884a25129108800,0x884422128944a25,0x88562b221108c22,0x944a371b8944a26,0x8c8d2a128949425,0xdc6e251291a5623,0x94944a128943825,0x848c221108a5825,0x9c5646968ac5637,0x4b8612d958ac4f2e,0x4c27]) n107_cfg n107_l5 n107_len5 rfl (by decide +kernel)
def n107_d6_1 : List (List Nat) := [[w67,w96,w117,w145,w152,w223],[w11,w67,w96,w117,w152,w214,w223],[w67,w96,w117,w148,w214,w223,w235],[w96,w117,w145,w152,w214,w232],[w68,w96,w117,w145,w152,w214],[w96,w117,w145,w147,w152,w214,w223],[w57,w96,w117,w145,w152,w214,w223],[w96,w117,w145,w193,w214,w223],[w96,w117,w193,w214,w223],[w96,w117,w145,w214,w223,w235],[w11,w96,w117,w214,w235],[w69,w96,w117,w148,w214,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l6_1 : LevelN true n107_T 6 n107_d6_1 :=
  levelStep_fast (nl := 52) (nx := n107_x5) (hintWords 512 7 [0x946e21251286e37,0x944a25128b65e25,0x9c4e2b274c49d30,0x4c44c27180c6642b,0x140a000280944b32,0x9c4a25128944a25,0x1404c51239466627,0x944e26130ac5650,0x1484a271389c4e27,0x944a2512948a400,0x150a63c29cd04a25,0x11a6b2f0e128a452,0x8c4c221b8b44c22,0x13c45281113a6c1c,0xa66a292793c9e22,0x4d26730954dc4536,0x11c8e562793c4426,0x884457110984456,0x889e2227888ae3c,0x13c444f1113c444f,0xa67022110884422,0x11c8e47238a45229,0x889e22110887847,0x11c8e22158885622,0xc000302c0888e47,0x4c65631968884430,0x9c60309c8884e26,0xac5622158ac4c2b,0x9c44221309e742b,0xac562b180c05622,0xac562b158ac5627,0xac56301589c562b,0x888640110888622,0xc05630158c04430,0xac562b9916a5c5a,0xac562b15cec562b,0x90b65b2e0ac4422,0x884400001744437,0x16cb6262d8984433,0x4ec5622158884539,0x4c5b]) n107_cfg n107_l5 n107_len5 rfl (by decide +kernel)
def n107_d6_2 : List (List Nat) := [[w54,w96,w123,w145,w199,w214,w223],[w96,w117,w214,w223,w236],[w13,w96,w117,w214,w223],[w96,w109,w117,w214,w223,w235],[w12,w96,w109,w117,w214,w223],[w96,w117,w214,w228,w235],[w12,w96,w117,w214,w228],[w96,w117,w214,w228,w236],[w7,w96,w117,w214,w228],[w17,w71,w96,w117,w214,w235],[w72,w96,w123,w199,w214,w235],[w96,w123,w142,w191,w199,w214,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l6_2 : LevelN true n107_T 6 n107_d6_2 :=
  levelStep_fast (nl := 52) (nx := n107_x5) (hintWords 512 7 [0x10c002634ce84c04,0x886022000f04422,0x562b180880030,0xda00180ac602b,0x9c000015800006d,0xdc2b000ac5600,0xac5600158ac5627,0xdc6e2b158ac562b,0x745637158dc6e2b,0xac6e2b1b8005637,0x9c4e37000ac562b,0x6e271b89c6e1d,0x1bc006f000dc5637,0x4e00000ac0000,0x1b4443018000562b,0xda73110886030,0xac562b368ac4e00,0x1b44e6d1109cda2b,0x1bcea6f3a09c4427,0x1bc4e371b888446f,0xac6e37379d86e37,0x8844430009cde2b,0x6022180880040,0xc05630158005630,0xac000036800da00,0x562b0009c0000,0xac562b13800662b,0xac002b158ac5600,0xac6e37158ac002b,0xdc3a2b1b8ac6e37,0xdc5637158dc002b,0xac002b1b8ac562b,0x9c6e1d1389c6e00,0xdc5637000dc4e37,0xac000037800de00,0x562b0009c0000,0x880040110888600,0xac6022000c04430,0x602b180ac002b,0x5600001b4006d,0xac002b158004e00,0x562b1589c0033,0xac562b158ac562b,0xdc56371b8ac6e37,0xac6e00158dc3a2b,0xdc002b158ac5637,0x9c6e271b8744e27,0x1bc0037158dc0037,0x2b00000de00,0x1f45600158ac0027,0x1b4da7d3e8acfa2b,0x1b4fc7e3e8dc0000,0xac562b3f1b4fc7e,0x1f8fc6d3f1b4fc7e,0x2000202008050281,0x4002041b4da82]) n107_cfg n107_l5 n107_len5 rfl (by decide +kernel)
def n107_d6_3 : List (List Nat) := [[w96,w123,w142,w152,w214,w232],[w96,w117,w123,w142,w191,w214,w223],[w94,w117,w146,w152,w214,w223],[w6,w76,w117,w123,w199,w214,w235],[w6,w117,w123,w133,w152,w214,w223],[w6,w76,w117,w123,w184,w214,w223],[w6,w76,w117,w122,w152,w214,w223],[w6,w76,w117,w123,w214,w235],[w6,w25,w76,w123,w214,w235],[w6,w76,w122,w123,w199,w214,w235],[w6,w76,w123,w195,w199,w214,w235],[w96,w123,w133,w199,w214,w223,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l6_3 : LevelN true n107_T 6 n107_d6_3 :=
  levelStep_fast (nl := 52) (nx := n107_x5) (hintWords 512 7 [0x17c80402f97c3240,0x6400400023d1e5f,0x4f032402f97c323c,0x887840200000040,0x944a2b140827840,0x6e37230884248,0x9c4a25110944200,0x2c4e224e0844421,0x9c58bc5d9810281,0x2f844271125a7a05,0xc97a271909d7b3e,0x2506430180ca7a27,0x4fa7e22190b04432,0xc858325baf97c32,0x4f978bb5a8c92832,0x10281000010200]) n107_cfg n107_l5 n107_len5 rfl (by decide +kernel)
def n107_d6_4 : List (List Nat) := [[w34,w117,w123,w133,w152,w214,w223],[w96,w117,w123,w133,w214,w223,w235],[w12,w96,w117,w123,w133,w214,w223],[w14,w76,w96,w117,w123,w214,w223],[w76,w96,w117,w123,w214,w232,w235],[w12,w76,w96,w117,w123,w214,w232],[w34,w76,w117,w123,w152,w214,w232],[w76,w96,w117,w123,w214,w232,w238],[w4,w76,w96,w117,w123,w214,w232],[w76,w96,w117,w122,w214,w223,w235],[w17,w76,w96,w117,w122,w152,w223],[w69,w76,w96,w117,w123,w214,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l6_4 : LevelN true n107_T 6 n107_d6_4 :=
  levelStep_fast (nl := 52) (nx := n107_x5) (hintWords 512 7 [0xc0013d000c80b40,0x6e00001c0002b,0x5057a00159440022,0xaca2004c09c0142,0x4c00a15057a00,0x50c453e180004c30,0x4c220050d7a00,0x2833f]) n107_cfg n107_l5 n107_len5 rfl (by decide +kernel)
def n107_d6_5 : List (List Nat) := [[w17,w76,w96,w117,w123,w214,w235],[w17,w25,w76,w96,w123,w214,w235],[w17,w76,w96,w122,w123,w199,w235],[w17,w76,w96,w123,w195,w199,w235],[w96,w117,w123,w199,w207,w214,w235],[w96,w117,w123,w184,w207,w214,w223],[w96,w117,w123,w152,w214,w217,w223],[w96,w117,w122,w152,w207,w214,w223],[w96,w117,w123,w207,w214,w235],[w25,w96,w123,w207,w214,w235],[w96,w122,w123,w199,w207,w214,w235],[w96,w123,w195,w199,w207,w214,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l6_5 : LevelN true n107_T 6 n107_d6_5 :=
  levelStep_fast (nl := 52) (nx := n107_x5) (hintWords 512 7 [0x17a867e3f0d4565e,0x1cc01434200062b8,0xb9780405a0502d0,0x5100a00138992c00,0xd44f45158140047,0xb84e2713801aad5,0x9c4f461309e88b7,0x9c562b158ac4d45,0x2dd6eb70009c5c26,0x5157804132dd70b8]) n107_cfg n107_l5 n107_len5 rfl (by decide +kernel)
def n107_d6_6 : List (List Nat) := [[w6,w67,w96,w123,w199,w214,w235],[w96,w116,w117,w123,w152,w214,w223],[w96,w117,w118,w152,w214,w234],[w96,w117,w118,w123,w214,w235],[w6,w117,w123,w140,w152,w214,w223],[w6,w117,w123,w144,w214,w235],[w6,w96,w117,w152,w214,w219,w234],[w6,w96,w117,w123,w214,w219,w235],[w6,w67,w96,w117,w152,w214,w234],[w6,w67,w96,w117,w123,w214,w235],[w6,w96,w117,w122,w214,w235],[w6,w96,w117,w152,w209,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l6_6 : LevelN true n107_T 6 n107_d6_6 :=
  levelStep_fast (nl := 52) (nx := n107_x5) (hintWords 512 7 [0xac0032302041681,0x3259347000ac4400,0xc96490080c9,0xac0052290019240,0x148002b6c0ac8e2b,0xae902b1589c0027,0x9c4e351a89c4e27,0x984e352994c0000,0x1684cb7170ac5627,0x1684e0c13d1c4e27,0x9e9205000ac5626,0x9d24000009c6492,0x88643a190b06422,0xe472322d0c0605a,0x15b4d9190886549,0xc86227158ad754a,0x2e80ada6c8c85c5a,0xb06431138ae962b,0x9c4cd700000b432,0x154b4264d5144c27,0xb84c269f0f46030,0xc8645a13168b42c,0x984c5a158ac5626,0x14562b15d200000,0x1480001b8dc0040,0xae974a5d2e85647,0xac562b158ac4447,43]) n107_cfg n107_l5 n107_len5 rfl (by decide +kernel)
def n107_d6_7 : List (List Nat) := [[w6,w69,w96,w117,w123,w214],[w17,w123,w144,w199,w214,w235],[w96,w123,w199,w208,w214,w235],[w96,w123,w199,w208,w214,w238],[w96,w120,w123,w199,w214,w235],[w34,w117,w123,w140,w152,w214,w223],[w96,w117,w123,w140,w190,w214,w223],[w52,w96,w117,w123,w140,w214,w223],[w96,w117,w123,w140,w214,w223,w235],[w12,w96,w117,w123,w140,w214,w223],[w17,w96,w117,w123,w144,w214,w235],[w96,w117,w123,w143,w152,w214,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l6_7 : LevelN true n107_T 6 n107_d6_7 :=
  levelStep_fast (nl := 52) (nx := n107_x5) (hintWords 512 7 [0x16c4cd700000180c,0xac56b2595184c5b,0x36c44226d969642b,0x20100262d0985d3f,0x200da83400080000,0x8140a010080,0x800000000800,0x1000040000000e5,0x4020140a040800,0x1b50601060040201,0x1900a0c008040201,0x3b1d94c320accc64,0xac00001952400ed,0xe000158f1642b,0x1f8fc40a68ac6a92,0x53400050009cfc7e]) n107_cfg n107_l5 n107_len5 rfl (by decide +kernel)
def n107_d6_8 : List (List Nat) := [[w65,w117,w144,w214,w223,w235],[w117,w144,w152,w209,w214,w223],[w117,w123,w140,w144,w190,w214,w223],[w117,w123,w144,w190,w214,w223],[w52,w117,w123,w140,w144,w214,w223],[w44,w117,w123,w140,w152,w214,w223],[w10,w117,w123,w140,w152,w214,w223],[w117,w123,w140,w144,w214,w223,w235],[w12,w117,w123,w140,w144,w214,w223],[w10,w117,w123,w144,w214,w235],[w17,w117,w123,w144,w214,w235],[w117,w123,w143,w144,w152,w214,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l6_8 : LevelN true n107_T 6 n107_d6_8 :=
  levelStep_fast (nl := 52) (nx := n107_x5) (hintWords 512 7 [0xe40000180c10632,0x3b90632630e47239,0x1c106ee190c906ef,0x14009d,0x6e37000000000,0xe40000110004405,0x39000000039,0x19054ec331900000,0x13de2f178888c8c6,0x3c0c86478888c84f,0x31daeca71912422,0x32a78140005,0x1c01950a7bc84492,0x27192484e00,0xe8642c190884e92,0xc8b430181684432,0x20c64221953c7239,0x151490e47283,0x20c808336a0c180c,0xe47283419f8fc83,0x2a227000150692]) n107_cfg n107_l5 n107_len5 rfl (by decide +kernel)
def n107_d6_9 : List (List Nat) := [[w53,w96,w117,w132,w152,w214,w223],[w53,w56,w117,w132,w152,w214,w223],[w56,w65,w117,w214,w223,w235],[w56,w117,w152,w209,w214,w223],[w17,w56,w117,w123,w214,w235],[w96,w117,w184,w209,w214,w223],[w80,w96,w117,w152,w214,w219,w223],[w96,w117,w152,w209,w219,w223],[w96,w117,w214,w219,w223,w235,w240],[w67,w80,w96,w117,w152,w214,w223],[w67,w96,w117,w152,w209,w223],[w67,w96,w117,w214,w223,w235,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l6_9 : LevelN true n107_T 6 n107_d6_9 :=
  levelStep_fast (nl := 52) (nx := n107_x5) (hintWords 512 7 [0xf4004c118f4004c,0x31874f3190c8446d,0xf87c3e1f0000083,0x27506f341b19e683,0x1000000200000a9d,0,0xf800001e0004400,0x3e00000003e,0xf90683188e80000,0x20c800c06000003e,0x20cda832020cda3a,0x20c743e1f20d0683,0x8e00001100000,43,0x11c8e00000880022,0x158000000,0xd9200dea400,0x1f800000029400,0x2b158000000,0xacbd53000004600,0x1006f0015d51fe2b,0x562b003f1b355,0x52c0000000000000,0,0x3fc562b2f0000000,0xed5c5756]) n107_cfg n107_l5 n107_len5 rfl (by decide +kernel)
def n107_d6_10 : List (List Nat) := [[w96,w117,w152,w209,w214,w232],[w69,w96,w123,w214,w232],[w96,w117,w123,w208,w214,w235],[w77,w96,w117,w123,w152,w214,w232],[w95,w96,w117,w123,w214,w238],[w96,w117,w123,w167,w214,w232],[w96,w117,w123,w208,w214,w238],[w96,w117,w123,w214,w221,w232],[w96,w117,w214,w223,w239],[w15,w96,w117,w214,w223],[w17,w96,w117,w122,w214,w235],[w39,w96,w117,w214,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l6_10 : LevelN true n107_T 6 n107_d6_10 :=
  levelStep_fast (nl := 52) (nx := n107_x5) (hintWords 512 7 [0x5600001400000,0,0xac56000011c002b,0x158000000,0xac0040592c88000,0x20d06b259001c62b,0x38c0000158ac00b2,0x20d064019801c626,0xcc0000158ac0141,0xac00001338c00e3,0x562b000005600,0x6200000980000,0,0x2b418000000,0x260002600000002b,0x15802b000,0x26005600000,0x158ac0051,0x158980026,0x4c0000050,0x26000004c0000000,0x980000000000000,0xf00000,0x130000000,0x98002b000005683,0x8e00001440000,0x38c0000000000000,81,0x8844001e0884422,0xac562b110004422,0x3fc002b158ac5600,0x2b00001fe00,0x1b85600158ac003c,0xac002b158ac7800,0xac562b158ac562b,0xac562b158ac562b,0xac002b158745600,0x562b158ac562b,0x8878000e8743a22,0x2b15800450b,0x56000042c010b,0x98002b158003a00,0x2b15a0d063d,0x2c4fc7e41a0d629a,0x20d0683711cdc543,0x1b4562b159b56284,0x886e371b8dd6226,0xdc4437110883237,0xac442b1b8886e22,0xdc3221108dc4237,0x844237108dc3221,0x43a1d0e870dc4237,0x11c4e472391c8e47,0x11c8e47]) n107_cfg n107_l5 n107_len5 rfl (by decide +kernel)
def n107_d6_11 : List (List Nat) := [[w8,w96,w117,w152,w214],[w96,w117,w201,w214,w223,w235],[w65,w69,w96,w117,w214,w223],[w96,w117,w168,w214,w223],[w96,w117,w209,w214,w222,w223],[w96,w117,w214,w222,w223],[w17,w69,w96,w117,w123,w214],[w70,w96,w117,w214,w223,w235],[w96,w117,w213,w214,w223,w235],[w96,w117,w213,w223,w235],[w96,w117,w211,w214,w223,w235],[w96,w117,w120,w123,w214,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l6_11 : LevelN true n107_T 6 n107_d6_11 :=
  levelStep_fast (nl := 52) (nx := n107_x5) (hintWords 512 7 [0x9c562b108dc6e21,0xac562b1b8ac562b,0x84562b158ac6e2b,0xdc6e370c8844237,0xdc42370c8846e37,0xac6e2b110ac6e21,0xdc56376cb65b2d9,0x98bc301820d062b,0x80bc83399cc6432,0xac562b15800e683,0x88566d4e9d8e673,0xac56000020c4022,0x20d3a9d87c3c4020,0x43c4d0f4189a1e83,0x8442370020e1f0f,0x846e371b8dc6e3c,0x846e21000dc4237,0xdc0022110dc6e21,0x155005480110,0xdc4437138000047,0x5637158ac6e22,0xac5600,0x47000007864,0,0x2b000ac0000,0x1591c0000,0x7822111900000,0x88c82232088c822,0x442b158880064,0x8844007f801fe00,0x8e00004404400,0xac5622110887800,0xac0000158ac002b,0x98180c000ac562b,0x2b15a0d06db,0x990683368ac562b,0xc06083419b5066d,0xac565eacd58562b,0x880000159b8562b,0xac562b110ac443c,0xac562b15978562b,0xac56ff158acbc6e,0x886422180c07822,0x55aa82b110ac4432,0xacbc2babc52a714,0xac562b2f0ac570d,0x179fe00158ac562b,0xac562b158acbc2b,0x43056ff158ac562b,0xf0442219088562b,0x885632110c84432,0xac442b158ac562b,0x56e295a8a0ac562b,0xacbc2b158ac562b,0x178570d158ac562b,0xac562b158ac562b,0x88562b15c30562b,0x1b4e62b110c0606d,0x1b40000368acda2b,0x1b4562b158ac562b,0xac562b158ac562b,0x1b44c3118a0d062b,0x20d068336a0c562b,0x3018002f0acda83,0x158ad0683]) n107_cfg n107_l5 n107_len5 rfl (by decide +kernel)
def n107_d6 : List (List Nat) := (((n107_d6_0 ++ (n107_d6_1 ++ n107_d6_2)) ++ (n107_d6_3 ++ (n107_d6_4 ++ n107_d6_5))) ++ ((n107_d6_6 ++ (n107_d6_7 ++ n107_d6_8)) ++ (n107_d6_9 ++ (n107_d6_10 ++ n107_d6_11))))
theorem n107_l6 : LevelN true n107_T 6 n107_d6 := (LevelN_append (LevelN_append (LevelN_append n107_l6_0 (LevelN_append n107_l6_1 n107_l6_2)) (LevelN_append n107_l6_3 (LevelN_append n107_l6_4 n107_l6_5))) (LevelN_append (LevelN_append n107_l6_6 (LevelN_append n107_l6_7 n107_l6_8)) (LevelN_append n107_l6_9 (LevelN_append n107_l6_10 n107_l6_11))))
def n107_x6 := toC16 n107_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_len6 : 144 = n107_d6.length := by decide +kernel
def n107_d7_0 : List (List Nat) := [[w96,w117,w145,w152,w199,w214,w223],[w96,w117,w148,w199,w214,w223,w235],[w117,w144,w148,w152,w214,w223],[w56,w117,w148,w152,w214,w223],[w58,w96,w117,w152,w214,w223],[w96,w117,w148,w184,w214,w223],[w96,w117,w148,w152,w214,w219,w223],[w67,w96,w117,w148,w152,w214,w223],[w96,w117,w148,w152,w214,w232],[w68,w96,w117,w148,w152,w214],[w96,w117,w145,w152,w214,w223],[w11,w96,w117,w152,w214,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l7_0 : LevelN true n107_T 7 n107_d7_0 :=
  levelStep_fast (nl := 144) (nx := n107_x6) (hintWords 512 7 [0x184206000844a06,0x944a25128844221,0x4a04a25128940a05,0x180c250a8885022,0xac4221128180c06,0x565222030884a2b,0x940c27030b40c25,0x362f110884406,0xb04422110c04400,0xc86422188884430,0x886022198884e26,0x884529180a05822,0xcc562b170ac442b,0xb04e2c138b0662c,0xd04c27110884422,0x842221108d84222,0xe06e22110886f2a,0x444e231288c4a23,0xdc42211b89c4e23,0xdc4237108dc6e37,0x846e371b8846e21,0x846f2b108dc4437,0x9c42211b8844237,0x886e221b8886e37,0x9c4e271109c6e22,0x643219108844227,0x944a1c120884424,0x7046271d0e84e35,0xec482208888461c,0x4474231288c4a23,0x886c21110bc4e23,0x844a21960d8423c,0x8480271b0844e36,0xbc4427110904424,0x9c7425138887624,0x84322110884381c,0x884424108844223,0x94461c0e08c4422,0xac4c2b1189e5a23,0x725411108844623,0x84442111084421c,0x9c422710894421c,0x544822088884621,0x444c231288c4a23,0x884822120444e23,0x9c4415124b84427,0x8844441109c4c25,0x1104422111108811,0x888822220888822,0x884411111104444,0x8c4a231288c4426,0x11044112288c2226,0x1125e22220884422,0x884444110888822,0x884422110888847,0x948a22130884422,0x703248128948a26,0x944a49128dc5a37,0x9494252508c9423,0xb6602d249189225,0xdc5a37988b4922d,0xdc443799124422d,0xb44e231191a6622,0x1284a371b8704e26,0xdc4a370e0704a4a,0x8c6e22110dc4a21,0x944a27130944e23,0x8c4a2526894324c,0x1389a25128b4462d,0x4d49a2512cd04a4d,0x4480112808c9d36,0x144a0510c864a050,0x1404c50129408050,0x14446260888ca026,0x8c4a2313090a211,0x11ca0511389c4e25,0x94a137131408e51,0xac4c2b280984c50,0x1444851121444850,0x984a26288984826,0x9c4e27291484e25,0x9c4e52139484e26,0x9c4e272989ca627,0x9c4e521189c4e27,0x148a62713948a42f,0x8ca4272909ca453,0x90a6112988c4e11,0x148a625118944654,0x14a7027290f0a627,0x14c48531209ca427,0xf4432c2acac4225,0x844421108b44221,0x845a21108f44222,0x4e44a21138844e21,0x4bc44250e4e85b31,0x12a604a128544c22,0x9c4b371309e6825,0x8a78229d8884d38,0x9c4221108544c22,0x884c27158985626,0x544d3d1109c442d,0x845627130b44e22,0x9c562b158844221,0xac562b158ac562b,0xac562b158ac562b,0x9c4227108844227,0x845621158848027,0x84422b1089c4227,0xac8e2b15884422b,0xae6a5999164562b,0xac5627158ac562b,0x4f8562b158ac562b,0xac4e2b158ac562b,0xac562b]) n107_cfg n107_l6 n107_len6 rfl (by decide +kernel)
def n107_d7_1 : List (List Nat) := [[w96,w117,w148,w214,w223,w235],[w96,w123,w139,w214,w223,w235],[w96,w123,w145,w193,w199,w214,w223],[w96,w123,w193,w199,w214,w223],[w96,w123,w145,w199,w214,w223,w235],[w11,w96,w123,w199,w214,w235],[w96,w117,w162,w214,w223],[w96,w123,w199,w214,w223,w236],[w13,w96,w123,w199,w214,w223],[w96,w109,w117,w152,w214,w223],[w96,w109,w123,w199,w214,w223,w235],[w96,w117,w152,w214,w223,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l7_1 : LevelN true n107_T 7 n107_d7_1 :=
  levelStep_fast (nl := 144) (nx := n107_x6) (hintWords 512 7 [0xc0862f110888622,0x886022180884422,0xc04430110886022,0x4cc6622970886022,0x9c4e261389e6c33,0x4fc4422110884427,0x884430110c27a22,0x4f85622110ac6022,0xc05622158c04430,0x884e261389c4e27,0x4427110884422,0x201060000006460,0xc00830020001f,0x180100004020c008,0x80000010000c008,0x32000c80000,0x6400190000000,0xb0002c,0x2c1600040001000,0x201008040004c0b,0x18c1063040201608,0x80c86532080c663,0x98c864100827728,0x18ccc2a151980808,0x981067341a0ce63,0x20c60831990c664,0x18c10630418c1063,0x20c60831820c608,0x4f05020101901064,0x1904020320805464,0x20c868321a0c865,0x18c1008040201008,0xa01004040101008,0xa8d02a340a8ca2a,0x4c008341a0d068,0xc8000804180c000,0x80413d948806401,0x180002c160006432,0x104c04058041660,0x100804040200204,0x2010260584c1140,0x10c06002010100b,0x100804020100808,0x100804020100804,0x10080430010080b,0x20c008300c8c032,0x1800860041801060,0xca7c2e10080c004,0x806420100c8402c,0xb05c04020100832,0x10080402010582e,0xf022210c8100804,0xf04222108884211,0x848e21138843221,0x641c1d110384419,0x11c2247138643219,0x11c4419110742227,0x11c4e22a111e8222,0x32300004e47,0x1801060040001060,0x100004021801000,0x5045020001800860,0xc80020000800000,0x6400,0xb0002c000100004,0x800000000000,0x8040202c0004,0x100804020100804,0x80802010100402,0x404010000404,0x100804020080802,0xd00400011c00400,0x80002058081602,0x2842e130000404,0xe000130004c00,0xd00000000000070,0x6800,0x12042210c8000804,0x643219109304221,0x843221110844421,0x9c422710884e421,0x1303219050649821,0x843222110884419,0xac322b0c89c4221,0x6432220c8889827,0x643227261c8e44c,0x88e4220c8644e4c,0x9c45443a50c4427,0x18002600409c3272,0xc8020004020c060,0x160b00000,0x10086d0202c020b,0x1b4da08020101001,0x1b41600001b4db43,0x1004e2710800100b,0x844e21158845600,0xac4221138004227,0xac422100084002b,0xac0047158004200,0x9c001900064002b,0x4e00158005600,0xac5627000005600,0xac562b15800562b,0xac0146158ac5745,0xac5741158ac5600,0xac562b138005600,0xac56270009c002b,0x2110800002b]) n107_cfg n107_l6 n107_len6 rfl (by decide +kernel)
def n107_d7_2 : List (List Nat) := [[w96,w123,w199,w214,w228,w235],[w96,w117,w152,w214,w228],[w96,w123,w199,w214,w228,w236],[w71,w96,w117,w214,w223,w235],[w17,w71,w96,w117,w152,w214,w223],[w17,w71,w96,w123,w199,w214,w235],[w72,w96,w123,w152,w199,w214,w223],[w96,w101,w123,w199,w214,w223,w235],[w96,w123,w199,w214,w229,w235],[w17,w75,w96,w123,w199,w214,w235],[w96,w123,w142,w152,w199,w214,w223],[w94,w123,w144,w152,w199,w214,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l7_2 : LevelN true n107_T 7 n107_d7_2 :=
  levelStep_fast (nl := 144) (nx := n107_x6) (hintWords 512 7 [0x20c000000c8c000,0x200060041801000,0x10c004000100860,0x145170980060,0xc80032000980026,0x800000000000,0x2c000b00004,0x800020000000,0x10080002010080b,0x804020000804,0x10022210c8100804,0x1004222108ac4211,0x845621138843221,0x64222b11044442b,0xacf42b138643219,0xac442b110acdc27,0xac4e2ba40ae8e2b,0x32300004e2b,0x1801060040001060,0x100004021801000,0x51c5c26001800860,0xc80026000980000,0x6400,0xb0002c000100004,0x800000000000,0x8040202c0004,0x100804020100804,0x1c00000884430,0x880022110000022,0x28a2b110000143,0xac442200088002b,0x10c0022110ac0141,0x886022000bc4422,0x4422180880030,0xda00180886022,0x9c000019800006d,0x6622000884400,0x884400a489c4e27,0xdc5622138884422,0x9c6e2b138ac4e21,0x32190009c6e37,0x1c800001b8884437,0x11c4e0a0c89c4e27,0xac4e191389c8e47,0x9c4e191389c562b,0x5244e7e138643219,0x10002739000fc27,0x40880025290001,0x2010002000010080,0x20d0073401b50080,0x110080368040280,0x2010013402000804,0x1b4db49369b50880,0x6020100d0080,0x810010100c0801,0x80601008180200,0x40201018040401,0x64320b00a141607,0x4020100d280280,0x20c06030004c008,0x40000190c80008,0x2c020b00000002c,0x101001020110604,0x2c000036a0c1004,0x6460000201683,0x20c00800020c000,0x804300200060,0x4c0030010c004,0xc80032000004c00,0x800000000000,0x2c000b00004,0x800020000000,0x10080002010080b,0x100004020000804,0x2000831400040804,0x80000402000204,0x1b50084402010080,0x201060100a010680,0x1cd0080402000804,0x17c040340200da83,0x17c388a012240607,0x14001c17a25121c,0x100be5f0c97c0600,0x22810080452c0419,0x700c050017c0802,0x404030181c0003,0x17cbe8a178040804,0x17c000502800be1c,0x701008040200407,0x80006030001802,0x140a000582c0002,0x1c06030381c1007,0x2c108c]) n107_cfg n107_l6 n107_len6 rfl (by decide +kernel)
def n107_d7_3 : List (List Nat) := [[w96,w117,w123,w142,w152,w214,w223],[w94,w117,w123,w144,w152,w214,w223],[w94,w96,w117,w123,w184,w214,w223],[w94,w96,w117,w123,w152,w214,w232],[w94,w96,w117,w122,w152,w214,w223],[w65,w94,w96,w117,w152,w214,w223],[w94,w123,w146,w152,w199,w214,w223],[w94,w96,w121,w123,w152,w214,w223],[w50,w96,w117,w123,w214,w223],[w96,w117,w123,w214,w216,w223,w235],[w18,w96,w117,w123,w152,w214],[w25,w50,w96,w123,w214,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l7_3 : LevelN true n107_T 7 n107_d7_3 :=
  levelStep_fast (nl := 144) (nx := n107_x6) (hintWords 512 7 [0x646a352f870be5f,0x11c0a0297c428d,0x17c6a2f472386a35,0x17cbe5f2f870be19,0x14005f2fd30805f,0xf00a060c8000a35,0x53456192017cbe19,0x14182b1a8884022,0x562b00084000a,0x5f2f8006a2f,0x640019028140a05,0x8922221a8300a5f,0x2480021108301835,0x17c0a5f028180092,0x880a211097cbe5f,0x1526050c8140a5f,0x2552a3517a500a0a,0x25878000017cbe00,0xf01819000652c20,0x258180c1e0884022,0x17cbe002391c0096,0x2552a9649a4c4422,0x240be192f8f07896,0xf0be5f11088be5f,0x10000974b8f07819,0x18002f97e985f,0x6400194c0993040,0xac80474c91c802b,0x562b00261300c,0x26080400c900be5f,0x64be944a2612e97,0x17c323c1e17cbe5f,0x28144020064805f,0x647a000017cbe00,0xf53421000840a0d,0x15209a480813620,0x17cbe00130980005,0x24120210cd383221,0x2347a3f028281405,0x17cbe5f4697cbe06,0x140a19110f04419,0x640a05480fc3240,0x840a05108840a19,0x14440a028144219,0x8c0a0a028651a05,0x80409e4e88cbe5f,0x1780a05132752020,0x24c0a5f029784c26,0x17d2805028280a05,0x904f97cbe5f,0x80c06548200e71,0x169c06028000002,0x2300e03018200e05,0x17cbe00028281608,0x640a05028140000,0x804020558303200,0x980005028301890,0x280a05498140026,0x241580502a500a05,0x17c4022028844205,0x140a22028804022,0x891a22050880a05,0x840a47100884c47,0x8442051097c0a05,0x14428d028844205,0x144205108140a21,0x9d1a0a052340a06,0x2340a5f1391cbe47,0x140a05028140a05,0x288e47138148e05,0xc96232180c10632,0xc85832190c86432,0x884e83418006400,0xc86632000c96283,0xc84e32100c86400,0x64b1138c96222,0xc80026158c8565e,0xc8402b190ad6422,0xac0a21108ac4470,0xac56272f8acbe27,0xac4c2b028ac5605,0x9c560a158ac4c2b,0x14425f028144205,0x845621108144221,0x840a21468144205,0x17c442b028180a05,0x234140a4697c5622,0x145622028140a2b,0x885605028140a8d,0x156a06032d4442b,0x180a060281568b4,0x180c06030180c06,0x140a0502ad16805,0x2d96a0a5a8296a05,0x1568055b0816a26,0x1568055a0280ab4,0x140a055a0156805,0x2d81405028140a05,0x14b6]) n107_cfg n107_l6 n107_len6 rfl (by decide +kernel)
def n107_d7_4 : List (List Nat) := [[w25,w96,w123,w214,w216,w223,w235],[w18,w25,w96,w123,w152,w214],[w3,w96,w123,w199,w214,w223],[w18,w96,w123,w199,w214,w235],[w3,w18,w96,w123,w199,w214],[w96,w123,w199,w214,w230,w235],[w6,w76,w117,w123,w152,w199,w214,w223],[w6,w76,w117,w123,w152,w214,w223],[w6,w25,w76,w123,w152,w214,w223],[w6,w76,w122,w123,w152,w199,w214,w223],[w6,w76,w123,w199,w214,w235],[w6,w76,w123,w152,w195,w199,w214,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l7_4 : LevelN true n107_T 7 n107_d7_4 :=
  levelStep_fast (nl := 144) (nx := n107_x6) (hintWords 512 7 [0xc8580019000642c,0xc86432190c86473,0x1cc6473190006400,0x2e064b82f0006473,0xc970b95a8c80026,0x1970b5380c840b8,0x2e00ab45a2e00cb8,0x2e170265c0157005,0x1414b8052e17026,0x2e00a060281568b4,0x180c06032e16ab5,0x1568b85a0156805,0x1568055a0280ab4,0x140a055c0140ab8,0x18008b55c2d57005,0x100804020100860,0x100201020100804,0x1806460190100804,0x4d40830020c008,0x10c00800820c001,0x805832100800204,0x10023200804d432,0x45801009cc0204,0x4020b008040804,0x4c001020100204,0x40801020040808,0x40201020040204,0x10080102010080b,0x20c032300c80801,0x4026a041801060,0x20cc004300101060,0x4d432130b06426,0x1cc0804020106401,0x100804020b00201,0x100804008100204,0x10080402180c004,0x40804020100804,0x4c001020100801,0x40801020040808,0x40201020040204,0x180106019180640b,0x180020135020c008,0xc84c2c190990608,0x4027319004026a,0x181026040981022c,0x205028140a04c081,0x1810281022050208,0x98583213098c081,0x204083240a044c32,0xb80804020100881,0x110281020b10281,0x2041681020100804,0x2040881022040881,0x2c0881302040804,0x2d76bb0401c0603,0x2f44e0513d3c0a06,0x84140a110884e05,0x2500a2110816a021,0x5440a06000840021,0x16a4220289d7abd,0x9c44055f0157c05,0x156ebd138884f53,0x1968b4050296ab5,0x16894028180c05,0x5516eb50281400b4,0x20060b5eadd6ab7,0x2057b55a902d76bb,0x204168119204100b,0x20502814082d022c,0x18102605da04c081,0x21028130204c081,0x21026040820c031,0x5546554160caa74f,0xc976bb040c90281,0x2ed7608162050356,0xc14815da041008,0x17f56]) n107_cfg n107_l6 n107_len6 rfl (by decide +kernel)
def n107_d7_5 : List (List Nat) := [[w6,w17,w76,w123,w152,w199,w214],[w96,w123,w133,w152,w199,w214,w223],[w76,w96,w123,w152,w199,w214,w232],[w76,w96,w117,w123,w199,w214,w223,w235],[w96,w117,w123,w133,w152,w214,w223],[w56,w76,w117,w123,w152,w214,w223],[w76,w96,w117,w123,w184,w214,w223],[w76,w96,w117,w123,w152,w214,w223,w232],[w76,w96,w117,w123,w152,w214,w232],[w68,w76,w96,w117,w123,w152,w214],[w76,w96,w117,w122,w152,w214,w223],[w9,w76,w96,w117,w152,w214,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l7_5 : LevelN true n107_T 7 n107_d7_5 :=
  levelStep_fast (nl := 144) (nx := n107_x6) (hintWords 512 7 [0xc06020181c0203,0x806030180c06bb,0x2ed76bb028080203,0x2f57abd0180c06bb,0x806030180d7e03,0xc0a020600c0603,0x6050180c0603,0x1406020180c0c03,0x810030100c0605,0xc0403018140003,0x1006010180c0603,0x261300301b02ae03,0x260d004002613000,0x17d30004c3040004,0x2618498000100800,0x26130bb5db0d3098,0x182ae0060a603c1e,0x6428000880000,0x2c3d4f0d9800026,0x17c0a05108b17808,0x140a21000844221,0x3140b5802884185f,0x17c42210281aa005,0x64005f2f97cbe5f,0x144221108000a19,0x88561902814be22,0xbe000517c5622,0x14bf5aac800562b,0x2844220c8844221,0xa5f002f57a0a,0xd80a21028640021,0x17c0a0c02b180a00,0x17c0a06000147400,0x14be220297cbe5f,0x12c961a8bc3205,0x2584400220012c5f,0x2584496000892c44,0x12c470017d2c22,0x258449622110be96,0x25991514b2552c96,0x17c44962f97c44c4,0x56c4422110652c96,0x2b158004e00,0x2f442bd4c000422b,0x576b806028653027,0x260be004c2612022,0x260a0980c800a000,0x2605698238ac0026,0x17d3000158ac005f,0x2613098af260a050,0x17cbe9860af53097,0x261305f28a604ec9,0x324002700582bec1,0x9c4ec94c09c4ec9,0x17c00c96489c4e27,0x14992270014800c9,0x3192ca648004ec9,0x324a4522fb24bec9,0x32598cb64b25922f,0x15925f29b24be5f,0x6e000297c0005,0x140021028dc3221,0x98008d02a680a20,0x840a372f8140005,0x140a05480146e19,0x17cbe06035480a0a,0x8844192f97cbe8d,0x2403240028143222,0xdc016246a42c28d,0xdc423702800bc21,0x643222110180c37,0x143200028140a05,0x640a2b0291c5600,0x143205000ac5600,0x2f97cce028140acd,0x4e27138643219]) n107_cfg n107_l6 n107_len6 rfl (by decide +kernel)
def n107_d7_6 : List (List Nat) := [[w76,w96,w117,w123,w214,w223,w235],[w17,w76,w96,w117,w123,w152,w214,w223],[w25,w76,w96,w123,w214,w223,w235],[w17,w25,w76,w96,w123,w152,w214,w223],[w76,w96,w122,w123,w199,w214,w223,w235],[w17,w76,w96,w122,w123,w152,w199,w223],[w76,w96,w123,w195,w199,w214,w223,w235],[w17,w76,w96,w123,w199,w214,w235],[w17,w76,w96,w123,w152,w195,w199,w223],[w67,w96,w123,w152,w199,w214,w223,w231],[w96,w117,w123,w184,w214,w223,w231],[w96,w117,w123,w152,w214,w219,w223,w231]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l7_6 : LevelN true n107_T 7 n107_d7_6 :=
  levelStep_fast (nl := 144) (nx := n107_x6) (hintWords 512 7 [0xc00032ac8006432,0x4432180c84400,0xac4c2b190007832,0x88562b191780032,0xc86432180c05e32,0xcaa627190c864b1,0x58c4427ae0c85822,0x9c4432138c86561,0x565e10888e164,0xac4e27028646a21,0x5800b25897a5e,0xc80032190c85832,0x2e06400188c80032,0x2e0645e000c97026,0xc8e632190c96ab8,0x2dd6a32aa2dc6432,0x1705e5a2d4e165,0x2cabd2f2e038b4,0x4c0010000c020,0x59ac2bc045543660,0x2cd625e9780a00,0x5c0039800c073,0x2040204b3d58e660,0x50201022040813,0x20004d0058410201,0x200da80422000201,0x11006a4020d0073,0x2ec028000a010004,0x1aace6ab3596c8bb,0x59d7e0a030010080,0x17c04020d814041c,0x2592c3c221107896,0x2599000000012c00,0x12c001e11c562b,0xac5696690892c3c,0x888800111112c00,0x892c96110ac5696,0xf12c474aa592c3c,0xf0324902819a421,0x284221]) n107_cfg n107_l6 n107_len6 rfl (by decide +kernel)
def n107_d7_7 : List (List Nat) := [[w67,w96,w117,w123,w152,w214,w223,w231],[w96,w117,w122,w152,w214,w223,w231],[w96,w117,w123,w152,w199,w207,w214,w223],[w96,w117,w123,w152,w207,w214,w223],[w25,w96,w123,w152,w207,w214,w223],[w96,w122,w123,w152,w199,w207,w214,w223],[w96,w123,w199,w207,w214,w235],[w96,w123,w152,w195,w199,w207,w214,w223],[w6,w67,w96,w123,w152,w199,w214,w223],[w6,w96,w117,w123,w199,w214,w235],[w96,w117,w118,w123,w152,w214,w223],[w6,w117,w123,w144,w152,w214,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l7_7 : LevelN true n107_T 7 n107_d7_7 :=
  levelStep_fast (nl := 144) (nx := n107_x6) (hintWords 512 7 [0x84423c02818423c,0xdcb0050c935a45f,0xa00028147e37,0x3484cd2030180000,0x1600005001604cd2,0x140a261108844d2,0x423702800562b,0x153426130fc4237,0x981405028fc4005,0xc00043400c1605,0x14002e058101603,0xd44e06000180168,0x9c4227108004e27,0x5a80026b4adc5c27,0x8e47138984e00,0x144e05000144e27,0xac442b158ac4d6b,0xac4e27b609c4c22,0xac5600108ac002b,0x4600118004e2e,0x1400b75bad16eb4,0x996ab85aae00a00,0x170b85badedab7,0x10d0b85c00168b8,0x5ac16040280c0600,0x34102d040db80603,0x204168168205a081,0x205020b40a041681,0x5a1a08102205020b,0x2041626b68b84d6c,0x984c8140db81681,0x2d0281058980804,0x10082e17205036f,0x204160b02011022e,0x20408815e03d0204,0xc06060180c016f,0x140e030580c1603,0x2d0200005c0080b,0x9c16041320416d7,0x5a04c271589c5627,0x204105a30204180c,0xc86222111806231,0xb04c26a78c4642e,0x5c102812d0c8642c,0x98b404020104c26,0xc85c2c130b06413,0x1685c5a158ac4c5a,0x9c4e26158ac4c2e,0x144e21138d46a27,0x9c6a27138000000,0xb8562b003259200,0xac4c2b13098b2b7,0x9c56050289c0027,0x5c45622110ac0c00,0xac42c90009c140a,0x98b247238300027,0x9c4cc915dc856c9,0x9c00261389c4f73,0x140a05028000092,0x8818000009c0027,0x844e8e13a484e22,0x248b2051d0140c21,0x1644405108844e92,0x5d00a39028e40a05,0x9c4400108840005,0x92138884f75]) n107_cfg n107_l6 n107_len6 rfl (by decide +kernel)
def n107_d7_8 : List (List Nat) := [[w6,w96,w117,w123,w184,w214,w223],[w6,w96,w117,w123,w152,w214,w219,w223],[w6,w67,w96,w117,w123,w152,w214,w223],[w6,w96,w117,w122,w152,w214,w223],[w6,w96,w117,w152,w214,w234],[w6,w96,w117,w123,w214,w235],[w6,w25,w96,w123,w214,w235],[w6,w96,w122,w123,w199,w214,w235],[w6,w21,w96,w123,w199,w214,w235],[w6,w96,w123,w152,w199,w209,w214],[w6,w96,w123,w195,w199,w214,w235],[w6,w22,w96,w123,w199,w214,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l7_8 : LevelN true n107_T 7 n107_d7_8 :=
  levelStep_fast (nl := 144) (nx := n107_x6) (hintWords 512 7 [0x472c8000000,0x6400474b0812c47,0x11d2a47238884447,0x88443c2ca592d69,0xb800964b002a23c,0x88443c238ac56b6,0x258564715a584c59,0x11c7822158985622,0x704e2b050ac3249,0x9eef76028b8b205,0x649a271589c562b,0x1645627028180a1c,0x98b20000002f378,0x9c4c272c89c0000,0x993420102684e00,0x154b20502dac140a,0x140a00a90f44221,0x164b2262c8185c00,0x98444711164b026,0xfc562b158980a05,0x987e26135e84c26,0xaee42b15814562b,0xac562b158ac562b,0x84562b158ac562b,0x140a11158ac562b,0xac562b029000a05,0x140a05029000a2b,0x84562b108ac562b,0xac562b238ac562b,0xad742bbc166ec59,0xac562b158ac562b,0xac577b158ac562b,0x9c565e2f09c562b,0x9c642b138985773,0xac4e261589c4e2b,0xac562b060aed827,0xc86a31ba8c86226,0xc44432190886432,0x984553190c46435,0x985c26130c8562b,0x985626bc96aee5a,0x98657a135f04c2b,0xac562b15b704c32,0x2dd7026158ac4c32,0xc9705e2f2dc58b8,0x2dd70b7132e16eb8,0x9970b85c099716d,0x985c26160c8642c,0x2e1702c170b05c2c,0xc46232190c864dd,0x2e04cb5aa0c86232,0xc84c321309864b8,0x2e17026192e170dc,0x2d020b408000026,0x204c0811309adc26,0x205022613554c260,0x9864322d0b0585a,0x4c4c5a020100826,0x2046426135e8b426,0x2050281130986481,0x205028102205020b,0x2050281132050281,0x99023140a050208,0x20502812d2045881,0x990281408990204,0x99023240a044c26,0x80004020000081,0x5ec5c05028780002,0x100a05028140a05,0x100804020101068,0x2d020b408000004,0x204c08106032de2e,0xc8b42e175586260,0xb1028117168645a,0x204582e020105c2c,0x204168140a045881,0x205028140a040881,0x204108140a041881,0x1690232408c50281,0x204088140a045c81,0xb8b42e40a05022e,0x408b10281]) n107_cfg n107_l6 n107_len6 rfl (by decide +kernel)
def n107_d7_9 : List (List Nat) := [[w96,w123,w140,w152,w199,w214,w223],[w123,w140,w144,w152,w199,w214,w223],[w123,w144,w199,w214,w223,w235],[w17,w123,w144,w152,w199,w214,w223],[w96,w123,w199,w214,w223,w238],[w14,w96,w123,w199,w214,w223],[w67,w96,w123,w199,w214,w223,w235],[w96,w123,w199,w214,w232,w235],[w96,w123,w152,w199,w208,w214,w223],[w96,w123,w199,w214,w232,w238],[w96,w123,w152,w199,w208,w214,w232],[w65,w96,w117,w199,w214,w223,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l7_9 : LevelN true n107_T 7 n107_d7_9 :=
  levelStep_fast (nl := 144) (nx := n107_x6) (hintWords 512 7 [0x912030381c0403,0x1c0489038081007,0x140a0300014000b,0x9bc08040201002,0x80400018180004,0x1608008100801,0x1d1205028140005,0x9bc08040201002,0x8040003018000c,0x1c10070002c1600,0x2c0e024481c0407,0x6400300001608,0xc800000f8000033,0x6400,0x20c008000c80032,0xc008300200008,0x180100004020c008,0x580016000c008,0x200008000000000,0x20017d0582c1600,0x100b040201008,0x2c0402058000a05,0x180c00010201002,0x64be89448000000,0x5f416800582c160b,0x8944801000b,0x1008000001008,0x101000040201008,0x100804020000804,0x20000004000,0x800020,0x5000020000800,0x100000000000028,0x103600020100004,0x100804020000804,0x100804020100804,0x4020000804,0x100804020000804,0x4008000100804,0x37c101b000301000,0x300000020100008,0x4000000980000,0x300000000000020,0x1800,0x20cc060188000804,0x5c400000c80200,0x20c000010001062c,0x40804418101601,0x20ee0e1418100813,0x2c400b100000006d,0x38dc600060310683,0x20c3c00723900000,0x100804188003c83,0x980004020100800,0x1c600000980000,0x1000000000000e3,0x1c800720000800,0x100004000000004,0x12fc00020100004,0x100804020000804,0x100800020100800,0x100002018080604,0x80200000000000,0x800010200004,0x5f80004,0x1020000200,0x4018000004,0x390000071b8c0000,0x3c834187800e4,0x10080002010081b,0x980000130000804,0xe30038c0000,0x800020000000,0x40039000e4,0x100004020000800,0x804025fc0004,0x100804020100804,0x800003693000,0x100000000000000,0x10000400010d000,0x2fe00,0x4000000000,0x1cc4422000000004,0xb06428160806473,0xac562b158000020,0x17864e01920d0683,0x1790601008c86426,0x17906b158a0d0620,0x80402010178bc5e,0x4ea75065e]) n107_cfg n107_l6 n107_len6 rfl (by decide +kernel)
def n107_d7_10 : List (List Nat) := [[w96,w117,w152,w199,w209,w214,w223],[w17,w96,w117,w123,w199,w214,w235],[w96,w120,w123,w152,w199,w214,w223],[w56,w123,w144,w152,w214,w223],[w96,w117,w123,w140,w152,w214,w223],[w96,w117,w123,w144,w214,w223,w235],[w17,w96,w117,w123,w144,w152,w214,w223],[w65,w117,w144,w152,w214,w223],[w117,w144,w152,w214,w223,w234],[w117,w123,w140,w144,w152,w214,w223],[w10,w117,w123,w144,w152,w214,w223],[w117,w123,w144,w214,w223,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l7_10 : LevelN true n107_T 7 n107_d7_10 :=
  levelStep_fast (nl := 144) (nx := n107_x6) (hintWords 512 7 [0x84002e028000000,0xb80000,0,0x5000110005647,0xac5600,0x39c0006000000000,0x1cc00,0xc44c0000000002b,0x110604c020c0204,0x20c5626158ac5601,0x20d0083060300000,0x1b44c800f20c377d,0x210e673418b85c83,0x20d0683008050684,0x2102626418100804,0x20d0684171ccda73,0x20d06b158a0c562b,0x8068313098562b,0x180001130040403,0x200202008100201,0x100201028000202,0x402010180c0201,0x64be0b008040203,0x6000226008040201,0x40201008040201,0x140a21108140a01,0x300a0c0287c0a35,0xd4be5f0e0304422,0x840a05138707827,0x140a05108144221,0x142205028880a05,0x140a05028140a05,0x144205108140a40,0x840a21028840a21,0xbc442711030440c,0x9c805f138886a0c,0x14420510884be05,0x870205002380a05,0x140d74028851c05,0x17cbe5f2f800be00,0x140a050017cbe5f,0x17c4405028283200,0x804582158640a05,0x4221060af0622,0x6585c2000562b,0xc86000000bc5e32,0x22000c06422,0x3a400321920c642f,0xc84400ba89c6432,0xcc643c190b06422,0x886032000cc4427,0xc86433190886000,0xc96232c20886427,0x985632159780032,0x6184e32158ac4400,0x646a2110a484470,0x9c8187108845605,0xacbc0a13a49d227,0x840a052f8140b86,0x144405028144205,0x140a5f028140a05,0x14be05028140a19,0x8cbe9d1197d3a23,0x8cbe5f1197c468e,0x140a0502814beee,0x140a05028140a05,0x621de9d77a751c9d,0x238be8e773bc709d,0x22f0000146c05,0x1cc00730007039,0x3600011000002200,0x140a39028147205,0x147239028000a05,0x840039108e40000,0x3a47200780e5e039,0xe40a39000007039,0x391c8004400,0x640000028e47389,0x17c005f000140c05,0x17cbe5f2f97c0a5f,0x64000502814005f,0x17c4405108840a19,0x6281805470640a05,0x84180cc608b1622,0x6340a00492480021,0x63f1c0510a380a21,0x1400004909c0190,0x4e00138140a05,0x9d2427110881800,0xe80a06108844e8e,0x84422749248b205,0x147205029644405,0x84420002e380a39,0x9c4427c889c4400,0xbc5e2f0f87c0092,0xcc0000418010600,0x6622000cc0000,0x8800221900066f2,0x6206400190cc0032,0x33003a40000,0xcb1e32110004432,0x6444e32748006483,0x3a40032110c84400,0x8844f2006492483,0x60301883]) n107_cfg n107_l6 n107_len6 rfl (by decide +kernel)
def n107_d7_11 : List (List Nat) := [[w17,w117,w123,w144,w152,w214,w223],[w96,w117,w123,w132,w152,w214,w223],[w56,w65,w96,w117,w152,w214,w223],[w56,w117,w123,w132,w152,w214,w223],[w56,w65,w117,w152,w214,w223],[w56,w117,w152,w214,w223,w234],[w56,w117,w123,w214,w223,w235],[w17,w56,w117,w123,w152,w214,w223],[w65,w96,w117,w184,w214,w223],[w96,w117,w184,w214,w223,w234],[w96,w117,w123,w214,w223,w238],[w14,w96,w117,w123,w214,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l7_11 : LevelN true n107_T 7 n107_d7_11 :=
  levelStep_fast (nl := 144) (nx := n107_x6) (hintWords 512 7 [0x6400390017cbe00,0x852400028147205,0x1822110332621,0x100be192fa391c00,0x3c04e272f97cbe5f,0x249d2391c97cbef0,0x2380092496492492,0x32352f97c008e,0xd4420c2f8318a21,0xd45ec52fb143835,0x17c420002800325f,0x64005f2f97cbe5f,0xf04394108000a19,0x8856192017cbe19,0xac56002f8705622,0x100be3517b45a200,0x1442050c8143205,0x813a05028144621,0x178be0a0517d3a20,0x644205029784c26,0x88be05028d84205,0x1446050c97c0a05,0x3180a9d028140a05,0x15e60562814be05,0x27cbe5f2f97c0a3a,0x3158a191a97c6a3b,0xbd8a5f628706a35,0x14005f00064be35,0xbe5f2f97cbe5f,0xdb2a05000143219,0x3032402f97c323c,0xe8005f0e0318cc6,0x17c6a2f68b44003a,0xd80a190c8640a40,0x2758cc64e8140a05,0xe874f32fb158a5f,0x658c052f86446f3,0x14be192fa746c05,0x27446f31b01432f3,0x8d8a232fa74465f,0x17de6232f97c465f,0x6598c9d632758a9d,0x314bec579b18769d,0xf9eaf51f0140a05,0xf8800020399cc3c,0xf86c3e00000803e,0xf800117a8008000,0xe6003980040,0xd9ec00178000040,0x1007c007a8f9ea3e,0xf86c3e00000803e,0x3e1f0007800,0x6400001b0f87d97,0xbd8c00198bc5e19,0xbd06831e0bc00c6,0xf000351d0e86a00,0xd66b000f18cc6,0x66000020c0083,0x3dc0033630005e00,0x6598c00630cc0033,0x40001000000,0xbc00c61e00078c6,0x3198cf7006607483,0xe8803a060301883,0x7c002f97c001c,0x300036028f80a19,0x3158a00000318cc6,0x100805f0c8e8be40,0x17cbe5f2f864be3a,0xe87c3e2f97deaf5,0x3158a001d0eb303a,0x2584496112592c00,0x25844204b17c4023,0x812c5f100813a22,0x17d2c231011d2c47,0x25840964ea58be5f,0x992cf94b2552c5f,0x8d2a231017d3a96,0x17df2232f97c465f,0x80409d102752a9d,0x254be957c8804c9d,0x11c00111e0452c00,0x259cc961e2588e96,0x47158adf000,0xac5622000ac442b,0xe600398002b,0x11df400088000047,0xac56002391c8e47,0xac442b00000562b,0x2b158004400,0x11c0000238ac5799,0x663c198880047,0xf04400100884400,0xac56f8000890622,0x442b158880026,0x10600418004028,0x2c84033000004c00,0x804000100cc0020,0x2b000ac0000,0x3e0002015800562b,0xac562000098562b,0x30182b060305620,0xac180c00030182b,0x560c06000000c,0x30560c15830560c,0x180c060300020,0xf03a00100984000,0x562b0056dbedf,0x30000c000981800,0x1800000300000,0x2610000401d,0xac5600000ac002b,0]) n107_cfg n107_l6 n107_len6 rfl (by decide +kernel)
def n107_d7_12 : List (List Nat) := [[w17,w96,w117,w123,w184,w214,w223],[w96,w117,w152,w214,w219,w223,w234],[w96,w117,w123,w214,w219,w223,w235],[w67,w96,w117,w152,w214,w223,w234],[w67,w96,w117,w123,w214,w223,w235],[w96,w117,w152,w214,w232,w234],[w96,w117,w123,w214,w232,w235],[w96,w117,w123,w152,w208,w214,w223],[w95,w96,w117,w123,w152,w214,w232],[w79,w96,w117,w123,w152,w214,w232],[w65,w96,w117,w152,w214,w232],[w96,w117,w123,w214,w232,w238]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l7_12 : LevelN true n107_T 7 n107_d7_12 :=
  levelStep_fast (nl := 144) (nx := n107_x6) (hintWords 512 7 [0x11cbe001e2592c47,0x2585696238005600,0x8e221111c0047,0x644c5f2f91c8e00,0x11c562b5b17c8ef8,0xac565f2f91c8e5f,0x11c0047158985647,0x39c0a3c733980095,0x399cd9a24dd9f605,0x399f8e67e001f800,0x11c564715925cce6,0x39c00007e925fafb,0xac56000039f3600,0xadce2b5d001ce00,0x4cd06830cbf8002b,0x5ddf632588c8786d,0x20dc40071000e673,0x2c4008341a0d06e2,0xc81cb1002c40033,0x670dafb102c46400,0x162b158800006d,0x2c8002615ac4565e,0x14780c062c4562b,0x11c8e2b7e3f1cc05,0x562b00000002b,0xac56e615ae800e6,0x6749b7881399cc00,0x399ce0073801cce6,0x1389a4e81135cce6,0x6606007367800e6,0x20dc4e2418c8643c,0x4032418c85000,0x20c565e0020c0000,0x20c562b590004c2b,0x20ef30236cd90683,0x20d06b1002c4006d,0x20c0033418010683,0x31068336e7cdb02,0x804008a60000c,0x3993040158ac562b,0x562b159000098,0x8000158ac5600,0x398002b158008e2b,0x2e8002b2f001cc00,0x562b158ad742b,0xac0000158ac562b,0xac560015800562b,0x562b15e800000,0x1006633000ac5600,0x1c626718000033,0xd4015c41a0c8033,0xac562600098562b,0x10600130b80026,0xac4c002f1780083,0x34226198980026,0x2671801c633,0xac5600000ac002b,0xac57a20038c5600,0x1062b158980026,0x30182b000985626,0x704200000980000,0x980000,0,0x140000000008e00,0xbe00000280000,0x5620000880000,0x1a200098000c,0x1800000005600,0x25c0000,43,0x3200000004c00,0x305600002648e00,0xd18012e00,0x13047238004c00,0,0x26000008e00,0x34800130000040,0x2b000980000,0x4c00000000000,0x6948e00000640000,0x12e00060ac0000,0xa000000000040,0x98000008e98,0x13000000000000,0x2600000000013000,0x644698132603298,0x2748e9823b8d305f,0x26056194c17c325f,0x17cbe5f4c08c322b,0x260be9871a613a98,0x8d30264c0993097,0x25c465f4e88cbe9d,0x25d3a5e2f178be23,0x993a2671a75c69d,0xcc00972fa5cbee3,0x99c600000cc8033,0x57d0683200cc00e3,0x980026158af4800,0x4c2e00098562b,0x984c330020c0083,0x1c633006844c33,0xac002b000004ce3,0x38c5600158ac0000,0x980026158af4c00,0x180c15a0c562b]) n107_cfg n107_l6 n107_len6 rfl (by decide +kernel)
def n107_d7_13 : List (List Nat) := [[w96,w117,w123,w152,w208,w214,w232],[w65,w68,w96,w117,w152,w214],[w96,w117,w146,w152,w214,w223],[w96,w117,w187,w214,w223],[w96,w117,w152,w214,w223,w233],[w96,w117,w122,w214,w223,w235],[w17,w96,w117,w122,w152,w214,w223],[w96,w110,w117,w152,w214,w223],[w96,w117,w152,w201,w214,w223],[w96,w117,w152,w214,w223,w227],[w65,w96,w117,w214,w223,w235],[w80,w96,w117,w152,w214,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l7_13 : LevelN true n107_T 7 n107_d7_13 :=
  levelStep_fast (nl := 144) (nx := n107_x6) (hintWords 512 7 [0x1013000000980000,0x980000,0,0x980000000008e00,0xbe00000640000,0x57a70011c0000,0x1a600098000c,0x97000005600,0x178bcc92f1799200,0x8d92276489d92c9,0x179921965324be5e,0x325925e2f978bc9d,0x179949d2f978bc5e,0x17996cb2f1793aca,0x275925f2f97d9223,0x32596c92fb2594c9,0x8cbe9d1197d3a23,0x3293acb4e97c46cb,0xdc6e11108846e21,0x846e371b8dc4221,0x9c42211b8846f4e,0x846e21108dc4237,0x8844221b8704237,0x9c4a4a250942237,0xdc6e271389c2227,0xdc1a211b8886e21,0x844237108846e21,0xdc4437110dc6e2b,0x9c4e22138dc4422,0x447811114204e27,0x887822110884422,0x4204447110f04509,0x42a100e0e8881c22,0xf08e1123c22110a,0x888e22848883a11,0x11c8e3c116a48fa8,0x8040089000109,0x39dce40158ac562b,0x562b159000040,0x4200158845600,0x3f0002b158008e2b,0x2b00001cc00,0x1b80000158000011,0xac5600158ac562b,0xac562b00000562b,0x41c002b000ac57a8,0xac1a00000ac562b,0x562b00000562b,0xcc0000199606633,0x2c5623f110007e22,0x2f4261341c0161,0x38000086080410c,0x66e2000a00000,0x33000006683,0xce1a00198800033,0x5600000804020,0x6a0563310000002b,0x2c60e0019c305600,0x81630c860035426,0x144c904809a18b1,0xac005f2f8007a05,0x5605158645600,0x2800004d080409a,0x5891a271397cbe0a,0x234be5f052344d07,0x11c8e470c97cbe5f,0xac562b0ca34bc19,0x4c26d50984c19,0x8442211b800140a,0xdc6e370c8844237,0xdc42370c8846e37,0xdc4237108dc4221,0xdc42371b8644221,0x846fab110846e21,0x8442211b8846e19,0xdf582b108844237,0x1303237110884437,0x9c322713930e472,0xdc4437110dc4e27,0x9c4e22138dc4422,0x17cbe5f0288c4e27,0x141405100153a05,0x280a0a108141421,0x274460513014bc05,0x140a052fa74465f,0x8c140a05028140a,0x28145f2f08cbe5f,0x28140a110281422,0x802a9dd68813a0a,0x280c0a05028140a,0x28140a15828560a,0x64321902c0c140a,0x14322b158ac5605,0xac562b158ac0afe,0xac5621158ac422b,0x3399d03158ac5647,0x178562b158ac5703,0xacbc2b158ac562b,0xac562b158ac562b,0xac562b158ac562b,0xac562b15978562b,0xac562b158acbc2b,0x886422190c8562b,0xcc4020d68804032,0xc8402b190ac4032,0xc90620158c85620,0x2c4649f196593f88,0xc84c5e19178bc32,0x389c483190806420,0x178bc5e13178bc83,0x17b5c20100804020,0x2c440b113179625e,0x846e202f0816220,0x4237200006e21,0x846faf110846e37,0x846e21108dc4237,0xdc222b108006e40,0x844237000840021,0x886e211b8dc6e40,0x840037108dc4237,0xdc6e2b108844237,0x66800401b8004422,0x40000033a00,0xac6e221b8886e27,0xac56000009c6e22,0]) n107_cfg n107_l6 n107_len6 rfl (by decide +kernel)
def n107_d7_14 : List (List Nat) := [[w96,w117,w152,w209,w214,w223],[w96,w97,w117,w152,w214,w223],[w96,w117,w152,w206,w214,w223],[w69,w96,w117,w123,w214,w223],[w96,w117,w214,w223,w235,w240],[w0,w96,w117,w214,w223,w235],[w17,w96,w117,w123,w214,w235],[w96,w117,w120,w123,w152,w214,w223],[w17,w25,w96,w123,w214,w235],[w96,w123,w199,w214,w223,w239],[w15,w96,w123,w199,w214,w223],[w17,w96,w122,w123,w199,w214,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l7_14 : LevelN true n107_T 7 n107_d7_14 :=
  levelStep_fast (nl := 144) (nx := n107_x6) (hintWords 512 7 [0xac0197206240a00,0x1004205000ac8e05,0xae7029004200,0x11c0000bd8ac5707,0x2e800000a8ac0199,0x336fc002e80000,0x1a0000033ce6,0xaf63b01111c0111,0xac8e2b158880015,0x545707158008e2b,0xac0000158ac5600,0xac562b000005600,0xdc4221108dc002b,0x846e371b9004221,0x844237108dc4437,0xac42211b8846e19,0xdc3821108dc4237,0x846e221b8846e37,0xdc42211b8846e40,0x8844371b8ac4221,0x6432190c9006e22,0xdc4e27159005627,0xdc442b1b8886e22,0x40c4e2b1589c5627,0x11c57030c8643219,0x178bc212f1785647,0xacbc197f3f83221,0xac8e19238acbc2b,0x178bc5e05178bc19,0x64565e81b399d03,0xac444715978bc2b,0xac8e2b238ac4447,0xac562b2f0acbc2b,0x3f8562b158acbc2b,0x2c9fc2b158ac565e,0x4020102c964b2,0x20d64b2000816420,0x304c26590016483,0x174663300000180c,0x413f100000033,0x2c8016341a0cba33,0x1b8dc00005f04c26,0xcc0000418010600,0x16400130034226,0x1ae100004033,0x20d6400002c800b2,0x884432110036426,0xac642219088643c,0x88562b158ac5622,0xac562b158ac562b,0x67c679c19888562b,0xacbc2b158ac562b,0x6cc56b2158ac562b,0xac562b15978562b,0xad642b158ac562b,0xac562b15ed457b4,0xac562b158ac562b,0x885600158ac5712,0x1c00000ac5600,0xac002b15800002b,0xac5615158ac01b6,0x782211088002b,0xac4400110884422,0xac562b15800562b,0xac000036800da00,0x562b000f00000,0xac562b1e001642b,0xac562b158ac5600,0xd44c2b13098562b,0xad062615edc4c2b,0x178bc6d158ad082b,0x98562b15830565e,0x1b507982064b0c83,0x2c4814936a104c84,0x1b44c2b1589ac8b1,0x20d06e27120c4c2e,0x6a8dbb2130ac4c2b,0xac56841321162b1,0xac562613210562b,0x70421c2f97c4cb1,0xac56267d8644c21,0x17cbe5f2f97c325f,0x6400192f8ac4c2b,0x885600158ac5605,0x51785622,0x11c18002f8ac56cb,0x984c2b1597cbe47,0x9970cb658984db7,0x997026132e0e6b8,0x178bc6d5c2117031,0x9970b85c099705e,0x985c6d171cc5c73,0x2e17073399cce673,0x1cd486d42210db15,0x1b44cb85c09aca73,0x21170b842210e673,0x4c735c2e04c26,0x1008000001008,0x101000040201008,0x100804020000804,0x800000d40a04000,0x40008d8004000,0x100004000000000,0x140023600,0x6c0004000100000,0x100804000100804,0x100804020100804,0x100004020100804,0x100004020000004,0x804020100804,0x5008000004008,0x10080004470101b,0x1a9170980000,0x80011c000980026,0x23800000000000,0x100000000000028,0x100204308980004,0x1a84c00000040201,0x6cc6a4006d006d,0x1a90883399cd0601,0x98da0402010da6d,0x1a9066dd520cda13,0x6a132100201]) n107_cfg n107_l6 n107_len6 rfl (by decide +kernel)
def n107_d7_15 : List (List Nat) := [[w96,w123,w196,w214,w223,w235],[w19,w96,w123,w199,w214,w235],[w96,w123,w199,w214,w224,w235],[w39,w96,w123,w199,w214,w223],[w8,w96,w123,w152,w199,w214],[w96,w121,w123,w214,w223,w235],[w96,w123,w168,w199,w214,w223],[w96,w123,w199,w209,w214,w222,w223],[w96,w123,w199,w214,w222,w223],[w96,w123,w199,w212,w214,w223,w235],[w96,w123,w198,w214,w223,w235],[w96,w123,w199,w213,w214,w223,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l7_15 : LevelN true n107_T 7 n107_d7_15 :=
  levelStep_fast (nl := 144) (nx := n107_x6) (hintWords 512 7 [0x1cc6400000c86400,0x178023200804d400,0x80642000898bc32,0x4000000800032,0x4d43200804d400,0xc80032000040000,0x1398040200,0x1a80273001cc0001,0x1a8026a009a80201,0x40804060301801,0x40801021780204,0x40801008100204,0x1002040202c0201,0x20c6432190c80801,0xc80201350c8e632,0xc84020020100804,0xc80201350c84073,0x40273020100804,0x40804020100873,0x84420000204,0x1a8020135000e673,0x100204020106201,0x26000100804,0x4d401008000026,0x100004000040000,0x1398040200,0x2c0204000100001,0x40804008100201,0x40804008100204,0x140402010080804,0x81002040080a02,0x100408010200408,0x80e02038080808,0x832070101c0407,0x80e020381c0407,0x140a05d58180a05,0x140a05028140a05,0x180c06030140a05,0x1a0d068030180c06,0x100807010080e68,0x100804020080804,0x100804020100802,0x804070101c0804,0x80e02038080402,0x80e02038083207,0x6b00c05028080804,0x140a05028140a05,0x80802020080a05,0x180c06030100404,0xc86400002b06400,0x1780032588c95800,0x80642000098bc32,0x800000000800032,0x98000041801c400,0x800020001780000,0x190006400,0x1780032000c80000,0x81622000098bcb1,0x1c04000603018b1,0x80002010080402,0x4070101c0407,0x1404020381c0407,0x35e06028000400,0xa00028000a00,0x200400000000005,0x81002040080002,0x180000020080804,0xc00,0x3664000000804,0x1b000000d000,0,0x100004000000000,0x10d000000000004,0x190c800000000000,0x1901000041900000,0xc80832020c808,0x800000040100808,0x800020000036228,0xc80032000c800,0x46c0000000000064,0x1000040005000,0x101008040000000,0x4020000804,0x1801000020100804,0x20080830180c001,0xc80032000804004,0x1805800160004020,0x100804058041660,0x100804020100204,0x1008040202c0323,0x804918100804,0x1032000006432,0x101000190206408,0x100804020000804,0x20000004000,0xc80032,0x5000020000800,0x100000000000028,0x10bc00140100004,0x100804020000804,0x1801060040100804,0x200808190206408,0x4020da0a04004,0xc84032100c80232,0xa05028160005800,0x1016012f0100828,0x100804008100804,0x178085e00c6c0004,0x100804020100804,0x10091e0246c0804]) n107_cfg n107_l6 n107_len6 rfl (by decide +kernel)
def n107_d7_16 : List (List Nat) := [[w96,w123,w199,w213,w223,w235],[w23,w96,w123,w199,w223,w235],[w96,w123,w199,w211,w214,w223,w235],[w17,w96,w123,w195,w199,w214,w235],[w96,w123,w199,w214,w225,w235],[w96,w123,w199,w210,w214,w223,w235],[w35,w96,w123,w199,w214,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l7_16 : LevelN true n107_T 7 n107_d7_16 :=
  levelStep_fast (nl := 144) (nx := n107_x6) (hintWords 512 7 [0x206408190c86432,0x200832040c81032,0x101004020100804,0x6d45020100100804,0xc84020190804032,0x100804020106420,0xa05028140100804,0x100804020100804,0x100804021780804,0x123c04020100804,0x41001190040804,0x1cc0273009a80232,0x4d401008100201,0xc86432190100204,0x101001190206408,0x100804020040804,0x46420398c84020,0x100804020040804,0x100804008100801,0x20c008020100804,0x836c28100101060,0x32000040020,0x1b40000160005800,0x40804020101601,0x10086d008100804,0xb80804020100804,0x40201020040831,0x1cd0083398300000,0x210e67341d9ce680,0x20ce67300804e683,0x1cc0201399cc0804,0x2613000e62e,0x1a8020135000e673,0x100204020106201,0x26000100804,0x4d401008000026,0x100004000040000,0x1398040200,0x2c0204000100001,0x100204008100201,0x100801020100201,0x80080830020c008,0x32000c80020,0x160000200,0x100804058050600,0x20c0204020100204,0x100804020100804,0x80a02010080404,0x200408010200405,0x100802008080202,0x1c04070101c0404,0x4041b038080e02,0x1c0e02038040e02,0x140a05028140a02,0x100801028040205,0x100206008040c01,0x201008040204]) n107_cfg n107_l6 n107_len6 rfl (by decide +kernel)
def n107_d7 : List (List Nat) := ((((n107_d7_0 ++ n107_d7_1) ++ (n107_d7_2 ++ n107_d7_3)) ++ ((n107_d7_4 ++ n107_d7_5) ++ (n107_d7_6 ++ n107_d7_7))) ++ (((n107_d7_8 ++ n107_d7_9) ++ (n107_d7_10 ++ n107_d7_11)) ++ ((n107_d7_12 ++ n107_d7_13) ++ (n107_d7_14 ++ (n107_d7_15 ++ n107_d7_16)))))
theorem n107_l7 : LevelN true n107_T 7 n107_d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n107_l7_0 n107_l7_1) (LevelN_append n107_l7_2 n107_l7_3)) (LevelN_append (LevelN_append n107_l7_4 n107_l7_5) (LevelN_append n107_l7_6 n107_l7_7))) (LevelN_append (LevelN_append (LevelN_append n107_l7_8 n107_l7_9) (LevelN_append n107_l7_10 n107_l7_11)) (LevelN_append (LevelN_append n107_l7_12 n107_l7_13) (LevelN_append n107_l7_14 (LevelN_append n107_l7_15 n107_l7_16)))))
def n107_x7 := toC16 n107_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_len7 : 199 = n107_d7.length := by decide +kernel
def n107_d8_0 : List (List Nat) := [[w85,w96,w123,w152,w199,w214,w223],[w96,w117,w148,w152,w199,w214,w223],[w96,w117,w148,w152,w214,w223],[w96,w123,w139,w152,w214,w223],[w96,w123,w145,w152,w199,w214,w223],[w11,w96,w123,w152,w199,w214,w223],[w96,w123,w148,w199,w214,w223,w235],[w96,w123,w130,w152,w214,w223],[w96,w123,w134,w152,w199,w214,w223],[w96,w123,w162,w199,w214,w223],[w96,w109,w123,w152,w199,w214,w223],[w96,w123,w152,w199,w214,w223,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l8_0 : LevelN true n107_T 8 n107_d8_0 :=
  levelStep_fast (nl := 199) (nx := n107_x7) (hintWords 512 7 [0xc0e030380c0a03,0x140a050181c0a05,0x141003020140a03,0x180605028100605,0x640a030600c0a05,0xc08050200c0a05,0x14060501814060b,0xc0a030280c0a03,0x1406030280c0605,0x140a05028140a03,0x140a05028140a05,0x140a05028140603,0xc32190c8643205,0x4034140d8683203,0x6432190180c321b,0x180619018643219,0x402206030184206,0x884222030184221,0x7c0c21108180c21,0x840c21108180c06,0x184206108184206,0x9044111108c0c1c,0x8c4a23028140a15,0x444e23088984625,0x184228110184222,0x180c06030844206,0x18432803084420e,0xb80c06108180c21,0x180c22110980c21,0x9c4424110904422,0x440c220a8925222,0x180c06088180c06,0x180c26030180c27,0x4a84235138984a27,0x881a11108865635,0x846a211a8844421,0x36580d1089c4227,0x442a26114b44426,0x9a602613cbc232e,0x54440d1088a6227,0x34420d10cc81a21,0x984333138344227,0x9a6822138884c22,0x144e261309c4415,0x1822070301c0a07,0xd40e08038200e1f,0x1c16070581cbe07,0x300a0d030141a0c,0x14be050c8141005,0x20100c029780a0b,0x181606060181806,0x2c100c040300c0c,0x17c16080a8326a08,0x1840e05038141626,0x1c0e0a3101c0e09,0x180e06038200e08,0x1c0e620381cc207,0x1412190382c0e0b,0x14400502828c405,0x166528068640a08,0x140a19068141a06,0x14bc05058140a62,0x226e089b0200826,0x30320f020544c08,0x1c1819030180c06,0x9808260582c0e07,0x200c080c82c1604,0x4e0100b041881026,0x18c4060c8202a26,0x98c40b030640c0b,0x1c0e0703810080b,0x100a04020101604,0x1008040202c0804,0x100804020100804,0x10080b020100806,0x1c1604020101404,0x100e05038140e07,0x1c0c070301c0807,0x1c0e040382c0e0b,0x1008040201c0e04,0x1780c05998b8bc5e,0x100a5e02978bc05,0x100805020100804,0x100804020100804,0x1008049c8100804,0x100806170185c04,0x100804058100804,0x1801032100206404,0x20c00804020c008,0x1801060041803e08,0x20c008041801008,0x801020191801060,0xc8402c194d25220,0xc81632100c84020,0x20640819020640b,0x201008304d46608,0x1827008041801c28,0x201008301a81008,0x10100802180260b,0x10c00804020c139,0xcc5833041800808,0x20102c058b0162c,0x98160b0582c1008,0x2c100804020100b,0x400a05068140a08,0x300a100e1ac0a0c,0x14be050e0144005,0x141a0c028980a5e,0x144005060141a19,0x1780a5e0297c0a19,0x17c180c060301805,0x30bc0c13030be0c,0x302820060801820,0xcbc262f9784015,0x1c0619018140605,0xc0a030380c3803,0x700605018140605,0xc0a03018700603,0x280605018243205,0x640a20028800e05,0xc3205068640a0d,0x1780a5e028140605,0x204008018104c05,0x700c03060640803,0x1780a05018300606,0x2c060413010060b,0xc4c26100984019,0x9828202f0804c03,0x1783203018644015,0x984c032f1783226,0x200e05038140626,0x1c0c070301c1007,0x1a00e0b038640e1b,0x443205040144007,0x440a11030167411,0x1a00a0b028640a19,0x203a08030205005,0x4f0d13b041a01019,0x1816060c8183208,0x6416683402c0c68,0x1c0e0a3881c0e09,0x200e08038140e05,0x1c32070301c0c07,0x2c0e0b0381ce207,0x140a05028643207,0x201008020643219,0x180c0c0c8103208,0x1c0e07060640c06,0x2c081902064160b,0x64320504014320b,0x640a19030167a19,0x2c0a19388143219,0x200c080c8143205,0x4f8100b041c41019,0x18e2060c820f077,0x64e20b030640c0b,0x1c08000281c000b,0x2c0006038000e04,0x1c0e0b0001c1607,0x1c1600038000804,0x100007000100807,0x27e2e130000800,0xa00130004c00,0x1000040002c0005,0x800058000a00,0x804000140004,0x100800020100804,0x1e40804025000804,0x100804020000800,0x10000f02010093b,0x1600030000c00,0x2c0006000100004,0xc00020000800,0x2c000402010080b,0x804020101600,0x381c000a]) n107_cfg n107_l7 n107_len7 rfl (by decide +kernel)
def n107_d8_1 : List (List Nat) := [[w96,w123,w152,w199,w214,w228],[w71,w96,w117,w152,w214,w223],[w71,w96,w123,w199,w214,w223,w235],[w17,w71,w96,w123,w152,w199,w214,w223],[w82,w96,w123,w152,w199,w214,w223],[w96,w101,w123,w152,w199,w214,w223],[w96,w123,w152,w199,w214,w223,w229],[w75,w96,w123,w199,w214,w223,w235],[w17,w75,w96,w123,w152,w199,w214,w223],[w94,w96,w117,w123,w152,w199,w214,w223],[w94,w96,w117,w123,w152,w214,w223],[w25,w94,w96,w123,w152,w214,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l8_1 : LevelN true n107_T 8 n107_d8_1 :=
  levelStep_fast (nl := 199) (nx := n107_x7) (hintWords 512 7 [0x200e04038140e05,0x1c3c070301c0c07,0x100e040382c0e19,0x50422110c8101005,0x143211028440c05,0x100a040202c0a19,0x200808020200808,0x640879025080804,0x180804058183206,0x341a2105810080b,0x84320e108383221,0x8822219d1f02222,0x4f432210c8444211,0x4443419f8444e21,0x446a11108642227,0x846a21110844421,0x6442271089c4219,0x6432110e8882222,0x9c32110889c3219,0x884e220c8883a11,0x5103227111fc3b43,0x6c100004020c027,0x1000140001000,0x20006a040200033,0x101000040027c08,0x4c1608000100140,0x27604040201000,0x200013040201004,0x1800020040c81060,0xc008300200008,0x180100004020c008,0x2863319800c008,0x6400198006600,0xc80000000000032,0x5800160006400,0x200008000000000,0x2001450582c1600,0x10100b040201008,0x2c0946058040e02,0x8040b038080204,0x20040002814000b,0x6030000408,0x64160b0582ce200,0x101668341a01604,0x4165f050281604,0x100804058043201,0x178160b0584c020b,0x6433440c864160b,0x1c4008005d141680,0xc0e030300c000b,0x140606030180607,0xc08062f80c0a06,0x1c0c04018200c08,0xc0c03030180c03,0x180803030181806,0x1806060182c0604,0xc0c030300c0c03,0xc0c03018180606,0x64320c0300c0c03,0x180c060317c0c0c,0x6432192f80c065f,0xc1806030180c19,0x21818140d830be03,0x180c03018180c1b,0x17c065f030180c06,0x28140703824be03,0x200e05038140e07,0x1c0c070301c1007,0x2c0e070501c0e5f,0x140a192f81c1607,0x20080c2f97c0a05,0x301804060201008,0x1c180c030180c06,0x17c085f0582c0e07,0x1410050602c1604,0x17c0a1903014be0c,0x143205058141405,0x28100c04018100c,0x210e0ca38201608,0x2c0c0c05018180a,0x28be0a058181806,0x100e04000140e00,0x1c16000301c0007,0x807038000e0b,0x1008070382c0007,0x800020000e00,0x140000130000026,0x4000000a00,0x1000040002c0005,0x100004020000a00,0x100804000100804,0x100004000100948,0x800020100804,0xb000180006,0x800058000004,0x10080b000180004,0x100804058000004,0x1800e07000280004,0x4000040001008,0x3608000cc0008,0x51c1008001a81008,0x29004040001000,0x200013058200004,0x1008020000808,0x20c008000006460,0x1801060040a01008,0x200008041801000,0x33001801060,0x640019000000e,0xc80032000000000,0x160005800,0x2c0008000200000,0x20100800524160b,0x1c04040402c1008,0x4080b020701601,0x16020102c0e02,0x81008010000a05,0x280000000180c00,0x64165e05828140a,0x2cbe0b021a0d004,0x10080b0097c0201,0x2c140b098041604,0x2d00192f82c160a,0x140a002001749,0x17c380c0000c140a,0x30005f0e17c074a,0x3205068143800,0x70408b100701819,0x18380c0017c180c,0x30005f07018380e,0xc0026130000a05,0x1c385f01d2cbe07,0x700a5f0e21c0c06,0x705e05050280a05,0x2036082f97c0c06,0xcbe050283c1e5f,0x17c3c1e2f82cbe03,0x180a191e06c165f,0x100be5f028700c19,0x21c5e5f0e070be19,0x17c385f2fa351a5f,0xd4185f46a351a1c,0x64320c2f8d4394c,0x640a05068146a05,0xd4780c0e0443235,0x306a90100711620,0xf0bc1c028140a15,0x14be5e1e0983826,0xd40a05028d4394d,0x706a050e0d40a05,0x2351a8d028140a35,0xd4382f028700a05,0x538785f0e0703205,0x17d1a8d2f8d5205f,0x645e3c2fd3c805f,0x54032051e0647805,0x1000a19a88151a05,0x2411a8d480148019,0xf07835480bc7890,0x70380603234808d,0x140a060e0700c06,0x1838061a8703206,0x700c0a030280c1c,0x64320a050283806,0x703219028140a05,0x8038a0100703826,0x140a050a898381c,0x704c1c13070bc1c,0x143805028140a5e,0x280a05028703887,0x2840a1c02814140a,0x1432050c814381c,0x640a19028280a19,0x28d44a2050294405,0x29014a351a1d44a1,10]) n107_cfg n107_l7 n107_len7 rfl (by decide +kernel)
def n107_d8_2 : List (List Nat) := [[w64,w94,w96,w123,w152,w199,w214,w223],[w94,w96,w122,w123,w152,w199,w214,w223],[w65,w94,w96,w123,w152,w199,w214,w223],[w94,w96,w123,w152,w195,w199,w214,w223],[w96,w117,w123,w152,w214,w216,w223],[w25,w96,w123,w152,w214,w216,w223],[w50,w96,w123,w199,w214,w223],[w96,w123,w199,w214,w216,w223,w235],[w18,w96,w123,w152,w199,w214,w223],[w18,w96,w123,w152,w199,w214],[w20,w96,w117,w123,w152,w214,w223],[w20,w25,w96,w123,w152,w214,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l8_2 : LevelN true n107_T 8 n107_d8_2 :=
  levelStep_fast (nl := 199) (nx := n107_x7) (hintWords 512 7 [0x14a1c028140600,0x1c061c018140a05,0x141005028140607,0xc06051a97c0a0f,0x14140b028780a5f,0x3205028140a00,0x704020100701819,0x14000603000180c,0x140a00130980005,0x140a0a028152605,0x180a05028640a94,0x294ea60c8140a5f,0x3432610c800060a,0xe00038140a03,0x640019028340a61,0x981e2054080c226,0x140a0005028000f,0x640e03000984c00,0x3c1e070e0640752,0xcc2aa028281405,0x64101b040643203,0x14be060317c1e0f,0x17c320b0c8781605,0x1406030297c3350,0x640a05018141eaa,0x6406050381c0a19,0xc0a070c81c0a03,0x640a080280c0619,0x17c0a050e0180a05,0x2c0a19028240b53,0x140a05028140a0a,0x8040ad130640a19,0x281423130981e20,0x1784c262f0140a23,0x140a0a028152605,0x140a05a897c0a94,0x28140f5700c0a03,0xa0380c0008c4600,0x60c0607050af,0x180c0305028140c,0x280c0a0001c0007,0xc0606000be06,0x1c061c078005c2e,0x180e0a0500c140a,0x14be1c58018140a,0x28105f0517c0a0a,0x180c030183d6008,0xc06060517c140b,0x84be05028840a06,0x144221028844205,0x151a05028840a21,0x140a05108144205,0x17c0a06028840a21,0x291a5f2f888be22,0x840a21060151a0a,0x17cbe5f1397c0a05,0x880a0502814be27,0x140a0502a340a05,0x840a21088140a05,0x140a0d028140a05,0x28448d028640a05,0x144215028300a22,0x9ea805100140a21,0x2340a2248242aa22,0x140a0a468284e05,0x980a0502885665e,0x1568b4028144356,0x196ab5030140c05,0x2d00c05030180c06,0x180c06028156805,0x1568055a0140c06,0x14140502ad00ab4,0x140a055a0156805,0x140a0502ad00ab4,0x2d00a05028140a05,0x140a05028156805,0x156a0a5a8280a05,0x1568055a0540a26,0x5616ab7ab8144005,0x280a0a02ad544a2,0x2e8bc0502828140a,0x2d2b226028140ab4,0x1410080381c1005,0x205008030204005,0x201e6804024100a,0x180e0503814d15a,0x280e090481c0c07,0x17c0e680382c1207,0x141205ab8180b54,0x280a680282c0a0a,0x18d006058181406,0xc8c032051a0d00b,0x201060041801060,0x20c00830020026a,0x41008300200208,0xcaaa8330020c008,0xc80201350cab02c,0xc81001040046632,0xc81001058c80220,0x205801009cc6408,0xa01008008200233,0x2010080082c5801,0x41601041a80208,0x4100104004d401,0x408010982c1001,0x20100800d6c0808,0x101008020042608,0x10100b04020035a,0x2c02070381c0204,0x40804028040804,0x10020f02010080b,0x100801ad0100804,0x2c0204020180204,0x40801050040801,0x140e050381c020b,0x1c0c070201c0807,0x1c02010482c0e06,0x1008070382c020b,0x17c0804020100e01,0x41205130180a26,0x100804058040a01,0x100804020140204,0x100801020040204,0x3c08040256c0804,0x40c01008280801,0x18020402010080b,0x40801020041601,0x14080b0381c080a,0x5700804078101604,0x28080b020180804,0x100e05038141604,0x1c0c070301c1007,0x1012070501c1209,0x180b562f8101005,0x100a0a028240b59,0x200808020200808,0xd51a8d030280c0a,0x2351a0a2fa34180a,0x340a8d02a34140c,0x28221946a340a05,0x311a8d050811a0c,0x991a8d050140a05,0x17c0a5f2f2351a0a,0x146a0502814be5f,0x2340a1c028703205,0x711a05028140a8d,0x17c140a050143805,0x291a5f2f97cbe5f,0x17cbe5f2f97d1a0a,0x14321948014325f,0x651a05050151a8d,0x291a050c8648005,0x241202f482411a0a,0x180c0a468291a90,0x280c0605028140a,0x140a0505028380a,0x80140a050641405,0x140a0513028140a,0x28140a13028140a,0x281406028140c5e,0x280c0a030280c8d,0x141406050181406,0x1438050e0140a05,0x280a0502814140a,0x640a19028700a1c,0x143205050141405,0x288140a050280a19,0x2814a25128942a2,0x140a]) n107_cfg n107_l7 n107_len7 rfl (by decide +kernel)
def n107_d8_3 : List (List Nat) := [[w96,w123,w152,w199,w214,w223,w230],[w5,w96,w123,w152,w199,w214,w223],[w76,w123,w152,w199,w214,w223,w231],[w6,w76,w123,w152,w199,w214,w223],[w76,w96,w117,w123,w152,w199,w214,w223],[w76,w96,w117,w123,w152,w214,w223],[w25,w76,w96,w123,w152,w214,w223],[w76,w96,w122,w123,w152,w199,w214,w223],[w9,w76,w96,w123,w152,w199,w214,w223],[w76,w96,w123,w199,w214,w223,w235],[w76,w96,w123,w152,w195,w199,w214,w223],[w16,w76,w96,w123,w152,w199,w214,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l8_3 : LevelN true n107_T 8 n107_d8_3 :=
  levelStep_fast (nl := 199) (nx := n107_x7) (hintWords 512 7 [0xc0e030380c0e03,0xc06070181c0607,0x1c06070380c0603,0x1006070182c0607,0x980804020100e03,0xc4c05130180a26,0x100804020100a03,0x1006040182c0805,0x100804020100a04,0x100804020100603,0x10080402010095d,0xb808040200c0803,0x100804020180603,0x1008030200c1604,0xc08040182c0806,0xc08030200c1603,0x1c0e020381c0e0a,0x1c0e020281c0e02,0x1c04040101c0405,0x80c07038080802,0x1c3607038180e07,0x804070101c0807,0x80e02038080402,0x80e070101c0407,0x80804010080e07,0x140a05028140a05,0x100804020140a05,0x80802020080802,0x100802020100404,0x100804030180c06,0x1c0404020100804,0x80402010080e02,0x836070381c0407,0x2c0e070101c0e07,0x804070101c0413,0x80a05010240e07,0x140a05028140a05,0x1576bb028140a05,0x81002038080407,0x2ec0408010200408,0x1c04025d82c0408,0x180c06030200402,0x80407032ed7606,0x1c0e0b5daec1607,0x1c0e0a038080e02,0x14060b0580c0e0b,0x2006085d80c1603,0xc060b0181806bb,0x1c0e0701828060a,0x1c06070181c0607,0x2c06030380c0e03,0x1c0e030581c0e1c,0x579760802aec1603,0xec205b00180b5f,0x1576055d82c0a03,0xd76085d8217605,0x58816085daec1003,0xc0763042ec16bb,0x2c16065daec1606,0x80a0501d917603,0x1405652f80c0e00,0x180021060000607,0x800a00030144205,0x180a05000841805,0x30000502814420e,0xc000513000be05,0x8205f0181c0a02,0x144205430144221,0x5780a0a028140a21,0x2010082f8080a06,0xcbe050283c045f,0x17ecc1e2f82cbe03,0x140a220282c165f,0x140a5f028180c05,0x21ace2203088be19,0x17c0c27032340c5f,0x140a21028144206,0x84420c028144368,0x144221028142205,0x800a05108140a0d,0xd40a05060140a21,0x140a21130140a21,0x86d205028840a5e,0x144221028844205,0x140a21638140a21,0x840a8d028140a21,0x140c0510d7c0a05,0x17d8e90115a8445f,0x17ed96b1397d1a8d,0x880a0502816da27,0x140a0502db80a05,0x2400b6f028140a05,0x242e022138891a22,0x2d04f714689c44c7,0x156806028180a05,0x140c0502ad16805,0x180c06032d56a06,0x156806030180c06,0x156805028156805,0x2d0400502ad00a05,0x2d03805028980a05,0x1780a055a0980a05,0x1568055a0156805,0x15680502ad10c05,0x140ab4028280a05,0x140a05028156960,0x140a05028140a05,0x5c96ab75a8296aa2,0x2ae60a5bad50ca2,0x640607000080a05,0x64000303814040d,0x605068140600,0x280026028800a19,0x144c00048140005,0x640607028080600,0x140a05078140410,0x64040301d840a0a,0x17c1e020c8201008,0x7816050297c0c06,0x140b6e2f8141619,0x5d0120f0280c0605,0x1780e02005d4120f,0x80a0401800bc03,0x141603010080607,0x180c5f010201002,0x140a190180c325f,0x100005028000a05,0xa19000100a68,0x140004020003205,0x2ed76cf028140ac2,0x14160502dbc3205,0x2010600582c0a05,0xc81060100c81060,0x20c02804020c033,0x20c01b040206608,0x200860ae8101008,0x1010083004c1608,0xc8c032040200860,0x201060041801060,0x20106a040201060,0x182c40b040201060,0x59cc00804020c008,0xcae832b90b06570,0x20640b1902c646a,0xb0d42cbb0c81032,0x2010081602c580b,0x2eee0b0582c1608,0x201608040201008,0x180006118000c06,0xc0e00010300c28,0x60703008140a,0xc0c0a0300c000c,0x185c00050181800,0x1c0c020183c0c00,0x180c06010281403,0x1414052fd8c0c0a,0x3441002040080c5f,0x180c030183eec0a,0xc06060517c140b,0x17c0e02005e01406,0x80c04018017403,0x14be03010080607,0x2c0408040083205,0x180c5f0180cbe06,0x100006118000c06,0xc06000100c68,0x18000402000be06,0x2ed760a030180cc2,0x180c0b0582c0c5f,6]) n107_cfg n107_l7 n107_len7 rfl (by decide +kernel)
def n107_d8_4 : List (List Nat) := [[w17,w76,w96,w123,w152,w199,w214,w223],[w96,w117,w123,w152,w199,w214,w223,w231],[w96,w117,w123,w152,w214,w223,w231],[w25,w96,w123,w152,w214,w223,w231],[w96,w122,w123,w152,w199,w214,w223,w231],[w21,w96,w123,w152,w199,w214,w223,w231],[w96,w123,w152,w195,w199,w214,w223,w231],[w22,w96,w123,w152,w199,w214,w223,w231],[w96,w123,w152,w199,w207,w214,w223],[w6,w96,w117,w123,w152,w199,w214,w223],[w6,w96,w117,w123,w152,w214,w223],[w6,w25,w96,w123,w152,w214,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l8_4 : LevelN true n107_T 8 n107_d8_4 :=
  levelStep_fast (nl := 199) (nx := n107_x7) (hintWords 512 7 [0x1026030081c0404,0x40607010040803,0x642003008080e02,0x81008010640a05,0xc160b2f8180c5f,0x64165e058040203,0x28140b021a0d004,0x10080300824165f,0x2d84c2098040604,0x2ec06bb018041601,0x2d0009badcee364,0xc1609bc2001777,0x140e05010141603,0x840a2110808362f,0x140005028bc4205,0x3480405030000000,0x140802130201008,0x98177969b4da405,0x160b5d0100804,0x80007010141805,0x1444050d8145e07,0x15a405030180a05,0xc2102800562b,0x885622158140c21,0x3484005028304c26,0x18562b13819a406,0xa21028300a00,0x145e0e028180a21,0x144205028981405,0x144221028845e05,0x144205108ac4221,0x140a0510814422f,0x14420510814565e,0x5e8442b028180a05,0x5f1a57b690985622,0x145e27158985627,0xbc0a0510814420c,0x145622028140a2b,0xac0a05028140b7d,0x840a05028ac562b,0x444205108344205,0xac442b110ac0a05,0x30562b130ac4c2b,0x9c402b028840a21,0x14422f0289c562b,0x144c2b468140a21,0x140c0502ad16805,0x180c065c2d56ab8,0x180a065c2e00c06,0x140c0502ad00ab4,0x2d00ab45c2d00ab4,0x140ab402ad14205,0x2d00ab402ae0bc05,0x15700502ae00a05,0x1570b8028140a05,0x140ab402ad00a05,0x2e170b55c2d57005,0x2d04cb85c0997026,0x2e16e205c0156805,0x2d00ab4508156eb8,0x140a265c0280a05,0xa05550080a02,0x80ad3000000005,0x1004260402010d2,0x2c0a05690180cd2,0x1432050002c0804,0x155407010000e02,0x140a05beb480a1b,0x14000500015a605,0x4005028984c26,0x280a05550280005,0x80e02028140a26,0x2004056986c0ad3,0x15a4060334c0408,0x14060b020101605,0x1c0403038080a0a,0x406056986c0ad3,0x34c0a05008040203,0x140005000140a05,0x4005028984c26,0xc0a03698280005,0x2c00406010180603,0x30000c06,0xcd202b480ad2,0x2004080108c0006,0x34c5006030305c2e,0x2c0804058180c06,0xe02030300c00,0x180c0a030280e02,0x2c00c00030000cd3,0x180c06170280c06,0x34c3606698080e02,0x81008013480a05,0x10080b030180cd3,0x1c040605018060b,0x34c36066981c0403,0x40201018040606,0xb84600030000cd2,0x19a62803018182e,0x34c0c00030000c06,0x2c06030180c0c03,0xc08033400c1603,0x1c060b0182c060b,0xc16030380c1603,0x2c06040180c1603,0x9aff7e021a0d004,0x14060b0589b002e,0xc07810282c3203,0x1a0080b020101626,0xc100302010d004,0x1a0060302020d004,0x2c0982058400804,0xc0c030582c1604,0xb80603c1818160c,0x10080305810080b,0xc0e040200c160b,0xc08040200c160a,0x16416040000c0000,0x2c000b02098060b,0x4e05068144e00,0x560c100801819,0x980c2b070184e0c,0x5f8140a130300027,0xc16590380c0a05,0x1438060301c381c,0x140a00af0700a2e,0x1a01059020180c00,0x1640a05020104c08,0x10082605e100603,0x148e470582d7404,0x98b205170184c06,0x11c5605158b85605,0x984d85130988e2b,0xac5627171645c59,0xacbc5e138997427,0x304e2615e184e0c,0xac1a0513814322b,0x3056110c89c4e05,0xac182b100ac402b,0x5fc4e8d15a344e26,0x730e050e0140a2b,0x140a27028140a35,0xd4382b238145627,0xacbc27af8143805,0x985c262f0140a05,0x1644c2b23e208e2b,0xac4c2b13e28b389,0x11c8e47028ac5e27,0x980a2602e2c4c2b,0xac578c158145627,0xac8e2b238ac0a05,0xac4c2bc68984c2b,0x9c4c2b158bc4e26,0x184cb8172dc0cb8,0x1432b82f1796e06,0x9970195b8157005,0x2e04cb8102e040b8,0x6016e0a5c0296e26,0x180a05030140ab8,0x2e00cb65c0985c26,0x997006170185c06,0x140a05028b96eb8,0x14381c5c2d80ab8,0x15705e5bd800a1c,0x2e16c055c1780a05,0x1570b7028980a26,0x2d970b65c0140ab8,0x99718e1309970b8,0x9970b85d2dc4cb8,0xb7]) n107_cfg n107_l7 n107_len7 rfl (by decide +kernel)
def n107_d8_5 : List (List Nat) := [[w6,w96,w122,w123,w152,w199,w214,w223],[w6,w21,w96,w123,w152,w199,w214,w223],[w6,w96,w123,w152,w199,w214,w234],[w6,w96,w123,w199,w214,w235],[w6,w96,w123,w152,w195,w199,w214,w223],[w6,w22,w96,w123,w152,w199,w214,w223],[w6,w17,w96,w123,w152,w199,w214],[w96,w123,w144,w152,w199,w214,w223],[w123,w144,w152,w199,w214,w223],[w56,w123,w152,w199,w214,w223],[w96,w123,w184,w199,w214,w223],[w67,w96,w123,w152,w199,w214,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l8_5 : LevelN true n107_T 8 n107_d8_5 :=
  levelStep_fast (nl := 199) (nx := n107_x7) (hintWords 512 7 [0x16416040000c0000,0x2c000b02098060b,0x804026000140a00,0x284c00050280026,0xc0e0302817020a,0xa0500584c207,0x20d0082c8100603,0x1640c062c8100826,0x1008041302c0a05,0x9b16591302c16aa,0x140a050180c0a26,0x9954261363c4c26,0xc1603018100603,0xc060a0180c0803,0xc40030000c0a03,0xc0600018280626,0xc06030280c0603,0x98061c0180c060b,0xc0c030200c1003,0x1008030180c0659,0xc06030582c0603,0xc0626130040603,0x6404c26028140605,0x1408040180c4c26,0x100804020100804,0x100804020100805,0x10080402010082e,0x100807020100804,0x140a05028440804,0x140a05020100804,0x140a05028780a05,0x1c0804038100804,0x140a04020100804,0x140a0502817182e,0x100a04028140a05,0x100804020100804,0x100804020100804,0x100804170b85c2e,0x100991020100804,0x2c08130982c0804,0x101604058101604,0x3c0982058101610,0x981031070100804,0x406208170206208,0x102608b10206208,0xb84d8dc284c1004,0x984d901363c4d8e,0xbb262ec90980804,0x10081317010082e,0x4623000000013,0x100003060a0500c,0x2c080a01828140b,0xb80006030001600,0x1c06060360c140a,0x180c00b18700e03,0xb8b2052c814b200,0xb8100404011742e,0x180603170bb242e,0xc0c0b020101606,0x100603172e80c03,0xc08030182c0603,0xc46030180c1403,0x18060c018a00600,0xc06030180c0003,0xc060b0180c0606,0xcb2030280c3803,0xc062e018100608,0x2c0603020100603,0x406030180c060b,0x64c5c2e5d0b85c59,0xc06060180c5c2e,0xc1204020100603,0xc3c040181c0804,0xc0804018100604,0xc08030200c0804,0x100604018280803,0xc0e04038100803,0x100804028100804,0x100804020100804,0xc1604020100804,0x1006040182c060b,0xc3c030580c1603,0x100804025900603,0x984c26130984c26,0x100804020980603,0xc062e0200c0604,0x140e07010140e2e,0x200407038080e02,0x1c0e02040080e02,0x180e07038080c07,0x1c054b0381c041f,0x8160703808be07,0x140e070102c0e07,0x80a07038080e02,0x140a05028080a05,0x140a05028140a05,0x1c0404010140a05,0x180e07038081002,0x80c070381c040d,0x280e07016500e07,0x1c0e020581c0e02,0x2004080101c0404,0x201002040081002,0x180c06030201602,0x2c160b030180c06,0x1418050381c0a0b,0x7c0c05088300a08,0x1416052f8143205,0x180e08038200a19,0x1f2a070f8180e11,0x300e0b0382c0e5f,0x201808060200c08,0x30101f06658100b,0x181806058181806,0x406c1905e5cbe0b,0x30381b061ac321c,0x70200c0e1ac380c,0x6c381b0e040be5f,0x64220c060646c0c,0x64be5f0c830d619,0x30180c1b0646c19,0x6c181b0617c180c,0x30be0c0d9ac1814,0x17c361c06070185f,0x20102004064be1e,0x205008060201008,0x1a0101b0417c101b,0x44180c040201808,0x17c4019060385020,0x441820341a03220,0x30100c040541808,0x233268cc020d008,0x1a0d00c14030500c,0x70be5f341a03628,0x28be5f0397c0e5f,0x17cbe052f8141406,0x30105f0417c080c,0x280c8d050141804,0x30180d0617c1806,0x10be042f82cbe0c,0x3032190c864165f,0x30140a06031c0e0,0x612f2e12f828145f,0x17c180c0c86418e1,0x28325f06064140a,0x6432190c97cbe0a,0x28140c06028140c,0x381c00ccd380185f,0x234180a46828180a,0x28be0a06028180a,0x145f]) n107_cfg n107_l7 n107_len7 rfl (by decide +kernel)
def n107_d8_6 : List (List Nat) := [[w96,w123,w152,w199,w214,w223,w232],[w96,w123,w152,w199,w214,w232],[w65,w96,w117,w152,w199,w214,w223],[w96,w117,w152,w199,w214,w223,w234],[w96,w117,w123,w199,w214,w223,w235],[w17,w96,w117,w123,w152,w199,w214,w223],[w96,w117,w123,w144,w152,w214,w223],[w117,w123,w144,w152,w214,w223],[w56,w96,w117,w123,w152,w214,w223],[w56,w117,w123,w152,w214,w223],[w96,w117,w123,w184,w214,w223],[w96,w117,w123,w152,w214,w219,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l8_6 : LevelN true n107_T 8 n107_d8_6 :=
  levelStep_fast (nl := 199) (nx := n107_x7) (hintWords 512 7 [0x10080400178bc00,0x17c3c00170b80004,0x1008040f0003c5f,0x1c081c000780004,0x800038000804,0x4c00000980004,0x32002f000bc00,0x640026000100004,0xa00020000800,0x100804020000804,0x133604020100800,0x100004001e80804,0x100804cc0100804,0x17c005f00010000f,0x100004000101800,0x1018003d0105c00,0x18000400010000d,0x100804022e80004,0x100804ce000be00,0x640804000280004,0x10d068020644c26,0x17cbe1e060b85c0c,0x1a0081e020103d66,0x1e83219088300868,0x1032192f97c320c,0x10d004340104c04,0x133a04021a00868,0x30be0c2f830087a,0x133c7a170100811,0x180a0602814be04,0xa04005050281405,0x64140502a745005,0x17c4606028141c06,0x14325e0297c325f,0x17cbe5f0288cbc2e,0x17c4605100153a05,0x17c0a05700280a05,0x144c052f0141405,0x14be9d1197d3a23,0x28140a0508c0a05,0x17cbc232f97c465f,0x8c4c0a10028be23,0x813a20050293a20,0x28be0a100553b9f,0x178465f05234148d,0x178bc0a2f88c4c0a,0x100220500028be0a,0x5647028ac0011,0x14002e170140a40,0xad740002b980a40,0xac0c2b000005c2b,0xac0011238000c00,0x1cc0002814002e,0x2e0002c00e6,0x5c6e0004c16ba,0x11c002b1591c8e2b,0xb85600238ac8e2b,0xac502b000005c2b,0x5ce6088005000,0xb8005e000b9cc11,0x1785c0015800f42b,0xac002b030005c00,0xac5600070b80c00,0x5c2b15e800000,0x20661b000643200,0x28330d8bf2c33,0xcc0020948800008,0x1c28070a05e00,0x2e8016741a0c5e33,0x8040b2006144c26,0x804000140a000b2,0x20cd4003520c6600,0x66c08330002c019a,0x260b5d0000800,0x100198020cc4013,0xa040000984c66b2,0x4000070a01c00,0x19f100004033,0xa04000000b8002e,0x385033000805000,0xbc00070a06600,0x2c8005e000980026,0x1c28100004020,0x816400d089906ba,0x144c0c060310620,0x17c0204000103805,0x3000010217c09a2,0xb80a2b02864002b,0x560c100801800,0x980c2b070184c0c,0x28140000030005f,0x78be1bcb97c165f,0x17c5c2e2f8644c0b,0x1a0be04050284cba,0x178bc040217cd068,0x10be012f804025f,0x11c8e130097c0804,0x17cbc2e05064145e,0x11c5647158ac565f,0x234be26136844c26,0xbc2b15978be8d,0x14180502800140a,0x140a0510e8c2205,0x840a05950144221,0x140a05108440a21,0x1442e802814420c,0x84be05028869a05,0x61c0a0510ba40a05,0xd40a05030140a21,0x441822088881805,0x4422272f830be0c,0x144205028444e0c,0x141c21028841a21,0x144405028140a05,0x140a05028142205,0x300a05088140a05,0x140a21100140a21,0x14428d0281443a4,0x844c0502884bc05,0x884e22060881805,0x698be27113a019a5,0x68c22110f87c3227,0x30220c06044180c,0x3022110617c185f,0x7c0b2a028142211,0x142219740141805,0x674e052f8142219,0x141805088675005,0x3a40a5f02ea40ae8,0x3a0185f060175405,0x3a5d0e8066add00c,0x14180c0617f585f,0x146a050c8640a05,0x3832350c8140a0d,0x30401c100f0180c,0x234be8d2f8d4380c,0x704c3c2f0735a35,0x140a0c061787826,0x640a0c028174611,0x146c05958d86a05,0xd40a0c060443235,0x146a1c060146a1c,0xd439690297cbe5f,0x645e051a8705e05,0x30181106030381c,0x100185f0617c1835,0xf00a0c178f01811,0x17c0a110c8147819,0x1003240028675c05,0xf0183c0617c1805,0x100be3c1e0d4182f,0x4ac6c1908e8c225f,0x306a35060443236,0xd45e35d797cbe35,0x44180c359ac322f,0x17c185f06044180c,0x30222f06044220c,0x44320c08865e836,0x6c46c19d8064be5f,0x3d0185f060d82219,0xbc5ef4066c9e80c,0x4422110617f665f,0x64412d100641811,0x17e9c0c100801811,0x65f188bd3e2d45f,0x17c18150a8301c0e,0x44181108830be0c,0x301c200b0801811,0x6768202f8802219,0x801820088676a20,0x6dc19b610030400c,0x17c185fdc17df020,0x4b832190617cbe5f,0x312090060643219,0x286a8d46828148d,0x5edf60546a341405,0x30180a05029f789,0x234180c2f830185f,0x234be8d46a34180a,0x30be5f0617cbe0c,0x651a0c0c8652019,0x2351a8d05028228d,0x280a0a07234328d,0x64320d468151a8d,0x28140c0c86433b9,0x30148d05030188d,0x24019ba48030408d,0x234148d060301490,0x991a8d051791a0a,0x11a0a]) n107_cfg n107_l7 n107_len7 rfl (by decide +kernel)
def n107_d8_7 : List (List Nat) := [[w67,w96,w117,w123,w152,w214,w223],[w96,w117,w123,w152,w214,w223,w232],[w96,w117,w123,w152,w214,w232],[w68,w96,w117,w123,w152,w214],[w96,w117,w122,w152,w214,w223],[w65,w96,w117,w152,w214,w223],[w96,w117,w152,w214,w223,w234],[w9,w96,w117,w152,w214,w223],[w96,w117,w123,w214,w223,w235],[w96,w117,w123,w152,w214,w223,w242],[w17,w96,w117,w123,w152,w214,w223],[w25,w96,w123,w214,w223,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l8_7 : LevelN true n107_T 8 n107_d8_7 :=
  levelStep_fast (nl := 199) (nx := n107_x7) (hintWords 512 7 [0x17c0a5f0297c6a5f,0x64be5f46a351a5f,0x340a5f2f8151a0e,0x17c405f06030be5f,0x17c180c060301820,0x178be262f97cbe5e,0x64185f2f97cbe0c,0x40418190c8665e19,0x408be8d4697c1901,0x30325f2fc0b157c,0x30185f06030be0c,0x17c188d060311a8d,0x404320c2f97c185f,0x44be192f8303219,0x64325f2f97d1a8d,0x311a0c0c86433bb,0x406020cde404185f,0x4422004697d1a5f,0x1784c5e000002240,0x1005647238ac2200,0x9856b3005acbe5f,0xac6a00598004c2b,0xb80005000985605,0x9856000891c0026,0x17818002f800be00,0x1665e088001800,0x11c004723800bc5e,0x98bc002f044002b,0x37a2b130003200,0x640026000445619,0xac3200068ac0a00,0x11c564715814000e,0xaf7c26130ac1800,0x300026004104c0c,0x98182bdb098402b,0x17c56b3000800015,0xaf7e002f8004c2b,0x30008d00098568d,0x30221108844180c,0x302219134c04c19,0x5b0be5fa78320904,0x1e8f419e08984dc0,0x30220c06044180c,0x3166110897c185f,0x44320c088660826,0x6f44c19e1064be5f,0x410185f06098f419,0x7104d040670c4c0c,0xbcbc2f2f17c4c5f,0x179665e2f0456611,0x30bcb359030225e,0x4418b32f17cbd05,0x4c4bc19060445e11,0x305f0506044325e,0x1b8dc19b697cbe2f,0x30220c06044180c,0x660a5e0617c185f,0x178be5e088641811,0x44bf050617c19c5,0x71822192f8442211,0x2420d06480443211,0x62efb07b72351b50,0x38328d07064bf07,0x17c22902f8443a5f,0x44be112fa34228d,0x443a1908844be11,0x642290088678f06,0x4433c8088641a0d,0x419209046a352011,0x7291b078341921c9,0x141a05e58140a8d,0x142a2002f301a19,0x1780a1106864400d,0x69c0a5f2f0340bcd,0x1440051301761ae,0x980a5e02a340b51,0x544c20da080be05,0x7084c5e2fa351a5f,0x811a8d13714bc5f,0x178401513738405e,0x1035005202344c8d,0x1005647028ac0bb1,0xac56b32f0148005,0x14560d158140b8c,0x545647da91c57cf,0x6f4565edd8477211,0xac1aba06accbc2b,0xad662b1591c5647,0xac560d158ac5615,0x7401a5e158acbc15,0x34222b06834562b,0xacbc1115f44bc2b,0xac565e070ac1c5e,0x178222b158445712,0x641a0d15f48bc2b,0x11c5619089002211,0x17ade190c9005647,0x11c224715978562b,0x17832190c864222b,0x11c56112f0ac222b,0x44c56b3158ac8e2b,0x6945e5e158acbc2b,0x4d0402f19ec85fab,0x5c05f5517d0c6620,0x2c8bd8d13099665e,0xcc1c0e072c84020,0x9b7c262f6f067ba,0x2c841b6102c9665e,0x73840331072467d3,0x8040b32f2cc405e,0x2ccbc20ea883a820,0x8040b22f7584c26,0x17cbe5f0a8544cb2,0x1784c5e0c97cbe5f,0x2345647238ac3219,0x178562b2f234140a,0x2351a2b028ac6a8d,0x17c8e2b050281405,0x234140a4697c5647,0x234be5e1597c565e,0x17d1a0c15a34560c,0x23456472391c8e2b,0xacbc8d46828148d,0x234328d2f0ac562b,0x151a8d158145611,0xac8e2b238ac1a8d,0x30562b130ac4c2b,0x234402b060ad1a2b,0x291a0a468acbc8d,0x98568d130ad1a8d,0xac6a26028ac0a26,0x30be2615f5c4c0c,0xac0a5e08864562b,0x3056190c8340a2b,0x178182b100ac402b,0x698be8d468acbc5e,0x98bc192fecc81ac,0xac8e4715d10325e,0xad665eb8a351a40,0xac4c2e0c9784c2b,0x234be261591f7047,0x178562615978be8d,0xac8e472391c56b3,0x1784c5e46a379419,0x11c565e158ac562b,0x7584c26158ac8e2b,0xacbc5e130ac4c2b,0xa01c282f2351a8d,0xa01c280b0381c0e,0x80505e14098bc0e,0x2846620102845020,0x984cba2f5c94358,0xcd7220102e4bd8e,0x80bc202f0806620,0x99745e100804020,0x2e440205c97bb026,0x542a26]) n107_cfg n107_l7 n107_len7 rfl (by decide +kernel)
def n107_d8_8 : List (List Nat) := [[w25,w96,w123,w152,w214,w223,w242],[w17,w25,w96,w123,w152,w214,w223],[w64,w96,w123,w199,w214,w223,w235],[w96,w123,w146,w152,w199,w214,w223],[w96,w123,w187,w199,w214,w223],[w96,w123,w152,w199,w214,w223,w233],[w96,w122,w123,w199,w214,w223,w235],[w17,w96,w122,w123,w152,w199,w214,w223],[w78,w96,w123,w152,w199,w214,w223],[w96,w123,w199,w214,w220,w223,w235],[w96,w123,w152,w196,w214,w223],[w19,w96,w123,w152,w199,w214,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l8_8 : LevelN true n107_T 8 n107_d8_8 :=
  levelStep_fast (nl := 199) (nx := n107_x7) (hintWords 512 7 [0x234140a05028140a,0x28140a5c2d96cb8,0x18140a5c2e0140a,0x64140a032e014b8,0x2e16cb65c064bc5e,0x2e1705e05028140a,0x2970055c070145e,0x2970b65b2e00a0a,0x17970b82f028140a,0x2814b802ae0320a,0x2e170b65c2d97005,0x2e04cb85c0997026,0x2814205c029700a,0x28140a05029705e,0x980cb805099700a,0x99700605099702e,0x2e0382602ae00a26,0x6432055c014bc19,0x2e040b8102e04cb8,0x2814b82f178bc26,0x985c19170285c0a,0x28140a5c2d96cb8,0x178325e5c2e0140a,0x29170b65b2e0325e,0x2e170ba2f5cc140a,0x6570b65b2e0bc26,0x17970b82f178140a,0x9970b85b2e16cb8,0x1784cb8132e3b026,0xbc0a05029705e,0x6c6408000206420,0x581c20000804000,0x80d400350804000,0x1000040002c0116,0x820100001600,0xc84032000804004,0x2980028190006600,0x178645e000c90632,0x6420190800026,0x5020000800020,0x20190006433,0x806400001780020,0xa00028000c84000,0x4000000000000,0x4c5e2f1780020,0x30180c100804020,0x80e02038080a07,0x1c0402010080e07,0x5480e020301c0e02,0x81607038080e02,0x1c04050381c0407,0x140a020281c0e02,0x140bc6030140a02,0x140a05028140a05,0x80802028140a05,0x180e07010200407,0x1c0e020301c0e02,0x1c040a0381c040d,0x80807038081607,0x200408010200407,0x2c0408040081002,0x180c06030180c08,0x64160b0582c0c06,0x201008040204008,0x468101b040a01019,0x204008340203608,0x838e11088644008,0x46a3419088802228,0x205020341a03220,0x1a0111a040741028,0x4683208ed1a3b208,0x6c506834064511a,0xbc5e00468d068,0xb85c00020100804,0x78001e8ec743c00,0x103800000100804,0x100007000100807,0x3902e130000800,0x23a00130004c00,0x80000064005e,0x800020001200,0x100800020100005,0x100804020000804,0x7640804020100000,0x800078100804,0x80000064011d,0x800060005c00,0x100919000180004,0x100804068000004,0x804000280004,0x20001b55020661b,0x4623000000804000,0x4640174351a95400,0x80411e0063c4c26,0x6600351a8011e,0x804033000a00028,0x1000040002c0020,0x106620098001600,0x4c26338f01001d9,0xcc0000e48cc6600,0x1a8006a101a86600,0x4020,0x1b4006a000800020,0x4000000000000,0x3b626354640118,0x9a3c6a101aa3d1e,0x10c205028981e0f,0x14080d0c8040800,0x140200058000204,0x804c19000040a0d,0xa050004c20,0x2c360b0c8281400,0x10020113466ea09,0x100819341a0d019,0x4125e2f828145f,0x4c0219020100819,0x4125f0cf28be19,0x984ddb13098bc01,0x1c0e02000281400,0xc0e020280c0e02,0x1c04080101c0405,0x80c03038080802,0x280607010180607,0xc0e020480c0e02,0x8060b0181c0404,0x1c0402010140607,0x80602018081002,0xc040a0181c0403,0x1404020580c0e02,0x140a05028140405,0x140a050180c0a05,0x81002040080a05,0x81008010200403,0x180c0301818100b,0xc1603058180c06,0x1cc6483190c86432,0x6c643200804d432,0x41032350041001,0xc8400113178645e,0x80e632100806420,0xc8d40135080d432,0x80640135080646a,0x4e632100c84001,0x7b86a199cce601,0x38d428399a8026a,0x80e62000978e601,0x4d401351a80273,0x4d40135004d401,0x408010982cd401,0x80d40b00f74086a,0x80d401021a80801,0x300a0502814411f,0x141405060144005,0x980a5e028280a09,0x341805100141805,0x141209028341405,0x14bc052f0240a0a,0x28140c06028140c,0x801e0cee0801809,0x30140c05028140a,0x10080a04828120a,0x10bc01038100e01,0x2c0204020140204,0x40804020040804,0x100806008100804,0x41401020041801,0x1408040082c0204,0x100804020140a05,0x40209028280a5f,0x40804021780205,0x14bc5e020100804,0x14020104814bc0a,0x100a01020100801,0x100201020100804,0x1009dd020100801,0x41401008280801,0x40801008040804,0x1401]) n107_cfg n107_l7 n107_len7 rfl (by decide +kernel)
def n107_d8_9 : List (List Nat) := [[w96,w99,w123,w152,w199,w214,w223],[w96,w123,w152,w199,w214,w223,w224],[w21,w96,w123,w199,w214,w223,w235],[w96,w110,w123,w152,w199,w214,w223],[w96,w121,w123,w152,w214,w223],[w96,w123,w152,w199,w214,w223,w227],[w65,w96,w123,w199,w214,w223,w235],[w80,w96,w123,w152,w199,w214,w223],[w96,w123,w152,w197,w214,w223],[w96,w123,w152,w199,w209,w214,w223],[w96,w97,w123,w152,w199,w214,w223],[w96,w123,w152,w199,w206,w214,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l8_9 : LevelN true n107_T 8 n107_d8_9 :=
  levelStep_fast (nl := 199) (nx := n107_x7) (hintWords 512 7 [0xc04050181c0e02,0x200407010080e02,0x80c03038080602,0xc040a0181c0403,0x1406020580c0e02,0x80e020280c0e02,0x1c04080101c0404,0x80c03038080c03,0x280607010240607,0xc0e020580c0e02,0x80a050101c0404,0x140a05028140a05,0x140a05028140603,0x80602040081002,0x201602040200408,0x180c060300c0606,0x17800030580c1606,0x80402010005e,0x24020104800140a,0x40204020103c01,0x1c02040201c081c,0x4c00020000800,0x240201000004c00,0x40204000003201,0x140204000100019,0x40204000100800,0x13bc04020100204,0x100804008100204,0x40200020040804,0x28020002000020a,0x40800020001801,0x280201020040206,0x40801020041601,0x1a8d40102010020a,0x1a8001b350200208,0x1a80228001a80233,0x2c026a350046600,0x40801ef010d401,0x10d46a0084c166a,0x804000099a80801,0x4d400399cc0000,0x6404c2690004d401,0xcc0121100824201,0x4d400000cc0000,0x135080d46a,0x40020000800001,0x20000004e601,0x4026a009cc0073,0x4d401909a8026a,0x1c0e0207c7c4c6a,0x804050381c0407,0x80e02038080402,0x1c0e02038083207,0x1c0405038080e02,0x100e02038080a07,0x77c10070101c040f,0x1c0e020301c0e02,0x1c04190381c0406,0x2c0e07038081407,0x78008070381c0413,0x140405028080e02,0x140a0502f2c0c05,0x140a05028140a05,0x81002040080a05,0x81008010200408,0x180c0603018100b,0x2c160b058180c06,0x140a05028440a0c,0x16a605100141805,0x300a26029780a8d,0x30180d0c8140a0d,0x30be0c46830180c,0x144005061781826,0x1780a5e02a340a19,0x801820062341805,0x991a5e1005419e1,0x100805028140a8d,0x640a19028640804,0x100804020159e05,0x10080403810bc04,0x178bc04020100807,0x1780a5e2f0179a19,0x10080402b3c0a5e,0x10080b020140804,0x100804028100804,0x100804020100804,0x100804020100804,0x33c3204020100804,0x1008040201032cf,0x18080402010080c,0x10080402010bc04,0x28080402010085e,0x206420190100804,0x1a8d4320d8c81032,0xc81c28100804032,0x8041e1198804020,0x1064041002c6433,0xc80820100c81620,0xc86432190804004,0x1a864ae19380646d,0xc84c5e19178bc32,0x67c4020190806420,0x8040321008065ce,0x80d420351a86420,0xc84032100c84032,0x178bc5e369a8d46d,0x178bc2010080405e,0x80d42035098bc6a,0x1c0e0210178406a,0xe02028000e02,0x78810070101c0405,0x81e04038080e02,0x180007010180007,0x1c0e020501c0e02,0x4408070001c041e,0x8000b038000e02,0x1c0402010140e07,0x80e02000081002,0x80e000101c0407,0x1404020201c0e07,0x39e06028000400,0xa00028000a00,0x200400000000005,0x81002040080002,0x180000058081004,0xc00,0x140a05028000804,0xb80a0c021a00a04,0x10bc052f8143c05,0x300868028100a04,0x143205068640a0d,0x100a04021780a5f,0x1a008680a8102268,0x5408b302010d004,0x10185f0617c1804,0x10085e3d1780811,0x14080002814005e,0x2e028000868,0x1c001c0f01c0a1c,0x12320002c740a1e,0x100005000032204,0x340000e86801a00,0xa00048001a00,0xa0500014000a,0xa05,0x20d004000000868,0x1e1502013c9e3,0x1a00804340100808,0x15024640800,0x18000c00018000c,0xc8023a00,0x1600020100800,0x10000a000100004,0x1c0e02000100804,0x80e02038080a07,0x80e02040080e02,0x1c0407010180e07,0x1c0e02038083207,0x1c0e020281c0404,0x1c04040101c0405,0x80c07038081002,0x780e07010180e07,0x1c0e020501c0e02,0x1c04040381c040b,0x180a05010140a02,0x140a05028140bd1,0x140804028140a05,0x81002040081002,0x101602040100408,0x100806030180c06,0x178bc0b020101606,0x64086834010bc5e,0x1cbc5e2f0643219,0x33d9e1903978325e,0x1a0085e02010bc19,0x17ba4192f1780868,0x33c165e2f178bc5e,0x178bc052f178bc05,0x10085e2f1799ecf,0x100868021a0085e,0x101068020101068,0x10bc04021a00868,0x1780c5e06178085e,0x659ecf0c818bc0c,0x1008042f010085e,0x33c080402010165e,0x33c080402010bc0a]) n107_cfg n107_l7 n107_len7 rfl (by decide +kernel)
def n107_d8_10 : List (List Nat) := [[w96,w123,w199,w214,w223,w235,w237],[w96,w123,w199,w214,w223,w235,w240],[w0,w96,w123,w199,w214,w223,w235],[w96,w123,w195,w199,w214,w223,w235],[w22,w96,w123,w199,w214,w223,w235],[w1,w96,w123,w199,w214,w223,w235],[w17,w96,w123,w199,w214,w235],[w96,w123,w199,w214,w223,w235,w243],[w2,w96,w123,w199,w214,w223,w235],[w96,w123,w152,w199,w202,w214,w223],[w96,w123,w152,w199,w214,w223,w241],[w17,w96,w123,w152,w195,w199,w214,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l8_10 : LevelN true n107_T 8 n107_d8_10 :=
  levelStep_fast (nl := 199) (nx := n107_x7) (hintWords 512 7 [0x20c008300c8c032,0x20c0083006c1060,0x100860098101004,0x100804040100860,0x804004041800860,0x806420190805832,0x100804020100832,0x1800860100100804,0xb0502c140800804,0x100804020100804,0x10c004300a00804,0x100804058105004,0x4c0804020100804,0x10086002183ca04,0x10080402010086a,0xc86432020100810,0xc81032040c81032,0x100804040106408,0x100804020200804,0x100804020101004,0x8065d4140804008,0xc84032100806420,0x104004020100804,0x104004020100804,0x100804140a05028,0xa00804020100804,0x100804f30105004,0x178080e020a00804,0x100804020100804,0x7a009e70204c0804,0x10d404020100804,0x1008040201009e9,0x100800020100922,0x100008020100008,0x100028000100020,0xd404020005000,0x540804007a80804,0x1008000100804,0x201008000201000,0x804020200008,0xa04000020100804,0x40001000001d5,0x800020,0x104004020100800,0x140005000,0x6c0004000100000,0x100804000100804,0x2c06600020100804,0x6ce6083986c0000,0x2c00073398001000,0xb85cba005d8e673,0x24828144900192,0x800033000800033,0xe000006600,0x1b40073,0x1a8d400920005000,0x10000b000a05073,0x1cc2600058000800,0xa0e613398100004,0x28399a8006a,0xe600398000000,0x1ce4800f58b8e6ba,0x1a8020c06030e628,0x4366a04004106a,0xcc006a00880006a,0x4d46a00838d400,0x1003ec021a8020b,0x1a8d4010982cd401,0xcc0013350100204,0x1a80073398000125,0xb85cba009a80201,0x24c28144980393,0x40000070000033,0x20000004d401,0x1a8026a004980028,0x40000009a85073,0x4d40139800e600,0x4d40135004d401,0x20080400030180c,0x800040100800,0x100020000100020,0x10006a020100028,0x101c0402003da04,0x8040000804,0x201008040001008,0x100004020101000,0x20000100804,0x4000100000020,0x100004000000000,0x140005000,0xa00804020100000,0x8040206c0004,0x100804020100804,0x10201e020782004,0xb8082e020980826,0x10080f0204c2613,0x7a8a26130781c04,0x5dcd46a0f5245c2e,0x9bada10f010081e,0x98d46aed89bb02e,0x1a8d5eb130100826,0x4c262e020105c2e,0x201008099a80804,0x41008040201008,0x100804040041001,0x200804020100801,0x100801020041004,0x804073398804008,0x10080135004026a,0x800804020100801,0x100801020044004,0x10027300804e620,0x100804020100204,0xa00804008100228,0x10020400804d401,0x4080102010086a,0x10020402010086a,0x100804020103004,0x101004020101004,0x800804020800804,0x100804140100804,0x100804098100828,0x20100802010080f,0x201008040201008,0x100804040101008,0x100804020200804,0x804020100804020,0x10080402080d46a,0x1a8d428020100804,0x100804020100828,0x1008040d8100804,0x1a80804020100804,0x1c0407020100804,0x80402010080a07,0x80e02038080c07,0x80e020501c0e07,0x140402038080e07,0x140a05028140405,0x1c0407010140e05,0x140a05028140a07,0x200408010140a05,0x80e02038080802,0x200408010200408,0x80c070402c0408,0x180c060381c0407,0x1c0c06030180c06,0x1c040a0381c040a,0x80807038081607,0x98000a050281407,0x804020100026,0x28140a05000140a,0x103800000100800,0x100007000100807,0x280000130000800,0xa000280000,0x3200130000004,0x100005000100004,0x804020100004,0x100000020100804,0x800020100804,0xa00028000a,0x800050000004,0x10080a000180004,0x100804050000004,0xb80804000280004,0x4623000700c06,0x100004060a0500c,0x40806020281401,0x181406008001600,0x281400000300001,0x2eaf00a05828145f,0x28be5e05028be2e,0x7ac5c2e34010d004,0x4140a008045c2e,0x28020a02010080a,0x28140005004020a,0]) n107_cfg n107_l7 n107_len7 rfl (by decide +kernel)
def n107_d8_11 : List (List Nat) := [[w96,w100,w123,w152,w199,w214,w223],[w96,w123,w152,w199,w214,w223,w225],[w81,w96,w123,w152,w199,w214,w223],[w96,w98,w123,w152,w199,w214,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l8_11 : LevelN true n107_T 8 n107_d8_11 :=
  levelStep_fast (nl := 199) (nx := n107_x7) (hintWords 512 7 [0xc0e020181c0e02,0x200407010080405,0x1c0403010180602,0xc040a0181c0403,0x1406020580c0e02,0x80e020280c0e02,0x1c04080101c0404,0x80c03038080c03,0x280607010240607,0xc0e020580c0e02,0x80a050101c0404,0x140a05028140a05,0x140a05028140603,0x80602040081002,0x201602040200408,0x180c060300c0606,0x9800030580c1606,0x804020100026,0x24020104800140a,0x40204020103c01,0x1c02040201c081c,0x4c00020000800,0x240201000004c00,0x44c01000100001,0x140204000100019,0x40204000100800,0x13d804020100204,0x100804008100204,0x40200020040804,0x4080000030020a,0x40800020001801,0x280201020040206,0x40801020041601,0x1c0e0202010020a,0xc0e020280c0e02,0x1c04080101c0405,0x80c03038080802,0x280607010180607,0xc0e020480c0e02,0x8060b0181c0404,0x200407010080403,0x80602018080602,0x1c0403010280607,0x80a05010080803,0x140a05028140a05,0x140804028140603,0x80602040081002,0x101602040100408,0x1008060300c0606,0x1c04030200c1606,0x80a07038080e07,0x1c04080101c0402,0x4041e038080e02,0x1c0e02038040e02,0x1c0405038080807,0x100e02038080a07,0x7b810070101c040f,0x1c0e020301c0e02,0x1c041e0081c0406,0x2c0e01038081401,0x81204038040e02,0x140a02028140407,0x40205028140a05,0x200401020100205,0x81002008081002,0x40c01058081004,0x40204020040c01,0x40201]) n107_cfg n107_l7 n107_len7 rfl (by decide +kernel)
def n107_d8 : List (List Nat) := (((n107_d8_0 ++ (n107_d8_1 ++ n107_d8_2)) ++ (n107_d8_3 ++ (n107_d8_4 ++ n107_d8_5))) ++ ((n107_d8_6 ++ (n107_d8_7 ++ n107_d8_8)) ++ (n107_d8_9 ++ (n107_d8_10 ++ n107_d8_11))))
theorem n107_l8 : LevelN true n107_T 8 n107_d8 := (LevelN_append (LevelN_append (LevelN_append n107_l8_0 (LevelN_append n107_l8_1 n107_l8_2)) (LevelN_append n107_l8_3 (LevelN_append n107_l8_4 n107_l8_5))) (LevelN_append (LevelN_append n107_l8_6 (LevelN_append n107_l8_7 n107_l8_8)) (LevelN_append n107_l8_9 (LevelN_append n107_l8_10 n107_l8_11))))
def n107_x8 := toC16 n107_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_len8 : 136 = n107_d8.length := by decide +kernel
def n107_d9_0 : List (List Nat) := [[w87,w96,w123,w152,w199,w214,w223],[w96,w123,w148,w152,w199,w214,w223],[w55,w96,w123,w152,w199,w214,w223],[w71,w96,w123,w152,w199,w214,w223],[w92,w96,w123,w152,w199,w214,w223],[w75,w96,w123,w152,w199,w214,w223],[w94,w96,w123,w152,w199,w214,w223],[w96,w123,w152,w199,w214,w216,w223],[w20,w96,w123,w152,w199,w214,w223],[w76,w96,w123,w152,w199,w214,w223],[w96,w123,w152,w199,w214,w223,w231],[w6,w96,w123,w152,w199,w214,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l9_0 : LevelN true n107_T 9 n107_d9_0 :=
  levelStep_fast (nl := 136) (nx := n107_x8) (hintWords 512 7 [0x642210028341a05,0x3c0a100c8400a0f,0x141c19070142019,0x243209028403211,0x642805098665005,0x141a100284c0a10,0x1438050e0400a0d,0x640a1c028700a19,0x1432050e0143805,0x443205088640a19,0x1432050c8143205,0x74321c0e0640a19,0x74281b0e86c3219,0x6432190c8643610,0x643c190d870321c,0x340e0d028342005,0x1c1007040342207,0x400e1f0307c0e06,0x1c16070581c2007,0x141005100341a05,0x340c05954a41a0d,0x2c0a0d028341a05,0x340e0f04014bc05,0x441a060681c2a08,0x381c0d030340f2b,0x341207960341a07,0x340e13058340e09,0x1810260681e5a0b,0x201608130204c08,0x440c11040544d2e,0x981606130181606,0x340a10068141626,0x340a15100340a0d,0x381a1c068141e20,0x4bc220d0e0340a0e,0x341205048341a05,0x340a142f0340b30,0x141a0506814265e,0x700a20028981a10,0x14380535870d605,0x800a26029780a1c,0x700a0d068144005,0x1780a0d028340a0d,0x804c2013014bc05,0x50405e100984026,0x70221c088802a26,0x984c5e2f0984c5e,0x402005068340e5e,0x1e626c088201e07,0x440e0e078441011,0x1c22060701c1c06,0x4c83209038243211,0x1e69330882c2607,0x400a7b098441611,0x1c100d080141a07,0x400e06038180e08,0x1c16070581c3207,0x442219028200a19,0x642205088180b35,0x143205058143205,0x64101d040181019,0x20d81d9b0201608,0x640c0b030640c19,0x380c0b9b8641606,0x34180d03040180e,0x301c06078302206,0x301c100303c0c0e,0x4e00c09060240c10,0x18200c0a018260c,0x1818060e0183213,0x380c0e070180c1c,0x700c5f030702006,0x30321d060183806,0x64180e03018220c,0x6c321e0c864be5f,0x30be0c060180c0c,0x6c1c0c0a06c181b,0x300c0c030300c0c,0x380e5f0f17c3606,0x340e0d028440e0e,0x1c1c080781c2205,0x1c1c100303c100e,0x4e4be0903824be11,0x2c22079d02c2607,0x1c10070281c0a13,0x181c07080180e08,0x2c0e5f038701c0e,0x1410050601c1607,0x640a0e03014220c,0x14320505814be05,0x30100c04018100c,0x201c0c9d8201608,0x300c0b030300c0c,0x24120b9e17c1606,0x34380d080403809,0x40201b078702210,0x381e10078403888,0x701c1c07070201c,0x6c261c090402011,0x4038130d8403814,0x4038100d870201c,0x40121c0e070380f,0x6c3810080241209,0x6c360f0d8403814,0x5027e1c0e4fa7a0f,0x783c1ba10241341,0x241e1b0e0701e1b,0x401e140d83c1e09,0x70361c04826861b,0x14121e0486c381e,0x1c10070401c0a07,0x242009038180e06,0x2424070481c120a,0x200a190382c0e0b,0x168a0602d10be05,0x1c2205028280a09,0x14160d028240e09,0x2410060417c0a19,0x38120f040201408,0x241e080481c1207,0x201e0fa38201746,0x1c2206030280c0a,0x18160e030240e09,0x281609048280c5f,0x1cf6130482c1409,0x240f49a40241609,0x341209050401209,0x24120a08824120a,0x24140f04824140f,0x28220a048281c0a,0x282809048281209,0x6438100c84c1209,0x28145f078701e1c,0x40120905024125f,0x3c321b0e06c3809,0x52c140aa517c1e19,0x78320905028125f,0x24be0a0517c3619,0x3c280f07824140a,0x17c140a050281e0f,0x28120a04828be0a,0x340a11038241207,0x201e07088141a07,0x440e0f040480e12,0x4022060701c1c06,0x1e980b0981c2010,0x1c0a070284c174d,0x180e12040480e08,0x240e100801c0c07,0x2e9c07058242009,0x5400a080283c0f4f,0x16a605a90180b51,0x3c0b540282c0a09,0x201208078200c08,0x558101207d54100b,0x1aae06058181206,0x140e0505d60120b,0x1c0c070401c0807,0x1c36070a06c0e06,0x1c200409840174e,0x200a040984c0e13,0x16b60602d6ab204,0x10080b02d740b5c,0x440e0d038500a05,0x101004040101a05,0x102804020200808,0x1da807078100814,0x1abe06af050080f,0x1c280603010080b,0x10160e030440e0e,0x1c12070a06c1604,0x2c201002024374d,0x101a0b080102613,0x40080f02044160d,0x2c2004078102004,0x40081105838080e,0x12c00b04810120b,0x101626058702810,0x2c5c0b0e010d068,0x2e9e0b0e02c201c,0x1026d6058400813,0xb84d62b0810d068,0x2c4d65135904d63,0x1a0081405812cc04,0x10d00434010d004,0x102004b38502004,0x10162eb48bad010,0x5a808040a02c1604,11]) n107_cfg n107_l8 n107_len8 rfl (by decide +kernel)
def n107_d9_1 : List (List Nat) := [[w96,w117,w123,w152,w199,w214,w223],[w96,w117,w123,w152,w214,w223],[w25,w96,w123,w152,w214,w223],[w64,w96,w123,w152,w199,w214,w223],[w96,w122,w123,w152,w199,w214,w223],[w96,w123,w152,w199,w214,w220,w223],[w21,w96,w123,w152,w199,w214,w223],[w65,w96,w123,w152,w199,w214,w223],[w96,w123,w152,w199,w214,w223,w234],[w9,w96,w123,w152,w199,w214,w223],[w96,w123,w199,w214,w223,w235],[w96,w123,w152,w195,w199,w214,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l9_1 : LevelN true n107_T 9 n107_d9_1 :=
  levelStep_fast (nl := 136) (nx := n107_x8) (hintWords 512 7 [0x46d811b5844200c,0x343211065b42210,0x381c0c088641b29,0x381c0e07044180c,0x2eaa05f2fcf4220c,0x301c0e0caeac359,0x38196e07044180f,0x341a0c0703c1c0c,0x17c120c0497c220c,0x5c6e0110884c196f,0x30f61308ae8220c,0x34320c070641c0d,0x34180e07038320e,0x66e4192f97c2219,0x54180d08866e60d,0x301c0c0a8301c0c,0x32e80e06038185f,0x301c5f088301c0e,0x381c1106038be11,0x5d4beba07038220c,0x46f378bbdd8225f,0x566a1106ca81a11,0x54695449f0542c16,0x381c0e59d8ab4b3,0x442c1508de82c15,0x46fd7d08df0237b,0x582a1606856feb3,0x6041a1106e00220d,0x541b8308e081a11,0x5708160a8582a16,0x396786c2acc2c16,0x542c0e070381c0e,0x381c0e070541c0e,0x341a11070381c0e,0x5167e15070382a11,0x557563adaeaa54b,0x34220d088342a0d,0x541c15068441aba,0x381c15c38382a0e,0x141a055d62710ba,0x340a10028340aa5,0x340a15060340a0d,0x142c0e068301e0c,0x294be0902824be0d,0x1781a05529781a05,0x440a05068140a13,0x380a0c028800a0c,0x14bc052f8168005,0x54400d028300a26,0x34320d028341805,0x340a5f02844320e,0x300a112f0340a5e,0x80182006030180c,0x30401506628400c,0x17818260617c185f,0x4420192f098be5e,0x3432110c840238b,0x641f178b83c320d,0x54c1209a08663118,0x2412098cd92b919,0x671917088741e19,0x44320e078441e11,0x642219070641c19,0x671a11098641a0d,0x34320d0c84c2211,0x443219c00442219,0x241209068242219,0x641a19068641a19,0x3c1209078641e1d,0x662f1707e3a2e0f,0x46033180c8641209,0x140a0504e3c1319,0x14be05100144c05,0x140a0a028240a0a,0x6400a09028240a10,0x800a20028980a5e,0x141a0a02834be05,0x240a09050241a09,0x14bc052f0241a05,0x28140910028145f,0x240a090283c1209,0x3c4d91101781e09,0x44140a050281420,0x281205048172409,0x28be0a2f038120e,0x28120a04824120a,0x172609048142609,0x241594048241409,0x241411048242009,0x281e09048281e09,0x441409050381409,0x654120905024120a,0x341a1909824120a,0x28be0f0783c1e19,0x480120a05024be0a,0x34320d0cc82cb5d,0x24be1105028225f,0x64120d048241409,0x17c140a2f834320d,0x6581e0f048281409,0x28140a0503c1e0f,0x2414090517c145f,0x340b97028340a0a,0x340a09048142005,0x141e20068142a20,0x340a0e07034320d,0x441a19cc0441a19,0x1781a05cc9781a05,0x144c05028140a13,0x5080ae0028640a20,0x144c052f0141205,0x5c81a19028800a20,0x641a05068640b81,0x178120d048240a0d,0x804c200c814bc05,0x668405e100241226,0x6412090c8802a26,0x98125e2f0644c5e,0x140805028140a09,0x780a2e028780868,0x10087b2f0143c05,0x101a04080140b66,0x10d0050266c0a0d,0x345c05c15cc1a0d,0x1780a0d028341a05,0x141a0506810260d,0x10d004340101a0d,0x10f604021a00868,0x101a04078100815,0xb8222e08854080d,0xb8f45e021e8085e,0x34080d026701a11,0x10085e070341c2e,0x340809026741a5e,0x40080d08810120d,0x178205e088133c5e,0x124404078102613,0x38bc110203c0811,0x1782204089781c04,0x34099f2f0240809,0x1a008192f178320d,0x78322e170640868,0x17808042f5503219,0x442219021a0d004,0x64225e08864bd83,0x3408132f178325e,0x1a008680204c1a5e,0x1ec080434010d004,0x6432190c8124404,0x10085e2f010085e,0x3829360a4b8285e,0x4eaa14a3852760e,0x6802613b3850287b,0x61c1c0ec25d02614,0x1ec279acb6471d8a,0x68c27a2d084c267b,0x39740e0983b480e,0x1ecf613076941c13,0x4f51a70984f4c7b,0x6422110c8381c0e,0x28200c060381c0c,0x2818110604015a9,0x2eaac0a0550c180a,0x30321d062ead15e,0x30220a06828220c,0x301c0a05044180d,0x6422190c8281419,0x3c140e0503c18ba,0x30180a050301c0c,0x33460e0603c140a,0x381409048281c0e,0x4419aa0504c180e,0x24140907028260a,0x2e8140c050301c0a,0x2b560a]) n107_cfg n107_l8 n107_len8 rfl (by decide +kernel)
def n107_d9_2 : List (List Nat) := [[w22,w96,w123,w152,w199,w214,w223],[w16,w96,w123,w152,w199,w214,w223],[w96,w123,w152,w199,w214,w223,w242],[w17,w96,w123,w152,w199,w214,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l9_2 : LevelN true n107_T 9 n107_d9_2 :=
  levelStep_fast (nl := 136) (nx := n107_x8) (hintWords 512 7 [0x24120ad6024120a,0x24140d048241410,0x281e0c048282209,0x281c090503c1809,0x2b5a09048281209,0x6422110c84c1209,0x28140c0603c1e0c,0x57d740905028120c,0x301819078317569,0x28120c070281411,0x31741908864120a,0x24140a06030140a,0x281e0f066901e0c,0x30120e050241409,0x28120a04828180a,0x7822045d0782004,0x34080d0c84408ba,0x101c04078117419,0x101c130603c080e,0x2e8be0902024be11,0x644c260c8381c04,0xb85c0c021a0d004,0x103d572f97c3c0c,0x300868340103c04,0x17c320c070643211,0x104c0402064325f,0x1a00868021a00868,0x30080e022e80804,0x3808130617c185f,0x17c0804098381c2e,0x1a0d0040c8984c19,0x28125f05028be04,0x243c0402078120a,0x6b81209020240810,0x2b0a5f021a0d004,0x24140a0497f100a,0x102209130100819,0x1a0080d048240809,0x10d00434010d004,0x3c080407810f604,0x281e04048101204,0x2808042f828140a,0x28120404810220a,0x28120409824120e,0x243004048241409,0x7a9a04d78782004,0x34080d130440810,0x103004078102226,0x385c110203c0818,0x4c2613088b81c04,0x4dc4c260f0241204,0xb85c1e021a0d004,0x1ec3d58048243d3c,0x1a0d0040f5a80804,0x9b122e1361aea04,0x10082613024138f,0x1a00868021a00826,0x698f61802010d004,0x2413ab0c0103004,0x4c262e020105c2e,0x127048241204]) n107_cfg n107_l8 n107_len8 rfl (by decide +kernel)
def n107_d9 : List (List Nat) := (n107_d9_0 ++ (n107_d9_1 ++ n107_d9_2))
theorem n107_l9 : LevelN true n107_T 9 n107_d9 := (LevelN_append n107_l9_0 (LevelN_append n107_l9_1 n107_l9_2))
def n107_x9 := toC16 n107_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_len9 : 28 = n107_d9.length := by decide +kernel
def n107_d10_0 : List (List Nat) := [[w96,w123,w152,w199,w214,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_l10_0 : LevelN true n107_T 10 n107_d10_0 :=
  levelStep_fast (nl := 28) (nx := n107_x9) (hintWords 512 7 [0x5c2e0e95caa5328,0x4be5d2d0703a580e,0x38f733991ee6330,0x381d359a0382e17,0x1ee773a9cce26f36,0x381c0e071ee7b3c,0x4f82e0e0b8382e0e,0x3a800e9f85c2e0e,0x50e847b075041c7b,0x7b]) n107_cfg n107_l9 n107_len9 rfl (by decide +kernel)
def n107_d10 : List (List Nat) := n107_d10_0
theorem n107_l10 : LevelN true n107_T 10 n107_d10 := n107_l10_0
def n107_x10 := toC16 n107_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_len10 : 1 = n107_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n107_L : LowN true n107_R n107_T 11 :=
  lowSearch n107_B n107_l10 (by decide +kernel)


def raw : Nat := 17197615300816744949
def wit : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 0]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [4, 13]⟩, ⟨.not, [15]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n107_T) (V := 13) (p0 := 0) (p1 := 1) (p2 := 5) (p3 := 15)
    (by decide +kernel) (by decide +kernel) n107_B n107_L h hlt

end PEqualNP.Outside.V_meta_127484__k13

theorem PEqualNP.Outside.V_meta_127484__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17197615300816744949 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17197615300816744949 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127484__k13.upper, PEqualNP.Outside.V_meta_127484__k13.lower⟩
