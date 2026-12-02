import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127772__k13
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


def w0 : Nat := 0xeaeaeaea

def w1 : Nat := 0xfaaafaaa

def w2 : Nat := 0xfafafafa

def w3 : Nat := 0xc0c00000c0c

def w4 : Nat := 0xaaaa0000aaaa

def w5 : Nat := 0xcccc0000cccc

def w6 : Nat := 0xeeee0000eeee

def w7 : Nat := 0xf0f00000f0f0

def w8 : Nat := 0xfcfc0000fcfc

def w9 : Nat := 0xff000000ff00

def w10 : Nat := 0xffcc0000ffcc

def w11 : Nat := 0xaa00aa00aa00aa

def w12 : Nat := 0xcc00c000cc00c0

def w13 : Nat := 0xcc00c0ccccc0c0

def w14 : Nat := 0xcc00cc00cc00cc

def w15 : Nat := 0xcc00cccccccccc

def w16 : Nat := 0xf000f000f000f0

def w17 : Nat := 0xfc00f000fc00f0

def w18 : Nat := 0xff00f000ff00f0

def w19 : Nat := 0xff00ff00000000

def w20 : Nat := 0x500050005000500

def w21 : Nat := 0xa0a0a0a0a0a0a0a

def w22 : Nat := 0xaaa0aaa0aaa0aaa

def w23 : Nat := 0xace0aca0ace0aca

def w24 : Nat := 0xc000c000c000c00

def w25 : Nat := 0xc0c0c0c0c0c0c0c

def w26 : Nat := 0xccc0ccc00cc00cc

def w27 : Nat := 0xe0a0a0a0e0a0a0a

def w28 : Nat := 0xe0a0e0a0e0a0e0a

def w29 : Nat := 0xe0e0a0a0e0e0a0a

def w30 : Nat := 0xe0e0e0e0e0e0e0e

def w31 : Nat := 0xf000f000f000f00

def w32 : Nat := 0xf000f00ff00ff00

def w33 : Nat := 0xf0a0f0a0f0a0f0a

def w34 : Nat := 0xf0f00000f0f0000

def w35 : Nat := 0xf0f0f0f00000000

def w36 : Nat := 0x2020202020202020

def w37 : Nat := 0x2222222222222222

def w38 : Nat := 0x22222a2a22222a2a

def w39 : Nat := 0x22aa2aaa22aa2aaa

def w40 : Nat := 0x22ee22ee22ee22ee

def w41 : Nat := 0x22ee2aea22ee2aea

def w42 : Nat := 0x2a2a2a2a2a2a2a2a

def w43 : Nat := 0x3030303030303030

def w44 : Nat := 0x3300330033003300

def w45 : Nat := 0x33003f0033003f00

def w46 : Nat := 0x33003f00ff00ff00

def w47 : Nat := 0x3333303033333030

def w48 : Nat := 0x3333333300000000

def w49 : Nat := 0x33333f3f00000000

def w50 : Nat := 0x33aa3faa33aa3faa

def w51 : Nat := 0x33cc3fc033cc3fc0

def w52 : Nat := 0x33ff30f033ff30f0

def w53 : Nat := 0x33ff33ff00000000

def w54 : Nat := 0x3b0a3f0a3b0a3f0a

def w55 : Nat := 0x3f003f003f003f00

def w56 : Nat := 0x3f2a3f2a3f2a3f2a

def w57 : Nat := 0x4444404044444040

def w58 : Nat := 0x44444040ccccc0c0

def w59 : Nat := 0x4444444444444444

def w60 : Nat := 0x44cc40c044cc40c0

def w61 : Nat := 0x44cc44cc44cc44cc

def w62 : Nat := 0x4c4c4c4c4c4c4c4c

def w63 : Nat := 0x5050505050505050

def w64 : Nat := 0x50f050f050f050f0

def w65 : Nat := 0x5500550055005500

def w66 : Nat := 0x55005500ff00ff00

def w67 : Nat := 0x55445540ffccffc0

def w68 : Nat := 0x5550555055505550

def w69 : Nat := 0x5555505055555050

def w70 : Nat := 0x55555050fffff0f0

def w71 : Nat := 0x5555550055555500

def w72 : Nat := 0x5555555500000000

def w73 : Nat := 0x5f005f005f005f00

def w74 : Nat := 0x7700770077007700

def w75 : Nat := 0x77007f0077007f00

def w76 : Nat := 0x8888808088888080

def w77 : Nat := 0x88888080ccccc0c0

def w78 : Nat := 0x8888888888888888

def w79 : Nat := 0x88888888cccccccc

def w80 : Nat := 0x88aa88aa88aa88aa

def w81 : Nat := 0x88cc80c088cc80c0

def w82 : Nat := 0x88cc88cc88cc88cc

def w83 : Nat := 0x8a8a8a8a8a8a8a8a

def w84 : Nat := 0xa0a0a0a0a0a0a0a0

def w85 : Nat := 0xa0aaa0aaa0aaa0aa

def w86 : Nat := 0xa0f0a0f0a0f0a0f0

def w87 : Nat := 0xa2a2a2a2a2a2a2a2

def w88 : Nat := 0xa8a8a8a8a8a8a8a8

def w89 : Nat := 0xaa00aa00aa00aa00

def w90 : Nat := 0xaa00aa00ff00ff00

def w91 : Nat := 0xaa88aa88aa88aa88

def w92 : Nat := 0xaaaa0000aaaa0000

def w93 : Nat := 0xaaaa00aaaaaa00aa

def w94 : Nat := 0xaaaaa0a0aaaaa0a0

def w95 : Nat := 0xaaaaaaaa00000000

def w96 : Nat := 0xaaaaaaaaaaaaaaaa

def w97 : Nat := 0xaaaafafaaaaafafa

def w98 : Nat := 0xaaaaffaaaaaaffaa

def w99 : Nat := 0xaaeeaaea00cc00c0

def w100 : Nat := 0xaaeeaaeeaaeeaaee

def w101 : Nat := 0xaafaaafaaafaaafa

def w102 : Nat := 0xaf00af00af00af00

def w103 : Nat := 0xafaaafaaafaaafaa

def w104 : Nat := 0xb0b0b0b0b0b0b0b0

def w105 : Nat := 0xbb00bf00bb00bf00

def w106 : Nat := 0xbbaabfaa33003f00

def w107 : Nat := 0xc0c0c0c0c0c0c0c0

def w108 : Nat := 0xc0c0c0c0cccccccc

def w109 : Nat := 0xc0c0ccccc0c0cccc

def w110 : Nat := 0xc0c4c0c4c0c4c0c4

def w111 : Nat := 0xc0ccc0ccc0ccc0cc

def w112 : Nat := 0xc0f0c0f0c0f0c0f0

def w113 : Nat := 0xc4c0c4c0c4c0c4c0

def w114 : Nat := 0xc8c8c8c8c8c8c8c8

def w115 : Nat := 0xcc00c000cc00c000

def w116 : Nat := 0xcc00c000ccccc0c0

def w117 : Nat := 0xcc00c000ff00ff00

def w118 : Nat := 0xcc00cc00cc00cc00

def w119 : Nat := 0xcc00cc00cccccccc

def w120 : Nat := 0xcc00cc00ff00ff00

def w121 : Nat := 0xcc00cc0ccc00cc0c

def w122 : Nat := 0xcc44c040cc44c040

def w123 : Nat := 0xcc44cc44cc44cc44

def w124 : Nat := 0xcc88c080cc88c080

def w125 : Nat := 0xcc88cc88cc88cc88

def w126 : Nat := 0xccc0ccc0ccc0ccc0

def w127 : Nat := 0xcccc0000cccc0000

def w128 : Nat := 0xcccc00cccccc00cc

def w129 : Nat := 0xcccc8888cccc8888

def w130 : Nat := 0xccccc0c000000000

def w131 : Nat := 0xccccc0c0ccccc0c0

def w132 : Nat := 0xcccccc00cccccc00

def w133 : Nat := 0xcccccccc00000000

def w134 : Nat := 0xcccccccccccccccc

def w135 : Nat := 0xcceec0eacceec0ea

def w136 : Nat := 0xcceecceecceeccee

def w137 : Nat := 0xce0aca0ace0aca0a

def w138 : Nat := 0xcececececececece

def w139 : Nat := 0xcf00cf00cf00cf00

def w140 : Nat := 0xcfcccfcccfcccfcc

def w141 : Nat := 0xcfcfcfcf00000000

def w142 : Nat := 0xd0d0d0d0d0d0d0d0

def w143 : Nat := 0xd5c0d5c0d5c0d5c0

def w144 : Nat := 0xdcdcdcdcdcdcdcdc

def w145 : Nat := 0xdd00d500dd00d500

def w146 : Nat := 0xdd00dd00dd00dd00

def w147 : Nat := 0xdd44d540dd44d540

def w148 : Nat := 0xe0e0e0e0e0e0e0e0

def w149 : Nat := 0xeac0eac0eac0eac0

def w150 : Nat := 0xeaeaeaea00000000

def w151 : Nat := 0xeaeaeaeaeaeaeaea

def w152 : Nat := 0xecececececececec

def w153 : Nat := 0xee00ea00ee00ea00

def w154 : Nat := 0xee00ee00ee00ee00

def w155 : Nat := 0xeeaaeaaa00000000

def w156 : Nat := 0xeeaaeaaacc00c000

def w157 : Nat := 0xeeaaeaaaeeaaeaaa

def w158 : Nat := 0xeeaaeeaa00000000

def w159 : Nat := 0xeeaaeeaaeeaaeeaa

def w160 : Nat := 0xeecceecceecceecc

def w161 : Nat := 0xeeeeeaea00000000

def w162 : Nat := 0xeeeeeaeaeeeeeaea

def w163 : Nat := 0xeeeeeeee00000000

def w164 : Nat := 0xeeeeeeeeeeeeeeee

def w165 : Nat := 0xf000f000f000f000

def w166 : Nat := 0xf000f000ff00ff00

def w167 : Nat := 0xf0f0f0f000000000

def w168 : Nat := 0xf0f0f0f0f0f0f0f0

def w169 : Nat := 0xf0f0fcfcf0f0fcfc

def w170 : Nat := 0xf0faf0faf0faf0fa

def w171 : Nat := 0xf0fcf0fcf0fcf0fc

def w172 : Nat := 0xf0fff0fff0f0f0f0

def w173 : Nat := 0xf2f2f2f2f2f2f2f2

def w174 : Nat := 0xf500f500f500f500

def w175 : Nat := 0xf5c4f5c0f5c4f5c0

def w176 : Nat := 0xf5f0f5f0f5f0f5f0

def w177 : Nat := 0xf5f5f5f5f0f0f0f0

def w178 : Nat := 0xf8f8f8f8f8f8f8f8

def w179 : Nat := 0xfa00fa00fa00fa00

def w180 : Nat := 0xfaaafaaa00000000

def w181 : Nat := 0xfaaafaaafaaafaaa

def w182 : Nat := 0xfaaafaaaffaaffaa

def w183 : Nat := 0xfaf0faf0faf0faf0

def w184 : Nat := 0xfafafafa00000000

def w185 : Nat := 0xfafafafaf0f0f0f0

def w186 : Nat := 0xfafafafafafafafa

def w187 : Nat := 0xfc00f000fc00f000

def w188 : Nat := 0xfc00fc00fc00fc00

def w189 : Nat := 0xfcccfcccfcccfccc

def w190 : Nat := 0xfcf0fcf0fcf0fcf0

def w191 : Nat := 0xfcfcf0f0fcfcf0f0

def w192 : Nat := 0xfcfcfcfcfcfcfcfc

def w193 : Nat := 0xfeaafaaafeaafaaa

def w194 : Nat := 0xff000000ff000000

def w195 : Nat := 0xff000f00ff000f00

def w196 : Nat := 0xff005500ff005500

def w197 : Nat := 0xff00aa00ff00aa00

def w198 : Nat := 0xff00cc00ff00cc00

def w199 : Nat := 0xff00f000ff00f000

def w200 : Nat := 0xff00ff0000000000

def w201 : Nat := 0xff00ff00ff00ff00

def w202 : Nat := 0xff0cff0cff0cff0c

def w203 : Nat := 0xff0fff0f00000000

def w204 : Nat := 0xff22ff22ff22ff22

def w205 : Nat := 0xff22ff2aff22ff2a

def w206 : Nat := 0xff55f050ff55f050

def w207 : Nat := 0xffaaffaa00000000

def w208 : Nat := 0xffaaffaaffaaffaa

def w209 : Nat := 0xffccffc0ffccffc0

def w210 : Nat := 0xffccffccffccffcc

def w211 : Nat := 0xfff0fff0f0f0f0f0

def w212 : Nat := 0xfff0fff0fff0fff0

def w213 : Nat := 0xffff0000ffff0000

def w214 : Nat := 0xffff00aaffff00aa

def w215 : Nat := 0xffff00f0ffff00f0

def w216 : Nat := 0xffff2222ffff2222

def w217 : Nat := 0xffff3030ffff3030

def w218 : Nat := 0xffff3300ffff3300

def w219 : Nat := 0xffff3333ffff0000

def w220 : Nat := 0xffff5050ffff5050

def w221 : Nat := 0xffffa0a0ffffa0a0

def w222 : Nat := 0xffffaa00ffffaa00

def w223 : Nat := 0xffffaaaaffff0000

def w224 : Nat := 0xffffaaaaffffaaaa

def w225 : Nat := 0xffffc0c0ffffc0c0

def w226 : Nat := 0xffffcc00ffffcc00

def w227 : Nat := 0xffffccccffffcccc

def w228 : Nat := 0xfffff000fffff000

def w229 : Nat := 0xfffff0f0ffff0000

def w230 : Nat := 0xfffff0f0fffff0f0

def w231 : Nat := 0xffffff00ffffff00

def w232 : Nat := 0xffffffff00000000

def n2_T : Nat := 0x6a6a6a6a6a6a6a6a
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := []
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by simp [n2_Z]
def n2_C : List (Nat × List (Nat × Nat × Nat)) := []
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t :=
  mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [2,8,32,64]
def n2_QM : List Nat := [1,4,16,0x80]
def n2_C16 := toC16 n2_t.cuts
def n2_K16 := toC16 (n2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 0 0 15 4 4 16 0x1111 0xffff n2_PM n2_QM n2_C16 n2_K16 := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_d1_0 : List (List Nat) := [[w96,w107]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l1_0 : LevelN true n2_T 1 n2_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n2_cfg (LevelN_nil true n2_T 0) rfl rfl (by decide +kernel)
def n2_d1 : List (List Nat) := n2_d1_0
theorem n2_l1 : LevelN true n2_T 1 n2_d1 := n2_l1_0
def n2_x1 := toC16 n2_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len1 : 1 = n2_d1.length := by decide +kernel
def n2_d2_0 : List (List Nat) := [[w96,w107,w134],[w96,w107],[w25,w96,w134]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l2_0 : LevelN true n2_T 2 n2_d2_0 :=
  levelStep_fast (nl := 1) (nx := n2_x1) (hintWords 2 64 [0]) n2_cfg n2_l1 n2_len1 rfl (by decide +kernel)
def n2_d2 : List (List Nat) := n2_d2_0
theorem n2_l2 : LevelN true n2_T 2 n2_d2 := n2_l2_0
def n2_x2 := toC16 n2_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len2 : 3 = n2_d2.length := by decide +kernel
def n2_d3_0 : List (List Nat) := [[w96,w134,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_0 : LevelN true n2_T 3 n2_d3_0 :=
  levelStep_fast (nl := 3) (nx := n2_x2) (hintWords 8 21 [0x5458]) n2_cfg n2_l2 n2_len2 rfl (by decide +kernel)
def n2_d3 : List (List Nat) := n2_d3_0
theorem n2_l3 : LevelN true n2_T 3 n2_d3 := n2_l3_0
def n2_x3 := toC16 n2_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len3 : 1 = n2_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 4 :=
  lowSearch n2_B n2_l3 (by decide +kernel)

def n4_T : Nat := 0x6e6e6e6e6e6e6e6e
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := []
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by simp [n4_Z]
def n4_C : List (Nat × List (Nat × Nat × Nat)) := []
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t :=
  mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [2,4,8,32,64]
def n4_QM : List Nat := [1,16,0x80]
def n4_C16 := toC16 n4_t.cuts
def n4_K16 := toC16 (n4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 0 0 7 5 3 8 0x1249 0x7fff n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_d1_0 : List (List Nat) := [[w87,w134]]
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
def n4_d2_0 : List (List Nat) := [[w84,w96,w134],[w21,w96,w134]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l2_0 : LevelN true n4_T 2 n4_d2_0 :=
  levelStep_fast (nl := 1) (nx := n4_x1) (hintWords 2 64 [1]) n4_cfg n4_l1 n4_len1 rfl (by decide +kernel)
def n4_d2 : List (List Nat) := n4_d2_0
theorem n4_l2 : LevelN true n4_T 2 n4_d2 := n4_l2_0
def n4_x2 := toC16 n4_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len2 : 2 = n4_d2.length := by decide +kernel
def n4_d3_0 : List (List Nat) := [[w96,w134,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l3_0 : LevelN true n4_T 3 n4_d3_0 :=
  levelStep_fast (nl := 2) (nx := n4_x2) (hintWords 4 32 [0xe4]) n4_cfg n4_l2 n4_len2 rfl (by decide +kernel)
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

def n7_T : Nat := 0x6aea6aea6aea6aea
def n7_R : List Nat := [0,1,2,3]
def n7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,7,15)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s0 : SliceProp true n7_R n7_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n7_B n4_B n4_L (by decide +kernel)
def n7_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by
  simp only [n7_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n7_s0
def n7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[],[1,3,5,6,7,9,11,13,14],[0,2,4,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [2,8,32,64,0x80,0x200,0x800,0x2000,0x4000]
def n7_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x8000]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_d4_0 : List (List Nat) := [[w96,w134,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l4_0 : LevelN true n7_T 4 n7_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x118000011]) n7_cfg (LevelN_nil true n7_T 3) rfl rfl (by decide +kernel)
def n7_d4 : List (List Nat) := n7_d4_0
theorem n7_l4 : LevelN true n7_T 4 n7_d4 := n7_l4_0
def n7_x4 := toC16 n7_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len4 : 1 = n7_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 5 :=
  lowSearch n7_B n7_l4 (by decide +kernel)

def n9_T : Nat := 0xbcbcbcbcbcbcbcbc
def n9_R : List Nat := [0,1,2]
def n9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := []
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by simp [n9_Z]
def n9_C : List (Nat × List (Nat × Nat × Nat)) := []
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [4,8,16,32,0x80]
def n9_QM : List Nat := [1,2,64]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 0 0 7 5 3 8 0x1249 0x7fff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_d1_0 : List (List Nat) := [[w62,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l1_0 : LevelN true n9_T 1 n9_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n9_cfg (LevelN_nil true n9_T 0) rfl rfl (by decide +kernel)
def n9_d1 : List (List Nat) := n9_d1_0
theorem n9_l1 : LevelN true n9_T 1 n9_d1 := n9_l1_0
def n9_x1 := toC16 n9_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len1 : 1 = n9_d1.length := by decide +kernel
def n9_d2_0 : List (List Nat) := [[w78,w134,w168],[w59,w134,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l2_0 : LevelN true n9_T 2 n9_d2_0 :=
  levelStep_fast (nl := 1) (nx := n9_x1) (hintWords 2 64 [1]) n9_cfg n9_l1 n9_len1 rfl (by decide +kernel)
def n9_d2 : List (List Nat) := n9_d2_0
theorem n9_l2 : LevelN true n9_T 2 n9_d2 := n9_l2_0
def n9_x2 := toC16 n9_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len2 : 2 = n9_d2.length := by decide +kernel
def n9_d3_0 : List (List Nat) := [[w96,w134,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3_0 : LevelN true n9_T 3 n9_d3_0 :=
  levelStep_fast (nl := 2) (nx := n9_x2) (hintWords 4 32 [0xe4]) n9_cfg n9_l2 n9_len2 rfl (by decide +kernel)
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

def n11_T : Nat := 0x2ff02ff02ff02ff0
def n11_R : List Nat := [0,1,2,3]
def n11_E : List (Nat × Nat × Nat) := [(0,12,13),(1,13,15),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s0 : SliceProp true n11_R n11_T (0xaaaa,4,[2,3,1],false) :=
  mkSlice (w := 1) n11_B n4_B n4_L (by decide +kernel)
def n11_Z : List SliceD := [(0xaaaa,4,[2,3,1],false)]
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by
  simp only [n11_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n11_s0
def n11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[],[4,5,6,7,8,9,10,11,13],[0,1,2,3,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t :=
  mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x400,0x800,0x2000]
def n11_QM : List Nat := [1,2,4,8,0x1000,0x4000,0x8000]
def n11_C16 := toC16 n11_t.cuts
def n11_K16 := toC16 (n11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n11_PM n11_QM n11_C16 n11_K16 := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_d4_0 : List (List Nat) := [[w96,w134,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l4_0 : LevelN true n11_T 4 n11_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n11_cfg (LevelN_nil true n11_T 3) rfl rfl (by decide +kernel)
def n11_d4 : List (List Nat) := n11_d4_0
theorem n11_l4 : LevelN true n11_T 4 n11_d4 := n11_l4_0
def n11_x4 := toC16 n11_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len4 : 1 = n11_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 5 :=
  lowSearch n11_B n11_l4 (by decide +kernel)

def n14_T : Nat := 0xbebebebebebebebe
def n14_R : List Nat := [0,1,2]
def n14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := []
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by simp [n14_Z]
def n14_C : List (Nat × List (Nat × Nat × Nat)) := []
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[],[1]],[1,2,3,4,5,7],[0,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [2,4,8,16,32,0x80]
def n14_QM : List Nat := [1,64]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 0 0 3 6 2 4 0x555 0xfff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_d1_0 : List (List Nat) := [[w59,w186]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l1_0 : LevelN true n14_T 1 n14_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n14_cfg (LevelN_nil true n14_T 0) rfl rfl (by decide +kernel)
def n14_d1 : List (List Nat) := n14_d1_0
theorem n14_l1 : LevelN true n14_T 1 n14_d1 := n14_l1_0
def n14_x1 := toC16 n14_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len1 : 1 = n14_d1.length := by decide +kernel
def n14_d2_0 : List (List Nat) := [[w96,w134,w186],[w59,w96,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l2_0 : LevelN true n14_T 2 n14_d2_0 :=
  levelStep_fast (nl := 1) (nx := n14_x1) (hintWords 2 64 [0]) n14_cfg n14_l1 n14_len1 rfl (by decide +kernel)
def n14_d2 : List (List Nat) := n14_d2_0
theorem n14_l2 : LevelN true n14_T 2 n14_d2 := n14_l2_0
def n14_x2 := toC16 n14_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len2 : 2 = n14_d2.length := by decide +kernel
def n14_d3_0 : List (List Nat) := [[w96,w134,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l3_0 : LevelN true n14_T 3 n14_d3_0 :=
  levelStep_fast (nl := 2) (nx := n14_x2) (hintWords 4 32 [0xc6]) n14_cfg n14_l2 n14_len2 rfl (by decide +kernel)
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

def n15_T : Nat := 0xbcecbcecbcecbcec
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s0 : SliceProp true n15_R n15_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n15_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s1 : SliceProp true n15_R n15_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n15_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s2 : SliceProp true n15_R n15_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n15_B n9_B n9_L (by decide +kernel)
def n15_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n15_s0
  · exact n15_s1
  · exact n15_s2
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[],[2,3,5,6,7,10,11,12,13,15],[0,1,4,8,9,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x1000,0x2000,0x8000]
def n15_QM : List Nat := [1,2,16,0x100,0x200,0x4000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 3 3 63 10 6 64 0x41041041041041 0xfffffffffffffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_d5_0 : List (List Nat) := [[w96,w134,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l5_0 : LevelN true n15_T 5 n15_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x800aa40095555]) n15_cfg (LevelN_nil true n15_T 4) rfl rfl (by decide +kernel)
def n15_d5 : List (List Nat) := n15_d5_0
theorem n15_l5 : LevelN true n15_T 5 n15_d5 := n15_l5_0
def n15_x5 := toC16 n15_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len5 : 1 = n15_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 6 :=
  lowSearch n15_B n15_l5 (by decide +kernel)

def n16_T : Nat := 0x1e1e1e1e1e1e1e1e
def n16_R : List Nat := [0,1,2]
def n16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := []
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by simp [n16_Z]
def n16_C : List (Nat × List (Nat × Nat × Nat)) := []
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [2,4,8,16]
def n16_QM : List Nat := [1,32,64,0x80]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 0 0 15 4 4 16 0x1111 0xffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_d1_0 : List (List Nat) := [[w164,w168]]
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
def n16_d2_0 : List (List Nat) := [[w96,w164,w168],[w164,w168],[w37,w134,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l2_0 : LevelN true n16_T 2 n16_d2_0 :=
  levelStep_fast (nl := 1) (nx := n16_x1) (hintWords 2 64 [0]) n16_cfg n16_l1 n16_len1 rfl (by decide +kernel)
def n16_d2 : List (List Nat) := n16_d2_0
theorem n16_l2 : LevelN true n16_T 2 n16_d2 := n16_l2_0
def n16_x2 := toC16 n16_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len2 : 3 = n16_d2.length := by decide +kernel
def n16_d3_0 : List (List Nat) := [[w96,w134,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3_0 : LevelN true n16_T 3 n16_d3_0 :=
  levelStep_fast (nl := 3) (nx := n16_x2) (hintWords 8 21 [0x5458]) n16_cfg n16_l2 n16_len2 rfl (by decide +kernel)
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

def n17_T : Nat := 0x1ef01ef01ef01ef0
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s0 : SliceProp true n17_R n17_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n17_B n16_B n16_L (by decide +kernel)
def n17_Z : List SliceD := [(0xff00,4,[0,1,2],false)]
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n17_s0
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[],[4,5,6,7,9,10,11,12],[0,1,2,3,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [16,32,64,0x80,0x200,0x400,0x800,0x1000]
def n17_QM : List Nat := [1,2,4,8,0x100,0x2000,0x4000,0x8000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_d4_0 : List (List Nat) := [[w96,w134,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l4_0 : LevelN true n17_T 4 n17_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x3fe40]) n17_cfg (LevelN_nil true n17_T 3) rfl rfl (by decide +kernel)
def n17_d4 : List (List Nat) := n17_d4_0
theorem n17_l4 : LevelN true n17_T 4 n17_d4 := n17_l4_0
def n17_x4 := toC16 n17_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len4 : 1 = n17_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 5 :=
  lowSearch n17_B n17_l4 (by decide +kernel)

def n18_T : Nat := 0xacacacacacacacac
def n18_R : List Nat := [0,1,2]
def n18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
def n18_Z : List SliceD := []
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by simp [n18_Z]
def n18_C : List (Nat × List (Nat × Nat × Nat)) := []
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [4,8,32,0x80]
def n18_QM : List Nat := [1,2,16,64]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 0 0 15 4 4 16 0x1111 0xffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_d2_0 : List (List Nat) := [[w96,w134,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l2_0 : LevelN true n18_T 2 n18_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n18_cfg (LevelN_nil true n18_T 1) rfl rfl (by decide +kernel)
def n18_d2 : List (List Nat) := n18_d2_0
theorem n18_l2 : LevelN true n18_T 2 n18_d2 := n18_l2_0
def n18_x2 := toC16 n18_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len2 : 1 = n18_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 3 :=
  lowSearch n18_B n18_l2 (by decide +kernel)

def n19_T : Nat := 0x88a088a088a088a0
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := []
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by simp [n19_Z]
def n19_C : List (Nat × List (Nat × Nat × Nat)) := []
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [32,0x80,0x800,0x8000]
def n19_QM : List Nat := [1,2,4,8,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_d3_0 : List (List Nat) := [[w96,w134,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l3_0 : LevelN true n19_T 3 n19_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n19_cfg (LevelN_nil true n19_T 2) rfl rfl (by decide +kernel)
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

def n20_T : Nat := 0x1bee1bee1bee1bee
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s0 : SliceProp true n20_R n20_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n20_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s1 : SliceProp true n20_R n20_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n20_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s2 : SliceProp true n20_R n20_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n20_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s3 : SliceProp true n20_R n20_T (0xff00,3,[2,1,0],true) :=
  mkSlice (w := 8) n20_B n18_B n18_L (by decide +kernel)
def n20_Z : List SliceD := [(0x3333,4,[0,3,2],false),(0xf0f,4,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,3,[2,1,0],true)]
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n20_s0
  · exact n20_s1
  · exact n20_s2
  · exact n20_s3
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[(1,0,1)]),(2,[(1,0,1)]),(1,[(3,0,2),(1,0,1)]),(2,[]),(1,[]),(1,[(3,0,2)])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[[]],[1,2,3,5,6,7,8,9,11,12],[0,4,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [2,4,8,32,64,0x80,0x100,0x200,0x800,0x1000]
def n20_QM : List Nat := [1,16,0x400,0x2000,0x4000,0x8000]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 8 8 63 10 6 64 0x41041041041041 0xfffffffffffffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_d3_0 : List (List Nat) := [[w89,w164,w168,w201],[w65,w164,w168,w201],[w96,w160,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l3_0 : LevelN true n20_T 3 n20_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x11b]) n20_cfg (LevelN_nil true n20_T 2) rfl rfl (by decide +kernel)
def n20_d3 : List (List Nat) := n20_d3_0
theorem n20_l3 : LevelN true n20_T 3 n20_d3 := n20_l3_0
def n20_x3 := toC16 n20_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len3 : 3 = n20_d3.length := by decide +kernel
def n20_d4_0 : List (List Nat) := [[w96,w164,w168,w201],[w89,w96,w134,w168,w201],[w65,w96,w134,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l4_0 : LevelN true n20_T 4 n20_d4_0 :=
  levelStep_fast (nl := 3) (nx := n20_x3) (hintWords 16 16 [0x60a3232983333200,0x796585]) n20_cfg n20_l3 n20_len3 rfl (by decide +kernel)
def n20_d4 : List (List Nat) := n20_d4_0
theorem n20_l4 : LevelN true n20_T 4 n20_d4 := n20_l4_0
def n20_x4 := toC16 n20_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len4 : 3 = n20_d4.length := by decide +kernel
def n20_d5_0 : List (List Nat) := [[w96,w134,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l5_0 : LevelN true n20_T 5 n20_d5_0 :=
  levelStep_fast (nl := 3) (nx := n20_x4) (hintWords 16 16 [0xa119555565000800,0x55116501100000]) n20_cfg n20_l4 n20_len4 rfl (by decide +kernel)
def n20_d5 : List (List Nat) := n20_d5_0
theorem n20_l5 : LevelN true n20_T 5 n20_d5 := n20_l5_0
def n20_x5 := toC16 n20_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len5 : 1 = n20_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 6 :=
  lowSearch n20_B n20_l5 (by decide +kernel)

def n21_T : Nat := 0x1beeff001beeff00
def n21_R : List Nat := [0,1,2,3,4]
def n21_E : List (Nat × Nat × Nat) := [(0,16,17),(1,16,18),(2,25,29),(3,0,8),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s0 : SliceProp true n21_R n21_T (0x5050505,4,[3,1,4],false) :=
  mkSlice (w := 0) n21_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s1 : SliceProp true n21_R n21_T (0x22222222,4,[3,4,2],false) :=
  mkSlice (w := 1) n21_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s2 : SliceProp true n21_R n21_T (0x33333333,5,[3,0,4,2],false) :=
  mkSlice (w := 0) n21_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s3 : SliceProp true n21_R n21_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n21_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s4 : SliceProp true n21_R n21_T (0xf0f0f0f,6,[0,3,4,1],false) :=
  mkSlice (w := 0) n21_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s5 : SliceProp true n21_R n21_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n21_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s6 : SliceProp true n21_R n21_T (0xff00ff00,4,[4,2,1,0],true) :=
  mkSlice (w := 8) n21_B n19_B n19_L (by decide +kernel)
def n21_Z : List SliceD := [(0x5050505,4,[3,1,4],false),(0x22222222,4,[3,4,2],false),(0x33333333,5,[3,0,4,2],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,6,[0,3,4,1],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff00,4,[4,2,1,0],true)]
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n21_s0
  · exact n21_s1
  · exact n21_s2
  · exact n21_s3
  · exact n21_s4
  · exact n21_s5
  · exact n21_s6
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(6,[]),(1,[]),(0,[]),(3,[]),(5,[]),(4,[(0,1,2)]),(4,[(2,1,2)])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[],[8,9,10,11,12,13,14,15,17,18,19,21,22,23,24,25,27,28],[0,1,2,3,4,5,6,7,16,20,26,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x8000000,0x10000000]
def n21_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x10000,0x100000,0x4000000,0x20000000,0x40000000,0x80000000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 8 8 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_d6_0 : List (List Nat) := [[w96,w134,w168,w201,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l6_0 : LevelN true n21_T 6 n21_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x249a44a492480080,0x5a4bb00000240002,0xf3adb5d]) n21_cfg (LevelN_nil true n21_T 5) rfl rfl (by decide +kernel)
def n21_d6 : List (List Nat) := n21_d6_0
theorem n21_l6 : LevelN true n21_T 6 n21_d6 := n21_l6_0
def n21_x6 := toC16 n21_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len6 : 1 = n21_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 7 :=
  lowSearch n21_B n21_l6 (by decide +kernel)

def n25_T : Nat := 0x8e8e8e8e8e8e8e8e
def n25_R : List Nat := [0,1,2]
def n25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := []
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by simp [n25_Z]
def n25_C : List (Nat × List (Nat × Nat × Nat)) := []
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [2,4,8,0x80]
def n25_QM : List Nat := [1,16,32,64]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 0 0 15 4 4 16 0x1111 0xffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_d3_0 : List (List Nat) := [[w96,w134,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l3_0 : LevelN true n25_T 3 n25_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n25_cfg (LevelN_nil true n25_T 2) rfl rfl (by decide +kernel)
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

def n26_T : Nat := 0x88ea88ea88ea88ea
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s0 : SliceProp true n26_R n26_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n26_B n25_B n25_L (by decide +kernel)
def n26_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n26_s0
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[1,3,5,6,7,11,15],[0,2,4,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [2,8,32,64,0x80,0x800,0x8000]
def n26_QM : List Nat := [1,4,16,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_d4_0 : List (List Nat) := [[w96,w134,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4_0 : LevelN true n26_T 4 n26_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n26_cfg (LevelN_nil true n26_T 3) rfl rfl (by decide +kernel)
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

def n28_T : Nat := 0x80ea80ea80ea80ea
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s0 : SliceProp true n28_R n28_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n28_B n25_B n25_L (by decide +kernel)
def n28_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n28_s0
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[1,3,5,6,7,15],[0,2,4,8,9,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [2,8,32,64,0x80,0x8000]
def n28_QM : List Nat := [1,4,16,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_d4_0 : List (List Nat) := [[w96,w134,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l4_0 : LevelN true n28_T 4 n28_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n28_cfg (LevelN_nil true n28_T 3) rfl rfl (by decide +kernel)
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

def n31_T : Nat := 0x2e2e2e2e2e2e2e2e
def n31_R : List Nat := [0,1,2]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := []
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by simp [n31_Z]
def n31_C : List (Nat × List (Nat × Nat × Nat)) := []
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,4,8,32]
def n31_QM : List Nat := [1,16,64,0x80]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 0 0 15 4 4 16 0x1111 0xffff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_d2_0 : List (List Nat) := [[w96,w134,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l2_0 : LevelN true n31_T 2 n31_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n31_cfg (LevelN_nil true n31_T 1) rfl rfl (by decide +kernel)
def n31_d2 : List (List Nat) := n31_d2_0
theorem n31_l2 : LevelN true n31_T 2 n31_d2 := n31_l2_0
def n31_x2 := toC16 n31_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len2 : 1 = n31_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 3 :=
  lowSearch n31_B n31_l2 (by decide +kernel)

def n32_T : Nat := 0xacfcacfcacfcacfc
def n32_R : List Nat := [0,1,2,3]
def n32_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s0 : SliceProp true n32_R n32_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n32_B n31_B n31_L (by decide +kernel)
def n32_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n32_s0
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [4,8,16,32,64,0x80,0x400,0x800,0x2000,0x8000]
def n32_QM : List Nat := [1,2,0x100,0x200,0x1000,0x4000]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_d3_0 : List (List Nat) := [[w96,w134,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l3_0 : LevelN true n32_T 3 n32_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n32_cfg (LevelN_nil true n32_T 2) rfl rfl (by decide +kernel)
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

def n33_T : Nat := 0x3e3e3e3e3e3e3e3e
def n33_R : List Nat := [0,1,2]
def n33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
def n33_Z : List SliceD := []
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by simp [n33_Z]
def n33_C : List (Nat × List (Nat × Nat × Nat)) := []
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [2,4,8,16,32]
def n33_QM : List Nat := [1,64,0x80]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 0 0 7 5 3 8 0x1249 0x7fff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_d1_0 : List (List Nat) := [[w134,w173]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l1_0 : LevelN true n33_T 1 n33_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n33_cfg (LevelN_nil true n33_T 0) rfl rfl (by decide +kernel)
def n33_d1 : List (List Nat) := n33_d1_0
theorem n33_l1 : LevelN true n33_T 1 n33_d1 := n33_l1_0
def n33_x1 := toC16 n33_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len1 : 1 = n33_d1.length := by decide +kernel
def n33_d2_0 : List (List Nat) := [[w134,w164,w168],[w21,w134,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l2_0 : LevelN true n33_T 2 n33_d2_0 :=
  levelStep_fast (nl := 1) (nx := n33_x1) (hintWords 2 64 [1]) n33_cfg n33_l1 n33_len1 rfl (by decide +kernel)
def n33_d2 : List (List Nat) := n33_d2_0
theorem n33_l2 : LevelN true n33_T 2 n33_d2 := n33_l2_0
def n33_x2 := toC16 n33_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len2 : 2 = n33_d2.length := by decide +kernel
def n33_d3_0 : List (List Nat) := [[w96,w134,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l3_0 : LevelN true n33_T 3 n33_d3_0 :=
  levelStep_fast (nl := 2) (nx := n33_x2) (hintWords 4 32 [0x6c]) n33_cfg n33_l2 n33_len2 rfl (by decide +kernel)
def n33_d3 : List (List Nat) := n33_d3_0
theorem n33_l3 : LevelN true n33_T 3 n33_d3 := n33_l3_0
def n33_x3 := toC16 n33_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len3 : 1 = n33_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 4 :=
  lowSearch n33_B n33_l3 (by decide +kernel)

def n34_T : Nat := 0x606060606060606
def n34_R : List Nat := [0,1,2]
def n34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
def n34_Z : List SliceD := []
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by simp [n34_Z]
def n34_C : List (Nat × List (Nat × Nat × Nat)) := []
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [2,4]
def n34_QM : List Nat := [1,8,16,32,64,0x80]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 0 0 63 2 6 64 65 0xfff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_d1_0 : List (List Nat) := [[w186,w192],[w21,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l1_0 : LevelN true n34_T 1 n34_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n34_cfg (LevelN_nil true n34_T 0) rfl rfl (by decide +kernel)
def n34_d1 : List (List Nat) := n34_d1_0
theorem n34_l1 : LevelN true n34_T 1 n34_d1 := n34_l1_0
def n34_x1 := toC16 n34_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len1 : 2 = n34_d1.length := by decide +kernel
def n34_d2_0 : List (List Nat) := [[w96,w168,w192],[w21,w134,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l2_0 : LevelN true n34_T 2 n34_d2_0 :=
  levelStep_fast (nl := 2) (nx := n34_x1) (hintWords 2 64 [2]) n34_cfg n34_l1 n34_len1 rfl (by decide +kernel)
def n34_d2 : List (List Nat) := n34_d2_0
theorem n34_l2 : LevelN true n34_T 2 n34_d2 := n34_l2_0
def n34_x2 := toC16 n34_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len2 : 2 = n34_d2.length := by decide +kernel
def n34_d3_0 : List (List Nat) := [[w96,w134,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l3_0 : LevelN true n34_T 3 n34_d3_0 :=
  levelStep_fast (nl := 2) (nx := n34_x2) (hintWords 4 32 [0xc6]) n34_cfg n34_l2 n34_len2 rfl (by decide +kernel)
def n34_d3 : List (List Nat) := n34_d3_0
theorem n34_l3 : LevelN true n34_T 3 n34_d3 := n34_l3_0
def n34_x3 := toC16 n34_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len3 : 1 = n34_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 4 :=
  lowSearch n34_B n34_l3 (by decide +kernel)

def n35_T : Nat := 0x676067606760676
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n35_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s1 : SliceProp true n35_R n35_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n35_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s2 : SliceProp true n35_R n35_T (0xff,4,[2,0,1],false) :=
  mkSlice (w := 0) n35_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s3 : SliceProp true n35_R n35_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n35_B n34_B n34_L (by decide +kernel)
def n35_Z : List SliceD := [(0x5555,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xff,4,[2,0,1],false),(0xff00,4,[0,1,2],false)]
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n35_s0
  · exact n35_s1
  · exact n35_s2
  · exact n35_s3
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(1,[]),(2,[(1,0,1)]),(2,[]),(2,[(2,0,1),(1,2,3)]),(2,[(2,0,2)])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[[],[0]],[1,2,4,5,6,9,10],[0,3,7,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [2,4,16,32,64,0x200,0x400]
def n35_QM : List Nat := [1,8,0x80,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 7 7 511 7 9 512 0x40201008040201 0x7fffffffffffffff n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_d3_0 : List (List Nat) := [[w96,w144,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3_0 : LevelN true n35_T 3 n35_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [5]) n35_cfg (LevelN_nil true n35_T 2) rfl rfl (by decide +kernel)
def n35_d3 : List (List Nat) := n35_d3_0
theorem n35_l3 : LevelN true n35_T 3 n35_d3 := n35_l3_0
def n35_x3 := toC16 n35_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len3 : 1 = n35_d3.length := by decide +kernel
def n35_d4_0 : List (List Nat) := [[w96,w134,w164,w168,w201],[w96,w134,w168,w186,w201],[w43,w96,w134,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l4_0 : LevelN true n35_T 4 n35_d4_0 :=
  levelStep_fast (nl := 1) (nx := n35_x3) (hintWords 16 16 [0x6180431]) n35_cfg n35_l3 n35_len3 rfl (by decide +kernel)
def n35_d4 : List (List Nat) := n35_d4_0
theorem n35_l4 : LevelN true n35_T 4 n35_d4 := n35_l4_0
def n35_x4 := toC16 n35_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len4 : 3 = n35_d4.length := by decide +kernel
def n35_d5_0 : List (List Nat) := [[w96,w134,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l5_0 : LevelN true n35_T 5 n35_d5_0 :=
  levelStep_fast (nl := 3) (nx := n35_x4) (hintWords 16 16 [0x92b20101c1812171,0x400202]) n35_cfg n35_l4 n35_len4 rfl (by decide +kernel)
def n35_d5 : List (List Nat) := n35_d5_0
theorem n35_l5 : LevelN true n35_T 5 n35_d5 := n35_l5_0
def n35_x5 := toC16 n35_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len5 : 1 = n35_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 6 :=
  lowSearch n35_B n35_l5 (by decide +kernel)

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
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 0 0 31 3 5 32 0x421 0x7fff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_d1_0 : List (List Nat) := [[w96,w104],[w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l1_0 : LevelN true n37_T 1 n37_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n37_cfg (LevelN_nil true n37_T 0) rfl rfl (by decide +kernel)
def n37_d1 : List (List Nat) := n37_d1_0
theorem n37_l1 : LevelN true n37_T 1 n37_d1 := n37_l1_0
def n37_x1 := toC16 n37_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len1 : 2 = n37_d1.length := by decide +kernel
def n37_d2_0 : List (List Nat) := [[w96,w164,w168],[w59,w96,w168],[w96,w107,w168],[w43,w96,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l2_0 : LevelN true n37_T 2 n37_d2_0 :=
  levelStep_fast (nl := 2) (nx := n37_x1) (hintWords 2 64 [2]) n37_cfg n37_l1 n37_len1 rfl (by decide +kernel)
def n37_d2 : List (List Nat) := n37_d2_0
theorem n37_l2 : LevelN true n37_T 2 n37_d2 := n37_l2_0
def n37_x2 := toC16 n37_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len2 : 4 = n37_d2.length := by decide +kernel
def n37_d3_0 : List (List Nat) := [[w96,w134,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l3_0 : LevelN true n37_T 3 n37_d3_0 :=
  levelStep_fast (nl := 4) (nx := n37_x2) (hintWords 4 32 [0xe4]) n37_cfg n37_l2 n37_len2 rfl (by decide +kernel)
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

def n38_T : Nat := 0x1afe1afe1afe1afe
def n38_R : List Nat := [0,1,2,3]
def n38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0x5555,3,[2,1,3],false) :=
  mkSlice (w := 0) n38_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s1 : SliceProp true n38_R n38_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n38_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s2 : SliceProp true n38_R n38_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n38_B n37_B n37_L (by decide +kernel)
def n38_Z : List SliceD := [(0x5555,3,[2,1,3],false),(0x3333,4,[0,2,3],false),(0xff00,4,[0,1,2],false)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n38_s0
  · exact n38_s1
  · exact n38_s2
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(1,0,1)]),(2,[])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[[]],[1,2,3,4,5,6,7,9,11,12],[0,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x800,0x1000]
def n38_QM : List Nat := [1,0x100,0x400,0x2000,0x4000,0x8000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 4 4 63 10 6 64 0x41041041041041 0xfffffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_d3_0 : List (List Nat) := [[w164,w168,w186,w201],[w96,w154,w164,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l3_0 : LevelN true n38_T 3 n38_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n38_cfg (LevelN_nil true n38_T 2) rfl rfl (by decide +kernel)
def n38_d3 : List (List Nat) := n38_d3_0
theorem n38_l3 : LevelN true n38_T 3 n38_d3 := n38_l3_0
def n38_x3 := toC16 n38_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len3 : 2 = n38_d3.length := by decide +kernel
def n38_d4_0 : List (List Nat) := [[w96,w164,w168,w201],[w96,w134,w168,w186,w201],[w63,w96,w134,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4_0 : LevelN true n38_T 4 n38_d4_0 :=
  levelStep_fast (nl := 2) (nx := n38_x3) (hintWords 8 21 [0x4550108]) n38_cfg n38_l3 n38_len3 rfl (by decide +kernel)
def n38_d4 : List (List Nat) := n38_d4_0
theorem n38_l4 : LevelN true n38_T 4 n38_d4 := n38_l4_0
def n38_x4 := toC16 n38_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len4 : 3 = n38_d4.length := by decide +kernel
def n38_d5_0 : List (List Nat) := [[w96,w134,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5_0 : LevelN true n38_T 5 n38_d5_0 :=
  levelStep_fast (nl := 3) (nx := n38_x4) (hintWords 8 21 [0x1249258630a09108,0x36d9]) n38_cfg n38_l4 n38_len4 rfl (by decide +kernel)
def n38_d5 : List (List Nat) := n38_d5_0
theorem n38_l5 : LevelN true n38_T 5 n38_d5 := n38_l5_0
def n38_x5 := toC16 n38_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len5 : 1 = n38_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 6 :=
  lowSearch n38_B n38_l5 (by decide +kernel)

def n39_T : Nat := 0xaefeaefeaefeaefe
def n39_R : List Nat := [0,1,2,3]
def n39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
def n39_Z : List SliceD := []
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by simp [n39_Z]
def n39_C : List (Nat × List (Nat × Nat × Nat)) := []
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[],[1,2,3,4,5,6,7,9,10,11,13,15],[0,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x2000,0x8000]
def n39_QM : List Nat := [1,0x100,0x1000,0x4000]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_d3_0 : List (List Nat) := [[w96,w134,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l3_0 : LevelN true n39_T 3 n39_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n39_cfg (LevelN_nil true n39_T 2) rfl rfl (by decide +kernel)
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

def n40_T : Nat := 0xaaecaaecaaecaaec
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
def n40_Z : List SliceD := []
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by simp [n40_Z]
def n40_C : List (Nat × List (Nat × Nat × Nat)) := []
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [4,8,32,64,0x80,0x200,0x800,0x2000,0x8000]
def n40_QM : List Nat := [1,2,16,0x100,0x400,0x1000,0x4000]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_d3_0 : List (List Nat) := [[w96,w134,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l3_0 : LevelN true n40_T 3 n40_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n40_cfg (LevelN_nil true n40_T 2) rfl rfl (by decide +kernel)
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

def n41_T : Nat := 0xaffeaffeaffeaffe
def n41_R : List Nat := [0,1,2,3]
def n41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s0 : SliceProp true n41_R n41_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n41_B n33_B n33_L (by decide +kernel)
def n41_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n41_s0
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[],[1,2,3,4,5,6,7,8,9,10,11,13,15],[0,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [2,4,8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x2000,0x8000]
def n41_QM : List Nat := [1,0x1000,0x4000]
def n41_C16 := toC16 n41_t.cuts
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 5 5 7 13 3 8 0x1249249249 0x7fffffffff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_d4_0 : List (List Nat) := [[w96,w134,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l4_0 : LevelN true n41_T 4 n41_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n41_cfg (LevelN_nil true n41_T 3) rfl rfl (by decide +kernel)
def n41_d4 : List (List Nat) := n41_d4_0
theorem n41_l4 : LevelN true n41_T 4 n41_d4 := n41_l4_0
def n41_x4 := toC16 n41_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len4 : 1 = n41_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 5 :=
  lowSearch n41_B n41_l4 (by decide +kernel)

def n42_T : Nat := 0x1ae01ae01ae01ae
def n42_R : List Nat := [0,1,2,3]
def n42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0x5555,4,[1,3,2],false) :=
  mkSlice (w := 0) n42_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s1 : SliceProp true n42_R n42_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n42_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s2 : SliceProp true n42_R n42_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n42_B n16_B n16_L (by decide +kernel)
def n42_Z : List SliceD := [(0x5555,4,[1,3,2],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n42_s0
  · exact n42_s1
  · exact n42_s2
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[],[1,2,3,5,7,8],[0,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [2,4,8,32,0x80,0x100]
def n42_QM : List Nat := [1,16,64,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n42_C16 := toC16 n42_t.cuts
def n42_K16 := toC16 (n42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 3 3 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n42_PM n42_QM n42_C16 n42_K16 := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_d5_0 : List (List Nat) := [[w96,w134,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l5_0 : LevelN true n42_T 5 n42_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xaa5556500000000]) n42_cfg (LevelN_nil true n42_T 4) rfl rfl (by decide +kernel)
def n42_d5 : List (List Nat) := n42_d5_0
theorem n42_l5 : LevelN true n42_T 5 n42_d5 := n42_l5_0
def n42_x5 := toC16 n42_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len5 : 1 = n42_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 6 :=
  lowSearch n42_B n42_l5 (by decide +kernel)

def n44_T : Nat := 0x8f808f808f808f8
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n44_B n31_B n31_L (by decide +kernel)
def n44_Z : List SliceD := [(0xaaaa,3,[1,2,3],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n44_s0
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [8,16,32,64,0x80,0x800]
def n44_QM : List Nat := [1,2,4,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d3_0 : List (List Nat) := [[w96,w134,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l3_0 : LevelN true n44_T 3 n44_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n44_cfg (LevelN_nil true n44_T 2) rfl rfl (by decide +kernel)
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

def n46_T : Nat := 0x3eee3eee3eee3eee
def n46_R : List Nat := [0,1,2,3]
def n46_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s0 : SliceProp true n46_R n46_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n46_B n33_B n33_L (by decide +kernel)
def n46_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by
  simp only [n46_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n46_s0
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n46_QM : List Nat := [1,16,0x100,0x4000,0x8000]
def n46_C16 := toC16 n46_t.cuts
def n46_K16 := toC16 (n46_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n46_PM n46_QM n46_C16 n46_K16 := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_d4_0 : List (List Nat) := [[w96,w134,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l4_0 : LevelN true n46_T 4 n46_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [9]) n46_cfg (LevelN_nil true n46_T 3) rfl rfl (by decide +kernel)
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

def n47_T : Nat := 0x6a006a006a006a
def n47_R : List Nat := [0,1,2,3]
def n47_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s0 : SliceProp true n47_R n47_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n47_B n34_B n34_L (by decide +kernel)
def n47_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by
  simp only [n47_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n47_s0
def n47_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[],[1,3,5,6],[0,2,4,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [2,8,32,64]
def n47_QM : List Nat := [1,4,16,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n47_C16 := toC16 n47_t.cuts
def n47_K16 := toC16 (n47_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n47_PM n47_QM n47_C16 n47_K16 := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_d4_0 : List (List Nat) := [[w96,w134,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l4_0 : LevelN true n47_T 4 n47_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x118000011]) n47_cfg (LevelN_nil true n47_T 3) rfl rfl (by decide +kernel)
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

def n48_T : Nat := 0x6a7f6a006a7f6a
def n48_R : List Nat := [0,1,2,3,4]
def n48_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0x55555555,4,[1,2,3,4],false) :=
  mkSlice (w := 0) n48_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s1 : SliceProp true n48_R n48_T (0x3030303,3,[0,3,4],false) :=
  mkSlice (w := 0) n48_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s2 : SliceProp true n48_R n48_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n48_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s3 : SliceProp true n48_R n48_T (0xffff,5,[3,0,1,2],false) :=
  mkSlice (w := 0) n48_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s4 : SliceProp true n48_R n48_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n48_B n47_B n47_L (by decide +kernel)
def n48_Z : List SliceD := [(0x55555555,4,[1,2,3,4],false),(0x3030303,3,[0,3,4],false),(0xcccccccc,6,[0,2,3,4],false),(0xffff,5,[3,0,1,2],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n48_s0
  · exact n48_s1
  · exact n48_s2
  · exact n48_s3
  · exact n48_s4
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(3,[]),(0,[]),(2,[]),(2,[(1,0,1)]),(2,[(1,0,2)]),(2,[(3,0,2)]),(2,[(1,1,2)]),(2,[(3,1,2)]),(4,[])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[],[1,3,5,6,8,9,10,11,12,13,14,17,19,21,22],[0,2,4,7,15,16,18,20,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [2,8,32,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x20000,0x80000,0x200000,0x400000]
def n48_QM : List Nat := [1,4,16,0x80,0x8000,0x10000,0x40000,0x100000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n48_C16 := toC16 n48_t.cuts
def n48_K16 := toC16 (n48_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 10 10 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n48_PM n48_QM n48_C16 n48_K16 := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_d6_0 : List (List Nat) := [[w96,w134,w168,w201,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l6_0 : LevelN true n48_T 6 n48_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x1212625202420232,0x103030303003330,0x191111101080701]) n48_cfg (LevelN_nil true n48_T 5) rfl rfl (by decide +kernel)
def n48_d6 : List (List Nat) := n48_d6_0
theorem n48_l6 : LevelN true n48_T 6 n48_d6 := n48_l6_0
def n48_x6 := toC16 n48_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len6 : 1 = n48_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 7 :=
  lowSearch n48_B n48_l6 (by decide +kernel)

def n49_T : Nat := 0x3efe3efe3efe3efe
def n49_R : List Nat := [0,1,2,3]
def n49_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s0 : SliceProp true n49_R n49_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n49_B n4_B n4_L (by decide +kernel)
def n49_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by
  simp only [n49_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n49_s0
def n49_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n49_QM : List Nat := [1,0x100,0x4000,0x8000]
def n49_C16 := toC16 n49_t.cuts
def n49_K16 := toC16 (n49_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 5 5 15 12 4 16 0x111111111111 0xffffffffffff n49_PM n49_QM n49_C16 n49_K16 := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_d4_0 : List (List Nat) := [[w96,w134,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l4_0 : LevelN true n49_T 4 n49_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8d1000]) n49_cfg (LevelN_nil true n49_T 3) rfl rfl (by decide +kernel)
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

def n50_T : Nat := 0xa8eca8eca8eca8ec
def n50_R : List Nat := [0,1,2,3]
def n50_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
def n50_Z : List SliceD := []
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by simp [n50_Z]
def n50_C : List (Nat × List (Nat × Nat × Nat)) := []
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [4,8,32,64,0x80,0x800,0x2000,0x8000]
def n50_QM : List Nat := [1,2,16,0x100,0x200,0x400,0x1000,0x4000]
def n50_C16 := toC16 n50_t.cuts
def n50_K16 := toC16 (n50_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n50_PM n50_QM n50_C16 n50_K16 := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_d3_0 : List (List Nat) := [[w96,w134,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l3_0 : LevelN true n50_T 3 n50_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n50_cfg (LevelN_nil true n50_T 2) rfl rfl (by decide +kernel)
def n50_d3 : List (List Nat) := n50_d3_0
theorem n50_l3 : LevelN true n50_T 3 n50_d3 := n50_l3_0
def n50_x3 := toC16 n50_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len3 : 1 = n50_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 4 :=
  lowSearch n50_B n50_l3 (by decide +kernel)

def n52_T : Nat := 0xaac8aac8aac8aac8
def n52_R : List Nat := [0,1,2,3]
def n52_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
def n52_Z : List SliceD := []
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by simp [n52_Z]
def n52_C : List (Nat × List (Nat × Nat × Nat)) := []
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [8,64,0x80,0x200,0x800,0x2000,0x8000]
def n52_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x1000,0x4000]
def n52_C16 := toC16 n52_t.cuts
def n52_K16 := toC16 (n52_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n52_PM n52_QM n52_C16 n52_K16 := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_d3_0 : List (List Nat) := [[w96,w134,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l3_0 : LevelN true n52_T 3 n52_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n52_cfg (LevelN_nil true n52_T 2) rfl rfl (by decide +kernel)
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

def n53_T : Nat := 0xaac8ffc8aac8ffc8
def n53_R : List Nat := [0,1,2,3,4]
def n53_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s0 : SliceProp true n53_R n53_T (0x55555555,4,[1,2,3,4],false) :=
  mkSlice (w := 0) n53_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s1 : SliceProp true n53_R n53_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n53_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s2 : SliceProp true n53_R n53_T (0xf0f0f0f,4,[0,3,1,4],false) :=
  mkSlice (w := 0) n53_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s3 : SliceProp true n53_R n53_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n53_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s4 : SliceProp true n53_R n53_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n53_B n52_B n52_L (by decide +kernel)
def n53_Z : List SliceD := [(0x55555555,4,[1,2,3,4],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f,4,[0,3,1,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n53_Z_ok : ∀ s ∈ n53_Z, SliceProp true n53_R n53_T s := by
  simp only [n53_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n53_s0
  · exact n53_s1
  · exact n53_s2
  · exact n53_s3
  · exact n53_s4
def n53_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[]),(2,[]),(4,[])]
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[],[[]],[3,6,7,8,9,10,11,12,13,14,15,19,22,23,25,27,29,31],[0,1,2,4,5,16,17,18,20,21,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t :=
  mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [8,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def n53_QM : List Nat := [1,2,4,16,32,0x10000,0x20000,0x40000,0x100000,0x200000,0x1000000,0x4000000,0x10000000,0x40000000]
def n53_C16 := toC16 n53_t.cuts
def n53_K16 := toC16 (n53_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 5 5 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n53_PM n53_QM n53_C16 n53_K16 := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_d4_0 : List (List Nat) := [[w14,w96,w168,w201,w213],[w96,w134,w168,w194,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l4_0 : LevelN true n53_T 4 n53_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n53_cfg (LevelN_nil true n53_T 3) rfl rfl (by decide +kernel)
def n53_d4 : List (List Nat) := n53_d4_0
theorem n53_l4 : LevelN true n53_T 4 n53_d4 := n53_l4_0
def n53_x4 := toC16 n53_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len4 : 2 = n53_d4.length := by decide +kernel
def n53_d5_0 : List (List Nat) := [[w96,w134,w168,w201,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l5_0 : LevelN true n53_T 5 n53_d5_0 :=
  levelStep_fast (nl := 2) (nx := n53_x4) (hintWords 8 21 [0x99aa49000]) n53_cfg n53_l4 n53_len4 rfl (by decide +kernel)
def n53_d5 : List (List Nat) := n53_d5_0
theorem n53_l5 : LevelN true n53_T 5 n53_d5 := n53_l5_0
def n53_x5 := toC16 n53_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len5 : 1 = n53_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_L : LowN true n53_R n53_T 6 :=
  lowSearch n53_B n53_l5 (by decide +kernel)

def n54_T : Nat := 0x8888eac08888eac0
def n54_R : List Nat := [0,1,2,3,4]
def n54_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0xaaaaaaaa,4,[1,3,2,4],false) :=
  mkSlice (w := 1) n54_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s1 : SliceProp true n54_R n54_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n54_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s2 : SliceProp true n54_R n54_T (0xf0f0f0f,4,[0,1,3,4],false) :=
  mkSlice (w := 0) n54_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s3 : SliceProp true n54_R n54_T (0xf0f0f0f0,5,[1,0,3,4],false) :=
  mkSlice (w := 4) n54_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s4 : SliceProp true n54_R n54_T (0xff00ff,4,[1,0,2,4],false) :=
  mkSlice (w := 0) n54_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s5 : SliceProp true n54_R n54_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n54_B n26_B n26_L (by decide +kernel)
def n54_Z : List SliceD := [(0xaaaaaaaa,4,[1,3,2,4],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0,5,[1,0,3,4],false),(0xff00ff,4,[1,0,2,4],false),(0xff00ff00,5,[0,1,2,4],false)]
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n54_s0
  · exact n54_s1
  · exact n54_s2
  · exact n54_s3
  · exact n54_s4
  · exact n54_s5
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(3,[(2,1,2)]),(2,[]),(3,[]),(0,[]),(1,[]),(3,[(1,2,3),(0,1,4)]),(3,[(0,1,2)]),(5,[]),(5,[(2,2,3)])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[[],[0,2]],[6,7,9,11,13,14,15,19,23,27,31],[0,1,2,3,4,5,8,10,12,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [64,0x80,0x200,0x800,0x2000,0x4000,0x8000,0x80000,0x800000,0x8000000,0x80000000]
def n54_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 10 10 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_d2_0 : List (List Nat) := [[w78,w149,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l2_0 : LevelN true n54_T 2 n54_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n54_cfg (LevelN_nil true n54_T 1) rfl rfl (by decide +kernel)
def n54_d2 : List (List Nat) := n54_d2_0
theorem n54_l2 : LevelN true n54_T 2 n54_d2 := n54_l2_0
def n54_x2 := toC16 n54_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len2 : 1 = n54_d2.length := by decide +kernel
def n54_d3_0 : List (List Nat) := [[w78,w89,w107,w213],[w7,w89,w92,w134],[w96,w134,w149,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_0 : LevelN true n54_T 3 n54_d3_0 :=
  levelStep_fast (nl := 1) (nx := n54_x2) (hintWords 16 16 [0xaa]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3 : List (List Nat) := n54_d3_0
theorem n54_l3 : LevelN true n54_T 3 n54_d3 := n54_l3_0
def n54_x3 := toC16 n54_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len3 : 3 = n54_d3.length := by decide +kernel
def n54_d4_0 : List (List Nat) := [[w78,w89,w134,w168,w213],[w96,w134,w168,w213,w222],[w89,w92,w134,w168,w213],[w89,w96,w107,w134,w213],[w7,w89,w96,w134,w213],[w7,w92,w96,w134,w201],[w4,w7,w96,w134,w201],[w93,w96,w134,w168,w213],[w7,w9,w96,w134,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_0 : LevelN true n54_T 4 n54_d4_0 :=
  levelStep_fast (nl := 3) (nx := n54_x3) (hintWords 16 16 [0xbbacb66a]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4 : List (List Nat) := n54_d4_0
theorem n54_l4 : LevelN true n54_T 4 n54_d4 := n54_l4_0
def n54_x4 := toC16 n54_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len4 : 9 = n54_d4.length := by decide +kernel
def n54_d5_0 : List (List Nat) := [[w78,w96,w134,w168,w201,w213],[w89,w96,w134,w168,w213],[w92,w96,w134,w168,w201,w213],[w4,w96,w134,w168,w201,w213],[w7,w96,w134,w201,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_0 : LevelN true n54_T 5 n54_d5_0 :=
  levelStep_fast (nl := 9) (nx := n54_x4) (hintWords 32 12 [0x2308a02c000826a,0x401ec0204371ced,0x49307a5c316850]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5 : List (List Nat) := n54_d5_0
theorem n54_l5 : LevelN true n54_T 5 n54_d5 := n54_l5_0
def n54_x5 := toC16 n54_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len5 : 5 = n54_d5.length := by decide +kernel
def n54_d6_0 : List (List Nat) := [[w96,w134,w168,w201,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_0 : LevelN true n54_T 6 n54_d6_0 :=
  levelStep_fast (nl := 5) (nx := n54_x5) (hintWords 32 12 [0x4216010c622148a,0x10c638088d23008,0x8622c8b102100,0x44c084006e10c62]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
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

def n56_T : Nat := 0x1ab81ab81ab81ab8
def n56_R : List Nat := [0,1,2,3]
def n56_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_B : baseOK n56_T n56_R n56_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s0 : SliceProp true n56_R n56_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n56_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s1 : SliceProp true n56_R n56_T (0x3333,4,[2,0,3],false) :=
  mkSlice (w := 0) n56_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s2 : SliceProp true n56_R n56_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n56_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s3 : SliceProp true n56_R n56_T (0xff,3,[0,2,1],false) :=
  mkSlice (w := 0) n56_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s4 : SliceProp true n56_R n56_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n56_B n37_B n37_L (by decide +kernel)
def n56_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[2,0,3],false),(0xf0f0,3,[3,1,0],true),(0xff,3,[0,2,1],false),(0xff00,4,[0,1,2],false)]
theorem n56_Z_ok : ∀ s ∈ n56_Z, SliceProp true n56_R n56_T s := by
  simp only [n56_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n56_s0
  · exact n56_s1
  · exact n56_s2
  · exact n56_s3
  · exact n56_s4
def n56_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(2,[]),(1,[]),(4,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(4,[(1,0,1)]),(1,[(0,1,2)]),(4,[(3,0,1)]),(0,[(2,0,2)]),(1,[(2,1,2)]),(4,[(3,1,2)])]
def n56_t : Tabs := (n56_C.map (mkCut true n56_Z),[],[[]],[3,4,5,7,9,11,12],[0,1,2,6,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_tp : TabsP true n56_R n56_T n56_t :=
  mkTabsP (cutsGood n56_Z_ok (by decide +kernel)) (by decide +kernel)
def n56_PM : List Nat := [8,16,32,0x80,0x200,0x800,0x1000]
def n56_QM : List Nat := [1,2,4,64,0x100,0x400,0x2000,0x4000,0x8000]
def n56_C16 := toC16 n56_t.cuts
def n56_K16 := toC16 (n56_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_cfg : DagCfg true n56_R n56_T n56_E n56_t 14 14 511 7 9 512 0x40201008040201 0x7fffffffffffffff n56_PM n56_QM n56_C16 n56_K16 := mkDagCfg n56_B n56_tp (by decide +kernel)
def n56_d3_0 : List (List Nat) := [[w64,w96,w160,w168],[w89,w91,w160,w168],[w88,w89,w134,w168],[w83,w89,w134,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l3_0 : LevelN true n56_T 3 n56_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [10]) n56_cfg (LevelN_nil true n56_T 2) rfl rfl (by decide +kernel)
def n56_d3 : List (List Nat) := n56_d3_0
theorem n56_l3 : LevelN true n56_T 3 n56_d3 := n56_l3_0
def n56_x3 := toC16 n56_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len3 : 4 = n56_d3.length := by decide +kernel
def n56_d4_0 : List (List Nat) := [[w36,w96,w134,w168,w201],[w96,w134,w142,w168,w201],[w37,w43,w96,w168,w201],[w84,w96,w152,w168,w201],[w96,w134,w152,w168,w201],[w96,w152,w168,w201],[w62,w84,w96,w168,w201],[w84,w96,w134,w192,w201],[w43,w84,w96,w134,w201],[w96,w134,w138,w168,w201],[w21,w43,w96,w134,w201],[w96,w134,w160,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l4_0 : LevelN true n56_T 4 n56_d4_0 :=
  levelStep_fast (nl := 4) (nx := n56_x3) (hintWords 16 16 [0x84713555625]) n56_cfg n56_l3 n56_len3 rfl (by decide +kernel)
def n56_d4_1 : List (List Nat) := [[w96,w160,w168,w201],[w64,w96,w134,w168,w201],[w89,w96,w134,w160,w168],[w89,w96,w160,w168],[w61,w89,w96,w168],[w89,w96,w134,w168,w183],[w64,w89,w96,w134,w168],[w89,w96,w134,w168,w192],[w43,w89,w96,w134,w168],[w11,w96,w134,w168,w192],[w11,w43,w96,w134,w168],[w88,w96,w134,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l4_1 : LevelN true n56_T 4 n56_d4_1 :=
  levelStep_fast (nl := 4) (nx := n56_x3) (hintWords 32 12 [0x3a52040100380e8,0x24ef7012038024,0x8605701604a56a,0x81531]) n56_cfg n56_l3 n56_len3 rfl (by decide +kernel)
def n56_d4_2 : List (List Nat) := [[w96,w134,w165,w192,w201],[w83,w96,w134,w168,w201],[w43,w96,w134,w165,w201],[w31,w43,w96,w134,w201],[w80,w96,w134,w168,w201],[w96,w112,w134,w168,w201],[w22,w96,w134,w168,w201],[w96,w134,w168,w189,w201],[w85,w96,w134,w168,w201],[w96,w134,w140,w168,w201],[w96,w140,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l4_2 : LevelN true n56_T 4 n56_d4_2 :=
  levelStep_fast (nl := 4) (nx := n56_x3) (hintWords 32 12 [0x68001004011b491,66]) n56_cfg n56_l3 n56_len3 rfl (by decide +kernel)
def n56_d4 : List (List Nat) := (n56_d4_0 ++ (n56_d4_1 ++ n56_d4_2))
theorem n56_l4 : LevelN true n56_T 4 n56_d4 := (LevelN_append n56_l4_0 (LevelN_append n56_l4_1 n56_l4_2))
def n56_x4 := toC16 n56_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len4 : 35 = n56_d4.length := by decide +kernel
def n56_d5_0 : List (List Nat) := [[w37,w96,w134,w168,w201],[w84,w96,w134,w168,w201],[w21,w96,w134,w168,w201],[w89,w96,w134,w168,w201],[w89,w96,w134,w168],[w11,w96,w134,w168],[w96,w134,w168,w192,w201],[w43,w96,w134,w168,w201],[w44,w96,w134,w168,w201],[w96,w134,w165,w168,w201],[w31,w96,w134,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l5_0 : LevelN true n56_T 5 n56_d5_0 :=
  levelStep_fast (nl := 35) (nx := n56_x4) (hintWords 64 10 [0x1003c208e041043,0x403041041043004,0xc350e4d2443082,0x42081004100041,0xc25c2042595041,0x81082002102082,0x699000040602041,0x6c20800c3000,0x100004001001049,0x1101004100004,0x6001f01e24075c,0x241041041041049,0x104104044062261,0x41041041104104,0x9514590c8cc041,0x820838e10420a5,0x840800a6082083,0x1000c30829c104e,0x83922616403004,0xa80040a6834d083,0x100000ac2080100,0x2c040100004000,0x4a26003b40100,0x42080002082100,0xc3082c2f082b82,0x82a42100002082,2]) n56_cfg n56_l4 n56_len4 rfl (by decide +kernel)
def n56_d5 : List (List Nat) := n56_d5_0
theorem n56_l5 : LevelN true n56_T 5 n56_d5 := n56_l5_0
def n56_x5 := toC16 n56_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len5 : 11 = n56_d5.length := by decide +kernel
def n56_d6_0 : List (List Nat) := [[w96,w134,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l6_0 : LevelN true n56_T 6 n56_d6_0 :=
  levelStep_fast (nl := 11) (nx := n56_x5) (hintWords 32 12 [0x206510c02f0b823,0x25ec420ea3a0c33,0x304]) n56_cfg n56_l5 n56_len5 rfl (by decide +kernel)
def n56_d6 : List (List Nat) := n56_d6_0
theorem n56_l6 : LevelN true n56_T 6 n56_d6 := n56_l6_0
def n56_x6 := toC16 n56_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len6 : 1 = n56_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_L : LowN true n56_R n56_T 7 :=
  lowSearch n56_B n56_l6 (by decide +kernel)

def n58_T : Nat := 0xaffcaffcaffcaffc
def n58_R : List Nat := [0,1,2,3]
def n58_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_B : baseOK n58_T n58_R n58_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s0 : SliceProp true n58_R n58_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n58_B n33_B n33_L (by decide +kernel)
def n58_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n58_Z_ok : ∀ s ∈ n58_Z, SliceProp true n58_R n58_T s := by
  simp only [n58_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n58_s0
def n58_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n58_t : Tabs := (n58_C.map (mkCut true n58_Z),[],[],[2,3,4,5,6,7,8,9,10,11,13,15],[0,1,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_tp : TabsP true n58_R n58_T n58_t :=
  mkTabsP (cutsGood n58_Z_ok (by decide +kernel)) (by decide +kernel)
def n58_PM : List Nat := [4,8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x2000,0x8000]
def n58_QM : List Nat := [1,2,0x1000,0x4000]
def n58_C16 := toC16 n58_t.cuts
def n58_K16 := toC16 (n58_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_cfg : DagCfg true n58_R n58_T n58_E n58_t 5 5 15 12 4 16 0x111111111111 0xffffffffffff n58_PM n58_QM n58_C16 n58_K16 := mkDagCfg n58_B n58_tp (by decide +kernel)
def n58_d4_0 : List (List Nat) := [[w96,w134,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l4_0 : LevelN true n58_T 4 n58_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8d1000]) n58_cfg (LevelN_nil true n58_T 3) rfl rfl (by decide +kernel)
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

def n59_T : Nat := 0xbb80bb80bb80bb8
def n59_R : List Nat := [0,1,2,3]
def n59_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_B : baseOK n59_T n59_R n59_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s0 : SliceProp true n59_R n59_T (0x5555,4,[2,3,1],false) :=
  mkSlice (w := 0) n59_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s1 : SliceProp true n59_R n59_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n59_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s2 : SliceProp true n59_R n59_T (0xf0f,3,[0,3,1],false) :=
  mkSlice (w := 0) n59_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s3 : SliceProp true n59_R n59_T (0xff,3,[0,2,1],false) :=
  mkSlice (w := 0) n59_B n18_B n18_L (by decide +kernel)
def n59_Z : List SliceD := [(0x5555,4,[2,3,1],false),(0xaaaa,4,[1,2,3],false),(0xf0f,3,[0,3,1],false),(0xff,3,[0,2,1],false)]
theorem n59_Z_ok : ∀ s ∈ n59_Z, SliceProp true n59_R n59_T s := by
  simp only [n59_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n59_s0
  · exact n59_s1
  · exact n59_s2
  · exact n59_s3
def n59_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(1,0,1)]),(1,[(2,0,1),(1,2,3)]),(1,[(2,0,2)])]
def n59_t : Tabs := (n59_C.map (mkCut true n59_Z),[],[[],[2]],[3,4,5,7,8,9,11],[0,1,2,6,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_tp : TabsP true n59_R n59_T n59_t :=
  mkTabsP (cutsGood n59_Z_ok (by decide +kernel)) (by decide +kernel)
def n59_PM : List Nat := [8,16,32,0x80,0x100,0x200,0x800]
def n59_QM : List Nat := [1,2,4,64,0x400,0x1000,0x2000,0x4000,0x8000]
def n59_C16 := toC16 n59_t.cuts
def n59_K16 := toC16 (n59_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_cfg : DagCfg true n59_R n59_T n59_E n59_t 7 7 511 7 9 512 0x40201008040201 0x7fffffffffffffff n59_PM n59_QM n59_C16 n59_K16 := mkDagCfg n59_B n59_tp (by decide +kernel)
def n59_d3_0 : List (List Nat) := [[w96,w134,w168,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l3_0 : LevelN true n59_T 3 n59_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [5]) n59_cfg (LevelN_nil true n59_T 2) rfl rfl (by decide +kernel)
def n59_d3 : List (List Nat) := n59_d3_0
theorem n59_l3 : LevelN true n59_T 3 n59_d3 := n59_l3_0
def n59_x3 := toC16 n59_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len3 : 1 = n59_d3.length := by decide +kernel
def n59_d4_0 : List (List Nat) := [[w96,w134,w168,w192,w201],[w14,w96,w134,w168,w201],[w96,w134,w168,w201,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l4_0 : LevelN true n59_T 4 n59_d4_0 :=
  levelStep_fast (nl := 1) (nx := n59_x3) (hintWords 16 16 [0x2628104]) n59_cfg n59_l3 n59_len3 rfl (by decide +kernel)
def n59_d4 : List (List Nat) := n59_d4_0
theorem n59_l4 : LevelN true n59_T 4 n59_d4 := n59_l4_0
def n59_x4 := toC16 n59_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len4 : 3 = n59_d4.length := by decide +kernel
def n59_d5_0 : List (List Nat) := [[w96,w134,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l5_0 : LevelN true n59_T 5 n59_d5_0 :=
  levelStep_fast (nl := 3) (nx := n59_x4) (hintWords 16 16 [0x7230032002100000,0x329238a32b]) n59_cfg n59_l4 n59_len4 rfl (by decide +kernel)
def n59_d5 : List (List Nat) := n59_d5_0
theorem n59_l5 : LevelN true n59_T 5 n59_d5 := n59_l5_0
def n59_x5 := toC16 n59_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len5 : 1 = n59_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_L : LowN true n59_R n59_T 6 :=
  lowSearch n59_B n59_l5 (by decide +kernel)

def n62_T : Nat := 0x1aeafa001aeafa0
def n62_R : List Nat := [0,1,2,3,4]
def n62_E : List (Nat × Nat × Nat) := [(0,4,5),(1,16,18),(2,1,5),(3,0,8),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_B : baseOK n62_T n62_R n62_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s0 : SliceProp true n62_R n62_T (0x55555555,5,[3,1,4,2],false) :=
  mkSlice (w := 0) n62_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s1 : SliceProp true n62_R n62_T (0x22222222,4,[2,3,4],false) :=
  mkSlice (w := 1) n62_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s2 : SliceProp true n62_R n62_T (0x33333333,7,[0,2,3,4],false) :=
  mkSlice (w := 0) n62_B n56_B n56_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s3 : SliceProp true n62_R n62_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n62_B n59_B n59_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s4 : SliceProp true n62_R n62_T (0xf0f0f0f,5,[0,1,3,4],false) :=
  mkSlice (w := 0) n62_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s5 : SliceProp true n62_R n62_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n62_B n42_B n42_L (by decide +kernel)
def n62_Z : List SliceD := [(0x55555555,5,[3,1,4,2],false),(0x22222222,4,[2,3,4],false),(0x33333333,7,[0,2,3,4],false),(0xcccccccc,6,[0,2,3,4],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xffff0000,6,[0,1,2,3],false)]
theorem n62_Z_ok : ∀ s ∈ n62_Z, SliceProp true n62_R n62_T s := by
  simp only [n62_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n62_s0
  · exact n62_s1
  · exact n62_s2
  · exact n62_s3
  · exact n62_s4
  · exact n62_s5
def n62_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(5,[]),(3,[]),(2,[]),(4,[]),(2,[(1,1,2)]),(2,[(3,1,2)])]
def n62_t : Tabs := (n62_C.map (mkCut true n62_Z),[],[],[5,7,8,9,10,11,13,15,17,18,19,21,23,24],[0,1,2,3,4,6,12,14,16,20,22,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_tp : TabsP true n62_R n62_T n62_t :=
  mkTabsP (cutsGood n62_Z_ok (by decide +kernel)) (by decide +kernel)
def n62_PM : List Nat := [32,0x80,0x100,0x200,0x400,0x800,0x2000,0x8000,0x20000,0x40000,0x80000,0x200000,0x800000,0x1000000]
def n62_QM : List Nat := [1,2,4,8,16,64,0x1000,0x4000,0x10000,0x100000,0x400000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n62_C16 := toC16 n62_t.cuts
def n62_K16 := toC16 (n62_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_cfg : DagCfg true n62_R n62_T n62_E n62_t 8 8 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n62_PM n62_QM n62_C16 n62_K16 := mkDagCfg n62_B n62_tp (by decide +kernel)
def n62_d7_0 : List (List Nat) := [[w96,w134,w168,w201,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l7_0 : LevelN true n62_T 7 n62_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x36482082082210c8,0x2497baa4522cb361,0x492]) n62_cfg (LevelN_nil true n62_T 6) rfl rfl (by decide +kernel)
def n62_d7 : List (List Nat) := n62_d7_0
theorem n62_l7 : LevelN true n62_T 7 n62_d7 := n62_l7_0
def n62_x7 := toC16 n62_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len7 : 1 = n62_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_L : LowN true n62_R n62_T 8 :=
  lowSearch n62_B n62_l7 (by decide +kernel)

def n63_T : Nat := 0x7aa07aa07aa07aa
def n63_R : List Nat := [0,1,2,3]
def n63_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_B : baseOK n63_T n63_R n63_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s0 : SliceProp true n63_R n63_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n63_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s1 : SliceProp true n63_R n63_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n63_B n4_B n4_L (by decide +kernel)
def n63_Z : List SliceD := [(0x3333,3,[0,3,2],false),(0xf0f,4,[0,3,1],false)]
theorem n63_Z_ok : ∀ s ∈ n63_Z, SliceProp true n63_R n63_T s := by
  simp only [n63_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n63_s0
  · exact n63_s1
def n63_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,0,2)]),(1,[]),(1,[(2,1,2)])]
def n63_t : Tabs := (n63_C.map (mkCut true n63_Z),[],[],[1,3,5,7,8,9,10],[0,2,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_tp : TabsP true n63_R n63_T n63_t :=
  mkTabsP (cutsGood n63_Z_ok (by decide +kernel)) (by decide +kernel)
def n63_PM : List Nat := [2,8,32,0x80,0x100,0x200,0x400]
def n63_QM : List Nat := [1,4,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n63_C16 := toC16 n63_t.cuts
def n63_K16 := toC16 (n63_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_cfg : DagCfg true n63_R n63_T n63_E n63_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n63_PM n63_QM n63_C16 n63_K16 := mkDagCfg n63_B n63_tp (by decide +kernel)
def n63_d4_0 : List (List Nat) := [[w96,w134,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_0 : LevelN true n63_T 4 n63_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xac24]) n63_cfg (LevelN_nil true n63_T 3) rfl rfl (by decide +kernel)
def n63_d4 : List (List Nat) := n63_d4_0
theorem n63_l4 : LevelN true n63_T 4 n63_d4 := n63_l4_0
def n63_x4 := toC16 n63_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len4 : 1 = n63_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_L : LowN true n63_R n63_T 5 :=
  lowSearch n63_B n63_l4 (by decide +kernel)

def n64_T : Nat := 0x2c2c2c2c2c2c2c2c
def n64_R : List Nat := [0,1,2]
def n64_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_B : baseOK n64_T n64_R n64_E = true := by decide +kernel
def n64_Z : List SliceD := []
theorem n64_Z_ok : ∀ s ∈ n64_Z, SliceProp true n64_R n64_T s := by simp [n64_Z]
def n64_C : List (Nat × List (Nat × Nat × Nat)) := []
def n64_t : Tabs := (n64_C.map (mkCut true n64_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_tp : TabsP true n64_R n64_T n64_t :=
  mkTabsP (cutsGood n64_Z_ok (by decide +kernel)) (by decide +kernel)
def n64_PM : List Nat := [4,8,32]
def n64_QM : List Nat := [1,2,16,64,0x80]
def n64_C16 := toC16 n64_t.cuts
def n64_K16 := toC16 (n64_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_cfg : DagCfg true n64_R n64_T n64_E n64_t 0 0 31 3 5 32 0x421 0x7fff n64_PM n64_QM n64_C16 n64_K16 := mkDagCfg n64_B n64_tp (by decide +kernel)
def n64_d1_0 : List (List Nat) := [[w134,w148],[w144,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l1_0 : LevelN true n64_T 1 n64_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n64_cfg (LevelN_nil true n64_T 0) rfl rfl (by decide +kernel)
def n64_d1 : List (List Nat) := n64_d1_0
theorem n64_l1 : LevelN true n64_T 1 n64_d1 := n64_l1_0
def n64_x1 := toC16 n64_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len1 : 2 = n64_d1.length := by decide +kernel
def n64_d2_0 : List (List Nat) := [[w134,w164,w168],[w37,w134,w168],[w84,w134,w168],[w63,w134,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l2_0 : LevelN true n64_T 2 n64_d2_0 :=
  levelStep_fast (nl := 2) (nx := n64_x1) (hintWords 2 64 [2]) n64_cfg n64_l1 n64_len1 rfl (by decide +kernel)
def n64_d2 : List (List Nat) := n64_d2_0
theorem n64_l2 : LevelN true n64_T 2 n64_d2 := n64_l2_0
def n64_x2 := toC16 n64_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len2 : 4 = n64_d2.length := by decide +kernel
def n64_d3_0 : List (List Nat) := [[w96,w134,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l3_0 : LevelN true n64_T 3 n64_d3_0 :=
  levelStep_fast (nl := 4) (nx := n64_x2) (hintWords 4 32 [0xe4]) n64_cfg n64_l2 n64_len2 rfl (by decide +kernel)
def n64_d3 : List (List Nat) := n64_d3_0
theorem n64_l3 : LevelN true n64_T 3 n64_d3 := n64_l3_0
def n64_x3 := toC16 n64_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len3 : 1 = n64_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_L : LowN true n64_R n64_T 4 :=
  lowSearch n64_B n64_l3 (by decide +kernel)

def n65_T : Nat := 0x2cfc2cfc2cfc2cfc
def n65_R : List Nat := [0,1,2,3]
def n65_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_B : baseOK n65_T n65_R n65_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s0 : SliceProp true n65_R n65_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n65_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s1 : SliceProp true n65_R n65_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n65_B n4_B n4_L (by decide +kernel)
def n65_Z : List SliceD := [(0x5555,3,[1,2,3],false),(0xaaaa,4,[1,2,3],false)]
theorem n65_Z_ok : ∀ s ∈ n65_Z, SliceProp true n65_R n65_T s := by
  simp only [n65_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n65_s0
  · exact n65_s1
def n65_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(0,1,2)]),(1,[(2,1,2)])]
def n65_t : Tabs := (n65_C.map (mkCut true n65_Z),[],[],[2,3,4,5,6,7,10,11,13],[0,1,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_tp : TabsP true n65_R n65_T n65_t :=
  mkTabsP (cutsGood n65_Z_ok (by decide +kernel)) (by decide +kernel)
def n65_PM : List Nat := [4,8,16,32,64,0x80,0x400,0x800,0x2000]
def n65_QM : List Nat := [1,2,0x100,0x200,0x1000,0x4000,0x8000]
def n65_C16 := toC16 n65_t.cuts
def n65_K16 := toC16 (n65_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_cfg : DagCfg true n65_R n65_T n65_E n65_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n65_PM n65_QM n65_C16 n65_K16 := mkDagCfg n65_B n65_tp (by decide +kernel)
def n65_d4_0 : List (List Nat) := [[w96,w134,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_0 : LevelN true n65_T 4 n65_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xe114]) n65_cfg (LevelN_nil true n65_T 3) rfl rfl (by decide +kernel)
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

def n66_T : Nat := 0x2bcc2bcc2bcc2bcc
def n66_R : List Nat := [0,1,2,3]
def n66_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_B : baseOK n66_T n66_R n66_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s0 : SliceProp true n66_R n66_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n66_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s1 : SliceProp true n66_R n66_T (0xaaaa,4,[1,3,2],false) :=
  mkSlice (w := 1) n66_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s2 : SliceProp true n66_R n66_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n66_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s3 : SliceProp true n66_R n66_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n66_B n64_B n64_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s4 : SliceProp true n66_R n66_T (0xff00,4,[1,2,0],true) :=
  mkSlice (w := 8) n66_B n25_B n25_L (by decide +kernel)
def n66_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,3,2],false),(0xf0f,4,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[1,2,0],true)]
theorem n66_Z_ok : ∀ s ∈ n66_Z, SliceProp true n66_R n66_T s := by
  simp only [n66_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n66_s0
  · exact n66_s1
  · exact n66_s2
  · exact n66_s3
  · exact n66_s4
def n66_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(1,[]),(2,[]),(0,[]),(2,[(0,0,2)]),(3,[(0,0,2)]),(2,[(3,0,2)]),(3,[(3,0,2)]),(3,[]),(0,[(0,1,2)]),(1,[(0,1,2)]),(0,[(3,1,2)]),(1,[(2,1,2)])]
def n66_t : Tabs := (n66_C.map (mkCut true n66_Z),[],[[]],[2,3,6,7,8,9,11,13],[0,1,4,5,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_tp : TabsP true n66_R n66_T n66_t :=
  mkTabsP (cutsGood n66_Z_ok (by decide +kernel)) (by decide +kernel)
def n66_PM : List Nat := [4,8,64,0x80,0x100,0x200,0x800,0x2000]
def n66_QM : List Nat := [1,2,16,32,0x400,0x1000,0x4000,0x8000]
def n66_C16 := toC16 n66_t.cuts
def n66_K16 := toC16 (n66_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_cfg : DagCfg true n66_R n66_T n66_E n66_t 13 13 255 8 8 256 0x101010101010101 0xffffffffffffffff n66_PM n66_QM n66_C16 n66_K16 := mkDagCfg n66_B n66_tp (by decide +kernel)
def n66_d4_0 : List (List Nat) := [[w44,w96,w118,w134,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l4_0 : LevelN true n66_T 4 n66_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n66_cfg (LevelN_nil true n66_T 3) rfl rfl (by decide +kernel)
def n66_d4 : List (List Nat) := n66_d4_0
theorem n66_l4 : LevelN true n66_T 4 n66_d4 := n66_l4_0
def n66_x4 := toC16 n66_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_len4 : 1 = n66_d4.length := by decide +kernel
def n66_d5_0 : List (List Nat) := [[w89,w134,w168,w201],[w65,w134,w168,w201],[w96,w118,w134,w168,w201],[w44,w96,w134,w168,w201],[w96,w134,w165,w201],[w31,w96,w134,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l5_0 : LevelN true n66_T 5 n66_d5_0 :=
  levelStep_fast (nl := 1) (nx := n66_x4) (hintWords 16 16 [0x455401033333333,0x1111111000000000,0x67760101,0xd28820000131300,0x288200311300d000,0xa9a9a900000d000d,0x2222000000a9,0xcb0208888bccb020,0xcb]) n66_cfg n66_l4 n66_len4 rfl (by decide +kernel)
def n66_d5 : List (List Nat) := n66_d5_0
theorem n66_l5 : LevelN true n66_T 5 n66_d5 := n66_l5_0
def n66_x5 := toC16 n66_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_len5 : 6 = n66_d5.length := by decide +kernel
def n66_d6_0 : List (List Nat) := [[w96,w134,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l6_0 : LevelN true n66_T 6 n66_d6_0 :=
  levelStep_fast (nl := 6) (nx := n66_x5) (hintWords 32 12 [0x1a308c2308c23,0x88a0003c48409c1,0x92000]) n66_cfg n66_l5 n66_len5 rfl (by decide +kernel)
def n66_d6 : List (List Nat) := n66_d6_0
theorem n66_l6 : LevelN true n66_T 6 n66_d6 := n66_l6_0
def n66_x6 := toC16 n66_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_len6 : 1 = n66_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_L : LowN true n66_R n66_T 7 :=
  lowSearch n66_B n66_l6 (by decide +kernel)

def n68_T : Nat := 0xbcfcbcfcbcfcbcfc
def n68_R : List Nat := [0,1,2,3]
def n68_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,0,4),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_B : baseOK n68_T n68_R n68_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_s0 : SliceProp true n68_R n68_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n68_B n4_B n4_L (by decide +kernel)
def n68_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n68_Z_ok : ∀ s ∈ n68_Z, SliceProp true n68_R n68_T s := by
  simp only [n68_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n68_s0
def n68_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n68_t : Tabs := (n68_C.map (mkCut true n68_Z),[],[],[2,3,4,5,6,7,10,11,12,13,15],[0,1,8,9,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_tp : TabsP true n68_R n68_T n68_t :=
  mkTabsP (cutsGood n68_Z_ok (by decide +kernel)) (by decide +kernel)
def n68_PM : List Nat := [4,8,16,32,64,0x80,0x400,0x800,0x1000,0x2000,0x8000]
def n68_QM : List Nat := [1,2,0x100,0x200,0x4000]
def n68_C16 := toC16 n68_t.cuts
def n68_K16 := toC16 (n68_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_cfg : DagCfg true n68_R n68_T n68_E n68_t 5 5 31 11 5 32 0x4210842108421 0x7fffffffffffff n68_PM n68_QM n68_C16 n68_K16 := mkDagCfg n68_B n68_tp (by decide +kernel)
def n68_d4_0 : List (List Nat) := [[w96,w134,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_l4_0 : LevelN true n68_T 4 n68_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n68_cfg (LevelN_nil true n68_T 3) rfl rfl (by decide +kernel)
def n68_d4 : List (List Nat) := n68_d4_0
theorem n68_l4 : LevelN true n68_T 4 n68_d4 := n68_l4_0
def n68_x4 := toC16 n68_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_len4 : 1 = n68_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_L : LowN true n68_R n68_T 5 :=
  lowSearch n68_B n68_l4 (by decide +kernel)

def n69_T : Nat := 0xabff0f00abff0f0
def n69_R : List Nat := [0,1,2,3,4]
def n69_E : List (Nat × Nat × Nat) := [(0,22,23),(1,20,22),(2,0,4),(3,16,24),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_B : baseOK n69_T n69_R n69_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s0 : SliceProp true n69_R n69_T (0x55555555,5,[2,1,3,4],false) :=
  mkSlice (w := 0) n69_B n63_B n63_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s1 : SliceProp true n69_R n69_T (0x22222222,4,[2,4,3],false) :=
  mkSlice (w := 1) n69_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s2 : SliceProp true n69_R n69_T (0x33333333,5,[0,2,4,3],false) :=
  mkSlice (w := 0) n69_B n65_B n65_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s3 : SliceProp true n69_R n69_T (0xcccccccc,7,[0,2,3,4],false) :=
  mkSlice (w := 2) n69_B n66_B n66_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s4 : SliceProp true n69_R n69_T (0xff00ff,5,[0,2,4,1],false) :=
  mkSlice (w := 0) n69_B n68_B n68_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s5 : SliceProp true n69_R n69_T (0x33003300,4,[0,2,4],false) :=
  mkSlice (w := 8) n69_B n64_B n64_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s6 : SliceProp true n69_R n69_T (0xffff0000,5,[3,2,1,0],true) :=
  mkSlice (w := 16) n69_B n26_B n26_L (by decide +kernel)
def n69_Z : List SliceD := [(0x55555555,5,[2,1,3,4],false),(0x22222222,4,[2,4,3],false),(0x33333333,5,[0,2,4,3],false),(0xcccccccc,7,[0,2,3,4],false),(0xff00ff,5,[0,2,4,1],false),(0x33003300,4,[0,2,4],false),(0xffff0000,5,[3,2,1,0],true)]
theorem n69_Z_ok : ∀ s ∈ n69_Z, SliceProp true n69_R n69_T s := by
  simp only [n69_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n69_s0
  · exact n69_s1
  · exact n69_s2
  · exact n69_s3
  · exact n69_s4
  · exact n69_s5
  · exact n69_s6
def n69_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(6,[]),(2,[]),(3,[]),(4,[]),(1,[]),(3,[(0,0,3)]),(3,[(3,0,3)]),(5,[]),(3,[(0,1,3)]),(3,[(3,1,3)]),(3,[(0,2,3)]),(3,[(3,2,3)])]
def n69_t : Tabs := (n69_C.map (mkCut true n69_Z),[],[],[4,5,6,7,12,13,14,15,16,17,18,19,20,21,23,25,27],[0,1,2,3,8,9,10,11,22,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_tp : TabsP true n69_R n69_T n69_t :=
  mkTabsP (cutsGood n69_Z_ok (by decide +kernel)) (by decide +kernel)
def n69_PM : List Nat := [16,32,64,0x80,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x800000,0x2000000,0x8000000]
def n69_QM : List Nat := [1,2,4,8,0x100,0x200,0x400,0x800,0x400000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n69_C16 := toC16 n69_t.cuts
def n69_K16 := toC16 (n69_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_cfg : DagCfg true n69_R n69_T n69_E n69_t 13 13 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n69_PM n69_QM n69_C16 n69_K16 := mkDagCfg n69_B n69_tp (by decide +kernel)
def n69_d7_0 : List (List Nat) := [[w96,w134,w168,w201,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l7_0 : LevelN true n69_T 7 n69_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x6040505050320350,0x4323823323327501,0xb4a1194884332132,0xc841]) n69_cfg (LevelN_nil true n69_T 6) rfl rfl (by decide +kernel)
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

def n112_T : Nat := 0x3feffaa03feffaa
def n112_R : List Nat := [0,1,2,3,4]
def n112_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,16,20),(3,0,8),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_B : baseOK n112_T n112_R n112_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_s0 : SliceProp true n112_R n112_T (0x33333333,5,[0,3,2,4],false) :=
  mkSlice (w := 0) n112_B n46_B n46_L (by decide +kernel)
def n112_Z : List SliceD := [(0x33333333,5,[0,3,2,4],false)]
theorem n112_Z_ok : ∀ s ∈ n112_Z, SliceProp true n112_R n112_T s := by
  simp only [n112_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n112_s0
def n112_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,2,3)]),(0,[(3,2,3)])]
def n112_t : Tabs := (n112_C.map (mkCut true n112_Z),[],[],[1,3,5,7,8,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25],[0,2,4,6,16,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_tp : TabsP true n112_R n112_T n112_t :=
  mkTabsP (cutsGood n112_Z_ok (by decide +kernel)) (by decide +kernel)
def n112_PM : List Nat := [2,8,32,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000]
def n112_QM : List Nat := [1,4,16,64,0x10000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n112_C16 := toC16 n112_t.cuts
def n112_K16 := toC16 (n112_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_cfg : DagCfg true n112_R n112_T n112_E n112_t 5 5 2047 21 11 2048 0x10020040080100200400801002004008010020040080100200400801 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n112_PM n112_QM n112_C16 n112_K16 := mkDagCfg n112_B n112_tp (by decide +kernel)
def n112_d5_0 : List (List Nat) := [[w96,w134,w168,w201,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_l5_0 : LevelN true n112_T 5 n112_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x118000011]) n112_cfg (LevelN_nil true n112_T 4) rfl rfl (by decide +kernel)
def n112_d5 : List (List Nat) := n112_d5_0
theorem n112_l5 : LevelN true n112_T 5 n112_d5 := n112_l5_0
def n112_x5 := toC16 n112_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_len5 : 1 = n112_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_L : LowN true n112_R n112_T 6 :=
  lowSearch n112_B n112_l5 (by decide +kernel)

def n126_T : Nat := 0x31e435e0f3eeffea
def n126_R : List Nat := [0,1,2,3,4,5]
def n126_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,2,18),(5,1,33)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_B : baseOK n126_T n126_R n126_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s0 : SliceProp true n126_R n126_T (0x5555555555555555,7,[2,4,5,3,1],false) :=
  mkSlice (w := 0) n126_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s1 : SliceProp true n126_R n126_T (0x333300003333,4,[2,3,0,5],false) :=
  mkSlice (w := 0) n126_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s2 : SliceProp true n126_R n126_T (0xf0f0f0f0f0f0f0f,7,[3,1,4,0,5],false) :=
  mkSlice (w := 0) n126_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s3 : SliceProp true n126_R n126_T (0xf0f00000f0f0,5,[0,1,3,5],false) :=
  mkSlice (w := 4) n126_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s4 : SliceProp true n126_R n126_T (0xff00ff00ff00ff,6,[2,1,4,0,5],false) :=
  mkSlice (w := 0) n126_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s5 : SliceProp true n126_R n126_T (0xff00ff00ff00ff00,7,[1,5,0,4,2],true) :=
  mkSlice (w := 8) n126_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s6 : SliceProp true n126_R n126_T (0xffffffff00000000,8,[2,4,0,3,1],false) :=
  mkSlice (w := 32) n126_B n62_B n62_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s7 : SliceProp true n126_R n126_T (0x9999999999999999,8,[2,4,3,5,0],false) :=
  mkEqSlice (src := 0) (dst := 1) n126_B n69_B n69_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s8 : SliceProp true n126_R n126_T (0x4444444444444444,6,[2,4,5,3],false) :=
  mkSlice (w := 2) n126_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s9 : SliceProp true n126_R n126_T (0x8888888888888888,5,[5,3,4,2],true) :=
  mkSlice (w := 3) n126_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s10 : SliceProp true n126_R n126_T (0x5050505,4,[3,1,4],false) :=
  mkSlice (w := 0) n126_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s11 : SliceProp true n126_R n126_T (0x505000005050,4,[1,3,5],false) :=
  mkSlice (w := 4) n126_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s12 : SliceProp true n126_R n126_T (0x5500550055005500,4,[1,5,4,2],true) :=
  mkSlice (w := 8) n126_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s13 : SliceProp true n126_R n126_T (0xaa00aa00aa00aa00,5,[5,1,4,2],true) :=
  mkSlice (w := 9) n126_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s14 : SliceProp true n126_R n126_T (0x555500005555,5,[3,1,2,5],false) :=
  mkSlice (w := 0) n126_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s15 : SliceProp true n126_R n126_T (0x5555000055550000,5,[2,5,1,3],false) :=
  mkSlice (w := 16) n126_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s16 : SliceProp true n126_R n126_T (0xaaaa0000aaaa0000,5,[5,1,3,2],true) :=
  mkSlice (w := 17) n126_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s17 : SliceProp true n126_R n126_T (0x55555555,6,[2,3,1,4],false) :=
  mkSlice (w := 0) n126_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s18 : SliceProp true n126_R n126_T (0x5555555500000000,5,[2,4,3,1],false) :=
  mkSlice (w := 32) n126_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s19 : SliceProp true n126_R n126_T (0x30300000303,3,[3,0,5],false) :=
  mkSlice (w := 0) n126_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s20 : SliceProp true n126_R n126_T (0xc0c0c0c0c0c0c0c,6,[3,4,0,5],false) :=
  mkSlice (w := 2) n126_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s21 : SliceProp true n126_R n126_T (0xcc00cc00cc00cc,4,[2,4,0,5],false) :=
  mkSlice (w := 2) n126_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s22 : SliceProp true n126_R n126_T (0xcc00cc00cc00cc00,4,[5,4,0,2],true) :=
  mkSlice (w := 10) n126_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s23 : SliceProp true n126_R n126_T (0xcccc0000cccc,6,[2,0,3,5],false) :=
  mkSlice (w := 2) n126_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s24 : SliceProp true n126_R n126_T (0x3333000033330000,4,[2,3,0,5],false) :=
  mkSlice (w := 16) n126_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s25 : SliceProp true n126_R n126_T (0xcccc0000cccc0000,5,[3,5,0,2],true) :=
  mkSlice (w := 18) n126_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s26 : SliceProp true n126_R n126_T (0xcccccccc,5,[2,0,3,4],false) :=
  mkSlice (w := 2) n126_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s27 : SliceProp true n126_R n126_T (0x333300000000,3,[2,3,0],false) :=
  mkSlice (w := 32) n126_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s28 : SliceProp true n126_R n126_T (0xcccccccc00000000,6,[2,4,0,3],false) :=
  mkSlice (w := 34) n126_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s29 : SliceProp true n126_R n126_T (0xf000f000f000f,4,[1,4,0,5],false) :=
  mkSlice (w := 0) n126_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s30 : SliceProp true n126_R n126_T (0xf0f00000f0f0000,6,[1,3,0,5],false) :=
  mkSlice (w := 16) n126_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s31 : SliceProp true n126_R n126_T (0xf0f00000f0f00000,5,[0,1,3,5],false) :=
  mkSlice (w := 20) n126_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s32 : SliceProp true n126_R n126_T (0xf0f0f0f00f0f0f0f,6,[0,2,4,3,1],false) :=
  mkEqSlice (src := 2) (dst := 5) n126_B n112_B n112_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s33 : SliceProp true n126_R n126_T (0xf0f0f0f,5,[0,3,1,4],false) :=
  mkSlice (w := 0) n126_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s34 : SliceProp true n126_R n126_T (0xf0f0f0f00000000,5,[3,1,4,0],false) :=
  mkSlice (w := 32) n126_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s35 : SliceProp true n126_R n126_T (0xf0f000000000,4,[0,1,3],false) :=
  mkSlice (w := 36) n126_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s36 : SliceProp true n126_R n126_T (0xff000000ff,4,[2,0,1,5],false) :=
  mkSlice (w := 0) n126_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s37 : SliceProp true n126_R n126_T (0xff000000ff00,4,[5,1,0,2],true) :=
  mkSlice (w := 8) n126_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s38 : SliceProp true n126_R n126_T (0xff000000ff0000,4,[2,1,0,5],false) :=
  mkSlice (w := 16) n126_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s39 : SliceProp true n126_R n126_T (0xff000000ff000000,5,[1,5,0,2],true) :=
  mkSlice (w := 24) n126_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s40 : SliceProp true n126_R n126_T (0xff00ff00000000,4,[2,1,4,0],false) :=
  mkSlice (w := 32) n126_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s41 : SliceProp true n126_R n126_T (0xff00ff0000000000,4,[1,0,4,2],true) :=
  mkSlice (w := 40) n126_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s42 : SliceProp true n126_R n126_T (0xffff0000,5,[2,0,1,3],false) :=
  mkSlice (w := 16) n126_B n58_B n58_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s43 : SliceProp true n126_R n126_T (0xffff00000000,7,[2,0,3,1],false) :=
  mkSlice (w := 32) n126_B n56_B n56_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_s44 : SliceProp true n126_R n126_T (0xffff000000000000,6,[2,0,1,3],false) :=
  mkSlice (w := 48) n126_B n59_B n59_L (by decide +kernel)
def n126_Z : List SliceD := [(0x5555555555555555,7,[2,4,5,3,1],false),(0x333300003333,4,[2,3,0,5],false),(0xf0f0f0f0f0f0f0f,7,[3,1,4,0,5],false),(0xf0f00000f0f0,5,[0,1,3,5],false),(0xff00ff00ff00ff,6,[2,1,4,0,5],false),(0xff00ff00ff00ff00,7,[1,5,0,4,2],true),(0xffffffff00000000,8,[2,4,0,3,1],false),(0x9999999999999999,8,[2,4,3,5,0],false),(0x4444444444444444,6,[2,4,5,3],false),(0x8888888888888888,5,[5,3,4,2],true),(0x5050505,4,[3,1,4],false),(0x505000005050,4,[1,3,5],false),(0x5500550055005500,4,[1,5,4,2],true),(0xaa00aa00aa00aa00,5,[5,1,4,2],true),(0x555500005555,5,[3,1,2,5],false),(0x5555000055550000,5,[2,5,1,3],false),(0xaaaa0000aaaa0000,5,[5,1,3,2],true),(0x55555555,6,[2,3,1,4],false),(0x5555555500000000,5,[2,4,3,1],false),(0x30300000303,3,[3,0,5],false),(0xc0c0c0c0c0c0c0c,6,[3,4,0,5],false),(0xcc00cc00cc00cc,4,[2,4,0,5],false),(0xcc00cc00cc00cc00,4,[5,4,0,2],true),(0xcccc0000cccc,6,[2,0,3,5],false),(0x3333000033330000,4,[2,3,0,5],false),(0xcccc0000cccc0000,5,[3,5,0,2],true),(0xcccccccc,5,[2,0,3,4],false),(0x333300000000,3,[2,3,0],false),(0xcccccccc00000000,6,[2,4,0,3],false),(0xf000f000f000f,4,[1,4,0,5],false),(0xf0f00000f0f0000,6,[1,3,0,5],false),(0xf0f00000f0f00000,5,[0,1,3,5],false),(0xf0f0f0f00f0f0f0f,6,[0,2,4,3,1],false),(0xf0f0f0f,5,[0,3,1,4],false),(0xf0f0f0f00000000,5,[3,1,4,0],false),(0xf0f000000000,4,[0,1,3],false),(0xff000000ff,4,[2,0,1,5],false),(0xff000000ff00,4,[5,1,0,2],true),(0xff000000ff0000,4,[2,1,0,5],false),(0xff000000ff000000,5,[1,5,0,2],true),(0xff00ff00000000,4,[2,1,4,0],false),(0xff00ff0000000000,4,[1,0,4,2],true),(0xffff0000,5,[2,0,1,3],false),(0xffff00000000,7,[2,0,3,1],false),(0xffff000000000000,6,[2,0,1,3],false)]
theorem n126_Z_ok : ∀ s ∈ n126_Z, SliceProp true n126_R n126_T s := by
  simp only [n126_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n126_s0
  · exact n126_s1
  · exact n126_s2
  · exact n126_s3
  · exact n126_s4
  · exact n126_s5
  · exact n126_s6
  · exact n126_s7
  · exact n126_s8
  · exact n126_s9
  · exact n126_s10
  · exact n126_s11
  · exact n126_s12
  · exact n126_s13
  · exact n126_s14
  · exact n126_s15
  · exact n126_s16
  · exact n126_s17
  · exact n126_s18
  · exact n126_s19
  · exact n126_s20
  · exact n126_s21
  · exact n126_s22
  · exact n126_s23
  · exact n126_s24
  · exact n126_s25
  · exact n126_s26
  · exact n126_s27
  · exact n126_s28
  · exact n126_s29
  · exact n126_s30
  · exact n126_s31
  · exact n126_s32
  · exact n126_s33
  · exact n126_s34
  · exact n126_s35
  · exact n126_s36
  · exact n126_s37
  · exact n126_s38
  · exact n126_s39
  · exact n126_s40
  · exact n126_s41
  · exact n126_s42
  · exact n126_s43
  · exact n126_s44
def n126_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(24,[]),(21,[]),(12,[]),(3,[]),(29,[]),(27,[]),(14,[]),(26,[]),(32,[]),(7,[]),(33,[]),(9,[]),(34,[]),(4,[]),(13,[]),(6,[(0,1,4)]),(31,[]),(6,[(3,1,4)]),(2,[]),(0,[]),(28,[]),(7,[(1,0,4)]),(17,[]),(6,[]),(5,[]),(7,[(2,2,4)]),(38,[]),(36,[]),(40,[]),(16,[]),(43,[(3,1,2)]),(11,[]),(44,[]),(23,[]),(20,[]),(22,[]),(7,[(0,2,4)]),(0,[(0,3,4)]),(43,[]),(0,[(3,1,4)]),(25,[]),(39,[]),(42,[]),(7,[(3,1,4)]),(2,[(2,1,2)]),(7,[(3,0,2)]),(7,[(1,0,1)]),(7,[(1,0,1),(0,4,5)]),(33,[(0,2,3)]),(34,[(0,1,2)]),(14,[(0,1,2)]),(13,[(1,2,3),(0,1,4)]),(29,[(0,0,1)]),(19,[]),(35,[]),(6,[(0,2,4),(1,0,5)]),(9,[(1,2,3)]),(26,[(1,0,3)]),(7,[(2,2,4),(1,0,1)]),(9,[(2,2,3)]),(37,[]),(26,[(3,0,3)]),(8,[]),(6,[(0,2,4)]),(10,[(0,1,2)]),(10,[]),(6,[(0,2,4),(1,0,1)]),(7,[(3,0,1)]),(5,[(2,3,4)]),(28,[(3,0,1)]),(15,[]),(6,[(0,3,4),(1,2,4)]),(7,[(0,0,4)]),(0,[(0,0,4)]),(6,[(1,2,4),(3,0,5)]),(7,[(3,0,4)]),(6,[(1,2,4),(3,1,5)]),(7,[(0,3,4)]),(0,[(0,2,4)]),(6,[(1,2,4)]),(6,[(2,2,4),(1,3,5)]),(6,[(2,2,4),(2,3,5)]),(6,[(2,2,4),(1,1,5)]),(6,[(2,2,4)]),(13,[(1,2,3)]),(7,[(1,0,1),(2,2,4)]),(13,[(2,2,3)]),(7,[(3,0,1),(2,2,4)]),(17,[(0,1,2)]),(6,[(3,2,4)]),(7,[(1,0,2)]),(8,[(1,0,1)]),(6,[(3,2,4),(1,0,1)]),(8,[(3,0,1)]),(3,[(1,0,2)]),(31,[(1,0,2)]),(2,[(1,0,3)]),(33,[(1,0,1)]),(3,[(2,0,2)]),(14,[(0,2,3)]),(26,[(1,1,2)]),(2,[(3,0,3)]),(31,[(2,0,2)]),(6,[(2,2,3),(1,0,2)]),(7,[(0,1,4)]),(13,[(0,1,2)]),(7,[(1,0,4),(0,3,5)]),(20,[(0,2,3)]),(6,[(0,3,4)]),(5,[(0,0,3)]),(6,[(0,1,4),(1,0,2)]),(17,[(2,2,3)]),(10,[(2,1,2)]),(13,[(2,1,2)]),(6,[(3,1,4),(1,0,2)]),(6,[(1,0,2)]),(2,[(0,1,2)]),(16,[(0,1,2)]),(44,[(3,2,3)]),(6,[(1,0,1),(0,4,5)]),(6,[(1,0,1)]),(23,[(1,0,1)]),(6,[(3,0,1)]),(20,[(2,0,2)]),(34,[(0,1,2),(2,0,3)]),(34,[(2,0,3)]),(6,[(3,0,2),(2,3,5)]),(5,[(2,2,4)]),(28,[(3,0,2)]),(6,[(3,0,2),(1,2,3)]),(20,[(1,0,2)]),(39,[(2,2,3)]),(25,[(2,2,3)]),(33,[(0,2,3),(1,0,1)]),(2,[(1,0,3),(0,1,2)]),(9,[(1,2,3),(0,1,4)]),(2,[(0,1,2),(1,0,3)]),(5,[(2,2,4),(2,3,4)]),(28,[(3,0,2),(3,0,1)]),(35,[(1,0,2)]),(6,[(3,0,2)]),(43,[(0,0,3)]),(3,[(1,0,1)]),(33,[(0,2,3),(1,0,4)]),(3,[(2,0,1)]),(2,[(0,1,2),(1,3,5)]),(43,[(0,0,3),(2,2,4)]),(23,[(3,0,1)]),(6,[(0,2,3),(1,0,5)]),(6,[(0,2,3)]),(18,[(1,0,1),(0,3,4)]),(6,[(0,2,3),(1,0,1)]),(20,[(0,0,2)]),(6,[(3,0,1),(0,2,3)]),(23,[(0,1,2)]),(5,[(0,1,2),(1,4,5)]),(6,[(1,0,2),(1,2,3)]),(5,[(0,1,2)]),(42,[(1,1,3)]),(6,[(1,2,3)]),(39,[(0,1,2)]),(25,[(1,0,2)]),(33,[(1,0,1),(0,2,3)]),(25,[(0,1,2)]),(44,[(1,1,3)]),(6,[(1,2,3),(1,0,1)]),(43,[(1,1,2)]),(41,[]),(7,[(1,2,4)]),(7,[(1,2,4),(3,0,5)]),(7,[(1,2,4),(0,3,5)]),(11,[(0,1,2)]),(4,[(0,3,4)]),(6,[(3,0,4)]),(23,[(1,1,2)]),(20,[(3,0,2)]),(23,[(2,1,2)]),(6,[(0,3,4),(1,2,3)]),(6,[(0,1,4),(1,0,5)]),(6,[(1,2,3),(0,1,4)]),(17,[(0,2,3)]),(6,[(0,1,4),(1,2,3)]),(14,[(0,0,3)]),(34,[(2,1,2)]),(6,[(3,1,4),(1,0,5)]),(6,[(3,1,4),(1,2,3)]),(33,[(2,2,3)]),(6,[(1,2,3),(3,0,5)]),(25,[(1,0,2),(3,3,4)]),(25,[(1,0,2),(0,1,4)]),(39,[(3,0,2)]),(33,[(0,2,3),(2,0,4)]),(25,[(3,0,2)]),(5,[(2,3,4),(2,0,5)]),(6,[(3,0,1),(2,4,5)]),(30,[]),(6,[(1,2,3),(3,0,1)]),(30,[(1,1,2)]),(6,[(3,0,1),(1,2,3)]),(23,[(1,1,2),(0,3,4)]),(0,[(0,2,3)]),(6,[(2,2,3),(1,4,5)]),(6,[(2,2,3),(2,4,5)]),(18,[(1,0,1)]),(6,[(2,2,3),(1,0,5)]),(6,[(2,2,3),(1,1,5)]),(6,[(2,2,3)]),(20,[(3,0,2),(2,1,4)]),(33,[(2,0,1),(0,2,3)]),(2,[(3,0,3),(0,1,2)]),(6,[(2,2,3),(1,0,1)]),(6,[(2,2,3),(3,0,1)]),(17,[(3,1,2)]),(6,[(3,2,3),(1,0,5)]),(6,[(3,2,3)]),(23,[(3,1,2)]),(6,[(3,3,4),(3,2,3)]),(6,[(3,2,3),(0,1,4)]),(6,[(3,1,4),(3,2,3)]),(44,[(3,1,3)]),(6,[(3,2,3),(1,0,1)]),(6,[(3,2,3),(3,0,1)]),(30,[(2,1,2)]),(6,[(3,0,1),(3,2,3)]),(2,[(1,2,3)]),(6,[(1,1,2)]),(30,[(0,0,1)]),(6,[(0,3,4),(1,1,2)]),(6,[(3,1,2)]),(44,[(1,1,2)]),(43,[(0,1,3)]),(25,[(2,1,2),(1,3,4)]),(43,[(0,1,2)]),(18,[]),(7,[(2,3,4)]),(20,[(3,2,3)]),(5,[(2,0,4)]),(43,[(0,2,3)]),(18,[(3,1,3)]),(25,[(2,1,2)]),(26,[(1,0,1)]),(7,[(3,3,4)]),(6,[(1,0,4),(3,1,5)]),(6,[(1,0,4)]),(6,[(1,0,1),(2,4,5)]),(7,[(0,2,3)]),(3,[(0,2,3)]),(7,[(3,2,3)]),(7,[(0,2,4),(0,3,4)]),(6,[(0,3,4),(1,0,1)]),(6,[(0,3,4),(1,2,5)]),(6,[(1,0,1),(0,3,4)]),(7,[(3,0,3)]),(5,[(2,1,4)]),(6,[(1,3,4)]),(6,[(1,3,4),(3,1,5)]),(6,[(3,3,4),(1,2,5)]),(6,[(3,3,4)]),(6,[(3,3,4),(1,0,1)]),(6,[(2,3,4),(1,1,5)]),(6,[(2,3,4)]),(28,[(1,0,1)]),(6,[(0,1,4),(1,0,3)]),(6,[(3,0,3),(0,1,4)]),(6,[(1,1,4)]),(28,[(1,0,3)]),(6,[(3,1,4),(1,0,3)]),(6,[(3,1,4),(3,0,3)]),(28,[(3,0,3)]),(11,[(0,0,2)]),(3,[(0,1,3)]),(6,[(1,0,3)]),(5,[(0,0,4)]),(6,[(3,0,3)]),(23,[(3,0,2)]),(2,[(3,1,2)]),(6,[(1,0,1),(3,4,5)]),(43,[(0,0,2)]),(6,[(1,0,1),(0,2,5)]),(34,[(2,2,3)]),(6,[(1,0,1),(3,2,5)]),(7,[(1,0,1),(2,4,5)]),(2,[(0,1,2),(2,3,5)]),(2,[(0,1,2),(1,0,5)]),(44,[(1,2,3)]),(6,[(1,1,3),(3,2,5)]),(6,[(1,1,3)]),(6,[(3,1,3),(1,2,5)]),(6,[(3,1,3)]),(43,[(3,2,3)])]
def n126_t : Tabs := (n126_C.map (mkCut true n126_Z),[],[[]],[1,3,5,6,7,8,9,10,11,12,13,14,15,17,18,19,21,22,23,24,25,28,29,30,31,37,38,39,40,42,44,45,50,53,54,55,56,60,61],[0,2,4,16,20,26,27,32,33,34,35,36,41,43,46,47,48,49,51,52,57,58,59,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_tp : TabsP true n126_R n126_T n126_t :=
  mkTabsP (cutsGood n126_Z_ok (by decide +kernel)) (by decide +kernel)
def n126_PM : List Nat := [2,8,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x10000000,0x20000000,0x40000000,0x80000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x40000000000,0x100000000000,0x200000000000,0x4000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x1000000000000000,0x2000000000000000]
def n126_QM : List Nat := [1,4,16,0x10000,0x100000,0x4000000,0x8000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x20000000000,0x80000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x8000000000000,0x10000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x4000000000000000,0x8000000000000000]
def n126_C16 := toC16 n126_t.cuts
def n126_K16 := toC16 (n126_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_cfg : DagCfg true n126_R n126_T n126_E n126_t 291 291 33554431 39 25 33554432 0x4000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n126_PM n126_QM n126_C16 n126_K16 := mkDagCfg n126_B n126_tp (by decide +kernel)
def n126_d4_0 : List (List Nat) := [[w96,w115,w168,w175,w232],[w67,w96,w115,w168,w232],[w39,w115,w147,w168,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l4_0 : LevelN true n126_T 4 n126_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 256 8 [0x88]) n126_cfg (LevelN_nil true n126_T 3) rfl rfl (by decide +kernel)
def n126_d4 : List (List Nat) := n126_d4_0
theorem n126_l4 : LevelN true n126_T 4 n126_d4 := n126_l4_0
def n126_x4 := toC16 n126_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_len4 : 3 = n126_d4.length := by decide +kernel
def n126_d5_0 : List (List Nat) := [[w96,w115,w131,w168,w184,w201],[w45,w96,w131,w168,w184,w201],[w12,w96,w131,w168,w174,w232],[w21,w115,w131,w168,w208,w232],[w21,w115,w162,w168,w201,w232],[w96,w131,w137,w168,w201,w232],[w21,w96,w115,w168,w209,w232],[w96,w131,w168,w175,w201,w232],[w23,w96,w131,w168,w201,w232],[w54,w96,w131,w168,w201,w232],[w95,w115,w131,w168,w208,w232],[w131,w145,w168,w208,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l5_0 : LevelN true n126_T 5 n126_d5_0 :=
  levelStep_fast (nl := 3) (nx := n126_x4) (hintWords 512 7 [0x8072343b0d04039,0x1000851a2151034,0x48c6a8591a200c3a,0x2fd7e35198d548a2,0xbf]) n126_cfg n126_l4 n126_len4 rfl (by decide +kernel)
def n126_d5_1 : List (List Nat) := [[w39,w115,w131,w168,w208,w232],[w50,w96,w115,w131,w168,w232],[w122,w162,w168,w201,w232],[w12,w66,w96,w131,w168,w232],[w45,w58,w96,w168,w201,w232],[w95,w115,w162,w168,w201,w232],[w96,w131,w156,w168,w201,w232],[w95,w96,w115,w168,w209,w232],[w67,w96,w131,w168,w201,w232],[w96,w99,w131,w168,w201,w232],[w96,w106,w131,w168,w201,w232],[w96,w118,w131,w177,w201,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l5_1 : LevelN true n126_T 5 n126_d5_1 :=
  levelStep_fast (nl := 3) (nx := n126_x4) (hintWords 512 7 [0xcc00c13b2218288,0x14834030d06636,0x1949241a0e80835,0x1c8807324]) n126_cfg n126_l4 n126_len4 rfl (by decide +kernel)
def n126_d5_2 : List (List Nat) := [[w96,w115,w131,w177,w201,w232],[w45,w96,w131,w177,w201,w232],[w28,w96,w118,w131,w201,w232],[w96,w118,w131,w158,w168,w201],[w39,w115,w162,w168,w201,w232],[w41,w96,w115,w168,w201,w232],[w39,w131,w157,w168,w201,w232],[w27,w96,w115,w131,w201,w232],[w96,w115,w131,w155,w168,w201],[w115,w157,w168,w209,w232],[w27,w115,w131,w157,w201,w232],[w115,w131,w155,w157,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l5_2 : LevelN true n126_T 5 n126_d5_2 :=
  levelStep_fast (nl := 3) (nx := n126_x4) (hintWords 256 8 [0x3420393476342039,0x333500bf3488c188,0x3339064133333534,0x3476344139347634,0x8888343534003400,0x3441763434330634,0x7634]) n126_cfg n126_l4 n126_len4 rfl (by decide +kernel)
def n126_d5_3 : List (List Nat) := [[w35,w131,w157,w168,w201,w232],[w39,w96,w115,w168,w209,w232],[w39,w115,w168,w209,w232],[w51,w96,w115,w168,w232],[w35,w96,w115,w168,w209,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l5_3 : LevelN true n126_T 5 n126_d5_3 :=
  levelStep_fast (nl := 3) (nx := n126_x4) (hintWords 512 7 [0xd0ecc11a1d91035,0x22110c1004958200,0x35000000034]) n126_cfg n126_l4 n126_len4 rfl (by decide +kernel)
def n126_d5 : List (List Nat) := ((n126_d5_0 ++ n126_d5_1) ++ (n126_d5_2 ++ n126_d5_3))
theorem n126_l5 : LevelN true n126_T 5 n126_d5 := (LevelN_append (LevelN_append n126_l5_0 n126_l5_1) (LevelN_append n126_l5_2 n126_l5_3))
def n126_x5 := toC16 n126_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_len5 : 41 = n126_d5.length := by decide +kernel
def n126_d6_0 : List (List Nat) := [[w96,w115,w131,w168,w201,w232],[w74,w96,w131,w168,w201,w232],[w34,w134,w168,w184,w201,w208],[w96,w115,w131,w168,w186,w201,w232],[w45,w96,w131,w168,w186,w201,w232],[w96,w131,w168,w184,w201],[w96,w131,w168,w174,w201,w232],[w21,w131,w168,w201,w208,w232],[w21,w131,w162,w168,w201,w232],[w21,w96,w115,w131,w168,w201,w232],[w21,w96,w131,w168,w201,w209,w232],[w12,w21,w96,w131,w168,w201,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l6_0 : LevelN true n126_T 6 n126_d6_0 :=
  levelStep_fast (nl := 41) (nx := n126_x5) (hintWords 512 7 [0x800033180006000,0x35150006800,0x6a001a8006a00,0x5235000180006,0xa400331a8e46a00,0x6a351a8d40035,0xcc6a3a1a8186a00,0x188be5f1e17c0000,0x190c63c310f0785f,0x8003b0d04039,0xd440390348c6841,0x80ef241a1046a04,0x100839100803c39,0xd07431188e80804,0x100839100d03c39,0x48c7431188e80804,0x100804024906834,0xe8623a020100804,0xc46a331a8e46a31,0xa40035198d46a35,0xd46a35928d46a00,0x186a351a8d46a35,0x17cbe391a9f47435,0x218be351a8d46a5f,0x2110a8542498be87,0x17cbe3518a106a5f,0x84420ccc689,0x23d1e3447a3c6c36,0x2164e8f428cd2290,0x2110a35478c46a85,0x1248f47a490a85,0xd45400148000928,0x4a408319349c661e,0x4a46685950107204,0x780800958000831,0x109251a0c40833]) n126_cfg n126_l5 n126_len5 rfl (by decide +kernel)
def n126_d6_1 : List (List Nat) := [[w21,w45,w96,w131,w168,w201,w232],[w60,w96,w131,w168,w201,w232],[w95,w131,w168,w201,w208,w232],[w96,w118,w131,w168,w208,w232],[w96,w125,w131,w168,w201,w232],[w96,w134,w168,w191,w201,w207],[w96,w134,w168,w169,w201,w207],[w33,w96,w131,w134,w201,w232],[w33,w96,w131,w201,w232],[w96,w115,w131,w134,w168,w208,w232],[w96,w131,w134,w168,w201,w207],[w38,w131,w168,w201,w208,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l6_1 : LevelN true n126_T 6 n126_d6_1 :=
  levelStep_fast (nl := 41) (nx := n126_x5) (hintWords 512 7 [0x7926291a8125835,0x6000428c40833,0xd40036000000033,0xc001a8006800,0xd400341a0cc0006,0x2186a352f97d46a2,0x29148a196a190ca1,0xcd0c8650a194aa3,0x194206432850c33,0x20c72a21c8cc6632,0x2c0682a1c9706a35,0xe472391c8a47239,0xcc6000,0xd40036000000000,0xc001a8007200,0xc4743a1d0c47406,0xf87c3d1e8e87431,0x100804158e87a3e,0xe472391caf47204,0xdc72341c8a80804,0x100804020e46e39,0x100804020100804,0xe44004020100804,0xd072341c880401e,0xd05439100e44039,0xa86e371b8dc5434,0x2205488100d05434,0xac723a1d0e57c39,0xe8623a188f4743a,0xe8743a1d0d0742a,0x2886a5f2f8e4723a,0x2190cbf514b86aa2,0x24522bf0000144a2,0x10580bf198cc40bf,0x180bf]) n126_cfg n126_l5 n126_len5 rfl (by decide +kernel)
def n126_d6_2 : List (List Nat) := [[w96,w115,w131,w168,w208,w232],[w96,w124,w131,w168,w201,w232],[w96,w131,w168,w201,w207],[w96,w109,w134,w168,w201,w207],[w96,w122,w168,w201,w232],[w96,w135,w168,w201,w232],[w96,w122,w131,w168,w201,w232],[w11,w131,w162,w168,w201,w232],[w82,w96,w131,w168,w201,w232],[w65,w96,w118,w131,w168,w232],[w14,w65,w96,w131,w168,w232],[w65,w96,w115,w131,w134,w168,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l6_2 : LevelN true n126_T 6 n126_d6_2 :=
  levelStep_fast (nl := 41) (nx := n126_x5) (hintWords 512 7 [0x2891020978ccec33,0xd46b263b2214476,0xa455301a0d0ed2d,0xa8542a14a205288,0x6630000c0002a,0x6000,0x68001a8006c00,0x6806000180035,0xc472415607872ac,0xe468391a0c46231,0xc462311d0c4623a,0xc4742a1a0d0543a,0xe86231188c47431,0xe862311d0e86231,0x1763e1d0f87a3d,0xd06c00100ce6234,0xd0662a1a0cc6c33,0xd80034030186620,0x54001a0006c00,0xa86c341b0180006,0x180c2a100d80c36,0xd06634198d06634,0xcc68331a0806620,0x10468331a0806634,0xd06829148cc5229,0xd05429148a45229,0xa84020100805434,0xcc0030000d05434,0x4c40034000004000,0x20150000033,0x60001a8006c00,0xd80006000180035,0x54001a0006c00,0x6834000180006,0xe4728f478d06931,0xd06834198cd2090,0xd06a351998c6663,0x6000688d082d1,0xd80000000000033,0x6a001d0006a00,0xd46a391a8180006,0xd46a35148d46a30,0xcc72341a0d46a33,0xe452391c8d46833,0xa85229]) n126_cfg n126_l5 n126_len5 rfl (by decide +kernel)
def n126_d6_3 : List (List Nat) := [[w12,w65,w96,w131,w134,w168,w232],[w81,w96,w131,w168,w201,w232],[w65,w96,w115,w131,w168,w232],[w12,w65,w96,w131,w168,w232],[w66,w96,w131,w168,w201,w232],[w58,w96,w131,w168,w201,w232],[w95,w131,w162,w168,w201,w232],[w95,w96,w115,w131,w168,w201,w232],[w95,w96,w131,w168,w201,w209,w232],[w12,w95,w96,w131,w168,w201,w232],[w45,w95,w96,w131,w168,w201,w232],[w79,w96,w131,w168,w201,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l6_3 : LevelN true n126_T 6 n126_d6_3 :=
  levelStep_fast (nl := 41) (nx := n126_x5) (hintWords 512 7 [0x33000c0001b,0x68001a8006c00,0x6006000180035,0xa46a35150d46a00,0xd46a29148d46a35,0xd510881a8cc6a35,0xd46a33198d06834,0xe46a351a0a46834,0xd45200190cc6a35,0xd46a351a8d46a00,0xcc6a351d0d40c35,0xe86a351acc86a35,0xc86600000c00000,0x6a001b0000000,0x180006000d40034,0x6c00000cc0000,0x180c00000180133,0xcd2090480d11e8f,0xcd20a4482926833,0xc80ca40324142a4,0xce6a00732412090,0xcc3c35150005200,0xd06736190ea5b34,0xc8753619a926e33,0xc8661e198027000,0xd6723550cc8683a,0x4cc523a190cc3c33,0x33000e800a4,0x6a001b0000000,0x180006000d4003a,0x30e80000]) n126_cfg n126_l5 n126_len5 rfl (by decide +kernel)
def n126_d6_4 : List (List Nat) := [[w96,w118,w134,w177,w201,w230,w232],[w96,w131,w134,w177,w201,w232],[w96,w131,w177,w201,w232],[w90,w96,w134,w168,w169,w201,w232],[w90,w96,w131,w134,w168,w201,w232],[w90,w96,w131,w168,w201,w232],[w72,w96,w118,w131,w168,w201,w232],[w77,w96,w131,w168,w201,w232],[w72,w96,w115,w131,w168,w201,w232],[w45,w72,w96,w131,w168,w201,w232],[w28,w96,w118,w134,w201,w230,w232],[w96,w118,w134,w158,w168,w201,w230]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l6_4 : LevelN true n126_T 6 n126_d6_4 :=
  levelStep_fast (nl := 41) (nx := n126_x5) (hintWords 512 7 [0xe5d0399d0e44039,0x1008201c8e4743a,0xd0753a020100804,0xe4403a1d0e8743a,0x1008041c880401e,0xe440340f0e46804,0x1008041d0c4623a,0xc4753c1a0d27604,0x100804020107431,0xe862311d0100804,0xd47400030d808b8,0xd46a32190d46a00,0xd46a001a8d00033,0xd40c351a8d46a35,0xd062351a8d4723a,0x4e8003a4b8007435,0xc800001c8807235,0x198000032,0xd40034000d40036,0x30030000c00,0x25c0006000186200,0xd040391acec003a,0xe474354b8d46876,0x27d3d1a0d67820]) n126_cfg n126_l5 n126_len5 rfl (by decide +kernel)
def n126_d6_5 : List (List Nat) := [[w34,w96,w118,w134,w158,w168,w201],[w96,w118,w131,w159,w168,w201,w232],[w52,w96,w131,w168,w201,w232],[w96,w131,w168,w187,w201,w232],[w134,w168,w191,w193,w201,w232],[w96,w121,w131,w168,w201,w232],[w96,w105,w131,w134,w168,w201,w232],[w131,w134,w157,w168,w201,w232],[w46,w96,w131,w134,w168,w201,w232],[w15,w96,w131,w168,w201,w232],[w96,w119,w131,w168,w201,w232],[w75,w96,w131,w168,w201,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l6_5 : LevelN true n126_T 6 n126_d6_5 :=
  levelStep_fast (nl := 41) (nx := n126_x5) (hintWords 512 7 [0xd4733d1a8cc6a00,0x236008d80d3e,0x11a8000201,0xd802360086c0235,0xe46a010086c5401,0x806a201a8cc3c35,0xd46c35000d80035,0xd46a35000d46a35,0xd46c3a1a8186a35,0xd4361e1b0d86a36,0x72392f8d8381c,0x1b150006630,0x6a001b0000000,0x180006000d4001b,0x351d0000000,0xc000001b0000000,0x6a001b0006000,0x180006000d40039,0xd47400030e47236,0xcc003a000000000,0x6c00000000000,0x180035000e80035,0x6c36030e80c00,0x663a,0x74001a8006c00,0xe46a06000180035,0xd400351a0006635,0x186a00000d46a35,0x66351a0d07435,0]) n126_cfg n126_l5 n126_len5 rfl (by decide +kernel)
def n126_d6_6 : List (List Nat) := [[w96,w115,w162,w168,w201,w232],[w29,w96,w131,w201,w232],[w96,w131,w153,w168,w201,w232],[w96,w131,w161,w168,w201],[w96,w131,w168,w205,w232],[w96,w131,w145,w168,w201,w232],[w96,w131,w145,w168,w232],[w96,w105,w131,w168,w201,w232],[w57,w96,w115,w168,w201,w232],[w45,w57,w96,w168,w201,w232],[w96,w115,w131,w157,w168,w201,w232],[w115,w131,w157,w168,w201,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l6_6 : LevelN true n126_T 6 n126_d6_6 :=
  levelStep_fast (nl := 41) (nx := n126_x5) (hintWords 512 7 [0x209f8cc6833,0x22068761a2224e34,0xd068291a5006934,0xd11034148d11034,0x100804020100834,0x100804020100804,0xcc6633198100804,0xcc6633198786633,0xa46834148cc6633,0xdc6837148a45229,0xd466301a8c06a34,0xd000351a8d47200,0xd46a351a8d06a00,0xe86a061a8d46a35,0xc4623a1c8a47229,0xe46831188c4623a,0xc4623a1c904681e,0xd0523a188c4623a,0xe8623a188e85234,0xc46231188c47431,0x8068331a0cc6833,0xd06634198d04033,0xa48234198d04033,0xa46834148a46629,0xd0682a148a45229,0xd0542010080402a,0xd472001a0d0682a,0xd440351a8806a33,0x52001a8d4672e,0xd46a35148a46a35,0xd40c351a8d46a35,0x25c6a351a8d46a3a,0xa46629148cc8235,0xd44033970806a20,0xcc40331a8cc4035,0xa46a35148a46a20,0xd45229148a46a33,0x1046a971a8d46a35,0xcc7235100d44035,0x6a34000d47235,0xd400001a8d46a35,0xd00000000e86a06,0xd00000000a80000,0x660000000002a,0xcc68291a0011088,0xd068341a0000033,0xd4ec001a0028200,0xaa84351a0006833,0x50400000001a8635,0xd40035000d40020,0x34030000c00,0x1da8a35000028835,0x1a8c35]) n126_cfg n126_l5 n126_len5 rfl (by decide +kernel)
def n126_d6_7 : List (List Nat) := [[w131,w157,w168,w201,w232],[w39,w96,w115,w131,w168,w201,w232],[w39,w115,w131,w168,w201,w232],[w39,w131,w168,w201,w232],[w96,w115,w168,w209,w232],[w35,w96,w115,w131,w168,w201,w232],[w35,w96,w131,w168,w201,w209,w232],[w12,w35,w96,w131,w168,w201,w232],[w35,w45,w96,w131,w168,w201,w232],[w46,w96,w131,w168,w201,w232],[w96,w117,w131,w168,w201,w232],[w13,w96,w131,w168,w201,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l6_7 : LevelN true n126_T 6 n126_d6_7 :=
  levelStep_fast (nl := 41) (nx := n126_x5) (hintWords 512 7 [0x6c00510006000,0x180035000d00035,0x783c390f0d40c00,0x783c351a0e46a35,0xd46a351c8780c06,0x186b471a8186a35,0xd454001a0c06835,0xd65e009f8028200,0x4bc013f180028348,0xd40035000000035,0xc00030006a00,0x818200000029235,0xd466201a8800033,0xcc4035198817e35,0xd40036000800c06,0xc001a8018200,0x186a351a8d46a06,0x17e35030d44035,0xd06a00a4d228834,0xd068291a0d06b29,0xd400340301a6c76,0x180029a50a46a00,0xd452351a0d40c00,0xd00c0614d2c6a06,0x184147000106400,0xc80835a58d46a06,0xea38041d52c6404,0xc40804000c80032,0xd408321a8d87432,0xe46a351d0c87404,0xd400351a0006635,0x186a00000d46a35,0xd400003b8c47435,0x786a391a8e86a35,0x6a411a8806a33,0xd46a351a8006a06,0x180c35030006a35,0xcc0030000186a35,0x6a001b0000000,0x180006000d40034,0xd80c001a8000c31,54]) n126_cfg n126_l5 n126_len5 rfl (by decide +kernel)
def n126_d6_8 : List (List Nat) := [[w96,w116,w131,w168,w201,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l6_8 : LevelN true n126_T 6 n126_d6_8 :=
  levelStep_fast (nl := 41) (nx := n126_x5) (hintWords 64 10 [0x34020033c00c00,0xd40c80d40d80000,0x180034180180]) n126_cfg n126_l5 n126_len5 rfl (by decide +kernel)
def n126_d6 : List (List Nat) := (((n126_d6_0 ++ n126_d6_1) ++ (n126_d6_2 ++ n126_d6_3)) ++ ((n126_d6_4 ++ n126_d6_5) ++ (n126_d6_6 ++ (n126_d6_7 ++ n126_d6_8))))
theorem n126_l6 : LevelN true n126_T 6 n126_d6 := (LevelN_append (LevelN_append (LevelN_append n126_l6_0 n126_l6_1) (LevelN_append n126_l6_2 n126_l6_3)) (LevelN_append (LevelN_append n126_l6_4 n126_l6_5) (LevelN_append n126_l6_6 (LevelN_append n126_l6_7 n126_l6_8))))
def n126_x6 := toC16 n126_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_len6 : 97 = n126_d6.length := by decide +kernel
def n126_d7_0 : List (List Nat) := [[w96,w131,w168,w201,w232],[w74,w96,w134,w168,w201,w230,w232],[w34,w74,w96,w134,w168,w201,w232],[w78,w96,w131,w168,w201,w232],[w40,w96,w118,w168,w201,w213,w232],[w59,w96,w118,w168,w201,w230,w232],[w34,w59,w96,w118,w168,w201,w232],[w59,w96,w131,w168,w201,w232],[w34,w134,w168,w186,w201,w208,w232],[w134,w168,w184,w201,w208,w213],[w96,w114,w127,w168,w201,w232],[w96,w118,w134,w168,w184,w201,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l7_0 : LevelN true n126_T 7 n126_d7_0 :=
  levelStep_fast (nl := 97) (nx := n126_x6) (hintWords 512 7 [0x100831180a45220,0xc8621e150a84031,0x48c6204020c46232,0xc46432188a45429,0xc40831020c40831,0xe40a31190c86204,0x1402051d0040e05,0x40a01008140a05,0xe47405068143601,0x6c72010081c0a3b,0x6c0a1c0286c3724,0x70781c028003800,0xf40007028f40a05,0xa05028140005,0x1c0e3e028180a00,0xc06033000000e05,0x800148004000,0x1000041b0c40030,0x5439100006236,0xc80c3100490722a,0xa47200188186400,0xd866391b0005233,0x180c331c8cc7233,0xa40036000d80039,0xd80c00030005200,0x806c061b0806c20,0xc0003208180c41,0xc06030180c0602,0x8c06020180c060f,0x45401009540222,0x40201009540201,0x472390081c0201,0x40000000040256,0x700000ae00,0x1c0000000007a00,0xc06058000f07800,0x100029000c00029,0x836188004000,0xa86030000c46c04,0x1862002e0c06000,0xc00031030c80032,0x807236000a45230,0x1840391a0e46836,0x6c001b0007206,0x180006000a40034,0xd80c36100d86836,0xf0be34030188220,0xf0783c2f97cbe5f,0x17c0a3c0297cbe3c,0x17c0a5f0297cbe61,0x494c45f02814163c,0x188783c0398cbe5f,0x194ca6532994be5f,0x30ca0c06194180c,0x180ca0c2f9941865,0x188be622f994be0c,0x17cc45f3117cc45f,0x1964a5f2f878be5f,0x194180c3283cca0f,0x17cca1e3017c180c,0x180c05f0603c1817,0x1a4005f30180be5f,0x100800001a46669,0x1008331b0000804,0xcc1833060cc6c04,0x800000300c06,0xd80036020000004,0x18000c000300004,0x1000041b0000c00,0x180004000100036,0xd80836020d80c00,0x1a80c061b8106c06,0x80b264060301864,0x3c180c06030106b,0x2c0804058201e0c,0x101008040201008,0x201e08040102211,0x1008361b01008]) n126_cfg n126_l6 n126_len6 rfl (by decide +kernel)
def n126_d7_1 : List (List Nat) := [[w96,w127,w134,w168,w179,w201,w232],[w96,w127,w134,w168,w184,w201],[w5,w96,w134,w168,w179,w201,w232],[w5,w96,w134,w168,w184,w201],[w96,w131,w168,w186,w201,w232],[w96,w134,w168,w184,w201,w230],[w34,w96,w134,w168,w184,w201],[w96,w134,w168,w174,w201,w230,w232],[w34,w96,w134,w168,w174,w201,w232],[w21,w134,w168,w201,w208,w230,w232],[w21,w34,w134,w168,w201,w208,w232],[w21,w96,w131,w168,w201,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l7_1 : LevelN true n126_T 7 n126_d7_1 :=
  levelStep_fast (nl := 97) (nx := n126_x6) (hintWords 512 7 [0x8043d060081802,0x10041c01008040c,0x86a0200070001c,0xf40802010000400,0x180402010080802,0x100804020101002,0x10080832020c804,0x1901064041900804,0x10080c10190180c,0x100804020100808,0x100804020200804,0x100804020100804,0x201008040200804,0x100804020201008,0x201008020100804,0x6c001b020083808,0x1c1802060080400,0x402010300402,0x86c04010080002,0x80c02010080404,0x100811088442208,0x440804020102204,0x441008040201008,0x201008040442211,0x201008088100811,0x30e00c060301808,0x201008040100808,0x101008040201008,0x200811020440808,0x803c39100201008,0x1008043a8107220,0xe46804188100804,0xc864311c880681e,0x1040804020100831,0x4985204020100804,0xc4643218c9c6834,0x100804020100804,0x108204020100804,0x100804020a80804,0xc80804020125031,0xc46432188100878,0x1008041c8e87439,0xe4aa3a0582c7404,0x1008041c880aa1e,0xe87404020100804,0x1074551d1b0743a,0x100804024a0086c,0x100804020100804,0x2c7404020100804,0x10080402010163a,0x10080402010080b,0x100804020100804,0x2c080402010086c,0x100804020100804,0x1008041e1907c64,0xf0c83e3202cc804,0x1008041e080c925,0xf8d83e1f0f87c04,0x100804020107c57,0x2c7c0b1f0100804,0x141605038147205,0x474010281c0a05,0x6e521b3e1f00a05,0x140a05028140a1b,0x40205028143805,0x6c0a3a028340a1b,0xa1c3e0700a7e,0xf40a1c02814001c,0x140a05038140e05,0x140a001f0000a07,0x140a05028140a7c,0x1f87c05030140a05,0x140a050297cbe05,0x21508832f984c45f,0x210be5f9517d0685,0x17cbe0505a100a5f,0x17cbe0731984be5f,0x14be5f422106c36,0x20cbe622f8140a05,0x20cbe612f97cbe5f,0x1cc60502a2d168a,0x10083102011188a,0x111c04020105204,0x105404020100804,0xc80804024a40804,0x4ac4033188100804,0x100804020804033,0xce542019810ea04,0x106233190cc4020,0x4b65804020100875,0x106232190c65f2e,0x100804020100875,0xc86431021d40804,49]) n126_cfg n126_l6 n126_len6 rfl (by decide +kernel)
def n126_d7_2 : List (List Nat) := [[w89,w96,w131,w168,w201,w232],[w134,w168,w185,w201,w208,w213,w232],[w95,w134,w168,w201,w208,w230,w232],[w134,w168,w177,w201,w208,w213,w232],[w56,w96,w134,w168,w201,w213,w232],[w96,w107,w127,w168,w201,w208,w232],[w33,w96,w107,w134,w201,w213,w232],[w25,w96,w134,w168,w201,w207,w213],[w96,w118,w134,w168,w208,w230,w232],[w34,w96,w118,w134,w168,w208,w232],[w96,w125,w134,w168,w201,w230,w232],[w34,w96,w125,w134,w168,w201,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l7_2 : LevelN true n126_T 7 n126_d7_2 :=
  levelStep_fast (nl := 97) (nx := n126_x6) (hintWords 512 7 [0xa468201a8a85433,0xd46235980d05235,0x806a311a8106a04,0xc86a321a0c46a1e,0xd468331a0cc6234,0xcc54201a0d46634,0xd06634198806a2a,0xd068351a8cc4035,0xd46a414ba5c8235,0xd44035100d46a35,0x180be9c1f8d06a34,0x17cbe620180d3a62,0x8045f2f994be5f,0x30ca5f2f97cbe62,0x1893a620398cbe5f,0x284c4050297cbe9d,0x171425c31188c462,0x1894c624fa7e629f,0x1c0e623101c0ea1,0x284c462509893e9f,0x30be624f9881a62,0x17cbe5f2f980be0c,0x8045f3297cbe1e,0x188186301994be05,0x80aa90380cc20c,0xc04000100c0000,0x3018080a04,0x200c06040000201,0x30c46202814c20c,0x224186130830180c,0xfcbe332f8cc400c,0x2186a351a8cc6a33,0x310e2a150a90e86,0x21c408900030000c,0xd45200060010e87,0x1018041a810620c,0xc4100c198cc4089,0x140808190181806,0x301004010081804,0xc080455184180c,0x100804088102203,0x2ac1803020440804,0xd5808040201603,0x2b01008040215a03,0xf4562b560ad4e3d,0x2010080402c180b,0x1c0e0b058201008,0x1700a05418e47239,0xa85439580e4aa39,0x4c854391d0e4723a,0xe4543c1c8e47239,0x1c0e39150f07839,0x1780a05418f0783c,0xf47c3c588f47a3c,0x1c5e011e0f07c3d,0xd80201008045e01,0x40a011c8040a01,0xe8020d008040201,0x40133008000239,0,0xe44000040000,0x6c00000000044,0x180005000f40005,0xf40c00]) n126_cfg n126_l6 n126_len6 rfl (by decide +kernel)
def n126_d7_3 : List (List Nat) := [[w96,w134,w168,w191,w201,w208,w232],[w96,w127,w134,w168,w201,w207],[w96,w134,w168,w169,w201,w208,w232],[w5,w96,w134,w168,w201,w207],[w96,w110,w134,w168,w201,w213,w232],[w33,w96,w134,w201,w230,w232],[w96,w131,w134,w168,w201,w208,w232],[w96,w131,w168,w201,w208,w232],[w96,w134,w168,w201,w207,w230],[w96,w109,w134,w168,w201,w208,w232],[w34,w96,w134,w168,w201,w207],[w96,w123,w168,w201,w230,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l7_3 : LevelN true n126_T 7 n126_d7_3 :=
  levelStep_fast (nl := 97) (nx := n126_x6) (hintWords 512 7 [0x1c40072f97cbe5f,0x2247239100e47239,0xe4722a100e47239,0xf474361d0d87239,0x106c043a8e46c3d,0xd80836100800839,0xca683a1c81c0e04,0x316e3d1d2cc6439,0x216e085b8f56ab7,0xf47ab718adc18b7,0xac10085b8216e0c,0xc54e3d9a2b07a08,0xf4103d1e8f47a3d,0x201008040c41008,0x201008040f47a08,0x2010ac1e8f46208,0x17c7a081e8201008,0xf0783c1e0a8785f,0xf07a3c1e0f07820,0xa8723e1b0f86c3c,0xd80836020d80836,0x2e26a3e1e0f05404,0xac562b1f2e5703c,0x4d456bb040ac102b,0xac562b15aec562b,0x201008040201008,0x3018bb060317608,0x20100804020180c,0x201008040201008,0x2ece4bb040201008,0x20100804020102a,0x600010001008,0x6c00000000007,0x20000c0002,0xd80c00030000000,0x800000300000,0x100804020000200,0x100804020100804,0x100804020100804,0xe47239020100804,0x1008392a8e4aa39,0xa872201c8800804,0x4dc0936020e4aa39,0xe46e04020100804,0x100804020107237,0x100855151545404,0xe47239510e40804,0xe4722a1ca0c7239,0xe4722a1c9707239,0xa40039000aa703d,0x4c854391c8807289,0xe40039150d07239,0xc07200148e47533,0xe54a39208a4723a,0xe40836021d47236,0x1a723a1c8e45536,0x7872201d1e00c39,0x803c39448e67420,0xa8682a100d0732a,0x4c4402a0f0e45439,0x8040870f0e44039,0xa854341a4ec5439,0xa86039148e6782a,0xd0544152a948229,0xe4ea2a188a85434,0x4dc5404150c47204,0xa85434102244089,0xc4542a1a0a8682a,0x1e0642a150c8733d,0x2c723a1d0e46239,0xe4aa392a82c160b,0xac562b1d02c163a,0xe8543a058e8162b,0xac743a1d0e87455,0xe8562b1d4f45739,0x2c740b0582c162b,0x2c742b0582c740b,0xe8562b158ac740b,0x3080e831e02c740b,0xf4785e1e0f07807,0x88003c000e4783d,0x7c001e0f0403c,0x1c0e041b0106c3e,0x30c0c3c034f87c3c,0x29c7ab71eadc7a3e,0x2c560b9f3207a3e,0xf4163d1e8f47a3d,0x2d6e3c5b8f96e3e,0x2dc783d1eadc16b7,0xf8163e058f96e0b,0xf87c3e1f0f47a45,0x2c7c0b1e8f4163e,0x47a0b1e8f87c0b,0xd80e551b0040e55,0xd84055038a8aa07,0x1540e55038d80201,0x4aa011b0046c01,0x4033f15170022a,0x10802cc008a8022a,0x1c0e36150d8aa36,0x40236100d84036,0x46c55151545436,0x236]) n126_cfg n126_l6 n126_len6 rfl (by decide +kernel)
def n126_d7_4 : List (List Nat) := [[w34,w96,w123,w168,w201,w232],[w96,w134,w168,w201,w206,w232],[w11,w96,w131,w168,w201,w232],[w82,w96,w134,w168,w201,w230,w232],[w34,w82,w96,w134,w168,w201,w232],[w96,w107,w134,w176,w201,w213,w232],[w96,w113,w134,w168,w201,w213,w232],[w96,w134,w143,w168,w201,w213,w232],[w65,w96,w107,w127,w168,w201,w232],[w65,w96,w118,w134,w168,w230,w232],[w34,w65,w96,w118,w134,w168,w232],[w14,w65,w96,w134,w168,w230,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l7_4 : LevelN true n126_T 7 n126_d7_4 :=
  levelStep_fast (nl := 97) (nx := n126_x6) (hintWords 512 7 [0xe00038000e00,0x54071b1780000,0x180006000f4003d,0x1c0e360001c0e00,0x1c0e3d038f40e36,0x6c00038180c07,0x1800b1000f40036,0xd8403d1e8d80c00,0xf40c3d228806c06,0x80aa361b01caa36,0x1c5455038d84007,0x1c6c072a8d84055,0xd86c361b1540e55,0xa8b836150d8aa36,0xd85436150d86d3f,0xa86c551b3406ccc,0xd808361b0106c36,0xd854551b0806c20,0xd854362a8a8aa2a,0xa85433100a8662a,0xa8542919d00522a,0xcc082a188ce7f41,0xcc542a1a0c45404,0xc45432198c85431,0xcc682019d086833,0xa86634100cc4034,0x80662a100d05434,0xcc40d2208d06634,0x25c822a1a0d054d2,0x34854341a0a88297,0xd0543415081a420,0x40201038045e01,0x14023a008140236,0x41a01008040201,0x40005008045e3a,0x40143,0x200000000000,0xd800000001c0044,0xa001e8000a00,0x140000220180006,0x100a05028300a0c,0x80402020140a05,0x100802010140a02,0x280004028102204,0x38000600,0x600010000a00,0x180000000000002,0x100000000140c00,0xc0600000040000,0x6030181c0603,0x301803028080003,0x603018080605,0xc0a000080c0003,0x1835028140605,0x6a29000006a35,0xd46a35020d46a35,0x206a061a8d46a31,0xcc6a35198d46a35,0x86a350f0806a35,0x806a351a8d44002,0x140a2f028147205,0x1c0a05028147405,0x6c0a39028e47205,0x700a1b0dd103639,0x14780502870781c,0x147c05028140e05,0xf07805038140a05,0x140e071c9547805,0xe874391c8a8aa05,0xa878391cd145439]) n126_cfg n126_l6 n126_len6 rfl (by decide +kernel)
def n126_d7_5 : List (List Nat) := [[w14,w34,w65,w96,w134,w168,w232],[w65,w96,w134,w168,w191,w201,w232],[w65,w96,w134,w168,w169,w201,w232],[w65,w96,w131,w134,w168,w201,w232],[w65,w96,w131,w168,w201,w232],[w65,w96,w109,w134,w168,w201,w232],[w66,w96,w134,w168,w201,w230,w232],[w70,w96,w134,w168,w201,w232],[w95,w96,w131,w168,w201,w232],[w31,w79,w96,w134,w168,w201,w213,w232],[w79,w96,w134,w168,w201,w230,w232],[w96,w118,w134,w168,w177,w201,w213,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l7_5 : LevelN true n126_T 7 n126_d7_5 :=
  levelStep_fast (nl := 97) (nx := n126_x6) (hintWords 512 7 [0xf00a050381c7857,0xf87c3d1e8e4543c,0xd86c3a1d0d87239,0xd808041b0d80804,0x1c7432190e80e07,0xd472351c8800e39,0xe472350d8784039,0xd8783c10080381c,0xd808041b0d87c3e,0xf8403c1b0100836,0xa8783c1e0f970b8,0x6c783c0e0f0783c,0x7229000e4721b,0xd4523a1c8c00035,0x106d43000e4523a,0x180c3a100e46c04,0xe472391c8e4723a,0x51838390d86c5439,0xd47235100e46b47,0x1046b451a0e47344,0xd4542a1c8e5b839,0x5203c291a8a43c30,0xd40835020d46235,0x786235100806a31,0xe440310f0c86a32,0xd46a201c8d47220,0x8054201a0a87220,0xd440201a8e44039,0x1046b4a1a0d29235,0xd46a351a905b8dc,0xd46835100d44035,0x7822000f07834,0x100836000f87c00,0xf80c061f01c0e36,0xf0381c6101c7807,0x140a3c1e080781b,0xe8020d038140a39,0x140a05028140205,0x2c0a1b008040a05,0x140a07028147405,0x14361ba586cb85c,0xe80a1b028700a05,0xd8b836038d85636,0xd808361b0ac6c36,0xd85636158d86c04,0xd80e3a1b0e86c0b,0x1c40071b01c1636,0xd86c3a0382c0e20,0xd874361d0d86c36,0x2c6c0b1b0e86c3a,0x2c163a1d0d81636,0xc46233190c4663a,0xc4674c188c46629,0xcc6231020cc0831,0x52c6231198a86231,0xce9a20198c4623a,0xcc6233188cc4020,0x806220100ce6220,0xc462311d0c46631,0xeaa350a7d387433,0xc4623a3c0c46231,0xc46231188e86231,0xe8f031188c4743a,0x47401000081000,0x140236008040207,0x40201028047401,0x4743a008e80201,0x4015200800723a,0x30400c000007401,0x153058000800]) n126_cfg n126_l6 n126_len6 rfl (by decide +kernel)
def n126_d7_6 : List (List Nat) := [[w96,w134,w177,w201,w230,w232],[w25,w90,w96,w134,w168,w201,w213,w232],[w5,w90,w96,w134,w168,w201,w232],[w90,w96,w134,w168,w201,w230,w232],[w72,w96,w118,w134,w168,w201,w230,w232],[w72,w96,w134,w168,w169,w201,w232],[w5,w31,w72,w96,w134,w168,w201,w232],[w72,w96,w111,w134,w168,w201,w213,w232],[w72,w96,w131,w134,w168,w201,w232],[w72,w96,w131,w168,w201,w232],[w134,w150,w151,w168,w201,w213],[w0,w134,w151,w168,w201,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l7_6 : LevelN true n126_T 7 n126_d7_6 :=
  levelStep_fast (nl := 97) (nx := n126_x6) (hintWords 512 7 [0x1008041c8e87439,0xe440550f0e4aa04,0x2c163a020100804,0xeaa60402010083a,0x12aa04aa0107455,0xe8743a020100804,0x10080402010083a,0x100804020100804,0x2c7404020100804,0x80402010740b,0xc1b0e008000f,0x6eac020e008001b,0x1c0402060300402,0x80802000080400,0x200406010080436,0x8180801008040c,0x140a0d068140a08,0x140a01028e80207,0x40205028140a05,0x14723a0282c0a1b,0x56037572a82c0a05,0x474050e014361b,0x807205a980474cc,0xf87c365c0fab239,0x106c36020106c36,0xfaac3e150f86c04,0xf8783e1f080783e,0x8563a038f87c3e,0x800280602004ef,0xa40006030800002,0xe87431000e8003a,0x548003a188e87429,0xd87404aa0107436,0xe875571d0a87475,0xe4723a1d0e5e039,0xe856061c8187441,0x56474311d0c40e3a,0xe8743a1d0e8683a,0xa462311d0c86231,0xc4623aad0c4623a,0xc462041d5540831,0xe85431188e8ea31,0x8062311d5606231,0xc46239208803c39,0x104681e1c8d06231,0x806231188c47439,0xd2b63a188c46231,0xc47431188eab834,0xe862311d0c46231,0x3c5e2f11d0c4623a,0x3c416f1273c49cf1,0x31e20c78831e20b,0x2c16f106031e20c,0x2de20b7882de20d,0x2de20b05bc416f1,0x3c4180b0582c160b,0x30180f06030180c,0x2c160b05830180c,0x3c160b0582c160b,0x180c060303c1e0f,0x2c0c0d0302c160b,0x180c06068181a06,0x340cf2033c80c06,0x181806060181606,0x341606060180c0c,0x30180c058301a0d,0x341606060300c0c,0x18160d068181a0b,0x60783c0c0d]) n126_cfg n126_l6 n126_len6 rfl (by decide +kernel)
def n126_d7_7 : List (List Nat) := [[w28,w96,w118,w134,w168,w201,w213,w232],[w96,w118,w134,w158,w168,w201,w213],[w96,w118,w134,w159,w168,w201,w230,w232],[w34,w96,w118,w134,w159,w168,w201,w232],[w34,w96,w134,w159,w168,w201,w232],[w53,w96,w118,w134,w168,w201,w230,w232],[w52,w96,w134,w168,w201,w213,w232],[w96,w118,w131,w168,w201,w213,w232],[w96,w115,w134,w168,w201,w230,w232],[w52,w96,w134,w168,w201,w230,w232],[w96,w118,w131,w168,w201,w230,w232],[w96,w118,w131,w168,w201,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l7_7 : LevelN true n126_T 7 n126_d7_7 :=
  levelStep_fast (nl := 97) (nx := n126_x6) (hintWords 512 7 [0x3c00020000c4800,0x309c0cae8900802,0x201e0c063e4104e,0x2b4480b040201008,0x90562b56820100b,0x20100f040201008,0x4035faf0201008,0x16c0012a81c0a01,0xfaaf014735d,0x1478002b81c0a00,0x783c578f00d5f,0x2f0f2bc003c,0x1780a05418f00000,0x100a070001c003c,0xf00a3d1e8140a04,0xf81a061e018163e,0xd8020303004020d,0x100401010000203,0xc0400000040a00,0x42201008000403,0xa40236008d80001,0x402010d86c5401,0xcc3c00008146c01,0x4001b150004a00,0x800000000001,0x6c001b0000000,0x44000002000001b,0x800000440000,0x1e03000180006,0x40000000000000,0x1008000001,0xbc022f008040001,0xa80229008800207,0x140201008d80205,0x40201028040a01,0x40001028e8020d,0x140200000040123,0x40201008d80236,0xd80205008100201,0x402010d8040a01,0xa80229008d80236,0x6c20100804361b,0x780201028046c01,0xd8362a009540220,0x100201008d80201,0xd80236008040201,0x40323008003601,0x5840201020040004,0xa43601188046401,0xd40000008040201,0x46c011b06c0201,0x405c0f5804000,0x8c6a00148a40030,0xd45532150d46a23,0x48c015903018b944,0x5400020005200,0xc46a04000106a31,0xc80c31000a45235,0x6c00188186400,0xa46a00148a40035,0xd46a35030000c00,0x186a231a8186a35,0x5435]) n126_cfg n126_l6 n126_len6 rfl (by decide +kernel)
def n126_d7_8 : List (List Nat) := [[w34,w96,w100,w134,w168,w201,w232],[w14,w96,w131,w168,w201,w232],[w96,w131,w168,w191,w201,w232],[w96,w134,w168,w187,w191,w201,w232],[w17,w96,w134,w168,w191,w201,w232],[w96,w126,w127,w168,w201,w232],[w96,w111,w127,w168,w201,w232],[w96,w134,w168,w169,w200,w201,w232],[w19,w96,w134,w168,w169,w201,w232],[w5,w96,w134,w166,w168,w201,w232],[w96,w131,w133,w168,w201,w232],[w134,w168,w180,w181,w201,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l7_8 : LevelN true n126_T 7 n126_d7_8 :=
  levelStep_fast (nl := 97) (nx := n126_x6) (hintWords 512 7 [0xa8783c6c0007800,0x1f0780000000002f,0x140007038007a3d,0x147a3d028140804,0x78571f0180c3e,0x80683000078682a,0x800148005400,0x1000041b0c40123,0xc40029148d06236,0x6206190006406,0xd846341b0005234,0x1728a341a0a86834,0xd80036000d00c06,0x5229000a46800,0xa86c341b0180006,0x180c2a118d80c36,0x106c36148a46c34,0x100804100d86c04,0x804020100806c04,0x105236188c86431,0x106236020d80836,0xd86436148d85236,0xd80836020106c31,0x5886c041b0106c04,0xd80804150d80804,0x1008321b0100831,0xd87236188c86431,0xd80836100d80f63,0xd86a361a8d84020,0x6ec4361b0d86c36,0x7038361b0d86c35,0xd808361b0d86c36,0xd808041b0e86c32,0xd86c071b0e46c36,0xd86c361b0d86c36,0xe86c321b0106c36,0xd86c361b0d84020,0xd87a3d1b0d85436,0x1a800041b0d86c36,0xd40004020000024,0xd47a3d1a8d40804,0x100000350180c20,0x6a04000000800,0x6a001a8000835,0x836000180006,0x6a001e8006a04,0xd46a351a8180006,0xd47a35020d40c35,0x10000001008003d,0x86c04020d80004,0x800c06100084020,0x4000100000,0x80004010000404,0x400010000400,0x700036020000836,0x80c00030000400,0x106c061b0086c04,0x80783e1b8080c02,0x707c3e1f2b07c3e,0xd8361b1f0d87c36,0x106cf77b8106c04,0xa87c3e5c0f80836,0x807c3c1f0f87c3e,0x1008361b0f87c36,0x2e07c36020106c36,0xe87a3e1f0f87c3e,0x8383e150f87c2b,0x83604010003600,0x8500203830040c,0x80400010000470,0x180402010d80404,0x1002010101002,0x786231000005229,0xc46236188004031,0xc47441209048236,0x62001d1e00c06,0xd80004000c80029,0x5200148006c00,0xc40031030005206,0x6236020000836,0x4186231000a86231,0xc46c311b0c46206,0xe8623a1b0c40c36,0x2c160b058e80c06,0x30180c0582c160b,0x30180c06030180c,0x2c160b06030180c,0x2c160b0582c160b,0x2c160b0582c160b,0x2c160b0682c160b,0x2c160b0582c160b,0x30180f06030180c,0x3c1e0f07830180c]) n126_cfg n126_l6 n126_len6 rfl (by decide +kernel)
def n126_d7_9 : List (List Nat) := [[w1,w134,w168,w181,w201,w213],[w96,w131,w168,w201,w212,w232],[w31,w96,w131,w168,w201,w232],[w96,w115,w131,w168,w201,w213,w232],[w94,w96,w131,w168,w201,w232],[w69,w96,w131,w134,w168,w201,w232],[w69,w96,w131,w168,w201,w232],[w69,w96,w134,w168,w199,w201,w232],[w96,w131,w134,w168,w199,w201,w232],[w18,w96,w131,w134,w168,w201,w232],[w57,w96,w131,w134,w168,w201,w232],[w96,w115,w131,w134,w168,w201,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l7_9 : LevelN true n126_T 7 n126_d7_9 :=
  levelStep_fast (nl := 97) (nx := n126_x6) (hintWords 512 7 [0x341a0b068341a0d,0x341a0d0582c160b,0x34160d068341a0d,0x74180c06030160d,0x30180c06074180c,0x2c1a0b0682c180c,0x2c1a0d05834160d,0x303a0c060741a0d,0x3c3a0f0e830180c,0x1008351a0806820,0x806a351a0d06a35,0xc44035020100804,0xd408041a8c46432,0x111c351a8d06835,0xc862291a8100804,0x106a2a020d46232,0x106a04020d40835,0xc86a04188d40835,0xd40804188d46235,0x8008041a8100832,0x100835100100835,0x106a8e020106a29,0x100835188106a04,0x804031020106a32,0x1008043a8d44020,0xc86235150a86a35,0xd46a04020d46232,0xc46432188d4542a,0xa80835020d40835,0xd408041a810ea35,0x78001e000c46a32,0xa80029000800033,0x804001b,0x36001b0006c00,0x11000000800,0xc00020000011,0x1486c0006,0x201000000000,0x200000040200,0xd84036020100801,0xc46c301b0c06c29,0xd86236020d80836,0x78402a1b0a85420,0xac6436190806236,0xd85233148a46c31,0xcc6c04020100836,0xac662019880662a,0xd852361b0d86c36,0x106c2b1b0a46c29,0xac0836020d80836,0xd80001008ac6e2a,0x6c001b0d85e36,0xa46c36148d86c30,0xd800361b0800036,0xd80c36100d85436,0xe46c36038d86c3a,0xd86c361b0d86c39,0xd86c368c0a46c36,0xd872361c8d86c36,0xd80804020ac6c39,0x806c291b0a46c30,0xd80836020d86236,0xa86c2a1a0786c31,0xd86420188d84034,0xa452391b0c45632,0x100804020d86c29,0xe456391a0e46836,0xd86c361b0d85620,0xac6c291b0a46c34,0xd80836020d80836,0x6c362b1b8d05604,0xa86c360e0d86c36,0xd86c362a8d86c36,0x2211036038d86c36,0xd86c361b0d86c36,0xa46c362a8da3004,0xa86c2a1c8d86c29,0xd8001c1b06c361e,0x1546c361b0005236,0xd46c361a8d86c29,0x52361b48c6a00,0xa46a291a8d85436,0xd85636148d86a36,0x402361b0006c36,0xd872361d0d80c36,0x146c291b06c0020,0xa46c1b150006c00,0xdac8000d8a46c36,0x186c01008d80036,0xa86c291a0d87436,0xd80a3d1b06c361e,0x6c6c361b0d80a36,0xac6c291b06c6c34,0x1c8006c36,0x6c001b0004000,0x18000600594002a,0xc06000004680000,0xa400001b0000000,0x6c001b0000006,0x180006000e40039,0x1700020b30007200,0x5229000005200,0xa80000000028d38,0x52001b0006c00,0x6c00000180006,0xd80000000a45200,0x6a00148006a00,0x180006]) n126_cfg n126_l6 n126_len6 rfl (by decide +kernel)
def n126_d7_10 : List (List Nat) := [[w12,w96,w131,w134,w168,w201,w232],[w96,w130,w131,w134,w168,w201,w232],[w96,w131,w134,w168,w200,w201,w232],[w19,w96,w131,w134,w168,w201,w232],[w96,w115,w131,w168,w201,w230,w232],[w96,w131,w168,w199,w201,w232],[w18,w96,w131,w168,w201,w232],[w76,w96,w131,w168,w201,w232],[w96,w131,w162,w168,w201,w232],[w38,w96,w131,w168,w201,w232],[w57,w96,w131,w168,w201,w232],[w96,w115,w131,w168,w201,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l7_10 : LevelN true n126_T 7 n126_d7_10 :=
  levelStep_fast (nl := 97) (nx := n126_x6) (hintWords 512 7 [0x100007200,0x6c001b002c800,0xd00006000180029,0xd80000a38a80029,0xd80029000000000,0x52001a0006c00,0x4039000180006,0xc3a000e87400,0x6c001b8000000,0x180167000a80036,0xc00000d80000,0xe80036000d80000,0xd80c00030007400,0xe474411d0e88236,0xe8361b3c0e87420,0xe86a3a000a4001c,0xe874311a8006a31,0xc46a3ab40e80029,0xe8743a1a8a87435,0xe862041b0106c3a,0x180c2a1d0e80c06,0xa400201d0e4743a,0xe87431000e8003a,0x5a4003a188e87429,0xe80c061b0100836,0xe856341d0e8823a,0xa874311d0c47a3a,0xe8743a1d0e8683a,0x43c01030a80c3a,0x4520110004401e,0x46c01008d8362a,0x6c0236008d80201,0xc4023200d840201,0x40201008a43601,0xd83601008d40000,0xd852291b0046c01,0xa840351a8100835,0xa86a1e1a8a8542a,0x803c2b0f0d4542a,0x48c6a351b0d86a2b,0xd45235150d85236,0xa46c291a8d85229,0xd40835188d45636,0xd408351a8106a31,0xd40835020d40835,0xd4642a188d40804,0xac6a2a1a8c45632,0x6c54360f06c5436,0xa46c290d8a86c20,0xd8081b188da461b,0xd808040d8c43604,0xc436321b0c83631,0x1008361b0a46836,0x783634150d03636,0xd86c3615880682b,0xa43636148d03636,0x10081b158d85236,0x106c041b0103636,0xa452331586c681b,0x106c31000c06000,0x804000188d80800,0xc4016a100a8002a,0xa46206190006406,0xd86000148cc5220,0x806620198d86620,0x6c00100180c33,0x180029000a40036,0xd84036100d80c00,0x1040c06208806c06,0xc06029148a44029,0x803c39490c06030,0x508681e1c8d0732b,0x7872201cd344039,0xe45229148a45229,0xa452291a0d2d629,0x1d46229148a45229,0xe6d804148a40839,0xa868291cdb46831,0xe6dc31148a45239,0xc47278190a45232,0x2484092100d06892,0xa46634730d08220,0xa46233148a45220,0xa46631148106604,0xa45233b78a85229,0xc8523119dc6e029,0xa45233188a46433,0x80403314c685229,0xce742019c6c4033,0x806620100cc4020,0xa45229198a45241,0x46c5229148a45229,0x8236208d8823620,0xa4603020a5d2e41,0x106c31000806000,0xc06000188d80800,0xc40172180c0002a,0x6206190006406,0xd8531a148c06030,0xe468391a0d84039,0x6c001c8180c20,0x5d052001a5cc0036,0xd86836030000c00,0x1882201b0186c20,0x5d83d75100006806,0xc0017abc882f177,0xd6e60014dac5200,0xaa762a1a8d65926,0x2b6060353a9235,0x83518800542a,0x52291a8c46a04,0xc40c32000c80c31,0xa852291a8006c00,0x1800291a8a8017b,0xd46a351a8d40c00,0xa86a061adf06a06]) n126_cfg n126_l6 n126_len6 rfl (by decide +kernel)
def n126_d7_11 : List (List Nat) := [[w96,w131,w168,w201,w209,w232],[w12,w96,w131,w168,w201,w232],[w45,w96,w131,w168,w201,w232],[w96,w130,w131,w168,w201,w232],[w49,w96,w131,w168,w201,w232],[w35,w96,w131,w168,w201,w232],[w96,w131,w168,w200,w201,w232],[w19,w96,w131,w168,w201,w232],[w96,w121,w134,w168,w201,w230,w232],[w15,w96,w134,w168,w201,w230,w232],[w96,w119,w134,w168,w201,w230,w232],[w134,w168,w182,w201,w213,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l7_11 : LevelN true n126_T 7 n126_d7_11 :=
  levelStep_fast (nl := 97) (nx := n126_x6) (hintWords 512 7 [0x4b4691c1a0a46829,0x8068341a0d06834,0x53c3c34148d05234,0xa45229148d23a34,0xa45234bd8a85229,0xa45229148a45229,0xc4522a1a0d05429,0x4700829188d00834,0xa8522a1a5f6391d,0xc86831148d05434,0xd05400188d06429,0xa800201a0c0001e,0x1000041b0c40123,0xc40029148d06236,0x6206190006406,0xda5c341b0005234,0x54294341a0a86834,0xd80036000d00c06,0xa85229148d05400,0xd86836030000c00,0x18557e1b0186c2a,0xd43c29148d46806,0xd45229148805229,0xc46a041a8106a31,0xc852311ac8c5235,0xa45229188a46435,0xd65f271add05229,0x1dcef511a8a85435,0xa46a35148a46b5c,0xa4522a148a45229,0xd46a351a8d45229,0xa86a2a1adfc6a77,0x40310f0c46200,0xc46c00148a40031,0xe88241209046c31,0xc4003a3c0180c31,0x1000041b0c40032,0x5431188006236,0x6231036006231,0xa40029000d80036,0xc40c31000c45206,0xc40c36188d86236,0xe80c061d0c47436,0x18623a0f018623a,0x18623a190c40c20,0xc47431030107404,0x1b0206188e85406,0xc40c29148186231,0x1048241208c46231,0x1862061d0180c3a,0xc40c29030a40c3a,0xc46231148186206,0xe87406030e86231,0xc80804020e80c06,0x100804190100804,0x100832020100832,0x100832020100804,0x804031020106404,0x800804020104020,0xe862311d0804020,0x5f00804020106204,0xc462311d5fefd7d,0x100804188107432,0x100804020100804,0xc86231188e8ea31,0xc46a4120904823a,0xc43c31188d46a31,0xd4542a1a8c46a20,0xd47478188c4623a,0xa462311a8d46231,0xa85435188d70431,0xc46a3a188c47435,0xd40835188d40835,0xd462311a8d46a35,0xc47432188d4623a,0xe86235188a86231,0xc4741e188c47431,0xe85231188e84031,0x1062311d60c6231,0xc86231188c4083a,0xd08234208c4623a,0xd06834188c46231,0xc4623a188c47434,0xe854341a0a87431,0xc46231188e86231,0xc4623a1d0c4623a,0x1c5e01188a86231,0x4021b15004aa01,0x43601028046c01,0x100200008040005,0x4363a008340201,0x1005900200,0x40e011d004021b,0xe80205008d80201,0x40201008040a01,0x1403031d0e8023a,0xe80201005a00200,0x1c74011b0d80000,0xd80201008047401,0x40a011d0040a01,0xe8023a008040201,0x4016900800023a,0x17c0405000007401,0x80402060081802,0x303602060700402,0x17c0a0232808ca02,0x14040502808be05,0x17c0a0d0e0141a1b,0x70040c06008be05,0x341a0c32870361b,0x838020e008ca0d,0x6c381b0e194040d]) n126_cfg n126_l6 n126_len6 rfl (by decide +kernel)
def n126_d7_12 : List (List Nat) := [[w26,w96,w134,w168,w201,w213,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l7_12 : LevelN true n126_T 7 n126_d7_12 :=
  levelStep_fast (nl := 97) (nx := n126_x6) (hintWords 256 8 [0x200000003000200,0x20003000200,0x2d5020002000000,0x100000200]) n126_cfg n126_l6 n126_len6 rfl (by decide +kernel)
def n126_d7 : List (List Nat) := (((n126_d7_0 ++ (n126_d7_1 ++ n126_d7_2)) ++ (n126_d7_3 ++ (n126_d7_4 ++ n126_d7_5))) ++ ((n126_d7_6 ++ (n126_d7_7 ++ n126_d7_8)) ++ ((n126_d7_9 ++ n126_d7_10) ++ (n126_d7_11 ++ n126_d7_12))))
theorem n126_l7 : LevelN true n126_T 7 n126_d7 := (LevelN_append (LevelN_append (LevelN_append n126_l7_0 (LevelN_append n126_l7_1 n126_l7_2)) (LevelN_append n126_l7_3 (LevelN_append n126_l7_4 n126_l7_5))) (LevelN_append (LevelN_append n126_l7_6 (LevelN_append n126_l7_7 n126_l7_8)) (LevelN_append (LevelN_append n126_l7_9 n126_l7_10) (LevelN_append n126_l7_11 n126_l7_12))))
def n126_x7 := toC16 n126_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_len7 : 145 = n126_d7.length := by decide +kernel
def n126_d8_0 : List (List Nat) := [[w96,w134,w168,w186,w201,w213,w232],[w65,w96,w134,w168,w201,w213,w232],[w96,w118,w134,w168,w201,w213,w232],[w5,w96,w134,w168,w201,w232],[w31,w96,w134,w168,w201,w213,w232],[w96,w134,w168,w201,w230,w232],[w96,w134,w168,w178,w201,w213,w232],[w74,w96,w134,w168,w201,w213,w232],[w78,w96,w134,w168,w201,w230,w232],[w34,w78,w96,w134,w168,w201,w232],[w96,w118,w164,w168,w201,w213,w232],[w96,w134,w148,w201,w213,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l8_0 : LevelN true n126_T 8 n126_d8_0 :=
  levelStep_fast (nl := 145) (nx := n126_x7) (hintWords 512 7 [0x102c16038301807,0x100804020100807,0x3c0e0c0601c080b,0x340e0402010080c,0x100804020101607,0x20080402010080a,0x10080406030180c,0x2c1a0d058102204,0x100804020100804,0x100804020100804,0x10080f020100804,0x100804020101e04,0x100804020100804,0x340804020102e08,0x100804020100818,0x100804058341a0b,0xc1402060300604,0x2c040a018200408,0xc1603020080803,0x82203020080e07,0x340608010100611,0xc04030400c1a02,0x1c060501830061a,0x6c060f0380c1803,0x1418030e80c3803,0xc060c010081802,0x30360206070040c,0xc04020e8081802,0x700a1e0d8140403,0xc0420028740a1f,0x700602018080602,0x2818070006c381b,0x3c0400050000e24,0x144c0c028940002,0x1802078301802,0x200c06040000201,0x100a0b0003c1e00,0x201002058140800,0x2200088000800,0x34000d030200004,0x80400010001006,0x1002078001e08,0x800000a8000015,0x405028080400,0x180a22000044601,0x80002008001005,0x40001000200406,0x404429140441811,0x442221088882211,0x20222b040a8222a,0x44222d16020100c,0x30100c15030500c,0x541011040b41028,0x201008040205408,0xb42208088a8222d,0x100408090a81008,0x80e04020081804,0x8c0404010200404,0x81604010100805,0x103804010103804,0x100802068100802,0x100a2e010084008,0x70040f078080a04,0x2c1a0d05870361b,0x80402010100405,0x8221b010103802,0x14080201034040b,0x103605078100a04,0x100a04028103805,0x81a020e0083802,0xa4401b0e06c380b,0x8016040202c5e2f,0x80080410078542a,0x10080b058341a0b,0x8c5229150a4460b,0x845221020124621,0x2c080b058341a0b,0x2c080b1104c0804,0x34162a020105404,0xd8080d0202c160d,0x1c6c360b01c180c,0x100e361b0100804,0x300e0b1b0100804,0x1c6c04020d81807,0xd86c0c1b0300e0c,0xd80836050d86c04,0x306c0c1b0206c04,0xd86c111b0d80836,0xd808041b0306c0c,0xd808361b0106c04,0xd80836020d80836,0x10080f1b010080e,0xd80836020d80836,0x346c04020206c04,0xdc6c04020d80804,0x106c041b0dc7038,0xc18030600c0e03,0x200408018280407,0x80803058081403,0x80e070182c0604,0x100611010440604,0xc1a020680c1002,0x683403060080608,0xc0e030280c1803,0x70061b0180c0e03,0x3004050600c3a03,0x81803018300402,0x30040c0d808181c,0x80603010083a02,0x164a1c02c903605,0xc0403010800a1d,0x70361c018080602,0xbc5e01178bc0e1b,0xd80801020d81601,0xa8022a1c880020b,0x40801100064839,0x34720b008800204,0xa44039058e41a01,0x1c7236178045e07,0x46c39038e40e36,0x472071c81c6c01,0xe40239008d80236,0x800201930804601,0xd872011c8044001,0xd80e071b0806c20,0xd802011b0806c20,0xd802362110c8642,0x100007000100001,0xe00038000e00,0x1c6c22000000007,0x1800070001c0020,0x1c00070381c0c00,0x1000041b01c0044,0x8a07038001636,0x340c07004940e07,0x1180e07058180e00,0x1c0e36038000e07,0x180e070381c0e36,0x6c001b0000e06,0x180006000f0003c,0xd80c36100d84036,0x1c0442030188420,0x944a250101c1e0c,0x818230783c180f,0x301e0c0103c180c,0x8100f06020180f,0x84802120081f27,0x84802148081008,0x3c040f078200424,0x81e0801008040f,0x3c040f07820040f,0x3c100207820040f,0xa444020783c0402,0x1209008110885223,0x3c040f0103c0408,0x301048148201002,0x4c260c059241008,0x128180f0603c1613,0x201a0d04030520c,0x3c10150404c100b,0x202a29040545208,0x2c1e0b040201008,0x4c260b098a41613,0xa41e220402c1608,0x34100806834100f,0x100d]) n126_cfg n126_l7 n126_len7 rfl (by decide +kernel)
def n126_d8_1 : List (List Nat) := [[w30,w96,w134,w201,w213,w232],[w96,w134,w154,w168,w201,w213,w232],[w6,w96,w134,w168,w201,w232],[w96,w134,w163,w168,w201,w213],[w96,w134,w168,w204,w213,w232],[w96,w134,w146,w168,w201,w213,w232],[w96,w134,w146,w168,w213,w232],[w96,w134,w168,w201,w216,w232],[w59,w96,w118,w168,w201,w213,w232],[w31,w59,w96,w134,w168,w201,w213,w232],[w59,w96,w134,w168,w201,w230,w232],[w34,w59,w96,w134,w168,w201,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l8_1 : LevelN true n126_T 8 n126_d8_1 :=
  levelStep_fast (nl := 145) (nx := n126_x7) (hintWords 512 7 [0x101004100101804,0x8808230203c0815,0x1096040208c0804,0x301e4c040201808,0x20081108810180f,0x201e080a820400c,0x200815088202a04,0x102211020201008,0x1022040412c1e08,0x1c0425010081808,0x1414020383c140c,0x3c180c010141e0c,0x20381b0d8701802,0x20040e010203a1d,0x540405038081e02,0x200402040080402,0x2004150d8082a1c,0x100a0b010081002,0x201002058140802,0x702202088700802,0x34040d0e8200404,0x140405028081008,0x740a220e014461b,0x838020e0081005,0x6c381b0e020041d,0x202411140441811,0x444411088405208,0x205411078442221,0xb0100806020222b,0x3c180f060442228,0x202a0814030100c,0x20100f040541011,0x441e11118201008,0x1341e08041342208,0x30104e040201808,0x3c164f0602c104f,0x30562b278301e0c,0x54100b040201008,0x545208078202a08,0x201608040545608,0xac10150403c100b,0x2c460b0782c5608,0xac44221102c462b,0x1c14070401c1e2b,0x300e0c0a01c460c,0x1c0e070381c1807,0x2040080a8200e0c,0x202a070403c1015,0x2010080401c2a29,0x8c52071003c1e19,0x20a220040880e29,0x1441e08038a41e07,0x80608038a40e08,0xc0e0305028060a,0x30060c0181c060c,0xc18030380c0a03,0x70061b018300607,0xc1c020400c3a03,0x80a080103c0608,0xc1003070080420,0x6c04150e0200415,0x80408010200415,0x2c060401010060b,0x4406040101c0e03,0xc10020200c2202,0x38040801834040d,0x1440021180c4003,0x740a220e014461b,0x85203038081005,0x14806080101c0629,0x70361c0400c1c02,0x281407050200e1b,0x1c18070601c1807,0x300e070381c0e0c,0x541015040381007,0xa41015038204008,0x381008040200e15,0x1c52290388c4020,0x8c520704038a408,0x20a420040880e29,0x1c10070401c5207,0x300e0c038440e0a,0x1c0e070381c1807,0x2022080a8200e0c,0x202007040a81015,0x2010080401c2411,0x842207088a82223,0x20a611040880e11,0x14c5408038442207,0x944a08038440e08,0x281912800000f,0xd800360001c0025,0x944a00078944a00,0x180000000000025,0x3c4a25038000c00,0xd81e0c1b0007e07,0x180c078301825,0x300c06078000201,0x68180c1b0006c00,0xc00000000000,0x4000f1b03c6c06,0xd80c36948000328,0x181e00008040059,0x80200008001e06,0xb8043f170800800,0x301807050005c04,0x16c1e00040200007,0x200001008006c36,0x805c02010200c06,0xb81e02028100805,0x34161c0d86c3802,0x3c042e010b8160d,0x3c6c0f1b08c400f,0xbc0229178bc4020,0x1002041b02c0220,0x4542f178041636,0x10022f009705e2f,0xbc16010f0040801,0xbc020b17834020d,0xe46c2f178bc5e2f,0xd872551c9546c20,0xe44039100d80201,0xe650011b0046c01,0x4a83c230088c7201,0xe4021e008780201,0xd840362a8d87201,0xd84036100d83c44,0x154ba55210d80201,0x800008d80236,0x1c0044000100022,0x110000e00,0xae00178786c22,0x1108806000180022,0xd816000381c0046,0x110000b1b0100004,0xbc44220008a44,0x2c0c0d000340c0b,0x1100e07221100e00,0x1c78071b01c7836,0xd8003c030180e3c,0xf0003c948006c00,0x15c6c06000180022,0x1084036030d84036,0x15c0c06]) n126_cfg n126_l7 n126_len7 rfl (by decide +kernel)
def n126_d8_2 : List (List Nat) := [[w73,w96,w134,w168,w201,w213,w232],[w96,w134,w168,w201,w221,w232],[w134,w168,w186,w201,w208,w213,w232],[w11,w134,w168,w186,w201,w213,w232],[w96,w114,w134,w168,w201,w213,w232],[w96,w118,w134,w168,w186,w201,w213,w232],[w96,w127,w134,w168,w186,w201,w232],[w5,w96,w134,w168,w186,w201,w232],[w96,w134,w168,w186,w201,w230,w232],[w34,w96,w134,w168,w186,w201,w232],[w96,w134,w168,w179,w201,w213,w232],[w20,w96,w134,w168,w201,w213,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l8_2 : LevelN true n126_T 8 n126_d8_2 :=
  levelStep_fast (nl := 145) (nx := n126_x7) (hintWords 512 7 [0xc18030600c0803,0x200408018380407,0x80803058084603,0x80e070182c0604,0x100611010440604,0xc1a020680c1002,0x3c060f018080608,0x1c06030380c0a03,0x34061c0186c0603,0x80413010141603,0x8c38021180c060e,0x34040b0108c3602,0x816030182c0402,0x14261c0284c3605,0xc04030102c0a0b,0x7016030100c1602,0x500e290386c381b,0x1c54070581c2207,0x340e070381c0e14,0x8c16110882c1607,0x442223038a45429,0x2c160d0682c0e21,0x442611038441611,0x1c220b0882c2607,0x2c1a0d0581c2211,0x17cbe0c0881c2207,0x30180c2f97c180c,0x30180c06030180c,0x180c00c2f830180c,0x17c180c06030be0c,0x30be0f2f83c1814,0x30be0b0617c180b,0x186565f2f878be5f,0x17c1e0c0617cc25f,0x30180c0617c180c,0x17c185f05830be13,0x4b02e0c0617cbe5f,0x3c180c2f830185f,0x3c1e5f30180be0c,0x30be603017c1e0f,0x180be0c06030180c,0x8c180f0601cc05f,0x18c16070783c2c07,0x301e0f0782c1e63,0x18c0e0f0398c180c,0x18ccc0f0383c0e0f,0x3c1863318301863,0x19cce20318301e0c,0x18c186806108c63f,0x18cc60f3183c0e07,0x18ccc203198c4063,0x18c1e630783cc666,0x3c1e633198cc60f,0x3cc60f0798c2e42,0x3c1e0f3199cce63,0x1c00673199cc60f,0x280e0a05028140a,0x28140a050001600,0x10080c1b028000a,0x180c060306c0c,0x300c06060000201,0x106c0b000100800,0x301c00040d80800,0x10000c0603c000c,0x800088002200,0x200c0d000340c08,0x6c04000106c00,0x4b4080c00030000c,0x180004000300000,0x836020d80c00,0x186c23000044601,0x1080001008000836,0x400010003c0c06,0x807e07060301807,0x30180c078301816,0x301805028141805,0x10160c078301e0c,0x10180e060001604,0x1081824020100004,0x2c081108810180c,0x800020002c1a0d,0x98180c0603c180c,0x81e0c0108c460c,0x4b8100c000040200,0x100808368181806,0x301807020100804,0x100807020301807,0x1c080c020100804,0x300e0c1001c180c,0x100811020101807,0x100804020100804,0x100804020100804,0x100804020100804,0x300804020100804,0x100804020125a04,0x30180c060540808,0x10080406030180c,0x100804020100804,0x1b80804024bc0804,0x126008020100804,0x100810080100804,0x442211351bcd437,0x440804020442211,0x442211020100804,0x442211088102204,0x442211088442211,0x44180c06030180c,0x44221108810220c,0xfc180c06030220c,0x10220c06030180c,0x101004060442204,0x30180c060202211,0x44220406030180c,0x440811020440811,0xa82211024c42204,0x126408088442204,0x200812090442211,0x787239391cce471,0x100813020e44039,0x154080b020100804,0x100839101543c39,0x341a0b020100804,0x8c080402010080b,0x8c5204020100804,0x4cc0823020e4aa39,0x341604020100804,0x10080402010160d,0x100804020100804,0x100804210100804,0x10080402010082a,0x2c0804020100804,0x1e41a04020100934,0x2c0804020100804,0x1008040202c1a0d,0x100804020100804,0x100823020100804,0x100804020100804,0x100804020100804,0x1cf43c038100804,0x100804038107820,0xf00e04058100804,0x1c1a071e0800f2b,0x8c080402010080b,0x8c8c04020100804,0x2c1a0d058f0ae3c,0x100804020100804,0x100804020102604,0x100845020100842,0x1008049a82c0804,0x341604021ec1a04,0x14180201030160d,0x301807010140804,0x2c040f0383c260f,0x81e0f078301802,0x741e1c0d86c380c,0x8040401014181d,0x20040f01020040e,0xa5e1c010080402,0x83a022100a621b,0x81605020141602,0x100405020140404,0x14841c029083605,0x80804010100a04,0x103811010443804,0x741a02068741002,0x74041c010700408,0x10361c0d8703a02,0x81002020081804,0x80804028280404,0x8081c020081e04,0x100804010103804,0x20080402008300d,0x100a0c010081817,0x3c180c060080a04,0x74181c0d86c3802,0x8040401014181d,0x6c04040e0080402,0x8041d010300411,0x14081b028080a05,0x8080502014081c,0x74041d01070041c,0xd870361c]) n126_cfg n126_l7 n126_len7 rfl (by decide +kernel)
def n126_d8_3 : List (List Nat) := [[w96,w134,w168,w184,w186,w201,w213],[w96,w134,w168,w184,w201,w213],[w2,w96,w134,w168,w186,w201,w213],[w96,w134,w168,w174,w201,w213,w232],[w21,w134,w168,w201,w208,w213,w232],[w21,w96,w134,w168,w201,w230,w232],[w21,w34,w96,w134,w168,w201,w232],[w96,w102,w134,w168,w201,w213,w232],[w96,w134,w168,w201,w220,w232],[w96,w134,w168,w183,w201,w213,w232],[w89,w96,w134,w168,w201,w230,w232],[w34,w89,w96,w134,w168,w201,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l8_3 : LevelN true n126_T 8 n126_d8_3 :=
  levelStep_fast (nl := 145) (nx := n126_x7) (hintWords 512 7 [0x10180c06030180c,0x2c080402010080c,0x30080b0202c180c,0x10080c07830180c,0x2c0804020100804,0x10080c0202c180c,0x30180c040100804,0x10220402010080c,0x100804020100804,0x100804020100804,0x600874020100804,0x4408040782c1e0b,0x10080f020100804,0x100804020101e04,0x100804020100804,0x2c1808040300804,0x20400c0402c0804,0x10181707cb0180f,0x200804058102211,0x3c112e040201008,0x126411044c00808,0x2c080b0202c0808,0x4d408049a0100804,0x5c22041b8201e08,0x1022110205c0808,0x34180d06034180d,0x1d0080402010080c,0x101e0d078342e04,0x30180c060100804,0x10080406010180c,0x301804068100804,0x1008040603c180c,0x300804020100804,0x301804020100804,0x10080402030180c,0x100804020100811,0x100804020100804,0x3c08040203c0804,0x100804020100804,0x100804020100804,0xc08030780c0403,0xc1c0c0181c0605,0x1c060c0184c1c07,0xc060e0380c1c03,0x3c061d01870061b,0xc1c02010100405,0x380408010fc0608,0x87e1c010fc0603,0x83a02210087e1b,0x816030200c1602,0x1004030200c0404,0x166e1c02cd83605,0x80804018100a04,0x100611010440604,0xc1a020680c1002,0x100602018100408,0x70060e011fc0602,0x50060c0186c381b,0xc060e01830185f,0x17c06800a00c1c03,0x5006140a00cbe03,0x307e5f2f8fcc217,0x3018800180c7e80,0xfcbe810600d0203,0x20818422f8fcc060,0x2cc25f0180cc20c,0x4e0be5f2f82c0603,0x17cc25f30ce4be5f,0xcc0032f81c0e03,0x180065f01a080680,0xd008201a010003,0x2c08043017cc05f,0x100804148100804,0x100804020100823,0x10093602010082a,0x100804020100804,0x2c0804020340804,0x1040200388c4007,0x1c0813020100804,0x1008201001e7020,0x1c1a07020100804,0x1008040204c080b,0x1046041188c4623,0x2c080402010093a,0x1008130202c1a0d,0x100804020100804,0x1008040204c0804,0x10080b068341604,0x100804020100804,0x100e04020100804,0x8c0804021180804,0x1140804020100804,0x1008049b8100804,0x10080b02010080d,0x100804020100804,0x1008040208c0804,0x100804020100804,0x100e0703a500e07,0x1c0807020100804,0x1c0e070381e7207,0x100804098100e07,0x34169411a504604,0x10080402010160d,0x2c1a0d058100804,0x80e0f060300e02,0x300a0c010081804,0x81e0c060080a0f,0x34161c0d86c380c,0x8100210008160d,0x100a070103c0408,0x2c1602058140802,0x702202088700802,0x34040d068200404,0x8041301014100b,0x6c04200e0080402,0x8040d0102c0423,0x6c0a02058140a0b,0x141605098700a13,0x34041c01070040b,0x30361c0d8701602,0x2c221105830180c,0x4422200603c180f,0x44160b06834160c,0xa4180f0608c1611,0x34160c108442223,0x44220b0882c160d,0x441613088442611,0x2c1e11088a8220b,0x441a110582c1a0d,0x100e050781c1e07,0x100807028140804,0x3c1e05058140804,0x100804020141e07,0x1008050781c1e07,0x100804021080a05,0x100a0f078141005,0x2546e04088100804,0x3c0a04020146e95,0x100805020140a05,0x100a04028100805,0x141605020141e05,0x100a04020100a04,0x140804040140804,0x100a0402810080d,0x100804078141e05,0x1544005150a80e04,0x2c0a5c2a8bc0a29,0x141605020140805,0x14081b100143c20,0x34aa0b028803604,0x1caa07059541a05,0x80aa05039540a55,0x6c0e20028a80e2a,0x14aa072a81caa1b,0x14aa55028144020,0x80361b9d880b820,0x1532984c1084020,0x140e07038140a05,0x6c0a1b028800a20,0x8036202a814aa05,0x1038070e0100a1b,0x700e1c038700e05,0x1c0e5e038700e07,0x1c38050e0700a20,0x1c0a070381c0e1c,0x14bc07038148c07,0x2c0a04028100a07,0x340e070287c0e05,0x1c0e070581c0e05,0x1c0e050381c0a07,0x1c0e070281c0e45,0x140a20100140e07,0x26d349a21014ae57,0x144005028140a05,0x570295c0a20]) n126_cfg n126_l7 n126_len7 rfl (by decide +kernel)
def n126_d8_4 : List (List Nat) := [[w95,w134,w168,w201,w208,w213,w232],[w72,w134,w168,w201,w208,w213,w232],[w96,w107,w134,w168,w201,w208,w213,w232],[w25,w96,w134,w168,w201,w208,w213,w232],[w96,w118,w134,w168,w208,w213,w232],[w96,w125,w134,w168,w201,w213,w232],[w96,w127,w134,w168,w201,w208,w232],[w5,w96,w134,w168,w201,w208,w232],[w33,w96,w134,w168,w201,w213,w232],[w96,w134,w168,w201,w208,w230,w232],[w34,w96,w134,w168,w201,w208,w232],[w96,w134,w168,w201,w207,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l8_4 : LevelN true n126_T 8 n126_d8_4 :=
  levelStep_fast (nl := 145) (nx := n126_x7) (hintWords 512 7 [0x4f0c4033280cca03,0xc060e019882803,0x1c069e0a00c1c03,0x3018650a01c0614,0xc7e9e32880ca62,0x1940603061953c03,0x1940e3f4f9947e07,0xcc46550194ca17,0x1c4003019884003,0x5ccaa70398a7a9f,0x1c0e0332a80c462,0xd3c6501a7c0607,0xd3e030380d40a8,0x3540a80680d3c65,0x194ca074f81c0618,0x1967c6232994ca65,0x194180c06194c40c,0x34180c3283c180c,0x27cca18060301865,0x194c414061953e65,0x30186506030ca0c,0x301865061941865,0x194ca65328313e65,0x30c40f3103cc465,0x78c41e4f9881862,0x3c186531188caa7,0x3cca0f4fa7c1e0c,0x194189f4f830ca0f,0x1941a0c06034180c,0x30180332a7d3e65,0x3018a90a184060c,0x141805060fcc20c,0x301861311880a05,0x30000e0180cc20c,0x2c06000600c180b,0xa854611ecfc1861,0x2a15061538f4c22a,0x30180c308301842,0x500400c040001000,0x14080b06014180c,0x108c26130d041804,0x300001008001866,0x201a06060181608,0x30186101aa41803,0x30000e0180c400c,0x1006000600c1804,0xa94e3d1008c1820,0x2a150201e8a85420,0x307e5f0617c1883,0x30400c060301820,0x180c060301861,0x306c0c060200008,0x80080c020d80813,0x4000c100810620,0x300d42040300001,0x301807060215c06,0x30180c060301807,0x307e0c06030180c,0x30180c06030180c,0x30180c060307e0c,0x30480e12038180f,0x38482a15038183f,0x30180c060901c24,0x30180c06020180c,0x30180c060301808,0x30180c06030180c,0x5115e2aa18a95e0c,0x30180c2cac96483,0x30180c06030180c,0x280e00152c854af,0x28000a0001c140a,0x30183605000140a,0x4000c060301836,0x1806030300001,0x83605800140a,0x30180e0002c6c04,0x800040300e00,0x200004000440011,0x1006068001a06,0x180c000d80036,0x30000006000180f,0x3c6c06000180000,0x345008003236,0x400591b0186d46,0x1e06030640001,0x1c18071e8040001,0x1c18070601c7a3f,0x1c0e0c1f81c180c,0x30180c0601c7a6e,0x301807060fc0e0c,0xf68e201e830540c,0xf47a3d1e8f440a7,0xa47a041e8307a04,0x32800c5a8f5683d,0xf47a0c06030180c,0xf4103d06030180c,0x30180c060201869,0xf4ea0c100f47a6e,0x810604060307a04,0xf4dc07038f440b6,0xf69008060307ab6,0x207a1008030180c,0x30540c06030180c,0xa8542a15524542a,0x301811060a8e472,0xa8542a15030220c,0x30180c06030182a,0xa8180c060fc180c,0x30180c06030180c,0x30180c060307e0c,0x30180c06030180c,0x30100c06030180c,0x30180c06020182c,0x305a0c151c8e42a,0x2e90611060301811,0x1c8540c15030e0ba,0x32940806030e42a,0x20181209030180c,0x100804060100804,0x100808020100807,0x100804020129604,0x101604020101e04,0x100804020100804,0x100804068100804,0x10080c060301808,0x3c180f060100804,0x30400402010080c,0x100804a08101820,0x10080c078303204,0x2f01837020440804,0x101e0402010080c,0x10094c020100804,0x100804020100804,0x3d780f1b8100804,0xe47239020100804,0xe670200f0e4c239,0xa8722a2a8a84055,0xe45439150a83c39,0x1843c39100e67a20,0x1547343150e44039,0xe45239a28e4722a,0x538554d150a4722f,0xe4842a1c8a85439,0xa854552a8a872a6,0x2c72041c84c540b,0xa88a2aa60a8082a,0xa85455101844061,0xa8545515154542a,0x10722a151545455,0x2c542a150e4082a,0x1e41a2a15034734f,0xf4542a150a81639,0xf478a71e81c7a07,0xf47a2a150aaa0af,0xf48a3d020f47a3d,0x3187ac51eb107a04,0x4ac78071e01c7807,0xf48a07038f27207,0x1c8a1f1e1147807,0xf0c2a71e01c78a7,0x1147a3da21147820,0x1107a461ed18783c,0x18478c71e1088c3c,0x107a0b308807a3d,0x184406102080163d,0x31c7a450381c7a20,0x347b51059148a3d,0x30163d3d8348ac7,0x2d920c058301008,0x32418080603c180f,0x20160c158ad9208,0x20100f040641142,0xac1148538201008,0x20320b0782c114a,0x2e9e2b05820160b,0xa810a007822a2a7,0xac102b0403c562b]) n126_cfg n126_l7 n126_len7 rfl (by decide +kernel)
def n126_d8_5 : List (List Nat) := [[w96,w136,w168,w201,w213,w232],[w96,w123,w168,w201,w213,w232],[w96,w134,w168,w170,w201,w213,w232],[w96,w134,w168,w201,w214,w232],[w11,w96,w134,w168,w201,w230,w232],[w11,w34,w96,w134,w168,w201,w232],[w82,w96,w134,w168,w201,w213,w232],[w65,w96,w134,w168,w176,w201,w213,w232],[w96,w134,w168,w176,w201,w213,w232],[w65,w86,w96,w134,w168,w201,w213,w232],[w65,w96,w107,w134,w168,w201,w213,w232],[w25,w65,w96,w134,w168,w201,w213,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l8_5 : LevelN true n126_T 8 n126_d8_5 :=
  levelStep_fast (nl := 145) (nx := n126_x7) (hintWords 512 7 [0x8c18070501c1007,0x300e0c038302807,0x1c18070381c0e07,0x202a08100202a08,0x5452080a81c100f,0x3c3208040201007,0x1c52231481c400f,0x3c0e08650801022,0x1c10ca078200e29,0x940e0f038200e29,0x501e070781c1e07,0x1c0e07038501e07,0x8040420781c1e07,0xfc0e191283c3242,0x32d9642038fc542a,0xa80e200783c3242,0x32c4042a981c5552,0x3c32071503c0e20,0x1c54071501c1ecb,0x1008070203c0e0f,0x100804038100804,0x3c0e0f0382c0804,0x1c1e07020100804,0x108080402010080f,0x641004020100804,0x100804020641e0f,0x106ecd668dc0811,0x3c0804020100804,0x100804020100804,0x100804020106e04,0x10080f02010080b,0x104204020100804,0x200822020100804,0x100804068100804,0x3d9a0f1b8100804,0x1c1e07020100804,0x3c0e0f038440e0f,0x1c0e070381c1e07,0xa42211620ac0e0f,0x447e071483c1e19,0xad9c291581c4211,0x8422070883c2219,0x459c1115b100e11,0x3381e2b038442207,0xa80e11038440e2b,0x8c522a150a80e20,0x1ea45c150a85e07,0x2c540403810540b,0xa8542a038a85455,0xa8542a0201c4204,0x340e0d1502c0f54,0x1caa072a81c162a,0xa80e551001c4055,0x1540e2a101545455,0x1540e551001caa07,0x154546610080cc42,0xaaaa2a2e0a85455,0x34da642150a8542a,0x1c0e2a2a95454b0,0x154542033080cc07,0xa8aa2a2a8a8aa2a,0x1c7a041e8a8542a,0x100e3d038f58807,0x1c0e3d0381c0e22,0x1c0e071e8888c07,0xf40807038f6a65e,0xf48a071e82c0e04,0x2c0e071e8340e07,0x1c0e3d038f40e3d,0xf45407039780e3d,0x1c7a071e8f47a3d,0x800e070381c0e07,0x1c7a070381c0e07,0x1c0e07039140e07,0x114cc20101988407,0x2c5a8d4212c47a3d,0x1984066100f47a66,0x1c003d6a0f48a20,0xe03050001403,0x80205800140a,0x2006070002c0404,0x8000600c1e00,0x200004000440011,0x1002068001a02,0x30060a0000c1402,0x6030180c6c03,0x300606018000601,0xc1c00010000400,0xc000300400,0x8040001000000c,0x6ac01000080603,0x1aa36030daae00,0xc0403010000403,0x2000603008000200,0x300a03018140605,0x2c0603018100a03,0x140605018140603,0xc06030180c0a03,0x1406030180c0603,0xc0a020180c0a0c,0x14060301808180c,0xc0a030180c0605,0xc0605018140605,0xc080401830060c,0xc08030380c1805,0xd0003018300604,0xc08030200c0620,0x10095802830060c,0xc0803ac8140a04,0x140603028200a04,0xdc0811020100804,0x14080402831ac0c,0x100a040280c060e,0x140805020100a04,0x2c0604018380604,0x140803020140803,0x100608028100604,0x1406050200c1a05,0x1008030280c0a03,0xc06040180c0804,0x2c0a03018140605,0x140603060140603,0xc0a030280c0a03,0xc04030180c0603,0xc060301808060c,0x7006030f06c0603,0xc064201874061f,0x1418050180c0603,0x140a03018301803,0x14060b000081805,0x2c000306014055a,0x140a05000141000,0x140a0b028140b58,0x140c05000040200,0x14060c028300608,0x300a05060140a14,0xc0402010300a05,0x143c1b028140403,0x1080a1d0287c3805,0x301805010140a02,0x140a0506032b620,0x8c0620020080042,0xc1802060100600,0x804050280c340c,0x7c38200100c0602,0x74401c0f06c401b,0x20100006030f81d,0x300804020306c00,0x40200100302636,0x301808030181000,0x8040510030180c,0x80400c060301805,0x407c]) n126_cfg n126_l7 n126_len7 rfl (by decide +kernel)
def n126_d8_6 : List (List Nat) := [[w65,w96,w118,w134,w168,w213,w232],[w14,w65,w96,w134,w168,w213,w232],[w65,w96,w127,w134,w168,w201,w232],[w5,w65,w96,w134,w168,w201,w232],[w65,w96,w134,w168,w201,w230,w232],[w34,w65,w96,w134,w168,w201,w232],[w96,w118,w134,w168,w201,w213,w224,w232],[w96,w129,w134,w168,w201,w213,w232],[w96,w134,w168,w197,w201,w213,w232],[w96,w134,w168,w196,w201,w213,w232],[w96,w134,w168,w185,w201,w213,w232],[w66,w96,w134,w168,w201,w213,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l8_6 : LevelN true n126_T 8 n126_d8_6 :=
  levelStep_fast (nl := 145) (nx := n126_x7) (hintWords 512 7 [0x38180201030180c,0x8040701020040a,0x8180204008100c,0x70041c010140405,0x300e020e8083a02,0x818020701c180c,0x30180506030040c,0x74181c0d86c3805,0x14040c07808181d,0x838020e0080a02,0x8180202874041d,0x30040c0d808181c,0x16b81b028083a02,0x70b2050e816ba1c,0xc180f0186c381b,0x3c04070180c0607,0x8060201808060c,0xc04030100c0403,0x20040801808180c,0xc04030100c0403,0xc0602018080602,0x30060c018300602,0xc18030600c1803,0x30180206008180c,0x30040c010301802,0x57db02aaf0a9b002,0x36454d86ab65b27c,0x70080206030182a,0x1a404040e0300429,0x81802040081002,0x1d4180401010180c,0x4018080101c0e02,0x1c0e1c040301802,0x300e0c010080e1c,0x1c180c038081807,0x3018070601cdc07,0x7c396010070181e,0x36838020e0700420,0x81802ad8316a1c,0x8180201030040c,0x1a8d40201030040c,0x1a804206d080f802,0x6c3c1b08808d402,0x30360c0d8300411,0x6ec21e0d8303c0c,0x6c041b0d8083c1e,0x8180c06078361e,0x30040801020042c,0x302202088301802,0x30100214030042d,0x81808060300412,0x8180c060301802,0x30540c06030180c,0x8180206030180c,0x30040c010081802,0x8e472010081802,0x8e4023836db67c,0xe45e05150a87272,0x2c0b561c8a40a29,0x141605020140805,0x14081b0f0144020,0x343c0b028783604,0xe47239058781a05,0x800a05100e40a39,0x6c402a101545439,0x1472201c880721b,0x154735c028144039,0x6ec61eb10780b5e,0x37472420f0e43c1b,0x7c4005028140a39,0x780a20028800a1e,0x14aa050f06c0a1b,0x100a1b0f06c3c55,0x71880502071881c,0x70781f0e01c3807,0x700a1e0f082c8d8,0xf1be1c6f0700a1c,0x148c3c220148a45,0x100a0b02d5c7846,0x1c0e05058140805,0x1081a0506b801605,0xf00a3c038f00e0b,0x1c8a3c038140a07,0x1478071e01c8a07,0x15c795d02814403c,0x1478e01e1080b5f,0x800a20028140a05,0x418012b814ae05,0x41801038040e0c,0x100030360c,0x3840204008040200,0x40207008043601,0x40e01000042201,0x40211008002201,0x6c022b00b880207,0x400008040201,0x38c0201028880202,0x4360200808021b,0x40c01043900201,0xe070381c0e00,0x1c00070381c0004,0x1c0e071b01c0e36,0xe010081c0007,0x440e00038180c07,0xd80800020d80e00,0x1c000c0381c000b,0x2004038001807,0x8000381c0007,0x200c07000340c07,0x1836000d84000,0x1c000700030000c,0x1800001081c1800,0x2236088d80c00,0x186c07000045201,0xa40201038002236,0x4002b030185600,0x804070081c0029,0x1c04050381c0a07,0x808020381c0e07,0x6c38070101c0e07,0x140e070381c381b,0x200407010082202,0x80402038081e02,0x8541b0101c3802,0x140e0201074042b,0x1404040102c0a04,0x700a2a0d8140405,0x1c0411028440a07,0x1c04070e0100411,0x81a0703808081c,0x80e1c010200e07,0x7056020e8083807,0x3c06020186c381b,0xc08030280c2203,0x1c060c0181c060c,0x3c36030181c0603,0xac061d0183c3803,0xc1c02010440405,0x380408010a80608,0x87e1c010a80603,0x83a0215808541b,0x816030200c1602,0x85403018380404,0x15881c028a83605,0x80e07018440a11,0x100611010440604,0xc1a020680c1002,0xc22020880c0408,0x7056030100c5602,0x800e080386c381b,0x100804020100e04,0x2c0804020100807,0x10402003cf04007,0x200e0b038100804,0x101604020100804,0x207e08020100804,0x44080402010103f,0x20e8080402c1004,0x100804020100804,0x100804020100804,0x100804020101004,0x101604020101604,0x840804020100804,0x104404020100804,0x1008040205c1004,0x10080402010080b,0x1010740582c1608,0x380607018100804,0x500e0e01830060c,0xc10020400c1c02,0x1004040182c043f,0x1004070380c1603,0x80803088082203,0x20060d010340608,0xc1e030780c0403,0x1c060e0181c0605,0xc38030d80c060e,0x8400202820061d,0x70043f0180c1c02,0x810021f86c043f,0x2c0603058080408,0x7c3805b286c0a02,0x80602040141605,0x200602018200403,0xd870361c]) n126_cfg n126_l7 n126_len7 rfl (by decide +kernel)
def n126_d8_7 : List (List Nat) := [[w96,w134,w168,w201,w223,w232],[w95,w96,w134,w168,w201,w230,w232],[w79,w96,w134,w168,w201,w213,w232],[w96,w134,w168,w177,w201,w213,w232],[w90,w96,w134,w168,w201,w213,w232],[w25,w72,w96,w134,w168,w201,w213,w232],[w72,w96,w118,w134,w168,w201,w213,w232],[w5,w72,w96,w134,w168,w201,w232],[w31,w72,w96,w134,w168,w201,w213,w232],[w72,w96,w134,w168,w201,w230,w232],[w96,w134,w151,w168,w201,w213,w232],[w134,w151,w168,w201,w213,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l8_7 : LevelN true n126_T 8 n126_d8_7 :=
  levelStep_fast (nl := 145) (nx := n126_x7) (hintWords 512 7 [0x1c22070a01c1007,0x1c0e14038a80e0b,0x2c10070a01c0e07,0x2054081f8202208,0x200e21088207e07,0x441611058201008,0x218807088842207,0x1c2211038201611,0x1c2207043885408,0xe816070682c0e08,0x2c0e5c1d02c0e29,0x1c160b0201c080b,0x594160b038a8160b,0x1c42040582c1607,0x2c75661582c1604,0x2c0e20038e80e0b,0x800f3d1001c1607,0x80162b038ac0e20,0xe8160b1d02c0e0b,0xac745c1d170740b,0xe8562b1d59c565c,0xe8f23a1d02c742b,0x1c0e070582c160b,0xac740b0582c163a,0x2c160b1d0ac562b,0xac160b058e87479,0x3400080401c003a,0x2c0008040000e08,0x1036020000836,0x20100f00020100e,0x2200040000800,0x2000080301c0004,0x1008040001006,0x301836060306c0a,0x20000100800180c,0xd80008060180c08,0x1000040006c00,0x200000040000008,0xd81e36040180006,0x39c0001b48040168,0x40200040d80c36,0x40008030181000,0x101808040300200,0x1c080b020100804,0x3c1604020100804,0x10080c1003e7c0c,0x10100b058200804,0x2c080402010080b,0x5a81004020100804,0x100804020201e08,0x101008040200811,0x100804020100804,0x100804b58100804,0x100804020200804,0x101604020101604,0x100804020100804,0x100804040100804,0x10080402010080b,0x1008040402c1608,0x60180f0601c0404,0x3804070783c1a02,0x81e02040081002,0x2c0a04010100a0b,0x443804010201002,0x740e02020702202,0x8180804034040d,0x80a0f060141802,0x30040f0783c180c,0x741e080e06c361c,0xad802028201e1d,0x9d21c010080402,0x810020400ada1b,0x5b83605010140a02,0x200a0b02ba43805,0x7410020e0083802,0x6c381b0e0201002,0x1d408100101000,0x300e08040200808,0x8010080402c0eeb,0xac4e07103b01e0f,0x201008038ac5620,0x1008000180c08,0xd81004020101036,0x4016c043b41013,0x30180b040200001,0x201606060181020,0x20160b040201008,0x201000040180c08,0x100804021d424,0x5a80a0001008000e,0x408078080a08,0x300e08040000201,0x21d6142c81c180c,0x20180f06030180c,0x801608078181806,0xac5607040201620,0x201008040201007,0x21dd6f04020100f,0x201011040ac1008,0x205608158ac562b,0xad762b15dc056bb,0x201008040ac562b,0x201008040301008,0x201008040201008,0x20102d040201011,0x22da08040205408,0x2ec1008040201008,0x30180c062ec180c,0x201008040201870,0x20100804020100c,0x201008040201008,0x201008b8aece4bb,0x200408040201008,0x1016027502c4004,0x30180f03820100b,0x2010200a01c400c,0xac0e0b0582c1f72,0x2c100b058200e2b,0x100b6801008160d,0x70040b078080a04,0x3c1e0b05870361b,0x2ee2200583c160b,0x2c160b0582c160f,0x2c74291d02c740d,0x10160b058ead23a,0x4c160b05810756b,0x2c163a1502c163a,0x1074040582c756e,0xe8720b058e8560b,0x154160b0582c723a,0xac5639211543c39,0x2c160b058e8562b,0x5bc740b1d02c1620,0x5d05773158e8aa3a,0xe8742b1d0ac563a,0x2c160b0582c743a,0xac740b058e8560b,0xe8160b1d0ac562b,0x28140a1d02c163a,0x2c160a05028140a,0x30180c05830160b,0x3c180b058fc260c,0x30180c07830180c,0x30181e06030181e,0x2c1a0d06834160b,0x10140805028140b,0x30160c0602c0e0a,0x30180c06030180c,0x2c160d0682c180c,0x3018040604c160c,0x30180f060201604,0x30080c060301e0c,0x301604060441811,0x34180d068342e08,0x3c160f058201618,0x2c26130584c260b,0x3c1e0f0782c160b,0x341a0b058341a0b,0x30160a05028140b,0x1e8180f0608c1613,0x34160c118781823,0xfc260c0982c160d,0x303c0c078301e0b,0x5d81a0dba82c181e,0x4c16130583c160b,0x2c160b0984c1613,0x34160f0f03cf40b,0x160d0682c160d]) n126_cfg n126_l7 n126_len7 rfl (by decide +kernel)
def n126_d8_8 : List (List Nat) := [[w42,w134,w168,w201,w213,w232],[w55,w96,w134,w168,w201,w213,w232],[w96,w134,w168,w201,w225,w232],[w96,w107,w127,w168,w201,w232],[w35,w96,w107,w134,w201,w213,w232],[w96,w134,w168,w188,w201,w213,w232],[w8,w96,w134,w168,w201,w232],[w24,w96,w134,w168,w201,w213,w232],[w3,w96,w134,w168,w201,w232],[w25,w35,w96,w134,w201,w213,w232],[w25,w96,w134,w168,w200,w201,w213,w232],[w19,w25,w96,w134,w168,w201,w213,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l8_8 : LevelN true n126_T 8 n126_d8_8 :=
  levelStep_fast (nl := 145) (nx := n126_x7) (hintWords 512 7 [0x1c26070a01c2807,0x1c0e14038500e0b,0x2c16070681c0e07,0x20446811182c2613,0x2c0e234a2044607,0x4c16130582c1a0d,0x2c26070584c2607,0x1c8e470382c160b,0x1c1a07058341a0b,0x30040c0701c040b,0x81002020080e0e,0x100a080108c0408,0x2c1602058140802,0x702202088700802,0x34040d068200404,0x1446020108c100b,0x81c0e010142613,0x341a0b0e06c361c,0x380402098080a0b,0x8461c0108c0402,0x81a0205808461b,0x14040b028141602,0x2c0a130e014261b,0x838020e0081605,0x6c380b058081a0b,0x2c3c291491c361c,0x78542a2382c2211,0x341a0b0f044221e,0xa4460b08844160b,0x464621118a4522a,0x341a0b108a44211,0x44221105844160b,0x2c220b098442213,0x34162a088445411,0xc4220d0882c160d,0x8008313a9d4ea75,0xfc08043a8c40820,0xc8635b105004031,0x48d1c753a8106232,0x1d4ea313a810ea31,0xc462313a8c4ea31,0x1d40875470100831,0x111c0447010ea04,0x106204188c40832,0xc51c0418810ea31,0x101008020c46432,0x200c0b040201a08,0x101004030200808,0x201006020100c08,0x18160b0582c0c08,0x808420030201006,0x181006088440c42,0x2c0c04020181006,0x180c0b030181606,0x2c0c08030200c0b,0x181006040180c09,0x181006032380808,0x181006030200c04,0x181008030442206,0x180c06030201a06,0x1008051b0080436,0x1c480c0601c0405,0x8480c060081802,0x74101c0d86c380c,0x8043601014101d,0x20040f01020040e,0x701002010200402,0x86c020a86c0415,0x140805058080436,0x14080501010040b,0x700a230d8140802,0x100404028100a22,0x4404110e0100404,0x81a1d04008081c,0x70041c01020100d,0x70361c040083a02,0x48220408810221b,0x880804080101004,0x102204088104204,0x20100c020440808,0x30400c020105a0c,0xb4102006020182a,0x2054080a8200804,0xa8082d040201008,0xa81004168101004,0x14040200010f3,0x1446040001c0804,0x10000e020080804,0x800020000800,0x200c04000340c04,0x100805000080400,0x40002100800405,0x4006030800001,0x80002000080002,0x11000000800,0x80a05010080002,0x140800008100200,0x401000100a06,0x2000e8080c02,0x845220020800801,0xa80822110124623,0x805604158105404,0xb40804168785229,0x803c2b0f0a85420,0xa44629020105a2b,0xb456f5148ac522a,0x105a04158105404,0x10080615bd4542b,0x180804020183004,0x181004030100c04,0x180c04030100c04,0x181004030180c04,0x100804020100c04,0x101004020184004,0x100804020100c04,0x200804030100806,0x804020030201006,0x181006020100c20,0x181006040181006,0x200c06040180c04,0x100806030200c06,0x215c06030201006,0x3d81ec9030180c06,0x80002010140ac9,0x101000118206e04,0x81e0f010200408,0xac36370d89c3837,0xdc160804020101c,0x155808040801808,0x200008000140402,0x2c0836020d81008,0x1810087bbdc100b,0x201000008040006,0x100003040180cae,0x2010080188c6e08,0x4008060200800,0xd808041b0001008,0x200001008000c06,0x2016037c03c0608,0xdc3a03018741008,0xf4562b1b8ac4e3d,0x2c6e0b040201008,0x2c1608040201008,0xcae030201008]) n126_cfg n126_l7 n126_len7 rfl (by decide +kernel)
def n126_d8_9 : List (List Nat) := [[w96,w134,w139,w168,w201,w213,w232],[w96,w134,w168,w201,w217,w232],[w96,w134,w141,w168,w201,w213],[w43,w96,w127,w168,w201,w232],[w96,w118,w134,w159,w168,w201,w213,w232],[w96,w134,w159,w168,w201,w213,w232],[w96,w118,w134,w168,w190,w201,w213,w232],[w96,w134,w168,w190,w201,w213,w232],[w96,w118,w134,w168,w201,w213,w226,w232],[w53,w96,w118,w134,w168,w201,w213,w232],[w96,w118,w127,w134,w168,w201,w232],[w5,w96,w118,w134,w168,w201,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l8_9 : LevelN true n126_T 8 n126_d8_9 :=
  levelStep_fast (nl := 145) (nx := n126_x7) (hintWords 512 7 [0x300e0206008040c,0x300a0c0101c480c,0x8480c060080a13,0x34101c0d86c380c,0x8100207008100d,0x8260202810040f,0x701002010200402,0x810020a86c0415,0x80805058080408,0x810080102c0a04,0x103811010443804,0x201a02068341002,0x816050282c0408,0x14261c0284c3605,0x70041c010200a0b,0x70361c040081a02,0x44160c04020181b,0x78182a0611c1611,0x201a0d040302211,0xa8101504044100b,0x482208110405208,0x2c1008040202a08,0x442611088441611,0xa8100b088202611,0x201a0d040a82211,0x20100c040342208,0x30160806834100c,0x881842061081613,0x20100804030562b,0x54101509820260b,0xac1015148202a08,0x201608058201015,0x34100d04034100d,0x4c560b0982c260b,0x88562b1104c260b,0x88ea29060201808,0x1d41075041d4ea31,0x10ea08041d41008,0xc4080418810520c,0xc86408060801820,0x10ea043a8100808,0x106404148105204,0x101004188106208,0x301032190200831,0x1400050301c00,0x300000128004a0c,0x4180206030043f,0x30480c078307e01,0x301824070901c07,0x38480e12038480e,0x94000f060080024,0x30180f060300425,0x300405bb8300a0c,0x10020603c180c,0x1af008060000201,0x2af579041b40c0c,0x28140a05028140a,0x307e0c06030180a,0x30180c060301e0c,0xfc180c0f030180c,0x28140a06030180c,0x301807050281408,0x30180c06030180c,0x30180c06030180c,0x30080c05830180c,0x30180f0602c1804,0x30080c040300e0c,0x301804060441811,0x34180c068302e08,0x3c1e0f078201818,0x20ef61e0f0783c1e,0x3c1e0f07965f6fb,0x783c1e0783c1e0f,0xd84805120900a1e,0x140a24028901805,0x100a00070140036,0x140a05058140a05,0x900a24028d80a36,0xd80400010000000,0x361b0140a05,0x140a02028140402,0x180a00008040002,0x146c24120d81005,0x100807028140804,0x904805060140804,0x804036020106c05,0x106c36118144020,0x106c041b0640a05,0xd80a36120141005,0x906c36088d86c04,0x380a04020144836,0x106c05020140a05,0x100a04028106c05,0x141605020141c05,0x100a041b0100a04,0x140804040140836,0xd80a0402810080d,0xd80836120144805,0x5200120900004,0x100800382a,0x700036000d80000,0x2200000380000,0x180006000100000,0x3800,0x40000008000000,0x80200010000001,0x40001000000000,0x340c06030200c08,0x200c05000080400,0x40002040180405,0x904806000000001,0x180c1d120181006,0x181006058184806,0x181006000180c06,0x180c08030380c00,0x80d7c000000c06,0x1c480c0601c0002,0x2906000d200,0x306c3f000082a02,0x8480c060086c23,0x10000803018100c,0x800148005200,0x8363a8002a6e,0x1008011d46c04,0x200c10000400c08,0x4636000544400,0x800290e0006c22,0x8c0006000180029,0x5410020a8080002,0x40004008dc00,0x186c021b0900402,0x1002030081036,0x88001100088000c,0x544400110002200,0x6c23000886c00,0x18002201000441b,0x90180c140000c00,0x82a02000b00028,0x86c23060d87e00,0x18100c010a8180c,0xb4002a150001006,0x85a36088002236,0x2406040001008,0x80002000200c12,0x854000a8a81002,0xa80402000080008,0x81036030d80436,0x200406]) n126_cfg n126_l7 n126_len7 rfl (by decide +kernel)
def n126_d8_10 : List (List Nat) := [[w96,w118,w134,w168,w201,w213,w230,w232],[w96,w118,w134,w168,w201,w230,w232],[w34,w96,w118,w134,w168,w201,w232],[w35,w96,w118,w134,w168,w201,w213,w232],[w10,w96,w134,w168,w201,w232],[w96,w100,w134,w168,w201,w213,w232],[w96,w134,w168,w171,w201,w213,w232],[w14,w96,w127,w134,w168,w201,w232],[w5,w14,w96,w134,w168,w201,w232],[w14,w96,w134,w168,w201,w230,w232],[w14,w34,w96,w134,w168,w201,w232],[w14,w35,w96,w134,w168,w201,w213,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l8_10 : LevelN true n126_T 8 n126_d8_10 :=
  levelStep_fast (nl := 145) (nx := n126_x7) (hintWords 512 7 [0xa802290081c3c01,0x46c36008046c1b,0x46c01008046c01,0x408010086c0236,0x40211008042201,0x100201070040004,0x6fa01008100200,0x4021b0082c020d,0x5f80200008040201,0xa15008080002,0x140000110006c01,0x6c04010106c0201,0xd80236008d80201,0x7af220008046c01,0x8c520117804405c,0x14462302ca00229,0xdab8051550c5405,0x5bdf4fa2e0d80201,0x100a0b008a85401,0xa45205058140801,0x4080102006fe01,0x34020d7e02c0380,0xa40a011b004177c,0x45205150045429,0x4460100e0b0223,0x140a29008a40223,0x3e80a22110d80a05,0x143601008144605,0x46c011b0a80a2a,0x800110004400,0x880022000100022,0x8c4436110000000,0xc00028003800,0x1cbd7bbd01c0006,0x8c22230008800,0x1140a051188c0b29,0x180c5eae8148b44,0x1416001111400ee,0x1180a0b028100004,0x34000d0302c0046,0x1180a001b0001606,0x8c05228004446,0x140a05028180006,0x140c05118140c05,0x1226040301045,0x101009068901004,0x402000340008,0x408078080c06,0x1644005028000201,0x3f8b2592c821fa20,0x20100b020101608,0x201005020442204,0x180c08068200a08,0xd81008043f81008,0x180a060288c4636,0x443c11060440a05,0x442210148201012,0x441e11088842222,0x201808088ac102a,0x3c18110891c1808,0x22000c040301e0c,0x3c1015040441015,0x443208040201008,0x20110008820220f,0xc140a01822000f,0x30060a0500c040a,0x300603060fc060c,0x30060c0180c1e03,0x814030600c1803,0x2c060a0101c0608,0xc16020200c0802,0x30060f018200607,0x82203088080803,0x34060d010200604,0x8040c010301002,0x30180c0100c060f,0x30040c010301802,0xa83c020180c0402,0x406027cc1878541e,0xc04030100c04d5,0xd8541e150780602,0xd808041b0d80402,0xd80802020080e36,0x106c020783c040c,0xd81e20078806c04,0x8c0402020d80423,0x81002020080802,0xd804041b0080402,0xd80436010d80411,0x3c6c04020080804,0x106c36020d86c02,0x81602020d80836,0x106c040103c0404,0xd80802020d80802,0x10040d1b0100408,0x81e021b0080802,0x1c00041b0106c0f,0xe02348001802,0x100029000a40004,0x10047500054dc00,0x2010023a8080800,0x82000080081000,0x80000148300008,0x86c23060d80002,0x18100c010f4183d,0xd8002a150001006,0xa47a001b0880023,0x180006000a40400,0x2a02000084600,0x2a0801020046e,0xf40415010000415,0x81036030d8043d,0xa80011000f4043d,0x1800150002200,0x886c000a8a8002a,0x5472000d85400,0xc00030005402,0xa0042c00030042a,0x44042a000545400,0x201002168082200,0x85400090081000,0x306c00010080008,0x8e40c060086c23,0x8000803018100c,0x81002150000400,0x80400010005408,0x206c061b0086c72,0x1545401040080c02,0xa802202a8bc021e,0x1002041b02c0223,0xa80229149541636,0x45401020040801,0x2c540d00834540b,0x8caa36008a4aa01,0x578aa5515154aa36,0x40caa5c1b0040236,0xa80236008d80255,0x8c022a148a45255,0xa8022a00807082a,0xd8aa36148045201,0xda0636150886c2a,0x1545436008046c23,0x236008d8aa2a,0x100022000880004,0x15c8800c195c0e00,0xd81600111140007,0x1187a0b1b0100004,0x34000d0302c0046,0x44002b8001606,0xa86c22000000022,0x18003d000f4002a,0xd800462b8000c00,0xf48a3d2b8d84657,0xae060317abe57,0x1187a45000d80036,0x180006000888c46,0xd80c36228f47a36,0x24003d030f48a23,0x341000068200404,0x81fad5100101202,0x2016040202c10fe,0x4081004088440808,0xc1008040201a08,0x4020000c100c,0x403018080c06,0x355fc361b0000201,0x201008043f80c06,0x186c23118d86c08,0x810200c36]) n126_cfg n126_l7 n126_len7 rfl (by decide +kernel)
def n126_d8_11 : List (List Nat) := [[w96,w134,w168,w201,w218,w232],[w96,w134,w168,w191,w201,w232],[w96,w127,w134,w168,w201,w212,w232],[w31,w96,w127,w134,w168,w201,w232],[w96,w134,w168,w198,w201,w213,w232],[w96,w134,w168,w169,w201,w232],[w5,w96,w134,w168,w201,w212,w232],[w5,w31,w96,w134,w168,w201,w232],[w5,w35,w96,w134,w168,w201,w232],[w5,w96,w134,w168,w200,w201,w232],[w5,w19,w96,w134,w168,w201,w232],[w96,w133,w134,w168,w201,w212,w213,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l8_11 : LevelN true n126_T 8 n126_d8_11 :=
  levelStep_fast (nl := 145) (nx := n126_x7) (hintWords 512 7 [0x44224706020100c,0x443c0c150301c0c,0x541104060201811,0x205408070202208,0x201012088202029,0x445411070201008,0x204411088842211,0xa82211150220811,0xac2208040385408,0x10ea23148a44008,0x80400402080ea04,0x9c40b3105804147,0xa44604021d44675,0x100923c288c5275,0xa44629119d45221,0x88440414acc5306,0x1d40875021d40875,0x106e04c38130c04,0xf44eb35989c08b3,0x1a8486a100f40804,0xf47a6a020100804,0x107a041e81c086a,0x10d420350801804,0x107a04020f42204,0x107a3d1e8f47a04,0xf4083d020f4083d,0x100804020107a04,0x10483d1e8900804,0x107a041ee200823,0x41c48370a8101004,0x10083d370100824,0x100804020100804,0x41c7a37021d47a04,0x4008041e820083d,0x8180402008083d,0x1038040101c0804,0x80802020700802,0x100404010541004,0x100404020131223,0x100410020100475,0x803804020701004,0x100804020800402,0x804020010804002,0x10081c088100820,0x8381c01010081c,0x8080402070081c,0x80402010100404,0x100802014200437,0x100804370100804,0x80037014200404,0xa11088140002,0x300007150301807,0x1802150301802,0x200c0604000361b,0x1c00010000400,0x800040003c0008,0x2a00040080008,0x80002000005400,0x1605020141600,0x6c0002028140404,0x140c05110000a2a,0x800040200408,0x200004000440011,0x1006068001a06,0x18040008808221c,0x8036000d8001002,0xb40804168884046,0x829220100100820,0x885b70102e44161,0x104422168880804,0x1184446110b44404,0x884204232e57246,0xb4082d020b4082d,0x106e04110104404,0x4716b95ce2808b9,0x440804020442211,0x442211020100804,0x102204088442211,0x442211088442211,0x10081139090e420,0xa02272391c8e411,0x801811088102204,0x440804089c84072,0x104611151c8e42a,0x921408088440808,0x44222a08844490b,0x102211088102204,0x1c85411150440811,0x44220404044e42a,0x443611010200812,0x6c221b08808221b,0x10081b020100811,0x8361b01044081b,0x4422020886c221b,0x44042808844040c,0x104602040081002,0x20042d088082211,0x801011088082411,0x4408040888c0402,0x821820010a85402,0x80402020082371,0x8050c014340402,0x445411088440811,0xa8042a010102204,0x102208088201004,0x100811088442208,0x440804020102204,0x201008088442211,0x20080c040200808,0x101008040105008,0x102208020201008,0x6301008020a81008,0x201008040201008,0x80e020088100811,0x201008040201070,0x201008040200804,0x201008040201008,0x101008020440811,0x201008040441008,0xac362b0d8202408,0x6f142b0d8205608,0x6c561b04009762b,0x8361b010200411,0x804080406c101b,0x2004bb389c57608,0x81002140201808,0x20100804008542a,0x80408010201012,0x200408010200408,0x200408010080402,0xb41011040200402,0x2004bb150081002,0x200408040202408,0x205408040201012,0x201008040201002,0xac560804044102b,0xad760815820562b,0xac562b5d8ac578b,0x20100804020102b,0x205008040201808,0x201008040201008,0x201008088201008,0x20100815020102d,0x1c4e4bb040201008,0x201072391c8e4bb,0x201008040201008,0x201008040201008,0x201008152ece4bb,0xa81008040201008,0x309e0b0183c0608,0x141a0b8702c184f,0x140603028140804,0x803058200a00,0x447a150282c0803,0x10000582c7a11,0x2c160b124286e08,0x2c6e0b1b8d81636,0x400361b43e1e0b,0x1006030200001]) n126_cfg n126_l7 n126_len7 rfl (by decide +kernel)
def n126_d8_12 : List (List Nat) := [[w31,w96,w133,w134,w168,w201,w213,w232],[w96,w133,w134,w168,w201,w230,w232],[w96,w120,w134,w168,w201,w213,w232],[w96,w134,w168,w201,w219,w232],[w96,w134,w168,w181,w201,w213,w232],[w134,w168,w181,w201,w213,w232],[w22,w134,w168,w201,w213,w232],[w96,w134,w168,w201,w228,w232],[w68,w96,w134,w168,w201,w213,w232],[w96,w126,w134,w168,w201,w213,w232],[w96,w134,w168,w201,w212,w230,w232],[w34,w96,w134,w168,w201,w212,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l8_12 : LevelN true n126_T 8 n126_d8_12 :=
  levelStep_fast (nl := 145) (nx := n126_x7) (hintWords 512 7 [0x10000227830184f,0x2c080b010541637,0xdc0008040001000,0x201000d86c0b,0x801e0b040180c08,0x100a0d05c38160b,0x70040b078080a04,0x4346e0201070361b,0xd86e360102c1602,0x2c030f8782c160b,0x416011002c3c0b,0xd8160b1b004743a,0x40236211088442,0xe8f20b0582c7436,0x106c0b008341601,0x2c1601058d80801,0x2c03060582c022a,0xe85601020040801,0x46c011b004160b,0x6345706008e8023a,0xa4742b008ac0201,0x2c6c0b1d02c020b,0x2c6c2b058d81636,0x40236058e86c0b,0x46c3a0582c7436,0x90180c038080236,0x180402030300407,0x3018020288c1805,0x70361b0e0300424,0x81c02040180c08,0x2c040f010200408,0x81605020080805,0x8221c020081008,0x340c08010103811,0x180405040181a02,0x200402040080402,0x1804150d8082a1c,0x80a05010080c02,0x14441c0288c3605,0x70041c010200a06,0x701008010181002,0x3010080606c381b,0xa8184705844220b,0x30100c088443c0c,0x5410110402c1012,0x441010148205408,0x2c1008040201012,0x444211088441611,0xa8100b088204411,0x20242a040a82211,0x30180c040ac2208,0x2c160c06030180c,0x2c160b09830180c,0x30180c07830160b,0x30181e06030180f,0x34160b060303c0c,0x30160b058341a0d,0x30100c05030160c,0x30180c06020180a,0x2c180c06030180c,0x10180b0582c1a0d,0x2c1e0b02030160b,0x4c260b0984c160f,0x301e0c0582c160b,0x1018040601c180c,0x2c080c08830220c,0x301a0d0685c100c,0x3c1e0f0402c300d,0x34160b06834160f,0x3016130602c160d,0x301e0c07030180c,0x2c18230f0304623,0x4c160c0582c1a0d,0x4c260b0982c1e0b,0x2c160b0584c260b,0x78181e0603c180f,0x2f1e0d06e38160c,0x341a0b078381e0e,0x500e0b06834160b,0x1c16070981c2807,0x1c0e07038380e14,0x4c260b0581c1a07,0x8c0e0e402001c0b,0x341a0b0388c8e47,0x4c0e130584c160b,0x2c160b0981c1613,0x3416070711c0e0b,0x11c16070681c160d,0x2c2211058785229,0x44221e070a8540e,0x44160b06834161e,0xa4522a148381611,0x341629108442223,0x44220b0882c160d,0x441613088442611,0x2c5411088a8220b,0x441a110582c1a0d,0x20060a028100803,0xc16050500c1005,0x300607018100a04,0x140e030580c1e03,0x100611028440604,0xc1a050680c1005,0x10060c018300608,0x300603028100604,0x1006110180c1e03,0x1008050600c1803,0x3008050180c0a05,0x30180c020302211,0x100a050180c0a0c,0x140805100100a20,0xc0a030280c0a04,0x2204088100605,0x280007120281e07,0x141e001203c1e00,0x141e0f028140804,0x180c20000040200,0x14160002010000f,0x380008028100004,0x1005058001e05,0x100011000440004,0x181a00068181000,0x140800020d80008,0xa0f0003c1e00,0x4600006200823,0x140a06000180004,0x223008000a05,0x40004028180a23,0x1e05030140001,0x1544055100040001,0x154aa05028100805,0x100804020800a05,0x2c0804020104005,0x1408040282c1a0d,0x10460502954aa05,0x8c0829028100804,0x100804020132004,0xa80805058341a0b,0x100805020140805,0x100a04028100804,0x140804028101605,0x141605068140804,0x100804028100804,0x101a05020101605,0x107a04020100804,0x107a04020f4083d,0x107a05020100823,0x107a04028100a3d,0xf4083d02014083d,0x100a571015c4004,0x140a3d1e8140a04,0x800a041e8107a07,0x100805058341a0b,0x8c0a051e8f40a05,0x2c8c05020f4083d,0x1426040282c1a0d,0x140804028100a04,0x2c0a04020140813,0x2c0a3d028f40a04,0x83d06814083d]) n126_cfg n126_l7 n126_len7 rfl (by decide +kernel)
def n126_d8_13 : List (List Nat) := [[w96,w101,w134,w168,w201,w213,w232],[w96,w134,w168,w201,w215,w232],[w96,w134,w168,w201,w203,w213],[w96,w103,w134,w168,w201,w213,w232],[w31,w96,w111,w134,w168,w201,w213,w232],[w96,w111,w134,w168,w201,w213,w232],[w31,w96,w134,w168,w201,w230,w232],[w31,w34,w96,w134,w168,w201,w232],[w69,w96,w134,w168,w201,w213,w232],[w96,w131,w134,w168,w201,w213,w232],[w96,w131,w168,w201,w213,w232],[w47,w96,w168,w201,w213,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l8_13 : LevelN true n126_T 8 n126_d8_13 :=
  levelStep_fast (nl := 145) (nx := n126_x7) (hintWords 512 7 [0xc180c0182c1603,0x2c060c0580c180c,0xc1e030600c060b,0xc1a030600c1803,0x20060806028060b,0xc080c0580c140c,0x1006070182c1604,0x3008030600c1e03,0x200604060440611,0x2c100b0680c1a0d,0x3006030602c180c,0x2c180c06030180c,0x3c06030582c1a0d,0x2c26130584c540b,0xc1e030782c160b,0x341a0b01834060b,0x44160f1483c8e0b,0x781e0f0783c1611,0x2c1a0d0583c2211,0x3c1e1905844220b,0xa442110888c5229,0x2c220b058341a0b,0x4c2211098442211,0x44222a0882c220b,0x44160b06834160f,0x2c1e080408c220d,0x3c1e0f0782c260f,0xac56c4040341a08,0x20320809820160f,0x8c100804020100f,0x3c1608118ac1023,0x2c100b05820260b,0x3410130982c262b,0x201e2b158a8100d,0x30080402034100d,0x10080406030180c,0x30180c078301804,0x80180408844080c,0x30140c06030180c,0x1c180a060201808,0x30160c020100804,0x2c180706030180f,0x102211088440804,0x34180d060201804,0x30180402030100c,0x44220c02030180c,0x3c180c06030080c,0x104004020101e04,0x100861021844004,0x3c1e0f078102211,0x84002088102204,0x100002040080420,0x80802020080402,0x180400010040002,0x85c02010806e02,0x80402020080a02,0x2c041b010700402,0x80404010081a02,0x80402010103802,0x80e00020100436,0x8000a0001c040a,0x86c04020d80002,0x201000084111,0x100800b90180c20,0x80800020081600,0x3c00080102c0008,0x2200020002602,0x340408000100011,0x100400040081a00,0x40e000080800,0x31204118001c02,0x400020004600,0x400021b0100402,0xd80c36118000223,0x180400010040004,0x140200008022202,0x800804028800804,0x100805148100805,0x2c0805020100a23,0x6c08050206c0805,0x100a0d020100a04,0x144020100801604,0xa80a05020100813,0x2c081b0d8100a2a,0x1408040282c1a0d,0x104604028a85405,0x2c08040206c3791,0x100a040282c1a0d,0x140804020a80805,0x100a04020140813,0x141a050206c0a1b,0x100a1b0206c080b,0x14081c02014081c,0x1c0804028800804,0x100805230100805,0x2c0805020100a23,0x100805068100805,0x1038040e010380b,0x100804118103804,0x7008050e0103805,0x804020100103804,0x804005028100805,0x100a0b068341605,0x2c0a45898140a04,0x100a040282c1a0d,0x100a040284c0805,0x100804058141a05,0xd81036040d81436,0x106c041b02c6c0a,0xd81e0c060d80e36,0x306c041b03c180c,0x101836088d82611,0xac1a36068301036,0x106c36038306c08,0x1c18071b0100804,0x300e11038306c0c,0xd856070601c6c11,0x306c0c1b0d86c36,0xd86c0c1b0d81836,0x106c041b0ac6c0c,0xd840361b0806c36,0x44220f1b0106c04,0xd8560f078ac6c0f,0x1c0011100d83c11,0x1400038a41429,0x780029148a45220,0xa854201b0100836,0xa4022900888001e,0x5606030ac4400,0x836058000804,0x3c520e000206c04,0x105200148a41e00,0xa40013088a40010,0x181000020a40011,0x1d4000803034000d,0x5236020000836,0xa4522a000a4537e,0x445200470105200,0xa40021088a40021,0x5206158004604,0x106c041b0ac0c78,0x520114804ea00,0x8800041b0186c22,0xac4400148045201,0xa40222000ac0c06,0xa4522014804f000,0xa8407502010ea1e,0x444211470103c2a,0xac401e15a380821,0xa85392148100875,0x1d4222108a380829,0x1d45678148ac4604,0x840875020105404,0x1d4082b62010ea04,0x84222108a380804,0x105678150ad1c04,0x842278021e02221,0x100808060201808,0x440815040a81114,0x2010080a8101015,0x30400c020122808,0x20081108810182a,0x1054048a020400c,0x204404020840804,0x102211020122804,0x102204044545408,8]) n126_cfg n126_l7 n126_len7 rfl (by decide +kernel)
def n126_d8_14 : List (List Nat) := [[w96,w134,w168,w199,w201,w213,w232],[w94,w96,w134,w168,w201,w230,w232],[w69,w96,w134,w168,w201,w230,w232],[w96,w131,w134,w168,w201,w230,w232],[w96,w131,w134,w168,w201,w232],[w96,w131,w168,w201,w230,w232],[w96,w131,w168,w201,w232],[w47,w96,w168,w201,w230,w232],[w35,w96,w134,w168,w201,w230,w232],[w96,w134,w168,w199,w201,w230,w232],[w18,w96,w134,w168,w201,w230,w232],[w96,w134,w168,w200,w201,w230,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l8_14 : LevelN true n126_T 8 n126_d8_14 :=
  levelStep_fast (nl := 145) (nx := n126_x7) (hintWords 512 7 [0x1008051b0080436,0x1c540c1501c0405,0x8542a150081802,0x458381b1506c380e,0xd80405158743a2b,0xa80408010380402,0x700402010081002,0x86c021506c0516,0x140805058080436,0x14080501010040b,0x700a2a0d8140802,0x100404028100ac4,0x4c222a0e0100404,0x200404150702202,0x8102b068081a1d,0xa8381101044541c,0x70361c158083a02,0xd8403602010081b,0x2c6c1e1b0bc6c29,0xd81636020d80836,0x78402a1b0a85420,0x34400b1b0804036,0x1c5236058ac1a36,0xd80804020106c36,0x1040041001c5407,0x1c4007100d80804,0xa46c361b0d86c2b,0xdb26202e0d85236,0xd85236100d84036,0x1c6c041b0106c2b,0x106c041b0106c07,0xd85717150ac6c04,0xd80804020106c04,0x806c291b0a46c2f,0xd80836020d81636,0xa86c2a2a8786c0b,0x2c6c20100d84055,0xd8162b068d81a20,0x1008041b0d87239,0xd872551c9546c04,0xac0820020100820,0xd86c361b0ac4039,0x8328361c8d87236,0xd84036100d86d95,0x106c041b0ac6c39,0x106c041b0804036,0xac6c20020132c36,0xd840041b0ae3255,0xa45229100040919,0xa45220008bc0229,0x1008360f0045229,0x1706c1e150a84036,0xaf2836148045201,0x40804008ac401e,0x2c6c04008106c0b,0xa45401148a6fe01,0xa41601148a40229,0x1d4020b15834020d,0x45236020040836,0xa4522a008a45381,0x105201108105201,0xac0223148a40221,0xd8562b3c0045229,0xd852221b0106c04,0xa403971b0106c04,0x1e0542bcc0d85201,0x1e06c29008846c2b,0x8f3229149705201,0x4a846231488c5326,0x1729a5c3a88c4675,0x8453733c1e0b962,0xa44422118a4ea21,0x1e0539c14e6c539a,0x8c4623149d4ea29,0x8c4629c108cea29,0x1e0538d8308c5384,0x1d44675118a4f078,0x1e33a233a9e0ea23,0x1d43c29148833c78,0x78542a101d40804,0x804204108132620,0x10ea2b100785795,0xa4522a14e7c5204,0x1d45678148ac4223,0xac42c4020105404,0x8409a015010ea04,0x1e0542bd08a84204,0x1e0567802084562b,0x1d74ba4d1e884204,0x58eab4e9d9d67533,0x23b0a75ba1e0f167,0x1e355a9d469f4c75,0x1d72275c81d75678,0x6b8f078d6eb0ea78,0x100829100a43c29,0x8c5223148a85314,0x45056298a8ae4621,0x78542a104500804,0x803c2b100100820,0x88080415012282b,0x1054048a0105622,0xac5715150ac5404,0x340804020105604,0x100804068100804,0x10080d02010080d,0x10080d020100804,0x100804020101a04,0x801604020100804,0x10080402080743a,0x100804100804020,0x2c083a0582c7404,0x8c7423020100804,0x1009ac0208c083a,0xe8740b1d0100804,0x10080405810740d,0x100804020100804,0x100813058100804,0x34160b058e80804,0x10080402010083a,0x1008051b0a45236,0xa8542a150800a05,0x14542a150143c05,0x6586c1b1506c6c1e,0xd86c05158803c2b,0xa86c291b5fc0a05,0xd80a36148145205,0xd8541b0de805597,0x2c0a2b1b0a46c2a,0x140805058140805,0x3106c04028140805,0x100a04028100a2a,0xa81605150a83604,0xa8360b158340a0d,0xa80a2a0d8100a04,0xd836360d8d85605,0x80362a1b078362a,0x6c52361486c5436,0x106c040d82c6daf,0xa836040206c161b,0x346c0d0d82c6c2a,0xd86c292a8d8161b,0x15454550d8d80804,0xac6c1b0d8d83c1b,0xd86c361b0ac4055,0xab30360d8d8aa1b,0xd854361506c37a1,0xd808040d8ac6c29,0x106c2a228d8081b,0x6c081b1506c0836,0xd8561b2a86c082a,0x108743a2106c6c1b,0x2c16050282c1605,0xa80a0b02880161e,0xe8561b0d8ac0a2a,0xe80a3a3c82c160b,0xe8523a058140a0b,0x14543a0282c0bb0,0xac361bd68af3a2b,0x14743a1d0e8563a,0x100a0b028100a0b,0xac160b028140a05,0x14163a0282c1605,0x14081b058141a0b,0x14160b1d0ac3604,0x14162a0586c0a1b,0x6c161b1d02c740b]) n126_cfg n126_l7 n126_len7 rfl (by decide +kernel)
def n126_d8_15 : List (List Nat) := [[w19,w96,w134,w168,w201,w230,w232],[w96,w97,w134,w168,w201,w213,w232],[w96,w134,w168,w195,w201,w213,w232],[w96,w109,w134,w168,w201,w232],[w32,w96,w134,w168,w201,w213,w232],[w96,w134,w168,w201,w229,w232],[w96,w108,w134,w168,w201,w213,w232],[w96,w134,w166,w168,w201,w213,w232],[w71,w96,w134,w168,w201,w213,w232],[w96,w132,w134,w168,w201,w213,w232],[w96,w98,w134,w168,w201,w213,w232],[w96,w128,w134,w168,w201,w213,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l8_15 : LevelN true n126_T 8 n126_d8_15 :=
  levelStep_fast (nl := 145) (nx := n126_x7) (hintWords 512 7 [0x2c163a0f02c163a,0x2c74291d02c7420,0xe8080b058eb623a,0xe81a0b0582c1604,0xac16041d010160b,0x154743a2102c163a,0x154aa550582c160b,0x2c742b158ac5655,0xa8740b1d02c740b,0x6b8579e158e8aa3a,0xe8742b1d0ac563a,0x2c160b0582c743a,0xac740b058e8560b,0x2c160b1d0ac562b,0xe8160b1d02c540b,0x1c180c038102204,0x10080402010180c,0x301e07060300e04,0x1c0804020100804,0x10080a0202c0e0d,0x100804020101004,0x3c0804020100804,0x100804078100804,0x100804020100804,0x101a04020101004,0x301804020100804,0x30080402010180c,0x10080b068341604,0x100804020100804,0x100804020100804,0x10160d0682c0804,0x800402100100804,0x100802028100805,0xa804040101c080c,0x2c381b0d870042a,0x808020282c1a0d,0x85402040080802,0x103802010080404,0x34040b010a83602,0x100a04028100402,0x100a05020080802,0x1038050206c0a02,0x440802020140805,0x700802020700802,0x10040d020100404,0x1004040e0081004,0x6c380b01034041c,0x88442211088361c,0xb44623168888c46,0x30d865eb217aa05e,0x88442d110884427,0x884422110b44222,0x888c2d1130d8622,0x1184446110b44622,0xb4462d2330d8646,0x30c4e2316b0c5a23,0x8180e038084ec3,0x20040e0101c1c0c,0x141602118081002,0x20040b028100404,0x4404110e0100408,0x81a0d02008081c,0x8c040211820100d,0x381c020284c2605,0x5c101c0d86c3802,0x4c0405044481a0d,0xdc3802010080402,0x2004080108c3602,0x816050282c0402,0x14261c0284c3605,0x70041304014260b,0x20040d040083802,0x208e1b0e06c3808,0x11c16110882c3c08,0x7822110f078542a,0x44100b040341a08,0x8c5208150204608,0x201008040842208,0x442211058441608,0x2c2208098442213,0x34102a088445408,0x100d08820100d,0x340007040201007,0xd82e00040201000,0x5c4017100d80804,0x180c08000040200,0xd81600020100008,0x3400081b0100004,0x1008068001008,0x100011000200004,0x181000040181000,0xd80800020d80008,0x101000040001000,0x80004000008e,0x106c08030000c08,0x20d008000836,0x400041b0186c0d,0x1006030200001,0x5c0402100040001,0x37640d060340e02,0x100a0d010501a07,0x84017070080a04,0x34101c0d86c380e,0x8100206808100d,0x808020282005b3,0xa2c1c010080402,0x810020400b181b,0x140802020141602,0x70080202010040b,0x2004040e0440411,0x81008068081a0d,0x6c0a04010140805,0x140805068700a0d,0x20041c010700404,0x70361c04020040d,0xc141c08844061b,0x2c380a018203808,0xc1603020700803,0x1c06040183c060c,0xc221c0880c081c,0x34380d018203804,0xc18030600c1003,0xc1803018300611,0x4406110380c060f,0x44182b01830061c,0x703803018701811,0x30561c06044220c,0x70380301870560c,0x4456c40e0443c11,0x3c380307870231e,0x4438030e00c3803,0xa4140f03800221c,0xa41e0f000280007,0x706c11088d81e00,0x201000701e0f,0x442200158180c2b,0xd80800020d81600,0x10000f0e038000b,0x200414800101c,0x800088a40011,0x200c0d000340c08,0x5236000d98800,0xa4001c078001e0f,0x4211148002200,0xd8221c030000c00,0x88000114804001c,0x44400088d80c36,0xac38060e0005201,0x442211008000200,0x4422070601c1807,0xf47a0f038302207,0x440e11038f4180c,0xac5607060ac0e3d,0xf4100c040f4140c,0x1022041e82c180a,0xf4183d078f4163d,0x447a041e8107a07,0xf4102b020f4223d,0x4418081e834180d,0xf4183d1e8301811,0x30563d06044220c,0xf4223d1e83c560c,0x4456c41e8443c11,0xac7a3d1e8f42320,0x447a111e8f41e3d,0xe02050080e00,0x446c0001008000a,0x43d1e8086c11,0x185622000045201,0x2c0011088005606,0x1602020000802,0xa4040f000200404,0x2200080105200,0x81000020002229,0x310000801034000d,0x81c00148080002,0x440029000a40400,0xac0000108445200,0xf47a02158080002,0x880001148040002,0xa40200088d80c36,0xf4043d010880002,0x8000200]) n126_cfg n126_l7 n126_len7 rfl (by decide +kernel)
def n126_d8_16 : List (List Nat) := [[w15,w96,w134,w168,w201,w213,w232],[w96,w134,w168,w201,w211,w213,w232],[w96,w119,w134,w168,w201,w213,w232],[w96,w134,w168,w172,w201,w213,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l8_16 : LevelN true n126_T 8 n126_d8_16 :=
  levelStep_fast (nl := 145) (nx := n126_x7) (hintWords 512 7 [0x81400040080e00,0x81600040200007,0x340008010100004,0x1002078001002,0x100011000200004,0x81000040081000,0x1086c00010080008,0x4a8540086c42,0x180c08040000201,0x400010001102,0x20000801000040e,0x81000000200000,0x86ca8010200400,0xda440000ec00200,0x40008040da0406,0x1002030080002,0x801008100040001,0x2a15005028100805,0x1008040201c0a05,0x200804020101605,0x14080402820160b,0x10160502aa01005,0x100808028100804,0x201008020440804,0x100a050282c0a08,0x140804028100805,0x100a04040140804,0x100a040282c0a04,0x140805020141605,0x100804028200a0b,0x101005020100805,0x1008040202c0a04,0x201008038000804,0x201008000280007,0x746c42078d81e00,0x201000741e0f,0x201000040180c08,0xd80800020d81600,0x340008040380008,0x1000020001008,0x200c08000100011,0x6c00040181000,0x201e00040200036,0x8000001000,0x3c6c08030000c08,0x3b1008003a36,0x400081b0186cee,0x1006030200001,0x3c1008100040001,0x100e04020100804,0x3c3a0b020100804,0x200804020103a0f,0x10080402020160b,0x100804020101604,0x100808078203a08,0x201008020440804,0x100804020100808,0x100804020101604,0x100804040100804,0x2c08040202c0804,0x100804020100804,0x100808020100804,0x100804020101604,0x22240b0582c1004,0x20100804]) n126_cfg n126_l7 n126_len7 rfl (by decide +kernel)
def n126_d8 : List (List Nat) := ((((n126_d8_0 ++ n126_d8_1) ++ (n126_d8_2 ++ n126_d8_3)) ++ ((n126_d8_4 ++ n126_d8_5) ++ (n126_d8_6 ++ n126_d8_7))) ++ (((n126_d8_8 ++ n126_d8_9) ++ (n126_d8_10 ++ n126_d8_11)) ++ ((n126_d8_12 ++ n126_d8_13) ++ (n126_d8_14 ++ (n126_d8_15 ++ n126_d8_16)))))
theorem n126_l8 : LevelN true n126_T 8 n126_d8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n126_l8_0 n126_l8_1) (LevelN_append n126_l8_2 n126_l8_3)) (LevelN_append (LevelN_append n126_l8_4 n126_l8_5) (LevelN_append n126_l8_6 n126_l8_7))) (LevelN_append (LevelN_append (LevelN_append n126_l8_8 n126_l8_9) (LevelN_append n126_l8_10 n126_l8_11)) (LevelN_append (LevelN_append n126_l8_12 n126_l8_13) (LevelN_append n126_l8_14 (LevelN_append n126_l8_15 n126_l8_16)))))
def n126_x8 := toC16 n126_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_len8 : 196 = n126_d8.length := by decide +kernel
def n126_d9_0 : List (List Nat) := [[w78,w96,w134,w168,w201,w213,w232],[w96,w134,w164,w168,w201,w213,w232],[w37,w96,w134,w168,w201,w213,w232],[w59,w96,w134,w168,w201,w213,w232],[w84,w96,w134,w168,w201,w213,w232],[w96,w134,w168,w186,w201,w213,w232],[w21,w96,w134,w168,w201,w213,w232],[w63,w96,w134,w168,w201,w213,w232],[w89,w96,w134,w168,w201,w213,w232],[w96,w134,w168,w201,w208,w213,w232],[w11,w96,w134,w168,w201,w213,w232],[w65,w96,w134,w168,w201,w213,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l9_0 : LevelN true n126_T 9 n126_d9_0 :=
  levelStep_fast (nl := 196) (nx := n126_x8) (hintWords 512 7 [0x1c140a050281407,0x4c181403ca41813,0x3028070c8302807,0x500e21038500f2a,0x1c300c0a01c4407,0x1c2a140605c1814,0x300e0c03828140a,0x1c0e070601c1807,0x30460c038300e07,0x1c183f060fc1820,0x302a071f888183f,0x1c40231008c1840,0x80472c038825620,0x1080e472381c4040,0x11c0e40039088040,0x28140a04054280c,0x50460c0a028140a,0x50180f0603c1823,0x20280c04030520c,0x202a080a8281408,0xa42a08078225a15,0x2010080a8a41015,0x225c130a8541008,0x4c112f118542a15,0x20320f0a822600f,0x541027110545215,0x202a08988882a29,0x541018044c82a15,0x3c1e230a8203018,0x884429118a44423,0xa41e2204140a008,0xa410082803c100f,0x2810140501c1050,0x280e23050280e15,0x64140a0501c260a,0x4d6680a050280f33,0x1e6c220501c1407,0x280e27110280e0a,0x1c2a080501c3008,0x1c140a05028100a,0x300e0c0a01c460c,0x1c0e070381c1807,0x2040080a8200e0c,0x202a07040541015,0x2010080401c2a29,0x8c52071008c4023,0x20a820040880e29,0x150a808038a45207,0x281408038a40e08,0x28140a0a0281415,0x28141305028143f,0x287e0a05028320a,0x88140a05084140a,0x28140a0c028140a,0x28140a050281417,0x301e0c0a030280a,0x50181406050180f,0x30460c11830280c,0x887e0c078326e3f,0x302a0c1f878183f,0x8a700f0788c185a,0x168473a1107a721e,0x5c1e1e078882e5a,0x78b41e1103cb40f,0x542613038502607,0x4c260b1184c1407,0x4c26070c84c2607,0x4f042130384c0f3b,0x1c4e220981c2607,0x5c1613038601613,0x4c28130a01c2807,0x1c28070982c2607,0x340e070381c0e14,0x8c26130982c1607,0x8c0e231188c460b,0x341a0b0388c8e47,0x4c0e130584c160b,0x2c160b0981c1613,0x3416072391c0e0b,0x3016070681c160d,0x50260c11830460c,0x4c1813060500813,0x327c0f9e8301e13,0x801820020442204,0x4fc180c02010260c,0x5002a0c050102a04,0x442341020301e0c,0x101874061080942,0x10080f0204c2814,0x102744020128604,0x3c3204a283c0813,0x840822025180819,0x5e8e37110104204,0x6031493a0600948,0x1080811088102e04,0x4408110203ce80f,0x5428140204c2607,0x48c28041f8501404,0x5028040c8502804,0x50082102050094a,0x1030140a0104404,0x1c46140385c2814,0x4c28040981c2814,0x500f4b0a01c2614,0x500e040381c0814,0xfc08041f84c2807,0xfc08231f88c7e13,0x2351a42020fc2211,0x100804098102623,0x4c0813a6810094c,0x2348404088440804,0x30220408810848d,0x2c2a0c0502e4613,0x2c26130588c1813,0x5381e13058641e13,0x2e9e210984c260b,0x4c16271104c2613,0x302e0b0982c300b,0x4c181305830180c,0x301e0c0784c2813,0x341a0b060801820,0x30460b09830160b,0x8c3c0c11880180f,0x3c160b06834160c,0x4c16130982c260b,0x3c400b0582c1613,0x2c160d0682c1e1e,0x1c28140382c1a0d,0xfc1e0a038541e14,0x3c2807a803c2607,0x1c2807920501e13,0x500e22038500e21,0x1c2e0f0a01c300f,0x3c0e0f0383c0e0f,0x501e1403864280f,0x1c1e070381c0e07,0x3c1c4210080840f,0xfc8e471f81c1c0f,0x3c1c424b2588407,0x1c41511001c400f,0x3c0e204b0808552,0x1c1e0e078380e0e,0x30180c0611c0e96,0x3c194b0a4f41814,0x30320c0a03c3214,0x50182a060503324,0x32ab54060501953,0x641e0cab8641956,0x28181506560180c,0x568540caca9c2a0c,0x3c320c500302e0c,0x30320c09864320f,0xaab82a53d6c3213,0x3c2ea05005ebaa7,0x641e2a078a82814,0x8418221503d400f,0x5c321911030422a,0x60301950060195e,0x1c54a01505c320c,0x5428140a01c2814,0x5807e140a0280f5f,0x802807b08802607,0x1c28070c8501e13,0x500e1403d884214,0x1c30140a01c4e22,0x3c0e0f0385c2814,0x1c1e1403cf81e07,0x1c3214078501e14,0x1c1e140381c0e07,0x648420101082e0f,0xa8543f038641e0f,0x6484cf679080e3f,0xaac62a038801e0f,0x1c40cf1010ac807,0x3d9e0f0c81c540f,0x64320c1501c5407,0x302a0c0a830140c,0x5181967b304c1965,0x8818140a03c2768,0x30441e10830421e,0x5c2e1806061ae17,0x50181406030180c,0x501e19060501e0c,0x30280c0a0302819,0x38196a065a41814,0x5b43e0cb603c196b,0x35c1817065b83c0c,0x783e0e0783c1c0c,0x35dae17b807c3d6f,0x3c1c0f0703c1c17,0x3cd70f05c1e0e]) n126_cfg n126_l8 n126_len8 rfl (by decide +kernel)
def n126_d9_1 : List (List Nat) := [[w96,w134,w168,w201,w213,w224,w232],[w4,w96,w134,w168,w201,w213,w232],[w95,w96,w134,w168,w201,w213,w232],[w72,w96,w134,w168,w201,w213,w232],[w96,w107,w134,w168,w201,w213,w232],[w96,w134,w168,w192,w201,w213,w232],[w25,w96,w134,w168,w201,w213,w232],[w43,w96,w134,w168,w201,w213,w232],[w96,w118,w134,w168,w201,w213,w232],[w96,w134,w168,w201,w210,w213,w232],[w14,w96,w134,w168,w201,w213,w232],[w44,w96,w134,w168,w201,w213,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l9_1 : LevelN true n126_T 9 n126_d9_1 :=
  levelStep_fast (nl := 196) (nx := n126_x8) (hintWords 512 7 [0x1c22070601c1807,0x500e0c038300e0c,0x880e22038500e22,0x45882b038300e22,0x1c180f065c41811,0x5c80e07108442227,0xac2a07050442a11,0x441e11620adc40c,0x1d8807088842207,0x3100e13088842213,0x444e0708b88222b,0x8423730381c4211,0x3881e2b0c81c4211,0x38822070a0500e2b,0x60222103845c407,0x502807108443007,0xa414070a8a42807,0x500ec40884c0e3f,0x1c322a0a01c2611,0x1c421403dd05414,0x845614038605614,0x1c22070a01c5207,0x500e14038a80e20,0x500e220a01c2807,0xfc521108b105607,0x44223f038a45429,0x31056e5148ac0e21,0x444211038445411,0x1c22e5088ad8807,0xadca2a1581c2211,0x5028070881c2207,0x2014070a8202807,0x500f750584c0e3f,0x1c32140a01c260b,0x500e1403dd82814,0x8828070a01eee21,0x1c10070c0501027,0x500e0b038800e14,0x1c0e070a0500f53,0x2028070c0502807,0x207e08100201614,0xfc56081f81c103f,0x2030080405c1007,0x5e056071002c400b,0x2c16170409c0e0b,0x200e2b1581c1018,0xac0e080c0603017,0x2810180c0301007,0x22f2080a8202a08,0x4c1617045e81613,0x3c32080c83c2e08,0x84102115888117b,0x2018140a020442b,0x3c16140602c1808,0xac280c0b83ea80c,0x50300c0a020182b,0x5f4117c0402c3014,0xac1027138201e08,0x2c100804020117e,0x2f002b05dfc160f,0x9c100b058204e27,0x20300f0403c562b,0x4c260b040ac5608,0x60c261409e082781,0x2c46150a88c140b,0x554840b1f84c2613,0x2c44c46208ad242,0x2c46130982c1a0d,0x2c32130982c2613,0x4c261305e102613,0x8826130982f0a21,0x4c16180584c1627,0x4c26130a84c2e0b,0x882a230a88c260b,0x5446220ae198823,0x4c160b068341623,0x4c16130982c260b,0x61c160b0584c1613,0x341a0b113118822,0x20180b06834160b,0x3018040204c1808,0xfc180a020540814,0x442204060801820,0x542608100301004,0x4c1013040540813,0x5408080a8202a13,0x201008020542208,0x4c08130a88c0808,0x880804118100804,0x1310150204c0808,0x540815020642a15,0x882a040a8104e22,0x600815040540989,0x4422040a8103008,0x4408087a3d01004,0x1046200a0101004,0x10261309850400a,0x103223c50102a15,0x9c44230208c4619,0x131621118104204,0x6008185705c0822,0x4c46200a8804637,0x55840131f8100823,0x80081108812d420,0x54081309df040ae,0x5446151184c2a13,0x540823088444604,0x102604098555cae,0x4c46040208c0804,0x44098c0204c0823,0x131cae576340811,0xfc180a040440811,0x5426080a0302608,0x6426130404c260b,0xa42608c784c2608,0x4c5213046404413,0x602608098204e22,0x6442a130404c1018,0x4c180b06020100c,0x30440c21030840b,0x2c100d068201829,0x5426150984c1013,0x6484415148202a08,0x201015040545208,0x2c260b0982c1008,0x2c10130982c2629,0x20442914888100b,0x201a0d040201a0d,0x38283fca64c280e,0x4dc7e15968547e0a,0x55c320e118fe8023,0x887f71115ac1c19,0x643219be9b4da3f,0x8f140ecb654260e,0x65c440e0a8541c13,0x5c1c22110841c21,0x8c2f980c038306d,0x6432150a8544615,0x882b99110541c19,0x382a6d368542b9a,0x8f399b110383219,0x3b3c6d3688f3a22,0x641c6d070881c19,0x20100c771b4da22,0x301e0c11830460c,0x202a080a030180f,0x30520c110fc180a,0x541015043fc1808,0x202a0f0c8542a08,0x202a290a8541015,0x201008040202a29,0x2026150c83c1e19,0xa444230a84c1015,0x3fdfe08110885223,0xa41e2a0a8641e08,0x5452087f83c100f,0x882a290a8204e22,0x60101504054119f,0x3fc52080a8203008,0x281fa0078501e08,0x4c1f250c864280f,0x3c26190c83f4219,0x3c422a1103c2a15,0x620419078885421,0x541e3f0b864300f,0x3c1e0f1f83c460f,0xa81e22b603c1e19,0x54460f8103c7e0f,0x542a0f0c8642a23,0x68c542ad10883215,0x3c3215814082a15,0x8855a415088320f,0x3c55a68140847a5,0x881f02078641e2a,0xfc180a040aa042a,0x542a080a0302a08,0x542a08118542608,0xa42a08928541c13,0x5452150469c4415,0x2030080a8204e22,0x202a08060541018,0x3818230608c7e0c,0x30520c11030320c,0x541015044141808,0x542a15040541c08,0x202a29040545219,0x64320e040201008,0x884429118a4440e,0xa4520e044160a08,0xa41008074141022,0x1105]) n126_cfg n126_l8 n126_len8 rfl (by decide +kernel)
def n126_d9_2 : List (List Nat) := [[w96,w127,w134,w168,w201,w232],[w96,w134,w168,w201,w213,w227,w232],[w5,w96,w134,w168,w201,w213,w232],[w5,w96,w134,w168,w201,w232],[w96,w133,w134,w168,w201,w213,w232],[w48,w96,w134,w168,w201,w213,w232],[w96,w134,w165,w168,w201,w213,w232],[w96,w134,w168,w201,w212,w213,w232],[w16,w96,w134,w168,w201,w213,w232],[w31,w96,w134,w168,w201,w213,w232],[w96,w134,w168,w201,w213,w230,w232],[w96,w134,w168,w201,w230,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l9_2 : LevelN true n126_T 9 n126_d9_2 :=
  levelStep_fast (nl := 196) (nx := n126_x8) (hintWords 512 7 [0x542a3f110fc4e22,0x5647e231fd04463f,0x884e10080feda3f,0x9c45a81388a4c27,0x4044271109c4423,0x544615c308c4e10,0x402a15d10573392,0x8f5423d488c2a10,0x9c20101389c2010,0x44224706020100c,0x443c0c150308e0c,0x202a080a0301811,0x22120c040fc180a,0xa81015040441015,0x202a11110545208,0x2010080a8541015,0x442211150444608,0x202611110442221,0x4410230884c1015,0xa85411088a81109,0x6454150405411ab,0x544411044245408,0x541008158441126,0x442a080c0203008,0x503c0a088883c14,0x882213088884429,0xa84211098444211,0x542222150842222,0x602218158842215,0x11c3c2914888442b,0x78542a238782211,0x78421110844441e,0x44442b090785622,0xa4522a148885211,0x5452150889c4422,0x44462b090a45622,0x44421111044222a,0x442411158882221,0xa8421110844442a,0x88562b090a85622,0x844211090ac2411,0x844e27110884222,0x884222c58875822,0xfc4412090844421,0x8c7f42118fc2a15,0x48243fb70feb43f,0x57341511854477e,0x8c2a12090542ba3,0x6bc241211eb847ad,0x542808d884825b0,0x202a0a040502a15,0x10816422102c2a08,0x88562b1105c8417,0x2010180c0602e08,0x202a0b098203018,0x542a170404c1617,0xac44080a8543208,0x541015158841015,0x202a080a8201618,0x5456080a8541015,0x2030080c0601008,0xac17b305ec81615,0x6016081388817b4,0x88562b1105c100b,0xac5608040603008,0x541017060281008,0x4c10180c020280c,0x20260b0a820460b,0x6d42a15040642a15,0x236c220a8ac2a08,0x541027110545615,0x30160c040201818,0x881842061081623,0x20300c04030562b,0x54101504054100b,0x202a2b040545208,0x6030080c0202a08,0x8c560b1182c460b,0x20160b04088440b,0x603008110ac5622,0x8c4608158ac1008,0x4f6e130982c4623,0x4c17b90985027b8,0x64320e0584c260b,0x3416c462311880e,0x4c2a130982c160d,0x2c26130584c1623,0x8c462307064320e,0x2c1a0d0588c4623,0x2e4e130984c260b,0x4c17ba1084c2613,0x2c260b138882613,0x4c26170584c1618,0x4c16130984c1619,0x2c160b0984c1613,0x341619070641c0b,0x80160d0682c160d,0x3c08040983c400f,0x10280f0783c1e0f,0x4409bb078500819,0x4c1e20078800811,0x641e0f0c84c0804,0x6432040a8137819,0x135a1108ea40815,0x64261311c4221b2,0x664e040c810260f,0x4f7c04026f40804,0x102613078102604,0x3e200f0c8102211,0x104204108104404,0x6220180205c6e22,0x2c2204088103204,0x501e1305efc1e13,0x4c260b0a84c260b,0x64260f0984c1623,0x2f8021098a8260b,0x4c16271104c5413,0x2c260b0c060260b,0x3c460f11f042e13,0x3c1e0f0584c1e0b,0x34160f1503d880f,0x6416130982c160d,0xa85423118641e0f,0x2c160d0682c4623,0x2c32130984c1e13,0x2c16130982c262a,0x2c1e2a078a8160b,0x2c1a0d0582c1a0d,0x828c04e10802804,0x54081511e280814,0x4c26190c81389c3,0x840821020880813,0x1031120b8104404,0x4e040231005c6e18,0x803220098100813,0x448400408844080e,0x3826040204efe20,0x4423aa020383219,0x4c4712896cc09ae,0x103213098640813,0x1027c6020138a04,0x380811088100813,0x440811020641d12,0x1008130f0a45220,0x9c081e150a84013,0x804e04108444211,0x71c4014020840814,0x100813158803c2b,0x9c0829150a73629,0xa44604108444211,0x8408150272443c8,0x1e4522be50842a29,0x4c080415010262b,0x9c44c40204c0822,0x102604158884404,0x104211108444e04,0x8408210272c5427,0x105679150ac322a,0x10f211108102613,0x600821158842279,0x8c472b10810302b,0x572a213a650c2739,0x5e39a2110f32df63,0x4c462309e00f279,0x7439fce11e90479c,0x6d3a423c588443d1,0x71427bd0988cf279,0x74c26790989c4ec4,0x1e4f3d6ea88443d4,0x213c9e443d7]) n126_cfg n126_l8 n126_len8 rfl (by decide +kernel)
def n126_d9_3 : List (List Nat) := [[w7,w96,w134,w168,w201,w213,w232],[w34,w96,w134,w168,w201,w232],[w96,w134,w167,w168,w201,w213,w232],[w35,w96,w134,w168,w201,w213,w232],[w96,w134,w168,w201,w213,w231,w232],[w9,w96,w134,w168,w201,w213,w232],[w96,w134,w168,w200,w201,w213,w232],[w19,w96,w134,w168,w201,w213,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l9_3 : LevelN true n126_T 9 n126_d9_3 :=
  levelStep_fast (nl := 196) (nx := n126_x8) (hintWords 512 7 [0x102611ec0102611,0x4c22150204c2214,0x4c2213098104604,0x13b204098443204,0x60081308ca04213,0xa45220108102611,0xa8400b02010161e,0x2c0811088103c2a,0x2c08040582c1a0d,0x444604148a85223,0x2c1a0d058104211,0x1026040202c080b,0x2c080b1104c0813,0x341604088440804,0x88220408810160d,0x8844271131044c4,0x310452813b13b422,0x4b1887b3d8898822,0x4e9b4409ce84422,0x1ecf627b8592bb52,0x8b3a13118882627,0x4c447b3d89c45a5,0x9c267b09f1827be,0x201023139ecf627,0x5026170984c1023,0x10816130982c2608,0xdc562b1b85c8417,0x201018068342e08,0x4c1023040541013,0x8c102309820260b,0xac10231b8204608,0x2c1008040201023,0x203213098202613,0x4c56130476c2613,0x88262b09823b821,0x2c260b0c04c1027,0x4c260b098ac1613,0x4c101305860260b,0x341a081b8ac5637,0x500808068341008,0x10280d0b8102e0d,0x7741015020541017,0x641a17020603004,0x104404ef0343204,0x4c1022020840821,0x101617040204013,0x102e200b8801604,0x201a0d040102211,0x678118c020130e0b,0x441027020234c08,0x6010080b82009af,0x100804058101608,0x1026081381009d3,0x4422040c04c1618,0x20300d0685c1004,0xa41e47040102204,0x3c1e0f088448e0f,0x3c1e11088781e0f,0x77c1e14088842214,0x4422c415c7c1e2b,0x9c52290783c3229,0x47c029148842211,0xa45615148842215,0x44220f08864571f,0x4c22c4088444211,0xad8811098444211,0x444419150463e11,0xac4422078881e21,0xac4221088ae3e0f,0x602221158445611,0x78281110844302b,0x8422140f08423e1,0x47c4290a8442a29,0x4c222108b102213,0x44422108888442a,0x845618088605621,0x4422470f0a45247,0x443c0e150a81c1e,0x4843c2b138782221,0xa41c2908845882b,0x842211138a4522a,0x441c2b908a45629,0x44222108844222a,0x8854119084456c4,0xa856220c8a84211,0x108222b088ac560e,0x2c84420585c1008,0x2028420b9082808,0xac840e0c8641c17,0x6030180b8202e2b,0x5c1008c68201608,0x382a08f18202a08,0xac1027138203208,0x2010080402011b0,0x5c101305f901613,0x758560b0702c320b,0x2c300b0409c4e0b,0x8810180c0382e08,0x20442b10820422b,0x60322b158383019,0x2032080c0383018,0x5c1e1404020562b,0x2032080a03c3208,0x4c11e5040541015,0x3c260b0c823cc0b,0x20422b110203018,0x1083019040885621,0x2c840f0583c1008,0xac56420783c1e0f,0x2016080c03c100f,0x9c100f04064118e,0x201008d88ac1027,0x2c320b0782c1008,0x2c10271382fae2b,0x201e2b158a8100b,0x2030180c0601e19,0x20562b]) n126_cfg n126_l8 n126_len8 rfl (by decide +kernel)
def n126_d9 : List (List Nat) := ((n126_d9_0 ++ n126_d9_1) ++ (n126_d9_2 ++ n126_d9_3))
theorem n126_l9 : LevelN true n126_T 9 n126_d9 := (LevelN_append (LevelN_append n126_l9_0 n126_l9_1) (LevelN_append n126_l9_2 n126_l9_3))
def n126_x9 := toC16 n126_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_len9 : 44 = n126_d9.length := by decide +kernel
def n126_d10_0 : List (List Nat) := [[w96,w134,w168,w201,w213,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_l10_0 : LevelN true n126_T 10 n126_d10_0 :=
  levelStep_fast (nl := 44) (nx := n126_x9) (hintWords 512 7 [0x4a65127934964923,0x4bc4f2e96cb2572a,0x4ce64180c4c44f30,0x4ea73389bcda6b34,0x4fc4f3e9ecf27627,0x5128742a0d003018,0x5269027a3d1a8a27,0x9e994b13d283018,0x603027a7060314d,39]) n126_cfg n126_l9 n126_len9 rfl (by decide +kernel)
def n126_d10 : List (List Nat) := n126_d10_0
theorem n126_l10 : LevelN true n126_T 10 n126_d10 := n126_l10_0
def n126_x10 := toC16 n126_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_len10 : 1 = n126_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n126_L : LowN true n126_R n126_T 11 :=
  lowSearch n126_B n126_l10 (by decide +kernel)


def raw : Nat := 14851686430879580181
def wit : Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [11, 3]⟩, ⟨.not, [12]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [16, 10]⟩, ⟨.or, [17, 15]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n126_T) (V := 13) (p0 := 0) (p1 := 1) (p2 := 27) (p3 := 31)
    (by decide +kernel) (by decide +kernel) n126_B n126_L h hlt

end PEqualNP.Outside.V_meta_127772__k13

theorem PEqualNP.Outside.V_meta_127772__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14851686430879580181 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14851686430879580181 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127772__k13.upper, PEqualNP.Outside.V_meta_127772__k13.lower⟩
