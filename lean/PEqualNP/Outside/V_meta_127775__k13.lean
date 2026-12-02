import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127775__k13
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

def w1 : Nat := 0xf0f0f0f0

def w2 : Nat := 0xff00ff00

def w3 : Nat := 0xffff0000

def w4 : Nat := 0xcccc0000cccc

def w5 : Nat := 0xcccccccccccc

def w6 : Nat := 0xf0f00000f0f0

def w7 : Nat := 0xfcfc0000cccc

def w8 : Nat := 0xff000000ff00

def w9 : Nat := 0xffff00000000

def w10 : Nat := 0xffff0000aaaa

def w11 : Nat := 0xffff0000cccc

def w12 : Nat := 0x30003000300030

def w13 : Nat := 0x33000000330000

def w14 : Nat := 0x33003300000000

def w15 : Nat := 0x55000000550000

def w16 : Nat := 0xaa00aa00aa00aa

def w17 : Nat := 0xcc000000cc0000

def w18 : Nat := 0xcc00cc00000000

def w19 : Nat := 0xcc00cc00cc00cc

def w20 : Nat := 0xcc00cccccccccc

def w21 : Nat := 0xcccccc00cccccc

def w22 : Nat := 0xdc00dc00dc00dc

def w23 : Nat := 0xdd00dd00cc00cc

def w24 : Nat := 0xee00aa00ee00aa

def w25 : Nat := 0xee00ee00ee00ee

def w26 : Nat := 0xf000f000f000f0

def w27 : Nat := 0xf000f0f0f0f0f0

def w28 : Nat := 0xf0f0f000f0f0f0

def w29 : Nat := 0xfa00fa00fa00fa

def w30 : Nat := 0xfc00fc00cc00cc

def w31 : Nat := 0xfc00fc00fc00fc

def w32 : Nat := 0xff000000ff0000

def w33 : Nat := 0xff0000ffff0000

def w34 : Nat := 0xff00ff00000000

def w35 : Nat := 0x202020222222222

def w36 : Nat := 0x300030003000300

def w37 : Nat := 0xa0a0a0a0a0a0a0a

def w38 : Nat := 0xc0c0c0c0c0c0c0c

def w39 : Nat := 0xc0c0c0ccccccccc

def w40 : Nat := 0xccc0ccc0ccc0ccc

def w41 : Nat := 0xe0e0e0e0e0e0e0e

def w42 : Nat := 0xf000f000f000f00

def w43 : Nat := 0xf0a0f0a0f0a0f0a

def w44 : Nat := 0xf0c0f0c0f0c0f0c

def w45 : Nat := 0xf0c0f0cffccffcc

def w46 : Nat := 0xfff00000fff0000

def w47 : Nat := 0x1111111144444444

def w48 : Nat := 0x2222222222222222

def w49 : Nat := 0x22222222aaaaaaaa

def w50 : Nat := 0x2a2a2a2a2a2a2a2a

def w51 : Nat := 0x3030303030303030

def w52 : Nat := 0x3030f0f03030f0f0

def w53 : Nat := 0x30f030f030f030f0

def w54 : Nat := 0x3232323232323232

def w55 : Nat := 0x3300330033003300

def w56 : Nat := 0x3300ff003300ff00

def w57 : Nat := 0x3322332233223322

def w58 : Nat := 0x3330333033003300

def w59 : Nat := 0x3330333033303330

def w60 : Nat := 0x3333000033330000

def w61 : Nat := 0x3333333300000000

def w62 : Nat := 0x3333333322222222

def w63 : Nat := 0x3333333333003300

def w64 : Nat := 0x3333333333330000

def w65 : Nat := 0x33333333cccccccc

def w66 : Nat := 0x3333cccc3333cccc

def w67 : Nat := 0x33ff000033ff0000

def w68 : Nat := 0x3f003f003f003f00

def w69 : Nat := 0x3f3f00003f3f0000

def w70 : Nat := 0x3f3f3f3f00000000

def w71 : Nat := 0x4444444444444444

def w72 : Nat := 0x4c4c4c4c4c4c4c4c

def w73 : Nat := 0x5050505050505050

def w74 : Nat := 0x5500550055005500

def w75 : Nat := 0x5544554455445544

def w76 : Nat := 0x5555000055550000

def w77 : Nat := 0x5555555500000000

def w78 : Nat := 0x5555555544444444

def w79 : Nat := 0x8888888888888888

def w80 : Nat := 0x88888888cccccccc

def w81 : Nat := 0x8888cccc8888cccc

def w82 : Nat := 0x88cc888888cc8888

def w83 : Nat := 0x88cc88cc88cc88cc

def w84 : Nat := 0x8c8c8c8c8c8c8c8c

def w85 : Nat := 0xa0a0a0a0a0a0a0a0

def w86 : Nat := 0xa0a0f0f0a0a0f0f0

def w87 : Nat := 0xa0f0a0f0a0f0a0f0

def w88 : Nat := 0xa2a2a2a2a2a2a2a2

def w89 : Nat := 0xa8a8a8a888888888

def w90 : Nat := 0xa8a8a8a8a8a8a8a8

def w91 : Nat := 0xaa00aa00aa00aa00

def w92 : Nat := 0xaa88aa88ffccffcc

def w93 : Nat := 0xaaaaaaaaaaaaaaaa

def w94 : Nat := 0xaabbaabb00000000

def w95 : Nat := 0xaaff0000aaff0000

def w96 : Nat := 0xaaffaaaaaaffaaaa

def w97 : Nat := 0xafafafaf00000000

def w98 : Nat := 0xb0b0b0b0b0b0b0b0

def w99 : Nat := 0xbbbb0000bbbb0000

def w100 : Nat := 0xbbbbbbbb00000000

def w101 : Nat := 0xc0c0c0c0c0c0c0c0

def w102 : Nat := 0xc0f0c0f0c0f0c0f0

def w103 : Nat := 0xcc00cc00cc00cc00

def w104 : Nat := 0xcc00cccccc00cccc

def w105 : Nat := 0xcc88cc88cc88cc88

def w106 : Nat := 0xccc0ccc0cc00cc00

def w107 : Nat := 0xccc0ccc0ccc0ccc0

def w108 : Nat := 0xcccc0000cccc0000

def w109 : Nat := 0xcccc00cccccc00cc

def w110 : Nat := 0xcccc0c0ccccc0c0c

def w111 : Nat := 0xcccccccc00000000

def w112 : Nat := 0xcccccccc0000cccc

def w113 : Nat := 0xcccccccc00cc00cc

def w114 : Nat := 0xcccccccc0c0c0c0c

def w115 : Nat := 0xcccccccc88888888

def w116 : Nat := 0xcccccccccc00cc00

def w117 : Nat := 0xcccccccccccc0000

def w118 : Nat := 0xcccccccccccccccc

def w119 : Nat := 0xccccccccfcfcfcfc

def w120 : Nat := 0xccccccccffccffcc

def w121 : Nat := 0xccccccccffffcccc

def w122 : Nat := 0xccccfcfcccccfcfc

def w123 : Nat := 0xccccffccccccffcc

def w124 : Nat := 0xccfcccfcccfcccfc

def w125 : Nat := 0xccff0000ccff0000

def w126 : Nat := 0xcf00cf00cf00cf00

def w127 : Nat := 0xcfcccfcccfcccfcc

def w128 : Nat := 0xcfcfcfcf00000000

def w129 : Nat := 0xdcdcdcdcdcdcdcdc

def w130 : Nat := 0xddccddccddccddcc

def w131 : Nat := 0xddd0ddd0ccc0ccc0

def w132 : Nat := 0xddddccccddddcccc

def w133 : Nat := 0xddddddddcccccccc

def w134 : Nat := 0xe0e0e0e0e0e0e0e0

def w135 : Nat := 0xeaeaeaeaeaeaeaea

def w136 : Nat := 0xecececececececec

def w137 : Nat := 0xeeeeaaaaeeeeaaaa

def w138 : Nat := 0xeeeeeeee00000000

def w139 : Nat := 0xeeeeeeeeaaaaaaaa

def w140 : Nat := 0xeeeeeeeeeeeeeeee

def w141 : Nat := 0xf000f000f000f000

def w142 : Nat := 0xf0a0f0a0f0a0f0a0

def w143 : Nat := 0xf0c0f0c0f0c0f0c0

def w144 : Nat := 0xf0f00000f0f00000

def w145 : Nat := 0xf0f000f0f0f000f0

def w146 : Nat := 0xf0f0f0f000000000

def w147 : Nat := 0xf0f0f0f00000f0f0

def w148 : Nat := 0xf0f0f0f000f000f0

def w149 : Nat := 0xf0f0f0f0a0a0a0a0

def w150 : Nat := 0xf0f0f0f0c0c0c0c0

def w151 : Nat := 0xf0f0f0f0f0f0f0f0

def w152 : Nat := 0xf0fcf0fc00cc00cc

def w153 : Nat := 0xf2f2f2f2f2f2f2f2

def w154 : Nat := 0xf5f0f5f0f5f0f5f0

def w155 : Nat := 0xf8f8f8f8f8f8f8f8

def w156 : Nat := 0xfa00fa00fa00fa00

def w157 : Nat := 0xfaeafaeafaeafaea

def w158 : Nat := 0xfafafafafafafafa

def w159 : Nat := 0xfc00fc00fc00fc00

def w160 : Nat := 0xfcccfcccfcccfccc

def w161 : Nat := 0xfcf0fcf0fcf0fcf0

def w162 : Nat := 0xfcfcfc00cccccc00

def w163 : Nat := 0xfcfcfcfccccccccc

def w164 : Nat := 0xfcfcfcfcfcfcfcfc

def w165 : Nat := 0xfeaafeaafeaafeaa

def w166 : Nat := 0xff000000ff000000

def w167 : Nat := 0xff00ff0000000000

def w168 : Nat := 0xff00ff00ff00ff00

def w169 : Nat := 0xff00fffcff00ffcc

def w170 : Nat := 0xff0cff0cffccffcc

def w171 : Nat := 0xff22ff22ff22ff22

def w172 : Nat := 0xff30ff30ff30ff30

def w173 : Nat := 0xff330000ff330000

def w174 : Nat := 0xff33ff3300000000

def w175 : Nat := 0xff33ff33ff00ff00

def w176 : Nat := 0xff44ff44ff44ff44

def w177 : Nat := 0xff50ff50ff50ff50

def w178 : Nat := 0xff55ff55ff00ff00

def w179 : Nat := 0xff88ff88ffccffcc

def w180 : Nat := 0xff8cff8cff8cff8c

def w181 : Nat := 0xffaaffaaffaaffaa

def w182 : Nat := 0xffc0ffc0ffc0ffc0

def w183 : Nat := 0xffccccccffcccccc

def w184 : Nat := 0xffccff00ffccff00

def w185 : Nat := 0xffccffcc00000000

def w186 : Nat := 0xffccffcccccccccc

def w187 : Nat := 0xffccffccff00ff00

def w188 : Nat := 0xffccffccffccffcc

def w189 : Nat := 0xffcfffcf00000000

def w190 : Nat := 0xffeeffee00000000

def w191 : Nat := 0xffeeffeeffeeffee

def w192 : Nat := 0xfff0fff0ff00ff00

def w193 : Nat := 0xfff0fff0fff0fff0

def w194 : Nat := 0xfffcfffcffccffcc

def w195 : Nat := 0xfffcfffcfffcfffc

def w196 : Nat := 0xffff000000000000

def w197 : Nat := 0xffff000000ff0000

def w198 : Nat := 0xffff00000f0f0000

def w199 : Nat := 0xffff0000aaaa0000

def w200 : Nat := 0xffff0000cccc0000

def w201 : Nat := 0xffff0000ffff0000

def w202 : Nat := 0xffff0000fffff0f0

def w203 : Nat := 0xffff0000ffffff00

def w204 : Nat := 0xffff0f0f00000000

def w205 : Nat := 0xffff3300ffff3300

def w206 : Nat := 0xffff333300000000

def w207 : Nat := 0xffff5500ffff5500

def w208 : Nat := 0xffffaaaaffffaaaa

def w209 : Nat := 0xffffc0c0ffffc0c0

def w210 : Nat := 0xffffcc00ffffcc00

def w211 : Nat := 0xffffcccc00000000

def w212 : Nat := 0xffffcccccccccccc

def w213 : Nat := 0xffffccccffffcccc

def w214 : Nat := 0xfffff000fffff000

def w215 : Nat := 0xffffff00ffff0000

def w216 : Nat := 0xffffff00ffffff00

def w217 : Nat := 0xffffffc0ffffffc0

def w218 : Nat := 0xffffffff00000000

def w219 : Nat := 0xffffffffaaaaaaaa

def w220 : Nat := 0xffffffffcccccccc

def w221 : Nat := 0xffffffffff00ff00

def w222 : Nat := 0xffffffffffff0000

def n3_T : Nat := 0x1a1a1a1a1a1a1a1a
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := []
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by simp [n3_Z]
def n3_C : List (Nat × List (Nat × Nat × Nat)) := []
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t :=
  mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [2,8,16]
def n3_QM : List Nat := [1,4,32,64,0x80]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 0 0 31 3 5 32 0x421 0x7fff n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_d1_0 : List (List Nat) := [[w93,w98],[w135,w151]]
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
def n3_d2_0 : List (List Nat) := [[w93,w140,w151],[w71,w93,w151],[w93,w101,w151],[w51,w93,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l2_0 : LevelN true n3_T 2 n3_d2_0 :=
  levelStep_fast (nl := 2) (nx := n3_x1) (hintWords 2 64 [2]) n3_cfg n3_l1 n3_len1 rfl (by decide +kernel)
def n3_d2 : List (List Nat) := n3_d2_0
theorem n3_l2 : LevelN true n3_T 2 n3_d2 := n3_l2_0
def n3_x2 := toC16 n3_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len2 : 4 = n3_d2.length := by decide +kernel
def n3_d3_0 : List (List Nat) := [[w93,w118,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3_0 : LevelN true n3_T 3 n3_d3_0 :=
  levelStep_fast (nl := 4) (nx := n3_x2) (hintWords 4 32 [0xe4]) n3_cfg n3_l2 n3_len2 rfl (by decide +kernel)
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

def n6_T : Nat := 0x2c2c2c2c2c2c2c2c
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [4,8,32]
def n6_QM : List Nat := [1,2,16,64,0x80]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 31 3 5 32 0x421 0x7fff n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_d1_0 : List (List Nat) := [[w118,w134],[w129,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l1_0 : LevelN true n6_T 1 n6_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n6_cfg (LevelN_nil true n6_T 0) rfl rfl (by decide +kernel)
def n6_d1 : List (List Nat) := n6_d1_0
theorem n6_l1 : LevelN true n6_T 1 n6_d1 := n6_l1_0
def n6_x1 := toC16 n6_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len1 : 2 = n6_d1.length := by decide +kernel
def n6_d2_0 : List (List Nat) := [[w118,w140,w151],[w48,w118,w151],[w85,w118,w151],[w73,w118,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l2_0 : LevelN true n6_T 2 n6_d2_0 :=
  levelStep_fast (nl := 2) (nx := n6_x1) (hintWords 2 64 [2]) n6_cfg n6_l1 n6_len1 rfl (by decide +kernel)
def n6_d2 : List (List Nat) := n6_d2_0
theorem n6_l2 : LevelN true n6_T 2 n6_d2 := n6_l2_0
def n6_x2 := toC16 n6_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len2 : 4 = n6_d2.length := by decide +kernel
def n6_d3_0 : List (List Nat) := [[w93,w118,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3_0 : LevelN true n6_T 3 n6_d3_0 :=
  levelStep_fast (nl := 4) (nx := n6_x2) (hintWords 4 32 [0xe4]) n6_cfg n6_l2 n6_len2 rfl (by decide +kernel)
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

def n8_T : Nat := 0x2cc02cc02cc02cc
def n8_R : List Nat := [0,1,2,3]
def n8_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s0 : SliceProp true n8_R n8_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n8_B n3_B n3_L (by decide +kernel)
def n8_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by
  simp only [n8_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n8_s0
def n8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[],[2,3,6,7,9],[0,1,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [4,8,64,0x80,0x200]
def n8_QM : List Nat := [1,2,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_d4_0 : List (List Nat) := [[w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l4_0 : LevelN true n8_T 4 n8_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n8_cfg (LevelN_nil true n8_T 3) rfl rfl (by decide +kernel)
def n8_d4 : List (List Nat) := n8_d4_0
theorem n8_l4 : LevelN true n8_T 4 n8_d4 := n8_l4_0
def n8_x4 := toC16 n8_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len4 : 1 = n8_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 5 :=
  lowSearch n8_B n8_l4 (by decide +kernel)

def n13_T : Nat := 0x2e2e2e2e2e2e2e2e
def n13_R : List Nat := [0,1,2]
def n13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := []
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by simp [n13_Z]
def n13_C : List (Nat × List (Nat × Nat × Nat)) := []
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [2,4,8,32]
def n13_QM : List Nat := [1,16,64,0x80]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 0 0 15 4 4 16 0x1111 0xffff n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_d2_0 : List (List Nat) := [[w93,w118,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l2_0 : LevelN true n13_T 2 n13_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n13_cfg (LevelN_nil true n13_T 1) rfl rfl (by decide +kernel)
def n13_d2 : List (List Nat) := n13_d2_0
theorem n13_l2 : LevelN true n13_T 2 n13_d2 := n13_l2_0
def n13_x2 := toC16 n13_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len2 : 1 = n13_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 3 :=
  lowSearch n13_B n13_l2 (by decide +kernel)

def n15_T : Nat := 0x2ee02ee02ee02ee
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := []
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by simp [n15_Z]
def n15_C : List (Nat × List (Nat × Nat × Nat)) := []
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [2,4,8,32,64,0x80,0x200]
def n15_QM : List Nat := [1,16,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_d3_0 : List (List Nat) := [[w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3_0 : LevelN true n15_T 3 n15_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n15_cfg (LevelN_nil true n15_T 2) rfl rfl (by decide +kernel)
def n15_d3 : List (List Nat) := n15_d3_0
theorem n15_l3 : LevelN true n15_T 3 n15_d3 := n15_l3_0
def n15_x3 := toC16 n15_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len3 : 1 = n15_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 4 :=
  lowSearch n15_B n15_l3 (by decide +kernel)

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
def n16_d1_0 : List (List Nat) := [[w140,w151]]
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
def n16_d2_0 : List (List Nat) := [[w93,w140,w151],[w140,w151],[w48,w118,w151]]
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
def n16_d3_0 : List (List Nat) := [[w93,w118,w151]]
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

def n17_T : Nat := 0x1ee01ee01ee01ee
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s0 : SliceProp true n17_R n17_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n17_B n3_B n3_L (by decide +kernel)
def n17_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n17_s0
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[],[1,2,3,5,6,7,8],[0,4,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,4,8,32,64,0x80,0x100]
def n17_QM : List Nat := [1,16,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_d4_0 : List (List Nat) := [[w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l4_0 : LevelN true n17_T 4 n17_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x11a200000]) n17_cfg (LevelN_nil true n17_T 3) rfl rfl (by decide +kernel)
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

def n18_T : Nat := 0x6a6a6a6a6a6a6a6a
def n18_R : List Nat := [0,1,2]
def n18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
def n18_Z : List SliceD := []
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by simp [n18_Z]
def n18_C : List (Nat × List (Nat × Nat × Nat)) := []
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [2,8,32,64]
def n18_QM : List Nat := [1,4,16,0x80]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 0 0 15 4 4 16 0x1111 0xffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_d1_0 : List (List Nat) := [[w93,w101]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l1_0 : LevelN true n18_T 1 n18_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n18_cfg (LevelN_nil true n18_T 0) rfl rfl (by decide +kernel)
def n18_d1 : List (List Nat) := n18_d1_0
theorem n18_l1 : LevelN true n18_T 1 n18_d1 := n18_l1_0
def n18_x1 := toC16 n18_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len1 : 1 = n18_d1.length := by decide +kernel
def n18_d2_0 : List (List Nat) := [[w93,w101,w118],[w93,w101],[w38,w93,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l2_0 : LevelN true n18_T 2 n18_d2_0 :=
  levelStep_fast (nl := 1) (nx := n18_x1) (hintWords 2 64 [0]) n18_cfg n18_l1 n18_len1 rfl (by decide +kernel)
def n18_d2 : List (List Nat) := n18_d2_0
theorem n18_l2 : LevelN true n18_T 2 n18_d2 := n18_l2_0
def n18_x2 := toC16 n18_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len2 : 3 = n18_d2.length := by decide +kernel
def n18_d3_0 : List (List Nat) := [[w93,w118,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l3_0 : LevelN true n18_T 3 n18_d3_0 :=
  levelStep_fast (nl := 3) (nx := n18_x2) (hintWords 8 21 [0x5458]) n18_cfg n18_l2 n18_len2 rfl (by decide +kernel)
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

def n19_T : Nat := 0x606060606060606
def n19_R : List Nat := [0,1,2]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := []
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by simp [n19_Z]
def n19_C : List (Nat × List (Nat × Nat × Nat)) := []
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,4]
def n19_QM : List Nat := [1,8,16,32,64,0x80]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 0 0 63 2 6 64 65 0xfff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_d1_0 : List (List Nat) := [[w158,w164],[w37,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l1_0 : LevelN true n19_T 1 n19_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n19_cfg (LevelN_nil true n19_T 0) rfl rfl (by decide +kernel)
def n19_d1 : List (List Nat) := n19_d1_0
theorem n19_l1 : LevelN true n19_T 1 n19_d1 := n19_l1_0
def n19_x1 := toC16 n19_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len1 : 2 = n19_d1.length := by decide +kernel
def n19_d2_0 : List (List Nat) := [[w93,w151,w164],[w37,w118,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l2_0 : LevelN true n19_T 2 n19_d2_0 :=
  levelStep_fast (nl := 2) (nx := n19_x1) (hintWords 2 64 [2]) n19_cfg n19_l1 n19_len1 rfl (by decide +kernel)
def n19_d2 : List (List Nat) := n19_d2_0
theorem n19_l2 : LevelN true n19_T 2 n19_d2 := n19_l2_0
def n19_x2 := toC16 n19_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len2 : 2 = n19_d2.length := by decide +kernel
def n19_d3_0 : List (List Nat) := [[w93,w118,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l3_0 : LevelN true n19_T 3 n19_d3_0 :=
  levelStep_fast (nl := 2) (nx := n19_x2) (hintWords 4 32 [0xc6]) n19_cfg n19_l2 n19_len2 rfl (by decide +kernel)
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

def n20_T : Nat := 0x6aa06aa06aa06aa
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s0 : SliceProp true n20_R n20_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n20_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s1 : SliceProp true n20_R n20_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n20_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s2 : SliceProp true n20_R n20_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n20_B n19_B n19_L (by decide +kernel)
def n20_Z : List SliceD := [(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n20_s0
  · exact n20_s1
  · exact n20_s2
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[],[1,3,5,7,9,10],[0,2,4,6,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [2,8,32,0x80,0x200,0x400]
def n20_QM : List Nat := [1,4,16,64,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 3 3 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_d5_0 : List (List Nat) := [[w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l5_0 : LevelN true n20_T 5 n20_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x65500aa55]) n20_cfg (LevelN_nil true n20_T 4) rfl rfl (by decide +kernel)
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

def n21_T : Nat := 0x6fa06fa06fa06fa
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s0 : SliceProp true n21_R n21_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n21_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s1 : SliceProp true n21_R n21_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n21_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s2 : SliceProp true n21_R n21_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n21_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s3 : SliceProp true n21_R n21_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n21_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s4 : SliceProp true n21_R n21_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n21_B n19_B n19_L (by decide +kernel)
def n21_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n21_s0
  · exact n21_s1
  · exact n21_s2
  · exact n21_s3
  · exact n21_s4
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(4,[]),(2,[]),(0,[]),(3,[])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[],[1,3,4,5,6,7,9,10],[0,2,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400]
def n21_QM : List Nat := [1,4,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 5 5 255 8 8 256 0x101010101010101 0xffffffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_d5_0 : List (List Nat) := [[w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l5_0 : LevelN true n21_T 5 n21_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x50240925b71b090,0x1249209]) n21_cfg (LevelN_nil true n21_T 4) rfl rfl (by decide +kernel)
def n21_d5 : List (List Nat) := n21_d5_0
theorem n21_l5 : LevelN true n21_T 5 n21_d5 := n21_l5_0
def n21_x5 := toC16 n21_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len5 : 1 = n21_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 6 :=
  lowSearch n21_B n21_l5 (by decide +kernel)

def n22_T : Nat := 0x6000600060006
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s0 : SliceProp true n22_R n22_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n22_B n19_B n19_L (by decide +kernel)
def n22_Z : List SliceD := [(0xf0f,4,[0,1,3],false)]
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n22_s0
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[],[1,2],[0,3,4,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [2,4]
def n22_QM : List Nat := [1,8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 5 5 16383 2 14 16384 0x4001 0xfffffff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_d4_0 : List (List Nat) := [[w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l4_0 : LevelN true n22_T 4 n22_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8c0440]) n22_cfg (LevelN_nil true n22_T 3) rfl rfl (by decide +kernel)
def n22_d4 : List (List Nat) := n22_d4_0
theorem n22_l4 : LevelN true n22_T 4 n22_d4 := n22_l4_0
def n22_x4 := toC16 n22_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len4 : 1 = n22_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 5 :=
  lowSearch n22_B n22_l4 (by decide +kernel)

def n23_T : Nat := 0x6fafa0006fafa
def n23_R : List Nat := [0,1,2,3,4]
def n23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,0,4),(3,17,25),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s0 : SliceProp true n23_R n23_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n23_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s1 : SliceProp true n23_R n23_T (0x33333333,4,[0,2,3,4],false) :=
  mkSlice (w := 0) n23_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s2 : SliceProp true n23_R n23_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n23_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s3 : SliceProp true n23_R n23_T (0xf0f0f0f,6,[0,1,3,4],false) :=
  mkSlice (w := 0) n23_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s4 : SliceProp true n23_R n23_T (0xff00ff,6,[0,1,2,4],false) :=
  mkSlice (w := 0) n23_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s5 : SliceProp true n23_R n23_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n23_B n22_B n22_L (by decide +kernel)
def n23_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,6,[0,1,3,4],false),(0xff00ff,6,[0,1,2,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n23_s0
  · exact n23_s1
  · exact n23_s2
  · exact n23_s3
  · exact n23_s4
  · exact n23_s5
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(2,[(0,2,3)]),(2,[(3,2,3)]),(0,[]),(3,[]),(5,[]),(3,[(3,0,1)]),(4,[(3,0,1)]),(4,[]),(3,[(3,0,3)]),(4,[(3,0,3)]),(3,[(0,1,3)]),(4,[(0,1,3)]),(0,[(0,0,3)]),(3,[(3,1,3)]),(4,[(3,1,3)]),(0,[(3,0,3)]),(0,[(3,2,3)]),(0,[(0,0,3),(3,2,4)]),(4,[(0,0,3)]),(3,[(3,2,3),(0,1,4)]),(5,[(2,1,3)]),(3,[(3,2,3),(3,1,4)]),(5,[(1,1,3)]),(3,[(3,2,3)])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[[]],[1,3,4,5,6,7,9,11,12,13,14,15,17,18],[0,2,8,10,16,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000]
def n23_QM : List Nat := [1,4,0x100,0x400,0x10000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 26 26 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_d4_0 : List (List Nat) := [[w24,w93,w118,w151,w201],[w24,w93,w108,w151,w201],[w13,w93,w96,w151,w201],[w32,w82,w93,w151,w201],[w13,w15,w93,w151,w201],[w17,w32,w93,w151,w173]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_0 : LevelN true n23_T 4 n23_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 12 [19]) n23_cfg (LevelN_nil true n23_T 3) rfl rfl (by decide +kernel)
def n23_d4 : List (List Nat) := n23_d4_0
theorem n23_l4 : LevelN true n23_T 4 n23_d4 := n23_l4_0
def n23_x4 := toC16 n23_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len4 : 6 = n23_d4.length := by decide +kernel
def n23_d5_0 : List (List Nat) := [[w93,w99,w118,w151,w168,w201],[w32,w71,w93,w118,w151,w201],[w93,w118,w137,w151,w168,w201],[w93,w108,w137,w151,w168,w201],[w32,w93,w96,w118,w151,w201],[w15,w32,w93,w118,w151,w201],[w17,w32,w93,w118,w151,w201],[w17,w32,w93,w151,w201],[w13,w32,w93,w151,w201],[w32,w93,w104,w118,w151,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_0 : LevelN true n23_T 5 n23_d5_0 :=
  levelStep_fast (nl := 6) (nx := n23_x4) (hintWords 32 12 [0x1f79b6874908420,0x9c2dfad4631c3d4,0x18ef61d6b66d6b3,0x5af7142f7f71b8]) n23_cfg n23_l4 n23_len4 rfl (by decide +kernel)
def n23_d5 : List (List Nat) := n23_d5_0
theorem n23_l5 : LevelN true n23_T 5 n23_d5 := n23_l5_0
def n23_x5 := toC16 n23_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len5 : 10 = n23_d5.length := by decide +kernel
def n23_d6_0 : List (List Nat) := [[w71,w93,w118,w151,w168,w201],[w76,w93,w118,w151,w168,w201],[w93,w108,w118,w151,w168,w201],[w93,w108,w151,w168,w201],[w60,w93,w151,w168,w201],[w32,w93,w118,w151,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l6_0 : LevelN true n23_T 6 n23_d6_0 :=
  levelStep_fast (nl := 10) (nx := n23_x5) (hintWords 64 10 [0x2011411c1041001,0x40041681181241,0x1c7001040040107,0x2850400011866c8,0x10a18424b2c914a,0x1862cb28a186184,0x104470118628a,0x14130104130c040,0x1001001241341,0x41001001001,0x30e04e74118630c,0x18634e34e30c38c,0x34130c04c301186,0x30c30000034d04d,0x18618618618c30c,0x3c0000000006186,0x400000000,0x4113cf44f3d1180,0x3cf3cf186186411,0x1861861861863cf,0xc386049f792186,0x2466596596598e2,0x65265949b0c3486,0x659643646186199,0x1861860c60c6183,6]) n23_cfg n23_l5 n23_len5 rfl (by decide +kernel)
def n23_d6 : List (List Nat) := n23_d6_0
theorem n23_l6 : LevelN true n23_T 6 n23_d6 := n23_l6_0
def n23_x6 := toC16 n23_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len6 : 6 = n23_d6.length := by decide +kernel
def n23_d7_0 : List (List Nat) := [[w93,w118,w151,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l7_0 : LevelN true n23_T 7 n23_d7_0 :=
  levelStep_fast (nl := 6) (nx := n23_x6) (hintWords 32 12 [0x490a5214a4d0004,0x14a50176631124,0xf00c0ef0094a409,0x4a4a6314a5294a5,0xfa4c6]) n23_cfg n23_l6 n23_len6 rfl (by decide +kernel)
def n23_d7 : List (List Nat) := n23_d7_0
theorem n23_l7 : LevelN true n23_T 7 n23_d7 := n23_l7_0
def n23_x7 := toC16 n23_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len7 : 1 = n23_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 8 :=
  lowSearch n23_B n23_l7 (by decide +kernel)

def n24_T : Nat := 0x1aa01aa01aa01aa
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s0 : SliceProp true n24_R n24_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n24_B n3_B n3_L (by decide +kernel)
def n24_Z : List SliceD := [(0x3333,4,[0,2,3],false)]
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n24_s0
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[],[1,3,5,7,8],[0,2,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [2,8,32,0x80,0x100]
def n24_QM : List Nat := [1,4,16,64,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_d4_0 : List (List Nat) := [[w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l4_0 : LevelN true n24_T 4 n24_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4600000440]) n24_cfg (LevelN_nil true n24_T 3) rfl rfl (by decide +kernel)
def n24_d4 : List (List Nat) := n24_d4_0
theorem n24_l4 : LevelN true n24_T 4 n24_d4 := n24_l4_0
def n24_x4 := toC16 n24_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len4 : 1 = n24_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 5 :=
  lowSearch n24_B n24_l4 (by decide +kernel)

def n25_T : Nat := 0x388038803880388
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s0 : SliceProp true n25_R n25_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n25_B n3_B n3_L (by decide +kernel)
def n25_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n25_s0
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[],[3,7,8,9],[0,1,2,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [8,0x80,0x100,0x200]
def n25_QM : List Nat := [1,2,4,16,32,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_d4_0 : List (List Nat) := [[w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4_0 : LevelN true n25_T 4 n25_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8d1000]) n25_cfg (LevelN_nil true n25_T 3) rfl rfl (by decide +kernel)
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

def n27_T : Nat := 0x3ec03ec03ec03ec
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n27_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s1 : SliceProp true n27_R n27_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n27_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s2 : SliceProp true n27_R n27_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n27_B n6_B n6_L (by decide +kernel)
def n27_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n27_s0
  · exact n27_s1
  · exact n27_s2
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,1,2)]),(0,[(0,1,2),(1,0,3)]),(0,[(3,1,2)])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [4,8,32,64,0x80,0x100,0x200]
def n27_QM : List Nat := [1,2,16,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_d3_0 : List (List Nat) := [[w93,w151,w160,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l3_0 : LevelN true n27_T 3 n27_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n27_cfg (LevelN_nil true n27_T 2) rfl rfl (by decide +kernel)
def n27_d3 : List (List Nat) := n27_d3_0
theorem n27_l3 : LevelN true n27_T 3 n27_d3 := n27_l3_0
def n27_x3 := toC16 n27_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len3 : 1 = n27_d3.length := by decide +kernel
def n27_d4_0 : List (List Nat) := [[w93,w118,w141,w151,w168],[w93,w118,w151,w168,w193],[w26,w93,w118,w151,w168],[w42,w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4_0 : LevelN true n27_T 4 n27_d4_0 :=
  levelStep_fast (nl := 1) (nx := n27_x3) (hintWords 8 21 [0xa09042cc1]) n27_cfg n27_l3 n27_len3 rfl (by decide +kernel)
def n27_d4 : List (List Nat) := n27_d4_0
theorem n27_l4 : LevelN true n27_T 4 n27_d4 := n27_l4_0
def n27_x4 := toC16 n27_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len4 : 4 = n27_d4.length := by decide +kernel
def n27_d5_0 : List (List Nat) := [[w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l5_0 : LevelN true n27_T 5 n27_d5_0 :=
  levelStep_fast (nl := 4) (nx := n27_x4) (hintWords 16 16 [0x100100000000100,0x9876222222222200]) n27_cfg n27_l4 n27_len4 rfl (by decide +kernel)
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

def n31_T : Nat := 0xbcbcbcbcbcbcbcbc
def n31_R : List Nat := [0,1,2]
def n31_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := []
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by simp [n31_Z]
def n31_C : List (Nat × List (Nat × Nat × Nat)) := []
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [4,8,16,32,0x80]
def n31_QM : List Nat := [1,2,64]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 0 0 7 5 3 8 0x1249 0x7fff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_d1_0 : List (List Nat) := [[w72,w151]]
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
def n31_d2_0 : List (List Nat) := [[w79,w118,w151],[w71,w118,w151]]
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
def n31_d3_0 : List (List Nat) := [[w93,w118,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l3_0 : LevelN true n31_T 3 n31_d3_0 :=
  levelStep_fast (nl := 2) (nx := n31_x2) (hintWords 4 32 [0xe4]) n31_cfg n31_l2 n31_len2 rfl (by decide +kernel)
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

def n32_T : Nat := 0xacacacacacacacac
def n32_R : List Nat := [0,1,2]
def n32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := []
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by simp [n32_Z]
def n32_C : List (Nat × List (Nat × Nat × Nat)) := []
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [4,8,32,0x80]
def n32_QM : List Nat := [1,2,16,64]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 0 0 15 4 4 16 0x1111 0xffff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_d2_0 : List (List Nat) := [[w93,w118,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l2_0 : LevelN true n32_T 2 n32_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n32_cfg (LevelN_nil true n32_T 1) rfl rfl (by decide +kernel)
def n32_d2 : List (List Nat) := n32_d2_0
theorem n32_l2 : LevelN true n32_T 2 n32_d2 := n32_l2_0
def n32_x2 := toC16 n32_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len2 : 1 = n32_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 3 :=
  lowSearch n32_B n32_l2 (by decide +kernel)

def n33_T : Nat := 0xabccabccabccabcc
def n33_R : List Nat := [0,1,2,3]
def n33_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n33_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s1 : SliceProp true n33_R n33_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n33_B n32_B n32_L (by decide +kernel)
def n33_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xf0f0,3,[0,1,3],false)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n33_s0
  · exact n33_s1
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(3,0,1)]),(0,[(0,1,2)])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[],[2,3,6,7,8,9,11,13,15],[0,1,4,5,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [4,8,64,0x80,0x100,0x200,0x800,0x2000,0x8000]
def n33_QM : List Nat := [1,2,16,32,0x400,0x1000,0x4000]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_d4_0 : List (List Nat) := [[w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4_0 : LevelN true n33_T 4 n33_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x3854]) n33_cfg (LevelN_nil true n33_T 3) rfl rfl (by decide +kernel)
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

def n36_T : Nat := 0xacf0acf0acf0acf0
def n36_R : List Nat := [0,1,2,3]
def n36_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s0 : SliceProp true n36_R n36_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n36_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s1 : SliceProp true n36_R n36_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n36_B n32_B n32_L (by decide +kernel)
def n36_Z : List SliceD := [(0xcccc,4,[0,2,3],false),(0xff00,3,[0,1,2],false)]
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n36_s0
  · exact n36_s1
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[(3,0,1)]),(1,[]),(0,[])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[],[4,5,6,7,10,11,13,15],[0,1,2,3,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [16,32,64,0x80,0x400,0x800,0x2000,0x8000]
def n36_QM : List Nat := [1,2,4,8,0x100,0x200,0x1000,0x4000]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_d4_0 : List (List Nat) := [[w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_0 : LevelN true n36_T 4 n36_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xafa4]) n36_cfg (LevelN_nil true n36_T 3) rfl rfl (by decide +kernel)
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

def n37_T : Nat := 0xa8cca8cca8cca8cc
def n37_R : List Nat := [0,1,2,3]
def n37_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
def n37_Z : List SliceD := []
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by simp [n37_Z]
def n37_C : List (Nat × List (Nat × Nat × Nat)) := []
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [4,8,64,0x80,0x800,0x2000,0x8000]
def n37_QM : List Nat := [1,2,16,32,0x100,0x200,0x400,0x1000,0x4000]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_d3_0 : List (List Nat) := [[w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l3_0 : LevelN true n37_T 3 n37_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n37_cfg (LevelN_nil true n37_T 2) rfl rfl (by decide +kernel)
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

def n38_T : Nat := 0xa8aca8aca8aca8ac
def n38_R : List Nat := [0,1,2,3]
def n38_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
def n38_Z : List SliceD := []
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by simp [n38_Z]
def n38_C : List (Nat × List (Nat × Nat × Nat)) := []
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [4,8,32,0x80,0x800,0x2000,0x8000]
def n38_QM : List Nat := [1,2,16,64,0x100,0x200,0x400,0x1000,0x4000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_d3_0 : List (List Nat) := [[w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l3_0 : LevelN true n38_T 3 n38_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n38_cfg (LevelN_nil true n38_T 2) rfl rfl (by decide +kernel)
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

def n43_T : Nat := 0x6e6e6e6e6e6e6e6e
def n43_R : List Nat := [0,1,2]
def n43_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
def n43_Z : List SliceD := []
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by simp [n43_Z]
def n43_C : List (Nat × List (Nat × Nat × Nat)) := []
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [2,4,8,32,64]
def n43_QM : List Nat := [1,16,0x80]
def n43_C16 := toC16 n43_t.cuts
def n43_K16 := toC16 (n43_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 0 0 7 5 3 8 0x1249 0x7fff n43_PM n43_QM n43_C16 n43_K16 := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_d1_0 : List (List Nat) := [[w88,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l1_0 : LevelN true n43_T 1 n43_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n43_cfg (LevelN_nil true n43_T 0) rfl rfl (by decide +kernel)
def n43_d1 : List (List Nat) := n43_d1_0
theorem n43_l1 : LevelN true n43_T 1 n43_d1 := n43_l1_0
def n43_x1 := toC16 n43_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len1 : 1 = n43_d1.length := by decide +kernel
def n43_d2_0 : List (List Nat) := [[w85,w93,w118],[w37,w93,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l2_0 : LevelN true n43_T 2 n43_d2_0 :=
  levelStep_fast (nl := 1) (nx := n43_x1) (hintWords 2 64 [1]) n43_cfg n43_l1 n43_len1 rfl (by decide +kernel)
def n43_d2 : List (List Nat) := n43_d2_0
theorem n43_l2 : LevelN true n43_T 2 n43_d2 := n43_l2_0
def n43_x2 := toC16 n43_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len2 : 2 = n43_d2.length := by decide +kernel
def n43_d3_0 : List (List Nat) := [[w93,w118,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l3_0 : LevelN true n43_T 3 n43_d3_0 :=
  levelStep_fast (nl := 2) (nx := n43_x2) (hintWords 4 32 [0xe4]) n43_cfg n43_l2 n43_len2 rfl (by decide +kernel)
def n43_d3 : List (List Nat) := n43_d3_0
theorem n43_l3 : LevelN true n43_T 3 n43_d3 := n43_l3_0
def n43_x3 := toC16 n43_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len3 : 1 = n43_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 4 :=
  lowSearch n43_B n43_l3 (by decide +kernel)

def n44_T : Nat := 0x1bf01bf01bf01bf0
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0x5555,3,[2,3,1],false) :=
  mkSlice (w := 0) n44_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s1 : SliceProp true n44_R n44_T (0x3333,4,[2,3,0],false) :=
  mkSlice (w := 0) n44_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s2 : SliceProp true n44_R n44_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n44_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s3 : SliceProp true n44_R n44_T (0xff00,3,[2,1,0],true) :=
  mkSlice (w := 8) n44_B n32_B n32_L (by decide +kernel)
def n44_Z : List SliceD := [(0x5555,3,[2,3,1],false),(0x3333,4,[2,3,0],false),(0xcccc,4,[0,2,3],false),(0xff00,3,[2,1,0],true)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n44_s0
  · exact n44_s1
  · exact n44_s2
  · exact n44_s3
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[]),(2,[]),(2,[(1,0,1)]),(1,[(2,0,2)]),(2,[(3,0,2),(1,1,3)]),(1,[(2,1,2),(2,0,3)]),(2,[(3,0,2)]),(1,[(2,1,2)])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[[]],[4,5,6,7,8,9,11,12],[0,1,2,3,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x800,0x1000]
def n44_QM : List Nat := [1,2,4,8,0x400,0x2000,0x4000,0x8000]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d3_0 : List (List Nat) := [[w93,w118,w154,w168],[w87,w93,w118,w168],[w74,w118,w154,w168],[w74,w87,w118,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l3_0 : LevelN true n44_T 3 n44_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0xfbe]) n44_cfg (LevelN_nil true n44_T 2) rfl rfl (by decide +kernel)
def n44_d3 : List (List Nat) := n44_d3_0
theorem n44_l3 : LevelN true n44_T 3 n44_d3 := n44_l3_0
def n44_x3 := toC16 n44_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len3 : 4 = n44_d3.length := by decide +kernel
def n44_d4_0 : List (List Nat) := [[w93,w118,w151,w158,w168],[w73,w93,w118,w151,w168],[w91,w118,w151,w168],[w74,w93,w118,w151,w168],[w74,w118,w151,w168],[w93,w118,w141,w151,w168],[w42,w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4_0 : LevelN true n44_T 4 n44_d4_0 :=
  levelStep_fast (nl := 4) (nx := n44_x3) (hintWords 16 16 [0x9098ba3211100054,0x1100dc8]) n44_cfg n44_l3 n44_len3 rfl (by decide +kernel)
def n44_d4 : List (List Nat) := n44_d4_0
theorem n44_l4 : LevelN true n44_T 4 n44_d4 := n44_l4_0
def n44_x4 := toC16 n44_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len4 : 7 = n44_d4.length := by decide +kernel
def n44_d5_0 : List (List Nat) := [[w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_0 : LevelN true n44_T 5 n44_d5_0 :=
  levelStep_fast (nl := 7) (nx := n44_x4) (hintWords 32 12 [0x601605004200c40,0x84421084273401,0x2010bc62]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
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

def n45_T : Nat := 0x38a038a038a038a
def n45_R : List Nat := [0,1,2,3]
def n45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n45_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s1 : SliceProp true n45_R n45_T (0xf0f,3,[0,3,1],false) :=
  mkSlice (w := 0) n45_B n13_B n13_L (by decide +kernel)
def n45_Z : List SliceD := [(0xaaaa,3,[3,2,1],true),(0xf0f,3,[0,3,1],false)]
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by
  simp only [n45_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n45_s0
  · exact n45_s1
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [2,8,0x80,0x100,0x200]
def n45_QM : List Nat := [1,4,16,32,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n45_C16 := toC16 n45_t.cuts
def n45_K16 := toC16 (n45_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n45_PM n45_QM n45_C16 n45_K16 := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_d3_0 : List (List Nat) := [[w16,w118,w151,w168],[w93,w118,w164,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l3_0 : LevelN true n45_T 3 n45_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n45_cfg (LevelN_nil true n45_T 2) rfl rfl (by decide +kernel)
def n45_d3 : List (List Nat) := n45_d3_0
theorem n45_l3 : LevelN true n45_T 3 n45_d3 := n45_l3_0
def n45_x3 := toC16 n45_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len3 : 2 = n45_d3.length := by decide +kernel
def n45_d4_0 : List (List Nat) := [[w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l4_0 : LevelN true n45_T 4 n45_d4_0 :=
  levelStep_fast (nl := 2) (nx := n45_x3) (hintWords 4 32 [0x78]) n45_cfg n45_l3 n45_len3 rfl (by decide +kernel)
def n45_d4 : List (List Nat) := n45_d4_0
theorem n45_l4 : LevelN true n45_T 4 n45_d4 := n45_l4_0
def n45_x4 := toC16 n45_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len4 : 1 = n45_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 5 :=
  lowSearch n45_B n45_l4 (by decide +kernel)

def n46_T : Nat := 0x1afa1afa1afa1afa
def n46_R : List Nat := [0,1,2,3]
def n46_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s0 : SliceProp true n46_R n46_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n46_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s1 : SliceProp true n46_R n46_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n46_B n13_B n13_L (by decide +kernel)
def n46_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,3,[0,2,3],false)]
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by
  simp only [n46_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n46_s0
  · exact n46_s1
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x800,0x1000]
def n46_QM : List Nat := [1,4,0x100,0x400,0x2000,0x4000,0x8000]
def n46_C16 := toC16 n46_t.cuts
def n46_K16 := toC16 (n46_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n46_PM n46_QM n46_C16 n46_K16 := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_d4_0 : List (List Nat) := [[w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l4_0 : LevelN true n46_T 4 n46_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xe114]) n46_cfg (LevelN_nil true n46_T 3) rfl rfl (by decide +kernel)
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

def n48_T : Nat := 0x1818181818181818
def n48_R : List Nat := [0,1,2]
def n48_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
def n48_Z : List SliceD := []
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by simp [n48_Z]
def n48_C : List (Nat × List (Nat × Nat × Nat)) := []
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [8,16]
def n48_QM : List Nat := [1,2,4,32,64,0x80]
def n48_C16 := toC16 n48_t.cuts
def n48_K16 := toC16 (n48_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 0 0 63 2 6 64 65 0xfff n48_PM n48_QM n48_C16 n48_K16 := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_d2_0 : List (List Nat) := [[w79,w140,w151],[w93,w118,w153],[w93,w98,w118],[w93,w136,w151],[w50,w118,w151],[w90,w118,w151],[w54,w93,w151],[w37,w73,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l2_0 : LevelN true n48_T 2 n48_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n48_cfg (LevelN_nil true n48_T 1) rfl rfl (by decide +kernel)
def n48_d2 : List (List Nat) := n48_d2_0
theorem n48_l2 : LevelN true n48_T 2 n48_d2 := n48_l2_0
def n48_x2 := toC16 n48_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len2 : 8 = n48_d2.length := by decide +kernel
def n48_d3_0 : List (List Nat) := [[w79,w93,w118,w151],[w93,w118,w140,w151],[w48,w93,w118,w151],[w85,w93,w118,w151],[w93,w118,w151,w158],[w37,w93,w118,w151],[w51,w93,w118,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l3_0 : LevelN true n48_T 3 n48_d3_0 :=
  levelStep_fast (nl := 8) (nx := n48_x2) (hintWords 16 16 [0xf76dc3a100]) n48_cfg n48_l2 n48_len2 rfl (by decide +kernel)
def n48_d3 : List (List Nat) := n48_d3_0
theorem n48_l3 : LevelN true n48_T 3 n48_d3 := n48_l3_0
def n48_x3 := toC16 n48_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len3 : 7 = n48_d3.length := by decide +kernel
def n48_d4_0 : List (List Nat) := [[w93,w118,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l4_0 : LevelN true n48_T 4 n48_d4_0 :=
  levelStep_fast (nl := 7) (nx := n48_x3) (hintWords 16 16 [0x6cbad5439210]) n48_cfg n48_l3 n48_len3 rfl (by decide +kernel)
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

def n50_T : Nat := 0x3c403c403c403c4
def n50_R : List Nat := [0,1,2,3]
def n50_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s0 : SliceProp true n50_R n50_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n50_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s1 : SliceProp true n50_R n50_T (0xaaaa,5,[1,2,3],false) :=
  mkSlice (w := 1) n50_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s2 : SliceProp true n50_R n50_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n50_B n3_B n3_L (by decide +kernel)
def n50_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,5,[1,2,3],false),(0xf0f,4,[3,0,1],false)]
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by
  simp only [n50_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n50_s0
  · exact n50_s1
  · exact n50_s2
def n50_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(0,0,2)]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[(3,0,2)])]
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[],[2,6,7,8,9],[0,1,3,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [4,64,0x80,0x100,0x200]
def n50_QM : List Nat := [1,2,8,16,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n50_C16 := toC16 n50_t.cuts
def n50_K16 := toC16 (n50_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 7 7 2047 5 11 2048 0x100200400801 0x7fffffffffffff n50_PM n50_QM n50_C16 n50_K16 := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_d5_0 : List (List Nat) := [[w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l5_0 : LevelN true n50_T 5 n50_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x2480040002008000,0x2496b1a]) n50_cfg (LevelN_nil true n50_T 4) rfl rfl (by decide +kernel)
def n50_d5 : List (List Nat) := n50_d5_0
theorem n50_l5 : LevelN true n50_T 5 n50_d5 := n50_l5_0
def n50_x5 := toC16 n50_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len5 : 1 = n50_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 6 :=
  lowSearch n50_B n50_l5 (by decide +kernel)

def n51_T : Nat := 0x3da03da03da03da
def n51_R : List Nat := [0,1,2,3]
def n51_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s0 : SliceProp true n51_R n51_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n51_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s1 : SliceProp true n51_R n51_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n51_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s2 : SliceProp true n51_R n51_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n51_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s3 : SliceProp true n51_R n51_T (0xf0f,3,[0,3,1],false) :=
  mkSlice (w := 0) n51_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s4 : SliceProp true n51_R n51_T (0xff,4,[1,0,2],false) :=
  mkSlice (w := 0) n51_B n31_B n31_L (by decide +kernel)
def n51_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0xaaaa,3,[3,2,1],true),(0x3333,4,[0,3,2],false),(0xf0f,3,[0,3,1],false),(0xff,4,[1,0,2],false)]
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by
  simp only [n51_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n51_s0
  · exact n51_s1
  · exact n51_s2
  · exact n51_s3
  · exact n51_s4
def n51_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(3,[]),(4,[]),(2,[]),(0,[(1,0,1)]),(2,[(1,0,1)]),(0,[(3,1,2)]),(0,[(0,1,2)]),(2,[(2,0,1)]),(4,[(3,0,2)])]
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[[]],[1,3,4,6,7,8,9],[0,2,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [2,8,16,64,0x80,0x100,0x200]
def n51_QM : List Nat := [1,4,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n51_C16 := toC16 n51_t.cuts
def n51_K16 := toC16 (n51_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 11 11 511 7 9 512 0x40201008040201 0x7fffffffffffffff n51_PM n51_QM n51_C16 n51_K16 := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_d3_0 : List (List Nat) := [[w31,w118,w151,w181],[w118,w151,w172,w181],[w57,w151,w171,w181],[w43,w57,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l3_0 : LevelN true n51_T 3 n51_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [8]) n51_cfg (LevelN_nil true n51_T 2) rfl rfl (by decide +kernel)
def n51_d3 : List (List Nat) := n51_d3_0
theorem n51_l3 : LevelN true n51_T 3 n51_d3 := n51_l3_0
def n51_x3 := toC16 n51_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len3 : 4 = n51_d3.length := by decide +kernel
def n51_d4_0 : List (List Nat) := [[w41,w93,w118,w151,w168],[w25,w93,w118,w151,w168],[w93,w118,w158,w164,w168],[w51,w93,w118,w158,w168],[w54,w93,w118,w151,w168],[w29,w93,w118,w151,w168],[w93,w118,w129,w151,w168],[w93,w129,w151,w168],[w93,w118,w151,w168,w177],[w73,w93,w118,w164,w168],[w57,w93,w118,w151,w168],[w57,w93,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_0 : LevelN true n51_T 4 n51_d4_0 :=
  levelStep_fast (nl := 4) (nx := n51_x3) (hintWords 8 21 [0x6fc6e44228401341,0xe38]) n51_cfg n51_l3 n51_len3 rfl (by decide +kernel)
def n51_d4_1 : List (List Nat) := [[w43,w93,w118,w151,w168],[w118,w151,w164,w168,w181],[w51,w118,w151,w168,w181],[w105,w151,w168,w181],[w57,w118,w151,w168,w181],[w57,w151,w168,w181],[w118,w142,w151,w168,w181],[w43,w118,w151,w168,w181],[w16,w118,w151,w164,w168],[w16,w51,w118,w151,w168],[w93,w151,w164,w168,w188],[w93,w118,w164,w168,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_1 : LevelN true n51_T 4 n51_d4_1 :=
  levelStep_fast (nl := 4) (nx := n51_x3) (hintWords 16 16 [0x10806866663cb360,0x42e007e0066d6666]) n51_cfg n51_l3 n51_len3 rfl (by decide +kernel)
def n51_d4_2 : List (List Nat) := [[w26,w93,w118,w164,w168],[w93,w118,w151,w168,w195],[w31,w93,w118,w151,w168],[w93,w118,w151,w168,w172],[w51,w93,w118,w168,w193],[w44,w93,w118,w151,w168],[w93,w107,w151,w168,w193],[w59,w93,w118,w151,w168],[w59,w93,w151,w168,w193],[w59,w93,w151,w168],[w93,w118,w124,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_2 : LevelN true n51_T 4 n51_d4_2 :=
  levelStep_fast (nl := 4) (nx := n51_x3) (hintWords 16 16 [0xaa4a4acba]) n51_cfg n51_l3 n51_len3 rfl (by decide +kernel)
def n51_d4 : List (List Nat) := (n51_d4_0 ++ (n51_d4_1 ++ n51_d4_2))
theorem n51_l4 : LevelN true n51_T 4 n51_d4 := (LevelN_append n51_l4_0 (LevelN_append n51_l4_1 n51_l4_2))
def n51_x4 := toC16 n51_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len4 : 35 = n51_d4.length := by decide +kernel
def n51_d5_0 : List (List Nat) := [[w93,w118,w140,w151,w168],[w93,w118,w151,w158,w168],[w73,w93,w118,w151,w168],[w93,w118,w151,w168,w181],[w118,w151,w168,w181],[w16,w118,w151,w168],[w93,w118,w151,w164,w168],[w51,w93,w118,w151,w168],[w93,w118,w151,w168,w188],[w93,w118,w151,w168,w193],[w26,w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_0 : LevelN true n51_T 5 n51_d5_0 :=
  levelStep_fast (nl := 35) (nx := n51_x4) (hintWords 64 10 [0x40040000000040,0xc00300b002001,0x40000000080040,0x30013c000438d,0x491000000010,0xc04c0080104,0x1001094040080,0x1040040001001,0x540004004186000,0x6060015c0002580,0x6860c6183186646,0x1d0c30c371b000,0x41041041041780,0x8097c90c1041041,0x1450c30c30c90c9,0x847d800100150d,0x8e2104121082084,0x1020400020e5903,0x81908e0c2982082,0xc30a7284084082,0xc4104121001001,0xc3104a029020c4,0x904a449e2001001,0xc30c20c2b2ba84,0x102b42040002082,0x820a30c30c2082,0xc2]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5 : List (List Nat) := n51_d5_0
theorem n51_l5 : LevelN true n51_T 5 n51_d5 := n51_l5_0
def n51_x5 := toC16 n51_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len5 : 11 = n51_d5.length := by decide +kernel
def n51_d6_0 : List (List Nat) := [[w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_0 : LevelN true n51_T 6 n51_d6_0 :=
  levelStep_fast (nl := 11) (nx := n51_x5) (hintWords 32 12 [0xbdc16858120561,0xa0c649924489070,0x75]) n51_cfg n51_l5 n51_len5 rfl (by decide +kernel)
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

def n52_T : Nat := 0x3ca03ca03ca03ca
def n52_R : List Nat := [0,1,2,3]
def n52_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s0 : SliceProp true n52_R n52_T (0x5555,5,[1,2,3],false) :=
  mkSlice (w := 0) n52_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s1 : SliceProp true n52_R n52_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n52_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s2 : SliceProp true n52_R n52_T (0xf0f,3,[0,3,1],false) :=
  mkSlice (w := 0) n52_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s3 : SliceProp true n52_R n52_T (0xff,3,[1,0,2],false) :=
  mkSlice (w := 0) n52_B n32_B n32_L (by decide +kernel)
def n52_Z : List SliceD := [(0x5555,5,[1,2,3],false),(0xaaaa,3,[3,2,1],true),(0xf0f,3,[0,3,1],false),(0xff,3,[1,0,2],false)]
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by
  simp only [n52_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n52_s0
  · exact n52_s1
  · exact n52_s2
  · exact n52_s3
def n52_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)])]
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[],[1,3,6,7,8,9],[0,2,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [2,8,64,0x80,0x100,0x200]
def n52_QM : List Nat := [1,4,16,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n52_C16 := toC16 n52_t.cuts
def n52_K16 := toC16 (n52_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 9 9 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n52_PM n52_QM n52_C16 n52_K16 := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_d5_0 : List (List Nat) := [[w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l5_0 : LevelN true n52_T 5 n52_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x333020333010303,0x218127621541]) n52_cfg (LevelN_nil true n52_T 4) rfl rfl (by decide +kernel)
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

def n54_T : Nat := 0xff1aa000ff1aa
def n54_R : List Nat := [0,1,2,3,4]
def n54_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,9,13),(3,0,8),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0x55555555,6,[1,3,2,4],false) :=
  mkSlice (w := 0) n54_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s1 : SliceProp true n54_R n54_T (0x33333333,7,[0,2,3,4],false) :=
  mkSlice (w := 0) n54_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s2 : SliceProp true n54_R n54_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n54_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s3 : SliceProp true n54_R n54_T (0xf0f0f0f,5,[0,4,1,3],false) :=
  mkSlice (w := 0) n54_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s4 : SliceProp true n54_R n54_T (0xffff,5,[2,0,1,3],false) :=
  mkSlice (w := 0) n54_B n33_B n33_L (by decide +kernel)
def n54_Z : List SliceD := [(0x55555555,6,[1,3,2,4],false),(0x33333333,7,[0,2,3,4],false),(0xcccccccc,6,[0,2,3,4],false),(0xf0f0f0f,5,[0,4,1,3],false),(0xffff,5,[2,0,1,3],false)]
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n54_s0
  · exact n54_s1
  · exact n54_s2
  · exact n54_s3
  · exact n54_s4
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(4,[]),(0,[]),(1,[(1,0,3)]),(1,[]),(1,[(1,1,2)]),(1,[(3,1,2)]),(1,[(1,1,3)]),(1,[(1,2,3)]),(1,[(2,2,3)])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[],[1,3,5,7,8,12,13,14,15,16,17,18,19],[0,2,4,6,9,10,11,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [2,8,32,0x80,0x100,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000]
def n54_QM : List Nat := [1,4,16,64,0x200,0x400,0x800,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 11 11 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_d7_0 : List (List Nat) := [[w93,w118,w151,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l7_0 : LevelN true n54_T 7 n54_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x3233330330311111,0x1111510511102334,0x9220807060251112,42]) n54_cfg (LevelN_nil true n54_T 6) rfl rfl (by decide +kernel)
def n54_d7 : List (List Nat) := n54_d7_0
theorem n54_l7 : LevelN true n54_T 7 n54_d7 := n54_l7_0
def n54_x7 := toC16 n54_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len7 : 1 = n54_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 8 :=
  lowSearch n54_B n54_l7 (by decide +kernel)

def n55_T : Nat := 0x38c038c038c038c
def n55_R : List Nat := [0,1,2,3]
def n55_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_B : baseOK n55_T n55_R n55_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s0 : SliceProp true n55_R n55_T (0x5555,4,[1,3,2],false) :=
  mkSlice (w := 0) n55_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s1 : SliceProp true n55_R n55_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n55_B n3_B n3_L (by decide +kernel)
def n55_Z : List SliceD := [(0x5555,4,[1,3,2],false),(0xaaaa,4,[1,2,3],false)]
theorem n55_Z_ok : ∀ s ∈ n55_Z, SliceProp true n55_R n55_T s := by
  simp only [n55_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n55_s0
  · exact n55_s1
def n55_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(1,0,2)]),(1,[(1,0,1)]),(0,[(2,0,2)]),(1,[(3,0,1),(2,2,3)]),(1,[(3,0,1)]),(1,[(0,1,2)]),(1,[(0,1,2),(1,0,3)]),(0,[(1,1,2)]),(1,[(3,1,2)]),(0,[(2,1,2)])]
def n55_t : Tabs := (n55_C.map (mkCut true n55_Z),[],[[]],[2,3,7,8,9],[0,1,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_tp : TabsP true n55_R n55_T n55_t :=
  mkTabsP (cutsGood n55_Z_ok (by decide +kernel)) (by decide +kernel)
def n55_PM : List Nat := [4,8,0x80,0x100,0x200]
def n55_QM : List Nat := [1,2,16,32,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n55_C16 := toC16 n55_t.cuts
def n55_K16 := toC16 (n55_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_cfg : DagCfg true n55_R n55_T n55_E n55_t 12 12 2047 5 11 2048 0x100200400801 0x7fffffffffffff n55_PM n55_QM n55_C16 n55_K16 := mkDagCfg n55_B n55_tp (by decide +kernel)
def n55_d3_0 : List (List Nat) := [[w93,w118,w151,w172],[w93,w118,w126,w151],[w93,w118,w161,w168],[w53,w93,w118,w168],[w93,w118,w143,w168],[w44,w93,w118,w168],[w19,w55,w93,w151],[w93,w151,w160,w168],[w40,w93,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l3_0 : LevelN true n55_T 3 n55_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x85]) n55_cfg (LevelN_nil true n55_T 2) rfl rfl (by decide +kernel)
def n55_d3 : List (List Nat) := n55_d3_0
theorem n55_l3 : LevelN true n55_T 3 n55_d3 := n55_l3_0
def n55_x3 := toC16 n55_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len3 : 9 = n55_d3.length := by decide +kernel
def n55_d4_0 : List (List Nat) := [[w93,w101,w118,w151,w168],[w93,w118,w151,w164,w168],[w38,w93,w118,w151,w168],[w51,w93,w118,w151,w168],[w93,w103,w118,w151,w168],[w93,w118,w151,w168,w188],[w19,w93,w118,w151,w168],[w55,w93,w118,w151,w168],[w93,w118,w141,w151,w168],[w93,w118,w151,w168,w193],[w26,w93,w118,w151,w168],[w42,w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l4_0 : LevelN true n55_T 4 n55_d4_0 :=
  levelStep_fast (nl := 9) (nx := n55_x3) (hintWords 32 12 [0x600240042018820,0x8230081ee004cd,0x813499c0190032,0x16a00420]) n55_cfg n55_l3 n55_len3 rfl (by decide +kernel)
def n55_d4 : List (List Nat) := n55_d4_0
theorem n55_l4 : LevelN true n55_T 4 n55_d4 := n55_l4_0
def n55_x4 := toC16 n55_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len4 : 12 = n55_d4.length := by decide +kernel
def n55_d5_0 : List (List Nat) := [[w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l5_0 : LevelN true n55_T 5 n55_d5_0 :=
  levelStep_fast (nl := 12) (nx := n55_x4) (hintWords 32 12 [0x80000002000000,0x8c1ee6b00000400,0x2f6ad272]) n55_cfg n55_l4 n55_len4 rfl (by decide +kernel)
def n55_d5 : List (List Nat) := n55_d5_0
theorem n55_l5 : LevelN true n55_T 5 n55_d5 := n55_l5_0
def n55_x5 := toC16 n55_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len5 : 1 = n55_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_L : LowN true n55_R n55_T 6 :=
  lowSearch n55_B n55_l5 (by decide +kernel)

def n56_T : Nat := 0x1af01af01af01af0
def n56_R : List Nat := [0,1,2,3]
def n56_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_B : baseOK n56_T n56_R n56_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s0 : SliceProp true n56_R n56_T (0x3333,4,[2,0,3],false) :=
  mkSlice (w := 0) n56_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s1 : SliceProp true n56_R n56_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n56_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s2 : SliceProp true n56_R n56_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n56_B n3_B n3_L (by decide +kernel)
def n56_Z : List SliceD := [(0x3333,4,[2,0,3],false),(0xcccc,4,[0,2,3],false),(0xff00,4,[0,1,2],false)]
theorem n56_Z_ok : ∀ s ∈ n56_Z, SliceProp true n56_R n56_T s := by
  simp only [n56_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n56_s0
  · exact n56_s1
  · exact n56_s2
def n56_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(1,[(1,0,1)]),(1,[(1,0,1),(0,2,3)]),(1,[(2,0,1)])]
def n56_t : Tabs := (n56_C.map (mkCut true n56_Z),[],[[]],[4,5,6,7,9,11,12],[0,1,2,3,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_tp : TabsP true n56_R n56_T n56_t :=
  mkTabsP (cutsGood n56_Z_ok (by decide +kernel)) (by decide +kernel)
def n56_PM : List Nat := [16,32,64,0x80,0x200,0x800,0x1000]
def n56_QM : List Nat := [1,2,4,8,0x100,0x400,0x2000,0x4000,0x8000]
def n56_C16 := toC16 n56_t.cuts
def n56_K16 := toC16 (n56_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_cfg : DagCfg true n56_R n56_T n56_E n56_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n56_PM n56_QM n56_C16 n56_K16 := mkDagCfg n56_B n56_tp (by decide +kernel)
def n56_d3_0 : List (List Nat) := [[w93,w118,w151,w156]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l3_0 : LevelN true n56_T 3 n56_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n56_cfg (LevelN_nil true n56_T 2) rfl rfl (by decide +kernel)
def n56_d3 : List (List Nat) := n56_d3_0
theorem n56_l3 : LevelN true n56_T 3 n56_d3 := n56_l3_0
def n56_x3 := toC16 n56_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len3 : 1 = n56_d3.length := by decide +kernel
def n56_d4_0 : List (List Nat) := [[w85,w93,w118,w151,w168],[w93,w118,w151,w158,w168],[w37,w93,w118,w151,w168],[w73,w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l4_0 : LevelN true n56_T 4 n56_d4_0 :=
  levelStep_fast (nl := 1) (nx := n56_x3) (hintWords 8 21 [0x2aa2314d1]) n56_cfg n56_l3 n56_len3 rfl (by decide +kernel)
def n56_d4 : List (List Nat) := n56_d4_0
theorem n56_l4 : LevelN true n56_T 4 n56_d4 := n56_l4_0
def n56_x4 := toC16 n56_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len4 : 4 = n56_d4.length := by decide +kernel
def n56_d5_0 : List (List Nat) := [[w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l5_0 : LevelN true n56_T 5 n56_d5_0 :=
  levelStep_fast (nl := 4) (nx := n56_x4) (hintWords 16 16 [0x9876211111,0x111121]) n56_cfg n56_l4 n56_len4 rfl (by decide +kernel)
def n56_d5 : List (List Nat) := n56_d5_0
theorem n56_l5 : LevelN true n56_T 5 n56_d5 := n56_l5_0
def n56_x5 := toC16 n56_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len5 : 1 = n56_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_L : LowN true n56_R n56_T 6 :=
  lowSearch n56_B n56_l5 (by decide +kernel)

def n57_T : Nat := 0x380038003800380
def n57_R : List Nat := [0,1,2,3]
def n57_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_B : baseOK n57_T n57_R n57_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s0 : SliceProp true n57_R n57_T (0xaaaa,5,[1,2,3],false) :=
  mkSlice (w := 1) n57_B n48_B n48_L (by decide +kernel)
def n57_Z : List SliceD := [(0xaaaa,5,[1,2,3],false)]
theorem n57_Z_ok : ∀ s ∈ n57_Z, SliceProp true n57_R n57_T s := by
  simp only [n57_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n57_s0
def n57_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n57_t : Tabs := (n57_C.map (mkCut true n57_Z),[],[],[7,8,9],[0,1,2,3,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_tp : TabsP true n57_R n57_T n57_t :=
  mkTabsP (cutsGood n57_Z_ok (by decide +kernel)) (by decide +kernel)
def n57_PM : List Nat := [0x80,0x100,0x200]
def n57_QM : List Nat := [1,2,4,8,16,32,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n57_C16 := toC16 n57_t.cuts
def n57_K16 := toC16 (n57_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_cfg : DagCfg true n57_R n57_T n57_E n57_t 13 13 8191 3 13 8192 0x4002001 0x7fffffffff n57_PM n57_QM n57_C16 n57_K16 := mkDagCfg n57_B n57_tp (by decide +kernel)
def n57_d5_0 : List (List Nat) := [[w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l5_0 : LevelN true n57_T 5 n57_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0,0xcba98765432100]) n57_cfg (LevelN_nil true n57_T 4) rfl rfl (by decide +kernel)
def n57_d5 : List (List Nat) := n57_d5_0
theorem n57_l5 : LevelN true n57_T 5 n57_d5 := n57_l5_0
def n57_x5 := toC16 n57_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len5 : 1 = n57_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_L : LowN true n57_R n57_T 6 :=
  lowSearch n57_B n57_l5 (by decide +kernel)

def n59_T : Nat := 0x3ac03ac03ac03ac
def n59_R : List Nat := [0,1,2,3]
def n59_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_B : baseOK n59_T n59_R n59_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s0 : SliceProp true n59_R n59_T (0x5555,4,[1,3,2],false) :=
  mkSlice (w := 0) n59_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s1 : SliceProp true n59_R n59_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n59_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s2 : SliceProp true n59_R n59_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n59_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s3 : SliceProp true n59_R n59_T (0xff,3,[0,1,2],false) :=
  mkSlice (w := 0) n59_B n32_B n32_L (by decide +kernel)
def n59_Z : List SliceD := [(0x5555,4,[1,3,2],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false),(0xff,3,[0,1,2],false)]
theorem n59_Z_ok : ∀ s ∈ n59_Z, SliceProp true n59_R n59_T s := by
  simp only [n59_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n59_s0
  · exact n59_s1
  · exact n59_s2
  · exact n59_s3
def n59_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(1,[]),(2,[]),(1,[(1,0,1)]),(0,[(1,0,2),(1,1,2)]),(0,[(1,1,2)])]
def n59_t : Tabs := (n59_C.map (mkCut true n59_Z),[],[[]],[2,3,5,7,8,9],[0,1,4,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_tp : TabsP true n59_R n59_T n59_t :=
  mkTabsP (cutsGood n59_Z_ok (by decide +kernel)) (by decide +kernel)
def n59_PM : List Nat := [4,8,32,0x80,0x100,0x200]
def n59_QM : List Nat := [1,2,16,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n59_C16 := toC16 n59_t.cuts
def n59_K16 := toC16 (n59_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_cfg : DagCfg true n59_R n59_T n59_E n59_t 9 9 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n59_PM n59_QM n59_C16 n59_K16 := mkDagCfg n59_B n59_tp (by decide +kernel)
def n59_d3_0 : List (List Nat) := [[w93,w164,w168,w193],[w26,w93,w164,w168],[w93,w124,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l3_0 : LevelN true n59_T 3 n59_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x1b7]) n59_cfg (LevelN_nil true n59_T 2) rfl rfl (by decide +kernel)
def n59_d3 : List (List Nat) := n59_d3_0
theorem n59_l3 : LevelN true n59_T 3 n59_d3 := n59_l3_0
def n59_x3 := toC16 n59_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len3 : 3 = n59_d3.length := by decide +kernel
def n59_d4_0 : List (List Nat) := [[w93,w151,w164,w168],[w93,w118,w151,w168,w193],[w26,w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l4_0 : LevelN true n59_T 4 n59_d4_0 :=
  levelStep_fast (nl := 3) (nx := n59_x3) (hintWords 16 16 [0x408a953266266222,0xa5b409]) n59_cfg n59_l3 n59_len3 rfl (by decide +kernel)
def n59_d4 : List (List Nat) := n59_d4_0
theorem n59_l4 : LevelN true n59_T 4 n59_d4 := n59_l4_0
def n59_x4 := toC16 n59_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len4 : 3 = n59_d4.length := by decide +kernel
def n59_d5_0 : List (List Nat) := [[w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l5_0 : LevelN true n59_T 5 n59_d5_0 :=
  levelStep_fast (nl := 3) (nx := n59_x4) (hintWords 16 16 [0x1004014000000000,0x1ba11551555955]) n59_cfg n59_l4 n59_len4 rfl (by decide +kernel)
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

def n70_T : Nat := 0x7a007a007a007a0
def n70_R : List Nat := [0,1,2,3]
def n70_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_B : baseOK n70_T n70_R n70_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_s0 : SliceProp true n70_R n70_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n70_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_s1 : SliceProp true n70_R n70_T (0xcccc,5,[0,2,3],false) :=
  mkSlice (w := 2) n70_B n48_B n48_L (by decide +kernel)
def n70_Z : List SliceD := [(0xaaaa,4,[2,1,3],false),(0xcccc,5,[0,2,3],false)]
theorem n70_Z_ok : ∀ s ∈ n70_Z, SliceProp true n70_R n70_T s := by
  simp only [n70_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n70_s0
  · exact n70_s1
def n70_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(0,1,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(1,[(3,1,2)])]
def n70_t : Tabs := (n70_C.map (mkCut true n70_Z),[],[],[5,7,8,9,10],[0,1,2,3,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_tp : TabsP true n70_R n70_T n70_t :=
  mkTabsP (cutsGood n70_Z_ok (by decide +kernel)) (by decide +kernel)
def n70_PM : List Nat := [32,0x80,0x100,0x200,0x400]
def n70_QM : List Nat := [1,2,4,8,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n70_C16 := toC16 n70_t.cuts
def n70_K16 := toC16 (n70_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_cfg : DagCfg true n70_R n70_T n70_E n70_t 6 6 2047 5 11 2048 0x100200400801 0x7fffffffffffff n70_PM n70_QM n70_C16 n70_K16 := mkDagCfg n70_B n70_tp (by decide +kernel)
def n70_d5_0 : List (List Nat) := [[w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_l5_0 : LevelN true n70_T 5 n70_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x1249240000000000,0x58d1249]) n70_cfg (LevelN_nil true n70_T 4) rfl rfl (by decide +kernel)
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

def n84_T : Nat := 0x3e3e3e3e3e3e3e3e
def n84_R : List Nat := [0,1,2]
def n84_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_B : baseOK n84_T n84_R n84_E = true := by decide +kernel
def n84_Z : List SliceD := []
theorem n84_Z_ok : ∀ s ∈ n84_Z, SliceProp true n84_R n84_T s := by simp [n84_Z]
def n84_C : List (Nat × List (Nat × Nat × Nat)) := []
def n84_t : Tabs := (n84_C.map (mkCut true n84_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_tp : TabsP true n84_R n84_T n84_t :=
  mkTabsP (cutsGood n84_Z_ok (by decide +kernel)) (by decide +kernel)
def n84_PM : List Nat := [2,4,8,16,32]
def n84_QM : List Nat := [1,64,0x80]
def n84_C16 := toC16 n84_t.cuts
def n84_K16 := toC16 (n84_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_cfg : DagCfg true n84_R n84_T n84_E n84_t 0 0 7 5 3 8 0x1249 0x7fff n84_PM n84_QM n84_C16 n84_K16 := mkDagCfg n84_B n84_tp (by decide +kernel)
def n84_d1_0 : List (List Nat) := [[w118,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l1_0 : LevelN true n84_T 1 n84_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n84_cfg (LevelN_nil true n84_T 0) rfl rfl (by decide +kernel)
def n84_d1 : List (List Nat) := n84_d1_0
theorem n84_l1 : LevelN true n84_T 1 n84_d1 := n84_l1_0
def n84_x1 := toC16 n84_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_len1 : 1 = n84_d1.length := by decide +kernel
def n84_d2_0 : List (List Nat) := [[w118,w140,w151],[w37,w118,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l2_0 : LevelN true n84_T 2 n84_d2_0 :=
  levelStep_fast (nl := 1) (nx := n84_x1) (hintWords 2 64 [1]) n84_cfg n84_l1 n84_len1 rfl (by decide +kernel)
def n84_d2 : List (List Nat) := n84_d2_0
theorem n84_l2 : LevelN true n84_T 2 n84_d2 := n84_l2_0
def n84_x2 := toC16 n84_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_len2 : 2 = n84_d2.length := by decide +kernel
def n84_d3_0 : List (List Nat) := [[w93,w118,w151]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l3_0 : LevelN true n84_T 3 n84_d3_0 :=
  levelStep_fast (nl := 2) (nx := n84_x2) (hintWords 4 32 [0x6c]) n84_cfg n84_l2 n84_len2 rfl (by decide +kernel)
def n84_d3 : List (List Nat) := n84_d3_0
theorem n84_l3 : LevelN true n84_T 3 n84_d3 := n84_l3_0
def n84_x3 := toC16 n84_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_len3 : 1 = n84_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_L : LowN true n84_R n84_T 4 :=
  lowSearch n84_B n84_l3 (by decide +kernel)

def n85_T : Nat := 0x1efa1efa1efa1efa
def n85_R : List Nat := [0,1,2,3]
def n85_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_B : baseOK n85_T n85_R n85_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_s0 : SliceProp true n85_R n85_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n85_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_s1 : SliceProp true n85_R n85_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n85_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_s2 : SliceProp true n85_R n85_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n85_B n84_B n84_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_s3 : SliceProp true n85_R n85_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n85_B n16_B n16_L (by decide +kernel)
def n85_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xff00,4,[0,1,2],false)]
theorem n85_Z_ok : ∀ s ∈ n85_Z, SliceProp true n85_R n85_T s := by
  simp only [n85_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n85_s0
  · exact n85_s1
  · exact n85_s2
  · exact n85_s3
def n85_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(3,[])]
def n85_t : Tabs := (n85_C.map (mkCut true n85_Z),[],[],[1,3,4,5,6,7,9,10,11,12],[0,2,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_tp : TabsP true n85_R n85_T n85_t :=
  mkTabsP (cutsGood n85_Z_ok (by decide +kernel)) (by decide +kernel)
def n85_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800,0x1000]
def n85_QM : List Nat := [1,4,0x100,0x2000,0x4000,0x8000]
def n85_C16 := toC16 n85_t.cuts
def n85_K16 := toC16 (n85_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_cfg : DagCfg true n85_R n85_T n85_E n85_t 4 4 63 10 6 64 0x41041041041041 0xfffffffffffffff n85_PM n85_QM n85_C16 n85_K16 := mkDagCfg n85_B n85_tp (by decide +kernel)
def n85_d5_0 : List (List Nat) := [[w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_l5_0 : LevelN true n85_T 5 n85_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xff40000ffaa010]) n85_cfg (LevelN_nil true n85_T 4) rfl rfl (by decide +kernel)
def n85_d5 : List (List Nat) := n85_d5_0
theorem n85_l5 : LevelN true n85_T 5 n85_d5 := n85_l5_0
def n85_x5 := toC16 n85_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_len5 : 1 = n85_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_L : LowN true n85_R n85_T 6 :=
  lowSearch n85_B n85_l5 (by decide +kernel)

def n86_T : Nat := 0xefa0efa0efa0efa
def n86_R : List Nat := [0,1,2,3]
def n86_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n86_B : baseOK n86_T n86_R n86_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n86_s0 : SliceProp true n86_R n86_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n86_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n86_s1 : SliceProp true n86_R n86_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n86_B n84_B n84_L (by decide +kernel)
def n86_Z : List SliceD := [(0x3333,3,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
theorem n86_Z_ok : ∀ s ∈ n86_Z, SliceProp true n86_R n86_T s := by
  simp only [n86_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n86_s0
  · exact n86_s1
def n86_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(1,0,1)]),(1,[(2,0,1)])]
def n86_t : Tabs := (n86_C.map (mkCut true n86_Z),[],[],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n86_tp : TabsP true n86_R n86_T n86_t :=
  mkTabsP (cutsGood n86_Z_ok (by decide +kernel)) (by decide +kernel)
def n86_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800]
def n86_QM : List Nat := [1,4,0x100,0x1000,0x2000,0x4000,0x8000]
def n86_C16 := toC16 n86_t.cuts
def n86_K16 := toC16 (n86_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n86_cfg : DagCfg true n86_R n86_T n86_E n86_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n86_PM n86_QM n86_C16 n86_K16 := mkDagCfg n86_B n86_tp (by decide +kernel)
def n86_d4_0 : List (List Nat) := [[w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n86_l4_0 : LevelN true n86_T 4 n86_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x14e4]) n86_cfg (LevelN_nil true n86_T 3) rfl rfl (by decide +kernel)
def n86_d4 : List (List Nat) := n86_d4_0
theorem n86_l4 : LevelN true n86_T 4 n86_d4 := n86_l4_0
def n86_x4 := toC16 n86_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n86_len4 : 1 = n86_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n86_L : LowN true n86_R n86_T 5 :=
  lowSearch n86_B n86_l4 (by decide +kernel)

def n87_T : Nat := 0x1eeffaa01eeffaa
def n87_R : List Nat := [0,1,2,3,4]
def n87_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,24,28),(3,0,8),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n87_B : baseOK n87_T n87_R n87_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n87_s0 : SliceProp true n87_R n87_T (0x33333333,5,[0,2,3,4],false) :=
  mkSlice (w := 0) n87_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n87_s1 : SliceProp true n87_R n87_T (0xf0f0f0f,6,[0,1,3,4],false) :=
  mkSlice (w := 0) n87_B n85_B n85_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n87_s2 : SliceProp true n87_R n87_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n87_B n86_B n86_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n87_s3 : SliceProp true n87_R n87_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n87_B n17_B n17_L (by decide +kernel)
def n87_Z : List SliceD := [(0x33333333,5,[0,2,3,4],false),(0xf0f0f0f,6,[0,1,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n87_Z_ok : ∀ s ∈ n87_Z, SliceProp true n87_R n87_T s := by
  simp only [n87_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n87_s0
  · exact n87_s1
  · exact n87_s2
  · exact n87_s3
def n87_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,1)]),(2,[]),(1,[]),(1,[(0,0,2)]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[(3,0,2)]),(3,[])]
def n87_t : Tabs := (n87_C.map (mkCut true n87_Z),[],[],[1,3,5,7,8,9,10,11,12,13,14,15,17,18,19,21,22,23,24],[0,2,4,6,16,20,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n87_tp : TabsP true n87_R n87_T n87_t :=
  mkTabsP (cutsGood n87_Z_ok (by decide +kernel)) (by decide +kernel)
def n87_PM : List Nat := [2,8,32,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x1000000]
def n87_QM : List Nat := [1,4,16,64,0x10000,0x100000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n87_C16 := toC16 n87_t.cuts
def n87_K16 := toC16 (n87_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n87_cfg : DagCfg true n87_R n87_T n87_E n87_t 9 9 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n87_PM n87_QM n87_C16 n87_K16 := mkDagCfg n87_B n87_tp (by decide +kernel)
def n87_d6_0 : List (List Nat) := [[w93,w118,w151,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n87_l6_0 : LevelN true n87_T 6 n87_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x7654322222000100,0x8888,0x8888882222328000,0x8888]) n87_cfg (LevelN_nil true n87_T 5) rfl rfl (by decide +kernel)
def n87_d6 : List (List Nat) := n87_d6_0
theorem n87_l6 : LevelN true n87_T 6 n87_d6 := n87_l6_0
def n87_x6 := toC16 n87_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n87_len6 : 1 = n87_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n87_L : LowN true n87_R n87_T 7 :=
  lowSearch n87_B n87_l6 (by decide +kernel)

def n89_T : Nat := 0xfa020000fa020
def n89_R : List Nat := [0,1,2,3,4]
def n89_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,7,15),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_B : baseOK n89_T n89_R n89_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_s0 : SliceProp true n89_R n89_T (0x33333333,5,[0,2,3,4],false) :=
  mkSlice (w := 0) n89_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_s1 : SliceProp true n89_R n89_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n89_B n57_B n57_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_s2 : SliceProp true n89_R n89_T (0xff00ff,5,[0,4,1,2],false) :=
  mkSlice (w := 0) n89_B n8_B n8_L (by decide +kernel)
def n89_Z : List SliceD := [(0x33333333,5,[0,2,3,4],false),(0xcccccccc,6,[0,2,3,4],false),(0xff00ff,5,[0,4,1,2],false)]
theorem n89_Z_ok : ∀ s ∈ n89_Z, SliceProp true n89_R n89_T s := by
  simp only [n89_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n89_s0
  · exact n89_s1
  · exact n89_s2
def n89_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(0,0,1)]),(1,[(1,0,1)]),(1,[(2,0,1)]),(1,[(3,0,1)]),(2,[]),(1,[(0,0,3)]),(1,[(1,0,3)]),(1,[(2,0,3)]),(1,[(3,0,3)]),(1,[(0,1,3)]),(1,[(1,1,3)]),(1,[(2,1,3)]),(1,[(3,1,3)])]
def n89_t : Tabs := (n89_C.map (mkCut true n89_Z),[],[],[5,13,15,16,17,18,19],[0,1,2,3,4,6,7,8,9,10,11,12,14,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_tp : TabsP true n89_R n89_T n89_t :=
  mkTabsP (cutsGood n89_Z_ok (by decide +kernel)) (by decide +kernel)
def n89_PM : List Nat := [32,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000]
def n89_QM : List Nat := [1,2,4,8,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x4000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n89_C16 := toC16 n89_t.cuts
def n89_K16 := toC16 (n89_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_cfg : DagCfg true n89_R n89_T n89_E n89_t 15 15 33554431 7 25 33554432 0x40000020000010000008000004000002000001 0x7fffffffffffffffffffffffffffffffffffffffffff n89_PM n89_QM n89_C16 n89_K16 := mkDagCfg n89_B n89_tp (by decide +kernel)
def n89_d6_0 : List (List Nat) := [[w93,w118,w151,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_l6_0 : LevelN true n89_T 6 n89_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x6666554322010000,0x600100000a99887,0xedcb666600010000,0x6666]) n89_cfg (LevelN_nil true n89_T 5) rfl rfl (by decide +kernel)
def n89_d6 : List (List Nat) := n89_d6_0
theorem n89_l6 : LevelN true n89_T 6 n89_d6 := n89_l6_0
def n89_x6 := toC16 n89_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_len6 : 1 = n89_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_L : LowN true n89_R n89_T 7 :=
  lowSearch n89_B n89_l6 (by decide +kernel)

def n99_T : Nat := 0x1ff000001ff000
def n99_R : List Nat := [0,1,2,3,4]
def n99_E : List (Nat × Nat × Nat) := [(0,20,21),(1,20,22),(2,8,12),(3,4,12),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_B : baseOK n99_T n99_R n99_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_s0 : SliceProp true n99_R n99_T (0x55555555,6,[2,1,3,4],false) :=
  mkSlice (w := 0) n99_B n70_B n70_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_s1 : SliceProp true n99_R n99_T (0xf0f0f0f0,5,[3,0,1,4],false) :=
  mkSlice (w := 4) n99_B n24_B n24_L (by decide +kernel)
def n99_Z : List SliceD := [(0x55555555,6,[2,1,3,4],false),(0xf0f0f0f0,5,[3,0,1,4],false)]
theorem n99_Z_ok : ∀ s ∈ n99_Z, SliceProp true n99_R n99_T s := by
  simp only [n99_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n99_s0
  · exact n99_s1
def n99_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)])]
def n99_t : Tabs := (n99_C.map (mkCut true n99_Z),[],[],[12,13,14,15,16,17,18,19,20],[0,1,2,3,4,5,6,7,8,9,10,11,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_tp : TabsP true n99_R n99_T n99_t :=
  mkTabsP (cutsGood n99_Z_ok (by decide +kernel)) (by decide +kernel)
def n99_PM : List Nat := [0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000]
def n99_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n99_C16 := toC16 n99_t.cuts
def n99_K16 := toC16 (n99_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_cfg : DagCfg true n99_R n99_T n99_E n99_t 14 14 8388607 9 23 8388608 0x10000020000040000080000100000200000400000800001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff n99_PM n99_QM n99_C16 n99_K16 := mkDagCfg n99_B n99_tp (by decide +kernel)
def n99_d6_0 : List (List Nat) := [[w93,w118,w151,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_l6_0 : LevelN true n99_T 6 n99_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x1000000111111111,0x11111111111,0x9987665443320,0xdcba00000]) n99_cfg (LevelN_nil true n99_T 5) rfl rfl (by decide +kernel)
def n99_d6 : List (List Nat) := n99_d6_0
theorem n99_l6 : LevelN true n99_T 6 n99_d6 := n99_l6_0
def n99_x6 := toC16 n99_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_len6 : 1 = n99_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_L : LowN true n99_R n99_T 7 :=
  lowSearch n99_B n99_l6 (by decide +kernel)

def n100_T : Nat := 0x780078007800780
def n100_R : List Nat := [0,1,2,3]
def n100_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_B : baseOK n100_T n100_R n100_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s0 : SliceProp true n100_R n100_T (0xaaaa,5,[1,2,3],false) :=
  mkSlice (w := 1) n100_B n48_B n48_L (by decide +kernel)
def n100_Z : List SliceD := [(0xaaaa,5,[1,2,3],false)]
theorem n100_Z_ok : ∀ s ∈ n100_Z, SliceProp true n100_R n100_T s := by
  simp only [n100_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n100_s0
def n100_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n100_t : Tabs := (n100_C.map (mkCut true n100_Z),[],[],[7,8,9,10],[0,1,2,3,4,5,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_tp : TabsP true n100_R n100_T n100_t :=
  mkTabsP (cutsGood n100_Z_ok (by decide +kernel)) (by decide +kernel)
def n100_PM : List Nat := [0x80,0x100,0x200,0x400]
def n100_QM : List Nat := [1,2,4,8,16,32,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n100_C16 := toC16 n100_t.cuts
def n100_K16 := toC16 (n100_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_cfg : DagCfg true n100_R n100_T n100_E n100_t 13 13 4095 4 12 4096 0x1001001001 0xffffffffffff n100_PM n100_QM n100_C16 n100_K16 := mkDagCfg n100_B n100_tp (by decide +kernel)
def n100_d5_0 : List (List Nat) := [[w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l5_0 : LevelN true n100_T 5 n100_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0,0xcba9876543210]) n100_cfg (LevelN_nil true n100_T 4) rfl rfl (by decide +kernel)
def n100_d5 : List (List Nat) := n100_d5_0
theorem n100_l5 : LevelN true n100_T 5 n100_d5 := n100_l5_0
def n100_x5 := toC16 n100_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_len5 : 1 = n100_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_L : LowN true n100_R n100_T 6 :=
  lowSearch n100_B n100_l5 (by decide +kernel)

def n101_T : Nat := 0x78a078a078a078a
def n101_R : List Nat := [0,1,2,3]
def n101_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_B : baseOK n101_T n101_R n101_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_s0 : SliceProp true n101_R n101_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n101_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_s1 : SliceProp true n101_R n101_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n101_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_s2 : SliceProp true n101_R n101_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n101_B n43_B n43_L (by decide +kernel)
def n101_Z : List SliceD := [(0xaaaa,3,[3,2,1],true),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,3,1],false)]
theorem n101_Z_ok : ∀ s ∈ n101_Z, SliceProp true n101_R n101_T s := by
  simp only [n101_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n101_s0
  · exact n101_s1
  · exact n101_s2
def n101_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,0,2)]),(2,[])]
def n101_t : Tabs := (n101_C.map (mkCut true n101_Z),[],[[]],[1,3,7,8,9,10],[0,2,4,5,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_tp : TabsP true n101_R n101_T n101_t :=
  mkTabsP (cutsGood n101_Z_ok (by decide +kernel)) (by decide +kernel)
def n101_PM : List Nat := [2,8,0x80,0x100,0x200,0x400]
def n101_QM : List Nat := [1,4,16,32,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n101_C16 := toC16 n101_t.cuts
def n101_K16 := toC16 (n101_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_cfg : DagCfg true n101_R n101_T n101_E n101_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n101_PM n101_QM n101_C16 n101_K16 := mkDagCfg n101_B n101_tp (by decide +kernel)
def n101_d3_0 : List (List Nat) := [[w79,w93,w155,w168],[w16,w79,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l3_0 : LevelN true n101_T 3 n101_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n101_cfg (LevelN_nil true n101_T 2) rfl rfl (by decide +kernel)
def n101_d3 : List (List Nat) := n101_d3_0
theorem n101_l3 : LevelN true n101_T 3 n101_d3 := n101_l3_0
def n101_x3 := toC16 n101_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_len3 : 2 = n101_d3.length := by decide +kernel
def n101_d4_0 : List (List Nat) := [[w79,w93,w151,w168],[w91,w93,w118,w151,w168],[w16,w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l4_0 : LevelN true n101_T 4 n101_d4_0 :=
  levelStep_fast (nl := 2) (nx := n101_x3) (hintWords 8 21 [0x5a10501]) n101_cfg n101_l3 n101_len3 rfl (by decide +kernel)
def n101_d4 : List (List Nat) := n101_d4_0
theorem n101_l4 : LevelN true n101_T 4 n101_d4 := n101_l4_0
def n101_x4 := toC16 n101_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_len4 : 3 = n101_d4.length := by decide +kernel
def n101_d5_0 : List (List Nat) := [[w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l5_0 : LevelN true n101_T 5 n101_d5_0 :=
  levelStep_fast (nl := 3) (nx := n101_x4) (hintWords 8 21 [0x125b6c61430c1221,0x36d9]) n101_cfg n101_l4 n101_len4 rfl (by decide +kernel)
def n101_d5 : List (List Nat) := n101_d5_0
theorem n101_l5 : LevelN true n101_T 5 n101_d5 := n101_l5_0
def n101_x5 := toC16 n101_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_len5 : 1 = n101_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_L : LowN true n101_R n101_T 6 :=
  lowSearch n101_B n101_l5 (by decide +kernel)

def n102_T : Nat := 0x1ea01ea01ea01ea
def n102_R : List Nat := [0,1,2,3]
def n102_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_B : baseOK n102_T n102_R n102_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_s0 : SliceProp true n102_R n102_T (0x5555,5,[1,2,3],false) :=
  mkSlice (w := 0) n102_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_s1 : SliceProp true n102_R n102_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n102_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_s2 : SliceProp true n102_R n102_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n102_B n3_B n3_L (by decide +kernel)
def n102_Z : List SliceD := [(0x5555,5,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false)]
theorem n102_Z_ok : ∀ s ∈ n102_Z, SliceProp true n102_R n102_T s := by
  simp only [n102_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n102_s0
  · exact n102_s1
  · exact n102_s2
def n102_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(0,[(1,0,1)]),(1,[(0,1,2),(1,0,3)]),(1,[(0,1,2)]),(2,[(3,1,2)]),(1,[(3,1,2)]),(0,[(1,0,2)]),(0,[(1,0,2),(3,1,3)]),(0,[(3,1,2)])]
def n102_t : Tabs := (n102_C.map (mkCut true n102_Z),[],[[],[1]],[1,3,5,6,7,8],[0,2,4,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_tp : TabsP true n102_R n102_T n102_t :=
  mkTabsP (cutsGood n102_Z_ok (by decide +kernel)) (by decide +kernel)
def n102_PM : List Nat := [2,8,32,64,0x80,0x100]
def n102_QM : List Nat := [1,4,16,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n102_C16 := toC16 n102_t.cuts
def n102_K16 := toC16 (n102_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_cfg : DagCfg true n102_R n102_T n102_E n102_t 11 11 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n102_PM n102_QM n102_C16 n102_K16 := mkDagCfg n102_B n102_tp (by decide +kernel)
def n102_d3_0 : List (List Nat) := [[w118,w151,w165,w168],[w118,w157,w168,w188]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_l3_0 : LevelN true n102_T 3 n102_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [52]) n102_cfg (LevelN_nil true n102_T 2) rfl rfl (by decide +kernel)
def n102_d3 : List (List Nat) := n102_d3_0
theorem n102_l3 : LevelN true n102_T 3 n102_d3 := n102_l3_0
def n102_x3 := toC16 n102_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_len3 : 2 = n102_d3.length := by decide +kernel
def n102_d4_0 : List (List Nat) := [[w93,w118,w164,w168,w193],[w93,w118,w151,w159,w168],[w93,w118,w151,w168,w195],[w31,w93,w118,w151,w168],[w36,w93,w118,w151,w168],[w42,w93,w118,w168,w193],[w93,w107,w151,w168,w193],[w44,w93,w118,w151,w168],[w44,w93,w118,w168,w188],[w44,w93,w118,w168],[w93,w118,w127,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_l4_0 : LevelN true n102_T 4 n102_d4_0 :=
  levelStep_fast (nl := 2) (nx := n102_x3) (hintWords 16 16 [0x576e707760251b00,0x77999]) n102_cfg n102_l3 n102_len3 rfl (by decide +kernel)
def n102_d4 : List (List Nat) := n102_d4_0
theorem n102_l4 : LevelN true n102_T 4 n102_d4 := n102_l4_0
def n102_x4 := toC16 n102_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_len4 : 11 = n102_d4.length := by decide +kernel
def n102_d5_0 : List (List Nat) := [[w93,w118,w151,w164,w168],[w93,w118,w151,w168,w188],[w42,w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_l5_0 : LevelN true n102_T 5 n102_d5_0 :=
  levelStep_fast (nl := 11) (nx := n102_x4) (hintWords 32 12 [0x1846110c03,0x7358258000b0802,0x2c80a0284010f,0x9c84d1705b06c00,0x801f50054a08014,0x140473894a50842,2]) n102_cfg n102_l4 n102_len4 rfl (by decide +kernel)
def n102_d5 : List (List Nat) := n102_d5_0
theorem n102_l5 : LevelN true n102_T 5 n102_d5 := n102_l5_0
def n102_x5 := toC16 n102_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_len5 : 3 = n102_d5.length := by decide +kernel
def n102_d6_0 : List (List Nat) := [[w93,w118,w151,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_l6_0 : LevelN true n102_T 6 n102_d6_0 :=
  levelStep_fast (nl := 3) (nx := n102_x5) (hintWords 32 12 [0x88210882008420,0x801801016008421,0x689e2]) n102_cfg n102_l5 n102_len5 rfl (by decide +kernel)
def n102_d6 : List (List Nat) := n102_d6_0
theorem n102_l6 : LevelN true n102_T 6 n102_d6 := n102_l6_0
def n102_x6 := toC16 n102_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_len6 : 1 = n102_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_L : LowN true n102_R n102_T 7 :=
  lowSearch n102_B n102_l6 (by decide +kernel)

def n103_T : Nat := 0x1fe0aa001fe0aa
def n103_R : List Nat := [0,1,2,3,4]
def n103_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,9,13),(3,1,9),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_B : baseOK n103_T n103_R n103_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s0 : SliceProp true n103_R n103_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n103_B n100_B n100_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s1 : SliceProp true n103_R n103_T (0x33333333,6,[0,2,3,4],false) :=
  mkSlice (w := 0) n103_B n101_B n101_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s2 : SliceProp true n103_R n103_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n103_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s3 : SliceProp true n103_R n103_T (0xf0f0f0f0,7,[0,1,3,4],false) :=
  mkSlice (w := 4) n103_B n102_B n102_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s4 : SliceProp true n103_R n103_T (0xff00ff,5,[0,1,4,2],false) :=
  mkSlice (w := 0) n103_B n46_B n46_L (by decide +kernel)
def n103_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0x33333333,6,[0,2,3,4],false),(0xcccccccc,6,[0,2,3,4],false),(0xf0f0f0f0,7,[0,1,3,4],false),(0xff00ff,5,[0,1,4,2],false)]
theorem n103_Z_ok : ∀ s ∈ n103_Z, SliceProp true n103_R n103_T s := by
  simp only [n103_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n103_s0
  · exact n103_s1
  · exact n103_s2
  · exact n103_s3
  · exact n103_s4
def n103_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(4,[]),(2,[]),(1,[]),(3,[]),(3,[(1,2,3)]),(3,[(3,2,3)])]
def n103_t : Tabs := (n103_C.map (mkCut true n103_Z),[],[],[1,3,5,7,13,14,15,16,17,18,19,20],[0,2,4,6,8,9,10,11,12,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_tp : TabsP true n103_R n103_T n103_t :=
  mkTabsP (cutsGood n103_Z_ok (by decide +kernel)) (by decide +kernel)
def n103_PM : List Nat := [2,8,32,0x80,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000]
def n103_QM : List Nat := [1,4,16,64,0x100,0x200,0x400,0x800,0x1000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n103_C16 := toC16 n103_t.cuts
def n103_K16 := toC16 (n103_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_cfg : DagCfg true n103_R n103_T n103_E n103_t 7 7 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n103_PM n103_QM n103_C16 n103_K16 := mkDagCfg n103_B n103_tp (by decide +kernel)
def n103_d7_0 : List (List Nat) := [[w93,w118,w151,w168,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l7_0 : LevelN true n103_T 7 n103_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x2680008040000000,0x5324864292452292,49]) n103_cfg (LevelN_nil true n103_T 6) rfl rfl (by decide +kernel)
def n103_d7 : List (List Nat) := n103_d7_0
theorem n103_l7 : LevelN true n103_T 7 n103_d7 := n103_l7_0
def n103_x7 := toC16 n103_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_len7 : 1 = n103_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_L : LowN true n103_R n103_T 8 :=
  lowSearch n103_B n103_l7 (by decide +kernel)

def n104_T : Nat := 0x2220223c7744774c
def n104_R : List Nat := [0,1,2,3,4,5]
def n104_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,0,8),(4,3,19),(5,4,36)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_B : baseOK n104_T n104_R n104_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s0 : SliceProp true n104_R n104_T (0x5555555555555555,8,[1,2,3,4,5],false) :=
  mkSlice (w := 0) n104_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s1 : SliceProp true n104_R n104_T (0xf0f0f0f0f0f0f0f0,8,[3,4,0,5,1],false) :=
  mkSlice (w := 4) n104_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s2 : SliceProp true n104_R n104_T (0xf0000000f00,3,[1,5,0],true) :=
  mkSlice (w := 8) n104_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s3 : SliceProp true n104_R n104_T (0x1111111111111111,5,[2,3,4,5],false) :=
  mkSlice (w := 0) n104_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s4 : SliceProp true n104_R n104_T (0x505050505050505,4,[1,3,4,5],false) :=
  mkSlice (w := 0) n104_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s5 : SliceProp true n104_R n104_T (0xa0a0a0a,4,[3,4,1],false) :=
  mkSlice (w := 1) n104_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s6 : SliceProp true n104_R n104_T (0x5050505050505050,5,[1,3,4,5],false) :=
  mkSlice (w := 4) n104_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s7 : SliceProp true n104_R n104_T (0x55005500550055,6,[1,2,4,5],false) :=
  mkSlice (w := 0) n104_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s8 : SliceProp true n104_R n104_T (0xaa00aa00aa00aa,5,[5,2,4,1],false) :=
  mkSlice (w := 1) n104_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s9 : SliceProp true n104_R n104_T (0x555500005555,6,[1,2,3,5],false) :=
  mkSlice (w := 0) n104_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s10 : SliceProp true n104_R n104_T (0xaaaa0000aaaa,6,[5,3,2,1],false) :=
  mkSlice (w := 1) n104_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s11 : SliceProp true n104_R n104_T (0xaaaaaaaa55555555,7,[3,2,4,1,0],false) :=
  mkEqSlice (src := 0) (dst := 5) n104_B n87_B n87_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s12 : SliceProp true n104_R n104_T (0xaaaaaaaa,5,[3,2,4,1],false) :=
  mkSlice (w := 1) n104_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s13 : SliceProp true n104_R n104_T (0x5555555500000000,5,[1,2,3,4],false) :=
  mkSlice (w := 32) n104_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s14 : SliceProp true n104_R n104_T (0xaaaaaaaa00000000,5,[2,3,4,1],false) :=
  mkSlice (w := 33) n104_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s15 : SliceProp true n104_R n104_T (0x3030303030303030,5,[0,3,4,5],false) :=
  mkSlice (w := 4) n104_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s16 : SliceProp true n104_R n104_T (0xcc33cc33cc33cc33,7,[2,4,5,0,1],false) :=
  mkEqSlice (src := 1) (dst := 3) n104_B n89_B n89_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s17 : SliceProp true n104_R n104_T (0x333300003333,5,[0,2,3,5],false) :=
  mkSlice (w := 0) n104_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s18 : SliceProp true n104_R n104_T (0x3333000033330000,4,[0,3,2,5],false) :=
  mkSlice (w := 16) n104_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s19 : SliceProp true n104_R n104_T (0x3333333300000000,4,[0,2,3,4],false) :=
  mkSlice (w := 32) n104_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s20 : SliceProp true n104_R n104_T (0xf000f000f000f0,6,[4,5,0,1],false) :=
  mkSlice (w := 4) n104_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s21 : SliceProp true n104_R n104_T (0xf0000000f000,3,[1,5,0],true) :=
  mkSlice (w := 12) n104_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s22 : SliceProp true n104_R n104_T (0xf0f00000f0f,6,[0,5,1,3],false) :=
  mkSlice (w := 0) n104_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s23 : SliceProp true n104_R n104_T (0xf0f00000f0f0000,5,[3,0,5,1],false) :=
  mkSlice (w := 16) n104_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s24 : SliceProp true n104_R n104_T (0xf0f00000f0f00000,6,[3,0,5,1],false) :=
  mkSlice (w := 20) n104_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s25 : SliceProp true n104_R n104_T (0xf0f0f0f,5,[3,4,1,0],false) :=
  mkSlice (w := 0) n104_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s26 : SliceProp true n104_R n104_T (0xf0f0,3,[3,1,0],false) :=
  mkSlice (w := 4) n104_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s27 : SliceProp true n104_R n104_T (0xf0f0f0f00000000,5,[0,3,4,1],false) :=
  mkSlice (w := 32) n104_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s28 : SliceProp true n104_R n104_T (0xff000000ff,6,[5,0,1,2],false) :=
  mkSlice (w := 0) n104_B n56_B n56_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s29 : SliceProp true n104_R n104_T (0xff000000ff0000,6,[2,0,5,1],false) :=
  mkSlice (w := 16) n104_B n57_B n57_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s30 : SliceProp true n104_R n104_T (0xf0000000f000000,3,[1,5,0],true) :=
  mkSlice (w := 24) n104_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s31 : SliceProp true n104_R n104_T (0xff00ff0000ff00ff,7,[2,4,0,3,1],false) :=
  mkEqSlice (src := 3) (dst := 5) n104_B n99_B n99_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s32 : SliceProp true n104_R n104_T (0xff00ff00000000,6,[0,2,4,1],false) :=
  mkSlice (w := 32) n104_B n55_B n55_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s33 : SliceProp true n104_R n104_T (0xffff00000000ffff,8,[3,2,0,4,1],false) :=
  mkEqSlice (src := 4) (dst := 5) n104_B n103_B n103_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s34 : SliceProp true n104_R n104_T (0xffff,5,[3,2,1,0],false) :=
  mkSlice (w := 0) n104_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s35 : SliceProp true n104_R n104_T (0xf0f0000,3,[3,1,0],false) :=
  mkSlice (w := 16) n104_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s36 : SliceProp true n104_R n104_T (0xffff00000000,6,[0,2,3,1],false) :=
  mkSlice (w := 32) n104_B n59_B n59_L (by decide +kernel)
def n104_Z : List SliceD := [(0x5555555555555555,8,[1,2,3,4,5],false),(0xf0f0f0f0f0f0f0f0,8,[3,4,0,5,1],false),(0xf0000000f00,3,[1,5,0],true),(0x1111111111111111,5,[2,3,4,5],false),(0x505050505050505,4,[1,3,4,5],false),(0xa0a0a0a,4,[3,4,1],false),(0x5050505050505050,5,[1,3,4,5],false),(0x55005500550055,6,[1,2,4,5],false),(0xaa00aa00aa00aa,5,[5,2,4,1],false),(0x555500005555,6,[1,2,3,5],false),(0xaaaa0000aaaa,6,[5,3,2,1],false),(0xaaaaaaaa55555555,7,[3,2,4,1,0],false),(0xaaaaaaaa,5,[3,2,4,1],false),(0x5555555500000000,5,[1,2,3,4],false),(0xaaaaaaaa00000000,5,[2,3,4,1],false),(0x3030303030303030,5,[0,3,4,5],false),(0xcc33cc33cc33cc33,7,[2,4,5,0,1],false),(0x333300003333,5,[0,2,3,5],false),(0x3333000033330000,4,[0,3,2,5],false),(0x3333333300000000,4,[0,2,3,4],false),(0xf000f000f000f0,6,[4,5,0,1],false),(0xf0000000f000,3,[1,5,0],true),(0xf0f00000f0f,6,[0,5,1,3],false),(0xf0f00000f0f0000,5,[3,0,5,1],false),(0xf0f00000f0f00000,6,[3,0,5,1],false),(0xf0f0f0f,5,[3,4,1,0],false),(0xf0f0,3,[3,1,0],false),(0xf0f0f0f00000000,5,[0,3,4,1],false),(0xff000000ff,6,[5,0,1,2],false),(0xff000000ff0000,6,[2,0,5,1],false),(0xf0000000f000000,3,[1,5,0],true),(0xff00ff0000ff00ff,7,[2,4,0,3,1],false),(0xff00ff00000000,6,[0,2,4,1],false),(0xffff00000000ffff,8,[3,2,0,4,1],false),(0xffff,5,[3,2,1,0],false),(0xf0f0000,3,[3,1,0],false),(0xffff00000000,6,[0,2,3,1],false)]
theorem n104_Z_ok : ∀ s ∈ n104_Z, SliceProp true n104_R n104_T s := by
  simp only [n104_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n104_s0
  · exact n104_s1
  · exact n104_s2
  · exact n104_s3
  · exact n104_s4
  · exact n104_s5
  · exact n104_s6
  · exact n104_s7
  · exact n104_s8
  · exact n104_s9
  · exact n104_s10
  · exact n104_s11
  · exact n104_s12
  · exact n104_s13
  · exact n104_s14
  · exact n104_s15
  · exact n104_s16
  · exact n104_s17
  · exact n104_s18
  · exact n104_s19
  · exact n104_s20
  · exact n104_s21
  · exact n104_s22
  · exact n104_s23
  · exact n104_s24
  · exact n104_s25
  · exact n104_s26
  · exact n104_s27
  · exact n104_s28
  · exact n104_s29
  · exact n104_s30
  · exact n104_s31
  · exact n104_s32
  · exact n104_s33
  · exact n104_s34
  · exact n104_s35
  · exact n104_s36
def n104_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(4,[]),(6,[]),(30,[]),(26,[]),(21,[]),(19,[]),(8,[]),(13,[]),(25,[]),(34,[]),(14,[]),(1,[(1,0,4)]),(15,[]),(17,[]),(1,[]),(1,[(1,0,1)]),(1,[(3,0,1)]),(7,[]),(10,[]),(24,[]),(22,[]),(3,[]),(36,[(1,2,3)]),(32,[]),(24,[(1,0,3)]),(15,[(1,1,2)]),(3,[(1,1,2)]),(18,[]),(35,[]),(36,[]),(12,[]),(7,[(3,0,3)]),(1,[(2,3,4)]),(29,[]),(27,[]),(33,[]),(0,[]),(1,[(1,2,4)]),(5,[]),(6,[(1,0,1)]),(3,[(1,0,1)]),(10,[(1,1,3)]),(28,[(1,1,2)]),(24,[(1,1,3)]),(15,[(0,0,3)]),(14,[(1,0,1)]),(13,[(1,1,2)]),(14,[(1,1,2)]),(6,[(1,1,2)]),(13,[(1,2,3)]),(10,[(1,1,2)]),(12,[(1,0,1)]),(36,[(1,1,2)]),(14,[(2,0,1)]),(3,[(2,0,1)]),(29,[(1,1,3)]),(12,[(3,0,1)]),(22,[(1,0,2)]),(1,[(1,2,4),(1,0,1)]),(5,[(1,0,1)]),(12,[(1,0,2)]),(23,[]),(28,[]),(1,[(1,0,1),(1,0,4)]),(17,[(2,1,2)]),(29,[(3,1,3)]),(24,[(3,1,3)]),(6,[(1,0,1),(1,1,2)]),(6,[(2,0,1)]),(24,[(2,1,3)]),(6,[(3,1,2)]),(6,[(1,1,2),(1,0,1)]),(6,[(3,0,1)]),(1,[(1,0,2)]),(1,[(2,0,2),(1,4,5)]),(1,[(2,0,2)]),(1,[(2,0,2),(1,1,5)]),(1,[(2,0,2),(2,1,5)]),(1,[(1,1,2)]),(9,[]),(1,[(2,1,2),(1,4,5)]),(1,[(2,1,2)]),(7,[(2,1,2)]),(14,[(3,2,3)]),(29,[(0,0,1)]),(15,[(3,0,2)]),(8,[(3,2,3)]),(1,[(1,2,3)]),(0,[(3,0,4)]),(1,[(2,3,4),(1,2,3)]),(8,[(2,0,3)]),(10,[(2,0,3)]),(1,[(1,2,3),(3,4,5)]),(0,[(0,1,4)]),(0,[(0,1,4),(1,0,5)]),(1,[(1,3,4),(1,2,3)]),(32,[(1,1,3)]),(22,[(1,0,1)]),(27,[(3,2,3)]),(8,[(0,0,1)]),(24,[(1,1,2)]),(1,[(1,2,3),(0,1,5)]),(1,[(1,2,3),(3,1,5)]),(1,[(3,2,3),(1,4,5)]),(13,[(1,0,2)]),(13,[(1,0,2),(1,1,2)]),(13,[(1,0,2),(1,2,3)]),(13,[(1,1,2),(1,0,2)]),(13,[(2,0,2)]),(13,[(1,2,3),(1,0,2)]),(24,[(3,1,2),(1,3,4)]),(13,[(2,1,2)]),(13,[(3,2,3)]),(28,[(2,0,1)]),(11,[]),(1,[(3,2,3)]),(15,[(3,0,3)]),(1,[(3,2,3),(1,0,4)]),(1,[(1,0,4),(3,2,3)]),(8,[(1,0,3)]),(7,[(0,1,3)]),(1,[(3,2,3),(1,3,4)]),(10,[(1,0,3)]),(8,[(1,0,3),(0,1,4)]),(3,[(0,0,3)]),(34,[(0,1,2)]),(22,[(3,0,1)]),(24,[(3,1,2)]),(34,[(3,0,1)]),(1,[(3,2,3),(1,0,3)]),(13,[(1,1,2),(1,2,3)]),(24,[(3,1,2),(1,0,2)]),(1,[(3,2,3),(1,0,1)]),(8,[(3,0,1)]),(29,[(3,1,2)]),(7,[(0,0,1)]),(20,[]),(27,[(1,1,2)]),(1,[(1,0,4),(1,0,1)]),(1,[(1,0,4),(1,1,5)]),(29,[(0,0,3)]),(7,[(0,0,1),(1,2,4)]),(1,[(1,0,1),(1,4,5)]),(29,[(2,0,3)]),(24,[(2,0,3)]),(1,[(2,0,4)]),(1,[(1,1,4)]),(20,[(2,0,3)]),(1,[(2,1,4)]),(20,[(2,1,3)]),(1,[(2,3,4),(1,0,1)]),(1,[(1,0,1),(2,0,4)]),(7,[(3,0,1)]),(0,[(3,0,1)]),(16,[]),(36,[(1,2,3),(1,1,2)]),(7,[(0,0,3)]),(1,[(1,0,4),(3,2,5)]),(9,[(1,0,2)]),(28,[(3,1,2)]),(28,[(2,0,2)]),(17,[(1,1,2)]),(15,[(3,1,2)]),(1,[(3,0,1),(1,0,4)]),(36,[(1,1,2),(1,2,3)]),(1,[(1,0,4),(0,3,5)]),(1,[(1,0,4),(3,3,5)]),(1,[(1,0,4),(2,1,5)]),(1,[(1,0,3),(2,0,4)]),(1,[(1,0,3),(3,4,5)]),(24,[(1,0,2),(3,3,4)]),(28,[(0,0,2)]),(3,[(3,1,2)]),(1,[(2,0,4),(1,1,5)]),(1,[(2,0,4),(2,1,5)]),(1,[(2,0,4),(1,0,1)]),(0,[(1,0,3)]),(7,[(1,0,2)]),(24,[(2,2,3)]),(29,[(2,2,3)]),(12,[(3,2,3)]),(1,[(0,1,3)]),(15,[(0,2,3)]),(3,[(0,2,3)]),(32,[(1,0,3)]),(25,[(2,2,3)]),(17,[(3,0,3)]),(24,[(0,2,3)]),(12,[(3,0,2)]),(25,[(3,0,1)]),(1,[(1,3,4),(3,2,5)]),(1,[(1,3,4)]),(1,[(1,3,4),(0,1,5)]),(1,[(1,3,4),(3,1,5)]),(24,[(1,2,3)]),(36,[(2,1,2)]),(0,[(2,1,3),(1,0,5)]),(0,[(2,1,3)]),(20,[(1,1,3)]),(22,[(3,2,3)]),(23,[(2,0,3)]),(24,[(2,0,2),(3,3,4)]),(15,[(3,2,3)]),(12,[(0,2,3)]),(1,[(1,3,4),(1,0,1)]),(1,[(1,0,1),(1,3,4)]),(20,[(1,1,3),(0,0,4)]),(1,[(1,0,3)]),(22,[(0,2,3)]),(32,[(2,1,3)]),(29,[(0,0,2),(3,3,4)]),(29,[(0,0,2)]),(24,[(1,0,2)]),(1,[(1,0,3),(1,0,1)]),(1,[(1,0,1),(1,0,3)]),(1,[(3,1,3)]),(20,[(0,0,1)]),(1,[(0,0,1)]),(1,[(0,0,1),(1,4,5)]),(1,[(1,0,1),(3,0,1)]),(1,[(3,0,1),(1,0,1)]),(1,[(2,0,1)]),(1,[(0,0,3)]),(1,[(0,0,3),(1,4,5)]),(1,[(0,0,3),(1,1,5)]),(1,[(0,0,3),(2,1,5)]),(1,[(2,0,3),(1,4,5)]),(1,[(2,0,3)]),(1,[(2,0,3),(1,1,5)]),(1,[(2,0,3),(2,1,5)]),(31,[]),(1,[(3,0,3)]),(1,[(0,1,3),(1,4,5)]),(29,[(1,2,3)]),(1,[(1,1,3)]),(1,[(2,1,3),(1,4,5)]),(1,[(2,1,3)]),(0,[(3,3,4)])]
def n104_t : Tabs := (n104_C.map (mkCut true n104_Z),[],[[]],[2,3,6,8,9,10,12,13,14,18,22,24,25,26,28,29,30,34,35,36,37,41,45,53,57,61],[0,1,4,5,7,11,15,16,17,19,20,21,23,27,31,32,33,38,39,40,42,43,44,46,47,48,49,50,51,52,54,55,56,58,59,60,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_tp : TabsP true n104_R n104_T n104_t :=
  mkTabsP (cutsGood n104_Z_ok (by decide +kernel)) (by decide +kernel)
def n104_PM : List Nat := [4,8,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x40000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x20000000000,0x200000000000,0x20000000000000,0x200000000000000,0x2000000000000000]
def n104_QM : List Nat := [1,2,16,32,0x80,0x800,0x8000,0x10000,0x20000,0x80000,0x100000,0x200000,0x800000,0x8000000,0x80000000,0x100000000,0x200000000,0x4000000000,0x8000000000,0x10000000000,0x40000000000,0x80000000000,0x100000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x4000000000000000,0x8000000000000000]
def n104_C16 := toC16 n104_t.cuts
def n104_K16 := toC16 (n104_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_cfg : DagCfg true n104_R n104_T n104_E n104_t 239 239 274877906943 26 38 274877906944 0x4000000001000000000400000000100000000040000000010000000004000000001000000000400000000100000000040000000010000000004000000001000000000400000000100000000040000000010000000004000000001000000000400000000100000000040000000010000000004000000001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n104_PM n104_QM n104_C16 n104_K16 := mkDagCfg n104_B n104_tp (by decide +kernel)
def n104_d5_0 : List (List Nat) := [[w93,w131,w188,w193,w201,w218],[w14,w92,w93,w118,w193,w201],[w14,w92,w93,w118,w151,w216],[w77,w93,w118,w151,w194,w216],[w7,w77,w89,w118,w151,w168],[w58,w77,w93,w118,w151,w216],[w93,w118,w151,w162,w194,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l5_0 : LevelN true n104_T 5 n104_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 256 8 [0xca]) n104_cfg (LevelN_nil true n104_T 4) rfl rfl (by decide +kernel)
def n104_d5 : List (List Nat) := n104_d5_0
theorem n104_l5 : LevelN true n104_T 5 n104_d5 := n104_l5_0
def n104_x5 := toC16 n104_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_len5 : 7 = n104_d5.length := by decide +kernel
def n104_d6_0 : List (List Nat) := [[w93,w100,w118,w151,w188,w216,w218],[w93,w118,w129,w151,w188,w216,w218],[w93,w129,w151,w188,w216,w218],[w93,w118,w151,w180,w216,w218],[w84,w93,w151,w188,w216,w218],[w93,w97,w118,w151,w188,w216,w218],[w7,w93,w118,w151,w163,w168,w219],[w93,w118,w133,w188,w193,w201,w218],[w93,w118,w133,w151,w188,w216,w218],[w93,w133,w151,w188,w193,w201,w218],[w93,w133,w188,w193,w201,w218],[w93,w133,w151,w188,w216,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l6_0 : LevelN true n104_T 6 n104_d6_0 :=
  levelStep_fast (nl := 7) (nx := n104_x5) (hintWords 256 8 [0x4444003f,0x700000000000044,0x4844440000,0x30007076a630000,0x28003f320007076b,0x76a6a076c6a286a,0x446b446a6a6aef6c,0x6b6e076b6b076e6b,0x6b6b3f]) n104_cfg n104_l5 n104_len5 rfl (by decide +kernel)
def n104_d6_1 : List (List Nat) := [[w93,w118,w151,w179,w216,w218],[w80,w93,w151,w188,w216,w218],[w92,w93,w118,w188,w193,w201,w218],[w92,w93,w118,w151,w188,w216,w218],[w14,w92,w93,w118,w151,w168,w201],[w77,w93,w118,w151,w175,w188,w201],[w61,w77,w93,w118,w188,w193,w201],[w61,w77,w93,w118,w151,w188,w216],[w14,w77,w93,w118,w188,w193,w201],[w77,w93,w118,w151,w188,w192,w201],[w77,w93,w118,w151,w168,w194,w201],[w77,w93,w118,w146,w151,w188,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l6_1 : LevelN true n104_T 6 n104_d6_1 :=
  levelStep_fast (nl := 7) (nx := n104_x5) (hintWords 256 8 [0x76e444400000700,0xf0286a6a6b6b1c6b,0xf1f00bf1321b6b6b,0x782820321a752806,0x5f201012e7920f0,0xf27932]) n104_cfg n104_l5 n104_len5 rfl (by decide +kernel)
def n104_d6_2 : List (List Nat) := [[w14,w77,w93,w118,w151,w188,w216],[w77,w93,w118,w151,w152,w168,w201],[w30,w77,w93,w118,w151,w168,w201],[w7,w77,w93,w118,w151,w163,w168],[w77,w93,w118,w151,w163,w168,w216],[w58,w77,w93,w118,w151,w168,w201],[w77,w93,w118,w151,w192,w216],[w70,w93,w118,w151,w188,w216,w218],[w93,w118,w188,w190,w193,w201,w218],[w93,w118,w151,w188,w190,w216,w218],[w93,w94,w118,w188,w193,w201,w218],[w93,w94,w118,w151,w188,w216,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l6_2 : LevelN true n104_T 6 n104_d6_2 :=
  levelStep_fast (nl := 7) (nx := n104_x5) (hintWords 256 8 [0x1df3010120f1781b,0x1d1d641df4f21d31,0x831d64791d1d1d1d,0x1d1d1d64f4f2841d,0x2e2800]) n104_cfg n104_l5 n104_len5 rfl (by decide +kernel)
def n104_d6_3 : List (List Nat) := [[w118,w139,w151,w188,w216,w218],[w61,w93,w118,w185,w188,w193,w201],[w61,w93,w118,w151,w185,w188,w216],[w93,w118,w151,w188,w189,w216,w218],[w93,w118,w151,w163,w188,w216,w218],[w93,w118,w151,w194,w216,w218],[w45,w93,w118,w151,w216,w218],[w118,w139,w151,w187,w216,w218],[w61,w118,w139,w151,w168,w216],[w49,w118,w151,w187,w216,w218],[w47,w65,w118,w151,w168,w201],[w93,w118,w151,w163,w194,w216,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l6_3 : LevelN true n104_T 6 n104_d6_3 :=
  levelStep_fast (nl := 7) (nx := n104_x5) (hintWords 256 8 [0x1a1a1c1a07070707,0x3f0700000000040a,0xab0500f261000000,0xa00000000000000,0x70000000000,0x301d041d1d1a0707,0x1a1a04041d5b5b1a,0xb080808041d1d1d,0xbbb92775b906baba,0xa00f5070500c9]) n104_cfg n104_l5 n104_len5 rfl (by decide +kernel)
def n104_d6_4 : List (List Nat) := [[w93,w118,w151,w163,w168,w169,w218],[w7,w89,w93,w118,w151,w168,w218],[w7,w35,w93,w118,w151,w168,w218],[w93,w118,w151,w162,w163,w168,w218],[w93,w118,w151,w170,w216,w218],[w93,w106,w118,w151,w192,w216,w218],[w58,w93,w118,w151,w192,w216,w218],[w58,w93,w118,w151,w216,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l6_4 : LevelN true n104_T 6 n104_d6_4 :=
  levelStep_fast (nl := 7) (nx := n104_x5) (hintWords 256 8 [0xccf3cb000a002200,0xcff50a003e1d03,0xc800ab0005000007,0xc9ab0000ab000005,0xabababc9f4d20e0e]) n104_cfg n104_l5 n104_len5 rfl (by decide +kernel)
def n104_d6 : List (List Nat) := ((n104_d6_0 ++ n104_d6_1) ++ (n104_d6_2 ++ (n104_d6_3 ++ n104_d6_4)))
theorem n104_l6 : LevelN true n104_T 6 n104_d6 := (LevelN_append (LevelN_append n104_l6_0 n104_l6_1) (LevelN_append n104_l6_2 (LevelN_append n104_l6_3 n104_l6_4)))
def n104_x6 := toC16 n104_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_len6 : 56 = n104_d6.length := by decide +kernel
def n104_d7_0 : List (List Nat) := [[w93,w118,w151,w188,w216,w218],[w93,w118,w140,w188,w193,w201,w218],[w93,w118,w140,w151,w188,w216,w218],[w93,w118,w138,w168,w193,w201,w218],[w93,w118,w138,w151,w168,w216,w218],[w93,w118,w176,w193,w201,w218],[w93,w118,w151,w176,w216,w218],[w93,w100,w118,w151,w168,w188,w201,w218],[w93,w100,w118,w168,w193,w201,w218],[w93,w100,w118,w151,w168,w216,w218],[w71,w93,w118,w151,w188,w216,w218],[w93,w118,w129,w151,w168,w188,w201,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l7_0 : LevelN true n104_T 7 n104_d7_0 :=
  levelStep_fast (nl := 56) (nx := n104_x6) (hintWords 256 8 [0x50007121b07121a,0x1b0700001b0005,0x500071b071b0700,0x191a0707070005,0x181a171a191c00,0,0x1900050005,0x190019001700180a,0x29070707280d2800,0x707282828290707,0xd070000290d0d,0x729000303000700,0x7071a070d0d0729,0x71b1b07071b0707,0x505002b1b070712,0x1b0700001b00,0x2d0e1b071b071b07,0x4040207042e042e,0x42f02040404042e,0x2e000404042e0729,0x40000042e2e0400,0x41d040400040400,0x301d301b04040407,0x1d1d301d1d31071d,0x30071b1d32301d1d,0x1d000505001d,0x71d1d1d00001d30,0x28282e282804041d,0xd282e0000282e,0x2800030300072800,0x7000d00072e282e,0x303000d00000d07,0x700342e2e3400,0x700000000090000,0x3400000000002e00,0x703000300002e00,0x505003007073007,0x12073000000700,0x30303030073000,0x700400007000505,0x30303d1c00001a07,61,0x7000500050000,0x3d003000070a0000,0xd08000004003000,0x2e04022e040804ef,0x402042f0404,0x40400040000042e,0x1d2e04070d040400,0x301d31301d040704,0x50500301d321d1d,0x1d3000001d00,0x7301d07ef1d1d1d,0x121a07070704041d,0x712120700050500,0x7ef0717071c0000,0x7071b071c1a0707,0x70b020e1a1c1a07,0x201000b000700,0xf02803]) n104_cfg n104_l6 n104_len6 rfl (by decide +kernel)
def n104_d7_1 : List (List Nat) := [[w93,w129,w151,w168,w188,w201,w218],[w19,w93,w129,w151,w168,w201,w218],[w22,w93,w118,w151,w168,w201,w218],[w93,w118,w129,w151,w168,w216,w218],[w93,w118,w151,w168,w180,w201,w218],[w84,w93,w151,w168,w188,w201,w218],[w84,w93,w118,w151,w168,w216,w218],[w93,w118,w151,w177,w188,w201,w218],[w93,w97,w118,w151,w168,w188,w201,w218],[w19,w93,w97,w118,w151,w168,w201,w218],[w93,w97,w118,w151,w168,w216,w218],[w73,w93,w118,w151,w188,w216,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l7_1 : LevelN true n104_T 7 n104_d7_1 :=
  levelStep_fast (nl := 56) (nx := n104_x6) (hintWords 256 8 [0x28002800002828,0x10b00280000,0x101000028000003,0x450000f100000000,0x4500000101450000,0x300000045,0x10b000100020100,0x100000106,0x140000000a00,0x700040008,0x31310531313100,0x700f100f0000000,0x3100000700050500,0x31140031003f4631,0x464707311d32311d,0xb000602010001,0x100000200000701,0xf200000000000100,0x4000000000000,0x2828280008,0x28000028000028,0xf300000000010100,0x310531310000,0xf200313100050500,0x1c00003107073100,0x73131311d31321d,0x310700f3001a0000,0x50028280e4707,0x4900000006002800,0x10100000d000000,0x2000000010b0000,0xf4280b0000040b,0x1d0531311d04000b,0x301d301d1d3131,0x1d3000001d000505,0x3107f400001d0000,0x500040400001d,0xf31a0000f1f000,0,0x4444f400170000,0x700000000000700,0]) n104_cfg n104_l6 n104_len6 rfl (by decide +kernel)
def n104_d7_2 : List (List Nat) := [[w4,w86,w93,w118,w168,w218],[w93,w118,w151,w163,w168,w201,w219],[w93,w118,w133,w151,w168,w188,w201,w218],[w93,w133,w151,w168,w188,w201,w218],[w19,w93,w133,w151,w168,w201,w218],[w23,w93,w118,w151,w168,w201,w218],[w93,w118,w133,w168,w193,w201,w218],[w26,w93,w118,w133,w168,w201,w218],[w93,w118,w133,w151,w168,w216,w218],[w93,w118,w151,w168,w179,w201,w218],[w80,w93,w151,w168,w188,w201,w218],[w26,w80,w93,w118,w168,w201,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l7_2 : LevelN true n104_T 7 n104_d7_2 :=
  levelStep_fast (nl := 56) (nx := n104_x6) (hintWords 256 8 [0x5403030203520303,0x5503030a0a0a0e03,0x31d031d03030e03,0x356030e03560354,0x31d030355035503,0x30357540e54561d,0x303571d54541d54,0x54031d1d54541d57,0x6090901015f1f03,0x11f1f0101010601,0x2360236006010823,0x202f56261611f1f,0x80707691f1f6261,0x800000b0007160b,0x69286928f7f60300,0x769696907696969,0x6969040b07696969,0x166d0707f907f869,0x41d1d0707fa2a07,0x1d69166d076d6d04,0x6d6d456d4504041d,0x707076d6d6d076d,0xb000100080107,0x100000106,0x140000000a00,0x700040008,0x2f2f02072f2f2f00,0x4042f2f072f2f02,0x46f6f0707f907f6,0x682f00000704,0x14032f0315002f2f,0x70970042f2f0400,0x702f090901700107,0x7001707001077070,0x7071d1d70700770,0x700000071d1d1d1d,0x14037003150070,0x323207070170701d,0x3232313232310732,0xfa07f71d1d323207,0x5001d1d1d1d0707,0x3200320032070005,0x32003f3f323232,0x7071d32321d3214,0x801000100080a71,0x700000b0006,0x1000100000d,0xfb000000,0x2828000800040000,0x6969696907690769,0x7066d07070d070d,0x4041d1d0707fc0e,0x70012f0970010901,0x70000701d1d0170,0x7070700100030300,0x1d07077070091d70,0x7071d09701d1d]) n104_cfg n104_l6 n104_len6 rfl (by decide +kernel)
def n104_d7_3 : List (List Nat) := [[w80,w93,w118,w151,w168,w216,w218],[w93,w118,w151,w178,w216,w218],[w92,w93,w118,w151,w168,w188,w201,w218],[w61,w77,w93,w118,w151,w168,w188,w201],[w77,w93,w118,w188,w193,w201,w218],[w77,w93,w118,w146,w151,w168,w188,w201],[w77,w93,w118,w151,w188,w216,w218],[w14,w77,w93,w118,w151,w168,w188,w201],[w19,w77,w93,w118,w146,w151,w168,w201],[w77,w93,w118,w150,w168,w201],[w77,w93,w118,w151,w168,w175,w201],[w61,w77,w93,w118,w168,w193,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l7_3 : LevelN true n104_T 7 n104_d7_3 :=
  levelStep_fast (nl := 56) (nx := n104_x6) (hintWords 512 7 [0x3a1d188c86431,0x3ec0032190000a05,0x320381c6400,0x746432190c83a1c,0x1df8070d0c86412,0x7434320e8743a07,0xc86432051c40e07,0x6400028140032,0x746400000c86400,0xa05000746432,0x1c80e32000c80032,0x7464320e9c80000,0,0x1c0005000140000,0xc8001d190000000,0x1a4d2000e8003a00,0x35fe087f3f42c04,0x204008020101100,0x1a80e0703c0a020b,0x1c1a0d3501df2f6,0x1dc000003bf40000,0xa050280000c0600,0xa00e12038a02475,0x1d8ec07038485007,0x1da06180e8260218,0x2c0279040100a76,0x41808013b0060b04,0x1df4f73581c0e07,0xa05003f0346b,0x3f86400190006407,0x6c0e3f000000e32,0x1c240735848246b,0x1c80e070901c0e07,0x101418834083072,0x1011003c05a0e18,0x4220f032d88040ff,0x201075028100201,0x7402080e8203a08,0x74101d04074021d,0x41008008743a1d,0x40201008041608,0x20021d008200208,0x1f4307c008241201,0x24027e0e874fc7c,0x43a01048240218,0x1fcfc1d0c074fc1d,0x181008369b40c09,0x20105b800040206,0x16c080400804125b,0x10080401010080a,0x10b62f020080804,0x1008042d8100804,0x103a5b8096cea0d,0x85b]) n104_cfg n104_l6 n104_len6 rfl (by decide +kernel)
def n104_d7_4 : List (List Nat) := [[w61,w77,w93,w118,w151,w168,w216],[w77,w93,w118,w151,w163,w168,w201],[w77,w93,w118,w151,w168,w192,w201],[w77,w93,w118,w146,w151,w168,w216],[w77,w93,w118,w119,w151,w168,w201],[w63,w77,w93,w118,w151,w168,w201],[w93,w118,w151,w182,w216,w218],[w93,w118,w151,w168,w182,w217,w218],[w93,w118,w151,w182,w217,w218],[w70,w93,w118,w151,w168,w188,w201,w218],[w70,w93,w118,w151,w168,w216,w218],[w93,w101,w118,w151,w188,w216,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l7_4 : LevelN true n104_T 7 n104_d7_4 :=
  levelStep_fast (nl := 56) (nx := n104_x6) (hintWords 512 7 [0x743a1d0e8483a1d,0x16c3a1d19074621d,0x683a1d0e96c3a1d,0x16cb7022d8803a1d,0x20101f04810081d,0x7c02022f8043e75,0x40201009f40209,0x28127a3e8041009,0x2a170a054260a09,0x200804178bcc809,0xb85c2f17990f208,0x414c904410240201,0x4120900990030c,0x40209050bc0264,0x1903a0a0ec343a64,0x143a1d028403a1d,0x1e43a1d0e8743a05,0xc83a1d188743a64,0x74c906428743b0b,0x1903a1d869903a1d,0x200804020743a1d,0x41608020100804,0x40201008100204,0x6012040c0100201,0x4100b008201004,0x200809008041008,0x16cb60b040201008,0x6c361a2d96cb65b,0x360002814001a,0x7432000006c7800,0x15160500075148a,0x2200040000687c00,0x2283a1c000003407,0xf80040000003a1a,0xf80000000000000,0x3200458140005,0x3a0a07000008c,0x6c001d00074008a,0xf000000da340000,0x1a000140000,0x8e00000348d,0x3e000011800,0x120000023c0000,0x380000000000a00,0x28000000228001d,0x6c361a00228001d,0x360002814001a,0x6400000c86c7800,0x14001d452283a19,0x230001a1f0000a8c,0x7000000d2451a00,0x23000000e869141d,0x7c00,0x11805000147c00,0x74008a000741c0e,0x180000020003a00,0x74601d030121c0d,0x14001a0e8c80a31,0x740e00000740005,0x747a00000740000,0x3a970d0752d0e,0x3607000100800,0x2800361a,0x11800000013000,0x4380017000fc0000,0x1a00000001a,0x1a000000000]) n104_cfg n104_l6 n104_len6 rfl (by decide +kernel)
def n104_d7_5 : List (List Nat) := [[w93,w118,w128,w151,w168,w216,w218],[w51,w93,w118,w151,w188,w216,w218],[w93,w118,w151,w188,w210,w218],[w93,w118,w188,w191,w193,w201,w218],[w93,w118,w151,w188,w191,w216,w218],[w93,w118,w151,w168,w188,w190,w201,w218],[w93,w94,w118,w151,w168,w188,w201,w218],[w75,w93,w118,w188,w193,w201,w218],[w75,w93,w118,w151,w188,w216,w218],[w19,w26,w93,w118,w188,w201,w218],[w19,w93,w118,w151,w188,w216,w218],[w19,w93,w118,w151,w185,w188,w201,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l7_5 : LevelN true n104_T 7 n104_d7_5 :=
  levelStep_fast (nl := 56) (nx := n104_x6) (hintWords 512 7 [0xc8341d0e8c4601d,0x74341a0d0683a05,0x1d000140a00,0x1d000003a07,0x1000000e8743a1a,0x14001a0001c0004,0,0x68001a000000000,0x68001a00001321a,0,0xc0c0d038180000,0x1c06030b00c1a07,0x180c160380c060e,0x1c0e03030340607,0x180c0d0180c0c07,0xc06030180c0c06,0x3406060180c0603,0x1806180180c0603,0xa050030300c1c03,0x1c0007000000028,0x90002400,0x2e000000000,0x43c0000000000000,0xe07038013800,0x4800070001c0000,0x2400,0,0x2740017004400000,0x41000024421e0b,0x4441600000040000,0x1c0e000002c0912,0xa050281401c2412,0xc009e000000e28,0xa222074e01c0003,0xa00028090485007,0x1c24000001d3c00,0xb93c9e4f2780e07,0x48240703800002e,0x140a00090680e07,0x27c00000386c0e00,0x1c0e078901c2e07,0x1c0007000002412,0x1c0e070901c2400,0x984d40a0,0x48000007,0xe37068000000,0xe000d8000e00,0xe00000000000,0x600017000000000,0x1c361a,0x800]) n104_cfg n104_l6 n104_len6 rfl (by decide +kernel)
def n104_d7_6 : List (List Nat) := [[w118,w139,w151,w168,w188,w201,w218],[w93,w111,w118,w151,w188,w216,w218],[w93,w118,w151,w175,w188,w201,w218],[w61,w93,w118,w188,w193,w201,w218],[w61,w93,w118,w151,w188,w201,w216,w218],[w61,w93,w118,w151,w188,w216,w218],[w61,w93,w118,w151,w168,w185,w188,w201],[w93,w118,w188,w193,w216,w218],[w32,w93,w118,w188,w193,w218],[w93,w118,w185,w188,w193,w201,w218],[w14,w93,w118,w188,w193,w201,w218],[w26,w93,w118,w188,w216,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l7_6 : LevelN true n104_T 7 n104_d7_6 :=
  levelStep_fast (nl := 56) (nx := n104_x6) (hintWords 512 7 [0x1c0e06038180e07,0x2c0e07038341a07,0x1c0e0d038341608,0x1c0c0602074081d,0x743a040381e260e,0x1c3404040200804,0x680e120d06e261a,0xa0500068341b,0x7000000d060301a,0x68381a4e868301a,0x800c04050683417,0x1800000001a0006,0x400000000000,0x4000000000,0x1c1a9c1401c0e28,0x340000068480000,0x341a0d0000c0600,0x341a2006c043020,0x4503a0906835380d,0x1800000180c0018,0x5c36070386c0804,0xe00028140017,0x687e00000fc2400,0x8041020c080401a,0x282e1a0b86942a1,0x622a04,0x480e120d0222b14,0x22c0e00000480e12,0x1c00000901c0000,0x1c0e07038480e12,0x69161a00001161a,0x6034190c8000019,0x20000301a,0x640000000640040,0x350c0d40018,0x11600458000000,0xe00000640019,0x894600112880012,0x2800000500000,0x880022000000000,0x480e120901c24a3,0x1c00005201c0000,0x1c0e07038480e12,0x28d48a30000148a3,0xa400061469c,0x29000a5000614800,0x1c509d4e8014800,0x2740e0d090340e28,0x29d4b140c2994c9d,0xc06005300000a6,0x270001d048000000,0xe0053298009c,0xc0600028,0,0x820618100814c00,0,0x2400038013800,0x89448011289,0x80000010,0x482489002240000,0x12038482407,0x1c2407000002407,0x8844070381c0e12,0x603018110880000,0x880000000880018,0x880022000600018,0]) n104_cfg n104_l6 n104_len6 rfl (by decide +kernel)
def n104_d7_7 : List (List Nat) := [[w93,w118,w143,w151,w188,w216,w218],[w93,w118,w151,w168,w188,w189,w201,w218],[w12,w93,w118,w151,w188,w216,w218],[w93,w118,w151,w163,w168,w188,w201,w218],[w93,w118,w151,w188,w192,w201,w218],[w93,w118,w151,w168,w194,w201,w218],[w45,w93,w118,w151,w168,w201,w218],[w93,w118,w146,w151,w188,w216,w218],[w93,w118,w151,w185,w188,w201,w216,w218],[w93,w118,w151,w185,w188,w216,w218],[w14,w93,w118,w151,w188,w216,w218],[w93,w118,w151,w152,w168,w201,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l7_7 : LevelN true n104_T 7 n104_d7_7 :=
  levelStep_fast (nl := 56) (nx := n104_x6) (hintWords 512 7 [0x5028011088,0x11000028000a05,0,0x2a00000002300000,0x28000a00,0x754c00000140000,0x8000122c04,0x224001b0001c0000,0x89,0x2662c000b8000000,0x4c8140099,0,0xe0d048340000,0x45c0600038040009,0xa003c9e44609,0x1520500410302e,0x40001000000006,0x68000000,0x1200000000a00,0x4000000001,0x40002000040000,0x1401053082c000b,0x2000010000000aa,0x200,0x8c0000000,0x2800000001400,0x1000000080800,0x1c00090082c0001,0x1000000201,0x140000000000200,0x1000,0x1c00793c8000119,0x20c1845800001b,0x1308b000003517,0,0x119000000118,0x28000000,0x22c0000,0xc0600000000000,0x1c369d4e8100800,0x2740e1a090680e1b,0x1401150c2b1589d,0xfc2e17000000a00,0x101400000fc0000,0xe000005c2e00,0xc060001b,0,0x820e18100803000,0,0x1840001058042e00,0x40c09000180108,0x40008000041a00,0x40000000000000,0x1400000000000,0x1000000500000,5]) n104_cfg n104_l6 n104_len6 rfl (by decide +kernel)
def n104_d7_8 : List (List Nat) := [[w93,w118,w151,w184,w213,w218],[w66,w93,w118,w151,w168,w218],[w118,w139,w151,w168,w187,w201,w218],[w61,w118,w139,w151,w168,w201],[w111,w118,w139,w151,w168,w216,w218],[w118,w139,w151,w168,w201,w220],[w118,w139,w168,w193,w201,w218],[w26,w118,w139,w168,w201,w218],[w118,w139,w151,w168,w216,w218],[w49,w118,w151,w168,w187,w201,w218],[w49,w111,w118,w151,w168,w216,w218],[w93,w111,w118,w151,w187,w216,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l7_8 : LevelN true n104_T 7 n104_d7_8 :=
  levelStep_fast (nl := 56) (nx := n104_x6) (hintWords 512 7 [0x341a03030341a06,0xc1c160180c2c03,0x180c0a070380616,0xc0c0303034060a,0x18140a050281a03,0x54060d0180c1406,0xc1a03018340603,0x6406030500c0c03,0xc0c03050380603,0x3814030300c140a,0x28140d030381c0e,0x881c0e068341a0d,0x280c06050381c0e,0x341a0d030341a06,0x1814160b0582c0d,0x181a06068181406,0x280c06050340c0d,0x281a22068341a0d,0x280c06050280c06,0x340e080382c0c06,0x2c100b0f87c3e09,0x103a04048341a04,0x4683ab902010081d,0x743a0402010141d,0x2c1604040200804,0x1008090202c080b,0x101204048100804,0x7c160b030100804,0x181a060e810081d,0x103a040e874085b,0x10165b0596c3a04,0x741a040e8103a1d,0x100804020100809,0xc03a0a02076361d,0x743a1d0e8487a1d,0x1c3a1d8d2e43a1d,0x743a1d0e8743a07,0x743a1d0d068351b,0x20160b020103a1a,0x340c09030341208,0x2c140606828f006,0x2c160b0582c1609,0x2c160b0582c160b,0x24160b04020160b,0x3412785c8241a0d,0x2c10080582c1409,0x3814785c838140b,0x20160b05820100b,0x1c5c2e0382c1608,0x340e07038340e07,0x101a0d020340804,0x1c1a04170345c04,0xb80804038b80e2e,0xb85c040201c5c04,0x1c0e04048241204,0x105c2e0201c0807,0x101a04020100804,0x100804020101a04,0x746c1d04874121d,0x743a1d038241209,0xd80e1d0e8743a1d,0x2040e070381c0e36,0xd972360ea043a1d,0x2046c071b01c121d,0x746c360e8d83a1d,0x740e810e81c3a81,0x743a1d0e8746c36,0x68341d038c06007,0x1c0e078981c0e1d,0x2e4601d0e0743a1a,0x740e300ec6c3a30,0x743a071801c6007,0x1c3a1d180c03a30,0x743a1d0381c3a07,0x28141d0e8743a1d,0x743a1d180c03a0a,0x416010f87c3a1d,0x34100d040180c1f,0x10120d06810d269,0x2740804020040801,0x10080405076381d,0x101008020103a1d,0x743a320e81c3a3d,0x76389d0e8743a1d,0x743a1d0e848241d,0x743a1a0d0683a1d,0xf43a0402074341d,0x743b1c0e8f6341d,0x2743a0002814001a,0x743a1d000003a07,0x743a1d0e868341a,4]) n104_cfg n104_l6 n104_len6 rfl (by decide +kernel)
def n104_d7_9 : List (List Nat) := [[w93,w118,w187,w193,w201,w218],[w93,w118,w151,w187,w201,w216,w218],[w93,w118,w151,w187,w216,w218],[w61,w93,w111,w118,w151,w168,w216],[w65,w93,w118,w151,w168,w201],[w61,w65,w93,w118,w151,w168,w201],[w93,w118,w151,w163,w168,w194,w201,w218],[w30,w93,w118,w151,w163,w168,w201,w218],[w30,w93,w118,w151,w168,w201,w218],[w7,w93,w118,w151,w163,w168,w218],[w93,w118,w151,w163,w168,w216,w218],[w93,w118,w151,w168,w170,w201,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l7_9 : LevelN true n104_T 7 n104_d7_9 :=
  levelStep_fast (nl := 56) (nx := n104_x6) (hintWords 512 7 [0x291a034680d,0xc0034000001a34,0x3408341a0100003,0x1a07068001a00,0x100003018001a00,0xd000101a0d,0x100000000001200,0x13a00,0xd020001a04,0x603000100004,0x180003018000e00,0,0x280000000000000,0x240000,0x680004018000600,0xa05000f4363d,0x1b1e800001b,0x14001d1e8f43a3d,0x2740040000680005,0x5c3a1c000003407,0x3a1a,0x140005000000000,0x741400000002a00,0x3a000e8013a00,0x74b61a0e81c3a1d,0x743a1a0e8743b1b,0x2008040e868341a,0x2010088e82c1616,0x60120d030241209,0x281c06050183006,0x201608058201608,0x2c100b0402c100b,0x181206068241608,0x280c0d050340c0d,0x241a18048341a09,0x38300e05028120d,0x2c1608040201c0a,0x241209048201008,0x241409030240c09,0x203e0b0302c0c0a,0x283009068100808,0x341205003203e5f,0x2a3c030001c00c7,0x280e060488c12c3,0xc00c70001400c3,0x41200008001601,0x48040006,0x1400000000001,0x1000000500000,0x31c000500424c204,0x30c0000000000000,0x481871f0502814c2,0xc7d0a7aad642b5,0xc3a1d0180c06c2,0x30984cb01b2c7c3e,0x18c3a220180c443e,0x1846031180c43acb,0x668007d0b,0xf87c000e8758f17,0x3347ccd670140005,0x31c0118004780ec3,0x30c003f61c880e07,0x1464320eb0c2800,0x18160100004140a,0x7008001200,0x20000800000d,0x123000000000,0x200004000000000,0]) n104_cfg n104_l6 n104_len6 rfl (by decide +kernel)
def n104_d7_10 : List (List Nat) := [[w39,w93,w118,w151,w168,w216,w218],[w93,w106,w118,w151,w168,w192,w201,w218],[w58,w93,w118,w151,w168,w192,w201,w218],[w58,w93,w118,w151,w168,w201,w218],[w93,w118,w151,w192,w216,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l7_10 : LevelN true n104_T 7 n104_d7_10 :=
  levelStep_fast (nl := 56) (nx := n104_x6) (hintWords 512 7 [0x188c06031,0x48c001a038000a05,0x1a0381c3400,0x1d190c80a1c,0x287c1a0e874341a,0xd54a9000000a0a,0x4901ad1000000000,0x600aa40005,0x2c160192aa99000,0x80aaa008000001,0x180200038059005,0x2010040000c0600,0xaa64431a404,0x499569669aa990aa,0x7a791e9e590ab,0xf2006b0140a79,0x747a00001e47a00,0xf8010d0e8f4303d,0x4600124003580a05,0x35400006ac9a4a00,0x35c00000ea29141d,0x1ac00000007c00,0xf800d60280000d5,0x280000003540005,0x1aa1d00228001d,0x1aa1d]) n104_cfg n104_l6 n104_len6 rfl (by decide +kernel)
def n104_d7 : List (List Nat) := (((n104_d7_0 ++ n104_d7_1) ++ (n104_d7_2 ++ (n104_d7_3 ++ n104_d7_4))) ++ ((n104_d7_5 ++ (n104_d7_6 ++ n104_d7_7)) ++ (n104_d7_8 ++ (n104_d7_9 ++ n104_d7_10))))
theorem n104_l7 : LevelN true n104_T 7 n104_d7 := (LevelN_append (LevelN_append (LevelN_append n104_l7_0 n104_l7_1) (LevelN_append n104_l7_2 (LevelN_append n104_l7_3 n104_l7_4))) (LevelN_append (LevelN_append n104_l7_5 (LevelN_append n104_l7_6 n104_l7_7)) (LevelN_append n104_l7_8 (LevelN_append n104_l7_9 n104_l7_10))))
def n104_x7 := toC16 n104_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_len7 : 125 = n104_d7.length := by decide +kernel
def n104_d8_0 : List (List Nat) := [[w93,w118,w151,w168,w188,w201,w218],[w19,w93,w118,w151,w168,w201,w218],[w93,w111,w118,w151,w168,w201,w218],[w61,w93,w118,w151,w168,w201,w218],[w26,w93,w118,w168,w201,w218],[w93,w118,w151,w168,w216,w218],[w32,w93,w118,w151,w168,w218],[w93,w118,w140,w151,w168,w188,w201,w218],[w25,w93,w118,w151,w168,w201,w218],[w93,w118,w138,w151,w168,w201,w218],[w93,w118,w140,w168,w193,w201,w218],[w26,w93,w118,w140,w168,w201,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l8_0 : LevelN true n104_T 8 n104_d8_0 :=
  levelStep_fast (nl := 125) (nx := n104_x7) (hintWords 256 8 [0x50007121607120d,0x216070000070005,0x3000b0702000b00,0x500071607160003,0x70d00070d070005,0x3030007070707,0xc0d0000180d170d,0x9000d0012000c,0x200090002,0xd0d000500050000,0x1200ef19120000,0xa000007000712,0x9180a00140014,0x3000900081708,0xd0b000b07020003,0x200090007070602,0xc0d0009000200,0xa000d000e000a,0x609060800080609,0x5050006160d070d,0x303000700000700,0x505000706061600,0x70d070d00070600,0x606060600030300,0x12000d0000,0x50005000000,0x600070e000012,0xb0b020403000300,0xb04120902081309,0x1d04041d0b080b08,0x41d1d040b080b08,0x408080804080804,0x409040204020409,0x407090904180909,0x40a0409040a0409,0xd061d04041d0909,0xd08041d1d040d06,0xd041d0904080808,0x40404040404091d,0x41d181d04040404,0x40404040808040a,0x80b040b0b020404,0x204090408080802,0x1809090409040204,0xa04090407090904,0x80909040a040904,0x81d04041d0b080b,0x4041d1d040b080b,0x4041d0904081f08,0x1d1d04200618061d,0x80d080808090404,0x40404091d21041d,0x1d04040404040404,0x40808040a041d18,0x1209070904040404,0x90f0f0f15091509,0x1209090909220914,0x1207070707071207,0x709230709071207,0x922141422071212,0x1207121207092323,0x2323090907230912,0x1007100712071209,0x1207120707070707,0x1010100712071207,0x14120712ef120710,0x7181e1e18141414,0x1010100712101010,0x1411121010101010,0x1414141412071207,0xe0a0e0a120a070a,0xa101412110a110a,0x110712070e0a0a0a,0xa07070707071107,0x7110e110e0a1207,0x70a0e1e0a070e12,0x11110a0712111111,0x70d070a07120a0a,0x20b161602070707,0x12071616070b070b,0x5000707070d0707,0x7001607070005,0xb000b1616070716,0x3000b070b020002,0x70d071607160003,0x7022702270707f0,0x2c0e0707f12a070d,0x2001f08081f0e2c,0xd0002070b000b0b,0x900070702000707,0xb00090002000200,0x160007000a000b,0x70800080b09000a,0xb07070b070709,0xb000b0007000505,0xb0b0b000303000b,0x160007000505000b,0x1f00030300070700,0x7000700001f0b0b,0x5000000000000,0x707000007000005,0x803000300000b00,0xb02040b0b080b16,0xb040b0208130b0b,0xb080b081d04041d,0xb0b0804041d1d04,0xb0b09040b040b08,0x1d04041d02040808,0x41d1d0407161607,0x9040904080b0804,0x9040b0402040204,0x9040b0b09040b0b,0xb040b0409040b04,0x404091df2041d0b,0x404040404040404,0x808040a041df31d,0xd02020404040404,0x207072e072e0202,0x2020202022e022e,0x1202072e022e022e,0x7f007070202022e,0x2c0d0d02020d0707,0x707342e2e34330d,0x2607072e0707072e,0x1507072e02020202,0xf22e072e1407072e,0x707072e352e072e,0x707070707070726,0x3402260226072e2e,0x7342e2e34022e02,0x737272737073636,0x727070936073609,0x3639273838270726,0x3607071207073936,0x3607360707073607,0x3607363636073607,0x707070712073612,0x3636393a37383707,0x3607070736070739,0x3614070736150707,0x3623360736093607,0x707070707070709,0x39363639073636]) n104_cfg n104_l7 n104_len7 rfl (by decide +kernel)
def n104_d8_1 : List (List Nat) := [[w93,w118,w140,w151,w168,w216,w218],[w93,w118,w151,w168,w176,w201,w218],[w93,w100,w118,w151,w168,w201,w218],[w71,w93,w118,w151,w168,w188,w201,w218],[w71,w93,w118,w168,w193,w201,w218],[w26,w71,w93,w118,w168,w201,w218],[w71,w93,w118,w151,w168,w216,w218],[w93,w118,w129,w151,w168,w201,w218],[w84,w93,w118,w151,w168,w201,w218],[w93,w118,w151,w168,w177,w201,w218],[w93,w97,w118,w151,w168,w201,w218],[w73,w93,w118,w151,w168,w188,w201,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l8_1 : LevelN true n104_T 8 n104_d8_1 :=
  levelStep_fast (nl := 125) (nx := n104_x7) (hintWords 512 7 [0x1c6007038480e07,0xc00e300381c0e30,0x1c60071801c6007,0xc02430038c06030,0xf0363b0d81c2407,0x6c0e0703bc40e07,0xf460301e8ac362c,0xc02007038c07c07,0x1c0e071801c0e07,0x1c0e301f81c0e30,0x1c60f31801c6014,0x1c0e07038c03c30,0xec583b1601c0e07,0x4c0e071e8c0603d,0xc0603d038c06007,0x2c0e070581c0e3d,0x2c0007000140a00,0x2c00020382c1600,0xc06000582c0400,0x14000b0582c1600,0x3400000381c0005,0x8000c0001c0e07,0x7c0003018000e07,0x1c1a000007c160b,0x2400070001c00f4,0x400048000400,0x140005000000000,0x4c0e000002c1600,0x1c0e070001c00f5,0x14000f8001600,0x240e0a0001c0014,0x12000402c1000,0x2c16020200c0003,0x201608058100408,0x2c101d020103a0b,0x10081d0e8101608,0x8080b020201608,0x10160b048101008,0x2c0802020080809,0x2c12040582c1204,0x24080b02024080b,0x103a0b058101604,0x100e067b0183a04,0x201009020103a1d,0x243af702074080b,0x100804020100804,0x103af80e8100804,0x10080404020080a,0x481a070381c0804,0x7000140a00,0xc0600090480e07,0x1c0ef60385c0e00,0x581602058081a07,0x1c0e070301c0c07,0x81a07038340e0d,0x3e41c0703018040d,0x7c1c0e070380e07,0x80e071707c1008,0x1c0e07038b80402,0x480e070381c5cf4,0x1c0402010080e2e,0x1c5c140381c5c0d,0xb86a2e038b82a07,0x1c5c02013dc5c07,0xb8042e010340402,0x80e02010081a02,0x85c12010b8042e,0x1c0e0d0381c0e2e,0x341a0d010081a07,0x1c682e170d01a0d,0x1c0e070381c1a07,0x81a07170b80e07,0xd0042e010d0040d,0x9c0e091b0d05c2e,0xd86c07038d81207,0x340e0d1389c1a07,0xd87241211088207,0x1c0e07038d87236,0x1c6c070381c6c12,0xd82807038d80e07,0x8c6c091b0540e07,0xd80e07048d80e36,0x1c6c070901c0e07,0x486c36038d80e36,0x1c0e07038d86c36,0xd87241069041a07,0x1c0e070381c7236,0xd872071b0d80e07,0x1c0e07038c07236,0x1c60100381c6012,0x1c0e07038c07c07,0x480e070381c60f5,0x1c0e300a01c0e30,0x1c601e1801c603f,0x1c0e300381df030,0x1c60071801c2407,0x1c6012038c00e30,0xc06030090c00e30,0x1c0e1a0d0683407,0x68381a0381c0ef9,0x1c0e3d180c07a1c,0x7034430381c0e07,0x1c0e3d180c07a1a,0xc07a07180c00e0e,0x80402010087a30,0x80402010080402,0x80402010080402,0x80402010080402,0x81602010080402,0x1c0402010080402,0x1181a077e035f6fa,0x8120b058242a0d,0x80402010080402,0x9fa02010080e02,0x80415050080402,0x804020a0500402,0x80408010080409,0x80415010080402,0x80402010080402,0x242a1503bf88c07,0x24160b04824160b,0x80402010080402,0x80402058080402,0x80402010080402,0x80e0201009fe02,0x280402010380402,0x80402040080402,0x80402010080409,0x80402010080402,0x80402010080402,0x80402010080402,0x1c1a06800340c02,0x2c1609068181a06,0x82a02010080409,0x80402010080402,0x381c07808380e02,0x2c16090482c1609,0x80002010080409,0x80002000080a05,0x80002010080400,0xc0600010080400,0x140002010080400,0x1c01020001c0005,0x800020001c0407,0x240003018000e02,0x8000200024160b,0x800000a81c0400,0x80400078080400,0x400,0x40b000140005,0x1207000000e00,0x40005000000b,0x80009010080007,0x600010001002,0x80402010080803,0x740402010080404,0x8041d010100802,0x10081d0e8100402,0x80802020080402,0x101602010101602,0x80802020080802,0x80404058080404,0x8080b02008080b,0x103a0b010101604,0x100f048181c3a04,0x101008020103a1d,0x1008090e808081d,0x100802020100804,0x103b050e8100802,0x10080404020080a,0x3e80000028000804,0x1000680000fb,0x810000000,0x80000058000212,0x4000002c0001,0x40c0017000000000,0x40007000005028,0x2c000b008000400,0x7000000007,0x40001000001800,0x20c00000000000,0x3a00000000000,8]) n104_cfg n104_l7 n104_len7 rfl (by decide +kernel)
def n104_d8_2 : List (List Nat) := [[w19,w73,w93,w118,w151,w168,w201,w218],[w73,w93,w118,w151,w168,w216,w218],[w93,w118,w130,w151,w168,w201,w218],[w93,w130,w151,w168,w201,w218],[w83,w93,w118,w151,w168,w201,w218],[w83,w93,w151,w168,w201,w218],[w87,w93,w118,w168,w201,w218],[w93,w118,w151,w168,w207,w218],[w93,w95,w118,w151,w168,w218],[w93,w118,w132,w151,w168,w201,w218],[w81,w93,w118,w151,w168,w201,w218],[w86,w93,w118,w168,w201,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l8_2 : LevelN true n104_T 8 n104_d8_2 :=
  levelStep_fast (nl := 125) (nx := n104_x7) (hintWords 512 7 [0x4000002c0200,0x2c020b008000400,0x1038000200,1,0xa000e8001000,0x340c00003f01a00,0,0x4100006000000000,0x7000008a45,0xe00,0x3f862070001c0e31,0x400e00808c40e00,0xe00038000e00,0x1c00140001c0007,0x3c1d038002800,0xc0623018c143a07,0x400e31038c40e00,0x2431180000031,0x7462300e81c6000,0x4180007000c46200,0x5000000a01c0e00,0x1c00000e8c0601d,0xe00,0x500e000e8003a00,0x74001d000c0001d,0x482c0b058482c00,0x58160b01058160b,0x2c2c0b0b02c1602,0x5816160581c1607,0x2c160b0582c160b,0x12c2c4b2589c2c0b,0x5824120381c4e27,0x8844220b01c0e12,0x2c3e1f110884416,0x244e1f0f82c160b,0x1c12270112c044b,0x80e0d0b0302407,0x8828220a0881422,0x201608058243e0a,0x4824122581c121f,0x2c3e4b1112c4407,0x480e120901c3e0b,0x2c3e1f0582c0e12,0x481612058483e0b,0x2c0e0b0382c960b,0x2c160b058481612,0x480e272592c4e0b,0x7c4422110880e12,0x48244b0387c160b,0x7c9622258880e12,0x1c24120387c160b,0x7c3e0b0581c2412,0x2c16020307c160b,0x2c160b01034160b,0x340406010341206,0x340c0c068080c09,0x181c0d050180e07,0x201609030281a0d,0x2c1a0604818100b,0x2c1a0b058581a0b,0x3816070581c160d,0x2c160b0582c1c0b,0x341a06068341a06,0x340c120681c0c0d,0x181c0d068180e07,0x2c161f030381a0d,0x341a070f818160b,0x341a0d0681c240d,0x481c070f82c161f,0x7c160b038381c07,0x2c160d0f82c161f,0x480e0d068341a16,0x7c1c0d070340e0d,0x2c1a0b0b07c160b,0x58160e0581c1607,0x340e0b0582c160b,0x881a0e038482412,0x480e1f0582c3e0d,0x2c1607090380e12,0x2c121f0582c3e1f,0x242a090a824980b,0x881207078241e4c,0x48120b058244409,0x2c0e0b0382c240b,0x2c160b058481612,0x884407090480e0b,0x1c120b058244422,0x2c12120901c2412,0x48120b05824120b,0x2c9a0b0902c240b,0x4816120581c1607,0x134280b0582c160b,0x500e120901c284d,0x7c160b0f8502814,0x500e12090489a07,0x7c160b0f934284d,0x1c2212038402407,0x7c160b0f87c160b,0x48160e05848160a,0x2c0e0b2702c240b,0x28160b0582c1607,0x88144e05038140e,0x280e1105040240a,0x9c1c4e07028160b,0x2c160a038382407,0x1c2412091380e0a,0x2c160a0502c160a,0x2c160e0582c1c0a,0x2c040e0582c040e,0x2c0e0b0b02c2c0b,0x2c160e058281607,0x38160b0582c160b,0x387e0e038381c0e,0x381c0a070280e0e,0x2c160b05028140e,0x38040e04838140b,0xfc1c07038241c02,0x281c0a0381c1c0e,0x281a0e070381c12,0x201608058241402,0x544e3f2881c120a,0x38140e288381407,0xfc1c0a0502c160a,0x28160b050381407,0x2c04060502c160a,0x2c16020682c160b,0x80c02068240c0b,0x187e0d03818120d,0x381a020501c0e0d,0x2c120a050281a06,0x2c0c09050201608,0x34160d0582c1a0b,0x2c140b0382c0e0b,0x18160b0582c160e,0x187e0d030340c0d,0x280c0d050280e0d,0x28160b0582c140a,0x280e15068341a07,0x28160b050281a0d,0x281c0a038fc1c0a,0x28160b05028160b,0x242a092902c1609,0x1c2a091f854120e,0x242a0a04948a409,0x2ca60b07024160b,0x14c160a0581c1607,0xfc0e0b0582c160b,0x41c1c0e0a8280e0e,0x5014090582c120a,0x2c16090a8280e3f,0x90582c1209]) n104_cfg n104_l7 n104_len7 rfl (by decide +kernel)
def n104_d8_3 : List (List Nat) := [[w4,w76,w93,w118,w151,w168,w218],[w61,w93,w118,w151,w168,w201,w219],[w93,w115,w118,w151,w168,w201,w218],[w62,w93,w118,w151,w168,w201,w218],[w93,w118,w146,w151,w168,w201,w219],[w93,w118,w149,w168,w201,w218],[w93,w118,w151,w168,w199,w218],[w10,w93,w118,w151,w168,w218],[w93,w118,w133,w151,w168,w201,w218],[w80,w93,w118,w151,w168,w201,w218],[w93,w118,w151,w168,w178,w201,w218],[w77,w93,w118,w151,w168,w188,w201,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l8_3 : LevelN true n104_T 8 n104_d8_3 :=
  levelStep_fast (nl := 125) (nx := n104_x7) (hintWords 512 7 [0x150a8022b0381c0e,0x158ac0a05028040e,0x881c572b008ac02,0x28a8540515c1c56,0x1501c0e2a0581c54,0x1501c5607150ac0e,0x88ae54838501c0e,0x150a80e2a15c1c54,0x58a80e2a1583c54,0x150ae542b950ac54,0x158ac562a150a854,0x15014572b038ae56,0x8828142b15c1454,0x150140a2a1501457,0x2c1602048201454,0x241008040081009,0x18122304824121f,0x2414090307c1218,0x7c16080f87c0c0a,0x2c100b0402cb208,0x201608058201608,0x18b40904824100b,0x170145b030600c09,0x7c1008068181406,0x16c4e090c1681206,0x203e0905024b409,0x16c305c0507c3e08,0x28b6080416cb80a,0x8101f0f820101f,0x34040809834160b,0x201a0b05820160b,0x2c100b0402c160d,0x201608058201608,0x4c100804058100b,0x81a09030201008,0x340e06048340406,0x280c07038340c18,0x18140d068181c0d,0x81012040341009,0x340c0d030241a06,0x180e0d030601a06,0x201a08030340c0d,0x341a07068181008,0x341a0d0681c300d,0x601c070f820101f,0x7c1008038381c07,0x2c04080f820101f,0x2010020402c160b,0x8ba02030244608,0x6030060381c1206,0x500c0a0981c0c18,0x201206050182813,0x2c1009030081008,0x2016080582c100b,0x2c100b0402c100b,0x181008040201608,0x1830180308c0c5d,0x182606098180e18,0x1740e06040201008,0x8cba23038604618,0x4c0e1f040203e5d,0x2010070984c0e18,0x2c021f040203e1f,0x4040105978021f,0x40208008040401,0x41601058040208,0x412090402c020b,0x8c021f0087e101f,0x603064009600402,0x203e0a329941464,0x7c0208040043e08,0x414013207c0218,0x160040101008040a,0x4b002008084601,0x404020f8040423,0x60ca0a0787c0402,0x1901008321881464,0x203e1f040203e0a,0x2c100b0402c100b,0x201608058201608,0x54120804020100b,0x540e180c01c1215,0x241008048547c3e,0x240e15048602a09,0x241008048f8123e,0x242a15038607c07,0x241008048241008,0x201608058201608,0x2c100b0402c100b,0x381008040201608,0x1c1c3f0388c1c66,0x20100a050381c0a,0x1c2a231f9980e0a,0x20100a0508ccc0a,0x5414071f854140a,0x20100a05020100a,0x5028080582c100a,0x1c46673388c2814,0x203e070a0504414,0x201608058203e08,0x2c100b0402c100b,0x19cce23040201008,0x203e07110880e23,0x8846143381c3e08,0x200e1f040203e07,0x201008040203e08,0x2010020404c1008,0x4c1008040081008,0x201008040201008,0x201008040201008,0x201608040201008,0x42a120704858d009,0x5826130501e1616,0x201008040201413,0x81002040241008,0x201008038201008,0x54140804020110c,0x202814040201008,0x201008040201008,0x438130d340240408,0x20100a049a01207,0x280f0f098281008,0x201008040201013,0x201008010201008,0x201608040081008,0x241002040081008,0x201008880201008,0x20100e040201007,0x201008010201408,0x202408040201008,0x201008040201008,0x201008040201008,0x201008040201008,0x4441a06048181a09,0x181c0d0501c1a06,0x20100804020140d,0x241a0d048201a08,0x201409068240f12,0x1e260e050201008,0x201008040201c0a,0x201008040201008,0x200008000140a00,0x200002040201000,0xc0600040200400,0x140008040201000,0x200e000001c0005,0x1c1008000200007,0x2010080000c0600,0xe00038000008,0x1000010001200,0x140000000000002,0x8058000a00,0x1c0007004502607,0x1000040001008,0x20000700020000a,0x1008040001008,0x1c0e030000c0002,0x34d20785424d207,0xe00028140111,0x100b038100e00,0x222a08058000808,0x1a42c070000c0600,0x202402039a42412,0x1c0e0b0382c040b,0x1c0e160381c2407,0x1e2e073b4583007,0x6230040e8103a07,0x1c0f191501c2c07,0x10081d0e8100e07,0x24091a040201018]) n104_cfg n104_l7 n104_len7 rfl (by decide +kernel)
def n104_d8_4 : List (List Nat) := [[w19,w77,w93,w118,w151,w168,w201,w218],[w77,w93,w118,w151,w168,w201,w220],[w61,w77,w93,w118,w151,w168,w201],[w77,w93,w118,w168,w193,w201,w218],[w26,w77,w93,w118,w168,w201,w218],[w77,w93,w118,w146,w151,w168,w201],[w1,w77,w93,w118,w151,w168,w201],[w77,w93,w118,w151,w168,w216,w218],[w77,w93,w118,w151,w168,w201,w221],[w34,w77,w93,w118,w151,w168,w201],[w93,w118,w151,w168,w182,w201,w218],[w93,w118,w151,w182,w201,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l8_4 : LevelN true n104_T 8 n104_d8_4 :=
  levelStep_fast (nl := 125) (nx := n104_x7) (hintWords 512 7 [0x10080b02c0800,0x2c040b0201c1008,0x10081d0381c040b,0x103a1d0201c2c1d,0x102c08040202c04,0x42c2c6d030180c09,0x140a0006818da07,0xc0007000000e00,0x480c6d0b01c0003,0x1c0c070301c0c6d,0x1c0e160b01c0e16,0x200e070381c311b,0x201008058201008,0x201008040201008,0x201008040201008,0x201008040201008,0x20100804020100b,0x201008040201008,0x200408040481002,0x60f0090b1e81208,0x2014163d828f016,0x6012183d0241009,0x24100a049e81278,0x201008040223808,0x20f60a3c060f60a,0x201018040201008,0x240804040201008,0x101204010102408,0x81208020241602,0x100809020201008,0x24091d048101204,0x241004020100809,0x20080804024081f,0x100804020101a08,0x100804020200808,0x743e0b0402cb208,0x2c100b040740804,0x10081d020743a04,0x74085b0b458b61d,0x243b1e02074081d,0x740804020100804,0x1c0e2f050103b1f,0xbc0e04868bc0e04,0x1c08071781c080d,0x100404038100e2f,0x500807021d00802,0x804040a8100e04,0x80e2e010b82402,0x80804010b8042e,0xbc0404020085c04,0x45c0e07090080407,0x1d008043a01c0e07,0x605e04022010004,0x10120904c78082f,0xbc08070201c0e07,0x100804038105e07,0x10e804021d00804,0x74121d020100804,0xd83a090e8243a09,0x24121d04874e01d,0x743a1d0e8740e09,0x24e01d048743a09,0x243b0e380243a07,0x740e70048762470,0x503a090e81ce009,0x24121d0a874121d,0x1c00e36380d82470,0xd83a1d380d8e036,0x240e70049c0121d,0x743a810381c0e07,0x243a700c1c03a81,0x740e810e81c3a81,0x743a090e9c00e70,0x20081f048203a1d,0x3c1208020041004,0x200801010040404,0x200808008080802,0x40804020101004,0x8021f05804165e,0x40209010041201,0x2c0201040040208,0x408010e8041601,0x240209008264009,0x46e3064009d00804,0x2002040e8740864,0x241201908240208,0x1d00801020040801,0x41404008101201,0x103b220e8100809,0x4040101008080a,0x64604008080201,0x100209040040808,0x200801020200218,0x101008040200801,0x100404008200808,0x101004040100202,0x41008008100804,0x40201008041608,0x10021d008200208,0x603086008100801,0x1002040e8740886,0x40801020240274,0x1fc081d0c0740804,0x43c64070e81c0e32,0x740e1d898c80e1d,0x1c3a3e0e81c3a10,0xc80e1d8a01c6432,0x503a070e8480e32,0x480e1d1f8740e1d,0x740e30190c02432,0xc06430190746430,0xc80e1d180743a32,0x2150a1d0901c6407,0x1c0e078c81c0e1d,0x60641d390743a72,0x740e070ec7c3a32,0x743a1d0e8740e07,0x28141d0c0743b22,0x1c3a32038c83a0a,0x2010080e8743a1d,0x201008040201008,0x2010080402c1008,0x201008040201008,0x201608040201008,0x201008040201008,0x200408040201008,0x250482048200408,0x21d0e0a0381c0e07,0x490100804020100a,0x240e070481c0e09,0x201009040281282,0x280e07038281008,0x201008040241007,0x102408048100808,0x241602020240802,0x601204010241004,0x100809020241204,0x100808040201204,0x200807048200804,0x100804020101004,0x1c1008020201009,0x2c2408020100804,0x7408040e81c1608,0x743a04058201608,0x1c0e1d020103a04,0x74081d0e8100e07,0x100804048740e04,0x103a070e8100804,0x14000d0b0581a0a,0x4e000b0580005,0x2c00020b09d1016,0xc06000589c0400,0x1400091188c1200,0x1a0d0a8000a0c,0x341a8944034000c,0xe88010001800,0x241a23048000603,0x180c068001200,0x24000d000542a09,0x541200078300400,0x400,0x24000c028000a15,0x4943289000380009,0x242a0e0a8003200,0x2400231188c0009,0x2814930001400,0x241215050540014,0x12000408c1000,0x342c160680c0003,0x584e16048341a09,0x8c120e0b0641c27,0x241a0c068241223,0x381a89068301a15,0x24120d118241c0d,0x34120d0a824180d,0x2412090a8241a09,0x541c19938641c0c,0x3846090488c4609,9]) n104_cfg n104_l7 n104_len7 rfl (by decide +kernel)
def n104_d8_5 : List (List Nat) := [[w68,w93,w118,w151,w201,w218],[w93,w118,w151,w168,w209,w218],[w69,w93,w118,w151,w168,w218],[w70,w93,w118,w151,w168,w201,w218],[w93,w101,w118,w151,w168,w188,w201,w218],[w93,w101,w118,w151,w168,w216,w218],[w93,w118,w151,w168,w172,w201,w218],[w93,w118,w128,w151,w168,w201,w218],[w51,w93,w118,w151,w168,w188,w201,w218],[w51,w93,w118,w151,w168,w216,w218],[w53,w93,w118,w168,w201,w218],[w93,w118,w151,w168,w210,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l8_5 : LevelN true n104_T 8 n104_d8_5 :=
  levelStep_fast (nl := 125) (nx := n104_x7) (hintWords 512 7 [0x1c24070381c0e07,0x48120749034120d,0x24240e038482407,0x1c2c07068240e23,0x580e0e048340e09,0x3412091181c1207,0x241c0d07034120d,0x34120d048241a23,0x384609048241209,0x34120d0b0581a09,0x38441611058120d,0x244623048382c14,0x342a0906a4c1a09,0x381a0e068881a22,0x24c1a09048344609,0x34120d048344409,0x392609048242a09,0x8c1222070502814,0x28120e118241223,0x34140e050581427,0xfc7c0a048281a09,0x24140a048f82a0a,0x341a09068582c0d,0x8c12270b09c2c09,0x34120d068241223,0x241a2304a501a3f,0x241a1504a541a09,0x244623048241209,0x241604058240404,0x240808048080802,0x100404048101a09,0x8c1209020240802,0x101204038241204,0x24080a02024080a,0x103a060f87c0c09,0x103e1f0f87c3a04,0x243e09020103a1d,0x183a04020741204,0x103a1d022580d28,0x74080d048241204,0x100804048744204,0x240804048100804,0x28081d948740804,0x100804020241204,0x581a000b01c0004,0xa000b0040001,0xc000000000,0x92000002400,0x7e00000004400,0x6ca00017,0xd000000006,0x1000001a00,0x34000004800020d,0x12a000000000,0x18001d000000000,0x4836070d8480000,0x341b0d8680e00,0x22000000d800341a,0x229141d0a000001b,0x407c0008040341d,0x24a891f0000e00,0x500012038f8003e,0x28000a0502800,0x783a3e000fc283e,0x40201a948747c00,0x4a8001a1f000201a,0x7000000d2251000,0x4000000e869141d,0x7c00,0x201d000747c00,0x74008a000741c0e,0x341a0d068003a00,0x99000140a00,0x8000b000081a99,0x24000301800160d,0x140a0d000244623,0x34000d00034000d,0x3400020001c1a0d,0x240003018001a0d,0x340009000241a0d,0x2400000a8541200,0x341200078340400,0x240000d000000400,0x240005000140000,0x540000448000009,0x14000008c0009,0x24120a00050000d,0x1200040341000,0x7c3e1f0f80c0003,0x100409058240404,0x7c3e1d020103a0b,0x10081d0e8103e1f,0x341209020101209,0x10121d010101009,0x341a0d068741a04,0x341204020743a04,0x80809020240809,0x241204048100404,0x240807048240823,0x101404048101404,0x243a0d020741209,0x101204050100804,0x100809020101204,0x24080a02076561d,0x804020100809,0x5000340007,0x68000000,0x8000004800020d,0x1a00000240001,0x34000d000000000,0x4e0100005320d,0x68001a00,0xd00000000d,0x1000240001,13,0x12c,0x6824000008c001d,0x4034120d01c0007,0xe00080f80010,0x500007000f80089,0x28000a0002800,0x4ac3a3e000783a3e,0x6834000d264781a,0x13299000013200,0x3a8a450742800,0x6820100d040343e,0x34894c8025800,0x3a1a450742800,0x1f0002000,0x3a00000500010,0x228001d0a044001d,0x1c12000e8003a00,0x241a09068241a09,0x341207078241e0d,0x341209048241a09,0x1c0e070381c2c07,0x8c0e09038580e0e,0x381a07068480e09,0x1c120d118241c0d,0x8c12120701c2412,0x34120e118241207,0x1c1a070b01c2c07,0x580e0e0381c0e07,0x341a070b01c2c07,0x1c1b2d0901c1a0d,0x601a0e068381a12,0x4824120681c300d,0x34280d0a0341c07,0x380e100901c1a14,0x501c12038480e11,0x280e]) n104_cfg n104_l7 n104_len7 rfl (by decide +kernel)
def n104_d8_6 : List (List Nat) := [[w67,w93,w118,w151,w168,w218],[w93,w103,w118,w151,w188,w201,w218],[w93,w118,w151,w168,w188,w191,w201,w218],[w75,w93,w118,w151,w168,w188,w201,w218],[w19,w93,w118,w151,w168,w188,w201,w218],[w19,w93,w118,w151,w188,w201,w218],[w93,w111,w118,w151,w168,w188,w201,w218],[w61,w93,w118,w151,w168,w188,w201,w218],[w93,w118,w168,w188,w193,w201,w218],[w93,w118,w188,w193,w201,w218],[w26,w93,w118,w168,w188,w201,w218],[w93,w118,w143,w151,w168,w188,w201,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l8_6 : LevelN true n104_T 8 n104_d8_6 :=
  levelStep_fast (nl := 125) (nx := n104_x7) (hintWords 512 7 [0x281c0a0b0280e0a,0x48142205034140d,0x28140a038441410,0x1c2c070b01c1a0a,0x280e070381c0e0d,0x341a0d068282c07,0x343c0a038342407,0x1c2412090340e0a,0x1c240a050541a0a,0x1c0c060381c0c0a,0x580e0d038340c0d,0x1c1c070701c2c07,0x341a06038180c16,0x340c0c068341a06,0x19369b068341a0d,0x341a06968381a0d,0x340c06030180c0d,0x340c070381c1a06,0x340c06030181a06,0x341a0d068341a0d,0x381c0e068180c0d,0x181c1803018300e,0x4800070381c1c06,0x1c0007058001600,0x2400038000000,0x970000012,0,0x16000000000,0x40000000012f,0x16000f8000000,0x5c0130000000000,0x482407038000000,0x140a00090340e07,0x580e07000000e00,0x5c0e000180c0002,0x4824070381e6207,0x1607000000000,0x480000090000e0b,0x1c0e070b01c0e07,0x2784e0703cc80e9e,0x4cc54070b01d3c27,0x7c26422104c0e07,0x5800070007c160b,0x1c0e00,0x2e00000000000,0x5800000b0581a18,0x340006038000016,0xe0003848000d,0x26800000340000,0,0x240e000000135,0x600000000000006,0x34000d000000c00,0x1a00000341a06,0x1e0c06800000d,0x180000068001c00,0x581a0d068180c00,0x2c00028140006,0x580003018002c00,0xa05000580c06,0x603000481a0d,0x30180c06,0x140000000000000,0x4d80000000000a00,0xc0003000000c00,0x481a169b8340e0d,0x2c100b040581a07,0x1c0005028001a0d,0x30180681c0000,0x340c18068000603,0x342e0d4e8353a06,0x741a18068341a0d,0x383006030103a04,0x103a1d020381d38,0x1c0e16020201004,0xa050005c2e16,0x1c0c009c8000c07,0x2000080481c0812,0x2412030240004,0x80400d068000603,0x1a2c18058201608,0x5c1a20100800c20,0x34313a0c0342e0d,0x600c0602074081d,0x743a040c062793b,0x203008048127a04,0x48240709034081e,0x480012000480e07,0xe00010482407,0x1c00000601c0e02,0x480e120000c0600,0x1c1a00038340e07,0x340e07038480e12,0xc000c06800000c,0x300d0c0340003,0x48000c090001a0d,0x24009f0642400,0x60001203cfc4412,0x18000c0002407,0x88000c000080002,0x6044000a0002800,0x6000350c0d40018,0x30000c000000000,0x481a030000c0000,0x4a5c120684824f0,0x64240c068341932,0x4a2e120c0487e12,0x341a0d060342492,0x601a3f068641a0c,0x301a0d06032740d,0x62803f0c8647e0c,0x301a0c068328218,0x647e191f834180d,0x2251200090000e00,0x30180c002251200,0x1200078001200,0x224000000000000f,0x482407090491200,0x482407000000e07,0xe07090000e00,0x1c2407090000603,0x1c0f340001c2407,0x6030001c0e07,0x4d024000c0603018,0x480142110480000,0x70001c2400,0x880014000500022,0x4618118001218,0x22110030000c0009,0x40001000140a00,0xa00028140027,0x8800000000d,0xc000000000,0x2000001a00,0x7e00000004400,0x1800000140005,0x240001060000000,0x140000,0x143,0x8c001d]) n104_cfg n104_l7 n104_len7 rfl (by decide +kernel)
def n104_d8_7 : List (List Nat) := [[w12,w93,w118,w151,w168,w188,w201,w218],[w93,w118,w146,w151,w168,w188,w201,w218],[w93,w118,w151,w168,w188,w216,w218],[w93,w118,w151,w188,w201,w216,w218],[w93,w118,w151,w188,w216,w218],[w8,w93,w118,w151,w188,w201,w218],[w32,w93,w118,w151,w168,w188,w218],[w93,w118,w151,w168,w185,w188,w201,w218],[w93,w118,w151,w168,w185,w201,w218],[w14,w93,w118,w151,w168,w188,w201,w218],[w14,w93,w118,w151,w168,w201,w218],[w18,w93,w118,w151,w168,w201,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l8_7 : LevelN true n104_T 8 n104_d8_7 :=
  levelStep_fast (nl := 125) (nx := n104_x7) (hintWords 512 7 [0x22512000b0000e00,0xd000000000,0x5c0000000000002,0x400014ca668800,0x68140027,0xc000000099,0x300000000240001,0x5140000000000000,0x740000000000000,0x1c00793c8004600,0x40001060000016,0x1b4600460300b,0x2480000000341800,0x51c0000000000000,0x240001090000000,0x120000d200000,0x29200,0x40000060000005,0x3c0000008001200,0x60000000,0xa50000000,0x1204000000000,0x1c24120008c1000,0xa050001c2412,0x1c2400090002407,0x480007000482412,0x480e00000480e07,0xa050001c2407,0x480f350001c2407,0x8844070381c2407,0x603018110880000,0x4f8248b000480018,0x11600a10491200,0x40003e00040003e,0xa00000000000,0x8824009a8480005,0x24070c0002407,0x500014000880018,0x603c000c0604400,0x440011060001e,0x1c12090a8240e,0xa80000090000a05,0x24030c80c2400,0xa8241900000243f,0x480005028005412,0xc32031f8002412,0x320d070fc0019,0x382e0e0c8701a00,0x64000000000013b,0x116000c8011600,0x14000d000001a00,0x64000a1f8000a00,0x2a0a1f8003200,0x1a0000054323f,0x4800000b802960a,0xfc0019018fc0012,0x480019000643203,0x22c24f909049e212,0x4a66129784a0c8b,0x4642418090fc2419,0x4824129622d172a,0x4e07e3f0c8647e3f,0x1028a40a1cf03018,0x61174a458651619,0x547e190c8fc7e8b,0xfc323fa6860314c,0x340600018000619,0x480000068000600,0x240006800180d,0xdde19090001c0e,0x480e12070000600,0x480005028000e12,0x6030001c0000,0x140a00038480e12,0xc06000381c0e00,0x180705c1c00,0,0xa000140005,0x17000601400,0x4800070000c0003,0x440e000881c00,0x3bc2422000000000,0x14000a0001400,0x481c22000880022,0x140a00038482407,0x482407000000e00,0x480e07090000e00,0xa050001c2407,0x1c0e0e0001c1c07,0x601c170701c0e07,0x48013f092900000,0x22000a8014800,0x140005000440015,0xe00038381c00,0x3c170f0001418,0x1c2c070b2753a0a,0x4d93a180fa743e9d,0x2753a07068481a9d,0x29831400c29a7a18,0x74081d028000a00,0xe00038000004,0x60314ca58626c18,0xc00080b85c0000,0x743a04000000003,0x1000170c05c0004,0x103a1f0f87c3e09,0x103e1f0f87c3a04,0x2c08020482c1202,0x241204020743a04,0x613a1d020103a04,0x242409048113a18,0x103a1d020240808,0x741204048601204,0x240804048743004,0x100404048100404,0x100809020100804,0x243009048100809,0x74301d020240808,0x101218048101404,0x24080a020240809,0x100809048101404,0x2c00038000804,0x3018,0x8000027200,0x8040200c0000000,0x311a0c07c0000,0x5040000000800000,0,0xa68000000,0x1204000000000,0x2c1202000602e00,0x601209010241600,0x400010001200,0x12000c0240009,0x24080a00024000a,0x14001f0f87c3e09,0x3e000007c0005,0x243e09020000603,0x800005028001204,0x603000800000,0x600000020241204,0x1200,0x600000028000a00,0x1200020280000,0x240400020000800,0x24120b0004c1609,0x24000d048242402,0x1200010000400,0x1400048003009,0x181209020280009,0xa05000183e1f,0xc06000f800001f,0x140004048240800,0x1a00000180005,0x101209020000603,0x9000340000,0x140005000000000,0x101400000600000,0x100004000001200]) n104_cfg n104_l7 n104_len7 rfl (by decide +kernel)
def n104_d8_8 : List (List Nat) := [[w19,w93,w118,w151,w168,w174,w201,w218],[w93,w118,w151,w168,w174,w201,w218],[w19,w61,w93,w118,w151,w168,w201,w218],[w19,w93,w118,w168,w193,w201,w218],[w19,w26,w93,w118,w168,w201,w218],[w19,w93,w118,w146,w151,w168,w201,w218],[w19,w93,w118,w151,w168,w216,w218],[w19,w32,w93,w118,w151,w168,w218],[w93,w102,w118,w168,w201,w218],[w93,w118,w151,w168,w205,w218],[w93,w118,w125,w151,w168,w218],[w55,w93,w118,w193,w201,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l8_8 : LevelN true n104_T 8 n104_d8_8 :=
  levelStep_fast (nl := 125) (nx := n104_x7) (hintWords 512 7 [0x740c060b0183e06,0x180c18030740804,0x1000040e8740808,0x580c0d030000c09,0x182c06038180c16,0x180c06030800c06,0xa000c0340c06,0x383000030000e05,0x3018000000,0x103a060f87c0c00,0x103e1f0f87c3a04,0x2c08020482c1202,0x7c1204020743a04,0x7408040e8240809,0x241204100183006,0x740809020341208,0x34120904810081d,0x10121d0c0103a04,0x101204010101204,0x100804020100802,0x243009048100804,0x74301d020240808,0x101218048101404,0x24080a020240809,0x100809048101404,0x2c1018030180804,0x10081d03018100b,0x103a1d020600c1d,0x1c0c16020201004,0xa05000180c06,0xc0600030000007,0x580c16030180c00,0x180c06100180c06,0x8000e0c0601a06,0x1c040d038000e07,0x180c068000e07,0x34000200008000d,0x1a000a0001a00,0x340035068340022,0x481a0706834300d,0x1a07000000e07,0xa40003018000e00,0x3400070381c5207,0xd0681c1a07,0x340003018001a0d,0x1a12000341a0d,0xe12000002400,0x340000000000007,0xc0003000001a00,0x1e00078001200,0x1c0007038480009,0x4d000070381c2437,0x500014000880012,0x4618048004400,0xdc0007000243023,0x1120d002251200,0x1a0d,0xdc0e1206a240089,0xe000001c0e12,0x1c6e071b8000603,0x1c24079a0000e07,0x34300d0000c0600,0x480000090000018,0x6000001c0007,0x3400010002c0203,0x29c00000240200,0x40009008001a00,0x20f000000009,0x200000000000000,0x580e003c8340800,0x34011b0c0340000,0x340000030000006,0,0xa00000000000,0x6000000000,0xe07090000000,0xe07038483607,0xf8001000040003e,0x44007784a6a00,0x600022000500014,0x6830180f0003c18,0x1400070906c0e12,0x6c0e000001c0005,0x1c36070d81c0000,0xe07000140a00,0x441a038480f35,0x6034180d0883800,0x12000480000,0x140005000000000,0xe00038381c00,0x1400000880022,0x38000a00038000e,0x1c240e038000e07,0x2200070000e07,0x240e00054000e,0x281c0e000781c0a,0x381c00070000e00,0x394600,0x38000e000481c00,0xe120701c1ca3,0x1c0000038000a05,0x140a0003ab40ead,0x380e0e0001c0e00,0xe518394607,0xa00000480012,0x1c1200038000e05,0x1c0e12038481212,0x1c24070901c0e07,0x242a090488c0e09,0x3c120f492481292,0x244409110242407,0x1c2412038241209,0x8c4609110884422,0x482407090480e09,0x8c46090481c4609,0x1c24070901c2409,0x480e070381c0eae,0x1c24070901c2407,0x4824070a2b95c14,0x6030140a0502807,0x4824125701c3018,0x2b828ae0a2b82807,0x480e100901d5c14,0x502812038480e11,0x280e12038382814,0x1d5e07090282407,0x480e0a0381c0e07,0x2bc1c0a07038140a,0x280e0e0901c2a0e,0x8814af050281c1e,0x1c220a08088240a,0x2bc0e0a050281412,0x555e0a038482412,0x1c0e0a03848140a,0x49240c090480e07,0x482407090480e92,0x480e0d0901c2407,0x1c24070681d2407,0x340e12038480e12,0x881a91068341a0d,0x2481a920c034300d,0x244440d49035240d,0x12222]) n104_cfg n104_l7 n104_len7 rfl (by decide +kernel)
def n104_d8_9 : List (List Nat) := [[w55,w93,w118,w151,w216,w218],[w52,w93,w118,w168,w201,w218],[w93,w118,w151,w184,w201,w218],[w56,w93,w118,w151,w201,w218],[w93,w108,w118,w151,w168,w213,w218],[w61,w93,w118,w151,w168,w201,w213,w218],[w93,w118,w151,w168,w201,w211,w218],[w93,w118,w151,w168,w201,w206,w218],[w4,w60,w93,w118,w151,w168,w218],[w4,w61,w93,w118,w151,w168,w201,w218],[w4,w93,w118,w151,w168,w196,w218],[w111,w118,w139,w151,w168,w201,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l8_9 : LevelN true n104_T 8 n104_d8_9 :=
  levelStep_fast (nl := 125) (nx := n104_x7) (hintWords 512 7 [0x3bc24120381c0e07,0x482412038493007,0x4824070901c4412,0x1d60070901c2407,0x480e12038480e12,0x2444489582c11207,0x24430180c0604491,0x2c112b044ac122b0,0x241a09488892222,0x34120d04834120d,0x241a0906854123f,0x581a0904824120a,0x292016138581a16,0x244623048282c14,0x341c0a480347e0d,0x5014090688c120a,0x8c46090a828283f,0x581a09050281209,0x582a0d068581a16,0x5826190504c2c13,0x341416098282a0a,0x881a3f068341a0d,0x282a0a06d3c1c0a,0x547e0d0a8281a1e,0x54320d0a8281a15,0x64140a0a834140a,0xfc7e0a0a828323f,0x78140a05054140a,0x1c24070381c0e07,0x482407090340e0d,0x28240a03848240a,0x1c2c07068280e12,0x580e0a038340e16,0x341a0a0b01c140a,0x28140d070281a0d,0x29220d050281a1e,0x28140a050541a0a,0x340c0a06834140a,0x581a0d068340c0d,0x382c0e070582c16,0x181406030281c0e,0x24c1a0d068281a0d,0x341a0a068341a0a,0x341a0d0682a9e22,0x28140a055401c0d,0x181a06068181a06,0x180c0a05028140d,0x34440d068341a0a,0x281a0d068341a0d,0x38280e070280c06,0x281406030281c0e,0x4c3a0a050180c0a,0x743a03070742c1d,0x743ab20180c3a03,0x101c1d0e80c2803,0xc080801874121d,0x203a1d070743a09,0x10141d2e02c3a1d,0x343a1d02010081d,0x103a1d0e875661d,0x743a0e05074081d,0x7412040e8743a0e,0x7c3e1f020383a1d,0x7c3e1d020103a1f,0x10081d0e8103e1f,0x2c08020482c1202,0x10081d020241204,0x28080e070381c1d,0x241204020383a1d,0x24080902020120e,0x50081d04810120e,0x10120402010121d,0x100404048101204,0x100804020080809,0x1014040e8503a04,0x240807048881209,0x101204020241204,0x10080902020080a,0x24120404810080a,0x10081d0307c3e06,0x74081f0f87c3e1d,0x24160901010081d,0x243e090202c0802,0x183a04020741204,0x103a1d020880c22,0x101a09040241204,0x101a09048240809,0x1008090e850081d,0x80809020100804,0x100804010101204,0x28081d0a0740804,0x100e09110241204,0x240804048240809,0x101204040101404,0x240809020101404,0x340d50070341a09,0x340c0a050281a06,0x881a06068340c0d,0x280c06050341a06,0x341c0e050581c0a,0x34140d068281a0e,0x381c0a11038140d,0x183c0a050281c0a,0x341a0d068181a0d,0x180c0a0b0582c16,0x340c0d030340c0a,0x341406030281a06,0x18140d110341a0d,0x741406030281406,0x10101d058743c1d,0x2d03a1d020103a04,0x743a040e874401d,0x183a060e8183a04,0xc061d018743a03,0xc3a03070743a06,0x18141d0e8743a14,0x743a0405074081d,0x743a1d0e8343a06,0x756a080e8743a0a,0x743a0a05028100e,0x881c1d0e8383ab6,0x741c0e0e8381c1d,0x2d40c1d04074101d,0x2e03ab75a8740c0e,0x2d426b50ead570b5,0x743a06030741c1d,0x380c0e030740cb7,0x741c1d030381c1d,0x7428b70e8740c06,0x503a1d070756e22,0x383a1d0e8743a1d,0x180c1d070741c22,0x2c160b0a0383a1d,0x1012040907c1209,0x240809020240809,0x100e0904812a209,0x280809020280809,0x2c1606a90241204,0x340c1d020103a1f,0x2c081d0e8101a06,0x7412040582c160d,0x2c3e0b0f8740804,0x2c1604020743a04,0x10121d068103a04,0x100804020100804,0x28081da98740804,0x1008040202c1604,4]) n104_cfg n104_l7 n104_len7 rfl (by decide +kernel)
def n104_d8_10 : List (List Nat) := [[w118,w139,w151,w168,w201,w218],[w49,w111,w118,w151,w168,w201,w218],[w93,w111,w118,w151,w168,w187,w201,w218],[w93,w118,w151,w168,w187,w201,w218],[w61,w93,w111,w118,w151,w168,w201],[w93,w111,w118,w151,w168,w201,w220],[w93,w111,w118,w168,w193,w201,w218],[w26,w93,w111,w118,w168,w201,w218],[w93,w111,w118,w151,w168,w201,w216,w218],[w93,w111,w118,w151,w168,w216,w218],[w32,w93,w111,w118,w151,w168,w218],[w78,w118,w151,w168,w201,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l8_10 : LevelN true n104_T 8 n104_d8_10 :=
  levelStep_fast (nl := 125) (nx := n104_x7) (hintWords 512 7 [0x341a090b02c160d,0x38140706cdc0e09,0x24175405824140d,0x2c0e0b0682c1352,0x2c1616058281607,0x26aa0d0482c160b,0x241409068240f56,0x1eae1305024160b,0x24120b05824260a,0x4c121f04824160b,0x10081d030203e08,0x74081f0407c101d,0x20080804010081d,0x100404048101008,0x5601209020240802,0x101204090241204,0x24080a02024080a,0x340c1d020103a09,0x20081d0e8101a06,0x74120404020100d,0x100804048741a04,0x100804020100804,0x20080a02076b21d,0x240804020100808,0x26b0090fd44121f,0x1a09058201608,0x101209020000a05,0xe9d04a741200,0x180c09048000603,0x24120d068201a06,0x740809068340809,0x743004020103a04,0x740804020283b5a,0x34080804010081d,0xa050007c2c1f,0x4160f8000016,0xc000b0f808000b,0x121f0f8240003,0xd068000a05,0x1800068353a0d,0x6030001d3a08,0x340000048342e09,0x1a000c002b618,0x80009000080009,0xa00000000000,0x600000048240005,0x2430000c002bb5c,0x280009002740009,0x2414000a0002800,0x2400084e8200009,0x101204018000600,0x24120f048240809,0x24080402010080d,0x100804020101204,0x101209a90243e09,0x103a060f87c0c09,0x103e1f0f87c3a04,0x101a09048103a1d,0x240809020100804,0x10081d020100804,0x74080d030340c1d,0x243a0d02074081d,0x740804020100804,0x2c1608050103b5e,0x20160b06822a80d,0x2c100b0402c100b,0x201608058201608,0x78100804058100b,0x241209048201008,0x241409068241a09,0x34135f0f0340c0a,0x281a06068181206,0x241209048280c0d,0x34120d0c0241a0d,0x3410080f0241409,0x38140e0c038140d,0x201c0a0f020101e,0x1c6802020781c08,0x10240d010d2aa0d,0xd05234068d01a07,0x106804020346829,0x106834020105234,0x341a07020341a0d,0x1c1a0d06812b618,0x80802020340812,0x102804068101a04,0x34420d02054080d,0x101a0d068341a0d,0x34080d068101a04,0x241a04068346a0d,0x113a185e0101209,0x1008044e8d40818,0x340804068100804,0x243a04020100804,0x74121d04874121d,0x243a090e8243a09,0x743a1d0e8341209,0x24121d0e8743a1d,0x48121204d581207,0xdc72371c834121d,0x2043a1d408e46e39,0x8c12090e824121d,0x24121d0c024121d,0x243a140e8243a07,0x601a09048742a1d,0x25021d0ea053a0d,0x204121d048241218,0x243a1840874301d,0x743a1d0e8743a09,0x74241d0904c3a07,0x743a08050743a0a,0xa05000383a0b,0x1c3a00ae0003a1d,0x50061d0a8003a12,0x102a000e850061d,0x81400074121d,0x383a1d1f8743a09,0x740c0a0e874140e,0x2f03a1d0e8381c1d,0x103a1d0e8743a1d,0x10141d02028081d,0x743a1d0e810080a,0x74081d0e8103a1d,0x487b57a981c7a12,0x6c7a1a038742559,0xf4361d0d0f43a3d,0x747a1d0e86c7a1b,0x743c1e0d0747a3d,0xf83a100e8403a3e,0x76ba18ad0600e1d,0xfc3a12038613a18,0x747e1d0a074281d,0x683a1a0d074315e,0x7434184e86a7018,0x78341e0c078381d,0x603a180d076bc1d,0x743a1d0e8743a1a,0x783a0a050283a1d,0x103a1d0e8743a9d,0x28080a02028080a,0x101404050101404,0x28140402010080a,0x280804020100818,0x28240a098280e0a,0x2f41cbd518280812,0x2b57aad5f01008be,0x2814040502808bd,0x28081102028080e,0x10300a050102a04,0x2f8140a0201c140a,0x39460e51af80804,0x28080a050281c0a,0x1008185f06008be,0x10140a020100804,0x2c100b0402c100b,0x201608058201608,0x8c100804020100b,0x1c30180388d7ebf,0x20101f0984c2613,0x1c30230c2fc0e1f,0x20101f5f88d7e23,0x4c26070c04c0e1f,0x20101f0f8201007,31]) n104_cfg n104_l7 n104_len7 rfl (by decide +kernel)
def n104_d8_11 : List (List Nat) := [[w93,w118,w150,w168,w201,w218],[w93,w118,w151,w168,w200,w218],[w11,w93,w118,w151,w168,w218],[w0,w61,w93,w118,w151,w168,w201],[w61,w93,w118,w151,w168,w175,w201,w218],[w93,w118,w151,w168,w175,w201,w218],[w61,w93,w118,w168,w193,w201,w218],[w26,w61,w93,w118,w168,w201,w218],[w61,w93,w118,w151,w168,w201,w216,w218],[w61,w93,w118,w151,w168,w216,w218],[w32,w61,w93,w118,w151,w168,w218],[w93,w118,w151,w160,w168,w201,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l8_11 : LevelN true n104_T 8 n104_d8_11 :=
  levelStep_fast (nl := 125) (nx := n104_x7) (hintWords 512 7 [0x201608058201608,0x2c100b0402c100b,0x20101e040201608,0x60300960054131c,0x242a3e1f0543018,0x243015048241008,0x247c091f0242a15,0xf8303e0a8241008,0x241208040242a15,0x2c100b040241008,0x201608058201608,0x20100b0402c100b,0x38460e608381008,0x281c0e050fc1c3f,0xfd822305020100a,0x2846c1053042a23,0xfc2a0a05020100a,0x281008050541415,0x2c160805020100a,0x30846140a0502808,0x5028220a05046c2,0x2c1014040202814,0x201608058201608,0x2010080402c100b,0x88442211b098423,0x308461e040203c22,0x201023610884614,0x340c22040204423,0x7c101f04022bf60,0x201a08048241208,0x34100d040341009,0x20100b058201408,0x241209048241008,0x28120a048181206,0x201608058201608,0x2c100b0402c100b,0x181206068241608,0x280c0d050340c0d,0x241a18048341a09,0x38300e05028120d,0x240c09030241c0a,0x240800028140006,0x181206048000809,0x2412000180c0007,0x181206058201608,0x241206030200c06,0x74081d048601206,0x10080a0c0100804,0x201004020743a04,0x1400061007c0c04,0x803e00000800005,0x2c3e020002c0002,0x600c090000c0600,0xa05004741206,0x183020004e40006,0x780c0d000200007,0x180c090000c0600,0x30000c0000009,0x1200010001200,0x140000000000002,0x9048000a00,0x12090c0000018,0x50000a000240006,0x1209050002800,0xc0009000200c08,0x100e34010100600,0x1180351a8086807,0x1c4018020603007,0x100404010104204,0x500814020540821,0xd01a0d068102a04,0x8468201a0806820,0x104034020d00804,0x363c041a0606804,0x101a18100367418,0x10080d598101a04,0x246a0d068d46a0d,0x104018598101209,0x100804100d40818,0x100804020100804,0x243a090e8100804,0x74121d04874121d,0x2412090e8243a09,0x743a1d0e8743a21,0x740e09048743a1d,0x744609048481209,0x1c12090e8601209,0x74121d0a074121d,0x807220048243a15,0x750239100e44039,0x74122704875021d,0x7502200c0604009,0x24120904875021d,0x2043a180ea041218,0x743a1d048243a18,0x74241d038743a1d,0x3a000281400c3,0xc3a15000740e00,0x54001d0a00c3a14,0x1028000e8243a04,0x743a3f0e8741200,0x743a08050743a0a,0x7414b49d874b80b,0x75421d0e818141d,0x743a1d598741c1d,0x28081d020743a1d,0x10080a020283a04,0x103a1d0e8743a1d,0x1c7a120e8103a1d,0x783c1e090f40e1d,0x74201d080747c1d,0x603a180c01c3a3e,0x74281d1f8740e20,0x80315e0e8fc3a14,0x752e3d0e8f4403d,0x743a201e8807a20,0x47c3a3d0c0f43a3d,0x4f030200ea5d2e1d,0x2843a1d508604018,0x78301e0f07abc1d,0x752e180e8612e1d,0x743a1d0e8743a1d,0x74401e0e828140a,0x1014040e8743a1d,0x28080a02028080a,0x101404050101404,0x10300a050100804,0x1c140a020100804,0x78140a090281404,0x101404088101404,0x280818050280815,0x2f41c0a050100e0a,0x817c04022f97a20,0x28b80a022f440bd,0x397c04022f81404,0x28140a020801c18,0x2f830045f0281c0a,0x100804020100818,0x480e1206810140a,0x481205028240e12,0x2c0e020282c0a02,0x480e05038140a07,0x2412091181c1205,0x241209048240a05,0x140e07028140e07,0x241a23048141a19,0x141205010141205,0x480a0c068140a02,0x240a05028141a05,0x300a07028141205,0x141405010141a05,0x24120a028500a14,0x1412050408c1005,0x141212028142405,0x1205118140a07]) n104_cfg n104_l7 n104_len7 rfl (by decide +kernel)
def n104_d8_12 : List (List Nat) := [[w40,w93,w118,w151,w168,w201,w218],[w93,w118,w151,w168,w214,w218],[w46,w93,w118,w151,w168,w218],[w93,w118,w168,w193,w216,w218],[w32,w93,w118,w168,w193,w218],[w26,w93,w118,w168,w216,w218],[w26,w32,w93,w118,w168,w218],[w93,w118,w122,w151,w168,w201,w218],[w93,w110,w118,w151,w168,w201,w218],[w93,w118,w151,w168,w201,w204,w218],[w93,w118,w151,w163,w168,w201,w218],[w39,w93,w118,w151,w168,w201,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l8_12 : LevelN true n104_T 8 n104_d8_12 :=
  levelStep_fast (nl := 125) (nx := n104_x7) (hintWords 512 7 [0x3416050581c0405,0x141205048241202,0x80a09028080a02,0x140e05068141805,0x280a0d028380a0a,0x241005040181205,0x182c0d038340c09,0x140a07048140a09,0x1812050701c0a07,0x240a05048241206,0x1c0e050281c0c09,0x180c09028181a05,0x142405068140a09,0x240a09028140a05,0x380a05090140a05,0x140c05028180a09,0x1c12070901c2409,0x480e070381c1210,0x2446070481c2407,0x482407048402009,0x8c12140a0502807,0x481210080241223,0x241210048401207,0x480e100801c1209,0x8c12090388c1211,0x28240a038281223,0x24141104838140e,0x240e1105040240a,0x1c240707024140a,0x1c0e07048440e09,0x4412091181c1207,0x240e0e0901c120e,0x242211048241c23,0x241209048240e12,0x1c2407090240e23,0x400e100381c0e07,0x1c24070901c2407,0x1c253e0901c0e12,0x502810080402012,0x4030180c0602814,0x480e14088482012,0x402010090480e18,0x502810080402010,0x882407038482814,0x442014090884422,0x884422110442211,0x1c0e07038480e12,0x1c24070881c2207,0x1c253f0901c0e12,0xd43011088442212,0x480e11090443035,0x482211088442407,0x2247c891f0480e07,0x882810110402010,0x480e12448f9123e,0x1c24070381c0e07,0x1c0e12038480e12,0x5044120384a8412,0x4830180c0604414,0x8824070901c4412,0x444422110504414,0x542a150901c0e12,0x542a15088442215,0x8844120381c2415,0x884412110484422,0x1c0e12038484422,0x1c24070901c0e07,0x3118818038482407,0x9c1a12038480e18,0x141605010701ac5,0x240a050482c3802,0x703805110140a22,0x2412041188c0805,0x241205028241209,0x381a05110140a0d,0x8c08050a0341a14,0x14040504814080d,0x880a07028240a02,0x281a05038144405,0x141e0f4a8140405,0x20080802824080a,0x880a95028141205,0x340a05068140a05,0x500a05028100a04,0x144605020880a05,0x340405020140805,0x340c0b028081a0b,0x581205028240c0d,0x141c0e028580a05,0x241209020180c04,0x80a02068141205,0x140e050a8241a05,0x280a07028340a22,0x141405010141c05,0x240808028200809,0x341205068141209,0x340a0d028140c09,0x180c04028340c0e,0x144405068140a04,0x142a04028140a05,0x142805028340a04,0x140a06028101c05,0x7c3e1f0f8100a04,0x7c3a1f02814121d,0x143a1d0287c0a05,0x140409058240405,0x143a0404824080b,0x144405028883a05,0x240a050a0743a0a,0x101205068244609,0x156c05028101209,0x140a09028140a09,0x240a02028240a09,0x240805048100405,0x280a050a0140a05,0x140e05118141205,0x240a05048140809,0x140405040141405,0x240809020141404,0x7c121f2f87c1a09,0x17c161f0117c120d,0x7cbe1f2f82c3e02,0x4203e090530c3e0a,0x34121504c80121f,0x24120904825800d,0x35860a638368c0d,0x24120d11824120a,0x24040d0a8541209,0x3001a09600081a08,0x25800d048342a09,0x31c1209048241415,0x1d8f63b1522c207,0x30c28c30a8282a0a,0x24120a050502964,0x280409040341023,0x8c12150530ecac3,0x18120a050241223,0x81a0b0302c3e02,0x81a08048241209,0x340e06048240406,0x281407068340d66,0x24140a068181c0d,0x241208030200c02,0x343e09030343e06,0x7c141f0b07c2c09,0x24120603024140e,0x340c09048181a09,0x241406068281a06,0x341209048180c09,0x241a0906854120d,0x38140904824120a,0x180c09070281d67,0x9050281209]) n104_cfg n104_l7 n104_len7 rfl (by decide +kernel)
def n104_d8_13 : List (List Nat) := [[w93,w118,w151,w168,w192,w201,w218],[w93,w118,w146,w151,w168,w216,w218],[w93,w118,w119,w151,w168,w201,w218],[w93,w114,w118,w151,w168,w201,w218],[w93,w118,w151,w168,w202,w218],[w93,w118,w151,w168,w198,w218],[w93,w118,w151,w168,w183,w201,w218],[w21,w93,w118,w151,w168,w201,w218],[w28,w93,w118,w168,w201,w218],[w32,w93,w118,w151,w216,w218],[w93,w118,w123,w151,w168,w201,w218],[w93,w109,w118,w151,w168,w201,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l8_13 : LevelN true n104_T 8 n104_d8_13 :=
  levelStep_fast (nl := 125) (nx := n104_x7) (hintWords 512 7 [0x14f2000f9e43e79,0x3e003c801a005,0x1600011e43e1f,0x6030002c3e02,0x242090f8603e09,0xf200680140a15,0x1b68449e40147,0xc016ab48340148,0x1223118240003,0x542a09003400009,0x3da002000240000,0x2000541000,0x3400a000035000d0,0x1209000142a00,0x1aa00b5b551200,0x240023000241215,0x28000a0001400,0x20460800024120a,0x1e40600018000400,0x1c7a12000f4f23d,0xf4f20003800243d,0xf400003c8002010,0x607a1d1e8000079,0x5947c3e004883a3d,0x407c001f002ce3e,0x294003c8002010,0x742800000511279,0x203e00075148a,0xf8016b448f80007,0x28000901c7c00,0x403a14000500014,0x7c00080000010,0x740014000400000,0x201d1f0002010,0x74008a00074140a,0x2c10000a0740014,0x101604010201608,0x2c08040402c1602,0x201604058201608,0x48c08080f0200804,0x100809048201008,0x112c060c0181209,0x201008020100cb3,0x100404048100808,0x600807030240802,0x101404038103006,0x24080a020500814,0x241204040100404,0x1008040a8244204,0x100804020100804,0x200815022cc30b3,0x100804020100808,0x2c08020402c1602,0x100808058201608,0x2c080b0402c100b,0x200808040100808,0x100404048101008,0x601a07020240802,0x101404038341a04,0x24080a02034080e,0x241204010101004,0x340c09048100809,0x100806068101a06,0x101204040201008,0x10080402054120d,0x340804020540804,0x101c04070601c04,0x100804020101008,0x201608058201608,0x2c100b0402c100b,0x241008040201608,0x88442211025b0d8,0x2010090a0502814,0x36044096c3601209,0x202a096c025b009,0x5028140a3601208,0x241208040244414,0x2c100b040241008,0x201608058201608,0x20100b0402c100b,0x38120e5b0241008,0x281c0e053641c3f,0x2d96c09048201009,0x2812b604ad82a09,0xfc7c0a048201009,0x24100804854143e,0x1c1c0e048201009,0xdb6070181c240e,0xc040e0380c0607,0xc140b03808060b,0xc1412038281403,0xc06070380c1c0e,0x28140a050280e07,0x381c0a050280603,0xc24030900c060a,0xc12030100c1203,0x36c06030180c0602,0xc18030380c1403,0x382403018340607,0x1c060a0700c1c03,0x34060e018280603,0x381003048281403,0xc1403050240608,0x3416030581c0403,0xc1203050281402,0x1c0609018080602,0xc0e030680c1803,0x28060d01838060a,0x281003040181203,0x182c0d038340c09,0xc0607018340e03,0x18140a0180c1407,0x1806060680c1406,0x2814070380c0607,0x180c0a050280603,0xc24030680c060a,0xc0c030180c0603,0x3806030900c060a,0x28060a01818060a,0x5412120481c1203,0x3c120f6d0241c09,0x24120a04b681207,0x1c0e12038381209,0x2824070501c0e07,0x3824070488c0e09,0x8c120a070381407,0x280e1209028120e,0x2812090388c1212,0x28240a11028120a,0x370140e0a828440e,0x28141008848280a,0x481c1209838140a,0x50241409051badd,0x39ba0e05048260a,0x781414070501c14,0x29ba146e850140e,0x2828140502828dd,0x700e120901c240e,0x2c0e020002c0002,0x7000140a00,0x1c24000e01c0007,0x1400070381c0e12,0x1c00000381c0005,0x280e0a0380007,0x12000c0382e0e,0x1c0009000080002,0x1400068001800,0x28001400050000a,0x101c04000121c,0x2400090000009,0xa00000000000,0x480000090000005,0x38000001c0007,0x81a0b03808001c,0x581a07068181600,0xe00028140006,0x58000e038000e00,0xe070301c0c06,0x240002000080009,0x34000c068001400,0x14000901c1a00,0x24000a00034000e,0x1206040001006,0x340007030000a05,0x381a00038340e00,0x180c06030001a06,0x12000340000,0x140005000000000,0x1c1c00000480000,0x380006000000c00]) n104_cfg n104_l7 n104_len7 rfl (by decide +kernel)
def n104_d8_14 : List (List Nat) := [[w93,w118,w145,w168,w201,w218],[w93,w118,w151,w168,w186,w201,w218],[w20,w93,w118,w151,w168,w201,w218],[w27,w93,w118,w168,w201,w218],[w93,w118,w151,w168,w215,w218],[w33,w93,w118,w151,w168,w218],[w93,w116,w118,w151,w168,w201,w218],[w63,w93,w118,w151,w168,w201,w218],[w93,w118,w120,w151,w168,w201,w218],[w93,w113,w118,w151,w168,w201,w218],[w93,w118,w148,w168,w201,w218],[w93,w118,w151,w168,w203,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l8_14 : LevelN true n104_T 8 n104_d8_14 :=
  levelStep_fast (nl := 125) (nx := n104_x7) (hintWords 512 7 [0x480e09038480e12,0x1c24070381c0e09,0x241223038240e12,0x1c2412038242814,0x8c46090a0502814,0x1c1e0907b781209,0x2412096f0242809,0x482407090480e09,0x8c46090481c4609,0x1c2412038482409,0x1c0e0704b800e09,0x8240b038082407,0x241412038281607,0x25c0e0048243e07,0x240e07090480e07,0x241422110281209,0x38012090485c2e09,0x3801209038481212,0x3801202700241202,0x1c1209048241409,0x342408038302407,0x24240a03848240a,0x50440a050240e12,0x5c1209050282822,0x281209048202e08,0x18160701018120a,0x241209048081a0b,0x241202030081a09,0x1c1a06060341006,0x340c0e068281407,0x18100604824140a,0x340e0d030241208,0x1c120d038240c16,0x281c070501c0e07,0x181a09048180c09,0x1c0e060681c0c09,0x181209050181a0a,0x241a0d048241206,0x241409068240e12,0x1c240e050241209,0x241206030241c0a,0x48120704824140a,0x3dbe090a8242a09,0x2812220481c1e09,0x480e12048241209,0x1c14070381c0e07,0x1c121f038241412,0x2844220501c2412,0x48240a0488c4609,0x240e23048481407,0x480e12048281409,0x1c0e097081c1207,0x241412038280e07,0x25c2e1048243e07,0x50280a038482407,0x38412090f078120a,0x25c209038481212,0x48140904824120a,0x1c2409088280e10,0x1c1409050281209,0x241c0a07028240a,0x2820120502414e2,0x38120a050240e11,0x25c4070481c2407,0x7c0e090381c0e07,0x480e09073881209,0x24120e0f0240e0e,0x2412070902424e2,0x201207090241209,0x2c16020402c1602,0x201608058201608,0x2c100b0402c100b,0x201008040201608,0x18040d048181008,0x601a07030241a02,0x341406038341206,0x240c0a068340c0e,0x181206040201008,0x18300d030340c0d,0x181a06068181a0d,0x341a06040201008,0x341a0d068601a0d,0x381c0d040201a0d,0x20109d070381c18,0x8100e040201c1e,0x2004080582c160b,0x2a804060488c1008,0x600c07100240c02,0x1814a1038181218,0x240c0a030516814,0x201206040201008,0x2c100b0402c100b,0x201608058201608,0x49010080f020100b,0x603006118195406,0x2840cb4030803006,0x8c0c08040201006,0x2a846aa0c08c30aa,0x8046080408d5423,0x20401e5a08030b4,0x216808042843c08,0x8100b040201608,0x20160b01020160b,0x2c100b0402c100b,0x201008058201608,0x19c606040201008,0x1c0e060901c0c23,0x201006110184406,0x9c609030181008,0x480e060488c0406,0x280c09038340c0c,0x1814220a0182822,0x240c08040201009,0x8c0e1211849c607,0x8c100811b8c46e3,0x1c2412038482407,0x881008110481008,0x2c04080582c0408,0x2c100805820100b,0x201608058201608,0x20100b0402c100b,0x240c08040201008,0x18120d01018040d,0x1c0e0d030301a09,0x341a06070341406,0x201008040240c0a,0x181a06068181206,0x340c07038181a07,0x201008040181a06,0x1c240d068340e06,0x20100d068341a0d,0x381c07090380e0d,0x20100e090201007,0x2c100b0402c100e,0x201608058201608,0x2010080402c100b,0x482407048542a09,0x201222110884407,0x3c120f720241208,0x201222048881207,0x480e120901c1208,0x201209040201212,0x201608058201208,0x2c100b0402c100b,0x201008058201608,0x480e2372b944608,0x7828140a0500e12,0x8c24e5038781008,0x8dca237288c0e12,0x1c20120388c1008,0x5024080401c2212,0x501008]) n104_cfg n104_l7 n104_len7 rfl (by decide +kernel)
def n104_d8_15 : List (List Nat) := [[w93,w118,w151,w168,w197,w218],[w93,w118,w151,w168,w201,w212,w218],[w5,w93,w118,w151,w168,w201,w218],[w93,w117,w118,w151,w168,w201,w218],[w64,w93,w118,w151,w168,w201,w218],[w93,w118,w121,w151,w168,w201,w218],[w93,w112,w118,w151,w168,w201,w218],[w93,w118,w147,w168,w201,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l8_15 : LevelN true n104_T 8 n104_d8_15 :=
  levelStep_fast (nl := 125) (nx := n104_x7) (hintWords 256 8 [0xb080b080b080b08,0xb080b080b080b08,0x230ee60e08080808,0xa0e0e0a070e1207,0x2312e6070a08080a,0x80a0a23e60a0712,0x110a0710120a0a08,0xa08080a0a08080a,0x1f091f130e1f0e0e,0x1f0a1f131fea09e9,0x20e0b1f020e0a0e,0xe09091f1f090b1f,0xe0a0e0e0e0e090e,0x9090a0a0e0e0e0a,0x909090e0e090909,0xe90e09e915093fe9,0x9020e09090e0a09,0xa09090909020e09,0xe070e0e0a0e3f0e,0xea3f090e0e070e3f,0xa0e0e240e0a0a09,0x90a0a090e0d0e08,0x909080e080e0909,0x20d0b060b1f0206,0x6020d0909090909,0x63f0d0706090902,0x60e0d080a070d0d,0x6080609090a0a0d,0x160d1f0d06090908,0x161f16090d1f0906,0x606090a0e1f0a1f,0x60d0609060d0909,0x90a0a060d0a0a0d,0xd0d090909060609,0x90a090d090d1509,0xa0e3f0e0a090909,0xa0a09090606090e,0x402080b0b020409,0x404080b080b080b,0x80b040b080b080b,0x808080408080404,0x904020402040904,0x70a0a04220a0a04,0xa0409040a040a04,0x904080408040904,0xd060d060d040406,0x804040a0a0a0a04,0xd0d040d04080808,0x404040404040422,0xa040a140a040404,0x4040a0404080804,0xb040b0b02040a04,0x409040808080208,0xa0a040904020402,0x40a04070a0a0422,0x409040a0409040a,0x80b080904080408,0x80b080b0404080b,0x8080404080b040b,0x622062304040604,0x4040a0a0a0a0422,0x1404230408080808,0x404040404042223,0x40a140a04040404,0x40404040808040a,0x1d02080b080b0804,0x80b1d0b0b021d0b,0x1d1d080b080b081d,0x808081d08081d0b,0xe060e061d060e1d,0x81d0a0a1d1d0a0a,0x21d091d1d080808,0x3f1d0706091d021d,0xe1d0a1d071d0e06,0x81d091d091d0d1d,0x1d3fec1d091d081d,0x1d1d1d1d1d1dec15,0xe0a1d3f1d0a1d1d,0x1d1d1d1d1d08081d,0xb1d02080b0b021d,0x1d080b1d0b080b08,0xb1d1d080b080b08,0x1d0808081d08081d,0x1d091d021d021d09,0x1d070d0d1d3f0d07,0x1d0a1d0d1d0e1d09,0x1d091d081d081d09,0xa0d060d061d060d,0x8081d0a0a1d1d0a,0x151d0d0d1d1d0808,0x1d1d1d1d1d1d1d0d,0x1d0e0a1d3f1d0a1d,0x1d1d1d0e1d1d0808,0x80b080b080b0824,0x80b080b080b080b,0xe1509080808080b,0xe0e0ad40e3f0e09,0x3f1509090808090a,0x90a09ed09d41509,0xa143f140a090808,0x808090908080915,9]) n104_cfg n104_l7 n104_len7 rfl (by decide +kernel)
def n104_d8 : List (List Nat) := ((((n104_d8_0 ++ n104_d8_1) ++ (n104_d8_2 ++ n104_d8_3)) ++ ((n104_d8_4 ++ n104_d8_5) ++ (n104_d8_6 ++ n104_d8_7))) ++ (((n104_d8_8 ++ n104_d8_9) ++ (n104_d8_10 ++ n104_d8_11)) ++ ((n104_d8_12 ++ n104_d8_13) ++ (n104_d8_14 ++ n104_d8_15))))
theorem n104_l8 : LevelN true n104_T 8 n104_d8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n104_l8_0 n104_l8_1) (LevelN_append n104_l8_2 n104_l8_3)) (LevelN_append (LevelN_append n104_l8_4 n104_l8_5) (LevelN_append n104_l8_6 n104_l8_7))) (LevelN_append (LevelN_append (LevelN_append n104_l8_8 n104_l8_9) (LevelN_append n104_l8_10 n104_l8_11)) (LevelN_append (LevelN_append n104_l8_12 n104_l8_13) (LevelN_append n104_l8_14 n104_l8_15))))
def n104_x8 := toC16 n104_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_len8 : 188 = n104_d8.length := by decide +kernel
def n104_d9_0 : List (List Nat) := [[w93,w118,w140,w151,w168,w201,w218],[w71,w93,w118,w151,w168,w201,w218],[w73,w93,w118,w151,w168,w201,w218],[w93,w118,w151,w168,w181,w201,w218],[w74,w93,w118,w151,w168,w201,w218],[w93,w118,w151,w168,w201,w208,w218],[w76,w93,w118,w151,w168,w201,w218],[w93,w118,w151,w168,w201,w218,w219],[w77,w93,w118,w151,w168,w201,w218],[w93,w101,w118,w151,w168,w201,w218],[w51,w93,w118,w151,w168,w201,w218],[w93,w103,w118,w151,w168,w201,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l9_0 : LevelN true n104_T 9 n104_d9_0 :=
  levelStep_fast (nl := 188) (nx := n104_x8) (hintWords 512 7 [0x4c16120b0942416,0x2c2c0b0b04c260b,0x5816160581c1607,0x2c4a0b0982c160b,0x9c2c260b0482416,0x58261603859ec07,0x542c1f0582c3e13,0x1c2a0b078581e0b,0x4816f70384c1612,0x2c28160a02c2a16,0x78161305be01615,0x3e84ef91301c260b,0x2c3e26138984e07,0x4c0efb0981c3e0b,0x2c3e1f0582c0e13,0x481a130982c3e0b,0x3c160f068541612,0x2df8070902c2a0d,0x501c15058480e13,0x2c260b0a838280b,0x481afd0584c161e,0x2c2c2509058260b,0x3816070581c160d,0x2c16250582c2c0b,0x1c1a0d06834260b,0x381a0e0681c1afe,0x3fc1a070f82c161f,0x344e0d0701e0027,0x40426070f82c161f,0x7c160b0384c1c07,0x3c1e020f82c161f,0x82a0b810082a0b,0x8240b078480503,0x541612010541704,0x2c2a020a02c2802,0x4140415058780415,0x82402058081602,0x816020783c040f,0x2c040b0102c040b,0x1c1202010241602,0x5428140a81e0f06,0x3c04090482c1609,0x81202048082a09,0x42028070102c0409,0x24160b048542a07,0x4816120482c1609,0x480e0b2502c240b,0x481612058480e12,0x2c160b0902c2412,0x1c4e4a2509c160b,0x4c16120901c2412,0x88441309048260b,0x1280e1f0582c3e13,0x2c2412038482412,0x1284e0f25054160f,0x1c3e0b0587c9422,0x480e120901c2412,0x48241f0582c0e12,0x2c2a0b09048280b,0x4c16120584c1612,0x48240b0f82c161f,0x2e150909048240b,0x48170c858482412,0x481e0b0783c244c,0x2c241203c342a12,0x48170e0a0482412,0x2c240b878882412,0x2c241805848161e,0x1c164c058481612,0x482412038481612,0x2c160b0582c240b,0x482407139309827,0x2c3e22110884407,0x4824122601c3e0b,0x2c3e4c111304407,0x480e120901c3e0b,0x2c3e1f0582c0e12,0x481612058483e0b,0x2c0e0b0382c9e0b,0x501612090502412,0x2c160b058502a0b,0x8844070a13c9e14,0x5028140a04c2807,0x50280b0a02ca014,0x13c0e1f0582c3e50,0x13c9e14038882814,0x3c16140a13c9e14,0x2c161f0793c280b,0x8828070a0500e1f,0x1c240b0a02c2407,0x48241f0582c0e22,0x140161f0582c3e12,0x2c280b2802c280b,0x2e200e0a82c2814,0x54a41505c441c15,0x542a270782c1e0f,0x54163f038481712,0x541612090282407,0x383c0b1202c3c0b,0x2ca40b0902c240b,0x2c240a0581c1607,0x2c160b0a0482414,0xfc0e27071481c0b,0x44c1c0e0a8280e0e,0x1480e0a0582c140a,0x148a40a038544e3f,0x28160b051481414,0x282a0a038fc280a,0x28160b05028160b,0x2016250404c1608,0x2c100b0402c100b,0x942408058201608,0x4c2608098202408,0x60300711960b023,0x203e130984c2607,0x222a138a07c101e,0x1600f160984c1013,0x8cb023038604618,0x7c3c080445c3e58,0x201e088c04c2a23,0x4c0e0f0983c4615,0x7810070984c0e18,0x4c1012038603e08,0x20101f0c01c2408,0x50111909854261f,0x2234130a04c4808,0x4c1613098202412,0x2e38080982e3608,0x54100f0583c1015,0x20260b8e820240b,0x501614040541612,0x941012090202a08,0x2016080982c100b,0x2c100b0402c100b,0x202608090201608,0x1c12743a024e612,0x2826130501e3f1e,0x264209044801009,0x1d01207918264474,0x4941008920241409,0x4c14079304c1409,0x2650090449c1009,0x4c2c12048241008,0x582c0d0a8242416,0x9c2c0906834120d,0x241c160a0384e16,0x241e0f068244623,0x4a42a15090241e15,0x4ac24150a854132a,0x2658140a8382a09,0x54132d0a8541c14,0x365c090a8243c09,0x342a09078341e0f,0x381a0e06a241b2f,0x3c1a09048344609,0x34120d048342a09,0x381e09048242a09,0x8c1215070526014,0x24120e118241223,0x481a150484c1a12,0x241e150483c1e0d,0x481a1504cc41a12,0x3428090a0342a09,0x54121e048541215,0x241a9a138366409,0x9d34274d0241a0d,0x8c4609138502815,0x3c1a0f068541209,0x501a8906ccc1a0f,0x24120d118242a0d,0x34120d0a8241e0d,0x24120906854120f,0x542a149a0502a09,0x8c46090488c4609,0x480e12038480e09,0x580e16038342407,0x1c0e070381c1a07,0x580e16038580e0e,0x342407780481a07,0x481a0f0383c1e12,0x480e120901e6a15,0x3824079b050240e,0x78241203cdc4412,0x341a0d0c0482407,0x1c240d094e0240d,0x601a0e068381a12,0x4824120681c300d,0x35120d110341c07,0x380e120901c1a89,0x881c12038480e12,0x440e]) n104_cfg n104_l8 n104_len8 rfl (by decide +kernel)
def n104_d9_1 : List (List Nat) := [[w93,w118,w151,w168,w188,w201,w218],[w19,w93,w118,w151,w168,w201,w218],[w55,w93,w118,w151,w168,w201,w218],[w93,w108,w118,w151,w168,w201,w218],[w93,w118,w151,w168,w201,w213,w218],[w4,w93,w118,w151,w168,w201,w218],[w60,w93,w118,w151,w168,w201,w218],[w93,w111,w118,w151,w168,w201,w218],[w93,w118,w151,w168,w201,w218,w220],[w0,w93,w118,w151,w168,w201,w218],[w61,w93,w118,w151,w168,w201,w218],[w93,w118,w141,w151,w168,w201,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l9_1 : LevelN true n104_T 9 n104_d9_1 :=
  levelStep_fast (nl := 188) (nx := n104_x8) (hintWords 512 7 [0x49fc12093d82412,0x48241209418180c,0x4e8241209ce42412,0x60243f090882413,0x4a660c064be3c12,0x4824129e4ec2538,0x4f47e22110fc2412,0x4fc180c094f83018,0x56840c065051340,0xfc1e0c0ad0c1e0c,0x30300ca2030440c,0x51a8a22094f1e13b,0x602549115202547,0x8828220a8fc3012,0x78314ba50547e14,0xfc443fa6d303c18,0x4c1a130b0481a22,0x541a12090342416,0x4ec2a0d078341e0d,0x34280e0a835df3c,0x78314e068541c14,0x58240da853c3c0d,0x41c1a0d0b0342416,0x58440e090582416,0x341b1f0b0602c0e,0x4a793b090341a0d,0x341c0d07034249b,0x226a40d095441a18,0x5501a22068381b53,0x4aaa2207034300d,0x3830120c04aac0e,0x480e12038881c22,0x3bc24120901c2407,0x1c1e0f092482407,0x480f570a848240f,0x5602812090480e12,0x1eb222090482407,0x602412038782412,0x2480e12038480e12,0x1c24070381c0e07,0x2240e12038480e12,0x48241203a252492,0x884422110493612,0x24924070c0603018,0x8924070904ab412,0x249129244a484492,0x480f5b110482407,0x8824070901c2412,0x4c2c12050884422,0x582c0d0a8282416,0x4c2c15068342c0d,0x282c130a0284416,0x501a0a0b04c1415,0x3c1e15068541414,0x2ab8150a8341e0a,0x54155d1f8542a12,0x542a0aaf0482a22,0x28480a0f0282a0a,0xfc1a0d068341a1e,0x501a14af838440d,0x88140d0f0282a0a,0x54140d0a8547e0d,0x541a0a05054280d,0x5414141f850140a,0x282a0a050887e0a,0x39621307078140a,0x8844220a24d2614,0x481c0e0a0501c22,0x2c4260e090502814,0x501c930704d6213,0x52be0e11038440e,0x502a0e0a038280e,0x512614b00383c0e,0x5126930724c4414,0x501e930a039260e,0x24c28930a03c1c14,0x38440e0a050280e,0x881c120a0502812,0x50280e110884422,0x52c20e0a038280e,0x481a140a0781c14,0x3424160a0342616,0x341e0d0a0342a14,0x882812068501a0f,0x50280e09050280d,0x50280d0f050280d,0x342c0d0b0581b62,0x38441611058280d,0x4c2d13070582814,0x341a0d068342616,0x501c14068881a22,0x5901a1e06852c60e,0x381a220a0501a14,0x34280d0a0501a14,0x3828140a0381a14,0x5941c22110884422,0x54240a0a0501c14,0x501c120a8541413,0x3c140f4a8541414,0x287e15090282a15,0x282a15050484415,0x781424050781415,0x2552a150704c260e,0x5014220984c4415,0x381413098281414,0x881c3f070541c95,0x52c60e0a0382a0a,0xfd2a22050383c0a,0x512a95052542a15,0x2814154a8292a0a,0xfc1415050507e14,0x24140a050281422,0x483f67b304c3e12,0x583e0d098244b68,0x7c2c090687c121f,0x2414160f8283e16,0x243c1e068243e1f,0x54120f0483c1215,0x629c09b55a42409,0x501214050541212,0x3412f2b58242a0a,0x28300d9e834120d,0x343d6c0f0281a0e,0x26da0d04dac121e,0x241409068241b6e,0x62e16f050241209,0x24121e0f026e20a,0x2c100b04024140a,0x201608058201608,0x20100b0402c100b,0x78240890020101e,0x4c10120404c1025,0x6046c06008ee41e,0x783c1e0f0603018,0x783c1e0407ad81e,0x8c30c011879e41e,0x8d80236008d8018,0x5cc3c151188c1008,0x781e230a8201e08,0x783c1e0c0783c0f,0x20241e0f020101e,0x203c180f048101e,0x22e81e0a8783c08,0x5d43c140f0901014,0x4c1012040783c08,0x3c43c0d090202608,0x341e08078342a08,0x7810180f0481015,0x20280e12020241e,0x203c1e040541c14,0x2c100b0402c100b,0x201608058201608,0x341a0804020100b,0x34300d0c0341a0d,0x78101e068381a0e,0x8c300d1187aec1e,0x8c1a23068381a18,0x78301e070341008,0x383c08040783c0e,0x4c3e12048781008,0x783c1e0907c2609,0x241e09078242a09,0x5341378bb8481215,0x24280a0a8242418,0x165e36b048541414,0x24421f0487cb21f,0x1643e0a0f9643e59,0x484121f8a07c120a,0x5467c18048844209,0x5ac120ab25801418,0x84121ebb0783c1e,0x24420910de81379,0x5ec140904824120a,0x783c09be828317c,0x1c2409050281209,0x1c2407090240e12,0x241e07048481212,0x480e120381c0e07,0x4812091181c1207,0x242409bf84afc12,0x1c2412038241e0f,0x8c4609110502822,0x3c0ef3078481209,0x600281209048120f,0x270222090482409,0x601212048781212,0x3c0e120483c1e0f,0x241209078241e09,0x482407090480e09,0x8c46090481c4609,9]) n104_cfg n104_l8 n104_len8 rfl (by decide +kernel)
def n104_d9_2 : List (List Nat) := [[w93,w118,w168,w193,w201,w218],[w26,w93,w118,w151,w168,w201,w218],[w26,w93,w118,w168,w201,w218],[w93,w118,w144,w151,w168,w201,w218],[w6,w93,w118,w151,w168,w201,w218],[w93,w118,w146,w151,w168,w201,w218],[w1,w93,w118,w151,w168,w201,w218],[w93,w118,w151,w166,w168,w201,w218],[w93,w118,w151,w168,w201,w216,w218],[w93,w118,w151,w168,w216,w218],[w8,w93,w118,w151,w168,w201,w218],[w32,w93,w118,w151,w168,w201,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l9_2 : LevelN true n104_T 9 n104_d9_2 :=
  levelStep_fast (nl := 188) (nx := n104_x8) (hintWords 512 7 [0x4824127f849f212,0x50240f0783c1e12,0x4a44120c0487e12,0x3c1f5a0954a813f,0x5b47e140a0fc1e0f,0x481ef307de43018,0x6025831104b0414,0x3c1e0f0783c3012,0x507e141f83c1e0f,0x482a090989c2409,0x5412890a8541212,0x3c1e0f090251215,0x5012140a054120f,0x2512090a8242a3e,0x9c2427092241215,0x241e0f0783c2409,0x502412090482415,0x241223118244e12,0x54120f0783c1e15,0x502815092251212,0x4812091188c1215,0x3c1e0f0783c1e0f,0x3c44090783c2a09,0x54120f04854120f,0x8824890a0481e09,0x8c12091188c1215,0x542415448481223,0x541e0f07a242a89,0x2242a890a8544422,0x48241280049f412,0x602415090882412,0x542553a084a4612,0x5e83018b70544422,0x4b0a22096104412,0x882a220a8602418,0x5024090704c4e0e,0x3c1215048482814,0x28441313888120f,0x244623048282814,0x24280e0a0382a09,0xfc1c090703c1215,0x501c0e0a828440e,0x5012090708c120a,0x5412140a048120f,0x54120f078282414,0x242809120242809,0x3c1e0f0a8241e0f,0x24120f05050120f,0x2828140a0281209,0x2812091188c1215,0x24261409024120a,0x6182814048482814,0x3c2809c38502809,0x502809110502409,0x2428090783c1e12,0x9d8d8804850121e,0x3c1e0f0a8244ec6,0x502822110884409,0x241223118242814,0x8844150483c1e0f,0x5028140a8504422,0x3c12091188c1214,0x3c280907888120f,0x242a090783c1e0f,0x5028140a03c1209,0x241223118244414,0x7cbc1f2f0244623,0x24241f0987c2409,0x241e0f0f8541215,0x503e0a0f9783e5e,0x490121f8b87c120a,0x271415c48542a09,0x241e0f078541215,0x50280a44d528889,0x5412091188c120a,0x54138b0a848120f,0x24280a0a8242415,0x241e0f048541414,0x3c120f0a8241e0f,0x3c1e0905054120f,0x630280a078242a09,0x244623048541414,0x202408048281409,0x541012040541013,0x271c150a8231a15,0x203015090201e15,0x542824040482a15,0x542a3e0a0231e14,0x2016080783c1190,0x2c100b0402c100b,0x201608058201608,0x3c1325040203c08,0x5512180c224120f,0x241008048542814,0x241e150483c1e09,0x3c10150483c120f,0x5030140a83c1e09,0x241208040242a15,0x1c2407070241008,0x1c240a03b680e12,0x1c0e12050480e12,0x281412038280e07,0x541cda070282407,0x2b240ec8838240a,0x381407070480e12,0x28140e0f028140e,0x54240f0903db412,0x49b4070782b2612,0x2828da0501c2412,0x48240705055b40a,0x28240a7a888240a,0x48241e05048141e,0x481412050480e14,0x48140a050281407,0x5020100904c2413,0x502412090482412,0x48243f0a0482414,0x482614090482814,0x5020100a04c2413,0x504412115184412,0xfc28140a050283f,0x5028140a0507e14,0x40257b0f07ade3f,0x402814080882814,0x502810080502810,0x501e100a0501e10,0x482812090402810,0x8829940a0882812,0x482422090882414,0xfc28140a0fc2812,0x5028141f8502814,0x40424fb09050283f,0x482412840402012,0x60243f090502412,0x4a6810084c24c12,0x507f5b095568f45,0x4af8180c5c07e14,0x402810c22270410,0x882018086302014,0xfc30120c04b28f5,0x480e12038507e14,0x4824070901c2407,0x480f96090480f95,0x481e070783c24de,0x48241203e5c2812,0x78241203bd02812,0x480e120c0482407,0x1c0e076f01c2407,0x480e12038480e07,0x51bcde0a01c2407,0x502407095202407,0x603c1e0c0502814,0x500e1209049bc07,0x37828de0a37828de,0x502412090482407,0x5028140901c2407,0x541422110481414,0x28440e0a8282412,0x3c2215050881c15,0x502814110881e0a,0x88141505048240a,0x48260e11028480a,0x48241508844240e,0x484414090282412,0x282413050541412,0x38440e0a838220e,0x881c22070541412,0x48140e0f0282a0a,0x541411110884411,0x28220a110502211,0x882812050282a11,0x8814140904b2814,0x28440a0a8281412,0x881415]) n104_cfg n104_l8 n104_len8 rfl (by decide +kernel)
def n104_d9_3 : List (List Nat) := [[w32,w93,w118,w151,w168,w218],[w93,w118,w151,w167,w168,w201,w218],[w93,w118,w151,w168,w201,w218,w221],[w2,w93,w118,w151,w168,w201,w218],[w34,w93,w118,w151,w168,w201,w218],[w93,w118,w151,w168,w196,w201,w218],[w93,w118,w151,w168,w201,w218,w222],[w3,w93,w118,w151,w168,w201,w218],[w9,w93,w118,w151,w168,w201,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l9_3 : LevelN true n104_T 9 n104_d9_3 :=
  levelStep_fast (nl := 188) (nx := n104_x8) (hintWords 512 7 [0x544415090544412,0x6504422088442a22,0x4c24220a8882af4,0x482a11088482612,0x4c2413090482412,0x55a92120a8442215,0x44257d0f07ae212,0x54221508e142b83,0x1c2418090782411,0x2412df038240e12,0x481212038480e12,0x480e0a0381c0e07,0x37c12090f81c120a,0x4b30120902412df,0x1c2412038481399,0x783c0905088440a,0x3c240f048481209,0x241e09cd0482a09,0x37c12070902424df,0x1c1209048241409,0x50240a090242412,0x670441205048139b,0x1c2412050602409,0x480e1e09048240a,0x20120a050242409,0x2c100b0402c100b,0x201608058201608,0x49c10080f020100b,0x202408098202408,0x602423683404613,0x787e22110fc2418,0x78119d0f0781008,0x61a023cf0783c08,0x34046d011b403023,0x202a23118201023,0x88240f11854100f,0x7824120f0882418,0x78301e0f0782408,0x202a3f11020103f,0x481014110901014,0x481012040481012,0x233e12090202408,0x484612046802412,0x542423078201e0f,0x482408090480fa1,0x482412046882812,0x2c101e090234622,0x201608058201608,0x2c100b0402c100b,0x391c823040201008,0x884407090480e23,0x1c3c08040784422,0x39046070908c24e4,0x1c46080408dc823,0x480e120901c2412,0x2044e7090482408,0x24261f090244408,0x60314e048483e13,0x242a090c0629a09,0x783c150483c120f,0x50121405054121e,0x7c2412090242a0a,0x4812e80f8243e12,0x28241f0507c241f,0x2650090f8603e09,0x48301809025d0e8,0x783c0905088440a,0x3a030090c3a01209,0x24120905025d009,0x6014120c0881409,0x39c24120f0782409,0x4c3e0e048281409,0x7c44095b07c121f,0x7c261f090243e13,0x503e15050541212,0x24121f0f8241413,0x881c3f070241cb6,0x274a0ed20382a09,0x2aca0e070541415,0xfd6c09048383c09,0x3c121504ad82a09,0x2d96c09078242a09,0x24120904ad81409,0x2424221f8542409,0x5414141f8501415,0x90480a048887e09,0x283c14050502809,0x2c100b040501224,0x201608058201608,0x20100b0402c100b,0x202808090201008,0x8dd6eb1184c1012,0x50280a110884422,0x698140a04020140a,0x8f4e0a0a0202808,0x3ac14eb1108c28eb,0x281408040281423,0x3c14140403c1014,0x28440a0a050280a,0x501012050281008,0x78280a110282408,0x50280a0a0282808,0x4c1012040504808,0x384808090204808,0x9011a90709011a8,0x8c1e080783c4823,0xfc4812046a82a24,0x54480a090884808,0x2c100b040502808,0x201608058201608,0x20100b0402c100b,0x38460e768381008,0x281c0e050881c3f,0xfdda2305020100a,0x2846ed053b42a23,0xfc280a05020100a,0x281008050541414,0x90280a0a020480a,0x7c28090987c2409,0x50121e0a0501212,0x241e090a0243c14,0x88281204850120f,0x50280a090502809,0x7ddc1f770542809,0x883e2204b603e09,0x2828140fbb8141f,0x361b0090487c3e09,0x781422110884409,0x783c09050502814,0x36044090a3601209,0x25b00a04b61b009,0x502814050241209,0x24122211024440a,0x4814050501414]) n104_cfg n104_l8 n104_len8 rfl (by decide +kernel)
def n104_d9 : List (List Nat) := ((n104_d9_0 ++ n104_d9_1) ++ (n104_d9_2 ++ n104_d9_3))
theorem n104_l9 : LevelN true n104_T 9 n104_d9 := (LevelN_append (LevelN_append n104_l9_0 n104_l9_1) (LevelN_append n104_l9_2 n104_l9_3))
def n104_x9 := toC16 n104_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_len9 : 45 = n104_d9.length := by decide +kernel
def n104_d10_0 : List (List Nat) := [[w93,w118,w151,w168,w201,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l10_0 : LevelN true n104_T 10 n104_d10_0 :=
  levelStep_fast (nl := 45) (nx := n104_x9) (hintWords 512 7 [0x3c1e2578095de25,0x3d04af312bc84af1,0x3e1ee257b095ea25,0x3f5f8fb7d3e41e0f,0x412070280c01fefe,0x3e13088383e0d05,0x4341f0c07c2c1f0a,0x44e25118843e1c0f,0x46a33188bc5a2b14,0x11b]) n104_cfg n104_l9 n104_len9 rfl (by decide +kernel)
def n104_d10 : List (List Nat) := n104_d10_0
theorem n104_l10 : LevelN true n104_T 10 n104_d10 := n104_l10_0
def n104_x10 := toC16 n104_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_len10 : 1 = n104_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_L : LowN true n104_R n104_T 11 :=
  lowSearch n104_B n104_l10 (by decide +kernel)


def raw : Nat := 15987741034070902963
def wit : Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [14, 12]⟩, ⟨.not, [15]⟩, ⟨.and, [13, 10]⟩, ⟨.or, [17, 16]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n104_T) (V := 13) (p0 := 0) (p1 := 8) (p2 := 40) (p3 := 41)
    (by decide +kernel) (by decide +kernel) n104_B n104_L h hlt

end PEqualNP.Outside.V_meta_127775__k13

theorem PEqualNP.Outside.V_meta_127775__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987741034070902963 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987741034070902963 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127775__k13.upper, PEqualNP.Outside.V_meta_127775__k13.lower⟩
