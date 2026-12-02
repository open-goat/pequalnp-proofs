import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127435__k13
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

def A : Nat := 0x50505050
def B : Nat := 0x50f050f0
def C : Nat := 0xaaaaaaaa
def D : Nat := 0xf0f0f0f0
def E : Nat := 0xf0f0fafa
def F : Nat := 0xf0f0fff0
def G : Nat := 0xf0faf0fa
def H : Nat := 0xf5f0f5f0
def I : Nat := 0xfaf0faf0
def J : Nat := 0xfafafafa
def K : Nat := 0xff00ff00
def L : Nat := 0xffaaffaa
def M : Nat := 0xfff0fff0
def N : Nat := 0xffffaaaa
def O : Nat := 0xfffff0f0
def P : Nat := 0xffffff00
def Q : Nat := 0xaaaa0000aaaa
def R : Nat := 0xf0f00000f0f0
def S : Nat := 0xff000000ff00
def T : Nat := 0xffff0000f0f0
def U : Nat := 0xaa00aa00aa00aa
def V : Nat := 0xaa00aaf0faf0fa
def X : Nat := 0xcc00cc00cc00cc
def Y : Nat := 0xee00ee00ee00ee
def Z : Nat := 0xf000f000f000f0
def AA : Nat := 0xf000f050f050f0
def AB : Nat := 0xfa00fa00fa00fa
def AC : Nat := 0xfc00fc00fc00fc
def AD : Nat := 0xff00ff00aa00aa
def AE : Nat := 0xff00ff00f000f0
def AF : Nat := 0xff00ff50f050f0
def AG : Nat := 0x300030003000300
def AH : Nat := 0xa0a0a0a0a0a0a0a
def AI : Nat := 0xaaa0aaa0aaa0aaa
def AJ : Nat := 0xc0c0c0c0c0c0c0c
def AK : Nat := 0xe0e0e0e0e0e0e0e
def AL : Nat := 0xf000f000f000f00
def AM : Nat := 0xf0a0f0a0f0a0f0a
def AN : Nat := 0xf0f00005f5f0000
def AO : Nat := 0xf0f0a0a0f0f0a0a
def AP : Nat := 0xf0f0f000f0f0f00
def AQ : Nat := 0xf0f0f0f0a000a00
def AR : Nat := 0xf0f0f0f0a0a0a0a
def AS : Nat := 0xf0f0f0f0f000f00
def AT : Nat := 0xf0f0f0f0f0f0000
def AU : Nat := 0xf0f0f0f5f005f00
def AV : Nat := 0xfff0fff0aaa0aaa
def AW : Nat := 0x111100001f1f0000
def AX : Nat := 0x2020202020202020
def AY : Nat := 0x2200220022002200
def AZ : Nat := 0x2222222222222222
def BA : Nat := 0x2a2a2a2a2a2a2a2a
def BB : Nat := 0x3030303030303030
def BC : Nat := 0x3232323232323232
def BD : Nat := 0x3300330033003300
def BE : Nat := 0x3333303033332020
def BF : Nat := 0x3333303033333030
def BG : Nat := 0x3333333330303030
def BH : Nat := 0x3333333333330000
def BI : Nat := 0x4444444444444444
def BJ : Nat := 0x44cc44cc44cc44cc
def BK : Nat := 0x4c4c4c4c4c4c4c4c
def BL : Nat := 0x5050505050505050
def BM : Nat := 0x50f050f050f050f0
def BN : Nat := 0x5454545454545454
def BO : Nat := 0x5500550055005500
def BP : Nat := 0x5550555055505550
def BQ : Nat := 0x5554555455545554
def BR : Nat := 0x5555505055555050
def BS : Nat := 0x5555550055555500
def BT : Nat := 0x5555555550505050
def BU : Nat := 0x5555555555005500
def BV : Nat := 0x5555555555550000
def BW : Nat := 0x55ff55ff50f050f0
def BX : Nat := 0x5a5a5a5a5a5a5a5a
def BY : Nat := 0x8888888888888888
def BZ : Nat := 0x88aa88aa88aa88aa
def CA : Nat := 0x8a8a8a8a8a8a8a8a
def CB : Nat := 0xa0a0a0a0a0a0a0a0
def CC : Nat := 0xa0aaa0aaa0aaa0aa
def CD : Nat := 0xa0f0a0f0a0f0a0f0
def CE : Nat := 0xa2a2a2a2a2a2a2a2
def CF : Nat := 0xa8a8a8a8a8a8a8a8
def CG : Nat := 0xaa00aa00aa00aa00
def CH : Nat := 0xaa00aa00faf0faf0
def CI : Nat := 0xaa88aa88aa88aa88
def CJ : Nat := 0xaaa0aaa0aaa0aaa0
def CK : Nat := 0xaaaaaaaa0a0a0a0a
def CL : Nat := 0xaaaaaaaaa0a0a0a0
def CM : Nat := 0xaaaaaaaaaaaaaaaa
def CN : Nat := 0xaaaaaaaafafafafa
def CO : Nat := 0xaaaaaaaaffaaffaa
def CP : Nat := 0xaaaafafaaaaafafa
def CQ : Nat := 0xaaaaffaaaaaaffaa
def CR : Nat := 0xaafaaafaaafaaafa
def CS : Nat := 0xaaffaaffa0f0a0f0
def CT : Nat := 0xaf00af00af00af00
def CU : Nat := 0xafaaafaaafaaafaa
def CV : Nat := 0xafafafafaf00af00
def CW : Nat := 0xb0b0b0b0b0b0b0b0
def CX : Nat := 0xbabababababababa
def CY : Nat := 0xbbbbbababbbbbaba
def CZ : Nat := 0xbbbbbbbbbabababa
def DA : Nat := 0xbbbbbbbbbbbbaaaa
def DB : Nat := 0xc0c0c0c0c0c0c0c0
def DC : Nat := 0xc0f0c0f0c0f0c0f0
def DD : Nat := 0xcc00cc00cc00cc00
def DE : Nat := 0xcccccccccccccccc
def DF : Nat := 0xcccccccceeeeeeee
def DG : Nat := 0xcccceeeecccceeee
def DH : Nat := 0xccccffccccccffcc
def DI : Nat := 0xcceecceecceeccee
def DJ : Nat := 0xcececececececece
def DK : Nat := 0xcf00cf00cf00cf00
def DL : Nat := 0xcfcccfcccfcccfcc
def DM : Nat := 0xd0d0d0d0d0d0d0d0
def DN : Nat := 0xdcdcdcdcdcdcdcdc
def DO : Nat := 0xdd00dd00dd00dd00
def DP : Nat := 0xe0e0e0e0e0e0e0e0
def DQ : Nat := 0xe4ece4ece4ece4ec
def DR : Nat := 0xeaeaeaeaeaeaeaea
def DS : Nat := 0xecececececececec
def DT : Nat := 0xee00ee00ee00ee00
def DU : Nat := 0xeecceecceecceecc
def DV : Nat := 0xeeee00eeeeee00ee
def DW : Nat := 0xeeeee0e0eeeee0e0
def DX : Nat := 0xeeeeeeeee0e0e0e0
def DY : Nat := 0xeeeeeeeeeeee0000
def DZ : Nat := 0xeeeeeeeeeeeeeeee
def EA : Nat := 0xf000f000f000f000
def EB : Nat := 0xf000f000f050f050
def EC : Nat := 0xf010f010f010f010
def ED : Nat := 0xf030f030f030f030
def EE : Nat := 0xf050f050f050f050
def EF : Nat := 0xf0a0f0a0f0a0f0a0
def EG : Nat := 0xf0f000f0f0f000f0
def EH : Nat := 0xf0f05050f0f05050
def EI : Nat := 0xf0f0a0a0f0f0a0a0
def EJ : Nat := 0xf0f0f000f0f0f000
def EK : Nat := 0xf0f0f0f000f000f0
def EL : Nat := 0xf0f0f0f050505050
def EM : Nat := 0xf0f0f0f0a000a000
def EN : Nat := 0xf0f0f0f0a0a0a0a0
def EO : Nat := 0xf0f0f0f0f000f000
def EP : Nat := 0xf0f0f0f0f0f00000
def EQ : Nat := 0xf0f0f0f0f0f0f0f0
def ER : Nat := 0xf0f0f0f0fafafafa
def ES : Nat := 0xf0f0f0f0fff0fff0
def ET : Nat := 0xf0f0f0ffa0a0a0aa
def EU : Nat := 0xf0f0fafaf0f0fafa
def EV : Nat := 0xf0f0fff0f0f0fff0
def EW : Nat := 0xf0faf0faf0faf0fa
def EX : Nat := 0xf0fef0fef0fef0fe
def EY : Nat := 0xf0fff0ffa0aaa0aa
def EZ : Nat := 0xf0fff0fff0faf0fa
def FA : Nat := 0xf2f2f2f2f2f2f2f2
def FB : Nat := 0xf5f0f5f0f5f0f5f0
def FC : Nat := 0xfa00fa00fa00fa00
def FD : Nat := 0xfaaafaaafaaafaaa
def FE : Nat := 0xfaf0faf0faf0faf0
def FF : Nat := 0xfafafafafa00fa00
def FG : Nat := 0xfafafafafaaafaaa
def FH : Nat := 0xfafafafafafafafa
def FI : Nat := 0xfc00fc00fc00fc00
def FJ : Nat := 0xfcccfcccfcccfccc
def FK : Nat := 0xfcfcfcfcfcfcfcfc
def FL : Nat := 0xfeaafeaafeaafeaa
def FM : Nat := 0xfefefefefefefefe
def FN : Nat := 0xff000000ff000000
def FO : Nat := 0xff00ff000f000f00
def FP : Nat := 0xff00ff00aa00aa00
def FQ : Nat := 0xff00ff00f000f000
def FR : Nat := 0xff00ff00ff00ff00
def FS : Nat := 0xff00ff00fff0fff0
def FT : Nat := 0xff0cff0cff0cff0c
def FU : Nat := 0xff0fff0faa0aaa0a
def FV : Nat := 0xff50ff50ff50ff50
def FW : Nat := 0xff55ff55f050f050
def FX : Nat := 0xffaaffaaf0a0f0a0
def FY : Nat := 0xffaaffaaffaaffaa
def FZ : Nat := 0xffccffccffccffcc
def GA : Nat := 0xfff0fff0aaa0aaa0
def GB : Nat := 0xfff0fff0faf0faf0
def GC : Nat := 0xfff0fff0fff0fff0
def GD : Nat := 0xfffafffafffafffa
def GE : Nat := 0xfffcfffcfffcfffc
def GF : Nat := 0xffff0000ffff0000
def GG : Nat := 0xffff0000fffff0f0
def GH : Nat := 0xffff0f0faaaa0a0a
def GI : Nat := 0xffffa0a0ffffa0a0
def GJ : Nat := 0xffffaa00ffffaa00
def GK : Nat := 0xffffaaaaffffa0a0
def GM : Nat := 0xffffaaaaffffaaaa
def GN : Nat := 0xffffe0e0ffffe0e0
def GO : Nat := 0xffffee00ffffee00
def GP : Nat := 0xffffeeeeffffe0e0
def GQ : Nat := 0xfffff0f0aaaaa0a0
def GR : Nat := 0xfffff0f0ffffa0a0
def GS : Nat := 0xfffff0f0fffff0f0
def GT : Nat := 0xffffff00ffffff00
def GU : Nat := 0xffffffff00000000
def GV : Nat := 0xffffffff0000aaaa
def GW : Nat := 0xffffffff0000f0f0
def GX : Nat := 0xffffffff0000ff00
def GY : Nat := 0xffffffff00aa00aa
def GZ : Nat := 0xffffffff00f000f0
def HA : Nat := 0xffffffff0a0a0a0a
def HB : Nat := 0xffffffff0f000f00
def HC : Nat := 0xffffffff0f0a0f0a
def HD : Nat := 0xffffffff0f0f0a0a
def HE : Nat := 0xffffffff0f0f0f00
def HF : Nat := 0xffffffff50505050
def HG : Nat := 0xffffffff50f050f0
def HH : Nat := 0xffffffff55005500
def HI : Nat := 0xffffffffa0a0a0a0
def HJ : Nat := 0xffffffffa0f0a0f0
def HK : Nat := 0xffffffffaa00aa00
def HL : Nat := 0xffffffffaaaaaaaa
def HM : Nat := 0xfffffffff000f000
def HN : Nat := 0xfffffffff050f050
def HO : Nat := 0xfffffffff0a0f0a0
def HP : Nat := 0xfffffffff0f000f0
def HQ : Nat := 0xfffffffff0f05050
def HR : Nat := 0xfffffffff0f0a0a0
def HS : Nat := 0xfffffffff0f0f000
def HT : Nat := 0xfffffffff0f0f0f0
def HU : Nat := 0xfffffffffaf0faf0
def HV : Nat := 0xfffffffffafafafa
def HW : Nat := 0xffffffffff00ff00
def HX : Nat := 0xffffffffffff0000
def n0_T : Nat := 0x606060606060606
def n0_R : List Nat := [0,1,2]
def n0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t :=
  mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [2,4]
def n0_QM : List Nat := [1,8,16,32,64,0x80]
def n0_C16 := toC16 n0_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 0 63 2 6 64 65 0xfff n0_PM n0_QM n0_C16 [] := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_h : List Nat := []
def n0_d1 := [[FH,FK],[AH,AJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l1 : LevelN true n0_T 1 n0_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n0_cfg (LevelN_nil true n0_T 0) rfl rfl (by decide +kernel)
def n0_x1 := toC16 n0_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len1 : 2 = n0_d1.length := by decide +kernel
def n0_d2 := [[CM,EQ,FK],[AH,DE,EQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2 : LevelN true n0_T 2 n0_d2 :=
  levelStep_fast (nl := 2) (nx := n0_x1) (hintWords 2 512 [2]) n0_cfg n0_l1 n0_len1 rfl (by decide +kernel)
def n0_x2 := toC16 n0_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len2 : 2 = n0_d2.length := by decide +kernel
def n0_d3 := [[CM,DE,EQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l3 : LevelN true n0_T 3 n0_d3 :=
  levelStep_fast (nl := 2) (nx := n0_x2) (hintWords 4 256 [0xc6]) n0_cfg n0_l2 n0_len2 rfl (by decide +kernel)
def n0_x3 := toC16 n0_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len3 : 1 = n0_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 4 :=
  lowSearch n0_B n0_l3 (by decide +kernel)
def n1_T : Nat := 0x6e6e6e6e6e6e6e6e
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := []
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by simp [n1_Z]
def n1_C : List (Nat × List (Nat × Nat × Nat)) := []
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t :=
  mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [2,4,8,32,64]
def n1_QM : List Nat := [1,16,0x80]
def n1_C16 := toC16 n1_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 0 0 7 5 3 8 0x1249 0x7fff n1_PM n1_QM n1_C16 [] := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_h : List Nat := []
def n1_d1 := [[CE,DE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l1 : LevelN true n1_T 1 n1_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n1_cfg (LevelN_nil true n1_T 0) rfl rfl (by decide +kernel)
def n1_x1 := toC16 n1_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len1 : 1 = n1_d1.length := by decide +kernel
def n1_d2 := [[CB,CM,DE],[AH,CM,DE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l2 : LevelN true n1_T 2 n1_d2 :=
  levelStep_fast (nl := 1) (nx := n1_x1) (hintWords 2 512 [1]) n1_cfg n1_l1 n1_len1 rfl (by decide +kernel)
def n1_x2 := toC16 n1_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len2 : 2 = n1_d2.length := by decide +kernel
def n1_d3 := [[CM,DE,EQ]]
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
def n2_d1 := [[BK,EQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l1 : LevelN true n2_T 1 n2_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n2_cfg (LevelN_nil true n2_T 0) rfl rfl (by decide +kernel)
def n2_x1 := toC16 n2_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len1 : 1 = n2_d1.length := by decide +kernel
def n2_d2 := [[BY,DE,EQ],[BI,DE,EQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l2 : LevelN true n2_T 2 n2_d2 :=
  levelStep_fast (nl := 1) (nx := n2_x1) (hintWords 2 512 [1]) n2_cfg n2_l1 n2_len1 rfl (by decide +kernel)
def n2_x2 := toC16 n2_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len2 : 2 = n2_d2.length := by decide +kernel
def n2_d3 := [[CM,DE,EQ]]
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
def n3_T : Nat := 0x2ff02ff02ff02ff0
def n3_R : List Nat := [0,1,2,3]
def n3_E : List (Nat × Nat × Nat) := [(0,12,13),(1,13,15),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_s0 : SliceProp true n3_R n3_T (0xaaaa,4,[2,3,1],false) :=
  mkSlice (w := 1) n3_B n1_B n1_L (by decide +kernel)
def n3_Z : List SliceD := [(0xaaaa,4,[2,3,1],false)]
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by
  simp only [n3_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n3_s0
def n3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[],[4,5,6,7,8,9,10,11,13],[0,1,2,3,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t :=
  mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x400,0x800,0x2000]
def n3_QM : List Nat := [1,2,4,8,0x1000,0x4000,0x8000]
def n3_C16 := toC16 n3_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n3_PM n3_QM n3_C16 [] := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_h : List Nat := [0,1,2,3,4]
def n3_d4 := [[CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l4 : LevelN true n3_T 4 n3_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x4688000000]) n3_cfg (LevelN_nil true n3_T 3) rfl rfl (by decide +kernel)
def n3_x4 := toC16 n3_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len4 : 1 = n3_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 5 :=
  lowSearch n3_B n3_l4 (by decide +kernel)
def n4_T : Nat := 0x2828282828282828
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := []
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by simp [n4_Z]
def n4_C : List (Nat × List (Nat × Nat × Nat)) := []
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t :=
  mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [8,32]
def n4_QM : List Nat := [1,2,4,16,64,0x80]
def n4_C16 := toC16 n4_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 0 0 63 2 6 64 65 0xfff n4_PM n4_QM n4_C16 [] := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_h : List Nat := []
def n4_d1 := [[BY,CB],[AH,AZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l1 : LevelN true n4_T 1 n4_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n4_cfg (LevelN_nil true n4_T 0) rfl rfl (by decide +kernel)
def n4_x1 := toC16 n4_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len1 : 2 = n4_d1.length := by decide +kernel
def n4_d2 := [[BY,CM,EQ],[AH,CM,DE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l2 : LevelN true n4_T 2 n4_d2 :=
  levelStep_fast (nl := 2) (nx := n4_x1) (hintWords 2 512 [2]) n4_cfg n4_l1 n4_len1 rfl (by decide +kernel)
def n4_x2 := toC16 n4_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len2 : 2 = n4_d2.length := by decide +kernel
def n4_d3 := [[CM,DE,EQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l3 : LevelN true n4_T 3 n4_d3 :=
  levelStep_fast (nl := 2) (nx := n4_x2) (hintWords 4 256 [0x6c]) n4_cfg n4_l2 n4_len2 rfl (by decide +kernel)
def n4_x3 := toC16 n4_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len3 : 1 = n4_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 4 :=
  lowSearch n4_B n4_l3 (by decide +kernel)
def n5_T : Nat := 0x28a828a828a828a8
def n5_R : List Nat := [0,1,2,3]
def n5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,7,15)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_s0 : SliceProp true n5_R n5_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n5_B n1_B n1_L (by decide +kernel)
def n5_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by
  simp only [n5_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n5_s0
def n5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[],[3,5,7,11,13],[0,1,2,4,6,8,9,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t :=
  mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [8,32,0x80,0x800,0x2000]
def n5_QM : List Nat := [1,2,4,16,64,0x100,0x200,0x400,0x1000,0x4000,0x8000]
def n5_C16 := toC16 n5_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n5_PM n5_QM n5_C16 [] := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_h : List Nat := [0,1,2,3,4]
def n5_d4 := [[CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l4 : LevelN true n5_T 4 n5_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23440000]) n5_cfg (LevelN_nil true n5_T 3) rfl rfl (by decide +kernel)
def n5_x4 := toC16 n5_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len4 : 1 = n5_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 5 :=
  lowSearch n5_B n5_l4 (by decide +kernel)
def n6_T : Nat := 0xa8bca8bca8bca8bc
def n6_R : List Nat := [0,1,2,3]
def n6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_s0 : SliceProp true n6_R n6_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n6_B n0_B n0_L (by decide +kernel)
def n6_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by
  simp only [n6_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n6_s0
def n6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[],[2,3,4,5,7,11,13,15],[0,1,6,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [4,8,16,32,0x80,0x800,0x2000,0x8000]
def n6_QM : List Nat := [1,2,64,0x100,0x200,0x400,0x1000,0x4000]
def n6_C16 := toC16 n6_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n6_PM n6_QM n6_C16 [] := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_h : List Nat := [0]
def n6_d4 := [[CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l4 : LevelN true n6_T 4 n6_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n6_cfg (LevelN_nil true n6_T 3) rfl rfl (by decide +kernel)
def n6_x4 := toC16 n6_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len4 : 1 = n6_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 5 :=
  lowSearch n6_B n6_l4 (by decide +kernel)
def n7_T : Nat := 0xbb00bb00bb00bb0
def n7_R : List Nat := [0,1,2,3]
def n7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s0 : SliceProp true n7_R n7_T (0x5555,4,[2,3,1],false) :=
  mkSlice (w := 0) n7_B n0_B n0_L (by decide +kernel)
def n7_Z : List SliceD := [(0x5555,4,[2,3,1],false)]
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by
  simp only [n7_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n7_s0
def n7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[],[4,5,7,8,9,11],[0,1,2,3,6,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [16,32,0x80,0x100,0x200,0x800]
def n7_QM : List Nat := [1,2,4,8,64,0x400,0x1000,0x2000,0x4000,0x8000]
def n7_C16 := toC16 n7_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n7_PM n7_QM n7_C16 [] := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_h : List Nat := [0]
def n7_d4 := [[CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l4 : LevelN true n7_T 4 n7_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n7_cfg (LevelN_nil true n7_T 3) rfl rfl (by decide +kernel)
def n7_x4 := toC16 n7_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len4 : 1 = n7_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 5 :=
  lowSearch n7_B n7_l4 (by decide +kernel)
def n8_T : Nat := 0x88fa88fa88fa88fa
def n8_R : List Nat := [0,1,2,3]
def n8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := []
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by simp [n8_Z]
def n8_C : List (Nat × List (Nat × Nat × Nat)) := []
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [2,8,16,32,64,0x80,0x800,0x8000]
def n8_QM : List Nat := [1,4,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n8_C16 := toC16 n8_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n8_PM n8_QM n8_C16 [] := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_h : List Nat := []
def n8_d3 := [[CM,DE,EQ,FR]]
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
def n9_T : Nat := 0xabbbb000abbbb00
def n9_R : List Nat := [0,1,2,3,4]
def n9_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,25,29),(3,0,8),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s0 : SliceProp true n9_R n9_T (0x22222222,4,[3,4,2],false) :=
  mkSlice (w := 1) n9_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s1 : SliceProp true n9_R n9_T (0xcccccccc,5,[0,3,4,2],false) :=
  mkSlice (w := 2) n9_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s2 : SliceProp true n9_R n9_T (0xf0f0f0f,5,[0,3,4,1],false) :=
  mkSlice (w := 0) n9_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s3 : SliceProp true n9_R n9_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n9_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s4 : SliceProp true n9_R n9_T (0xff00ff00,4,[4,2,1,0],true) :=
  mkSlice (w := 8) n9_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s5 : SliceProp true n9_R n9_T (0xffff0000,4,[3,2,1,0],true) :=
  mkSlice (w := 16) n9_B n8_B n8_L (by decide +kernel)
def n9_Z : List SliceD := [(0x22222222,4,[3,4,2],false),(0xcccccccc,5,[0,3,4,2],false),(0xf0f0f0f,5,[0,3,4,1],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff00,4,[4,2,1,0],true),(0xffff0000,4,[3,2,1,0],true)]
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by
  simp only [n9_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n9_s0
  · exact n9_s1
  · exact n9_s2
  · exact n9_s3
  · exact n9_s4
  · exact n9_s5
def n9_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(4,[]),(5,[]),(0,[]),(2,[]),(3,[])]
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[]],[8,9,11,12,13,15,16,17,19,20,21,23,25,27],[0,1,2,3,4,5,6,7,10,14,18,22,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [0x100,0x200,0x800,0x1000,0x2000,0x8000,0x10000,0x20000,0x80000,0x100000,0x200000,0x800000,0x2000000,0x8000000]
def n9_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x400,0x4000,0x40000,0x400000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n9_C16 := toC16 n9_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 6 6 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n9_PM n9_QM n9_C16 [] := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_h : List Nat := [0,4,1,3,2,5]
def n9_d5 := [[CM,DE,EQ,FN,FR,GF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l5 : LevelN true n9_T 5 n9_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x1b18]) n9_cfg (LevelN_nil true n9_T 4) rfl rfl (by decide +kernel)
def n9_x5 := toC16 n9_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len5 : 1 = n9_d5.length := by decide +kernel
def n9_d6 := [[CM,DE,EQ,FR,GF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l6 : LevelN true n9_T 6 n9_d6 :=
  levelStep_fast (nl := 1) (nx := n9_x5) (hintWords 8 170 [0x28eb1292c26409004800069364b8e4918000]) n9_cfg n9_l5 n9_len5 rfl (by decide +kernel)
def n9_x6 := toC16 n9_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len6 : 1 = n9_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 7 :=
  lowSearch n9_B n9_l6 (by decide +kernel)
def n10_T : Nat := 0x3e3e3e3e3e3e3e3e
def n10_R : List Nat := [0,1,2]
def n10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := []
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by simp [n10_Z]
def n10_C : List (Nat × List (Nat × Nat × Nat)) := []
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [2,4,8,16,32]
def n10_QM : List Nat := [1,64,0x80]
def n10_C16 := toC16 n10_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 0 0 7 5 3 8 0x1249 0x7fff n10_PM n10_QM n10_C16 [] := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_h : List Nat := []
def n10_d1 := [[DE,FA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l1 : LevelN true n10_T 1 n10_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n10_cfg (LevelN_nil true n10_T 0) rfl rfl (by decide +kernel)
def n10_x1 := toC16 n10_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len1 : 1 = n10_d1.length := by decide +kernel
def n10_d2 := [[DE,DZ,EQ],[AH,DE,EQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l2 : LevelN true n10_T 2 n10_d2 :=
  levelStep_fast (nl := 1) (nx := n10_x1) (hintWords 2 512 [1]) n10_cfg n10_l1 n10_len1 rfl (by decide +kernel)
def n10_x2 := toC16 n10_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len2 : 2 = n10_d2.length := by decide +kernel
def n10_d3 := [[CM,DE,EQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l3 : LevelN true n10_T 3 n10_d3 :=
  levelStep_fast (nl := 2) (nx := n10_x2) (hintWords 4 256 [0x6c]) n10_cfg n10_l2 n10_len2 rfl (by decide +kernel)
def n10_x3 := toC16 n10_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len3 : 1 = n10_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 4 :=
  lowSearch n10_B n10_l3 (by decide +kernel)
def n11_T : Nat := 0xffe0ffe0ffe0ffe
def n11_R : List Nat := [0,1,2,3]
def n11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s0 : SliceProp true n11_R n11_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n11_B n10_B n10_L (by decide +kernel)
def n11_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by
  simp only [n11_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n11_s0
def n11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[],[1,2,3,4,5,6,7,8,9,10,11],[0,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t :=
  mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [2,4,8,16,32,64,0x80,0x100,0x200,0x400,0x800]
def n11_QM : List Nat := [1,0x1000,0x2000,0x4000,0x8000]
def n11_C16 := toC16 n11_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 5 5 31 11 5 32 0x4210842108421 0x7fffffffffffff n11_PM n11_QM n11_C16 [] := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_h : List Nat := [0,1,2,3,4]
def n11_d4 := [[CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l4 : LevelN true n11_T 4 n11_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x4688000000]) n11_cfg (LevelN_nil true n11_T 3) rfl rfl (by decide +kernel)
def n11_x4 := toC16 n11_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len4 : 1 = n11_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 5 :=
  lowSearch n11_B n11_l4 (by decide +kernel)
def n12_T : Nat := 0x6a6a6a6a6a6a6a6a
def n12_R : List Nat := [0,1,2]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := []
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by simp [n12_Z]
def n12_C : List (Nat × List (Nat × Nat × Nat)) := []
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,8,32,64]
def n12_QM : List Nat := [1,4,16,0x80]
def n12_C16 := toC16 n12_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 0 0 15 4 4 16 0x1111 0xffff n12_PM n12_QM n12_C16 [] := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_h : List Nat := []
def n12_d1 := [[CM,DB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l1 : LevelN true n12_T 1 n12_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n12_cfg (LevelN_nil true n12_T 0) rfl rfl (by decide +kernel)
def n12_x1 := toC16 n12_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len1 : 1 = n12_d1.length := by decide +kernel
def n12_d2 := [[CM,DB,DE],[CM,DB],[AJ,CM,DE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l2 : LevelN true n12_T 2 n12_d2 :=
  levelStep_fast (nl := 1) (nx := n12_x1) (hintWords 2 512 [0]) n12_cfg n12_l1 n12_len1 rfl (by decide +kernel)
def n12_x2 := toC16 n12_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len2 : 3 = n12_d2.length := by decide +kernel
def n12_d3 := [[CM,DE,EQ]]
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
def n13_T : Nat := 0xacacacacacacacac
def n13_R : List Nat := [0,1,2]
def n13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := []
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by simp [n13_Z]
def n13_C : List (Nat × List (Nat × Nat × Nat)) := []
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [4,8,32,0x80]
def n13_QM : List Nat := [1,2,16,64]
def n13_C16 := toC16 n13_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 0 0 15 4 4 16 0x1111 0xffff n13_PM n13_QM n13_C16 [] := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_h : List Nat := []
def n13_d2 := [[CM,DE,EQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l2 : LevelN true n13_T 2 n13_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n13_cfg (LevelN_nil true n13_T 1) rfl rfl (by decide +kernel)
def n13_x2 := toC16 n13_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len2 : 1 = n13_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 3 :=
  lowSearch n13_B n13_l2 (by decide +kernel)
def n14_T : Nat := 0x1a1a1a1a1a1a1a1a
def n14_R : List Nat := [0,1,2]
def n14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := []
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by simp [n14_Z]
def n14_C : List (Nat × List (Nat × Nat × Nat)) := []
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [2,8,16]
def n14_QM : List Nat := [1,4,32,64,0x80]
def n14_C16 := toC16 n14_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 0 0 31 3 5 32 0x421 0x7fff n14_PM n14_QM n14_C16 [] := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_h : List Nat := []
def n14_d1 := [[CM,CW],[DR,EQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l1 : LevelN true n14_T 1 n14_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n14_cfg (LevelN_nil true n14_T 0) rfl rfl (by decide +kernel)
def n14_x1 := toC16 n14_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len1 : 2 = n14_d1.length := by decide +kernel
def n14_d2 := [[CM,DZ,EQ],[BI,CM,EQ],[CM,DB,EQ],[BB,CM,EQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l2 : LevelN true n14_T 2 n14_d2 :=
  levelStep_fast (nl := 2) (nx := n14_x1) (hintWords 2 512 [2]) n14_cfg n14_l1 n14_len1 rfl (by decide +kernel)
def n14_x2 := toC16 n14_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len2 : 4 = n14_d2.length := by decide +kernel
def n14_d3 := [[CM,DE,EQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l3 : LevelN true n14_T 3 n14_d3 :=
  levelStep_fast (nl := 4) (nx := n14_x2) (hintWords 4 256 [0xe4]) n14_cfg n14_l2 n14_len2 rfl (by decide +kernel)
def n14_x3 := toC16 n14_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len3 : 1 = n14_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 4 :=
  lowSearch n14_B n14_l3 (by decide +kernel)
def n15_T : Nat := 0x1ab81ab81ab81ab8
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s0 : SliceProp true n15_R n15_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n15_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s1 : SliceProp true n15_R n15_T (0x3333,4,[2,0,3],false) :=
  mkSlice (w := 0) n15_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s2 : SliceProp true n15_R n15_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n15_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s3 : SliceProp true n15_R n15_T (0xff,3,[0,2,1],false) :=
  mkSlice (w := 0) n15_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s4 : SliceProp true n15_R n15_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n15_B n14_B n14_L (by decide +kernel)
def n15_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[2,0,3],false),(0xf0f0,3,[3,1,0],true),(0xff,3,[0,2,1],false),(0xff00,4,[0,1,2],false)]
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n15_s0
  · exact n15_s1
  · exact n15_s2
  · exact n15_s3
  · exact n15_s4
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(2,[]),(1,[]),(4,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(4,[(1,0,1)]),(1,[(0,1,2)]),(4,[(3,0,1)]),(0,[(2,0,2)]),(1,[(2,1,2)]),(4,[(3,1,2)])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[[]],[3,4,5,7,9,11,12],[0,1,2,6,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [8,16,32,0x80,0x200,0x800,0x1000]
def n15_QM : List Nat := [1,2,4,64,0x100,0x400,0x2000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 14 14 511 7 9 512 0x40201008040201 0x7fffffffffffffff n15_PM n15_QM n15_C16 [] := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_h : List Nat := [0,1,2,4,3,9,5,7,8,13,10,11,12,6]
def n15_d3 := [[BM,CM,DU,EQ],[CG,CI,DU,EQ],[CF,CG,DE,EQ],[CA,CG,DE,EQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3 : LevelN true n15_T 3 n15_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [10]) n15_cfg (LevelN_nil true n15_T 2) rfl rfl (by decide +kernel)
def n15_x3 := toC16 n15_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len3 : 4 = n15_d3.length := by decide +kernel
def n15_d4 := [[AX,CM,DE,EQ,FR],[CM,DE,DM,EQ,FR],[AZ,BB,CM,EQ,FR],[CB,CM,DS,EQ,FR],[CM,DE,DS,EQ,FR],[CM,DS,EQ,FR],[BK,CB,CM,EQ,FR],[CB,CM,DE,FK,FR],[BB,CB,CM,DE,FR],[CM,DE,DJ,EQ,FR],[AH,BB,CM,DE,FR],[CM,DE,DU,EQ,FR],[CM,DU,EQ,FR],[BM,CM,DE,EQ,FR],[CG,CM,DE,DU,EQ],[CG,CM,DU,EQ],[BJ,CG,CM,EQ],[CG,CM,DE,EQ,FE],[BM,CG,CM,DE,EQ],[CG,CM,DE,EQ,FK],[BB,CG,CM,DE,EQ],[U,CM,DE,EQ,FK],[U,BB,CM,DE,EQ],[CF,CM,DE,EQ,FR],[CM,DE,EA,FK,FR],[CA,CM,DE,EQ,FR],[BB,CM,DE,EA,FR],[AL,BB,CM,DE,FR],[BZ,CM,DE,EQ,FR],[CM,DC,DE,EQ,FR],[AI,CM,DE,EQ,FR],[CM,DE,EQ,FJ,FR],[CC,CM,DE,EQ,FR],[CM,DE,DL,EQ,FR],[CM,DL,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l4 : LevelN true n15_T 4 n15_d4 :=
  levelStep_fast (nl := 4) (nx := n15_x3) (hintWords 32 102 [0x4268001004011b4918153108605701604a56a024ef70120380243a52040100380e80208708ca529845]) n15_cfg n15_l3 n15_len3 rfl (by decide +kernel)
def n15_x4 := toC16 n15_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len4 : 35 = n15_d4.length := by decide +kernel
def n15_d5 := [[AZ,CM,DE,EQ,FR],[CB,CM,DE,EQ,FR],[AH,CM,DE,EQ,FR],[CG,CM,DE,EQ,FR],[CG,CM,DE,EQ],[U,CM,DE,EQ],[CM,DE,EQ,FK,FR],[BB,CM,DE,EQ,FR],[BD,CM,DE,EQ,FR],[CM,DE,EA,EQ,FR],[AL,CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l5 : LevelN true n15_T 5 n15_d5 :=
  levelStep_fast (nl := 35) (nx := n15_x4) (hintZip n15_h 262 (hintWords 16 128 [0x33131e5e51111111151e0e0e50ee0131033003300301011500e2204400ee0010e211212202322242e212ee11122103301144eeeee422e41111140330e22e1114,0x3002224422ee22e2122002223003ee04e0300e103003003000e22030e010ee992424eeeee403304422e11e23202e22242224ee122e2e66ecec11111111333333,0x222e2]) (hintWords 64 85 [0xa70beea26b6caeaa689226164273a68e19559238a181f79d71b69961759550e4d24503ce])) n15_cfg n15_l4 n15_len4 rfl (by decide +kernel)
def n15_x5 := toC16 n15_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len5 : 11 = n15_d5.length := by decide +kernel
def n15_d6 := [[CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l6 : LevelN true n15_T 6 n15_d6 :=
  levelStep_fast (nl := 11) (nx := n15_x5) (hintWords 32 102 [0x30425ec420ea3a0c33206510c02f0b823]) n15_cfg n15_l5 n15_len5 rfl (by decide +kernel)
def n15_x6 := toC16 n15_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len6 : 1 = n15_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 7 :=
  lowSearch n15_B n15_l6 (by decide +kernel)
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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 0 0 15 4 4 16 0x1111 0xffff n16_PM n16_QM n16_C16 [] := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_h : List Nat := []
def n16_d1 := [[DZ,EQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l1 : LevelN true n16_T 1 n16_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n16_cfg (LevelN_nil true n16_T 0) rfl rfl (by decide +kernel)
def n16_x1 := toC16 n16_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len1 : 1 = n16_d1.length := by decide +kernel
def n16_d2 := [[CM,DZ,EQ],[DZ,EQ],[AZ,DE,EQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l2 : LevelN true n16_T 2 n16_d2 :=
  levelStep_fast (nl := 1) (nx := n16_x1) (hintWords 2 512 [0]) n16_cfg n16_l1 n16_len1 rfl (by decide +kernel)
def n16_x2 := toC16 n16_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len2 : 3 = n16_d2.length := by decide +kernel
def n16_d3 := [[CM,DE,EQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3 : LevelN true n16_T 3 n16_d3 :=
  levelStep_fast (nl := 3) (nx := n16_x2) (hintWords 8 170 [0x5458]) n16_cfg n16_l2 n16_len2 rfl (by decide +kernel)
def n16_x3 := toC16 n16_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len3 : 1 = n16_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 4 :=
  lowSearch n16_B n16_l3 (by decide +kernel)
def n17_T : Nat := 0x1bec1bec1bec1bec
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s0 : SliceProp true n17_R n17_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n17_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s1 : SliceProp true n17_R n17_T (0x3333,4,[3,0,2],false) :=
  mkSlice (w := 0) n17_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s2 : SliceProp true n17_R n17_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n17_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s3 : SliceProp true n17_R n17_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n17_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s4 : SliceProp true n17_R n17_T (0xff00,3,[2,1,0],true) :=
  mkSlice (w := 8) n17_B n13_B n13_L (by decide +kernel)
def n17_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[3,0,2],false),(0xf0f,4,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,3,[2,1,0],true)]
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n17_s0
  · exact n17_s1
  · exact n17_s2
  · exact n17_s3
  · exact n17_s4
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(4,[]),(3,[]),(1,[]),(2,[]),(0,[(1,0,2)]),(3,[(2,0,1)]),(1,[(0,1,2)]),(2,[(0,0,2)]),(0,[(2,0,2)]),(1,[(2,1,2)])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[[]],[2,3,5,6,7,8,9,11,12],[0,1,4,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [4,8,32,64,0x80,0x100,0x200,0x800,0x1000]
def n17_QM : List Nat := [1,2,16,0x400,0x2000,0x4000,0x8000]
def n17_C16 := toC16 n17_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 11 11 127 9 7 128 0x102040810204081 0x7fffffffffffffff n17_PM n17_QM n17_C16 [] := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_h : List Nat := [0,1,2,4,3,5,7,6,8,9,10]
def n17_d2 := [[CG,DQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l2 : LevelN true n17_T 2 n17_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n17_cfg (LevelN_nil true n17_T 1) rfl rfl (by decide +kernel)
def n17_x2 := toC16 n17_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len2 : 1 = n17_d2.length := by decide +kernel
def n17_d3 := [[CB,CG,DU,FR],[BJ,CB,CG,FR],[CB,CI,DE,FR],[BZ,CB,DE,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3 : LevelN true n17_T 3 n17_d3 :=
  levelStep_fast (nl := 1) (nx := n17_x2) (hintWords 16 128 [0xb9]) n17_cfg n17_l2 n17_len2 rfl (by decide +kernel)
def n17_x3 := toC16 n17_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len3 : 4 = n17_d3.length := by decide +kernel
def n17_d4 := [[AY,CM,DE,EQ,FR],[CM,DE,DO,EQ,FR],[AH,AZ,DE,FR],[AZ,CG,DE,EQ,FR],[CB,CG,DE,FR],[CB,CM,DE,FR,FZ],[BD,CB,CM,DE,FR],[AH,CM,DE,FR,FZ],[AH,BD,CM,DE,FR],[CG,CM,DU,EQ,FR],[CM,DE,DU,EQ,FR],[CM,DU,EQ,FR],[BJ,CG,CM,EQ,FR],[CM,DE,DI,EQ,FR],[CI,CM,DE,EQ,FR],[BZ,CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l4 : LevelN true n17_T 4 n17_d4 :=
  levelStep_fast (nl := 4) (nx := n17_x3) (hintWords 16 128 [0xed5c555b95e00d50077cb788882210066665]) n17_cfg n17_l3 n17_len3 rfl (by decide +kernel)
def n17_x4 := toC16 n17_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len4 : 16 = n17_d4.length := by decide +kernel
def n17_d5 := [[AZ,CM,DE,EQ,FR],[CB,CM,DE,FR],[AH,CM,DE,FR],[CG,CM,DE,EQ,FR],[U,CM,DE,EQ,FR],[CM,DE,EQ,FR,FZ],[BD,CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l5 : LevelN true n17_T 5 n17_d5 :=
  levelStep_fast (nl := 16) (nx := n17_x4) (hintWords 32 102 [0x20001e8038000104220c775dab41843354940000006800000842108421004089e070000078000000e0210842108421002001cd30000000036042b2084400003,0x2308e7118c8211021d000b08441090230842300439940a50802100021204411870100401]) n17_cfg n17_l4 n17_len4 rfl (by decide +kernel)
def n17_x5 := toC16 n17_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len5 : 7 = n17_d5.length := by decide +kernel
def n17_d6 := [[CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l6 : LevelN true n17_T 6 n17_d6 :=
  levelStep_fast (nl := 7) (nx := n17_x5) (hintWords 32 102 [0x441122380c821100f0380d1018402c03]) n17_cfg n17_l5 n17_len5 rfl (by decide +kernel)
def n17_x6 := toC16 n17_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len6 : 1 = n17_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 7 :=
  lowSearch n17_B n17_l6 (by decide +kernel)
def n18_T : Nat := 0xaabcaabcaabcaabc
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s0 : SliceProp true n18_R n18_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n18_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s1 : SliceProp true n18_R n18_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n18_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s2 : SliceProp true n18_R n18_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n18_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s3 : SliceProp true n18_R n18_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n18_B n2_B n2_L (by decide +kernel)
def n18_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xf0f,3,[0,1,3],false),(0xff,4,[0,1,2],false)]
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n18_s0
  · exact n18_s1
  · exact n18_s2
  · exact n18_s3
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(3,[])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[[]],[2,3,4,5,7,9,11,13,15],[0,1,6,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [4,8,16,32,0x80,0x200,0x800,0x2000,0x8000]
def n18_QM : List Nat := [1,2,64,0x100,0x400,0x1000,0x4000]
def n18_C16 := toC16 n18_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n18_PM n18_QM n18_C16 [] := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_h : List Nat := [2,3,0,1]
def n18_d4 := [[CM,DE,EQ,FK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l4 : LevelN true n18_T 4 n18_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n18_cfg (LevelN_nil true n18_T 3) rfl rfl (by decide +kernel)
def n18_x4 := toC16 n18_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len4 : 1 = n18_d4.length := by decide +kernel
def n18_d5 := [[CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l5 : LevelN true n18_T 5 n18_d5 :=
  levelStep_fast (nl := 1) (nx := n18_x4) (hintWords 8 170 [0x6cb65b0d8220492291090]) n18_cfg n18_l4 n18_len4 rfl (by decide +kernel)
def n18_x5 := toC16 n18_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len5 : 1 = n18_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 6 :=
  lowSearch n18_B n18_l5 (by decide +kernel)
def n19_T : Nat := 0x1ae01ae01ae01ae
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s0 : SliceProp true n19_R n19_T (0x5555,4,[1,3,2],false) :=
  mkSlice (w := 0) n19_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s1 : SliceProp true n19_R n19_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n19_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s2 : SliceProp true n19_R n19_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n19_B n16_B n16_L (by decide +kernel)
def n19_Z : List SliceD := [(0x5555,4,[1,3,2],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false)]
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n19_s0
  · exact n19_s1
  · exact n19_s2
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[],[1,2,3,5,7,8],[0,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,4,8,32,0x80,0x100]
def n19_QM : List Nat := [1,16,64,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n19_C16 := toC16 n19_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 3 3 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n19_PM n19_QM n19_C16 [] := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_h : List Nat := [0,1,2]
def n19_d5 := [[CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l5 : LevelN true n19_T 5 n19_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xaa5556500000000]) n19_cfg (LevelN_nil true n19_T 4) rfl rfl (by decide +kernel)
def n19_x5 := toC16 n19_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len5 : 1 = n19_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 6 :=
  lowSearch n19_B n19_l5 (by decide +kernel)
def n20_T : Nat := 0xaaecaaecaaecaaec
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := []
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by simp [n20_Z]
def n20_C : List (Nat × List (Nat × Nat × Nat)) := []
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [4,8,32,64,0x80,0x200,0x800,0x2000,0x8000]
def n20_QM : List Nat := [1,2,16,0x100,0x400,0x1000,0x4000]
def n20_C16 := toC16 n20_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n20_PM n20_QM n20_C16 [] := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_h : List Nat := []
def n20_d3 := [[CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l3 : LevelN true n20_T 3 n20_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n20_cfg (LevelN_nil true n20_T 2) rfl rfl (by decide +kernel)
def n20_x3 := toC16 n20_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len3 : 1 = n20_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 4 :=
  lowSearch n20_B n20_l3 (by decide +kernel)
def n21_T : Nat := 0xaafcaafcaafcaafc
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s0 : SliceProp true n21_R n21_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n21_B n13_B n13_L (by decide +kernel)
def n21_Z : List SliceD := [(0x3333,3,[0,2,3],false)]
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n21_s0
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [4,8,16,32,64,0x80,0x200,0x800,0x2000,0x8000]
def n21_QM : List Nat := [1,2,0x100,0x400,0x1000,0x4000]
def n21_C16 := toC16 n21_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n21_PM n21_QM n21_C16 [] := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_h : List Nat := [0]
def n21_d3 := [[CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l3 : LevelN true n21_T 3 n21_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n21_cfg (LevelN_nil true n21_T 2) rfl rfl (by decide +kernel)
def n21_x3 := toC16 n21_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len3 : 1 = n21_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 4 :=
  lowSearch n21_B n21_l3 (by decide +kernel)
def n22_T : Nat := 0x1efa1efa1efa1efa
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s0 : SliceProp true n22_R n22_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n22_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s1 : SliceProp true n22_R n22_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n22_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s2 : SliceProp true n22_R n22_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n22_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s3 : SliceProp true n22_R n22_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n22_B n16_B n16_L (by decide +kernel)
def n22_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xff00,4,[0,1,2],false)]
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n22_s0
  · exact n22_s1
  · exact n22_s2
  · exact n22_s3
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(3,[])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[],[1,3,4,5,6,7,9,10,11,12],[0,2,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800,0x1000]
def n22_QM : List Nat := [1,4,0x100,0x2000,0x4000,0x8000]
def n22_C16 := toC16 n22_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 4 4 63 10 6 64 0x41041041041041 0xfffffffffffffff n22_PM n22_QM n22_C16 [] := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_h : List Nat := [0,3,2,1]
def n22_d5 := [[CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l5 : LevelN true n22_T 5 n22_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xff40000ffaa010]) n22_cfg (LevelN_nil true n22_T 4) rfl rfl (by decide +kernel)
def n22_x5 := toC16 n22_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len5 : 1 = n22_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 6 :=
  lowSearch n22_B n22_l5 (by decide +kernel)
def n23_T : Nat := 0x1efe1efe1efe1efe
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s0 : SliceProp true n23_R n23_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n23_B n1_B n1_L (by decide +kernel)
def n23_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n23_s0
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000]
def n23_QM : List Nat := [1,0x100,0x2000,0x4000,0x8000]
def n23_C16 := toC16 n23_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n23_PM n23_QM n23_C16 [] := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_h : List Nat := [0,1,2]
def n23_d4 := [[CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4 : LevelN true n23_T 4 n23_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x2400]) n23_cfg (LevelN_nil true n23_T 3) rfl rfl (by decide +kernel)
def n23_x4 := toC16 n23_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len4 : 1 = n23_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 5 :=
  lowSearch n23_B n23_l4 (by decide +kernel)
def n24_T : Nat := 0x3cec3cec3cec3cec
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s0 : SliceProp true n24_R n24_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n24_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s1 : SliceProp true n24_R n24_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n24_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s2 : SliceProp true n24_R n24_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n24_B n10_B n10_L (by decide +kernel)
def n24_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xf0f0,4,[0,1,3],false)]
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n24_s0
  · exact n24_s1
  · exact n24_s2
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(1,[(0,0,2)]),(1,[(2,0,2),(2,1,3)]),(1,[(2,0,2)])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x1000,0x2000]
def n24_QM : List Nat := [1,2,16,0x100,0x200,0x4000,0x8000]
def n24_C16 := toC16 n24_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 6 6 127 9 7 128 0x102040810204081 0x7fffffffffffffff n24_PM n24_QM n24_C16 [] := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_h : List Nat := [0,2,1,4,3,5]
def n24_d3 := [[CM,DE,ED,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l3 : LevelN true n24_T 3 n24_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n24_cfg (LevelN_nil true n24_T 2) rfl rfl (by decide +kernel)
def n24_x3 := toC16 n24_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len3 : 1 = n24_d3.length := by decide +kernel
def n24_d4 := [[CM,DD,DE,EQ,FR],[CM,DE,EQ,FR,FZ],[X,CM,DE,EQ,FR],[BD,CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l4 : LevelN true n24_T 4 n24_d4 :=
  levelStep_fast (nl := 1) (nx := n24_x3) (hintWords 8 170 [0x22e4410c8]) n24_cfg n24_l3 n24_len3 rfl (by decide +kernel)
def n24_x4 := toC16 n24_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len4 : 4 = n24_d4.length := by decide +kernel
def n24_d5 := [[CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l5 : LevelN true n24_T 5 n24_d5 :=
  levelStep_fast (nl := 4) (nx := n24_x4) (hintWords 16 128 [0x22222298762222010000000020010000]) n24_cfg n24_l4 n24_len4 rfl (by decide +kernel)
def n24_x5 := toC16 n24_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len5 : 1 = n24_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 6 :=
  lowSearch n24_B n24_l5 (by decide +kernel)
def n25_T : Nat := 0xeacaeacaeacaeaca
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := []
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by simp [n25_Z]
def n25_C : List (Nat × List (Nat × Nat × Nat)) := []
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [2,8,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n25_QM : List Nat := [1,4,16,32,0x100,0x400,0x1000]
def n25_C16 := toC16 n25_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n25_PM n25_QM n25_C16 [] := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_h : List Nat := []
def n25_d3 := [[CM,DE,EQ,FR]]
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
def n26_T : Nat := 0x2e2e2e2e2e2e2e2e
def n26_R : List Nat := [0,1,2]
def n26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := []
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by simp [n26_Z]
def n26_C : List (Nat × List (Nat × Nat × Nat)) := []
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [2,4,8,32]
def n26_QM : List Nat := [1,16,64,0x80]
def n26_C16 := toC16 n26_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 0 0 15 4 4 16 0x1111 0xffff n26_PM n26_QM n26_C16 [] := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_h : List Nat := []
def n26_d2 := [[CM,DE,EQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l2 : LevelN true n26_T 2 n26_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n26_cfg (LevelN_nil true n26_T 1) rfl rfl (by decide +kernel)
def n26_x2 := toC16 n26_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len2 : 1 = n26_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 3 :=
  lowSearch n26_B n26_l2 (by decide +kernel)
def n27_T : Nat := 0x88b888b888b888b8
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n27_B n26_B n26_L (by decide +kernel)
def n27_Z : List SliceD := [(0xf0f0,3,[3,1,0],true)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n27_s0
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [8,16,32,0x80,0x800,0x8000]
def n27_QM : List Nat := [1,2,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n27_C16 := toC16 n27_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n27_PM n27_QM n27_C16 [] := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_h : List Nat := [0]
def n27_d3 := [[CM,DE,EQ,FR]]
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
def n28_T : Nat := 0xa8aca8aca8aca8ac
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := []
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by simp [n28_Z]
def n28_C : List (Nat × List (Nat × Nat × Nat)) := []
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [4,8,32,0x80,0x800,0x2000,0x8000]
def n28_QM : List Nat := [1,2,16,64,0x100,0x200,0x400,0x1000,0x4000]
def n28_C16 := toC16 n28_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n28_PM n28_QM n28_C16 [] := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_h : List Nat := []
def n28_d3 := [[CM,DE,EQ,FR]]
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
def n29_T : Nat := 0x2ee02ee02ee02ee
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := []
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by simp [n29_Z]
def n29_C : List (Nat × List (Nat × Nat × Nat)) := []
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [2,4,8,32,64,0x80,0x200]
def n29_QM : List Nat := [1,16,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n29_C16 := toC16 n29_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n29_PM n29_QM n29_C16 [] := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_h : List Nat := []
def n29_d3 := [[CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3 : LevelN true n29_T 3 n29_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n29_cfg (LevelN_nil true n29_T 2) rfl rfl (by decide +kernel)
def n29_x3 := toC16 n29_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len3 : 1 = n29_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 4 :=
  lowSearch n29_B n29_l3 (by decide +kernel)
def n30_T : Nat := 0xa8a8afaca8a8afac
def n30_R : List Nat := [0,1,2,3,4]
def n30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s0 : SliceProp true n30_R n30_T (0x33333333,4,[0,2,3,4],false) :=
  mkSlice (w := 0) n30_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s1 : SliceProp true n30_R n30_T (0xf0f0f0f,4,[1,0,3,4],false) :=
  mkSlice (w := 0) n30_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s2 : SliceProp true n30_R n30_T (0xff00ff00,4,[4,2,1,0],true) :=
  mkSlice (w := 8) n30_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s3 : SliceProp true n30_R n30_T (0xffff,4,[0,1,3,2],false) :=
  mkSlice (w := 0) n30_B n21_B n21_L (by decide +kernel)
def n30_Z : List SliceD := [(0x33333333,4,[0,2,3,4],false),(0xf0f0f0f,4,[1,0,3,4],false),(0xff00ff00,4,[4,2,1,0],true),(0xffff,4,[0,1,3,2],false)]
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n30_s0
  · exact n30_s1
  · exact n30_s2
  · exact n30_s3
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(3,[])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[],[2,3,5,7,8,9,10,11,13,15,19,21,23,27,29,31],[0,1,4,6,12,14,16,17,18,20,22,24,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [4,8,32,0x80,0x100,0x200,0x400,0x800,0x2000,0x8000,0x80000,0x200000,0x800000,0x8000000,0x20000000,0x80000000]
def n30_QM : List Nat := [1,2,16,64,0x1000,0x4000,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def n30_C16 := toC16 n30_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 4 4 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n30_PM n30_QM n30_C16 [] := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_h : List Nat := [0,1,2,3]
def n30_d5 := [[CM,DE,EQ,FR,GF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l5 : LevelN true n30_T 5 n30_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xe0054]) n30_cfg (LevelN_nil true n30_T 4) rfl rfl (by decide +kernel)
def n30_x5 := toC16 n30_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len5 : 1 = n30_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 6 :=
  lowSearch n30_B n30_l5 (by decide +kernel)
def n31_T : Nat := 0xeee6eee6eee6eee6
def n31_R : List Nat := [0,1,2,3]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s0 : SliceProp true n31_R n31_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n31_B n2_B n2_L (by decide +kernel)
def n31_Z : List SliceD := [(0xf0f,4,[3,0,1],false)]
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n31_s0
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[],[1,2,5,6,7,9,10,11,13,14,15],[0,3,4,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,4,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n31_QM : List Nat := [1,8,16,0x100,0x1000]
def n31_C16 := toC16 n31_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 5 5 31 11 5 32 0x4210842108421 0x7fffffffffffff n31_PM n31_QM n31_C16 [] := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_h : List Nat := [0,1,2,3,4]
def n31_d4 := [[CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l4 : LevelN true n31_T 4 n31_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x8c0440]) n31_cfg (LevelN_nil true n31_T 3) rfl rfl (by decide +kernel)
def n31_x4 := toC16 n31_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len4 : 1 = n31_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 5 :=
  lowSearch n31_B n31_l4 (by decide +kernel)
def n32_T : Nat := 0x2c2c2c2c2c2c2c2c
def n32_R : List Nat := [0,1,2]
def n32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := []
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by simp [n32_Z]
def n32_C : List (Nat × List (Nat × Nat × Nat)) := []
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [4,8,32]
def n32_QM : List Nat := [1,2,16,64,0x80]
def n32_C16 := toC16 n32_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 0 0 31 3 5 32 0x421 0x7fff n32_PM n32_QM n32_C16 [] := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_h : List Nat := []
def n32_d1 := [[DE,DP],[DN,EQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l1 : LevelN true n32_T 1 n32_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n32_cfg (LevelN_nil true n32_T 0) rfl rfl (by decide +kernel)
def n32_x1 := toC16 n32_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len1 : 2 = n32_d1.length := by decide +kernel
def n32_d2 := [[DE,DZ,EQ],[AZ,DE,EQ],[CB,DE,EQ],[BL,DE,EQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l2 : LevelN true n32_T 2 n32_d2 :=
  levelStep_fast (nl := 2) (nx := n32_x1) (hintWords 2 512 [2]) n32_cfg n32_l1 n32_len1 rfl (by decide +kernel)
def n32_x2 := toC16 n32_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len2 : 4 = n32_d2.length := by decide +kernel
def n32_d3 := [[CM,DE,EQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l3 : LevelN true n32_T 3 n32_d3 :=
  levelStep_fast (nl := 4) (nx := n32_x2) (hintWords 4 256 [0xe4]) n32_cfg n32_l2 n32_len2 rfl (by decide +kernel)
def n32_x3 := toC16 n32_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len3 : 1 = n32_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 4 :=
  lowSearch n32_B n32_l3 (by decide +kernel)
def n33_T : Nat := 0x2ec02ec02ec02ec
def n33_R : List Nat := [0,1,2,3]
def n33_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n33_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s1 : SliceProp true n33_R n33_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n33_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s2 : SliceProp true n33_R n33_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n33_B n32_B n32_L (by decide +kernel)
def n33_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n33_s0
  · exact n33_s1
  · exact n33_s2
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[],[2,3,5,6,7,9],[0,1,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [4,8,32,64,0x80,0x200]
def n33_QM : List Nat := [1,2,16,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n33_C16 := toC16 n33_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 3 3 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n33_PM n33_QM n33_C16 [] := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_h : List Nat := [0,2,1]
def n33_d5 := [[CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l5 : LevelN true n33_T 5 n33_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xaa55a9a00000100]) n33_cfg (LevelN_nil true n33_T 4) rfl rfl (by decide +kernel)
def n33_x5 := toC16 n33_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len5 : 1 = n33_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 6 :=
  lowSearch n33_B n33_l5 (by decide +kernel)
def n34_T : Nat := 0xbf00bf00bf00bf0
def n34_R : List Nat := [0,1,2,3]
def n34_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s0 : SliceProp true n34_R n34_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n34_B n14_B n14_L (by decide +kernel)
def n34_Z : List SliceD := [(0x5555,4,[2,1,3],false)]
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n34_s0
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[4,5,6,7,8,9,11],[0,1,2,3,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x800]
def n34_QM : List Nat := [1,2,4,8,0x400,0x1000,0x2000,0x4000,0x8000]
def n34_C16 := toC16 n34_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n34_PM n34_QM n34_C16 [] := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_h : List Nat := [0,1,2,3,4]
def n34_d4 := [[CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l4 : LevelN true n34_T 4 n34_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x4688000000]) n34_cfg (LevelN_nil true n34_T 3) rfl rfl (by decide +kernel)
def n34_x4 := toC16 n34_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len4 : 1 = n34_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 5 :=
  lowSearch n34_B n34_l4 (by decide +kernel)
def n35_T : Nat := 0x3effcf003effcf0
def n35_R : List Nat := [0,1,2,3,4]
def n35_E : List (Nat × Nat × Nat) := [(0,20,21),(1,8,10),(2,0,4),(3,2,10),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0x55555555,7,[1,2,3,4],false) :=
  mkSlice (w := 0) n35_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s1 : SliceProp true n35_R n35_T (0xaaaaaaaa,6,[2,1,4,3],false) :=
  mkSlice (w := 1) n35_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s2 : SliceProp true n35_R n35_T (0x33333333,5,[0,3,2,4],false) :=
  mkSlice (w := 0) n35_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s3 : SliceProp true n35_R n35_T (0x44444444,4,[2,3,4],false) :=
  mkSlice (w := 2) n35_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s4 : SliceProp true n35_R n35_T (0x5050505,4,[4,1,3],false) :=
  mkSlice (w := 0) n35_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s5 : SliceProp true n35_R n35_T (0xff00ff,5,[2,4,0,1],false) :=
  mkSlice (w := 0) n35_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s6 : SliceProp true n35_R n35_T (0x55005500,4,[1,2,4],false) :=
  mkSlice (w := 8) n35_B n16_B n16_L (by decide +kernel)
def n35_Z : List SliceD := [(0x55555555,7,[1,2,3,4],false),(0xaaaaaaaa,6,[2,1,4,3],false),(0x33333333,5,[0,3,2,4],false),(0x44444444,4,[2,3,4],false),(0x5050505,4,[4,1,3],false),(0xff00ff,5,[2,4,0,1],false),(0x55005500,4,[1,2,4],false)]
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n35_s0
  · exact n35_s1
  · exact n35_s2
  · exact n35_s3
  · exact n35_s4
  · exact n35_s5
  · exact n35_s6
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(1,[]),(0,[]),(2,[]),(3,[]),(6,[]),(4,[]),(0,[(1,1,3)]),(0,[(3,1,3)])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[],[4,5,6,7,10,11,12,13,14,15,16,17,18,19,21,22,23,24,25],[0,1,2,3,8,9,20,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [16,32,64,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x1000000,0x2000000]
def n35_QM : List Nat := [1,2,4,8,0x100,0x200,0x100000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n35_C16 := toC16 n35_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 9 9 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n35_PM n35_QM n35_C16 [] := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_h : List Nat := [1,0,4,5,2,3,6,7,8]
def n35_d7 := [[CM,DE,EQ,FR,GF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7 : LevelN true n35_T 7 n35_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x505086760550434305404343111121021110111121121111]) n35_cfg (LevelN_nil true n35_T 6) rfl rfl (by decide +kernel)
def n35_x7 := toC16 n35_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len7 : 1 = n35_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 8 :=
  lowSearch n35_B n35_l7 (by decide +kernel)
def n36_T : Nat := 0x2cec2cec2cec2cec
def n36_R : List Nat := [0,1,2,3]
def n36_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s0 : SliceProp true n36_R n36_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n36_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s1 : SliceProp true n36_R n36_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n36_B n26_B n26_L (by decide +kernel)
def n36_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xf0f0,3,[0,1,3],false)]
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n36_s0
  · exact n36_s1
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,2)]),(0,[(2,0,2)])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x2000]
def n36_QM : List Nat := [1,2,16,0x100,0x200,0x1000,0x4000,0x8000]
def n36_C16 := toC16 n36_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n36_PM n36_QM n36_C16 [] := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_h : List Nat := [1,0,2,3]
def n36_d4 := [[CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4 : LevelN true n36_T 4 n36_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x5e50]) n36_cfg (LevelN_nil true n36_T 3) rfl rfl (by decide +kernel)
def n36_x4 := toC16 n36_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len4 : 1 = n36_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 5 :=
  lowSearch n36_B n36_l4 (by decide +kernel)
def n37_T : Nat := 0xbf0fbc00bf0fbc0
def n37_R : List Nat := [0,1,2,3,4]
def n37_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0x55555555,7,[2,1,3,4],false) :=
  mkSlice (w := 0) n37_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s1 : SliceProp true n37_R n37_T (0xaaaaaaaa,6,[1,3,2,4],false) :=
  mkSlice (w := 1) n37_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s2 : SliceProp true n37_R n37_T (0x11111111,4,[3,2,4],false) :=
  mkSlice (w := 0) n37_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s3 : SliceProp true n37_R n37_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n37_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s4 : SliceProp true n37_R n37_T (0x50505050,4,[1,3,4],false) :=
  mkSlice (w := 4) n37_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s5 : SliceProp true n37_R n37_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n37_B n34_B n34_L (by decide +kernel)
def n37_Z : List SliceD := [(0x55555555,7,[2,1,3,4],false),(0xaaaaaaaa,6,[1,3,2,4],false),(0x11111111,4,[3,2,4],false),(0xcccccccc,5,[0,2,3,4],false),(0x50505050,4,[1,3,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n37_s0
  · exact n37_s1
  · exact n37_s2
  · exact n37_s3
  · exact n37_s4
  · exact n37_s5
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(4,[]),(1,[]),(5,[]),(0,[]),(2,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,0,3)]),(0,[(2,0,3)]),(0,[(0,2,3)]),(0,[(3,2,3)])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[],[6,7,8,9,11,12,13,14,15,20,21,22,23,24,25,27],[0,1,2,3,4,5,10,16,17,18,19,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [64,0x80,0x100,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x8000000]
def n37_QM : List Nat := [1,2,4,8,16,32,0x400,0x10000,0x20000,0x40000,0x80000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n37_C16 := toC16 n37_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 12 12 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n37_PM n37_QM n37_C16 [] := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_h : List Nat := [1,0,3,2,5,4,8,6,7,9,10,11]
def n37_d7 := [[CM,DE,EQ,FR,GF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7 : LevelN true n37_T 7 n37_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0xb33a19338817160305050501052331221241141211250041]) n37_cfg (LevelN_nil true n37_T 6) rfl rfl (by decide +kernel)
def n37_x7 := toC16 n37_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len7 : 1 = n37_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 8 :=
  lowSearch n37_B n37_l7 (by decide +kernel)
def n38_T : Nat := 0x888888fa888888fa
def n38_R : List Nat := [0,1,2,3,4]
def n38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0xff00ff,4,[0,1,2,4],false) :=
  mkSlice (w := 0) n38_B n8_B n8_L (by decide +kernel)
def n38_Z : List SliceD := [(0xff00ff,4,[0,1,2,4],false)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n38_s0
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[],[1,3,4,5,6,7,11,15,19,23,27,31],[0,2,8,9,10,12,13,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [2,8,16,32,64,0x80,0x800,0x8000,0x80000,0x800000,0x8000000,0x80000000]
def n38_QM : List Nat := [1,4,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n38_C16 := toC16 n38_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 1 1 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n38_PM n38_QM n38_C16 [] := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_h : List Nat := [0]
def n38_d4 := [[CM,DE,EQ,FR,GF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4 : LevelN true n38_T 4 n38_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n38_cfg (LevelN_nil true n38_T 3) rfl rfl (by decide +kernel)
def n38_x4 := toC16 n38_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len4 : 1 = n38_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 5 :=
  lowSearch n38_B n38_l4 (by decide +kernel)
def n39_T : Nat := 0x8aff8a008aff8a
def n39_R : List Nat := [0,1,2,3,4]
def n39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s0 : SliceProp true n39_R n39_T (0xaaaaaaaa,4,[4,3,2,1],true) :=
  mkSlice (w := 1) n39_B n27_B n27_L (by decide +kernel)
def n39_Z : List SliceD := [(0xaaaaaaaa,4,[4,3,2,1],true)]
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n39_s0
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,2,3)])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[],[1,3,7,8,9,10,11,12,13,14,15,17,19,23],[0,2,4,5,6,16,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [2,8,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x800000]
def n39_QM : List Nat := [1,4,16,32,64,0x10000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n39_C16 := toC16 n39_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 1 1 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n39_PM n39_QM n39_C16 [] := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_h : List Nat := [0]
def n39_d4 := [[CM,DE,EQ,FR,GF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l4 : LevelN true n39_T 4 n39_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n39_cfg (LevelN_nil true n39_T 3) rfl rfl (by decide +kernel)
def n39_x4 := toC16 n39_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len4 : 1 = n39_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 5 :=
  lowSearch n39_B n39_l4 (by decide +kernel)
def n40_T : Nat := 0xaf80af80af80af8
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n40_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s1 : SliceProp true n40_R n40_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n40_B n26_B n26_L (by decide +kernel)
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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n40_PM n40_QM n40_C16 [] := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_h : List Nat := [0,1,2,3]
def n40_d4 := [[CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l4 : LevelN true n40_T 4 n40_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xd904]) n40_cfg (LevelN_nil true n40_T 3) rfl rfl (by decide +kernel)
def n40_x4 := toC16 n40_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len4 : 1 = n40_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 5 :=
  lowSearch n40_B n40_l4 (by decide +kernel)
def n41_T : Nat := 0x1818181818181818
def n41_R : List Nat := [0,1,2]
def n41_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
def n41_Z : List SliceD := []
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by simp [n41_Z]
def n41_C : List (Nat × List (Nat × Nat × Nat)) := []
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [8,16]
def n41_QM : List Nat := [1,2,4,32,64,0x80]
def n41_C16 := toC16 n41_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 0 0 63 2 6 64 65 0xfff n41_PM n41_QM n41_C16 [] := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_h : List Nat := []
def n41_d2 := [[BY,DZ,EQ],[CM,DE,FA],[CM,CW,DE],[CM,DS,EQ],[BA,DE,EQ],[CF,DE,EQ],[BC,CM,EQ],[AH,BL,DE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l2 : LevelN true n41_T 2 n41_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n41_cfg (LevelN_nil true n41_T 1) rfl rfl (by decide +kernel)
def n41_x2 := toC16 n41_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len2 : 8 = n41_d2.length := by decide +kernel
def n41_d3 := [[BY,CM,DE,EQ],[CM,DE,DZ,EQ],[AZ,CM,DE,EQ],[CB,CM,DE,EQ],[CM,DE,EQ,FH],[AH,CM,DE,EQ],[BB,CM,DE,EQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3 : LevelN true n41_T 3 n41_d3 :=
  levelStep_fast (nl := 8) (nx := n41_x2) (hintWords 16 128 [0xf76dc3a100]) n41_cfg n41_l2 n41_len2 rfl (by decide +kernel)
def n41_x3 := toC16 n41_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len3 : 7 = n41_d3.length := by decide +kernel
def n41_d4 := [[CM,DE,EQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l4 : LevelN true n41_T 4 n41_d4 :=
  levelStep_fast (nl := 7) (nx := n41_x3) (hintWords 16 128 [0x6cbad5439210]) n41_cfg n41_l3 n41_len3 rfl (by decide +kernel)
def n41_x4 := toC16 n41_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len4 : 1 = n41_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 5 :=
  lowSearch n41_B n41_l4 (by decide +kernel)
def n42_T : Nat := 0x1ac01ac01ac01ac
def n42_R : List Nat := [0,1,2,3]
def n42_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0x5555,4,[1,3,2],false) :=
  mkSlice (w := 0) n42_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s1 : SliceProp true n42_R n42_T (0x3333,5,[0,2,3],false) :=
  mkSlice (w := 0) n42_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s2 : SliceProp true n42_R n42_T (0xf0f,4,[1,0,3],false) :=
  mkSlice (w := 0) n42_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s3 : SliceProp true n42_R n42_T (0xff,3,[0,1,2],false) :=
  mkSlice (w := 0) n42_B n13_B n13_L (by decide +kernel)
def n42_Z : List SliceD := [(0x5555,4,[1,3,2],false),(0x3333,5,[0,2,3],false),(0xf0f,4,[1,0,3],false),(0xff,3,[0,1,2],false)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n42_s0
  · exact n42_s1
  · exact n42_s2
  · exact n42_s3
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(0,[]),(3,[]),(2,[]),(1,[]),(1,[(1,0,1)]),(2,[(3,1,2)]),(0,[(1,1,2)]),(1,[(1,0,2)]),(1,[(1,0,2),(3,1,3)]),(1,[(3,0,2)]),(2,[(1,0,1)]),(1,[(2,0,1)]),(0,[(1,0,2),(1,1,2)]),(0,[(1,1,2),(1,0,2)]),(1,[(3,1,2)]),(1,[(1,1,2)]),(1,[(1,1,2),(3,0,3)]),(0,[(2,1,2)])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[[]],[2,3,5,7,8],[0,1,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [4,8,32,0x80,0x100]
def n42_QM : List Nat := [1,2,16,64,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n42_C16 := toC16 n42_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 19 19 2047 5 11 2048 0x100200400801 0x7fffffffffffff n42_PM n42_QM n42_C16 [] := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_h : List Nat := [3,2,1,4,6,0,13,7,16,8,5,15,10,14,9,11,12,17,18]
def n42_d2 := [[BP,FI,FK],[AC,BP,FK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l2 : LevelN true n42_T 2 n42_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [13]) n42_cfg (LevelN_nil true n42_T 1) rfl rfl (by decide +kernel)
def n42_x2 := toC16 n42_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len2 : 2 = n42_d2.length := by decide +kernel
def n42_d3 := [[FH,FK,FR,FY],[BN,FH,FK,FR],[CM,FK,FR,GD],[AB,CM,FK,FR],[CM,FB,FK,FR],[CJ,FK,FR,GC],[BP,CM,FK,FR],[BP,FK,FR,GC],[BP,FK,FR],[CM,FI,FK,GC],[AC,CM,FK,GC],[EQ,FK,FL,FR],[BQ,EQ,FK,FR],[AC,AG,CM,EQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l3 : LevelN true n42_T 3 n42_d3 :=
  levelStep_fast (nl := 2) (nx := n42_x2) (hintWords 32 102 [0xa4db49b4ce698c6]) n42_cfg n42_l2 n42_len2 rfl (by decide +kernel)
def n42_x3 := toC16 n42_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len3 : 14 = n42_d3.length := by decide +kernel
def n42_d4 := [[DE,EQ,FH,FR,FY],[CM,FH,FK,FR],[CM,DE,FH,FR,GC],[CM,DE,EQ,FR,GD],[AB,CM,DE,EQ,FR],[CM,EQ,FK,FR,FY],[AM,CM,DE,EQ,FR],[CM,DE,EQ,FB,FR],[BO,CM,EQ,FK,FR],[CM,EQ,FK,FM,FR],[BN,CM,EQ,FK,FR],[CM,FK,FR,GC],[CM,EQ,FI,FK,FR],[CM,EQ,FK,FR,GE],[AC,CM,EQ,FK,FR],[AG,CM,EQ,FK,FR],[CJ,DE,EQ,FR,GC],[BP,CM,DE,EQ,FR],[BP,DE,EQ,FR,GC],[BP,DE,EQ,FR],[CM,CU,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l4 : LevelN true n42_T 4 n42_d4 :=
  levelStep_fast (nl := 14) (nx := n42_x3) (hintWords 64 85 [0x21866c644719a0591c760681081d1033df01c0c401e0c310475c6da65560d35410030b1835d71890d54d65460875951000135000c0093]) n42_cfg n42_l3 n42_len3 rfl (by decide +kernel)
def n42_x4 := toC16 n42_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len4 : 21 = n42_d4.length := by decide +kernel
def n42_d5 := [[CM,DE,EQ,FH,FR],[CM,DE,EQ,FR,FY],[BO,CM,DE,EQ,FR],[CM,EQ,FK,FR],[CM,DE,EQ,FR,GC],[AL,CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l5 : LevelN true n42_T 5 n42_d5 :=
  levelStep_fast (nl := 21) (nx := n42_x4) (hintWords 64 85 [0x31030db01801d01c0030c050300a6c204208604208309a08408a0810810590d60c81081086020820420414c12025d60835410451051030d40c50530c10c1041,0x830820c34820820c21023c20429c20c30820830834044040c37834269640560630471c35628607c30c3783]) n42_cfg n42_l4 n42_len4 rfl (by decide +kernel)
def n42_x5 := toC16 n42_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len5 : 6 = n42_d5.length := by decide +kernel
def n42_d6 := [[CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l6 : LevelN true n42_T 6 n42_d6 :=
  levelStep_fast (nl := 6) (nx := n42_x5) (hintWords 32 102 [0x303b8c842106425883a86811866120481]) n42_cfg n42_l5 n42_len5 rfl (by decide +kernel)
def n42_x6 := toC16 n42_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len6 : 1 = n42_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 7 :=
  lowSearch n42_B n42_l6 (by decide +kernel)
def n43_T : Nat := 0x3ec03ec03ec03ec
def n43_R : List Nat := [0,1,2,3]
def n43_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s0 : SliceProp true n43_R n43_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n43_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s1 : SliceProp true n43_R n43_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n43_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s2 : SliceProp true n43_R n43_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n43_B n32_B n32_L (by decide +kernel)
def n43_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false)]
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n43_s0
  · exact n43_s1
  · exact n43_s2
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,1,2)]),(0,[(0,1,2),(1,0,3)]),(0,[(3,1,2)])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [4,8,32,64,0x80,0x100,0x200]
def n43_QM : List Nat := [1,2,16,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n43_C16 := toC16 n43_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n43_PM n43_QM n43_C16 [] := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_h : List Nat := [0,2,1,4,3,5]
def n43_d3 := [[CM,EQ,FJ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l3 : LevelN true n43_T 3 n43_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n43_cfg (LevelN_nil true n43_T 2) rfl rfl (by decide +kernel)
def n43_x3 := toC16 n43_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len3 : 1 = n43_d3.length := by decide +kernel
def n43_d4 := [[CM,DE,EA,EQ,FR],[CM,DE,EQ,FR,GC],[Z,CM,DE,EQ,FR],[AL,CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l4 : LevelN true n43_T 4 n43_d4 :=
  levelStep_fast (nl := 1) (nx := n43_x3) (hintWords 8 170 [0xa09042cc1]) n43_cfg n43_l3 n43_len3 rfl (by decide +kernel)
def n43_x4 := toC16 n43_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len4 : 4 = n43_d4.length := by decide +kernel
def n43_d5 := [[CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l5 : LevelN true n43_T 5 n43_d5 :=
  levelStep_fast (nl := 4) (nx := n43_x4) (hintWords 16 128 [0x98762222222222000100100000000100]) n43_cfg n43_l4 n43_len4 rfl (by decide +kernel)
def n43_x5 := toC16 n43_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len5 : 1 = n43_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 6 :=
  lowSearch n43_B n43_l5 (by decide +kernel)
def n44_T : Nat := 0xad00ad00ad00ad0
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0x3333,5,[0,3,2],false) :=
  mkSlice (w := 0) n44_B n41_B n41_L (by decide +kernel)
def n44_Z : List SliceD := [(0x3333,5,[0,3,2],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n44_s0
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[(2,1,2)])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[],[4,6,7,9,11],[0,1,2,3,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [16,64,0x80,0x200,0x800]
def n44_QM : List Nat := [1,2,4,8,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n44_C16 := toC16 n44_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 13 13 2047 5 11 2048 0x100200400801 0x7fffffffffffff n44_PM n44_QM n44_C16 [] := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_h : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12]
def n44_d5 := [[CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5 : LevelN true n44_T 5 n44_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0xcba900000000000087654321000000]) n44_cfg (LevelN_nil true n44_T 4) rfl rfl (by decide +kernel)
def n44_x5 := toC16 n44_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len5 : 1 = n44_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 6 :=
  lowSearch n44_B n44_l5 (by decide +kernel)
def n45_T : Nat := 0xbfbc0000bfbc0
def n45_R : List Nat := [0,1,2,3,4]
def n45_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0x55555555,7,[2,3,1,4],false) :=
  mkSlice (w := 0) n45_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s1 : SliceProp true n45_R n45_T (0xaaaaaaaa,6,[1,3,2,4],false) :=
  mkSlice (w := 1) n45_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s2 : SliceProp true n45_R n45_T (0x11111111,4,[3,2,4],false) :=
  mkSlice (w := 0) n45_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s3 : SliceProp true n45_R n45_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n45_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s4 : SliceProp true n45_R n45_T (0xf0f0f0f,5,[0,1,3,4],false) :=
  mkSlice (w := 0) n45_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s5 : SliceProp true n45_R n45_T (0xff00ff,6,[1,0,4,2],false) :=
  mkSlice (w := 0) n45_B n44_B n44_L (by decide +kernel)
def n45_Z : List SliceD := [(0x55555555,7,[2,3,1,4],false),(0xaaaaaaaa,6,[1,3,2,4],false),(0x11111111,4,[3,2,4],false),(0xcccccccc,6,[0,2,3,4],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xff00ff,6,[1,0,4,2],false)]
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
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(3,[]),(2,[]),(1,[]),(0,[]),(4,[]),(0,[(1,0,3)]),(0,[(3,0,3)])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[],[6,7,8,9,11,12,13,14,15,16,17,19],[0,1,2,3,4,5,10,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [64,0x80,0x100,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x80000]
def n45_QM : List Nat := [1,2,4,8,16,32,0x400,0x40000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n45_C16 := toC16 n45_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 8 8 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n45_PM n45_QM n45_C16 [] := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_h : List Nat := [0,1,3,2,5,4,6,7]
def n45_d7 := [[CM,DE,EQ,FR,GF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l7 : LevelN true n45_T 7 n45_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0xf7500024900024969a000713689249]) n45_cfg (LevelN_nil true n45_T 6) rfl rfl (by decide +kernel)
def n45_x7 := toC16 n45_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len7 : 1 = n45_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 8 :=
  lowSearch n45_B n45_l7 (by decide +kernel)
def n46_T : Nat := 0xaec0aec0aec0aec
def n46_R : List Nat := [0,1,2,3]
def n46_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s0 : SliceProp true n46_R n46_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n46_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s1 : SliceProp true n46_R n46_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n46_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s2 : SliceProp true n46_R n46_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n46_B n13_B n13_L (by decide +kernel)
def n46_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,3,[0,1,3],false)]
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by
  simp only [n46_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n46_s0
  · exact n46_s1
  · exact n46_s2
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(1,[])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[[]],[2,3,5,6,7,9,11],[0,1,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [4,8,32,64,0x80,0x200,0x800]
def n46_QM : List Nat := [1,2,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n46_C16 := toC16 n46_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n46_PM n46_QM n46_C16 [] := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_h : List Nat := [1,4,0,2,3]
def n46_d3 := [[CJ,DE,EQ,FR],[CM,DL,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l3 : LevelN true n46_T 3 n46_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n46_cfg (LevelN_nil true n46_T 2) rfl rfl (by decide +kernel)
def n46_x3 := toC16 n46_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len3 : 2 = n46_d3.length := by decide +kernel
def n46_d4 := [[CM,EQ,FR,FZ],[CM,DE,EQ,FR,GC],[AL,CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l4 : LevelN true n46_T 4 n46_d4 :=
  levelStep_fast (nl := 2) (nx := n46_x3) (hintWords 8 170 [0x98d8d2]) n46_cfg n46_l3 n46_len3 rfl (by decide +kernel)
def n46_x4 := toC16 n46_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len4 : 3 = n46_d4.length := by decide +kernel
def n46_d5 := [[CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l5 : LevelN true n46_T 5 n46_d5 :=
  levelStep_fast (nl := 3) (nx := n46_x4) (hintWords 8 170 [0xe30925904809241248249]) n46_cfg n46_l4 n46_len4 rfl (by decide +kernel)
def n46_x5 := toC16 n46_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len5 : 1 = n46_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 6 :=
  lowSearch n46_B n46_l5 (by decide +kernel)
def n47_T : Nat := 0x2acc2acc2acc2acc
def n47_R : List Nat := [0,1,2,3]
def n47_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,11,15),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s0 : SliceProp true n47_R n47_T (0xaaaa,4,[1,3,2],false) :=
  mkSlice (w := 1) n47_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s1 : SliceProp true n47_R n47_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n47_B n13_B n13_L (by decide +kernel)
def n47_Z : List SliceD := [(0xaaaa,4,[1,3,2],false),(0xf0f,3,[0,1,3],false)]
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by
  simp only [n47_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n47_s0
  · exact n47_s1
def n47_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(2,0,2)]),(0,[(2,1,2)])]
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[],[2,3,6,7,9,11,13],[0,1,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [4,8,64,0x80,0x200,0x800,0x2000]
def n47_QM : List Nat := [1,2,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def n47_C16 := toC16 n47_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n47_PM n47_QM n47_C16 [] := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_h : List Nat := [0,1,2,3]
def n47_d4 := [[CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l4 : LevelN true n47_T 4 n47_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xc854]) n47_cfg (LevelN_nil true n47_T 3) rfl rfl (by decide +kernel)
def n47_x4 := toC16 n47_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len4 : 1 = n47_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 5 :=
  lowSearch n47_B n47_l4 (by decide +kernel)
def n48_T : Nat := 0x2ce02ce02ce02ce0
def n48_R : List Nat := [0,1,2,3]
def n48_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n48_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s1 : SliceProp true n48_R n48_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n48_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s2 : SliceProp true n48_R n48_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n48_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s3 : SliceProp true n48_R n48_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n48_B n32_B n32_L (by decide +kernel)
def n48_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,1,3],false),(0xf0f0,3,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n48_s0
  · exact n48_s1
  · exact n48_s2
  · exact n48_s3
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[]),(0,[(0,0,1)]),(1,[(0,1,2)]),(0,[(0,0,1),(0,0,2)]),(0,[(0,0,2)])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[[]],[5,6,7,10,11,13],[0,1,2,3,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [32,64,0x80,0x400,0x800,0x2000]
def n48_QM : List Nat := [1,2,4,8,16,0x100,0x200,0x1000,0x4000,0x8000]
def n48_C16 := toC16 n48_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 8 8 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n48_PM n48_QM n48_C16 [] := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_h : List Nat := [1,2,5,0,3,7,6,4]
def n48_d3 := [[CM,DB,DD,EQ],[CM,DE,DK,EQ],[BB,CM,DD,EQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l3 : LevelN true n48_T 3 n48_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x175]) n48_cfg (LevelN_nil true n48_T 2) rfl rfl (by decide +kernel)
def n48_x3 := toC16 n48_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len3 : 3 = n48_d3.length := by decide +kernel
def n48_d4 := [[CM,DB,DE,EQ,FR],[BB,CM,DE,EQ,FR],[CM,DD,DE,EQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l4 : LevelN true n48_T 4 n48_d4 :=
  levelStep_fast (nl := 3) (nx := n48_x3) (hintWords 16 128 [0xa811575755575a91238432]) n48_cfg n48_l3 n48_len3 rfl (by decide +kernel)
def n48_x4 := toC16 n48_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len4 : 3 = n48_d4.length := by decide +kernel
def n48_d5 := [[CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l5 : LevelN true n48_T 5 n48_d5 :=
  levelStep_fast (nl := 3) (nx := n48_x4) (hintWords 16 128 [0x1011111a190081111220032232222]) n48_cfg n48_l4 n48_len4 rfl (by decide +kernel)
def n48_x5 := toC16 n48_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len5 : 1 = n48_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 6 :=
  lowSearch n48_B n48_l5 (by decide +kernel)
def n49_T : Nat := 0xeee2eee2eee2eee2
def n49_R : List Nat := [0,1,2,3]
def n49_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s0 : SliceProp true n49_R n49_T (0xf0f,3,[3,0,1],false) :=
  mkSlice (w := 0) n49_B n13_B n13_L (by decide +kernel)
def n49_Z : List SliceD := [(0xf0f,3,[3,0,1],false)]
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by
  simp only [n49_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n49_s0
def n49_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [2,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n49_QM : List Nat := [1,4,8,16,0x100,0x1000]
def n49_C16 := toC16 n49_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n49_PM n49_QM n49_C16 [] := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_h : List Nat := [0]
def n49_d3 := [[CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l3 : LevelN true n49_T 3 n49_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n49_cfg (LevelN_nil true n49_T 2) rfl rfl (by decide +kernel)
def n49_x3 := toC16 n49_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len3 : 1 = n49_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 4 :=
  lowSearch n49_B n49_l3 (by decide +kernel)
def n50_T : Nat := 0x2fc02fc02fc02fc
def n50_R : List Nat := [0,1,2,3]
def n50_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s0 : SliceProp true n50_R n50_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n50_B n16_B n16_L (by decide +kernel)
def n50_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by
  simp only [n50_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n50_s0
def n50_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[],[2,3,4,5,6,7,9],[0,1,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [4,8,16,32,64,0x80,0x200]
def n50_QM : List Nat := [1,2,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n50_C16 := toC16 n50_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n50_PM n50_QM n50_C16 [] := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_h : List Nat := [1,0,2,3]
def n50_d4 := [[CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l4 : LevelN true n50_T 4 n50_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x380555]) n50_cfg (LevelN_nil true n50_T 3) rfl rfl (by decide +kernel)
def n50_x4 := toC16 n50_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len4 : 1 = n50_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 5 :=
  lowSearch n50_B n50_l4 (by decide +kernel)
def n51_T : Nat := 0x2eefcf002eefcf0
def n51_R : List Nat := [0,1,2,3,4]
def n51_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,0,4),(3,2,10),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s0 : SliceProp true n51_R n51_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n51_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s1 : SliceProp true n51_R n51_T (0xaaaaaaaa,6,[2,1,4,3],false) :=
  mkSlice (w := 1) n51_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s2 : SliceProp true n51_R n51_T (0x33333333,5,[0,2,3,4],false) :=
  mkSlice (w := 0) n51_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s3 : SliceProp true n51_R n51_T (0x44444444,4,[2,3,4],false) :=
  mkSlice (w := 2) n51_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s4 : SliceProp true n51_R n51_T (0xf0f0f0f,6,[0,1,4,3],false) :=
  mkSlice (w := 0) n51_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s5 : SliceProp true n51_R n51_T (0xff00ff,4,[2,4,0,1],false) :=
  mkSlice (w := 0) n51_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s6 : SliceProp true n51_R n51_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n51_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s7 : SliceProp true n51_R n51_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n51_B n29_B n29_L (by decide +kernel)
def n51_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0xaaaaaaaa,6,[2,1,4,3],false),(0x33333333,5,[0,2,3,4],false),(0x44444444,4,[2,3,4],false),(0xf0f0f0f,6,[0,1,4,3],false),(0xff00ff,4,[2,4,0,1],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by
  simp only [n51_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n51_s0
  · exact n51_s1
  · exact n51_s2
  · exact n51_s3
  · exact n51_s4
  · exact n51_s5
  · exact n51_s6
  · exact n51_s7
def n51_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(2,[]),(1,[]),(5,[]),(6,[]),(0,[]),(3,[]),(4,[]),(1,[(0,2,3)]),(0,[(0,2,3)]),(4,[(0,2,3)]),(1,[(3,2,3)]),(4,[(3,2,3)]),(0,[(2,2,3)])]
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[[]],[4,5,6,7,10,11,12,13,14,15,17,18,19,21,22,23,25],[0,1,2,3,8,9,16,20,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [16,32,64,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000]
def n51_QM : List Nat := [1,2,4,8,0x100,0x200,0x10000,0x100000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n51_C16 := toC16 n51_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 14 14 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n51_PM n51_QM n51_C16 [] := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_h : List Nat := [3,2,4,1,6,7,0,8,9,11,5,10,12,13]
def n51_d6 := [[CM,DE,EQ,FN,FR,GF],[S,CM,DE,EQ,FR,GF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6 : LevelN true n51_T 6 n51_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x33300db033373c313636b332233330343333437a343316389382398]) n51_cfg (LevelN_nil true n51_T 5) rfl rfl (by decide +kernel)
def n51_x6 := toC16 n51_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len6 : 2 = n51_d6.length := by decide +kernel
def n51_d7 := [[CM,DE,EQ,FR,GF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l7 : LevelN true n51_T 7 n51_d7 :=
  levelStep_fast (nl := 2) (nx := n51_x6) (hintWords 16 128 [0x4f4e7777744761616441616122225224422222152221]) n51_cfg n51_l6 n51_len6 rfl (by decide +kernel)
def n51_x7 := toC16 n51_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len7 : 1 = n51_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 8 :=
  lowSearch n51_B n51_l7 (by decide +kernel)
def n52_T : Nat := 0xaa80aa80aa80aa8
def n52_R : List Nat := [0,1,2,3]
def n52_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s0 : SliceProp true n52_R n52_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n52_B n10_B n10_L (by decide +kernel)
def n52_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by
  simp only [n52_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n52_s0
def n52_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[],[3,5,7,9,11],[0,1,2,4,6,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [8,32,0x80,0x200,0x800]
def n52_QM : List Nat := [1,2,4,16,64,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n52_C16 := toC16 n52_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n52_PM n52_QM n52_C16 [] := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_h : List Nat := [0,1,2,3,4]
def n52_d4 := [[CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l4 : LevelN true n52_T 4 n52_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23440000]) n52_cfg (LevelN_nil true n52_T 3) rfl rfl (by decide +kernel)
def n52_x4 := toC16 n52_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len4 : 1 = n52_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_L : LowN true n52_R n52_T 5 :=
  lowSearch n52_B n52_l4 (by decide +kernel)
def n53_T : Nat := 0xae00ae00ae00ae0
def n53_R : List Nat := [0,1,2,3]
def n53_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s0 : SliceProp true n53_R n53_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n53_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s1 : SliceProp true n53_R n53_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n53_B n32_B n32_L (by decide +kernel)
def n53_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
theorem n53_Z_ok : ∀ s ∈ n53_Z, SliceProp true n53_R n53_T s := by
  simp only [n53_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n53_s0
  · exact n53_s1
def n53_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,0,1)]),(1,[(1,0,1)]),(1,[(1,0,1),(0,2,3)]),(1,[(2,0,1)]),(0,[(2,0,1)]),(1,[(0,0,2)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(1,[(3,0,2),(1,1,3)]),(1,[(3,0,2)])]
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[],[[]],[5,6,7,9,11],[0,1,2,3,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t :=
  mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [32,64,0x80,0x200,0x800]
def n53_QM : List Nat := [1,2,4,8,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n53_C16 := toC16 n53_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 12 12 2047 5 11 2048 0x100200400801 0x7fffffffffffff n53_PM n53_QM n53_C16 [] := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_h : List Nat := [0,1,4,10,2,3,5,6,7,8,9,11]
def n53_d3 := [[CM,DE,EQ,FC],[AB,CM,DE,EQ],[CM,DE,FB,FR],[CD,CM,DE,FR],[DE,EQ,FD,FR],[AI,DE,EQ,FR],[CJ,DE,EQ,FR],[BP,DE,EQ,FR],[Z,AL,CM,DE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l3 : LevelN true n53_T 3 n53_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0xa4]) n53_cfg (LevelN_nil true n53_T 2) rfl rfl (by decide +kernel)
def n53_x3 := toC16 n53_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len3 : 9 = n53_d3.length := by decide +kernel
def n53_d4 := [[CB,CM,DE,EQ,FR],[CM,DE,EQ,FH,FR],[AH,CM,DE,EQ,FR],[BL,CM,DE,EQ,FR],[CG,CM,DE,EQ,FR],[CM,DE,EQ,FR,FY],[U,CM,DE,EQ,FR],[BO,CM,DE,EQ,FR],[CM,DE,EA,EQ,FR],[CM,DE,EQ,FR,GC],[Z,CM,DE,EQ,FR],[AL,CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l4 : LevelN true n53_T 4 n53_d4 :=
  levelStep_fast (nl := 9) (nx := n53_x3) (hintWords 32 102 [0x2810500100672082305bdc1024200810708001314206b00118820]) n53_cfg n53_l3 n53_len3 rfl (by decide +kernel)
def n53_x4 := toC16 n53_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len4 : 12 = n53_d4.length := by decide +kernel
def n53_d5 := [[CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l5 : LevelN true n53_T 5 n53_d5 :=
  levelStep_fast (nl := 12) (nx := n53_x4) (hintWords 32 102 [0x2f6ad0010000000000082728c1ee6b02000000]) n53_cfg n53_l4 n53_len4 rfl (by decide +kernel)
def n53_x5 := toC16 n53_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len5 : 1 = n53_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_L : LowN true n53_R n53_T 6 :=
  lowSearch n53_B n53_l5 (by decide +kernel)
def n54_T : Nat := 0xaea0aea0aea0aea
def n54_R : List Nat := [0,1,2,3]
def n54_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
def n54_Z : List SliceD := []
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by simp [n54_Z]
def n54_C : List (Nat × List (Nat × Nat × Nat)) := []
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [2,8,32,64,0x80,0x200,0x800]
def n54_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n54_C16 := toC16 n54_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n54_PM n54_QM n54_C16 [] := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_h : List Nat := []
def n54_d3 := [[CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3 : LevelN true n54_T 3 n54_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n54_cfg (LevelN_nil true n54_T 2) rfl rfl (by decide +kernel)
def n54_x3 := toC16 n54_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len3 : 1 = n54_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 4 :=
  lowSearch n54_B n54_l3 (by decide +kernel)
def n55_T : Nat := 0xeac8eac8eac8eac8
def n55_R : List Nat := [0,1,2,3]
def n55_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_B : baseOK n55_T n55_R n55_E = true := by decide +kernel
def n55_Z : List SliceD := []
theorem n55_Z_ok : ∀ s ∈ n55_Z, SliceProp true n55_R n55_T s := by simp [n55_Z]
def n55_C : List (Nat × List (Nat × Nat × Nat)) := []
def n55_t : Tabs := (n55_C.map (mkCut true n55_Z),[],[],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_tp : TabsP true n55_R n55_T n55_t :=
  mkTabsP (cutsGood n55_Z_ok (by decide +kernel)) (by decide +kernel)
def n55_PM : List Nat := [8,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n55_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x1000]
def n55_C16 := toC16 n55_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_cfg : DagCfg true n55_R n55_T n55_E n55_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n55_PM n55_QM n55_C16 [] := mkDagCfg n55_B n55_tp (by decide +kernel)
def n55_h : List Nat := []
def n55_d3 := [[CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l3 : LevelN true n55_T 3 n55_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n55_cfg (LevelN_nil true n55_T 2) rfl rfl (by decide +kernel)
def n55_x3 := toC16 n55_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len3 : 1 = n55_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_L : LowN true n55_R n55_T 4 :=
  lowSearch n55_B n55_l3 (by decide +kernel)
def n56_T : Nat := 0xaaeea000aaeea0
def n56_R : List Nat := [0,1,2,3,4]
def n56_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,1,9),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_B : baseOK n56_T n56_R n56_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s0 : SliceProp true n56_R n56_T (0x22222222,4,[2,3,4],false) :=
  mkSlice (w := 1) n56_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s1 : SliceProp true n56_R n56_T (0x33333333,5,[0,2,3,4],false) :=
  mkSlice (w := 0) n56_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s2 : SliceProp true n56_R n56_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n56_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s3 : SliceProp true n56_R n56_T (0xf0f0f0f,6,[0,1,3,4],false) :=
  mkSlice (w := 0) n56_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s4 : SliceProp true n56_R n56_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n56_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s5 : SliceProp true n56_R n56_T (0xffff,4,[0,3,1,2],false) :=
  mkSlice (w := 0) n56_B n55_B n55_L (by decide +kernel)
def n56_Z : List SliceD := [(0x22222222,4,[2,3,4],false),(0x33333333,5,[0,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,6,[0,1,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xffff,4,[0,3,1,2],false)]
theorem n56_Z_ok : ∀ s ∈ n56_Z, SliceProp true n56_R n56_T s := by
  simp only [n56_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n56_s0
  · exact n56_s1
  · exact n56_s2
  · exact n56_s3
  · exact n56_s4
  · exact n56_s5
def n56_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(5,[]),(2,[]),(0,[]),(4,[]),(3,[]),(3,[(1,2,3)]),(3,[(2,2,3)])]
def n56_t : Tabs := (n56_C.map (mkCut true n56_Z),[],[],[5,7,9,10,11,13,14,15,17,19,21,23],[0,1,2,3,4,6,8,12,16,18,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_tp : TabsP true n56_R n56_T n56_t :=
  mkTabsP (cutsGood n56_Z_ok (by decide +kernel)) (by decide +kernel)
def n56_PM : List Nat := [32,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000]
def n56_QM : List Nat := [1,2,4,8,16,64,0x100,0x1000,0x10000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n56_C16 := toC16 n56_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_cfg : DagCfg true n56_R n56_T n56_E n56_t 8 8 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n56_PM n56_QM n56_C16 [] := mkDagCfg n56_B n56_tp (by decide +kernel)
def n56_h : List Nat := [0,3,1,5,4,2,6,7]
def n56_d6 := [[CM,DE,EQ,FR,GF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l6 : LevelN true n56_T 6 n56_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x3f136d865b652020500000002d96db6e46c0080]) n56_cfg (LevelN_nil true n56_T 5) rfl rfl (by decide +kernel)
def n56_x6 := toC16 n56_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len6 : 1 = n56_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_L : LowN true n56_R n56_T 7 :=
  lowSearch n56_B n56_l6 (by decide +kernel)
def n57_T : Nat := 0xbb80bb80bb80bb8
def n57_R : List Nat := [0,1,2,3]
def n57_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_B : baseOK n57_T n57_R n57_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s0 : SliceProp true n57_R n57_T (0x5555,4,[2,3,1],false) :=
  mkSlice (w := 0) n57_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s1 : SliceProp true n57_R n57_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n57_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s2 : SliceProp true n57_R n57_T (0xf0f,3,[0,3,1],false) :=
  mkSlice (w := 0) n57_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s3 : SliceProp true n57_R n57_T (0xff,3,[0,2,1],false) :=
  mkSlice (w := 0) n57_B n13_B n13_L (by decide +kernel)
def n57_Z : List SliceD := [(0x5555,4,[2,3,1],false),(0xaaaa,4,[1,2,3],false),(0xf0f,3,[0,3,1],false),(0xff,3,[0,2,1],false)]
theorem n57_Z_ok : ∀ s ∈ n57_Z, SliceProp true n57_R n57_T s := by
  simp only [n57_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n57_s0
  · exact n57_s1
  · exact n57_s2
  · exact n57_s3
def n57_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(1,0,1)]),(1,[(2,0,1),(1,2,3)]),(1,[(2,0,2)])]
def n57_t : Tabs := (n57_C.map (mkCut true n57_Z),[],[[],[2]],[3,4,5,7,8,9,11],[0,1,2,6,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_tp : TabsP true n57_R n57_T n57_t :=
  mkTabsP (cutsGood n57_Z_ok (by decide +kernel)) (by decide +kernel)
def n57_PM : List Nat := [8,16,32,0x80,0x100,0x200,0x800]
def n57_QM : List Nat := [1,2,4,64,0x400,0x1000,0x2000,0x4000,0x8000]
def n57_C16 := toC16 n57_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_cfg : DagCfg true n57_R n57_T n57_E n57_t 7 7 511 7 9 512 0x40201008040201 0x7fffffffffffffff n57_PM n57_QM n57_C16 [] := mkDagCfg n57_B n57_tp (by decide +kernel)
def n57_h : List Nat := [0,2,3,1,5,4,6]
def n57_d3 := [[CM,DE,EQ,FT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l3 : LevelN true n57_T 3 n57_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [5]) n57_cfg (LevelN_nil true n57_T 2) rfl rfl (by decide +kernel)
def n57_x3 := toC16 n57_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len3 : 1 = n57_d3.length := by decide +kernel
def n57_d4 := [[CM,DE,EQ,FK,FR],[X,CM,DE,EQ,FR],[CM,DE,EQ,FR,GC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l4 : LevelN true n57_T 4 n57_d4 :=
  levelStep_fast (nl := 1) (nx := n57_x3) (hintWords 16 128 [0x2628104]) n57_cfg n57_l3 n57_len3 rfl (by decide +kernel)
def n57_x4 := toC16 n57_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len4 : 3 = n57_d4.length := by decide +kernel
def n57_d5 := [[CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l5 : LevelN true n57_T 5 n57_d5 :=
  levelStep_fast (nl := 3) (nx := n57_x4) (hintWords 16 128 [0x329238a32b7230032002100000]) n57_cfg n57_l4 n57_len4 rfl (by decide +kernel)
def n57_x5 := toC16 n57_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len5 : 1 = n57_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_L : LowN true n57_R n57_T 6 :=
  lowSearch n57_B n57_l5 (by decide +kernel)
def n58_T : Nat := 0xff80ff80ff80ff8
def n58_R : List Nat := [0,1,2,3]
def n58_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_B : baseOK n58_T n58_R n58_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s0 : SliceProp true n58_R n58_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n58_B n10_B n10_L (by decide +kernel)
def n58_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n58_Z_ok : ∀ s ∈ n58_Z, SliceProp true n58_R n58_T s := by
  simp only [n58_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n58_s0
def n58_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n58_t : Tabs := (n58_C.map (mkCut true n58_Z),[],[],[3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_tp : TabsP true n58_R n58_T n58_t :=
  mkTabsP (cutsGood n58_Z_ok (by decide +kernel)) (by decide +kernel)
def n58_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x400,0x800]
def n58_QM : List Nat := [1,2,4,0x1000,0x2000,0x4000,0x8000]
def n58_C16 := toC16 n58_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_cfg : DagCfg true n58_R n58_T n58_E n58_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n58_PM n58_QM n58_C16 [] := mkDagCfg n58_B n58_tp (by decide +kernel)
def n58_h : List Nat := [0,1,2,3,4]
def n58_d4 := [[CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l4 : LevelN true n58_T 4 n58_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x4688000000]) n58_cfg (LevelN_nil true n58_T 3) rfl rfl (by decide +kernel)
def n58_x4 := toC16 n58_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_len4 : 1 = n58_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_L : LowN true n58_R n58_T 5 :=
  lowSearch n58_B n58_l4 (by decide +kernel)
def n59_T : Nat := 0xeea0eea0eea0eea
def n59_R : List Nat := [0,1,2,3]
def n59_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_B : baseOK n59_T n59_R n59_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s0 : SliceProp true n59_R n59_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n59_B n10_B n10_L (by decide +kernel)
def n59_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n59_Z_ok : ∀ s ∈ n59_Z, SliceProp true n59_R n59_T s := by
  simp only [n59_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n59_s0
def n59_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n59_t : Tabs := (n59_C.map (mkCut true n59_Z),[],[],[1,3,5,6,7,9,10,11],[0,2,4,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_tp : TabsP true n59_R n59_T n59_t :=
  mkTabsP (cutsGood n59_Z_ok (by decide +kernel)) (by decide +kernel)
def n59_PM : List Nat := [2,8,32,64,0x80,0x200,0x400,0x800]
def n59_QM : List Nat := [1,4,16,0x100,0x1000,0x2000,0x4000,0x8000]
def n59_C16 := toC16 n59_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_cfg : DagCfg true n59_R n59_T n59_E n59_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n59_PM n59_QM n59_C16 [] := mkDagCfg n59_B n59_tp (by decide +kernel)
def n59_h : List Nat := [0]
def n59_d4 := [[CM,DE,EQ,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l4 : LevelN true n59_T 4 n59_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n59_cfg (LevelN_nil true n59_T 3) rfl rfl (by decide +kernel)
def n59_x4 := toC16 n59_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len4 : 1 = n59_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_L : LowN true n59_R n59_T 5 :=
  lowSearch n59_B n59_l4 (by decide +kernel)
def n60_T : Nat := 0xefefa000efefa0
def n60_R : List Nat := [0,1,2,3,4]
def n60_E : List (Nat × Nat × Nat) := [(0,4,5),(1,12,14),(2,1,5),(3,0,8),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_B : baseOK n60_T n60_R n60_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s0 : SliceProp true n60_R n60_T (0x22222222,4,[2,3,4],false) :=
  mkSlice (w := 1) n60_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s1 : SliceProp true n60_R n60_T (0x33333333,6,[0,2,3,4],false) :=
  mkSlice (w := 0) n60_B n57_B n57_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s2 : SliceProp true n60_R n60_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n60_B n58_B n58_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s3 : SliceProp true n60_R n60_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n60_B n59_B n59_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s4 : SliceProp true n60_R n60_T (0xff00ff,4,[4,0,2,1],false) :=
  mkSlice (w := 0) n60_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s5 : SliceProp true n60_R n60_T (0xffff,4,[3,0,2,1],false) :=
  mkSlice (w := 0) n60_B n25_B n25_L (by decide +kernel)
def n60_Z : List SliceD := [(0x22222222,4,[2,3,4],false),(0x33333333,6,[0,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff,4,[4,0,2,1],false),(0xffff,4,[3,0,2,1],false)]
theorem n60_Z_ok : ∀ s ∈ n60_Z, SliceProp true n60_R n60_T s := by
  simp only [n60_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n60_s0
  · exact n60_s1
  · exact n60_s2
  · exact n60_s3
  · exact n60_s4
  · exact n60_s5
def n60_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(0,[]),(4,[]),(5,[]),(1,[(1,2,3)])]
def n60_t : Tabs := (n60_C.map (mkCut true n60_Z),[],[],[5,7,8,9,10,11,13,14,15,16,17,18,19,21,22,23],[0,1,2,3,4,6,12,20,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_tp : TabsP true n60_R n60_T n60_t :=
  mkTabsP (cutsGood n60_Z_ok (by decide +kernel)) (by decide +kernel)
def n60_PM : List Nat := [32,0x80,0x100,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000]
def n60_QM : List Nat := [1,2,4,8,16,64,0x1000,0x100000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n60_C16 := toC16 n60_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_cfg : DagCfg true n60_R n60_T n60_E n60_t 6 6 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n60_PM n60_QM n60_C16 [] := mkDagCfg n60_B n60_tp (by decide +kernel)
def n60_h : List Nat := [0,1,3,4,2,5]
def n60_d6 := [[CM,DE,EQ,FR,GF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l6 : LevelN true n60_T 6 n60_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23ae01180e13192c0000894693000011249]) n60_cfg (LevelN_nil true n60_T 5) rfl rfl (by decide +kernel)
def n60_x6 := toC16 n60_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len6 : 1 = n60_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_L : LowN true n60_R n60_T 7 :=
  lowSearch n60_B n60_l6 (by decide +kernel)
def n61_T : Nat := 0xeee0fef4aea5af0
def n61_R : List Nat := [0,1,2,3,4,5]
def n61_E : List (Nat × Nat × Nat) := [(0,8,9),(1,20,22),(2,0,4),(3,1,9),(4,1,17),(5,0,32)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_B : baseOK n61_T n61_R n61_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s0 : SliceProp true n61_R n61_T (0x5555555555555555,7,[1,4,3,2,5],false) :=
  mkSlice (w := 0) n61_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s1 : SliceProp true n61_R n61_T (0x2222222222222222,5,[4,5,2,3],false) :=
  mkSlice (w := 1) n61_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s2 : SliceProp true n61_R n61_T (0xf0f0f0f0f0f0f0f0,6,[3,5,0,4,1],true) :=
  mkSlice (w := 4) n61_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s3 : SliceProp true n61_R n61_T (0xffff0000ffff,8,[1,0,5,3,2],false) :=
  mkSlice (w := 0) n61_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s4 : SliceProp true n61_R n61_T (0xffffffff,8,[1,4,0,2,3],false) :=
  mkSlice (w := 0) n61_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s5 : SliceProp true n61_R n61_T (0xffffffff00000000,5,[2,3,4,0,1],true) :=
  mkSlice (w := 32) n61_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s6 : SliceProp true n61_R n61_T (0x11001100110011,4,[2,5,4],false) :=
  mkSlice (w := 0) n61_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s7 : SliceProp true n61_R n61_T (0x444400004444,4,[2,5,3],false) :=
  mkSlice (w := 2) n61_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s8 : SliceProp true n61_R n61_T (0x8888888888888888,5,[4,5,2,3],false) :=
  mkSlice (w := 3) n61_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s9 : SliceProp true n61_R n61_T (0xa5a5a5a5a5a5a5a5,5,[5,1,4,0,3],false) :=
  mkEqSlice (src := 0) (dst := 2) n61_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s10 : SliceProp true n61_R n61_T (0x5050505050505050,4,[5,3,4,1],true) :=
  mkSlice (w := 4) n61_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s11 : SliceProp true n61_R n61_T (0x55005500550055,5,[1,2,5,4],false) :=
  mkSlice (w := 0) n61_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s12 : SliceProp true n61_R n61_T (0x5500550055005500,5,[1,4,2,5],false) :=
  mkSlice (w := 8) n61_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s13 : SliceProp true n61_R n61_T (0x222200002222,4,[5,2,3],false) :=
  mkSlice (w := 1) n61_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s14 : SliceProp true n61_R n61_T (0x5555000055550000,5,[1,2,5,3],false) :=
  mkSlice (w := 16) n61_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s15 : SliceProp true n61_R n61_T (0x22222222,4,[4,2,3],false) :=
  mkSlice (w := 1) n61_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s16 : SliceProp true n61_R n61_T (0x5555555500000000,4,[2,3,4,1],true) :=
  mkSlice (w := 32) n61_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s17 : SliceProp true n61_R n61_T (0x303030303030303,4,[0,5,3,4],false) :=
  mkSlice (w := 0) n61_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s18 : SliceProp true n61_R n61_T (0x3030303030303030,4,[3,4,5,0],true) :=
  mkSlice (w := 4) n61_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s19 : SliceProp true n61_R n61_T (0x33003300330033,6,[0,2,5,4],false) :=
  mkSlice (w := 0) n61_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s20 : SliceProp true n61_R n61_T (0x3300330033003300,6,[0,5,4,2],false) :=
  mkSlice (w := 8) n61_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s21 : SliceProp true n61_R n61_T (0xcc000000cc00,4,[0,5,2],false) :=
  mkSlice (w := 10) n61_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s22 : SliceProp true n61_R n61_T (0x333300003333,7,[0,5,3,2],false) :=
  mkSlice (w := 0) n61_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s23 : SliceProp true n61_R n61_T (0xcccc0000cccc,6,[5,0,2,3],false) :=
  mkSlice (w := 2) n61_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s24 : SliceProp true n61_R n61_T (0xcccc0000cccc0000,5,[0,5,2,3],false) :=
  mkSlice (w := 18) n61_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s25 : SliceProp true n61_R n61_T (0x33333333,7,[0,4,2,3],false) :=
  mkSlice (w := 0) n61_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s26 : SliceProp true n61_R n61_T (0xcccccccc,6,[4,2,0,3],false) :=
  mkSlice (w := 2) n61_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s27 : SliceProp true n61_R n61_T (0x3333333300000000,4,[2,3,4,0],true) :=
  mkSlice (w := 32) n61_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s28 : SliceProp true n61_R n61_T (0xf00ff00ff00ff00f,8,[1,4,0,5,2],false) :=
  mkEqSlice (src := 2) (dst := 3) n61_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s29 : SliceProp true n61_R n61_T (0xf000f000f000f,4,[5,0,4,1],false) :=
  mkSlice (w := 0) n61_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s30 : SliceProp true n61_R n61_T (0xf0f00f0ff0f00f0f,8,[1,0,5,3,2],false) :=
  mkEqSlice (src := 2) (dst := 4) n61_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s31 : SliceProp true n61_R n61_T (0xf0f00000f0f0,4,[3,5,0,1],true) :=
  mkSlice (w := 4) n61_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s32 : SliceProp true n61_R n61_T (0xf0f00000f0f00000,4,[1,0,5,3],false) :=
  mkSlice (w := 20) n61_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s33 : SliceProp true n61_R n61_T (0xf0f0f0f00f0f0f0f,7,[0,1,4,2,3],false) :=
  mkEqSlice (src := 2) (dst := 5) n61_B n56_B n56_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s34 : SliceProp true n61_R n61_T (0xf0f0f0f0,4,[3,0,4,1],true) :=
  mkSlice (w := 4) n61_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s35 : SliceProp true n61_R n61_T (0xff000000ff,5,[2,5,0,1],false) :=
  mkSlice (w := 0) n61_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s36 : SliceProp true n61_R n61_T (0x330000003300,4,[0,5,2],false) :=
  mkSlice (w := 8) n61_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s37 : SliceProp true n61_R n61_T (0xff000000ff000000,6,[1,0,5,2],false) :=
  mkSlice (w := 24) n61_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s38 : SliceProp true n61_R n61_T (0xff00ff0000ff00ff,7,[0,1,4,2,3],false) :=
  mkEqSlice (src := 3) (dst := 5) n61_B n60_B n60_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s39 : SliceProp true n61_R n61_T (0xff00ff,4,[2,0,4,1],false) :=
  mkSlice (w := 0) n61_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s40 : SliceProp true n61_R n61_T (0xff00ff00,5,[1,4,0,2],false) :=
  mkSlice (w := 8) n61_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s41 : SliceProp true n61_R n61_T (0x3333,4,[2,0,3],false) :=
  mkSlice (w := 0) n61_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s42 : SliceProp true n61_R n61_T (0xffff0000,5,[1,0,2,3],false) :=
  mkSlice (w := 16) n61_B n36_B n36_L (by decide +kernel)
def n61_Z : List SliceD := [(0x5555555555555555,7,[1,4,3,2,5],false),(0x2222222222222222,5,[4,5,2,3],false),(0xf0f0f0f0f0f0f0f0,6,[3,5,0,4,1],true),(0xffff0000ffff,8,[1,0,5,3,2],false),(0xffffffff,8,[1,4,0,2,3],false),(0xffffffff00000000,5,[2,3,4,0,1],true),(0x11001100110011,4,[2,5,4],false),(0x444400004444,4,[2,5,3],false),(0x8888888888888888,5,[4,5,2,3],false),(0xa5a5a5a5a5a5a5a5,5,[5,1,4,0,3],false),(0x5050505050505050,4,[5,3,4,1],true),(0x55005500550055,5,[1,2,5,4],false),(0x5500550055005500,5,[1,4,2,5],false),(0x222200002222,4,[5,2,3],false),(0x5555000055550000,5,[1,2,5,3],false),(0x22222222,4,[4,2,3],false),(0x5555555500000000,4,[2,3,4,1],true),(0x303030303030303,4,[0,5,3,4],false),(0x3030303030303030,4,[3,4,5,0],true),(0x33003300330033,6,[0,2,5,4],false),(0x3300330033003300,6,[0,5,4,2],false),(0xcc000000cc00,4,[0,5,2],false),(0x333300003333,7,[0,5,3,2],false),(0xcccc0000cccc,6,[5,0,2,3],false),(0xcccc0000cccc0000,5,[0,5,2,3],false),(0x33333333,7,[0,4,2,3],false),(0xcccccccc,6,[4,2,0,3],false),(0x3333333300000000,4,[2,3,4,0],true),(0xf00ff00ff00ff00f,8,[1,4,0,5,2],false),(0xf000f000f000f,4,[5,0,4,1],false),(0xf0f00f0ff0f00f0f,8,[1,0,5,3,2],false),(0xf0f00000f0f0,4,[3,5,0,1],true),(0xf0f00000f0f00000,4,[1,0,5,3],false),(0xf0f0f0f00f0f0f0f,7,[0,1,4,2,3],false),(0xf0f0f0f0,4,[3,0,4,1],true),(0xff000000ff,5,[2,5,0,1],false),(0x330000003300,4,[0,5,2],false),(0xff000000ff000000,6,[1,0,5,2],false),(0xff00ff0000ff00ff,7,[0,1,4,2,3],false),(0xff00ff,4,[2,0,4,1],false),(0xff00ff00,5,[1,4,0,2],false),(0x3333,4,[2,0,3],false),(0xffff0000,5,[1,0,2,3],false)]
theorem n61_Z_ok : ∀ s ∈ n61_Z, SliceProp true n61_R n61_T s := by
  simp only [n61_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n61_s0
  · exact n61_s1
  · exact n61_s2
  · exact n61_s3
  · exact n61_s4
  · exact n61_s5
  · exact n61_s6
  · exact n61_s7
  · exact n61_s8
  · exact n61_s9
  · exact n61_s10
  · exact n61_s11
  · exact n61_s12
  · exact n61_s13
  · exact n61_s14
  · exact n61_s15
  · exact n61_s16
  · exact n61_s17
  · exact n61_s18
  · exact n61_s19
  · exact n61_s20
  · exact n61_s21
  · exact n61_s22
  · exact n61_s23
  · exact n61_s24
  · exact n61_s25
  · exact n61_s26
  · exact n61_s27
  · exact n61_s28
  · exact n61_s29
  · exact n61_s30
  · exact n61_s31
  · exact n61_s32
  · exact n61_s33
  · exact n61_s34
  · exact n61_s35
  · exact n61_s36
  · exact n61_s37
  · exact n61_s38
  · exact n61_s39
  · exact n61_s40
  · exact n61_s41
  · exact n61_s42
def n61_C : List (Nat × List (Nat × Nat × Nat)) := [(10,[]),(11,[]),(18,[]),(32,[]),(5,[]),(16,[]),(14,[]),(27,[]),(34,[]),(24,[]),(23,[]),(7,[]),(20,[]),(1,[]),(42,[]),(37,[]),(35,[]),(2,[]),(33,[]),(4,[(1,0,2)]),(0,[]),(37,[(1,0,1)]),(15,[]),(25,[]),(31,[]),(37,[(1,1,3)]),(19,[]),(29,[]),(17,[]),(37,[(3,1,3)]),(4,[]),(26,[]),(6,[]),(21,[]),(40,[]),(12,[]),(7,[(0,0,2)]),(35,[(1,2,3)]),(14,[(0,1,3)]),(7,[(2,0,2)]),(14,[(2,1,3)]),(37,[(2,0,1)]),(40,[(1,0,2)]),(42,[(1,0,1)]),(23,[(1,0,1)]),(13,[]),(1,[(1,1,2)]),(23,[(1,0,1),(1,0,2)]),(5,[(1,3,4)]),(13,[(1,0,1)]),(1,[(2,1,2)]),(37,[(1,0,1),(1,1,2)]),(0,[(0,3,4)]),(7,[(0,1,2)]),(14,[(0,2,3)]),(7,[(2,1,2)]),(14,[(2,2,3)]),(24,[(1,0,1)]),(28,[(1,0,2),(1,2,3)]),(4,[(1,0,2),(0,3,4)]),(37,[(1,1,2),(1,0,1)]),(21,[(1,0,1)]),(23,[(1,0,2),(1,0,1)]),(23,[(1,0,1),(2,0,2)]),(1,[(1,0,2)]),(23,[(1,0,1),(1,0,3)]),(1,[(1,1,3)]),(23,[(1,0,3),(1,0,1)]),(1,[(2,1,2),(1,3,4)]),(23,[(1,0,1),(0,3,4)]),(23,[(1,0,1),(3,3,4)]),(13,[(2,0,1)]),(26,[(1,0,1)]),(26,[(1,0,3)]),(14,[(0,0,3)]),(15,[(1,0,2)]),(26,[(3,1,3)]),(23,[(3,2,3)]),(26,[(0,1,3)]),(23,[(0,2,3)]),(23,[(2,2,3)]),(24,[(0,2,3)]),(23,[(1,2,3)]),(14,[(2,0,3)]),(28,[(1,0,2)]),(4,[(1,0,2),(3,3,4)]),(23,[(2,2,3),(1,1,4)]),(23,[(2,2,3),(1,0,4)]),(0,[(3,2,3)]),(4,[(3,3,4),(1,0,2)]),(23,[(0,0,2)]),(23,[(3,0,2)]),(23,[(1,0,2)]),(23,[(2,0,2)]),(4,[(2,0,2)]),(4,[(1,0,2),(0,3,5)]),(33,[(1,0,1)]),(23,[(1,0,3)]),(23,[(3,0,3)]),(41,[]),(20,[(1,0,3)]),(3,[(2,0,1)]),(22,[]),(8,[]),(4,[(0,2,3),(1,0,5)]),(3,[]),(4,[(0,2,3)]),(37,[(0,1,3),(1,2,4)]),(9,[]),(37,[(1,2,3)]),(19,[(1,1,2)]),(3,[(1,2,4)]),(37,[(0,1,3)]),(3,[(3,2,4)]),(39,[]),(37,[(3,2,3)]),(37,[(2,1,3)]),(4,[(2,2,3)]),(1,[(1,0,1)]),(8,[(1,0,3)]),(37,[(0,2,3)]),(8,[(1,0,1)]),(4,[(2,2,3),(1,0,5)]),(37,[(2,2,3)]),(8,[(1,0,2)]),(4,[(0,2,4),(1,0,5)]),(1,[(1,0,3)]),(37,[(1,1,2)]),(42,[(0,1,3)]),(20,[(1,0,1)]),(4,[(0,2,4)]),(38,[]),(37,[(1,2,3),(0,0,4)]),(37,[(1,2,3),(3,0,4)]),(42,[(2,1,3)]),(4,[(2,2,4)]),(37,[(2,1,2)]),(4,[(0,3,4),(2,2,5)]),(28,[(1,2,3)]),(4,[(0,3,4)]),(0,[(3,2,3),(2,4,5)]),(37,[(3,1,2)]),(8,[(1,1,2)]),(8,[(2,1,2)]),(25,[(0,0,2)]),(15,[(1,0,1)]),(15,[(2,0,1)]),(0,[(3,2,4)]),(13,[(1,0,2)]),(4,[(0,2,3),(1,1,5)]),(1,[(2,0,2)]),(4,[(0,2,3),(2,1,5)]),(25,[(2,0,2)]),(8,[(1,1,3)]),(8,[(1,0,1),(3,2,4)]),(4,[(1,0,3)]),(4,[(3,0,3)]),(4,[(3,0,4)]),(28,[]),(42,[(0,2,3)]),(4,[(3,3,4)]),(20,[(3,1,3)]),(20,[(1,1,3)]),(19,[(2,1,2)]),(25,[(1,1,2)]),(42,[(2,0,1)]),(25,[(3,1,2)]),(30,[]),(36,[]),(4,[(3,0,1)])]
def n61_t : Tabs := (n61_C.map (mkCut true n61_Z),[],[[]],[4,5,6,7,9,11,12,14,17,19,21,22,23,25,27,30,32,33,34,35,37,38,39,40,41,42,43,49,50,51,53,54,55,57,58,59],[0,1,2,3,8,10,13,15,16,18,20,24,26,28,29,31,36,44,45,46,47,48,52,56,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_tp : TabsP true n61_R n61_T n61_t :=
  mkTabsP (cutsGood n61_Z_ok (by decide +kernel)) (by decide +kernel)
def n61_PM : List Nat := [16,32,64,0x80,0x200,0x800,0x1000,0x4000,0x20000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x40000000,0x100000000,0x200000000,0x400000000,0x800000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x200000000000000,0x400000000000000,0x800000000000000]
def n61_QM : List Nat := [1,2,4,8,0x100,0x400,0x2000,0x8000,0x10000,0x40000,0x100000,0x1000000,0x4000000,0x10000000,0x20000000,0x80000000,0x1000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x10000000000000,0x100000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n61_C16 := toC16 n61_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_cfg : DagCfg true n61_R n61_T n61_E n61_t 170 170 268435455 36 28 268435456 0x100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n61_PM n61_QM n61_C16 [] := mkDagCfg n61_B n61_tp (by decide +kernel)
def n61_h : List Nat := [1,0,6,4,5,15,13,9,3,27,11,8,16,14,10,2,22,7,48,32,21,20,28,0x7f,45,12,17,34,51,0x67,26]
def n61_d4 := [[AA,AR,DZ,GF,HK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l4 : LevelN true n61_T 4 n61_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n61_cfg (LevelN_nil true n61_T 3) rfl rfl (by decide +kernel)
def n61_x4 := toC16 n61_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len4 : 1 = n61_d4.length := by decide +kernel
def n61_d5 := [[CM,DZ,EN,FR,GR,HT],[AV,DZ,EQ,GF,HL,HW],[DZ,EQ,FP,FU,GF,GU],[DX,EQ,FR,GP,HL,HT],[AW,DX,EQ,FR,HL,HT],[DZ,EQ,FR,GR,HL,HT],[DZ,EN,FR,GR,HL,HT],[DV,EQ,FR,GF,HL,HT],[AF,DZ,EQ,FR,GF,HL],[AD,DZ,EQ,FP,GF,HT],[AF,DZ,EQ,FP,GF,HL],[AU,DZ,EQ,FR,GF,HL],[AA,AR,DZ,FR,GF,GU],[AR,DZ,FP,GB,GF,GU],[AA,AR,DZ,FP,GF,GU],[AR,DZ,EQ,FP,GF,HK],[AS,DZ,EQ,FP,GF,HL],[AA,DZ,EQ,GF,HL,HW],[DZ,EQ,EZ,FP,GF,GU],[AA,DZ,EQ,GF,HK,HL],[AQ,DZ,EQ,FP,GF,HL],[BG,CM,EN,FR,GR,HT],[AN,BG,CM,EN,FR,HT],[AD,CM,DE,EN,GR,HT],[BE,CM,EN,FR,GR,HT],[AA,AR,CM,DE,GF,HK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l5 : LevelN true n61_T 5 n61_d5 :=
  levelStep_fast (nl := 1) (nx := n61_x4) (hintWords 256 64 [0xaa9133aa33334444aa33aa0033393301]) n61_cfg n61_l4 n61_len4 rfl (by decide +kernel)
def n61_x5 := toC16 n61_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len5 : 26 = n61_d5.length := by decide +kernel
def n61_d6_0 := [[CM,DZ,EN,FR,GF,HT],[CM,DZ,EN,EQ,FR,GR,GU],[DZ,EQ,FR,GF,HL,HM],[AV,DZ,EQ,FR,GF,GU,HL],[DZ,EA,EQ,GC,GF,GU,HL],[DZ,EA,EQ,FR,GF,HL,HT],[DZ,EA,EQ,GF,GT,GU,HL],[DZ,EA,EQ,GF,HL,HW],[AD,DZ,EA,EQ,GF,GU,HL],[DZ,EQ,FP,GC,GF,GU,HL],[DZ,EQ,FR,GA,GF,GU,HL],[DZ,EQ,FR,GF,GZ,HL],[DZ,EQ,FR,FU,GF,GU,HL],[DZ,EQ,FR,FU,GF,GU],[Z,DZ,EQ,FR,GF,HL,HT],[Z,DZ,EQ,FP,GF,GU,HL],[DZ,EQ,FR,GF,HB,HL],[DZ,EQ,EY,FR,GF,GU,HL],[AD,AL,DZ,EQ,GF,GU,HL],[DW,EQ,FR,GF,GU,HL],[DZ,EQ,FR,GF,GW,HL],[R,DZ,EQ,FR,GF,HL,HT],[DX,EQ,FR,GF,HL,HT],[DZ,EN,EQ,FR,GF,HL,HT],[DZ,EN,FR,GF,HL,HT],[AR,DZ,FR,GF,HL,HT],[DZ,EQ,FR,GF,GT,HL,HT],[S,DZ,EQ,FR,GF,HL,HT],[DZ,EQ,FP,FR,GF,HL,HT],[DZ,EQ,FP,GF,HL,HT],[AD,DZ,EQ,FR,GF,HL,HT],[AD,DZ,EQ,GF,HL,HT],[DZ,EQ,FQ,FR,GF,HL,HT],[AE,DZ,EQ,FR,GF,HL,HT],[T,DZ,EQ,FR,GF,HL,HT],[DZ,EN,EQ,FR,GR,GU,HL],[DZ,EQ,FR,GR,GU,HL],[DZ,EN,EQ,FR,GF,HI,HL],[AR,DZ,EN,EQ,FR,GF,GU],[DZ,EN,EQ,FR,GF,HL,HW],[AR,DZ,EQ,FR,GF,HL,HW],[AR,DZ,EQ,FP,FR,GF,GU],[AR,DZ,EQ,FP,GF,GU],[DZ,EJ,EQ,FR,GF,GU,HL],[AP,DZ,EQ,FR,GF,GU,HL],[DV,EQ,FR,GF,GU,HL],[AS,DZ,EQ,FR,GF,HL],[DZ,EQ,FP,GF,HL,HW],[DZ,EQ,FR,GB,GF,GU,HL],[AA,DZ,EQ,FR,GF,GU,HL],[AD,DZ,EQ,FP,GF,GU],[DZ,EQ,FP,GB,GF,GU,HL],[AA,DZ,EQ,FP,GF,GU,HL],[DZ,EQ,FP,GF,HK,HL],[DZ,EQ,EZ,FR,GF,GU,HL],[DZ,EB,EQ,FR,GF,GU,HL],[AD,DZ,EQ,EZ,GF,GU,HL],[AD,DZ,EB,EQ,GF,GU,HL],[AT,DZ,EQ,FR,GF,HL],[CM,DZ,EC,EQ,EX,GF,GU],[M,CM,DZ,EA,EQ,GF,GU],[D,CM,DW,EQ,FR,GF,GU],[R,CM,DX,EQ,FR,GF,GU],[CM,DX,EQ,FR,GP,GU,HT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l6_0 : LevelN true n61_T 6 n61_d6_0 :=
  levelStep_fast (nl := 26) (nx := n61_x5) (hintZip n61_h 507 (hintWords 32 102 [0x3fce739cfff96ffff2ff3fc94a4294a5c90652fffe19725ce4bf20841ff843c07c1c07e7307fe1f87e0fc8129485204a520ca53983e2ffc3fffc21ffe520fe21,0x24194a5297e41ffe5297fff0cbfffca529483294bffffe529485294bf20cbe297fff08442e4ffc087fff8bf20481294852948120cbe094e60e7e50907fce4a5c,0x10ca410a8421085cfff9fffffff885ffffe254bf2fcb9297e52fca5294bf2e4bffff25f90252fcbf297e5f94a5297fffe4bff973f2ffc521725294a52ffe52,0x39f9483294a5f9481207e5f04bff073fc0843fffc211043ce06529840010b8000040fff80fffe0fc95f96310fca5ff98d297ffcfca463403fe70320839f97f9c,0x1fe0e7c41f8bfff84220879c0ca5f0fe5c97ffc04a5f9025294bff97240903f2fcbe097e5ff83fffca12e4b92ff38097240ffcc630240903ff94b9f37fff]) (hintWords 256 64 [0x2eb3b23db12f2e2e3231b02e2e2e322faf2faead3f2b3e3939392b3939392a3aac3b2aac3a2a3c3d2bac2a3c3d2a2626ab3c25262a3aabaa252b3231aa2e2e2e,0xb8acb72ab32525bc3cbbb62b36babb4242ba3c3d342bb13939392b2bb9b8b72525acb6b541402b2baf393939393939b02b393d38322eb32e2eb336b4b3322e2e,0xad4739393947392a2abcbc2536b9bebd424242bd])) n61_cfg n61_l5 n61_len5 rfl (by decide +kernel)
def n61_d6_1 := [[AW,CM,DX,EQ,FR,GU,HT],[AE,CM,DX,EQ,FR,GF,GU],[T,CM,DX,EQ,FR,GF,GU],[CM,DV,EQ,FR,GF,GU,HT],[D,CM,DV,EQ,FR,GF,GU],[CM,DE,EM,FR,GF,HU],[BG,CM,EQ,FR,FX,GF,GU],[BG,CM,CS,EQ,FR,GF,GU],[AV,CM,DE,EQ,GF,HL,HW],[AD,AV,CM,DE,EQ,GF,GU],[AV,CM,DE,EQ,GC,GF,GU],[AV,CM,DE,EQ,GF,GT,GU],[CM,DE,EQ,FP,FU,GF,GU],[AD,CM,DE,EQ,EY,GF,GU],[AE,BT,DE,EQ,FR,GF,HL],[BG,CM,EN,FR,GF,HT],[CM,DE,EQ,FR,GR,HL,HT],[AD,CM,DE,EN,EQ,GF,HT],[CM,DE,EN,FR,GR,HL,HT],[CM,DE,EN,FP,GF,HT],[AD,CM,DE,EN,FR,GF,HT],[AD,CM,DE,EN,GF,HT],[CM,DE,EN,FR,GF,GR,HT],[CM,DE,EN,FR,GR,HT],[AN,CM,DE,EN,FR,HT],[CM,DE,EN,FR,GF,GT,HT],[AE,CM,DE,EN,FR,GF,HT],[T,CM,DE,EN,FR,GF,HT],[AF,CM,DE,EQ,FR,GF,HL],[AD,CM,DE,EQ,FP,GF,HT],[AF,CM,DE,EQ,FP,GF,HL],[AD,CM,DE,EN,EQ,GR,GU],[CM,DE,EQ,FP,GR,GU],[AD,CM,DE,EN,EQ,GF,HI],[AU,CM,DE,EQ,FR,GF,HL],[CM,DE,EN,EZ,FR,GF,GU],[AD,CM,DE,EN,EZ,GF,GU],[AD,CM,DE,EB,EN,GF,GU],[BE,CM,EN,EQ,FR,GR,GU],[AA,AR,CM,DE,FR,GF,GU],[AR,CM,DE,FP,GB,GF,GU],[AA,AR,CM,DE,FP,GF,GU],[AR,CM,DE,EQ,FP,GF,HK],[AR,CM,DE,EB,FR,GF,GU],[AD,AR,CM,DE,EZ,GF,GU],[AD,AR,CM,DE,EB,GF,GU],[CM,DE,EQ,ET,FR,GF,GU],[AS,CM,DE,EQ,FP,GF,HL],[AA,CM,DE,EQ,GF,HL,HW],[AD,CM,DE,EQ,GB,GF,GU],[AA,AD,CM,DE,EQ,GF,GU],[CM,DE,EQ,EZ,FP,GF,GU],[AA,CM,DE,EQ,GF,HK,HL],[AQ,CM,DE,EQ,FP,GF,HL],[CM,CZ,EA,EQ,FR,GF,GU],[CM,CZ,EQ,FQ,FR,GF,GU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l6_1 : LevelN true n61_T 6 n61_d6_1 :=
  levelStep_fast (nl := 26) (nx := n61_x5) (hintWords 256 64 [0x318e07043231c1040405051b04041b1b1b04040505c11bb032061b1baf048fc0bf040700003d7fac1b01ab0404041b1b1b1b1b0404000015010920b100160bae,0xc3b9017fc3b8b704b6c2060b0f04040f03b5000437388036801b363636363636c138371bb401b301b231921bc01c1c311b311b31911b311b1b1bbf1cc21c1caa,0xbe7fc31bbd7f1b7f0104bc86040401bb44ba4410370404]) n61_cfg n61_l5 n61_len5 rfl (by decide +kernel)
def n61_d6 : List (List Nat) := (n61_d6_0 ++ n61_d6_1)
theorem n61_l6 : LevelN true n61_T 6 n61_d6 := (LevelN_append n61_l6_0 n61_l6_1)
def n61_x6 := toC16 n61_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len6 : 120 = n61_d6.length := by decide +kernel
def n61_d7_0 := [[CM,DZ,EQ,FC,GF,GU],[AB,CM,DZ,EQ,GF,GU],[CM,DZ,EQ,FR,GF,HL,HT],[CM,DZ,EN,EQ,FR,GF,GU],[AR,CM,DZ,EQ,FR,GF,GU],[CM,DZ,EQ,FP,GF,GU],[AD,CM,DZ,EQ,GF,GU],[DZ,EA,EQ,FR,GF,GU,HL],[DZ,EQ,FR,GC,GF,GU,HL],[Z,DZ,EQ,FR,GF,GU,HL],[AL,DZ,EQ,FR,GF,GU,HL],[DZ,EQ,FR,GF,GS,GU,HL],[R,DZ,EQ,FR,GF,GU,HL],[DZ,EQ,FR,GF,HL,HT],[DZ,EN,EQ,FR,GF,GU,HL],[AR,DZ,EQ,FR,GF,GU,HL],[DZ,EQ,FR,GF,GT,GU,HL],[S,DZ,EQ,FR,GF,GU,HL],[DZ,EQ,FR,GF,HL,HW],[DZ,EQ,FP,FR,GF,GU,HL],[DZ,EQ,FP,GF,GU,HL],[AD,DZ,EQ,FR,GF,GU,HL],[AD,DZ,EQ,GF,GU,HL],[DZ,EQ,FR,GF,HL,HX],[CM,DZ,EQ,FR,GN,GU],[CM,DZ,EQ,FR,GO,GU],[Y,CM,DT,EQ,GF,GU],[CM,DT,DZ,EQ,GO,GU],[CM,DZ,EQ,EX,FR,GF,GU],[CM,DZ,EC,EQ,FR,GF,GU],[Y,CM,DZ,EQ,EX,GF,GU],[Y,CM,DZ,EC,EQ,GF,GU],[CM,DZ,EQ,FR,GF,GU,HM],[CM,DZ,EA,EQ,GC,GF,GU],[CM,DZ,EA,EQ,FR,GF,GU,HT],[D,CM,DZ,EA,EQ,FR,GF,GU],[CM,DZ,EA,EQ,GF,GT,GU],[CM,DZ,EA,EQ,GF,GU,HW],[D,CM,DZ,EQ,FR,GC,GF,GU],[M,CM,DZ,EQ,FR,GF,GU],[CR,DZ,EQ,FR,GF,GU],[CM,DZ,EQ,FR,GF,GU,GZ],[Z,CM,DZ,EQ,FR,GF,GU,HT],[D,Z,CM,DZ,EQ,FR,GF,GU],[K,Z,CM,DZ,EQ,GF,GU],[CM,DZ,EQ,FR,GF,GU,HB],[D,AL,CM,DZ,EQ,FR,GF,GU],[CM,DW,EQ,FR,GF,GU],[D,CM,DZ,EQ,FR,GF,GS,GU],[O,CM,DZ,EQ,FR,GF,GU],[CM,DZ,EQ,FR,GF,GU,GW],[R,CM,DZ,EQ,FR,GF,GU,HT],[D,R,CM,DZ,EQ,FR,GF,GU],[CM,DX,EQ,FR,GF,GU,HT],[CM,DX,EQ,FR,GF,GU],[D,CM,DZ,EQ,FR,GF,HT],[CM,DZ,EQ,FR,GF,GT,GU,HT],[S,CM,DZ,EQ,FR,GF,GU,HT],[CM,DZ,EQ,FQ,FR,GF,GU,HT],[AE,CM,DZ,EQ,FR,GF,GU,HT],[T,CM,DZ,EQ,FR,GF,GU,HT],[D,CM,DZ,EQ,FR,FS,GF,GU],[D,CM,DZ,EQ,FO,FR,GF,GU],[D,CM,DZ,EQ,FR,GF,GG,GU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l7_0 : LevelN true n61_T 7 n61_d7_0 :=
  levelStep_fast (nl := 120) (nx := n61_x6) (hintZip n61_h 2503 (hintWords 32 102 [0x26307e1f8421084dffd294a7ffff8021a1a9ffd2940d2940fffff80000000000601807e1f840107cdf37ffff80c00001f084c0004c008020080200842109800,0x3e0a5004218c731cd031be637fe1318c1b5821004820f024204210fc8108661fffe10483208481f87e1f87e108421887ffffc300fc3f0ffe6f9bfffffe1098d0,0x8437ffff80c00001f37cc4010c427c0400080010002000430086000813182630421085e1f8481f844100681084c138421098210849f204210809ffabf81085f,0x2d39ce6004fe0f909ff909fffffff9086ffffff9be624086213e4f90c4310dff8084a7ffffd294a1a9ffd2942529427c84f800401000000102121ffffe00001f,0x3fc97e5cfa8425738004ffff843ce7252ff3e197241fa842573fce738108000e03effcfffffe7ff801ce7c0007fe007fff0001ffca4087c12fc8005004000380,0x4a1085f7fffff8be217c5ff8bffffc21e73e00002107c007ce73983f29021f04bf20014010000e0260f8000e739fe7f9ce739ff83fc05bf3fffffff24697390,0x3f3ffe52fffffffffffffff087e210be21731fe7fe2f885ffffffffff894850f8a5f908421005c0285f17c4108a52c084190a41ffc42f884210b98ff38010021,0x306343ff948d097e5f37e1f84ab2fffeac0be2fa81ce0252b18c631be6f9a4094ab217e4297ff297f9f9725fffe52fffffffe100fc3297fe1f87e1f87fffce52,0x3f214bf81084290a42f88400731fe09420081fffc42ff3fffffff10bff17fe10e30637cdf87e4697c32fc82f318c631bff0483287c2a10940e701291bff31a18,0x1f0701fe4b92e7e52fff9cf839ce7c1ffca53ffe52ffffff83ffffc1f9fe600085c000020001fff01ffffff06252043e097e400080007c1f07fe007fe000002,0x3ffffc0637cc0f9be6003ffe73e604a4084012fc800f8300e039f04ab20014010252f9a1f07fe007fe0318c601be001be090252ac85c90a5fe4a5fe739ce4a5f,0x3fce7fffff39f318c6fffe6000009025cff14212a52ff3fc37fff00246fca5ffe312c4be6f9a1097e40f8300f9a4691a1097e50fe31f07fe0f9a5231be6948c6,0x4210bffffffffffff3425c94bfce4b92f9a52343f2fcbffe73ff34a4637cd2918dffffff37cc6f9bfc94b9cff39fff3fc31bff37c00e724097cc0e7392e4b9f,0x42108e739ce739ce71085f108421084210842108e21481297e421084294be2e0a4290b9c94b1c10842f8a4290b12963e210842e739c1085290be2ffe52fffe2,0x84210000008000001ffffe210840a000001ce738842100e00000739ce0003e0008000000000000000070004210bf4a7c4210bffffc4210a94a50e739c42,0xe007c00000070000007c003800000000000e00000001fe7fffffffce7f80000394000000000000000007c0000000000000000000294a53e73fe94a500700000,0x9ff885f0cce73fc1fa7ffffffe700413fffe609836b0481f8441f84e708401f868108421ffce10803f0fc21085e1f9fe7fffff3ffe739ce73ffe739ce700000,0x40902497e44893fffffff57feafd3ffffcff3827f300c0ffe9fffe94fd3fffd3fffffff57feaffe9fffce03ffff9fcc0303ffffff4a53f49d3ffffe74a53e4,0x2730042007fe0983ff00021f83e0f83fffffe007fe10002007c1020280250810ffff9ffe1f8421f840100673007e10842f09082213e00900400481a13e721273,0x21ffd29f05280f9be6fffff0529f303e6f98d0318c6fd29f0529430000318c6ffe94a1021a7e9f94a24087e411004a13e1093e439024207e007fe10d01f05014,0x91203f307fe004e80a5000f843f00434040848029f200810fe7ff860420884fd0942041420481013e7213ff253e4048269102497e448929fa7e80a03e0a03f0,0x4217e94f8842107e1f844110681a1ce739c421084739ce7084e2107e208841108220882108422104420fc211109f01080200240fc21f80e424e602048124bf2,0x2108432fc8210c08a1088a21ffff90822044227c8400481f93ff11c8439ce40902497e4489044084e239e52212240844411004f93e1090e439024207fff8942,0x21ffde10048120430213f32127f9cfe120601f87e19867f21273fce73fce739fc219cc930fe640fc330cc330842109a6134c2127c21ffc2198421090270ffff,0x7c8421280210213ffff087fff80300869f9fe803cfff0841ff8821f8bf401e7f80421]) (hintWords 256 64 [0x35253636253535252b25aa342b25ab25342b34aa2e2e2e2f2e2e2e282728272a2827272727282827272828292727282827272726252625262524242526262524,0x3c3db7b62bb52b39393cb42b2bb3ae2a2a393c393c3db2b13bb03bafaead2bac3938372a2a373838373737383837373738382937373838373737362525363625,0x2fc01f3e2e2f2f2f2f2f1f1f2f1f1f2f1f2c2b2bbf2c39393939393939392bbe39392b2c2b2b2c3939392c39bd393939393939bc3abb2bba39b92a2ab83a2a2a,0x3925252b2b2bc4d6d5b0393939393939393939d4d3d2d0c3d02b2b3939d1d0c2c1d02bcf2b2ccecd3939cc2f313ecbcac9c8c7c62fc5c42fc3c2c1bf2fb8af1f,0xdedd4545454545454545452525dcd9452bd3c6b9b3dbda45394143d941d8d2d14141b1413c3c4342414141413c3c413d41412bc539393939392b3d3d3dd7392c,0x39393939393939393939393946462ac92a46464646464646464646dc2a4646e3e246463cdc2a46462ac8bcb2463c462be1e039393c25254545dcdf45d4c74545,0x2b25254f504f4f4f4f4f4f4e24242b254c4d4d4d4c4a4a4b49494b4a4a4a4a214925252a1f1f2a25251f25252b49492b492b2b2b48482b482c2ce42c39393939,0x513b2a4fafe62654ae253bac4e4e2a4e4e2a5353504f4f4f4f4f4e4f294e5151e5e54d4f24242a4c4c2a53534c4c524d4d4d4d4d4c4d29e54fe54d51514e4e2b,0xbd2a252b54ba2a2b2b282a2b50b83b252a2a5721b55656562a2a565656565656565656565656565656e621252b2a5526262bb13b25262626282651512651b026,0x25eccc2521ebcb4ecac521ed5c2525c41f1f5c5c5ce85c5c5c5c5c5f5cec5ceb5ceae9c0e8bf5d2b2b2b5cbe2b2b5be75a2b2be72b])) n61_cfg n61_l6 n61_len6 rfl (by decide +kernel)
def n61_d7_1 := [[D,CM,DZ,EQ,FR,GF,GT,GU],[D,S,CM,DZ,EQ,FR,GF,GU],[BS,DZ,EQ,FR,GF,GU],[CM,DZ,EJ,EQ,FR,GF,GU],[AP,CM,DZ,EQ,FR,GF,GU],[P,CM,DZ,EQ,FR,GF,GU],[CM,DV,EQ,FR,GF,GU],[CM,DZ,EO,EQ,FR,GF,GU],[AS,CM,DZ,EQ,FR,GF,GU],[CM,DZ,EQ,ES,FR,GF,GU],[CM,DZ,EK,EQ,FR,GF,GU],[CM,DY,EQ,FR,GF,GU],[CM,DZ,EP,EQ,FR,GF,GU],[AT,CM,DZ,EQ,FR,GF,GU],[CM,DE,EQ,FR,GI,GU,HT],[D,CM,DE,EQ,FR,GI,GU],[CM,DE,EQ,FR,GF,HI,HT],[CM,DE,EN,EQ,FR,GF,HI],[BX,DE,EQ,FR,GF,GU],[CB,CN,DE,EQ,FR,GF,GU],[CM,DE,EQ,FH,FR,GF,GU,HM],[D,CM,DE,EA,FH,FR,GF,GU],[J,CM,DE,EA,EQ,FR,GF,GU],[CM,DE,EA,EQ,FH,GF,GU,HW],[CM,DE,EQ,FH,FR,GF,GU,GZ],[J,Z,CM,DE,EQ,FR,GF,GU],[K,Z,CM,DE,EQ,FH,GF,GU],[R,CM,DE,EQ,FC,GF,GU],[J,R,CM,DE,EQ,FR,GF,GU],[D,CM,DE,EQ,FC,GF,GU],[D,AB,CM,DE,EQ,GF,GU],[AB,CM,DE,EQ,FC,GF,GU],[CM,DE,EQ,FC,GF,GU,HX],[J,CM,DE,EQ,FR,GF,GT,GU],[J,S,CM,DE,EQ,FR,GF,GU],[P,CM,DE,EQ,FH,FR,GF,GU],[CM,DE,EQ,FH,FR,GF,GU,GX],[CM,DE,EO,EQ,FH,FR,GF,GU],[CM,DE,EQ,FF,FR,GF,GU],[CM,DE,EK,EQ,FH,FR,GF,GU],[BL,BX,DE,EQ,FR,GF,GU],[CM,DE,EA,EQ,FR,GF,GU,HF],[Z,CM,DE,EQ,FR,GF,GU,HF],[R,CM,DE,EQ,FR,GF,GU,HF],[CM,DE,EQ,FR,GF,GT,GU,HF],[S,CM,DE,EQ,FR,GF,GU,HF],[BL,CM,DE,EQ,FR,GF,GU,HM],[BL,CM,DE,EA,GC,GF,GU],[BL,CM,DE,EA,FR,GF,GU,HT],[BL,CM,DE,EA,EQ,GF,GT,GU],[BL,CM,DE,EA,EQ,GF,GU,HW],[BL,CM,DE,EQ,FR,GF,GU,GZ],[BL,CM,DE,EQ,FR,GF,GU,HB],[O,BL,CM,DE,EQ,FR,GF,GU],[BL,CM,DE,EQ,FR,GF,GU,GW],[P,BL,CM,DE,EQ,FR,GF,GU],[BL,CM,DE,EQ,FR,GF,GU,GX],[CM,CV,DE,EQ,FR,GF,GU],[I,CM,DE,EQ,FR,GF,GU],[CM,DE,EQ,FR,GF,GU,HG],[CM,DE,EQ,FR,GJ,GU,HT],[D,CM,DE,EQ,FR,GJ,GU],[Z,CM,DE,EQ,GF,GU,HK],[CM,DE,EQ,FR,GF,HK,HT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l7_1 : LevelN true n61_T 7 n61_d7_1 :=
  levelStep_fast (nl := 120) (nx := n61_x6) (hintZip n61_h 1420 (hintWords 32 102 [0x200083ff804239ce739c5f104413884210be0f8040103f087c421081ff80e739c421080739ce039ce717c4210800108021004210842108e2ffc04f9204f9044,0x89f253e711cf291091210822008027c9f0848721c81f9244006420fc2109c47387e10bc3f09022080200855f08421384e10842110bfff909f,0x210cc270842109094a0484ffc42f87f401094f9e679ffe609836b084210000008000001ffffe210840a000001ce738842100e00000739ce0003e00000000000,0x840002427fe217c0008084f80f33fc1f0000137c01b00240fc220fc200840009021080210fc0708661f84210bc240d0210d3e10ffe1787e1207e1104010d281,0x41213e1f884210814a008439ce739c5f104413884420be427c4210be427c4210a94a50e421ce21084239ce739ce711044f88841088211044110441104220844,0x84085a441004491a4b10e409081091010a0a10802108481384e10cc36084210842120441388e7087ff0842f0fc2408822080010d2810842709c210842427c42,0x3ef43c0f53de10bc3f0fc3f0fc3f0fc3f0fc3f0fc23f8c210a949108494812900c698da29fa43f0dbe31886357c6300c231fc6150e231cc7108c6108c2120424,0x204310843d1f7851f0836058ca058d6308c601ecbf2fc3f58ca058d63fad6118fe3ffc01084241fc64211642108447d0b583ebfa1000ac2b0a0280a4205bd4f,0xbfc16c421810802103fff784000ac215c21f5842b423eb5bfeb784cb0ac0b2ad2b085708042b4218b4ac0b5bd2b7852b0ac681ac6c4202147feb47d01,0x293bcefffd23f86102a48118da50158d18471ea06b1ac681a1884210b4310803101405084751f7a0c87ffec47c280ffff47feb0417f42001284007fde008029,0x2108401084231a4693ce031a23d40c6c430f33dbe31a021fdbe318021f8c60fd826ffc3f0fc3f0fc3f0fc3f0fc3f0fffff808b584635b1086056b6801fffc23,0x16358d6308de388c2320fff08563185814040168421185e13842108423084231b5a308c231b46df882358c2308c6b08c2318069084210842148521f842008420,0x216110401124693e4390242042440428284a1080200842120421384e10cc3f084210842118d031b0a3180231846138e231986f08c6108c2108d6b2106358d03,0x6318c031886365c7718c0300c6308c7f1842150e231cc7108c6108c2108508fb3ec084290a7f3fec21d86e1ffe1fbdfffba6f7fa400204244a484]) (hintWords 256 64 [0x5a2b5a632b2b2b2b632b25252a2a2a2a2b252a2a21d8592b252b25252b21233b2beeed2bd72525252b2525d62b2525252b252525d525252b2b252525ee5b2125,0x6c6c6c6c78721972724219247676262626262626182719242473182726261818266e72747372726d12182318186c6c6c6c6c6c6c6c6c6c122e2e346b12e4632b,0x12282827278158728080807e7e727218261850727b4f6c6c6c6c6c6c6c6c6c6c])) n61_cfg n61_l6 n61_len6 rfl (by decide +kernel)
def n61_d7_2 := [[D,CM,DE,EQ,FR,GF,HK],[CM,DE,EM,EQ,FR,GF,GU],[Z,CM,DE,EQ,GF,HK],[CM,DE,EM,EQ,FR,GF,HK],[CM,DE,EQ,FR,GF,HK,HU],[B,CM,DE,EQ,FR,GF,HK],[AQ,CM,DE,EQ,FR,GF,HK],[BW,CM,DE,EQ,FR,GF,GU],[CH,CM,DE,EQ,FR,GF,GU],[CM,DE,EQ,FR,GF,GU,HO],[CM,DE,EF,EQ,FR,GF,GU,HT],[CM,DE,EQ,FR,GF,GU,HC],[BG,CM,EQ,FR,FY,GF,GU,HT],[D,CM,DE,EQ,FR,FY,GF,HT],[CM,DE,EQ,FR,FX,GF,GU,HT],[D,CM,DE,EW,FR,GF,GU],[G,CM,DE,EQ,FR,GF,GU],[CM,DE,EQ,FR,GF,GU,HN],[CM,DE,EE,FR,GF,GU,HT],[D,CM,DE,EE,FR,GF,GU],[CM,DE,EA,EQ,GF,GU,GY],[CM,DE,EQ,FR,GF,GY,HT],[D,U,CM,DE,EA,EQ,GF,GU],[CM,DE,EQ,FR,FW,GF,GU],[V,CM,DE,EQ,FR,GF,GU],[H,CM,DE,EQ,FR,GF,GU],[CM,DE,EQ,FR,GF,GU,HJ],[CD,CM,DE,EQ,FR,GF,GU,HT],[CM,CS,DE,EQ,FR,GF,GU,HT],[BG,BO,CM,EQ,FR,GF,GU,HT],[CM,DE,EQ,FR,GF,GU,HR],[CM,DE,EQ,FR,GF,GU,HD],[E,CM,DE,EQ,FR,GF,GU],[CM,DE,EQ,FR,GF,GU,HQ],[CM,DE,EQ,FR,GF,GV,HT],[CM,DE,EQ,FR,GF,HL,HM],[AV,CM,DE,EQ,FR,GF,GU,HL],[AV,CM,DE,EQ,FR,GF,GU],[CM,DE,EA,EQ,GC,GF,GU,HL],[CM,DE,EA,EQ,FR,GF,HL,HT],[CM,DE,EA,EQ,GF,GT,GU,HL],[CM,DE,EA,EQ,GF,HL,HW],[AD,CM,DE,EA,EQ,GF,GU,HL],[CM,DE,EQ,FP,GC,GF,GU,HL],[CM,DE,EQ,FR,GA,GF,GU,HL],[CM,DE,EQ,FR,GA,GF,GU],[CM,DE,EQ,FR,GF,GZ,HL],[CM,DE,EQ,FR,FU,GF,GU,HL],[CM,DE,EQ,FR,FU,GF,GU],[Z,CM,DE,EQ,FR,GF,HL,HT],[Z,CM,DE,EQ,FP,GF,GU,HL],[CM,DE,EQ,FR,GF,HB,HL],[CM,DE,EQ,EY,FR,GF,GU,HL],[CM,DE,EQ,EY,FR,GF,GU],[AD,AL,CM,DE,EQ,GF,GU,HL],[CM,DE,EN,EQ,FR,GF,GS,GU],[CM,DE,EQ,FP,GF,GS,GU],[CM,DE,EQ,FR,GF,GQ,GU],[CM,DE,EQ,FR,GF,GW,HL],[CM,DE,EQ,FR,GF,GH,GU],[R,CM,DE,EQ,FR,GF,HL,HT],[R,CM,DE,EQ,FP,GF,GU],[CL,DE,EQ,FR,GF,HL,HT],[BT,DE,EQ,FR,GF,HL,HT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l7_2 : LevelN true n61_T 7 n61_d7_2 :=
  levelStep_fast (nl := 120) (nx := n61_x6) (hintZip n61_h 1495 (hintWords 32 102 [0x3ff87ff0fee9bdd2cffd80002e9fa429b8423f8c2108c034ad8c4a0484b00b680633bcef585a1b7c63184634a48400c6318c6c1886018ee918d2388e2308c83,0x318c231fc610854388c731c42318423087e908fe30a5210b18910849602e94a40048c698aa290fc3fffd9f60521487e167e7f9b3ff624214ec370fc3f08421,0xa300421084e7084cf084230ffe308c21084210a42c0882000437f84231c42a0842108c6308c69490831b062180031dd231a4711c461190631886365c7718c03,0x16118d611c4637906309089ff6c31a0636006300c0118d234c46379063090642042b5908021063085644116359161091e459023204210842108c230102140581,0x210842118d031b0a3180231846138e231986f08c6108c2108d6b20c8418d6340d6358d6308de388c2320c845ac840848822d64084bf983e31ffe31a0635ac63,0x610876b0142b18c031886328c6318c2318c2108c63084610842847fe10843bd8000f800028021084002042421021208842a4840802408424104a10842120421,0x601a6231be2320c6120c8458c232106358d0358d6358c2378e2308c830856b21083185644116458d61091e45902320423190280b0a308021084e1384260bc21,0x1e388c2320c6340c6b58c6b08c6b08e231bc831848418d031a06828c601b4231a068420e388c661bc7120c6120c84f8c7d37e004f6df18d031b3e328c60f8c23,0x6008c6918c6119084fc483180631a06328c6118c6118e31184230842118d031a0a3180231846138e231986f08c6108c2108e3120c842106358d0358d6358c23,0x1ff843707c1707c200fc000001f9810cffc1f0053b0ffe1487e0ffc1f07c1f0000058c6b6210c0141f1840908d2f39de15803f07fe01806b20c6018c4300c63,0x7f18c031946218ca31dc634847118c8318c2427e24084601a56c421894a52348120084230a5293bcef585a1ffc211dd23fdc634dc65ffc6306c6437c0100400,0x1f004601fc6300c6218c63000611847f00c8318c2427e242dfff18d3018029ffef758c6b6210cbeef7bdee11941f0040307ee779deb0b437fffffffd236dff7,0x1ff12c220884217c63fb3fffb3ec07c0cffd9fffd9dffe3f37e2cf9bff27c1f27ffff8438623b6ffc6306c6008c6b6210c0141f180010fc011852779deb08020,0x224ffc824ffe818d621046817c050058361de77ac2208843180631a06310c6368c6908fe21906318484fc48108c0312c4d1091f18848114050042118522c1de7,0xc7f1fc6318c2318c6308c7f8842118c631846318c6118421087f10b3ff67fffffc63fffe0fb00cfc7ff]) (hintWords 256 64 [0xb22626f27272b126f5b02eaff48aae89f5f4f3f3f2adacf1f1726b6b262686f085f0847b727272ef72ef42343428282827272828282881275827832828271234,0x36353636bf471831be407c36803636363636363636363636353636363636363636363636bcf7f78af7bb8abab9f6b88bf68a8c8181b78123f6b6b58123b4b3f3,0x31f81f1f363636363636803636363636])) n61_cfg n61_l6 n61_len6 rfl (by decide +kernel)
def n61_d7_3 := [[BG,CM,EQ,FR,GF,HL,HT],[CM,DE,EN,EQ,FR,GF,HL,HT],[CM,DE,EN,EQ,FR,GF,HT],[CM,DE,EN,FR,GF,HL,HT],[CM,DE,EN,FR,GF,HT],[AR,CM,DE,FR,GF,HL,HT],[CM,DE,EQ,FR,GF,GT,HL,HT],[S,CM,DE,EQ,FR,GF,HL,HT],[CM,DE,EQ,FP,FR,GF,HL,HT],[CM,DE,EQ,FP,GF,HL,HT],[AD,CM,DE,EQ,FR,GF,HL,HT],[AD,CM,DE,EQ,GF,HL,HT],[CM,DE,EQ,FQ,FR,GF,HL,HT],[AE,CM,DE,EQ,FR,GF,HL,HT],[T,CM,DE,EQ,FR,GF,HL,HT],[CM,DE,EN,EQ,FR,GR,GU,HL],[CM,DE,EQ,FR,GR,GU,HL],[CM,DE,EN,EQ,FR,GF,HI,HL],[AR,CM,DE,EN,EQ,FR,GF,GU],[CM,DE,EN,EQ,FR,GF,HL,HW],[CM,DE,EN,EQ,FP,GF,GU],[AD,CM,DE,EN,EQ,FR,GF,GU],[AD,CM,DE,EN,EQ,GF,GU],[CM,DE,EN,EQ,FR,GF,GR,GU],[CM,DE,EN,EQ,FR,GR,GU],[AN,CM,DE,EN,EQ,FR,GU],[CM,DE,EN,EQ,FR,GF,GT,GU],[AR,CM,DE,EQ,FR,GF,HL,HW],[AR,CM,DE,EQ,FP,FR,GF,GU],[AR,CM,DE,EQ,FP,GF,GU],[AD,AR,CM,DE,EQ,FR,GF,GU],[AD,AR,CM,DE,EQ,GF,GU],[CM,DE,EJ,EQ,FR,GF,GU,HL],[AP,CM,DE,EQ,FR,GF,GU,HL],[CM,DE,EQ,EV,FR,GF,GU,HL],[CM,DE,EG,EQ,FR,GF,GU,HL],[CM,DE,EQ,FR,GF,GX,HL],[AS,CM,DE,EQ,FR,GF,HL],[CM,DE,EQ,FP,GF,HL,HW],[CM,DE,EQ,FR,GB,GF,GU,HL],[AA,CM,DE,EQ,FR,GF,GU,HL],[AD,CM,DE,EQ,FP,GF,GU],[CM,DE,EQ,FP,GB,GF,GU,HL],[AA,CM,DE,EQ,FP,GF,GU,HL],[CM,DE,EQ,FP,GF,HK,HL],[CM,DE,EQ,EZ,FR,GF,GU,HL],[CM,DE,EB,EQ,FR,GF,GU,HL],[AD,CM,DE,EQ,EZ,GF,GU,HL],[AD,CM,DE,EB,EQ,GF,GU,HL],[AT,CM,DE,EQ,FR,GF,HL],[M,CM,DE,EA,EQ,GF,GU],[BT,CM,DE,EA,EQ,FR,GF,GU],[BG,CM,EA,EQ,FR,GF,GU],[CM,CN,DE,EA,EQ,FR,GF,GU],[D,CM,DE,EA,EQ,GF,GT,GU],[Z,BT,CM,DE,EQ,FR,GF,GU],[Z,CM,CN,DE,EQ,FR,GF,GU],[CM,CY,EQ,FR,GF,GU],[CM,DE,EQ,FR,GK,GU,HT],[BT,CM,DE,EQ,FQ,FR,GF,GU],[AE,BT,CM,DE,EQ,FR,GF,GU],[T,BT,CM,DE,EQ,FR,GF,GU],[CM,CZ,EQ,FR,GF,GU,HT],[BG,CM,EQ,FQ,FR,GF,GU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l7_3 : LevelN true n61_T 7 n61_d7_3 :=
  levelStep_fast (nl := 120) (nx := n61_x6) (hintZip n61_h 1308 (hintWords 32 102 [0x3ff1fc63f8d23f8c3ff8c7118e2318c8427e24084290a4290a6014a52318429086210842108429fa4231fffff8c6a18fe3f8c6318463f8c2318c2308e3f0c421,0x3e1f804315fff18c6318c6318421fc4231fc61f8c7ff8c69fa7e98421ffa7ff4a5294fe231fe3f8fe298fe298da2118c3f0fc290fc290fc3f887ff08c631fc63,0x3ff1ffffffc03ba7e31fc63f8c7f18fe3f8c6318c832109f890771fc171ffff1806300c7f1fc7f18fe3f8c7f1a46388c6319064213f1202e3ffc69f82e9ffc71,0x31a63f8a4df218863247f1fef707c21fa07f08c7f48c6308542f884812042116e5497ff4b6e84a12df9ec7b084d134421084217fe2fa53ffa1a257c43fffff,0x2c7b1d29fb50d15bff133084f6d01fc7ffc07f1fff8fe3e5fffe31fe3f898df2188637fe02fcbf060a029409f80204a5291fc694a7e918069fb189fffe960129,0x180bfc031c7ff893e62403f0fc17b8001b8423f8c20bfc0c4218c414094ffe9fa52a5252c4a5894a6d64a7e9ffd36c27024e129ffd28488424b5984a5294a53f,0x224281031a5a3f940118d21183e567fe3185a35158818d8d1fc63318c6f8c7ffffff18e3ffc49f313ff017e5014a0f84290071887c63ffcc631be637c63fb3ff,0x3e9fdc634b46308c6908fe01853f18c031fc6300c1f1fc0318c832109f892ffb842158421ffc3f084410dee118c2118c031a06218c63000611dc0320c630909f,0x3e088c711906319084fc49fffd3ff8c6980ee31a6e3ffd3fbdfe01dc6007c1f06fe0ffc008fe3f000002008007cc000c030000cffd831a6ff4c7ff8900027c1f,0x2958437f883f12c210843ff87e108821bdc231843fffc6306c6437d3700c7f1efffffca9bfd2018c0018c8bf97e118c0300c3ff8c7f18d9f1dc60183e31a7e3,0x411044110421084e21140b2116b2043fb04df0840b42c8502c8b27fe8407ff0ac635fd08f843ff843d0f42f7bcef3ffe1304213041fb042b4ad295e7e10a101,0x3ff087f9098010942608425083f3091010a0a10802108481384e10cc3308421084211284210bffffc42108300fc220883f0fdea7fde213d427a9ea7842f10441,0x18d0858c6bfa11f18c210fc3f087a1e85ef79de7ffc243842af843f08421204c17842a0bdef304210a821085e1f88213fc3f60428]) (hintWords 512 56 [0x18c220e327eb1e0f06633147a8e1740d88c309414630418c0e043180c01f290472391c2e170b85c90550b862317fbf9fa3218bf184fb190c5f4c11c8f5f21f,0x1b8dc6e8687c39eefe86bf500801b4286c354043128d10c34216cf85101f4ce1cc2480fc66c14723118b30d7041ea05f0cb6524c70327fbed930783bf99036,0x1e8f5ad186aa190c371c0e06e371ba1a2f1679c5629138935100801b0d9ec351aa0222d36940e04970c258309680a56204055c01fefb4324e16861b8e07109,0x87bcdc6f78b439c51d8ab863b0d700d86d148fc79bf1c8f44dbcf68dc49ba861b8e20f1c8d8dce4dc1b0da3a351ac7235116dc6db4368cc69b3196c204683d,0x6030502793a4221908c4c6187c234424e528a452a5528a452a5281c8dc2142a143018282149f2027b988e9a720e48f17])) n61_cfg n61_l6 n61_len6 rfl (by decide +kernel)
def n61_d7_4 := [[CM,CZ,EQ,FR,GF,GU],[CM,CN,DE,EQ,FR,GF,HT],[CM,DE,EQ,FR,GF,GU,HS],[CM,DE,EQ,FR,GF,GU,HE],[F,CM,DE,EQ,FR,GF,GU],[CM,DE,EQ,FR,GF,GU,HP],[CM,DE,EO,EQ,FG,FR,GF,GU],[CM,DA,EQ,FR,GF,GU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l7_4 : LevelN true n61_T 7 n61_d7_4 :=
  levelStep_fast (nl := 120) (nx := n61_x6) (hintZip n61_h 273 (hintWords 32 102 [0x36046340d071c46330de418c241908108421084210842108c67211502120a39d412060138541f87ef2122f51dea53d4f53c21790240a8270a82a0842109ce7,0x6818d0518c0118d0341c7118cc379063090642046b590831ac681ac6b1ac611bc711846418c6818d6b18d6118d611ad7118df18906309064210831a06343063,0x22105f213e21085f213ea1084217ffffc4848c4428a851545515454421082208822088220887108a90a523]) (hintWords 512 56 [0x14aa552a945229148a44320])) n61_cfg n61_l6 n61_len6 rfl (by decide +kernel)
def n61_d7 : List (List Nat) := ((n61_d7_0 ++ n61_d7_1) ++ (n61_d7_2 ++ (n61_d7_3 ++ n61_d7_4)))
theorem n61_l7 : LevelN true n61_T 7 n61_d7 := (LevelN_append (LevelN_append n61_l7_0 n61_l7_1) (LevelN_append n61_l7_2 (LevelN_append n61_l7_3 n61_l7_4)))
def n61_x7 := toC16 n61_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len7 : 264 = n61_d7.length := by decide +kernel
def n61_d8_0 := [[CM,DZ,EQ,FR,GF,GU],[CM,DE,EQ,FH,FR,GF,GU],[BL,CM,DE,EQ,FR,GF,GU],[CM,DE,DP,EQ,FR,GF,GU],[AK,CM,DE,EQ,FR,GF,GU],[CM,DE,DT,EQ,GF,GU],[Y,CM,DE,EQ,GF,GU],[CM,DZ,EQ,FH,FR,GF,GU],[BL,CM,DZ,EQ,FR,GF,GU],[CM,DZ,EQ,FR,FY,GF,GU],[BO,CM,DZ,EQ,FR,GF,GU],[CM,DZ,EQ,FR,GF,GM,GU],[CM,DZ,EQ,FR,GF,GU,HL],[DZ,EQ,FR,GF,GU,HL],[C,DZ,EQ,FR,GF,GU],[CM,DP,DZ,EQ,FR,GF,GU],[AK,CM,DZ,EQ,FR,GF,GU],[CM,DT,DZ,EQ,FR,GF,GU],[CM,DT,DZ,EQ,GF,GU],[Y,CM,DZ,EQ,FR,GF,GU],[Y,CM,DZ,EQ,GF,GU],[CM,DZ,EA,EQ,FR,GF,GU],[CM,DZ,EQ,FR,GC,GF,GU],[Z,CM,DZ,EQ,FR,GF,GU],[AL,CM,DZ,EQ,FR,GF,GU],[CM,DZ,EQ,FR,GF,GS,GU],[R,CM,DZ,EQ,FR,GF,GU],[CM,DZ,EQ,FR,GF,GU,HT],[D,CM,DZ,EQ,FR,GF,GU],[CM,DZ,EQ,FR,GF,GT,GU],[S,CM,DZ,EQ,FR,GF,GU],[CM,DZ,EQ,FR,GF,GU,HW],[K,CM,DZ,EQ,FR,GF,GU],[CM,DZ,EQ,FR,GF,GU,HX],[CM,DE,EQ,FA,FR,GF,GU],[CM,DE,DM,EQ,FR,GF,GU],[BI,CM,EQ,FH,FR,GF,GU],[BI,BL,CM,EQ,FR,GF,GU],[CM,DS,EQ,FR,GF,GU],[CM,DE,EQ,FR,GI,GU],[CM,DE,EQ,FR,GF,GU,HI],[CM,DE,EQ,FR,GF,HI],[CB,DE,EQ,FH,FR,GF,GU],[CB,CM,DE,EQ,FR,GF,GU,HT],[D,CB,CM,DE,EQ,FR,GF,GU],[BL,DE,EQ,FH,FR,GF,GU],[CM,DE,EA,EQ,FH,FR,GF,GU],[Z,CM,DE,EQ,FH,FR,GF,GU],[R,CM,DE,EQ,FH,FR,GF,GU],[D,CM,DE,EQ,FH,FR,GF,GU],[CM,DE,EQ,FC,FH,FR,GF,GU],[CM,DE,EQ,FC,FH,GF,GU],[CM,DE,EQ,FC,GF,GU],[AB,CM,DE,EQ,FH,FR,GF,GU],[AB,CM,DE,EQ,FH,GF,GU],[AB,CM,DE,EQ,GF,GU],[CM,DE,EQ,FR,GF,GU,HV],[J,CM,DE,EQ,FR,GF,GU],[CM,DE,EQ,FH,FR,GF,GT,GU],[S,CM,DE,EQ,FH,FR,GF,GU],[CM,DE,EQ,FH,FR,GF,GU,HW],[K,CM,DE,EQ,FH,FR,GF,GU],[CM,DE,EQ,FH,FR,GF,GU,HX],[CM,DJ,EQ,FR,GF,GU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l8_0 : LevelN true n61_T 8 n61_d8_0 :=
  levelStep_fast (nl := 264) (nx := n61_x7) (hintZip n61_h 5901 (hintWords 32 102 [0x1e609c267bc217ac260882808020098c130401a8026784ca089425501402802043ff828425029401dc771c42381ce3b80771dc6a83e600802000000180603b2a,0x2016a58110841624012a4a1000000982749c26498c147d0b583ebfa1006860b305ab6044810588004a537ca1f00c00ac2b0a0280fc200002b7a9ff7a1e07a9e7,0x1265194a39d49519264a8c649920518c04cec771ec25095f07c0a0080148521105214840ab2aca10ac0b280908526098220882008035004c1004d609941684c9,0x1ee080260982009d4754d334a8e74c13f4a8e739d294a52d9cd3f9b52e63942394533b120495254812739dc7b1e7671ce771cf63a4e79d9c73a4079bace71cee,0x16b9cd7f423e1585613a0e1406619ade779de879de77b8ef09c337ac260fc28098260982130433785c70b5730fd6d0b1020890c082650966009ce174de00b8ee,0x1465195951dc7514a52a8e7514a5295c771dca2954761d90ffe0c39d9007c0e603c707c1f01dc771ce739dc7703ce71c060180c01c06018000001e501c7023e8,0x20110541f8400005465194212806328c03a8c1384c651821318d0098c11044130020a84c6098200d4013194751d5bfff6a39d4771dce39cee39dc771946528e7,0xc608822080200d4013040131950098d0098ca088420a9400d0d408000004c13a8e1318c60894254010028020183031830328221082a5003fa18d40fc0600601,0x519465084a00280380000500000146518000180000000000000000000000000c00094254010028020060180441507e1028ca32842500c65180a3042631a01,0x6000c00400004000028000080000000f8000f800030000380000000250954000140000a00002000000000000000003f087d4212800a028000000,0x4238842108e201ce7380e739c420184010842100020000000040100e210be2f8000000000421087c42f8000028ca37c42f80c00000a328c0000c007c0000000,0x862560024004f8b0430be4302a4302a431aa431aa43194212842128425084210000f8280508001080050802103f087d421084250942108420528039ce738842,0x3fffffffffffff8004109441114a1088222be6a1804a13e60021027c8050040f98c4313e68409f241421281ff80ea310e431946210c65084a018ca30146518c6,0x1ff815354d421281f9abe054d53fd60200800000100401faaab5863e6ffe1fffffff98dfffe1fffe1ffffff31bff87fff87fffffffffff26ffcdffc3ff87fff,0xe771cee71dce39e6e71cf09ce7f9ce6e539423fc533a9409d2749826739dd371a6af994a39d4651946328c653a6a3180a3180a1284a803e05004087ff05084a,0x1c739c3371a61f982a09c2609826084c10ba6a84e61fce615284111d4104e81a4c0139c2e9b801304c1004ea3aa739cd473aa1ffc14739cea9ce7371dc79b9c7,0x39400001f1000000000f8000f800070000003e0000000000000000000000380000000000003a8ea9ce7351cea0fc3009ce70a8330ccee3b8e739cee71dce,0xee803e07281f383e0f81df71be0f980a01c060180ef2800000ff3fe00003e000140000e00021ffc3e73fc00f83e0000ee3b8e739c00f81c001c0771dd00001f,0xe771c0701cff0380771dc6983e6028070180a0500a0180603bea85294fd2945284711d4a39cffa529fa528000000a50d4000ea3aa1ffc1473a8ee3b8e739cee,0xea87ff051cea3b8ee71ce771cee3b8df57cca51cea328ca76550a7e8a39d5fa7e8efb954328ea3aa94982949814a380e7503ffffd473aa60a5294980ee3b9c7,0x7c00ffffffd29f0000007c100001f0000a00002000000028007e7f9fffff82600001f9fe6004c0700000003e0000000000000000000000000000013000ea,0x1411504157e80a03e0a0294a07e1f8681f80010069407c1f9fffffffe7fd0270ce80a53ff07c219ffe1ffc3f0d02608034080200802108439fce9fa7c0007c00,0x1f0528007e7fffffff8294ffc1f9fe7ff83ff07c140028007c1f07c19fce14a53f4a515f1505457e94a00009d0ff3fe94a8280a53e6a5000a7e9fa07f4a0614,0x1f9fe7ffffe09800007c2198001f802008020080210843300200007e00054000440004000500198001380010040100401a7e9fa7c14a03f405280ffffffd29f,0x411084e10681a1ce73b847108220fc4711c421084739ce739ce109ce2107e208820088200884110822088210842710a9fa7c00000000003f0fc340fc1f00020,0xe738842f884210842108421084710a0210be21084210042150401284238842388420084210802107e210602138421084217e94fd0400882010842107e1f8941,0x261387ff9ffe4243fffffffffffff843f3040130401f93e1fffe40fc300c030084210fff010842fd29f10842fffff1384210854a528739ce21084739ce739ce7,0x20481204813ff87fe457c4417d4407e84a7c0484213f9c87fcc80218862009ff905f5044157e0427e9f0068107e04243ffffe100c03f243f00fc3f0fc3f77cff,0x4201ce7380e739c4207c40f884200042a8800108021000000040100e214084fc08487ffffc3f0f9210fffffffffff9090fffffffffffffffffc9f27c84f9204,0x20000007c0007c0007ce00000e3800000000000000085f108501084210000f82801284210002003fffffe210842f884210814a53e039ce738842108e238842,0x8027c9f27fff213e4a1004012048133f98842100000080000000fffff1084205000000e739c42108070000039ce70001f000000000000000000e00400007c00,0x3e001260010e001004010040100020a8a2088afd084fd294a50048001f0501fa509427e9f213ffa53e0a529f01ff421c93a7c84ffffff8294ffc1f9fe6620094,0x4410882208822088710a8427e00000800000007c84ffe94f83e00001f213fffffe09800007e7f99004f908020080200802009300280228002080020000f8004,0x144108421088e10a820104400be427c4210be211044f8be427dc210842a5294708e211044f88e239c8439ce21084239ce739ce739c440104401044113ff11082,0x3e8401a182cc16ad811204162001298a10002b0ac280a03f080000ade779de8781e779dee09c2e79de1385eb098220a02008026080260802100420099e171c22,0x121105214840d099300b52c088420b1200952508000004f63d8e211c16380e709c2939dc1385c9304c1104410040108021004c1004c1004d60b8e147d0b5820b,0x221082a50039f98df0f8060060180441507e100001304c1104410040131826080350054f53cca7984f03d4f53cc1504cf53c2a0bcc650942540100280200521,0x6098220882008035004c10060135a01359411084155801fdbe100000098c1559563284615816501560a8363194ab182a09ac2509500400a008060c0c60c0ca,0x2000000541505540a9c025095f07c0a0081ffffea10940ffc0771dc7108e071c0771ddd07402008000001d07419501c7009425401002802006c1b0441b06c1,0x668aa331a8738aa228822a8aa2a8b48019860254801d46020882200802409025624aa882689ad0140a0080dffdaa109402940799da7108e029c0799e6d05402,0x142128135015354ea0a804010000002a0a82aa0554000062130621b142128621a945f80651801f8007f1800a0080d8187a1ffff87c7f1fe0a10940ffc0789867,0x280a03ad07400ac2b0a0280a4200002b7a9ff7a1e07a9ef085ef085f5586b50d441aa0200803fd5426306af0d6c11284af83e050040fffff5084a07fe054d53,0x810048620fe420023090410abe108021087e40a82a08661b042108421084210c021f9023f8c21ffc21fa021f87e1087ef087ff0842147d0b583ebfa1000ac2b,0x1e87a5e67bc217bc217852158501485214b8c60d4c10a42f2042421164213e420fe3213ff213ed2112449124fc484fd884210215104401124492c4b1001213e4,0x506800003faffc20d002002c1f5fd080043fd03e0fdbf603d4f0852048000004010011f42d6982fe84242b0ac280a026304c90ac2b0a0280a4293542b799ff,0x10210968fa021023e85210843d1f785020ffe846ffadb0a5600a5f97c0d00210001fb7ec10a5290241ffafff5fd08f8420000007a94f0fcc107d08fff5f614ac,0x80290000002c635adabfafff5afe95ac215afe427e2b8ad2b22c908042b423ebfac1f5ad6b7a96f0996147d0d42108414a847d884042847d083a11640908,0x1e0799ef085eb0983f0a02630401004c100740099e13182b0417f4201f81becffd80007e0318015820bfa100084bf0074100001f8400799e6318c07a9e008029,0x340e9ba661bac01ba0e9ba6300c0600c000000300c0f181f3011f42cc182cc182d81c20c16216082fe8400a6f982b0ac280a0000874102de67fde8799e609826,0x3f30570fafe847cd036fe52fcc0094a1f80c1f8740019ff798c63183f09be60680632ff05fd08f8420000010fdea53c3f3060cfb200f01806021fd419fd301e,0xa5294a52a3e8598305983b5982541438405615850141be15bccffbd0f33cc1304cf7842f584c1f8501318260983a304cf098c15fe0bfa11ff1be6d043f7fccf,0xe3c98cf88c6ffbd0f33ccf7842f3182418c3f0a0260982108426784c6094a52effad94a52f4dd314a52f4dd31a06d94a529be6fe4c6f98c5294a5294a5294a5,0xc362c4312d8302ca32ac036ac0382fe3344e33c4c3010c331003340653090c1886e3310818d65314c01947e300cb18d7f423e6d04231ac280a03a0e9c63bcc3,0x1804050142108429e87fd07422620a022420484200212c635ac635e3ffc4163d0d6bfaf0bfaff118e3d8f63d8f63d8ae2620cc321886218862188b2422481886,0x1a84210828108001084210742268021080000b47d084011f420014182802108085067a11d521e140028fa168423e842008fa1ac4044840901621084210829508,0x17b80001198200007f0840f029e100020023e8fad6b02c06f84a3f9461ffe0d18dac6b580297e5f0201f87fff908a7a9ff8fe260fc3ffc3f027c9082008423e8,0x636b90840908420a5423ec40501421042750a7a0c87ffff41e288882808842420482208212c005b4636b1ad600a08000007c0427e3f8a4092008007c1f4200b,0x94257c1f0280206bfafa842503fa01dc771c42381c701dc77741d00802000000741d0654071c08fa10842d1f420064044340861fa108]) (hintWords 512 56 [0xf8b03eb05788d5cad5608c462c160ac562b128944a25128944a23118a8542355aa8461f0f87c3e211088430180c0603e1f0f8743a180c86032190c04c2613,0x1187c3e130f8b0581316304262c602fd7cbd0984d7813162ed742c5cae026135b84c58b65a8b168b3592c4582c098b03e2c098b0582c160b03e1f1607c3e2c,0x27ac43e1f0f87c3ec964310541f0f8a9881f1487d8ec60f87c42c510885881f0f8944a210f87c4a2510885882161884421f0f87c3e1f0f87d841f1184c2623,0x28160462314b4ca05028141a45229344a452680a8a4cb29148545229148a45229084a42a11ac84652148944acf670ed9acc1d8944acb6513c9e252793c4a4f,0x158ac56de6e8ad6cdc6d8ac56da15b656a2512b60b2252a1349a25269344a4d5a35ca0506b14054d56a0a8a0502a140a02a28140a05028084a0501508d6623,0x984cb61f2f04dc25b74ba1ce1f2db8426e62e171cae42e38dc45c7084dba5c6a3303e5c7037c3e5c2e170b85c2e07c3e5c0f87cb81f0984d6e13561703e5e,0x11af02623308a456eb718ad762110885e0ef158add4e215bb9dace5d3b0b65b75ba8b6607096dbcda2db61aad06696cb65b2d96cb61f0f96c3e1f2d87cb61f,0x148a45229320603064158adeef6158adeac109894542a12895ac6215094c46212988c4137a3ccc26130bc9e22a15184c2cf30984546130984c26110984c223,0xc07824712dbe42e1f7e878e06a0f3e8de187c1b8da170f97030230c061f8231184824fa7d88c46231188cd46a09049f46a1188df2f810884d01f0f9a04221,0xc42430180c1c8e4190cc2430190c96e107383bfcb6180c9d60d050c860301882066061928140c8230cc0830180cc04e500393fc32197f06046192793c3018,0x211083a2386438430d0c42cef0c85c1a07000906030180c420b05855860b0180c06430188486432190c86030190cc2432190c87432180c064330a83c155418,0x108843e7a108603263851d8ec7982188c4190c44430183906620720c8661e1980984c219])) n61_cfg n61_l7 n61_len7 rfl (by decide +kernel)
def n61_d8_1 := [[CM,DE,EQ,FR,GF,GU,HA],[AH,BL,DE,EQ,FR,GF,GU],[D,AH,CM,DE,EQ,FR,GF,GU],[BL,CM,DE,EQ,FR,FV,GF,GU],[BL,CM,CT,DE,EQ,FR,GF,GU],[CM,DE,EQ,FR,GF,GU,HF],[A,CM,DE,EQ,FR,GF,GU],[BL,CM,DE,EA,EQ,FR,GF,GU],[BL,CM,DE,EQ,FR,GC,GF,GU],[Z,BL,CM,DE,EQ,FR,GF,GU],[AL,BL,CM,DE,EQ,FR,GF,GU],[BL,CM,DE,EQ,FR,GF,GS,GU],[R,BL,CM,DE,EQ,FR,GF,GU],[BL,CM,DE,EQ,FR,GF,GU,HT],[D,BL,CM,DE,EQ,FR,GF,GU],[BL,CM,DE,EQ,FR,GF,GT,GU],[S,BL,CM,DE,EQ,FR,GF,GU],[BL,CM,DE,EQ,FR,GF,GU,HW],[K,BL,CM,DE,EQ,FR,GF,GU],[BL,CM,DE,EQ,FR,GF,GU,HX],[CM,DU,EQ,FR,GF,GU],[CM,DE,EQ,FE,FR,GF,GU],[BM,CM,DE,EQ,FR,GF,GU],[CM,DE,EQ,FR,GJ,GU],[CM,DE,EQ,FR,GF,GU,HK],[CM,DE,EQ,FR,GF,HK],[Z,CG,CM,DE,EQ,GF,GU],[CG,CM,DE,EQ,FR,GF,GU,HT],[D,CG,CM,DE,EQ,FR,GF,GU],[CM,DE,EF,EQ,FR,GF,GU],[AM,CM,DE,EQ,FR,GF,GU],[CM,DE,EQ,FR,FY,GF,GU,HT],[D,CM,DE,EQ,FR,FY,GF,GU],[L,CM,DE,EQ,FR,GF,GU],[CM,DI,EQ,FR,GF,GU],[CM,DE,EQ,EW,FR,GF,GU],[CM,DE,EE,EQ,FR,GF,GU],[CM,DE,EQ,FR,GF,GU,GY],[U,CM,DE,EA,EQ,GF,GU],[U,CM,DE,EQ,FR,GF,GU,HT],[D,U,CM,DE,EQ,FR,GF,GU],[CM,DE,EQ,FB,FR,GF,GU],[CD,CM,DE,EQ,FR,GF,GU],[CM,DE,EQ,FR,GF,GU,HH],[BO,CM,DE,EQ,FR,GF,GU,HT],[D,BO,CM,DE,EQ,FR,GF,GU],[CM,DE,EI,EQ,FR,GF,GU],[AO,CM,DE,EQ,FR,GF,GU],[CM,DE,EQ,FR,GF,GM,GU,HT],[D,CM,DE,EQ,FR,GF,GM,GU],[N,CM,DE,EQ,FR,GF,GU],[CM,DG,EQ,FR,GF,GU],[CM,DE,EQ,EU,FR,GF,GU],[CM,DE,EH,EQ,FR,GF,GU],[CM,DE,EQ,FR,GF,GU,GV],[Q,CM,DE,EQ,FR,GF,GU,HT],[D,Q,CM,DE,EQ,FR,GF,GU],[CM,DE,EA,EQ,FR,GF,GU,HL],[CM,DE,EQ,FR,GC,GF,GU,HL],[Z,CM,DE,EQ,FR,GF,GU,HL],[AL,CM,DE,EQ,FR,GF,GU,HL],[CM,DE,EQ,FR,GF,GS,GU,HL],[R,CM,DE,EQ,FR,GF,GU,HL],[CM,DE,EQ,FR,GF,HL,HT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l8_1 : LevelN true n61_T 8 n61_d8_1 :=
  levelStep_fast (nl := 264) (nx := n61_x7) (hintZip n61_h 5581 (hintWords 32 102 [0x4b1886b2ac0328c0bfac7f1ad401034bf8cc36af4b1e86b5896a5fd603c4c338cd188c715445104551545716900330c0420063010441100401204592b125544,0x2420604223e85ac1f5fd0800561585014052102dea7fde8781ea7bc21787e1f87e1f87e1f80010fc3f5fd7f47d1f07c1f318357feafffff5f800312d8310d8b,0x2908421085210a6c90842108421084210a4290a429004212a426004210a42908481091642108420c64f91a4493e4593f1213ff2108408564411645916479164,0x330c0131066184c1304c130421086110c0c180021b0201805411040108421b05410842108421084210a4290a42c30021000210852149421084290a4220a7e9,0xa64807f324d138cf130cc6218c31418310d9880c782c00328c1080c70c7ff868403d0e010fc638403f0e03f0fdd03c4c338f30346231c7b1ec7b1ec7a10c4c1,0x25024a008000b26c9027031e2031a709c26101fc69c27094a52988c71344d14c4d14c6d120c64310c4490c4490c434486312061b0c2188cc1f80649465,0x3f005210a42108421084210a42b0a02c00421484010852178420f83e9fa7e107c01803e0500400852005ac00840048015004c000400fa7e9624ac0002028020,0x21b054108421f8429fa7e0084010a40905bfb4fd2c4959e0052548400059364fd304fd2a10921080164d9350a5263242000001054292a521485211052148421,0x108422087fd0a821306df104210842108421087015a821089010b8410942c084270bc21485210042108421084290ac280b020080210a42f08601f854110401,0x3eb08501f87e180421f85e10882112528120421353f6b84140901131296085639d284405f10420124091585615422118420b1220050e08842407e18604117c21,0x3e30afed6a5294a4848a6d15ac2150849025204a6c9b26a15a4c6585a958023a856648c291042af8420084218043fe854109836084210842108421f8421f8c23,0x1324000a3e10000817c500004a1004008829ffd4215be2308411544110900400426e3ed60822408480b04912102014a0002673cd08804294a564592d0fac23,0x156558c1f87fff9204843ff0946928c26fa5a31b58d6b005280848fff1fc0400012040100001a9fb448408000000099ce942200f804000121080d6003aa00020,0x1c2c2048109852b08489cf1422000012001124001a31b58d6b000000848a7f1027e05004000121082c050020004c900023d840000c001284afffe0800290a7ff,0x2803b8ee38847039c7700ee3bba0e804010000003a0e832a038e01284210b02f804008829c0ba25084615bfff8841104421090441042f8822188430984968c6d,0x3c0d002b0ac280a001d243e068000056f53d8f43c0f53cef304e133de10bd61a844140401004c1004c10042008401abc355044c13280a0180103ffffd8213014,0x2a1a8441104010042008401ad835505a1fa7e16a58110841630012a4a1000000982749c2648026098200a1885ac1f5b1080343f5e82d5b0224082c40025d24a1,0x1a028180101bffb58213005297c03cced38847014e03ccf3682a01004000000a82a0aa8153804c133e0f8180100290a4220b00148400559566084c0594048429,0x771c00060040d7fe3d0ffffffe3f8fff6084c07ef7f00f130ce33455198d439c5911441154551545a400cc3012a400ea3010441100401204812b1255441304c,0x1226099fb82fe0300207ffffb042603f7bf80a9aa6c10980ba80a9aa7505402008000001505415502aa000031098310d8c1098310d8c837e01947ef001f85fe0,0x3ecfb0290a43f0b3f3fed9ffb1210a761f87e1f84210873f0ffe1fefe1fffff0ffe5094a5f843f0e821cfc3ff84a50c0a92952cffd80000c54fca909526287e5,0x127c83f908008c241042c284a1080202102108481085415043309a100842108421f8421f84201874308021f9023f8c21ffc21fa02180421087ef087ff08421,0x21081091298248449084f9083f8c84ffc84fb48449124593f1213ff210840858411000210a9211243114409081,0x12802678027780200802008025294a0000000001b4fd2549520000000340007c000300000800000000000001400edbb62d8b6000004dac9000c03800000000,0xc0303fffc3e1f861047d0b5800b021000ac2b0a028080000816febfef43c0f03de10bd610040140401004010802103c20005ab007eb00588004480040000400,0x1695a7f1fc52949124843ff6084c0016528ca558003014a0fecca51806303ff1304c2fca0180a3283e058c6bfa11f280a00877fdff7b0fc3fefd4651a06fbfef,0xa00001118e25896208823d8f62020c03200802008020080202240008500d8000c4000c0000c0000f6000f6000cd100cf100c0400c0400d631afed6fc84deffb,0x2608021004200e5e1aa822509450140a0081bfff6a109402940771dc7108e0738ee01dc77741d00802000000741d0654071c0518ca000c030000006c63d94a5,0x28fa16b0157f4200d0fd7a0b56c089020b100094a529420d003f5e82b089020a025294a1d00000adea7fde8781ea79de609c267bc217ac35088280802009820,0x400fd3f0a4221082909525081a1fa7e16a58110841624012a4a1000000aacab2842b02ca0242149d2609c264ec35088220802008401080260802608039b06aa,0xa528ca3d81401037bf8f43def7b1fc7b5084a014a5f80f130ce3346231c5511441154551545a400cc30108018c04110440100481204cc4955104a128a028140,0xfcffb67fecf843301800000010040100421084000800100020004000fc0100025004200e82100000004000800100062130621b14210c43514a5280651ec00,0x101081084240842a0a821984df804210843f084210fc2100c3a184010fc811fc610fc280fc3f0843a0843f7843ff84210fd9f607e1d87e166c000000000005,0x213043f787e6090840849fffe09210842106327c8d27c9f4909f5909f8909ff90842042c20880010852909f2188a2048408024f907f21001184820858509421,0xa60010c42d60fad88401a1faf416ad8112041620012a4a10002b0ac280a001484000002b7f5ec7a1e07fde779827099ef085eb0982c0a020080250802508026,0x1f0300c0413f4b13f600094801db76ccb7d80b7c09b59260180c07c00f801f019203181fb03e60361f4ffed4b18248bec600054952000000358e93d8c9000a9,0x63637e01946007c031800c03010ffc7a1c3ff18fecffd80ffc078986719a3118e2c8fe208fe3d8f625200651808620cc32309f2008021886242248189f67d9f,0x12932549024c00017f48fe9580034a44c130a0283fffa7e9efd4651a06300c0fffe1f8610ffe00183438020058c6bfa11f087e10c1fffbfff00062fb0621b19f,0x100488483d8ed3a1073d8e93a10939d483a1496894212102489425250a409890214800956128e2fa52949124841631afed6a4844ad698a7f1fa6096084c02520,0x2a785470b56a0fd6d0b1000890c0814a095400884153ce13bd4100581504014350d6a4ad521094250d5204811508425096a149fa1ad629004144a4310042925,0x3ff42108435014050109d07420c837de879908037e8fa0280c208534a85aca55fd08f85615844810501284ab79de77a1e779def085eb0a8220a02a0a82a08541,0x9f6b53f6b5086adab4fdbf8b62dfb48d24208429ab1206242d4d1a99f4090d600a5035a639cc0318086890850d021a148420635a14140828410810950807d08,0x6d5344d134a5296231c4f1144f13c4f13c5a41a8641104451144511445448a390421b1a01884c181aa1b5a01b5aa1b5aa1b62719e2a1808c1b4801ac6359084,0x1004c1004c10042008401c3c383844d135a028140101bffb54212805280ee3b4e211c0e380ee3b9a0e804010000003a0e832a038e0108621b5a31b5a2135a3,0x200e2c1c1c286a16b0157f4200d0fd780b56c089020b100094a52943e060015856112041404a1000015bcefc1de543c0f3bcef304e133de10bd61c070209501,0xe44350d680a0521000a42d089020a029081a1c27e16b58112041620012a4a10000009ec769d08382c701c2149ce609c264b4380882808020084010802608026,0x621b5ad00ca3001ad19460680406b703c0dad6b47f1b5a213405280f130ce36c6231c7078b451044f13c4f16900330c0420063013022344401004c1304c4498,0x7821001184820a02150505084010842409c270866137d01084210a02108438084030e0610043f2047f184280fc3f084210fde10ffe10842000c4260c4363442,0x3e30014010000b83f6fd811547e0f800000015010c001000fcc040849f6b4842108418c8d2249f2248b27e2427fe4210810b088200852348621c812102009304,0x2d5084a2dca02fbe0bdef70a4290840005c1ffbfef545515ad61584c4b93fffffe00158565ee5f80000000007fe007f49d27ff0001fffc00180c30000083403,0xa02fbe0beef7bdefa4e93bf83f707edfb6ffb06c17ffffffffffb946930ee5ba60db8fe3bb54212af70022a54497310214310cbdcb70986928c3ffa6ed08ee3,0x441544410842ffc410a18865ee5f8000000000052148420f801f7fdeb5ac2b0801f983ff0006130c000060d00fe30014010000b822054480010002b0acbdcb7,0x42100570285112a24108810884130c42187f810841188616a1df10848109a2108422dcac2ff0c6dee0100380fc2112842160ef3bfa254446147e25ad61584c2,0x3e10c7e100c7f007ff27c3f0fc3f084210fe3f0fffff84421090243b02108b72b0bfc31b7425096fc58108f63d9a26884210bff17f0210d0618842441a21fc62,0x1f18063afea317c621ffe31feff1dc7fffc63fffffffe100fc3f18fffffc3f0fc3f0fff118ff188c71fc7f1fc7f1]) (hintWords 512 56 [0xe87447140cc76331c8dc683b198c1ca26123545e2c128ac52261d2d9cc2e1f2d86046180c1b0d86c361b0d86c361b0d86c361b0d86c363f2246c1188c2423,0x92866487d0f87cfa1d3b1d8f263310743a1d0e876381d211084723391c8c2610cc5e44219087636778b078245b0ec68d4120f060da5c8ac823e1d0e9f23c23,0x2e0a050281389c50282c0a050272c09cb058964a0b0582c0a05058139604e281409cb083984be5d2d961c906723904a5672411ca5529411ca5127930743a12,0xc4ea72180f87cb65b9b96cb66d9b9e26e7336ce030183dcdcdb349b170b82e171b4da6d0c0626b349987a54712dc9c2e1f2d84a646d9887a526f0c4982e1f,0x38160b0231184a8823381d286741188ce7403996ce73d9c85c3e5b3c04a846d36d043d3f0c1b678170f9704c26a0098482413098493e094fe7d3d9e04a7618,0x369705c180c06293483916cb6730908ce472391ca8e2e171b4da23a306031452e170da6d391c8e47239048e472392211088442211088381c0e070a29c0e070,0xad566b157ab556a0522920502b24088ea95345d491751a853e9d4d2793ce472589c4e6170f96cde1ea61b4da170f972994b0c5283e1f399cce25b2d9c4da6d,0xadd46d417472391c8e475a6d01e0f0b85c2e1705c3eb70fab05d67b32d87365b258c8162b09f16a39b02289a4d5a57ebd5dae56d145028234b08140acd0223,0x93eaf031188c6ef76badd2e77218dc6e031b784add6db65aecc31])) n61_cfg n61_l7 n61_len7 rfl (by decide +kernel)
def n61_d8_2 := [[CM,DE,EN,EQ,FR,GF,GU,HL],[CM,DE,EN,EQ,FR,GF,GU],[AR,CM,DE,EQ,FR,GF,GU,HL],[AR,CM,DE,EQ,FR,GF,GU],[CM,DE,EQ,FR,GF,GT,GU,HL],[S,CM,DE,EQ,FR,GF,GU,HL],[CM,DE,EQ,FR,GF,HL,HW],[CM,DE,EQ,FP,FR,GF,GU,HL],[CM,DE,EQ,FP,GF,GU,HL],[CM,DE,EQ,FP,GF,GU],[AD,CM,DE,EQ,FR,GF,GU,HL],[AD,CM,DE,EQ,GF,GU,HL],[AD,CM,DE,EQ,GF,GU],[CM,DE,EQ,FR,GF,HL,HX],[CM,DF,EQ,FR,GF,GU],[CM,DE,EQ,ER,FR,GF,GU],[CM,DE,EL,EQ,FR,GF,GU],[BN,CM,DE,EQ,FR,GF,GU],[CM,CX,DE,EQ,FR,GF,GU],[CM,DE,EQ,FD,FR,GF,GU],[CM,DE,EQ,FR,GF,GU,HM],[CM,DE,EA,EQ,GC,GF,GU],[CM,DE,EA,EQ,FR,GF,GU,HT],[D,CM,DE,EA,EQ,FR,GF,GU],[CM,DE,EA,EQ,GF,GT,GU],[CM,DE,EA,EQ,GF,GU,HW],[BP,CM,DE,EQ,FR,GF,GU],[D,CM,DE,EQ,FR,GC,GF,GU],[M,CM,DE,EQ,FR,GF,GU],[CM,CR,DE,EQ,FR,GF,GU],[CM,DE,EQ,FR,GF,GU,GZ],[Z,CM,DE,EQ,FR,GF,GU,HT],[D,Z,CM,DE,EQ,FR,GF,GU],[K,Z,CM,DE,EQ,GF,GU],[CM,CU,DE,EQ,FR,GF,GU],[CM,DE,EQ,FR,GF,GU,HB],[D,AL,CM,DE,EQ,FR,GF,GU],[BR,CM,DE,EQ,FR,GF,GU],[BF,CM,EQ,FR,GF,GU],[D,CM,DE,EQ,FR,GF,GS,GU],[O,CM,DE,EQ,FR,GF,GU],[CM,CP,DE,EQ,FR,GF,GU],[CM,DE,EQ,FR,GF,GU,GW],[R,CM,DE,EQ,FR,GF,GU,HT],[D,R,CM,DE,EQ,FR,GF,GU],[CL,CM,DE,EQ,FR,GF,GU,HT],[BT,CM,DE,EQ,FR,GF,GU,HT],[BT,CM,DE,EQ,FR,GF,GU],[BG,CM,EQ,FR,GF,GU,HT],[BG,CM,EQ,FR,GF,GU],[D,CM,DE,EQ,FR,GF,HT],[CM,DE,EQ,FR,GF,GT,GU,HT],[S,CM,DE,EQ,FR,GF,GU,HT],[CM,DE,EQ,FQ,FR,GF,GU,HT],[AE,CM,DE,EQ,FR,GF,GU,HT],[T,CM,DE,EQ,FR,GF,GU,HT],[D,CM,CN,DE,EQ,FR,GF,GU],[CM,CN,DE,EQ,FR,GF,GU],[D,CK,CM,DE,EQ,FR,GF,GU],[D,CM,DE,EQ,FR,FS,GF,GU],[D,CM,DE,EQ,FO,FR,GF,GU],[D,CM,DE,EQ,FR,GF,GG,GU],[D,CM,DE,EQ,FR,GF,GT,GU],[D,S,CM,DE,EQ,FR,GF,GU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l8_2 : LevelN true n61_T 8 n61_d8_2 :=
  levelStep_fast (nl := 264) (nx := n61_x7) (hintZip n61_h 5663 (hintWords 32 102 [0xc9327e6325a907cc6027f637cd63430636318f9be937cc987fe61a4c33407f1ff46fc1b01d47f6e15817c5f502f700c66b1aca8aa26318d0318cd2188637cc6,0x22469890c7f104fd384fd3f87d3ffffe9c27e94a5296fe004d6bffb52e67f024945ffb1204952548126327b6edbb6ed936ea536b24e9358f6324d0340d83613f,0x486041a284ba004c6099e709de60802d0982008428fa3f8c7cdf31be6fc3e6198c30fc23f8c26799eb5ac2b098c637cc6f9bed00c238342a10940bdc031c54a,0x26a88a3f1344d00802208821085ff891f42d7ffafe847c3f5e82b0a0280e83a5bfaffbd0febfaf7842f584c1f8501304c130426087ef0fcc16ac01aada162041,0x341860001106807f180020001f07c068801d5023520006000800084860c421a19810842188626a04810840016e501598036e25080202308fb7ff10bf7f9e67,0x3e088c7188c71bc6f1046f1fc7f1b90031dc04dfc9725c802009f27c9f8fc9ffffe400102408422dc00000000004000109425bfb80f33cda068000003ff07f00,0x200c7f49930f83ff003ff018c6302268822a8fc1f00000200802008007cc000c031d6f518ae310ef718ef7bdef700c7f002e0b83f71dc77f8c7fbdef705ef7,0x31807fe0344c330cd188c71344d1044d1344d13188620070010c431004010c4310d1313e63188005d9765eff300030186084003f8c00c03002dc17680751800a,0xc03010ffe0cffd80f781d374cc375803741d374c60180c01800000060181e303e600003c198330d86c60781e0a6f9a101fc60c0300f98c330fe68407f1c318,0xc4000b72def730c05197e605ef71dc77ddef7bfcc6fefffbdfe6318c68de26f981b01897218df318000000300eedba84250c7fbfef152a246989067d9f803de,0x2e61947835ee3b8f7f318661fcd0d8fe3de2f7c1a26198668c46389a3789a26898c4310c3d988625c86218868989f318c4f1be6ddc63bdef7bdff7fde3734497,0x3f111003188046888211042208822088220a2227fe2110a52977ffeca5297a6e98a5297a6e98d036ca5294df37f2637cc6294a5294a5294a5294a5294a534065,0x3a0e804010000003a0e832a038e010c031b85818842108431e042b886218af718f1710842f886218b031e30210842bdef7144631463818f11f8a22147f1fc7f1,0x56f53fef43c0f53cef304e133de10be0b0c20110501004013040130401080210060f0c1411284a803e05004087ff05084a07fe03b8ee38847038e03b8ee,0x2c0b28090852749827099300c02208820080210042009820098200c2c182828fa16b0417f4200d0c1660b56c089020b100094b08143e0400182e015850140741,0x1416d98111c41658012d9410580130541304013a8e70e54ab1ce11284a80200500400c1300a4220a429081a1326016a58110841624012a4a1000000aacab2842,0x14a528e75294a5194f7a94a79cee3a8ef39ce751d509c26a39d41b06c1386c1b06c7b1ec739ce7b1eca38426b282a0a8270a82a085413042ab1c2e3a8e1684d6,0xc00000000000000ea3aa1384d473a9f07c1e77a9ff7cd4779ccf51de753cef3bde67a9ef6bd4a33daa63c4713d8a03d4a2bc0a33c0f33d4fca94f3bcea781ea,0x3ec000000000068000300006000010000000000001e000108420cffd80000000140600006318ccffd80000000180700006318c0000c000000000000000000000,0x3e31b1bf00ca3003e018c00601806fca3d0cbfffc63ffd9ffb01ff80f130ce3346231c591fc411fc7d1f44c400cc3013e41fc64613e401004f93e4f449f993ec,0x188587eb285612a0a1405615850140001583cb62100f97c92952b7e5ec7a1ef085ef085e07d9eb0fc2c0a021004200fc21d042008039787f30800317d8310d8c,0x12b0252002ca91952b000764d9204fc0949585614010142507fe847fff4ffe9ffc3ff877bdac635fd08f843ffff5fb7e7ab7f5f7fdff0681ff843fd40300ffe8,0x3ecfa0a8ffd089819f07c1f07c084000cfa0a807d080000006660ffc09fa7ff4a529fad295fd691fc695fdad4ad694a6c98da3f4a7e924096fe92c4958002d25,0xa5f94bffcf3f614acccf3304e60f8005003ff07fe0600a0f83e000000ccc1f9810c6150c4310c00108fa3ec420a8421084300c0318c63108600ac67e7fffd08,0x5094010e826084c6098c1684c9805a96044910589004a92840000401d04c1304e9384c929420000bf614acfb0acd7ca52ffffffd852b0befb7e0fb40c03005,0x635adab4ad2b0856b5ad695a62b8a48b27fe10ad0867d6b5a5605ade95bc29584a5294a0280a0280290a4290a429080c6318a529405281210a4c1304a5094a1,0xa92a76b1e86b5a5695952bfa6231c4b12c5312c5315c483190a429124291245933127f242946c588625b060594655806d5807b5fc6689c6789860218662006b,0xc6314a5280a5018c6334d0318cd330a2288ac28005294a5280c00000031be6318e6398c6300c0280a0014a0280c031806f80c6303e631805295631acab1946b,0x7a1ef7bf8c7bd94a5294a529e2619c668ee23c8e2589625896398e626200661809b20fe3214852148527c9f26624fe485294a5014050141b84365294a029406,0x185d04050941bfa11bfed3b4fc21fff5fb7f3fb7c1a06fe10ffffd7d631afe847c21d7dfffbc3f804a5188ac1886c294a328ca528065180a528ca3294a52b760,0x1804e81b48360d8360003e02ed29fa7fb4a5295ad3f4dbff5a47f1a57f6b52b5a5314da244c09f4b1256780b4952b025364d9204fc0d4ac001f92b2a46949585,0x8020080200800100021004c10800100020004ac2b369da5892b37bded852b133ca760d818028120f833307e60695256a5892b0000152548125014a561405,0x9f20fe32309f2008027c8b27a24fcc9f67d80000000000180601f858100406318ccffd8000006084cd000260002c00022000200002000026080250802600027,0xb5bd2b7852b0ed6b000625b0621b16b18d6d580651816b00c605b00c0157f1946d5e963d0d6bfad8bffd7e01e2619c668c4638b23f8823f8fa2b8988019860,0x260844208841104c2105a20044210442004a21040200581104c1105c710841c98421082b085695a56b5a5695ffeb18d7f5b5695ad715fe245c0810ad0862d2b,0xa568ba210842288a2e8ba269dc73884771dc771dc7138ff5085810842694ad108420c02d0882209425398ed10842394e5384261082610442088412882210422,0x602186d2006b18d6b5adbf5ad2b0856b5ad6d5afff5fe2bfae3f6c08b27dbff843f5ad6242d0e62d655b16b79d6f0e161139a5135a52b542129bfd3542128a5,0x621ad631ada2135ab1e86b5896d5956588c71f9e2d144f13c4f15c483193e223444290a4f9164fc49f390421b1621896c181651b5601b56c1b57f1b62719e26,0x4d87db81084217cbf29cc76884211ca729fe733442118421084210840100421144013040118421184211c42108421084210842108461084210842108421084b,0x606b4636b4426b5ac1e86d6b7e31b5bf689a26fcbf29e2619c6d8c46389e2289e2789e278b4801986023483f8c82208852149f27c9f893e720842134a568842,0xe7489381090b6306e6ac481a1a842105421884210d42021423e741d08fa2d84204dfffff421631a021fa3e8421e8fbc28f84421884c1886c6884310dad68065,0x3430847f18421084c10fc811fc610ffe10fd010fc3f084210fde10ffe108c6d421ad5ada94dbff5b47f1b56b5a5a96a5b16da246c0884398b4090b63129635b6,0x2127c21c7c21f84210903d0f421304da184c308423f8c21084200843f1847f204280fc3f0c0210843ff843f78463090410abe10802108481505410cc3308061,0x318090300e0380fc3f31086318c6318c63042624026204c1304c13043a09821318263040131201691811184161801298a10180168741304c171cc638726318c6,0x14840c6bfeb43d0ffa58c6bfa11fd683a0e87fd2c280a03a0eba150fa3507e41fc61f8501f87e108421cebef78c717a1ff7fdff7842f0ffff787042620424318,0x3ef0ffe176be358d0358d63d7d6f1c461f8fe419d4757ffffa8e756bfafa8e756bfaff55d528e75755d5755d538ee39ce73b8ee3b8ee3a9c7fa8faf8ce850ce3,0x3e8423e84210d405014210741d08ca27f7a1ff46108037f00a03f47fe818d1a18d3f4213ad04280a0290a74f18f4ffbd0f4bfef7842f08c61f8501487e108421,0x8fa1084210d4210741d089a2784200dfffff42003468680210b18d0847d080851f7a11ffa1e1440286890860d021a188420635890842188421054150862008,0x635fd08f8c7a087efffde1fc0294fd9f67c030687f18d082ffeb18d7f423e31ffff4fd21087e1d7f5f9ea7a9fdff7fc1a07fe10c0300ffe86a1084150542008,0x11ffa108421a8084e83a11f47fe8409bf087ff6210b18d031fd1f4202143d1f7851f0ebe5f97fa1fca32fc634237fdeb7b087fafe7f9fe7fad7f7f087ff06beb,0x84810c42188621886218c45fc86310c6218c422c8420c645916459164591648916418d6421063f908b22c8b22c8b22c8b2008421883f90686e86810d0818ca8,0x8b22c8b22c8b27c83200233108b2116b21178c6310593e45af0bc2febfac84598c6318c63196b3349021880231622096c2016521560235602197f2196721d66,0xb18d6b6ad2318c6b5ad6b5ad6b5a62b8a48b2109ffad6b4ad205ad6548fe91ad6b4ad2b4ad24084831ac842106327c8d2249f22c8b27e2427fe420c610ac8b,0x16b5fe2b8fdb022c9f6ffe84316b58903fb46b2afeb5acebfafeb10c6b18d7f5b5631ad6b5ad6b5ad6b8fe2422c9027feb5ad2b67d23580032ad6b5ad2b4ad2b,0x1380010bfb47f6ac081ac635b5adfb5ad4b5086adab4ffff8b63f6c08d27dbffa10c62c481890b6306c421802940d6cce79831802c6358c631fd6b4ad085ad6b,0xd4b5ad421a94ffeb18d6d6a5a95adbf8b5bffb6246c0884310860129035b339d20]) (hintWords 512 56 [0x1c860ea750c060ea180c2615c180c6271187c3616f96f5c9aaf86a356102412b71aad86ab0849f66ac1e0b02341a0d120adc05fefd7dbe5b6d77cbddeaf2b8,0x4120d0482b3d895f93cb61efd73cae517d93c861ae55caae4b2272392f7218fc2df6a6994ca34844240a0578811190ae2bb1c8871d8dc6612e18bc5548eeba,0x369b4da6d36a2e9a6d8c3f994190c86432190c99030180c08426131088736791c8e47239608e50e8749a4d6189c05d58193cd6672788bfdd2c15446aff3197,0x6714517a0391cc3c122dd01fecdcf9b91672391c91672369b4da6d0c060da6dcf13c9e6e2e1733a8ba8c68dcccce27aa119659c8e472391c8e4720922ce46d,0x2e170da12ac47604d31188da59c6884942d0501c8e472391c9168b391c8e472391c8e4723922ce55345c7202cfd027ca2514f944a25128944a29fa90984d1b,0x389c548da3187f46a36c16cb61239a78e67339a82ba738f35c3a1d0e8743b046b160e67339b543c122d9b7446d3d9b4da212814145a1ada89a88b36860306d,0x9078306d0f9702e23b4079f46f0c690dc6d0b87cb8de0f048daa6b3299ba630c06030180929c3018b248030a66e06030180c1c4e31f5236c24733987cb617,0xb87cb81836971457037a89c4180c07c31370bb843e120904b56214e085389c4e0873daa4e08752180c271396a0c51e6c1f0c170b81f2e6a3439dd3e9b4b69,0x5339830180c060e66d369b4da7b10a8944a2d308eeea2729b4301836970b86d369b4da6d369b43018391c8e47236ea4dc5c2e695177637390db713738c4218,0x51bac2e1f2d884425b39e80b6a138a85d4732d9c4e2a474848e6120916cb6a37404942e70916ce6170f96c25abd167c3cfdd5848da185318f4f78])) n61_cfg n61_l7 n61_len7 rfl (by decide +kernel)
def n61_d8_3 := [[BS,CM,DE,EQ,FR,GF,GU],[CM,DE,EJ,EQ,FR,GF,GU],[AP,CM,DE,EQ,FR,GF,GU],[P,CM,DE,EQ,FR,GF,GU],[CM,CQ,DE,EQ,FR,GF,GU],[CM,DH,EQ,FR,GF,GU],[CM,DE,EQ,EV,FR,GF,GU],[CM,DE,EG,EQ,FR,GF,GU],[CM,DE,EQ,FR,GF,GU,GX],[BU,CM,DE,EQ,FR,GF,GU],[CM,DE,EO,EQ,FR,GF,GU],[AS,CM,DE,EQ,FR,GF,GU],[CM,CO,DE,EQ,FR,GF,GU],[CM,DE,EQ,ES,FR,GF,GU],[CM,DE,EK,EQ,FR,GF,GU],[BV,CM,DE,EQ,FR,GF,GU],[BH,CM,EQ,FR,GF,GU],[CM,DE,EP,EQ,FR,GF,GU],[AT,CM,DE,EQ,FR,GF,GU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l8_3 : LevelN true n61_T 8 n61_d8_3 :=
  levelStep_fast (nl := 264) (nx := n61_x7) (hintZip n61_h 2061 (hintWords 32 102 [0x20d1084203180398ed10842030e0398e66880210042008400080c000c20084010840f9c420084c1084c10000008421000c108400084c1084c108471084c10842,0x108631886350c67d0c631004090c4010c63100608483d8ed3a1073b0ec3a10939cc83a18c68be212102609824a1026300832002cd85f388421098060040101b0,0xa879de77bc217ac3f0b0412a02c0b02108439787e70b56c0fd6c0b1000890c0818c605cc630011082679c277b0200b026080286218c6318c421884a1a812048,0x646088d11184613e4f933127ce41086c60062130606306c6006d6306d6306d89c678b0602306d200686216b6316c421815856112041405856302c62de77b0ef,0x6000060001930000038e000000000c0000001000000000000000000000000000421886c6306c1b182131a31b582131856318c88c7161e2d144f13c4f13c483,0x1c769c42381c701dc77341d00802000000741d0794071c0210840000000000003610688421000001cc7688421000001cc7334000180000800008000000000000,0x2b0ac2240828004a9083400002b79de77a1e079de779827099ef085eb0fc220a0200802608026080210843f787e70898263405039802880dffdac1098029407,0xa92a00000107b1da7420e0b1c0742127399074192d07c02420000000942006481064001fb03e7021885ac055b1080343f5e82d5b0224082c400252a4a170340,0xf130ce36c6231c4f1144113c4f13c5a400cc3011a41fc641104401004f93e4fc49f3910c431a02818840109435024090802128001a8fa7e86b5881204862008,0xc401004811a46105f1119f011bf29000f90dfd10df310ff390df2948000c4260c43630421886c6b40328c006806300180101adf8f436b5a31b58213005297c0,0xd63d8c9fffff294a5494a94ffe93241f37c09cdb3fcdbe427fe4200a0283e427ca529405283e427ca529405280c63189021884294852900521404310c431886,0x35f684a52fc012942679c2779820098260803f297ff4fd254953ffa7ff495254a4a92a52df813efb52c289222b1204b525481252a7f6cfcb62d9362a536b24e9,0x4010040008001000223e85afff5fd08f87ebd056140501294a50ebeb7e5ff7a1ff795ef085ff587ff0fc280fc25084210e5e1fe42d5803e5b42c4082243020,0x3cf0fe61f908c00080200000036426d9ffb000000c42199ffb000000c6319a4010a401180010400100001000010c0010c0010c0010e001080218840100400080,0x3eb62100684ab285ab6044810588004bb4943e06c01daf61585014003b4841a000015bf6f63d0f03fef3bcc1384cf7842f587616050100401304013040108421,0x369ded2c4fd8002520037654976d4b18248bec600054952000000ddb7665bec05be04dac93a4d63d8c9d8360603e000000483e03240036c00f581f9810c42d60,0x8d10842394e5398e62088621042208442888211044110422084401184111a40104211042010a211002110c2110c2111c710844c98421089f67d9f07c0c0301b,0x2fd85f3884d135a52b542129bffb5ca1144a294a568ba210842288a2e8ba2734ee71ce211dc771dc771c4e3fd42110826908d108426908dc0842108a5294e4,0x1a92b7e84251f4fd0dfa04811508425096a189721ad67d0241445431004152540122120f63b4e841cf63a4e8424e7320e8325a2f88484092228928408c9020c8,0x41404a12ade77fcef2a1e779def085ff587ff0fc412a025094210843f787e70b56c0b96d0b1020890c0f81a29425294a00884133ce13bcc1004c1304014350d,0x86a16b2957f423e1faf4158448]) (hintWords 512 56 [0x459c8e472391c8468b3908e1e23d83c4e472391c8e472391c8e472119c8e472390871d22872a04221d7e355021d763150210f87e430d77e2dddadd6629daec,0x31bdcb41231a9d4e6331bd952a9d89e0f0783c1e0f0783c1e222f43d9ede68d46a351a8d0c1c8e4180c280e418392831ea00c1c9e472391c8e472391c8248b,0xc060c66331e6cc663])) n61_cfg n61_l7 n61_len7 rfl (by decide +kernel)
def n61_d8 : List (List Nat) := ((n61_d8_0 ++ n61_d8_1) ++ (n61_d8_2 ++ n61_d8_3))
theorem n61_l8 : LevelN true n61_T 8 n61_d8 := (LevelN_append (LevelN_append n61_l8_0 n61_l8_1) (LevelN_append n61_l8_2 n61_l8_3))
def n61_x8 := toC16 n61_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len8 : 211 = n61_d8.length := by decide +kernel
def n61_d9 := [[CM,DE,DZ,EQ,FR,GF,GU],[CM,DZ,EQ,FR,GF,GU],[AZ,CM,DE,EQ,FR,GF,GU],[BI,CM,EQ,FR,GF,GU],[CB,CM,DE,EQ,FR,GF,GU],[CM,DE,EQ,FH,FR,GF,GU],[AH,CM,DE,EQ,FR,GF,GU],[BL,CM,DE,EQ,FR,GF,GU],[CG,CM,DE,EQ,FR,GF,GU],[CM,DE,EQ,FR,FY,GF,GU],[U,CM,DE,EQ,FR,GF,GU],[BO,CM,DE,EQ,FR,GF,GU],[CM,DE,EQ,FR,GF,GM,GU],[Q,CM,DE,EQ,FR,GF,GU],[CM,DE,EQ,FR,GF,GU,HL],[C,CM,DE,EQ,FR,GF,GU],[CM,DE,EQ,FK,FR,GF,GU],[BB,CM,DE,EQ,FR,GF,GU],[CM,DE,EQ,FR,FZ,GF,GU],[BD,CM,DE,EQ,FR,GF,GU],[CM,DE,EA,EQ,FR,GF,GU],[CM,DE,EQ,FR,GC,GF,GU],[Z,CM,DE,EQ,FR,GF,GU],[AL,CM,DE,EQ,FR,GF,GU],[CM,DE,EQ,FR,GF,GS,GU],[R,CM,DE,EQ,FR,GF,GU],[CM,DE,EQ,FR,GF,GU,HT],[D,CM,DE,EQ,FR,GF,GU],[CM,DE,EQ,FR,GF,GT,GU],[S,CM,DE,EQ,FR,GF,GU],[CM,DE,EQ,FR,GF,GU,HW],[K,CM,DE,EQ,FR,GF,GU],[CM,DE,EQ,FR,GF,GU,HX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l9 : LevelN true n61_T 9 n61_d9 :=
  levelStep_fast (nl := 211) (nx := n61_x8) (hintZip n61_h 3486 (hintWords 32 102 [0x26e3fdce3fdce3b8ee3b8ee3fcae738fff39ce3fdce3fdce3fdce3fdce3b8ee3b8ee3fdce3fdce3fdce3fdce71cdf57cca51cea328ca328ca7655f77d4e3baaa,0x1f7381f7381f738f9703eefbbffffddffbbffffddffbbffffddf77dce739dffbbff77ddfffebffd5d5fbbf5fd7f5fd7fff9d47542799a8e7543ff828e754f39,0x3ffce739cff3fcffff1284a803205004087ff05084a067203b8ee38847038e03b8ee3541f3004010000000c0301d5538ee07dce07dce0384e0384e0780e0140e,0x140aa81ffd6b507ff5ad41f7544507cb51381e014050541fad7f9aa9c0fbaaac82b507ffffe7d9f67d9ffffffffffffb39f7ebfafebfafb39afebfaff3fcfff9,0x3a671b2671b26e9ba6340d0360d8354d5ffcdf356bfad7e637cc61284af83e050040fffff5084a07fe054d535084a04d4054d53a82a01004000000ad6a0fd6b5,0x2b5038450144e078050141507eb5fe6aa703eeaab20ad410c7f10ffe18fff1f37e1f37e0e3170533b1e37cbff94dff7ff0fea18feb1afebf5ad7a6e9ba6e9ba6,0x3e6760a62e1c6f7ca62ffc6ad6b9338ce364dff984a12be0f81401035fd7d421281fd015354d42128135015354ea0a804010000003f5ad6b505540aa81fad41f,0xb51381ea83f5a83f5a83f9aa9c0fbaaac80a50431fc43ff863ffc43ff863ffc7fffff4dd374dd374dd374dd31a0681b06c1aa6afeb5f9ab5f98df31bf0f9bf0,0x2a0300c0c981f3004c133e5017c060040fffff6084c07ca5f015354d821301e2abc054d53a82a010040a80a02d41505415502aa07ff5ad41ffd6b507dd51141f,0x1c0fb8aa282a5014a5294bf014bf038a5014ae0140501405014a0dfffb294a5f80a5297e0014a0e9ba6294a5700a571720014a0e9ba6300c0280a02f80501405,0x4a128a5017e050040dfffb5084a014a5f815356d42128052ab2054d53d82a0100402d4050141505419502aa07ca507ca5038450144e014a0f94a0f94a0fe4aa,0x185614050300c043ff830a5600a5074dd330a5600a5074dd3180603005016a0282a0300c0f181f303f0f03f0f01cc280ac702b507ffe07ffe064ce038d9014a0,0x5f6944d2944d295a55144511545508a2537ff6fd451145f57d4228945294a731dae3944e164e7108e729ca731ccd1184e709c2289d5114451184617d42f9c45,0x1aa109402940799dbf388a2380a701e679b41803aa2289c000000c0300aa815383ed283ed280a5114050140507ca507ca507f253b81f714e5039c028bed28bed,0x3f0ffff0c7ff8fffe6f9bfffc3fffc31ffe3ffffdc6c99c6c9ba6e9ba6e9ba6e9ba6e9bff37cd587eb0360d8354d5354d5f9be6fffe6309a26b40502802037ff,0x26a9feb0ac2a0100400000080200aaaa0ffeaa07eb0708a0289c0f00a0282a0fc2a0fc2a0fe6aa703eeaab20ad415ac0b8718a6763f0c7ff8ffcbff18a6fffdf,0x35f51cead673e765c771dc739ce771dce71dc773bee7755d528e75755d57d4e3b8f55755d57d4771d425095007c0a00810ffe0a10940ffc0a9aa6a109409a80a,0x1c773baaea9473abaaeabaaeabea3b8eafb9c7fb9c771dc771dc7f39c72b9c7cb9ce71eaa71fea71cea3ab3ecf9473a9c7fb9c7fb9c771dc771dc72b9c7f3b5f,0x1c5294a771dce39cee3b9c771dce2b9c771ddd5754a39d5e538ee3d5455155d5755951dc751d47567d9f28e757ffffa8e757b39f38ee3fdce39cee39dc777dce,0x18038000003a0e832a038e0cb9c0cb9c071dc071dc0cb819738197380e71f2070320700ea3a9c7f39c7f39c771dc771ca5295473a9c576fffda8e7579ce3b8fe,0x27e9b0a5600a507a7e9b8199ba7907c1f03005003e00781f07c1e0541f0541e983f301d87614050300707ffffb0e7600a501dc771ce7395ce71dc03b8eee83a0,0xa5714a571725294a5ce739dfffb294a5f94a5296a5294a5feb5fce73fce4ac2b0be07ca06781f603ffffd852b3c0294bf2ffde07fde039850158e07bc0294be,0x3fffe739fe73f294bf294ae294a52b8a5297c52e4ae2b8a52d4a52fca5294a5294bf294bf2b8a5294ae294a5294a5294a5dff5b294a52f8a5294a5f9779ceca5,0x260ffbc0ffbc0730a02b1c0f780529733701d3c82a0f03e0a80a5294bf294a5294a52977ffeca5294bf294a52ef39d94a5294a52e739cefffd94a5294a52fcbf,0xa729f47fb45f17c451145517c42288451145f1685ff8be711585614050300c06bfafb0a5617e5297c0f4fd3614ac014a0f4f53f83e0600a000000f8340f4c1f,0x45294452944e73b27709c728aa228be2288a2fb4a2fb45f6944d2944d295a529445114ae109cdfe9ae739ce289df714a529fe76fcae3944e17cb93fce2288e7,0x355ffffffffffffffffffffd6bffffffff89a26b4a56b842737ff6bbee289ce294a53fced38847394e53fcff68be210842288a2f8be2ffc5f38bed28bed288a5,0x3fffff3f77ddfcfebffffffafffff97eed174effffff97fed175effffffffffffffafebffffffafebfafebfffbbf9d3b5ffe7fffffffffffffffffd6bfffd75f,0x422884c1145f17c59c8be717ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbbe5f97eeffbe5f97fe,0xa7282a0283e0280a2fb0a2fb04c130a513585639cc730a27158dffdbf6144517d8c1098c294bf61f276b8e5138593e4e2288e729d87c9f2d17c5f114451545f,0x339fe7226098d0140e2b0a2701bffb58213005297c03cced38847014e03ccf3683e01004000000f83e0f4c1f383ed283ed280a5139c0f94a0f94a0fe4a7703ee,0xbe294ae294ae294a5294a5294a5f94a5294bf294a52fcbbfff65294a5294bf2b8a52b8b92ef39d94a5294a52e739cfca5294b52ff7ffff65294a5294bfffff9,0x19f294a5f01806037ffed852b01f297c0dcfdb614ac014a0f4fd3d83e0600a000000f83e0f4c1f980a52b9850158e07bc0fefc0fefc0cedc076f20a83c0f82a0,0x452b4a56b84277ca51145f2b7ff6fdc2289c5294bf2b8e51385f2e4e7ffcff6fce2288e729ca7f9fff114451545f68bff17c42288451145f17c5ff8be711585,0x1ce694a2289cdfb9a529445]) (hintWords 512 56 [0x9b2c26ca6484d90c709b198a136230d84c1602fc3e135f2f578bb5d2e426b85bad96ab459ac962170b85c3e1f0f87960af572b43e130b85c2e170f87c2e17,0x1188cd4d66a9a846236a0783cd3691a5a2ac0bb40bc650b994ca5e0b85cbc6533198ca5e0b994cccf671782e173285c2e170baa82e170f87c3e1e0fb3598aa,0x7c3ddecf57a3cde4f175b5d9eb20f3c1de1e773b556d71188dd87511bac3cea5585dd2e873b99cae40f38dc41e70b81bede6eb71b6da6cb61aeac6bb519cb1,0xf1a6371a8cc60d2665ac5e2cb40f45628238988d0f1288c403d0f874342f0c8587a15098441d66824141a0a82820783d03811a603007f85dfcfd7e3edf4f9,0xf87a75390bce03d370f4da6b3499cca621e0f4c03d2f974b658f0714ae541e0f4a43d2893c9a4b24918783c1e0f05c3eb70fada45213487a411f8f05e3b1c,0xa307a8b3f11c9288f211b02874245d06808b9f87a7c8b91c41e2d89eafd3a1f0fa743e1f4e07c3e9c4e05c2e1e0fcf03e1e0fa6c2f3b0b88c3c1e1188c3cb8,0xaaa9d4ca6534a1ecda33299881eaa54ea41e34d44d2a4a805cd2a493d3cd2f533291874e5027941267a3083d4da652e95494f08e4b047988db2236087a9147,0xae0783c1e0f554df49a056eb41f0b85c2e1e0f0783c6f0b87cde1f0b87c2e1f0bd66b0e2ab8783c1e948783c6f90c68df1688c260af76a85c2e1f6287c2f56,0x7c3b1b6d60b85c3ec60f85c3d5c0f1c42567095982565090783c1e0b8483e12b23c02563b104ab81e0f584de1e37878df60af8783c1e0f1bebd5d378783c1e,0x63878e21e388783c1e0f1c6d368388482412ae0783c1e38d5aa271a752a8b410f0783c1e3885c3e710f85c3e170f85c3e170f0783c1e38c8a36718bc4a1506,0x7405cc6cb418783d4b0f3f1cecabc5deec1ebadd03c1ea1dcc3c2398079f6237308d9369af4bdf4e56407ae571b805edf6eb687ad15db65ae852eb51a5f2e4,0x34df2f61e0f1a6f4170b98c3c693198ef21e9b878d2fd])) n61_cfg n61_l8 n61_len8 rfl (by decide +kernel)
def n61_x9 := toC16 n61_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len9 : 33 = n61_d9.length := by decide +kernel
def n61_d10 := [[CM,DE,EQ,FR,GF,GU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l10 : LevelN true n61_T 10 n61_d10 :=
  levelStep_fast (nl := 33) (nx := n61_x9) (hintWords 256 64 [0x1e69ca691ec9c81e69c7c6691ec5c41e69c3c269c1c0bfbe1e17171e69176669bd17bc17bb17ba171eb9b81e69b7b669b5b4b3b2b1b0afaead17acabaa17]) n61_cfg n61_l9 n61_len9 rfl (by decide +kernel)
def n61_x10 := toC16 n61_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len10 : 1 = n61_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_L : LowN true n61_R n61_T 11 :=
  lowSearch n61_B n61_l10 (by decide +kernel)

def raw : Nat := 1075814881416600304
def wit : Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [1, 0]⟩, ⟨.not, [11]⟩, ⟨.not, [12]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [16, 9]⟩, ⟨.and, [17, 15]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n61_T) (V := 13) (p0 := 4) (p1 := 20) (p2 := 21) (p3 := 29)
    (by decide +kernel) (by decide +kernel) n61_B n61_L h hlt
end PEqualNP.Outside.V_meta_127435__k13
theorem PEqualNP.Outside.V_meta_127435__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1075814881416600304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1075814881416600304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127435__k13.upper, PEqualNP.Outside.V_meta_127435__k13.lower⟩
