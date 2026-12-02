import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127824__k13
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

def A : Nat := 0xcccccccc
def B : Nat := 0xffffcccc
def C : Nat := 0xf0000000f0
def D : Nat := 0xc0c00000c0c
def E : Nat := 0xa8a80000a0a0
def F : Nat := 0xa8a80000a8a8
def G : Nat := 0xaaaa0000aaaa
def H : Nat := 0xb8b80000b0b0
def I : Nat := 0xcccc0000cccc
def J : Nat := 0xeeee0000eeee
def K : Nat := 0xf0f00000f0f0
def L : Nat := 0xfafa0000fafa
def M : Nat := 0xfcfc0000fcfc
def N : Nat := 0xfeaa0000feaa
def O : Nat := 0xff000000ff00
def P : Nat := 0xffcc0000ffcc
def Q : Nat := 0xfff00000fff0
def R : Nat := 0xa000a000a000a
def S : Nat := 0xaa00aa00aa00aa
def T : Nat := 0xcc00cc00cc00cc
def U : Nat := 0xee00ee00ee00ee
def V : Nat := 0xf000f000f000f0
def X : Nat := 0xfc00fc00fc00fc
def Y : Nat := 0x20202020a0a0a0a
def Z : Nat := 0x2aa02aa02aa02aa
def AA : Nat := 0x2aa02aa0aaa0aaa
def AB : Nat := 0x300030003000300
def AC : Nat := 0xa0a0a0a0a0a0a0a
def AD : Nat := 0xc000c000c000c00
def AE : Nat := 0xc0c0c0c00000000
def AF : Nat := 0xc0c0c0c0c0c0c0c
def AG : Nat := 0xcae0cae0cae0cae
def AH : Nat := 0xe0e0e0e0e0e0e0e
def AI : Nat := 0xf000f000f000f00
def AJ : Nat := 0xf0c0f0c0f0c0f0c
def AK : Nat := 0xf0f04040f0f0404
def AL : Nat := 0xf0f0a0a0f0f0a0a
def AM : Nat := 0xf0f0c0c0f0f0c0c
def AN : Nat := 0xf0f0f000f0f0f00
def AO : Nat := 0xf0f0f0f00000000
def AP : Nat := 0x20f020f020f020f0
def AQ : Nat := 0x2200220022002200
def AR : Nat := 0x2222222222222222
def AS : Nat := 0x22222222eeeeeeee
def AT : Nat := 0x22aa22aa22aa22aa
def AU : Nat := 0x3030303030303030
def AV : Nat := 0x3232323232323232
def AW : Nat := 0x3300330033003300
def AX : Nat := 0x3322332233223322
def AY : Nat := 0x3330333033303330
def AZ : Nat := 0x3333222233332222
def BA : Nat := 0x3333303033333030
def BB : Nat := 0x33ff30f033ff30f0
def BC : Nat := 0x4444444444444444
def BD : Nat := 0x444444444c4c4c4c
def BE : Nat := 0x44cc44cc4ccc4ccc
def BF : Nat := 0x4c4c4c4c4c4c4c4c
def BG : Nat := 0x5050505050505050
def BH : Nat := 0x50f050f050f050f0
def BI : Nat := 0x5400540050005000
def BJ : Nat := 0x5400540054005400
def BK : Nat := 0x5454545450505050
def BL : Nat := 0x5454545454545454
def BM : Nat := 0x54fc54fc54fc54fc
def BN : Nat := 0x5500550055005500
def BO : Nat := 0x5500770055007700
def BP : Nat := 0x5550555055505550
def BQ : Nat := 0x5555444455554444
def BR : Nat := 0x5700570057005700
def BS : Nat := 0x5f005f005f005f00
def BT : Nat := 0x7474747470707070
def BU : Nat := 0x7700770077007700
def BV : Nat := 0x8800880088008800
def BW : Nat := 0x8888888888888888
def BX : Nat := 0x88aa88aa88aa88aa
def BY : Nat := 0x88cc88cc88cc88cc
def BZ : Nat := 0x8a8a8a8a8a8a8a8a
def CA : Nat := 0xa0a0a0a0a0a0a0a0
def CB : Nat := 0xa0aaa0aaa0aaa0aa
def CC : Nat := 0xa2a2a2a2a2a2a2a2
def CD : Nat := 0xa800a800a000a000
def CE : Nat := 0xa800a800a800a800
def CF : Nat := 0xa8a8a8a8a0a0a0a0
def CG : Nat := 0xa8a8a8a8a8a8a8a8
def CH : Nat := 0xa8fca8fca8fca8fc
def CI : Nat := 0xaa00aa00aa00aa00
def CJ : Nat := 0xaa0aaa0aaa0aaa0a
def CK : Nat := 0xaa88aa88aa88aa88
def CL : Nat := 0xaaa0aaa0aaa0aaa0
def CM : Nat := 0xaaaa00aaaaaa00aa
def CN : Nat := 0xaaaa2222aaaa2222
def CO : Nat := 0xaaaa8888aaaa8888
def CP : Nat := 0xaaaaa0a0aaaaa0a0
def CQ : Nat := 0xaaaaaaaaaaaaaaaa
def CR : Nat := 0xaaff88ccaaff88cc
def CS : Nat := 0xafaaafaaafaaafaa
def CT : Nat := 0xb0b0b0b0b0b0b0b0
def CU : Nat := 0xb8b8b8b8b0b0b0b0
def CV : Nat := 0xc0c0c0c0c0c0c0c0
def CW : Nat := 0xc0ccc0ccc0ccc0cc
def CX : Nat := 0xc0f0c0f0c0f0c0f0
def CY : Nat := 0xc4c4c4c4c4c4c4c4
def CZ : Nat := 0xc8c8c8c8c8c8c8c8
def DA : Nat := 0xcc00cc00c000c000
def DB : Nat := 0xcc00cc00cc00cc00
def DC : Nat := 0xcc00ee00cc00ee00
def DD : Nat := 0xcc00eeaacc00eeaa
def DE : Nat := 0xcc44cc44cc44cc44
def DF : Nat := 0xcccc00cccccc00cc
def DG : Nat := 0xcccc4444cccc4444
def DH : Nat := 0xcccc8888cccc8888
def DI : Nat := 0xccccc0c0ccccc0c0
def DJ : Nat := 0xcccccccc00000000
def DK : Nat := 0xccccccccc0c0c0c0
def DL : Nat := 0xcccccccccccccccc
def DM : Nat := 0xcccceeeecccceeee
def DN : Nat := 0xccccffccccccffcc
def DO : Nat := 0xcceecceecceeccee
def DP : Nat := 0xcececececececece
def DQ : Nat := 0xcf00cf00cf00cf00
def DR : Nat := 0xcfcccfcccfcccfcc
def DS : Nat := 0xd0d0d0d0d0d0d0d0
def DT : Nat := 0xdcdcdcdcdcdcdcdc
def DU : Nat := 0xdd00dd00dd00dd00
def DV : Nat := 0xddccddccddccddcc
def DW : Nat := 0xdddddddd00000000
def DX : Nat := 0xddddddddd0d0d0d0
def DY : Nat := 0xe0e0e0e0e0e0e0e0
def DZ : Nat := 0xeaeaeaeaeaeaeaea
def EA : Nat := 0xeca8eca8e0a0e0a0
def EB : Nat := 0xeca8eca8eca8eca8
def EC : Nat := 0xecececececececec
def ED : Nat := 0xee00ee00ee00ee00
def EE : Nat := 0xeecceecceecceecc
def EF : Nat := 0xeeeeeeee22222222
def EG : Nat := 0xeeeeeeeee0e0e0e0
def EH : Nat := 0xeeeeeeeeeeeeeeee
def EI : Nat := 0xf000f000f000f000
def EJ : Nat := 0xf0f0f000f0f0f000
def EK : Nat := 0xf0f0f0f0f0f0f0f0
def EL : Nat := 0xf0f0fafaf0f0fafa
def EM : Nat := 0xf0f0fcfcf0f0fcfc
def EN : Nat := 0xf0f0fff0f0f0fff0
def EO : Nat := 0xf0faf0faf0faf0fa
def EP : Nat := 0xf2f2f2f2f2f2f2f2
def EQ : Nat := 0xf300f300f300f300
def ER : Nat := 0xf3f0f3f0f3f0f3f0
def ES : Nat := 0xf4f4f4f4f4f4f4f4
def ET : Nat := 0xf500f500f500f500
def EU : Nat := 0xf5f0f5f0f5f0f5f0
def EV : Nat := 0xf7f0f7f0f7f0f7f0
def EW : Nat := 0xf8f8f8f8f8f8f8f8
def EX : Nat := 0xfaf0faf0faf0faf0
def EY : Nat := 0xfafafafafafafafa
def EZ : Nat := 0xfc00fc00f000f000
def FA : Nat := 0xfc00fc00fc00fc00
def FB : Nat := 0xfc54fc54fc54fc54
def FC : Nat := 0xfcf0fcf0fcf0fcf0
def FD : Nat := 0xfcfc4444f0f04040
def FE : Nat := 0xfcfc5454fcfc5454
def FF : Nat := 0xfcfcfcfc00000000
def FG : Nat := 0xfcfcfcfcf0f0f0f0
def FH : Nat := 0xfcfcfcfcfcfcfcfc
def FI : Nat := 0xfd00fd00f500f500
def FJ : Nat := 0xfe00fe00fa00fa00
def FK : Nat := 0xfeaafeaafaaafaaa
def FL : Nat := 0xfeaafeaafeaafeaa
def FM : Nat := 0xfefefefefafafafa
def FN : Nat := 0xff003300ff003300
def FO : Nat := 0xff005500ff005500
def FP : Nat := 0xff00cc00ff00cc00
def FQ : Nat := 0xff00f000ff00f000
def FR : Nat := 0xff00ff00ff00ff00
def FS : Nat := 0xff00fff0ff00fff0
def FT : Nat := 0xff0aff0aff0aff0a
def FU : Nat := 0xff22ff22ff22ff22
def FV : Nat := 0xff44ff44ff44ff44
def FW : Nat := 0xff88ff88ff88ff88
def FX : Nat := 0xffa0ffa0ffa0ffa0
def FY : Nat := 0xffaaffaaffaaffaa
def FZ : Nat := 0xffccffccffccffcc
def GA : Nat := 0xfff08880fff08880
def GB : Nat := 0xfff0fff0fff0fff0
def GC : Nat := 0xffff0000ffff0000
def GD : Nat := 0xffff00aaffff00aa
def GE : Nat := 0xffff0a0affff0a0a
def GF : Nat := 0xffff0c0cffff0c0c
def GG : Nat := 0xffff0f00ffff0f00
def GH : Nat := 0xffff2222ffff2222
def GI : Nat := 0xffff3300ffff3300
def GJ : Nat := 0xffff4444ffff4444
def GK : Nat := 0xffff4444ffff4c4c
def GM : Nat := 0xffff5400ffff5000
def GN : Nat := 0xffff5400ffff5400
def GO : Nat := 0xffff5454ffff5050
def GP : Nat := 0xffff5454ffff5454
def GQ : Nat := 0xffff5500ffff5500
def GR : Nat := 0xffff8888ffff8888
def GS : Nat := 0xffff88ccffff88cc
def GT : Nat := 0xffffaaaaffffaaaa
def GU : Nat := 0xffffcc00ffffcc00
def GV : Nat := 0xffffccccf0f0c0c0
def GW : Nat := 0xffffccccffffcccc
def GX : Nat := 0xfffff0f0fffff0f0
def GY : Nat := 0xfffff4f4fffff4f4
def GZ : Nat := 0xfffffc00fffffc00
def HA : Nat := 0xfffffcfcfffffcfc
def HB : Nat := 0xffffff00ffffff00
def HC : Nat := 0xfffffff0fffffff0
def HD : Nat := 0xffffffff00000000
def HE : Nat := 0xffffffff22222222
def HF : Nat := 0xfffffffff0f0f0f0
def n0_T : Nat := 0x6e6e6e6e6e6e6e6e
def n0_R : List Nat := [0,1,2]
def n0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t :=
  mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [2,4,8,32,64]
def n0_QM : List Nat := [1,16,0x80]
def n0_C16 := toC16 n0_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 0 7 5 3 8 0x1249 0x7fff n0_PM n0_QM n0_C16 [] := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_h : List Nat := []
def n0_d1 := [[CC,DL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l1 : LevelN true n0_T 1 n0_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n0_cfg (LevelN_nil true n0_T 0) rfl rfl (by decide +kernel)
def n0_x1 := toC16 n0_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len1 : 1 = n0_d1.length := by decide +kernel
def n0_d2 := [[CA,CQ,DL],[AC,CQ,DL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2 : LevelN true n0_T 2 n0_d2 :=
  levelStep_fast (nl := 1) (nx := n0_x1) (hintWords 2 512 [1]) n0_cfg n0_l1 n0_len1 rfl (by decide +kernel)
def n0_x2 := toC16 n0_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len2 : 2 = n0_d2.length := by decide +kernel
def n0_d3 := [[CQ,DL,EK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l3 : LevelN true n0_T 3 n0_d3 :=
  levelStep_fast (nl := 2) (nx := n0_x2) (hintWords 4 256 [0xe4]) n0_cfg n0_l2 n0_len2 rfl (by decide +kernel)
def n0_x3 := toC16 n0_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len3 : 1 = n0_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 4 :=
  lowSearch n0_B n0_l3 (by decide +kernel)
def n1_T : Nat := 0x2e2e2e2e2e2e2e2e
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := []
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by simp [n1_Z]
def n1_C : List (Nat × List (Nat × Nat × Nat)) := []
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t :=
  mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [2,4,8,32]
def n1_QM : List Nat := [1,16,64,0x80]
def n1_C16 := toC16 n1_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 0 0 15 4 4 16 0x1111 0xffff n1_PM n1_QM n1_C16 [] := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_h : List Nat := []
def n1_d2 := [[CQ,DL,EK]]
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
def n2_T : Nat := 0x1a1a1a1a1a1a1a1a
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := []
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by simp [n2_Z]
def n2_C : List (Nat × List (Nat × Nat × Nat)) := []
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t :=
  mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [2,8,16]
def n2_QM : List Nat := [1,4,32,64,0x80]
def n2_C16 := toC16 n2_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 0 0 31 3 5 32 0x421 0x7fff n2_PM n2_QM n2_C16 [] := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_h : List Nat := []
def n2_d1 := [[CQ,CT],[DZ,EK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l1 : LevelN true n2_T 1 n2_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n2_cfg (LevelN_nil true n2_T 0) rfl rfl (by decide +kernel)
def n2_x1 := toC16 n2_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len1 : 2 = n2_d1.length := by decide +kernel
def n2_d2 := [[CQ,EH,EK],[BC,CQ,EK],[CQ,CV,EK],[AU,CQ,EK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l2 : LevelN true n2_T 2 n2_d2 :=
  levelStep_fast (nl := 2) (nx := n2_x1) (hintWords 2 512 [2]) n2_cfg n2_l1 n2_len1 rfl (by decide +kernel)
def n2_x2 := toC16 n2_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len2 : 4 = n2_d2.length := by decide +kernel
def n2_d3 := [[CQ,DL,EK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3 : LevelN true n2_T 3 n2_d3 :=
  levelStep_fast (nl := 4) (nx := n2_x2) (hintWords 4 256 [0xe4]) n2_cfg n2_l2 n2_len2 rfl (by decide +kernel)
def n2_x3 := toC16 n2_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len3 : 1 = n2_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 4 :=
  lowSearch n2_B n2_l3 (by decide +kernel)
def n3_T : Nat := 0x1afa1afa1afa1afa
def n3_R : List Nat := [0,1,2,3]
def n3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_s0 : SliceProp true n3_R n3_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n3_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_s1 : SliceProp true n3_R n3_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n3_B n1_B n1_L (by decide +kernel)
def n3_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,3,[0,2,3],false)]
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by
  simp only [n3_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n3_s0
  · exact n3_s1
def n3_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t :=
  mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x800,0x1000]
def n3_QM : List Nat := [1,4,0x100,0x400,0x2000,0x4000,0x8000]
def n3_C16 := toC16 n3_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n3_PM n3_QM n3_C16 [] := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_h : List Nat := [0,1,2,3]
def n3_d4 := [[CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l4 : LevelN true n3_T 4 n3_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xe114]) n3_cfg (LevelN_nil true n3_T 3) rfl rfl (by decide +kernel)
def n3_x4 := toC16 n3_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len4 : 1 = n3_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 5 :=
  lowSearch n3_B n3_l4 (by decide +kernel)
def n4_T : Nat := 0x2eee2eee2eee2eee
def n4_R : List Nat := [0,1,2,3]
def n4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_s0 : SliceProp true n4_R n4_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n4_B n1_B n1_L (by decide +kernel)
def n4_Z : List SliceD := [(0xf0f0,3,[0,1,3],false)]
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by
  simp only [n4_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n4_s0
def n4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t :=
  mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000]
def n4_QM : List Nat := [1,16,0x100,0x1000,0x4000,0x8000]
def n4_C16 := toC16 n4_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n4_PM n4_QM n4_C16 [] := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_h : List Nat := [0]
def n4_d3 := [[CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l3 : LevelN true n4_T 3 n4_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n4_cfg (LevelN_nil true n4_T 2) rfl rfl (by decide +kernel)
def n4_x3 := toC16 n4_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len3 : 1 = n4_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 4 :=
  lowSearch n4_B n4_l3 (by decide +kernel)
def n5_T : Nat := 0x3e3e3e3e3e3e3e3e
def n5_R : List Nat := [0,1,2]
def n5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := []
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by simp [n5_Z]
def n5_C : List (Nat × List (Nat × Nat × Nat)) := []
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t :=
  mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [2,4,8,16,32]
def n5_QM : List Nat := [1,64,0x80]
def n5_C16 := toC16 n5_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 0 0 7 5 3 8 0x1249 0x7fff n5_PM n5_QM n5_C16 [] := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_h : List Nat := []
def n5_d1 := [[DL,EP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l1 : LevelN true n5_T 1 n5_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n5_cfg (LevelN_nil true n5_T 0) rfl rfl (by decide +kernel)
def n5_x1 := toC16 n5_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len1 : 1 = n5_d1.length := by decide +kernel
def n5_d2 := [[DL,EH,EK],[AC,DL,EK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l2 : LevelN true n5_T 2 n5_d2 :=
  levelStep_fast (nl := 1) (nx := n5_x1) (hintWords 2 512 [1]) n5_cfg n5_l1 n5_len1 rfl (by decide +kernel)
def n5_x2 := toC16 n5_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len2 : 2 = n5_d2.length := by decide +kernel
def n5_d3 := [[CQ,DL,EK]]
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
def n6_T : Nat := 0x3efe3efe3efe3efe
def n6_R : List Nat := [0,1,2,3]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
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
def n6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n6_QM : List Nat := [1,0x100,0x4000,0x8000]
def n6_C16 := toC16 n6_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 5 5 15 12 4 16 0x111111111111 0xffffffffffff n6_PM n6_QM n6_C16 [] := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_h : List Nat := [0,1,2,3,4]
def n6_d4 := [[CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l4 : LevelN true n6_T 4 n6_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x8d1000]) n6_cfg (LevelN_nil true n6_T 3) rfl rfl (by decide +kernel)
def n6_x4 := toC16 n6_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len4 : 1 = n6_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 5 :=
  lowSearch n6_B n6_l4 (by decide +kernel)
def n7_T : Nat := 0xefe0efe0efe0efe
def n7_R : List Nat := [0,1,2,3]
def n7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s0 : SliceProp true n7_R n7_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n7_B n1_B n1_L (by decide +kernel)
def n7_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by
  simp only [n7_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n7_s0
def n7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800]
def n7_QM : List Nat := [1,0x100,0x1000,0x2000,0x4000,0x8000]
def n7_C16 := toC16 n7_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n7_PM n7_QM n7_C16 [] := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_h : List Nat := [0]
def n7_d3 := [[CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l3 : LevelN true n7_T 3 n7_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n7_cfg (LevelN_nil true n7_T 2) rfl rfl (by decide +kernel)
def n7_x3 := toC16 n7_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len3 : 1 = n7_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 4 :=
  lowSearch n7_B n7_l3 (by decide +kernel)
def n8_T : Nat := 0x3ee03ee03ee03ee
def n8_R : List Nat := [0,1,2,3]
def n8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s0 : SliceProp true n8_R n8_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n8_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s1 : SliceProp true n8_R n8_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n8_B n5_B n5_L (by decide +kernel)
def n8_Z : List SliceD := [(0x3333,3,[0,3,2],false),(0xf0f,4,[0,1,3],false)]
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by
  simp only [n8_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n8_s0
  · exact n8_s1
def n8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[])]
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [2,4,8,32,64,0x80,0x100,0x200]
def n8_QM : List Nat := [1,16,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n8_C16 := toC16 n8_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n8_PM n8_QM n8_C16 [] := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_h : List Nat := [0,3,1,2]
def n8_d4 := [[CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l4 : LevelN true n8_T 4 n8_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xf090]) n8_cfg (LevelN_nil true n8_T 3) rfl rfl (by decide +kernel)
def n8_x4 := toC16 n8_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len4 : 1 = n8_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 5 :=
  lowSearch n8_B n8_l4 (by decide +kernel)
def n9_T : Nat := 0x3eeffee03eeffee
def n9_R : List Nat := [0,1,2,3,4]
def n9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,24,28),(3,0,8),(4,10,26)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s0 : SliceProp true n9_R n9_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n9_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s1 : SliceProp true n9_R n9_T (0x33333333,4,[0,3,2,4],false) :=
  mkSlice (w := 0) n9_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s2 : SliceProp true n9_R n9_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n9_B n7_B n7_L (by decide +kernel)
def n9_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0x33333333,4,[0,3,2,4],false),(0xf0f0f0f0,4,[0,1,3,4],false)]
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by
  simp only [n9_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n9_s0
  · exact n9_s1
  · exact n9_s2
def n9_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,1,2)]),(2,[]),(0,[(0,1,3)]),(0,[(0,2,3)]),(0,[(2,2,3)])]
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[],[1,2,3,5,6,7,8,9,10,11,12,13,14,15,17,18,19,21,22,23,24,25],[0,4,16,20,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [2,4,8,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x1000000,0x2000000]
def n9_QM : List Nat := [1,16,0x10000,0x100000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n9_C16 := toC16 n9_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 7 7 1023 22 10 1024 0x40100401004010040100401004010040100401004010040100401 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n9_PM n9_QM n9_C16 [] := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_h : List Nat := [0,1,3,2,4,5,6]
def n9_d5 := [[CQ,DL,EK,FR,GC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l5 : LevelN true n9_T 5 n9_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0xd5c680240]) n9_cfg (LevelN_nil true n9_T 4) rfl rfl (by decide +kernel)
def n9_x5 := toC16 n9_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len5 : 1 = n9_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 6 :=
  lowSearch n9_B n9_l5 (by decide +kernel)
def n10_T : Nat := 0x2e002e002e002e
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := []
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by simp [n10_Z]
def n10_C : List (Nat × List (Nat × Nat × Nat)) := []
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [2,4,8,32]
def n10_QM : List Nat := [1,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n10_C16 := toC16 n10_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n10_PM n10_QM n10_C16 [] := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_h : List Nat := []
def n10_d3 := [[CQ,DL,EK,FR]]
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
def n11_T : Nat := 0x1e1e1e1e1e1e1e1e
def n11_R : List Nat := [0,1,2]
def n11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
def n11_Z : List SliceD := []
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by simp [n11_Z]
def n11_C : List (Nat × List (Nat × Nat × Nat)) := []
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t :=
  mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [2,4,8,16]
def n11_QM : List Nat := [1,32,64,0x80]
def n11_C16 := toC16 n11_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 0 0 15 4 4 16 0x1111 0xffff n11_PM n11_QM n11_C16 [] := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_h : List Nat := []
def n11_d1 := [[EH,EK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l1 : LevelN true n11_T 1 n11_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n11_cfg (LevelN_nil true n11_T 0) rfl rfl (by decide +kernel)
def n11_x1 := toC16 n11_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len1 : 1 = n11_d1.length := by decide +kernel
def n11_d2 := [[CQ,EH,EK],[EH,EK],[AR,DL,EK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l2 : LevelN true n11_T 2 n11_d2 :=
  levelStep_fast (nl := 1) (nx := n11_x1) (hintWords 2 512 [0]) n11_cfg n11_l1 n11_len1 rfl (by decide +kernel)
def n11_x2 := toC16 n11_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len2 : 3 = n11_d2.length := by decide +kernel
def n11_d3 := [[CQ,DL,EK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l3 : LevelN true n11_T 3 n11_d3 :=
  levelStep_fast (nl := 3) (nx := n11_x2) (hintWords 8 170 [0x5458]) n11_cfg n11_l2 n11_len2 rfl (by decide +kernel)
def n11_x3 := toC16 n11_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len3 : 1 = n11_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 4 :=
  lowSearch n11_B n11_l3 (by decide +kernel)
def n12_T : Nat := 0x7fa07fa07fa07fa
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s0 : SliceProp true n12_R n12_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n12_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s1 : SliceProp true n12_R n12_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n12_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s2 : SliceProp true n12_R n12_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n12_B n0_B n0_L (by decide +kernel)
def n12_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,3,1],false)]
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n12_s0
  · exact n12_s1
  · exact n12_s2
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(0,[(1,0,2)]),(0,[(2,0,2),(1,1,3)]),(0,[(2,0,2)])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,8,16,32,64,0x80,0x100,0x200,0x400]
def n12_QM : List Nat := [1,4,0x800,0x1000,0x2000,0x4000,0x8000]
def n12_C16 := toC16 n12_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 6 6 127 9 7 128 0x102040810204081 0x7fffffffffffffff n12_PM n12_QM n12_C16 [] := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_h : List Nat := [0,1,2,4,3,5]
def n12_d3 := [[CQ,DL,EO,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3 : LevelN true n12_T 3 n12_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n12_cfg (LevelN_nil true n12_T 2) rfl rfl (by decide +kernel)
def n12_x3 := toC16 n12_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len3 : 1 = n12_d3.length := by decide +kernel
def n12_d4 := [[CI,CQ,DL,EK,FR],[CQ,DL,EK,FR,FY],[S,CQ,DL,EK,FR],[BN,CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l4 : LevelN true n12_T 4 n12_d4 :=
  levelStep_fast (nl := 1) (nx := n12_x3) (hintWords 8 170 [0x2a8c522d1]) n12_cfg n12_l3 n12_len3 rfl (by decide +kernel)
def n12_x4 := toC16 n12_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len4 : 4 = n12_d4.length := by decide +kernel
def n12_d5 := [[CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l5 : LevelN true n12_T 5 n12_d5 :=
  levelStep_fast (nl := 4) (nx := n12_x4) (hintWords 16 128 [0x2111110000009876000000121111]) n12_cfg n12_l4 n12_len4 rfl (by decide +kernel)
def n12_x5 := toC16 n12_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len5 : 1 = n12_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 6 :=
  lowSearch n12_B n12_l5 (by decide +kernel)
def n13_T : Nat := 0x2c2c2c2c2c2c2c2c
def n13_R : List Nat := [0,1,2]
def n13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := []
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by simp [n13_Z]
def n13_C : List (Nat × List (Nat × Nat × Nat)) := []
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [4,8,32]
def n13_QM : List Nat := [1,2,16,64,0x80]
def n13_C16 := toC16 n13_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 0 0 31 3 5 32 0x421 0x7fff n13_PM n13_QM n13_C16 [] := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_h : List Nat := []
def n13_d1 := [[DL,DY],[DT,EK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l1 : LevelN true n13_T 1 n13_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n13_cfg (LevelN_nil true n13_T 0) rfl rfl (by decide +kernel)
def n13_x1 := toC16 n13_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len1 : 2 = n13_d1.length := by decide +kernel
def n13_d2 := [[DL,EH,EK],[AR,DL,EK],[CA,DL,EK],[BG,DL,EK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l2 : LevelN true n13_T 2 n13_d2 :=
  levelStep_fast (nl := 2) (nx := n13_x1) (hintWords 2 512 [2]) n13_cfg n13_l1 n13_len1 rfl (by decide +kernel)
def n13_x2 := toC16 n13_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len2 : 4 = n13_d2.length := by decide +kernel
def n13_d3 := [[CQ,DL,EK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l3 : LevelN true n13_T 3 n13_d3 :=
  levelStep_fast (nl := 4) (nx := n13_x2) (hintWords 4 256 [0xe4]) n13_cfg n13_l2 n13_len2 rfl (by decide +kernel)
def n13_x3 := toC16 n13_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len3 : 1 = n13_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 4 :=
  lowSearch n13_B n13_l3 (by decide +kernel)
def n14_T : Nat := 0xacacacacacacacac
def n14_R : List Nat := [0,1,2]
def n14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := []
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by simp [n14_Z]
def n14_C : List (Nat × List (Nat × Nat × Nat)) := []
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [4,8,32,0x80]
def n14_QM : List Nat := [1,2,16,64]
def n14_C16 := toC16 n14_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 0 0 15 4 4 16 0x1111 0xffff n14_PM n14_QM n14_C16 [] := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_h : List Nat := []
def n14_d2 := [[CQ,DL,EK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l2 : LevelN true n14_T 2 n14_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n14_cfg (LevelN_nil true n14_T 1) rfl rfl (by decide +kernel)
def n14_x2 := toC16 n14_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len2 : 1 = n14_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 3 :=
  lowSearch n14_B n14_l2 (by decide +kernel)
def n15_T : Nat := 0xafc0afc0afc0afc
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s0 : SliceProp true n15_R n15_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n15_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s1 : SliceProp true n15_R n15_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n15_B n14_B n14_L (by decide +kernel)
def n15_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xf0f,3,[0,1,3],false)]
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n15_s0
  · exact n15_s1
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[],[2,3,4,5,6,7,9,11],[0,1,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [4,8,16,32,64,0x80,0x200,0x800]
def n15_QM : List Nat := [1,2,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n15_PM n15_QM n15_C16 [] := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_h : List Nat := [0,1,2,3]
def n15_d4 := [[CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l4 : LevelN true n15_T 4 n15_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xe050]) n15_cfg (LevelN_nil true n15_T 3) rfl rfl (by decide +kernel)
def n15_x4 := toC16 n15_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len4 : 1 = n15_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 5 :=
  lowSearch n15_B n15_l4 (by decide +kernel)
def n16_T : Nat := 0x3a803a803a803a8
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s0 : SliceProp true n16_R n16_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n16_B n11_B n11_L (by decide +kernel)
def n16_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n16_s0
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[],[3,5,7,8,9],[0,1,2,4,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [8,32,0x80,0x100,0x200]
def n16_QM : List Nat := [1,2,4,16,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n16_C16 := toC16 n16_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 4 4 2047 5 11 2048 0x100200400801 0x7fffffffffffff n16_PM n16_QM n16_C16 [] := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_h : List Nat := [0,1,2,3]
def n16_d4 := [[CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l4 : LevelN true n16_T 4 n16_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x3805]) n16_cfg (LevelN_nil true n16_T 3) rfl rfl (by decide +kernel)
def n16_x4 := toC16 n16_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len4 : 1 = n16_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 5 :=
  lowSearch n16_B n16_l4 (by decide +kernel)
def n17_T : Nat := 0x2cfc2cfc2cfc2cfc
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s0 : SliceProp true n17_R n17_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n17_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s1 : SliceProp true n17_R n17_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n17_B n0_B n0_L (by decide +kernel)
def n17_Z : List SliceD := [(0x5555,3,[1,2,3],false),(0xaaaa,4,[1,2,3],false)]
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n17_s0
  · exact n17_s1
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(0,1,2)]),(1,[(2,1,2)])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[],[2,3,4,5,6,7,10,11,13],[0,1,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [4,8,16,32,64,0x80,0x400,0x800,0x2000]
def n17_QM : List Nat := [1,2,0x100,0x200,0x1000,0x4000,0x8000]
def n17_C16 := toC16 n17_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n17_PM n17_QM n17_C16 [] := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_h : List Nat := [0,1,2,3]
def n17_d4 := [[CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l4 : LevelN true n17_T 4 n17_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xe114]) n17_cfg (LevelN_nil true n17_T 3) rfl rfl (by decide +kernel)
def n17_x4 := toC16 n17_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len4 : 1 = n17_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 5 :=
  lowSearch n17_B n17_l4 (by decide +kernel)
def n18_T : Nat := 0xa8aca8aca8aca8ac
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
def n18_Z : List SliceD := []
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by simp [n18_Z]
def n18_C : List (Nat × List (Nat × Nat × Nat)) := []
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [4,8,32,0x80,0x800,0x2000,0x8000]
def n18_QM : List Nat := [1,2,16,64,0x100,0x200,0x400,0x1000,0x4000]
def n18_C16 := toC16 n18_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n18_PM n18_QM n18_C16 [] := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_h : List Nat := []
def n18_d3 := [[CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l3 : LevelN true n18_T 3 n18_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n18_cfg (LevelN_nil true n18_T 2) rfl rfl (by decide +kernel)
def n18_x3 := toC16 n18_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len3 : 1 = n18_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 4 :=
  lowSearch n18_B n18_l3 (by decide +kernel)
def n19_T : Nat := 0x2828282828282828
def n19_R : List Nat := [0,1,2]
def n19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := []
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by simp [n19_Z]
def n19_C : List (Nat × List (Nat × Nat × Nat)) := []
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [8,32]
def n19_QM : List Nat := [1,2,4,16,64,0x80]
def n19_C16 := toC16 n19_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 0 0 63 2 6 64 65 0xfff n19_PM n19_QM n19_C16 [] := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_h : List Nat := []
def n19_d1 := [[BW,CA],[AC,AR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l1 : LevelN true n19_T 1 n19_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n19_cfg (LevelN_nil true n19_T 0) rfl rfl (by decide +kernel)
def n19_x1 := toC16 n19_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len1 : 2 = n19_d1.length := by decide +kernel
def n19_d2 := [[BW,CQ,EK],[AC,CQ,DL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l2 : LevelN true n19_T 2 n19_d2 :=
  levelStep_fast (nl := 2) (nx := n19_x1) (hintWords 2 512 [2]) n19_cfg n19_l1 n19_len1 rfl (by decide +kernel)
def n19_x2 := toC16 n19_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len2 : 2 = n19_d2.length := by decide +kernel
def n19_d3 := [[CQ,DL,EK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l3 : LevelN true n19_T 3 n19_d3 :=
  levelStep_fast (nl := 2) (nx := n19_x2) (hintWords 4 256 [0x6c]) n19_cfg n19_l2 n19_len2 rfl (by decide +kernel)
def n19_x3 := toC16 n19_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len3 : 1 = n19_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 4 :=
  lowSearch n19_B n19_l3 (by decide +kernel)
def n20_T : Nat := 0xee00ee00ee00ee0
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s0 : SliceProp true n20_R n20_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n20_B n19_B n19_L (by decide +kernel)
def n20_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n20_s0
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[],[5,6,7,9,10,11],[0,1,2,3,4,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [32,64,0x80,0x200,0x400,0x800]
def n20_QM : List Nat := [1,2,4,8,16,0x100,0x1000,0x2000,0x4000,0x8000]
def n20_C16 := toC16 n20_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n20_PM n20_QM n20_C16 [] := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_h : List Nat := [0]
def n20_d4 := [[CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l4 : LevelN true n20_T 4 n20_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n20_cfg (LevelN_nil true n20_T 3) rfl rfl (by decide +kernel)
def n20_x4 := toC16 n20_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len4 : 1 = n20_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 5 :=
  lowSearch n20_B n20_l4 (by decide +kernel)
def n21_T : Nat := 0xbcbcbcbcbcbcbcbc
def n21_R : List Nat := [0,1,2]
def n21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
def n21_Z : List SliceD := []
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by simp [n21_Z]
def n21_C : List (Nat × List (Nat × Nat × Nat)) := []
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [4,8,16,32,0x80]
def n21_QM : List Nat := [1,2,64]
def n21_C16 := toC16 n21_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 0 0 7 5 3 8 0x1249 0x7fff n21_PM n21_QM n21_C16 [] := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_h : List Nat := []
def n21_d1 := [[BF,EK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l1 : LevelN true n21_T 1 n21_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n21_cfg (LevelN_nil true n21_T 0) rfl rfl (by decide +kernel)
def n21_x1 := toC16 n21_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len1 : 1 = n21_d1.length := by decide +kernel
def n21_d2 := [[BW,DL,EK],[BC,DL,EK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l2 : LevelN true n21_T 2 n21_d2 :=
  levelStep_fast (nl := 1) (nx := n21_x1) (hintWords 2 512 [1]) n21_cfg n21_l1 n21_len1 rfl (by decide +kernel)
def n21_x2 := toC16 n21_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len2 : 2 = n21_d2.length := by decide +kernel
def n21_d3 := [[CQ,DL,EK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l3 : LevelN true n21_T 3 n21_d3 :=
  levelStep_fast (nl := 2) (nx := n21_x2) (hintWords 4 256 [0xe4]) n21_cfg n21_l2 n21_len2 rfl (by decide +kernel)
def n21_x3 := toC16 n21_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len3 : 1 = n21_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 4 :=
  lowSearch n21_B n21_l3 (by decide +kernel)
def n22_T : Nat := 0x8aa08aa08aa08aa0
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,13,15),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s0 : SliceProp true n22_R n22_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n22_B n21_B n21_L (by decide +kernel)
def n22_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n22_s0
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[],[5,7,9,11,15],[0,1,2,3,4,6,8,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [32,0x80,0x200,0x800,0x8000]
def n22_QM : List Nat := [1,2,4,8,16,64,0x100,0x400,0x1000,0x2000,0x4000]
def n22_C16 := toC16 n22_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n22_PM n22_QM n22_C16 [] := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_h : List Nat := [0,1,2,3,4]
def n22_d4 := [[CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l4 : LevelN true n22_T 4 n22_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23440000]) n22_cfg (LevelN_nil true n22_T 3) rfl rfl (by decide +kernel)
def n22_x4 := toC16 n22_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len4 : 1 = n22_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 5 :=
  lowSearch n22_B n22_l4 (by decide +kernel)
def n23_T : Nat := 0xa8fcfc00a8fcfc00
def n23_R : List Nat := [0,1,2,3,4]
def n23_E : List (Nat × Nat × Nat) := [(0,26,27),(1,8,10),(2,8,12),(3,2,10),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s0 : SliceProp true n23_R n23_T (0x33333333,5,[2,0,3,4],false) :=
  mkSlice (w := 0) n23_B n22_B n22_L (by decide +kernel)
def n23_Z : List SliceD := [(0x33333333,5,[2,0,3,4],false)]
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n23_s0
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(3,1,3)])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[],[10,11,12,13,14,15,18,19,20,21,22,23,27,29,31],[0,1,2,3,4,5,6,7,8,9,16,17,24,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x8000000,0x20000000,0x80000000]
def n23_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x100,0x200,0x10000,0x20000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def n23_C16 := toC16 n23_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 5 5 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n23_PM n23_QM n23_C16 [] := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_h : List Nat := [0,1,2,3,4]
def n23_d5 := [[CQ,DL,EK,FR,GC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5 : LevelN true n23_T 5 n23_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x8d1]) n23_cfg (LevelN_nil true n23_T 4) rfl rfl (by decide +kernel)
def n23_x5 := toC16 n23_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len5 : 1 = n23_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 6 :=
  lowSearch n23_B n23_l5 (by decide +kernel)
def n24_T : Nat := 0x8282828282828282
def n24_R : List Nat := [0,1,2]
def n24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
def n24_Z : List SliceD := []
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by simp [n24_Z]
def n24_C : List (Nat × List (Nat × Nat × Nat)) := []
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[[],[1]],[1,7],[0,2,3,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [2,0x80]
def n24_QM : List Nat := [1,4,8,16,32,64]
def n24_C16 := toC16 n24_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 0 0 63 2 6 64 65 0xfff n24_PM n24_QM n24_C16 [] := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_h : List Nat := []
def n24_d1 := [[AC,BW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l1 : LevelN true n24_T 1 n24_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n24_cfg (LevelN_nil true n24_T 0) rfl rfl (by decide +kernel)
def n24_x1 := toC16 n24_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len1 : 1 = n24_d1.length := by decide +kernel
def n24_d2 := [[BW,CQ,EK],[AC,CQ,DL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l2 : LevelN true n24_T 2 n24_d2 :=
  levelStep_fast (nl := 1) (nx := n24_x1) (hintWords 2 512 [0]) n24_cfg n24_l1 n24_len1 rfl (by decide +kernel)
def n24_x2 := toC16 n24_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len2 : 2 = n24_d2.length := by decide +kernel
def n24_d3 := [[CQ,DL,EK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l3 : LevelN true n24_T 3 n24_d3 :=
  levelStep_fast (nl := 2) (nx := n24_x2) (hintWords 4 256 [0x6c]) n24_cfg n24_l2 n24_len2 rfl (by decide +kernel)
def n24_x3 := toC16 n24_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len3 : 1 = n24_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 4 :=
  lowSearch n24_B n24_l3 (by decide +kernel)
def n25_T : Nat := 0x82aa82aa82aa82aa
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,9,13),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s0 : SliceProp true n25_R n25_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n25_B n24_B n24_L (by decide +kernel)
def n25_Z : List SliceD := [(0xff00,4,[0,1,2],false)]
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n25_s0
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[],[1,3,5,7,9,15],[0,2,4,6,8,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [2,8,32,0x80,0x200,0x8000]
def n25_QM : List Nat := [1,4,16,64,0x100,0x400,0x800,0x1000,0x2000,0x4000]
def n25_C16 := toC16 n25_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 5 5 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n25_PM n25_QM n25_C16 [] := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_h : List Nat := [4,0,1,2,3]
def n25_d4 := [[CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4 : LevelN true n25_T 4 n25_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x24924688]) n25_cfg (LevelN_nil true n25_T 3) rfl rfl (by decide +kernel)
def n25_x4 := toC16 n25_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len4 : 1 = n25_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 5 :=
  lowSearch n25_B n25_l4 (by decide +kernel)
def n26_T : Nat := 0x19f019f019f019f0
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s0 : SliceProp true n26_R n26_T (0x5555,3,[2,3,1],false) :=
  mkSlice (w := 0) n26_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s1 : SliceProp true n26_R n26_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n26_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s2 : SliceProp true n26_R n26_T (0x3333,3,[2,3,0],false) :=
  mkSlice (w := 0) n26_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s3 : SliceProp true n26_R n26_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n26_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s4 : SliceProp true n26_R n26_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n26_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s5 : SliceProp true n26_R n26_T (0xff00,4,[2,0,1],true) :=
  mkSlice (w := 8) n26_B n21_B n21_L (by decide +kernel)
def n26_Z : List SliceD := [(0x5555,3,[2,3,1],false),(0xaaaa,4,[1,2,3],false),(0x3333,3,[2,3,0],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[3,0,1],false),(0xff00,4,[2,0,1],true)]
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n26_s0
  · exact n26_s1
  · exact n26_s2
  · exact n26_s3
  · exact n26_s4
  · exact n26_s5
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(5,[]),(2,[]),(1,[]),(3,[]),(1,[(1,0,1)]),(4,[]),(1,[(3,0,2),(1,1,3)]),(1,[(3,0,2)]),(5,[(3,0,2)]),(5,[(3,0,1)]),(3,[(0,0,2)]),(4,[(0,0,1)]),(4,[(2,0,2)])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[[],[0]],[4,5,6,7,8,11,12],[0,1,2,3,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [16,32,64,0x80,0x100,0x800,0x1000]
def n26_QM : List Nat := [1,2,4,8,0x200,0x400,0x2000,0x4000,0x8000]
def n26_C16 := toC16 n26_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 14 14 511 7 9 512 0x40201008040201 0x7fffffffffffffff n26_PM n26_QM n26_C16 [] := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_h : List Nat := [1,0,3,4,2,6,8,11,10,12,7,5,9,13]
def n26_d3 := [[CQ,DL,EV,FR],[CI,DL,EK,EQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l3 : LevelN true n26_T 3 n26_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [7]) n26_cfg (LevelN_nil true n26_T 2) rfl rfl (by decide +kernel)
def n26_x3 := toC16 n26_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len3 : 2 = n26_d3.length := by decide +kernel
def n26_d4 := [[CQ,DL,EK,EW,FR],[BU,CQ,DL,EK,FR],[CQ,DL,EK,EQ,FR],[AC,CQ,DB,EK,FR],[AC,AW,CQ,EK,FR],[CQ,DL,EK,EX,FR],[AT,CQ,DB,EK,FR],[CI,DL,EK,EX,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4 : LevelN true n26_T 4 n26_d4 :=
  levelStep_fast (nl := 2) (nx := n26_x3) (hintWords 32 102 [0x2214882f1010670425]) n26_cfg n26_l3 n26_len3 rfl (by decide +kernel)
def n26_x4 := toC16 n26_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len4 : 8 = n26_d4.length := by decide +kernel
def n26_d5 := [[BW,CQ,DL,EK,FR],[AC,CQ,DL,EK,FR],[CI,CQ,DL,EK,FR],[CI,DL,EK,FR],[AW,CQ,EK,FR],[AI,CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5 : LevelN true n26_T 5 n26_d5 :=
  levelStep_fast (nl := 8) (nx := n26_x4) (hintWords 32 102 [0x884102108421084215e56c08c2c0541c02c0108c200040300c0300c0101813008040000a54a2300c000007800403008040000410c0000c4078020301c010000,0x42130421084c10888410063004210842108428921a12048421084]) n26_cfg n26_l4 n26_len4 rfl (by decide +kernel)
def n26_x5 := toC16 n26_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len5 : 6 = n26_d5.length := by decide +kernel
def n26_d6 := [[CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6 : LevelN true n26_T 6 n26_d6 :=
  levelStep_fast (nl := 6) (nx := n26_x5) (hintWords 32 102 [0x9842691021bd89521b03086301bc661906e]) n26_cfg n26_l5 n26_len5 rfl (by decide +kernel)
def n26_x6 := toC16 n26_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len6 : 1 = n26_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 7 :=
  lowSearch n26_B n26_l6 (by decide +kernel)
def n27_T : Nat := 0xacf0acf0acf0acf0
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n27_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s1 : SliceProp true n27_R n27_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n27_B n14_B n14_L (by decide +kernel)
def n27_Z : List SliceD := [(0xcccc,4,[0,2,3],false),(0xff00,3,[0,1,2],false)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n27_s0
  · exact n27_s1
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[(3,0,1)]),(1,[]),(0,[])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[],[4,5,6,7,10,11,13,15],[0,1,2,3,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [16,32,64,0x80,0x400,0x800,0x2000,0x8000]
def n27_QM : List Nat := [1,2,4,8,0x100,0x200,0x1000,0x4000]
def n27_C16 := toC16 n27_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n27_PM n27_QM n27_C16 [] := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_h : List Nat := [2,3,0,1]
def n27_d4 := [[CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4 : LevelN true n27_T 4 n27_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xafa4]) n27_cfg (LevelN_nil true n27_T 3) rfl rfl (by decide +kernel)
def n27_x4 := toC16 n27_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len4 : 1 = n27_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 5 :=
  lowSearch n27_B n27_l4 (by decide +kernel)
def n28_T : Nat := 0x2ee02ee02ee02ee
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := []
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by simp [n28_Z]
def n28_C : List (Nat × List (Nat × Nat × Nat)) := []
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [2,4,8,32,64,0x80,0x200]
def n28_QM : List Nat := [1,16,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n28_C16 := toC16 n28_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n28_PM n28_QM n28_C16 [] := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_h : List Nat := []
def n28_d3 := [[CQ,DL,EK,FR]]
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
def n29_T : Nat := 0x2fe02fe02fe02fe
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s0 : SliceProp true n29_R n29_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n29_B n1_B n1_L (by decide +kernel)
def n29_Z : List SliceD := [(0x3333,3,[0,2,3],false)]
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n29_s0
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [2,4,8,16,32,64,0x80,0x200]
def n29_QM : List Nat := [1,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n29_C16 := toC16 n29_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n29_PM n29_QM n29_C16 [] := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_h : List Nat := [0]
def n29_d3 := [[CQ,DL,EK,FR]]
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
def n30_T : Nat := 0x2effee002effee
def n30_R : List Nat := [0,1,2,3,4]
def n30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,18,22),(3,0,8),(4,6,22)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s0 : SliceProp true n30_R n30_T (0x55555555,4,[1,3,2,4],false) :=
  mkSlice (w := 0) n30_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s1 : SliceProp true n30_R n30_T (0x3030303,3,[0,3,4],false) :=
  mkSlice (w := 0) n30_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s2 : SliceProp true n30_R n30_T (0xf0f0f0f,4,[0,1,3,4],false) :=
  mkSlice (w := 0) n30_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s3 : SliceProp true n30_R n30_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n30_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s4 : SliceProp true n30_R n30_T (0xff00ff,4,[0,1,2,4],false) :=
  mkSlice (w := 0) n30_B n4_B n4_L (by decide +kernel)
def n30_Z : List SliceD := [(0x55555555,4,[1,3,2,4],false),(0x3030303,3,[0,3,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff,4,[0,1,2,4],false)]
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n30_s0
  · exact n30_s1
  · exact n30_s2
  · exact n30_s3
  · exact n30_s4
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(4,[]),(2,[]),(3,[])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[],[1,2,3,5,6,7,8,9,10,11,12,13,14,15,17,18,19,21],[0,4,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [2,4,8,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000]
def n30_QM : List Nat := [1,16,0x10000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n30_C16 := toC16 n30_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 5 5 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n30_PM n30_QM n30_C16 [] := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_h : List Nat := [2,3,4,1,0]
def n30_d5 := [[CQ,DL,EK,FR,GC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l5 : LevelN true n30_T 5 n30_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x8dc4a3288]) n30_cfg (LevelN_nil true n30_T 4) rfl rfl (by decide +kernel)
def n30_x5 := toC16 n30_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len5 : 1 = n30_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 6 :=
  lowSearch n30_B n30_l5 (by decide +kernel)
def n31_T : Nat := 0x1bfc1bfc1bfc1bfc
def n31_R : List Nat := [0,1,2,3]
def n31_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s0 : SliceProp true n31_R n31_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n31_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s1 : SliceProp true n31_R n31_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n31_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s2 : SliceProp true n31_R n31_T (0x3333,4,[2,3,0],false) :=
  mkSlice (w := 0) n31_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s3 : SliceProp true n31_R n31_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n31_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s4 : SliceProp true n31_R n31_T (0xff00,3,[2,1,0],true) :=
  mkSlice (w := 8) n31_B n14_B n14_L (by decide +kernel)
def n31_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[2,3,0],false),(0xf0f,4,[0,1,3],false),(0xff00,3,[2,1,0],true)]
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n31_s0
  · exact n31_s1
  · exact n31_s2
  · exact n31_s3
  · exact n31_s4
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(2,[]),(0,[]),(1,[]),(3,[]),(2,[(0,1,2)]),(3,[(0,0,2)]),(2,[(2,1,2)]),(3,[(3,0,2)]),(1,[(1,0,1)]),(0,[(1,0,1)]),(2,[(2,0,2)]),(2,[(0,0,2)]),(1,[(1,0,2)]),(0,[(1,0,2)])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[[]],[2,3,4,5,6,7,8,9,11,12],[0,1,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [4,8,16,32,64,0x80,0x100,0x200,0x800,0x1000]
def n31_QM : List Nat := [1,2,0x400,0x2000,0x4000,0x8000]
def n31_C16 := toC16 n31_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 15 15 63 10 6 64 0x41041041041041 0xfffffffffffffff n31_PM n31_QM n31_C16 [] := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_h : List Nat := [0,2,3,1,4,5,7,6,8,10,14,11,12,9,13]
def n31_d3 := [[BM,DL,EK,FR],[CH,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l3 : LevelN true n31_T 3 n31_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n31_cfg (LevelN_nil true n31_T 2) rfl rfl (by decide +kernel)
def n31_x3 := toC16 n31_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len3 : 2 = n31_d3.length := by decide +kernel
def n31_d4 := [[CI,DL,EK,FH,FR],[AW,CI,DL,EK,FR],[AI,CI,DL,EK,FR],[BN,DL,EK,FH,FR],[AW,BN,DL,EK,FR],[AI,BN,DL,EK,FR],[CG,DL,EK,FH,FR],[BL,DL,EK,FH,FR],[AW,CQ,EK,FH,FR],[AI,CQ,DL,FH,FR],[CQ,DL,EK,FA,FR],[AB,CQ,DL,EK,FR],[AJ,CQ,DL,EK,FR],[CQ,DL,EK,ER,FR],[AY,CQ,DL,EK,FR],[CQ,DL,DR,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l4 : LevelN true n31_T 4 n31_d4 :=
  levelStep_fast (nl := 2) (nx := n31_x3) (hintWords 32 102 [0x10c620018b80de2]) n31_cfg n31_l3 n31_len3 rfl (by decide +kernel)
def n31_x4 := toC16 n31_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len4 : 16 = n31_d4.length := by decide +kernel
def n31_d5 := [[CI,DL,EK,FR],[BN,DL,EK,FR],[CQ,DL,EK,FH,FR],[CQ,DL,EK,FR,FZ],[AW,CQ,DL,EK,FR],[CQ,DL,EK,FR,GB],[AI,CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l5 : LevelN true n31_T 5 n31_d5 :=
  levelStep_fast (nl := 16) (nx := n31_x4) (hintWords 32 102 [0x360010010000118060008020002dd0019c1021b84812042193c7618862a894a0a6800226001d0791c4210c6318c6718cf1000d0000a62bca3108421084510845,0x401098a44840003af04431880001000013a000460180020080073801004379c02126b840004318800]) n31_cfg n31_l4 n31_len4 rfl (by decide +kernel)
def n31_x5 := toC16 n31_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len5 : 7 = n31_d5.length := by decide +kernel
def n31_d6 := [[CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l6 : LevelN true n31_T 6 n31_d6 :=
  levelStep_fast (nl := 7) (nx := n31_x5) (hintWords 32 102 [0x2a4a1261904818860310de21886208861]) n31_cfg n31_l5 n31_len5 rfl (by decide +kernel)
def n31_x6 := toC16 n31_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len6 : 1 = n31_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 7 :=
  lowSearch n31_B n31_l6 (by decide +kernel)
def n32_T : Nat := 0x7ac07ac07ac07ac
def n32_R : List Nat := [0,1,2,3]
def n32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s0 : SliceProp true n32_R n32_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n32_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s1 : SliceProp true n32_R n32_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n32_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s2 : SliceProp true n32_R n32_T (0xcccc,3,[3,2,0],true) :=
  mkSlice (w := 2) n32_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s3 : SliceProp true n32_R n32_T (0xf0f,4,[1,3,0],false) :=
  mkSlice (w := 0) n32_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s4 : SliceProp true n32_R n32_T (0xff,3,[0,1,2],false) :=
  mkSlice (w := 0) n32_B n14_B n14_L (by decide +kernel)
def n32_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false),(0xcccc,3,[3,2,0],true),(0xf0f,4,[1,3,0],false),(0xff,3,[0,1,2],false)]
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n32_s0
  · exact n32_s1
  · exact n32_s2
  · exact n32_s3
  · exact n32_s4
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(0,[]),(4,[]),(1,[]),(3,[(0,1,2)]),(1,[(2,0,1)]),(0,[(1,0,1)]),(3,[(0,0,2)]),(1,[(0,0,2)]),(3,[(2,0,2)]),(0,[(2,0,1)]),(3,[(2,1,2)])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[[]],[2,3,5,7,8,9,10],[0,1,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [4,8,32,0x80,0x100,0x200,0x400]
def n32_QM : List Nat := [1,2,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n32_C16 := toC16 n32_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 13 13 511 7 9 512 0x40201008040201 0x7fffffffffffffff n32_PM n32_QM n32_C16 [] := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_h : List Nat := [0,1,3,2,4,7,5,8,11,6,9,10,12]
def n32_d3 := [[CQ,EX,FH,FR],[CQ,EO,FH,FR],[CG,EW,FH,FR],[X,CG,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l3 : LevelN true n32_T 3 n32_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [7]) n32_cfg (LevelN_nil true n32_T 2) rfl rfl (by decide +kernel)
def n32_x3 := toC16 n32_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len3 : 4 = n32_d3.length := by decide +kernel
def n32_d4 := [[CQ,DL,EK,EP,FR],[CQ,DL,EK,FR,FU],[CQ,DL,EK,FR,FT],[R,CQ,DL,EK,FR],[S,AC,DL,EK,FR],[CQ,DL,EK,EX,FR],[CI,CQ,EK,FH,FR],[AF,CI,CQ,EK,FR],[CI,CQ,DL,EK,FZ],[CI,CQ,DL,EK,GB],[CQ,DL,EK,EO,FR],[S,CQ,EK,FH,FR],[S,AF,CQ,EK,FR],[S,CQ,DL,EK,FZ],[S,AW,CQ,DL,EK],[S,CQ,DL,EK,GB],[S,AI,CQ,DL,EK],[CG,CQ,DL,EK,FR],[CG,DL,EK,FR],[X,CQ,DL,EK,FR],[CG,CQ,EK,FH,FR],[CG,EK,FH,FR],[BL,EK,FH,FR],[CQ,EK,FA,FH,FR],[X,CQ,EK,FH,FR],[CK,CQ,DL,EK,FR],[AJ,CQ,DL,EK,FR],[BX,CQ,DL,EK,FR],[BX,DL,EK,FR],[CQ,DL,EK,ER,FR],[CL,CQ,DL,EK,FR],[CL,DL,EK,FR,GB],[CL,DL,EK,FR],[BP,DL,EK,FR,GB],[CB,CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l4 : LevelN true n32_T 4 n32_d4 :=
  levelStep_fast (nl := 4) (nx := n32_x3) (hintWords 32 102 [0xa52b020180c000600028e701cea8000801d0f3a0e138120401093810738022308e1738450b5a519420]) n32_cfg n32_l3 n32_len3 rfl (by decide +kernel)
def n32_x4 := toC16 n32_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len4 : 35 = n32_d4.length := by decide +kernel
def n32_d5 := [[AR,CQ,DL,EK,FR],[AC,CQ,DL,EK,FR],[CI,CQ,DL,EK,FR],[S,CQ,DL,EK,FR],[CQ,DL,EK,FH,FR],[CQ,EK,FH,FR],[AF,CQ,EK,FR],[CQ,DL,EK,FR,FZ],[AW,CQ,DL,EK,FR],[CQ,DL,EK,FR,GB],[AI,CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l5 : LevelN true n32_T 5 n32_d5 :=
  levelStep_fast (nl := 35) (nx := n32_x4) (hintZip n32_h 262 (hintWords 16 128 [0x1115110d020104040004101030300d0d155004dddddd2332d339331dd14004222d2ddd2223662212d240023211d311312dd2134004114040030020d010d00030,0xd222124002d232112221210404113d3d3ddddd200040d22010d000dd00330004d00100002040300ddd0411118d8d1111444414148840d0d11114115d5dd500dd,0x212211]) (hintWords 64 85 [0x76fb90b6cadc59baa9a2799a5595259184e38a181f79d71b69961141759551349140f38d])) n32_cfg n32_l4 n32_len4 rfl (by decide +kernel)
def n32_x5 := toC16 n32_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len5 : 11 = n32_d5.length := by decide +kernel
def n32_d6 := [[CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6 : LevelN true n32_T 6 n32_d6 :=
  levelStep_fast (nl := 11) (nx := n32_x5) (hintWords 32 102 [0x2e1b06a4a103324a211404f0b84113444]) n32_cfg n32_l5 n32_len5 rfl (by decide +kernel)
def n32_x6 := toC16 n32_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len6 : 1 = n32_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 7 :=
  lowSearch n32_B n32_l6 (by decide +kernel)
def n33_T : Nat := 0xabccabccabccabcc
def n33_R : List Nat := [0,1,2,3]
def n33_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n33_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s1 : SliceProp true n33_R n33_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n33_B n14_B n14_L (by decide +kernel)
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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n33_PM n33_QM n33_C16 [] := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_h : List Nat := [0,1,2,3]
def n33_d4 := [[CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4 : LevelN true n33_T 4 n33_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x3854]) n33_cfg (LevelN_nil true n33_T 3) rfl rfl (by decide +kernel)
def n33_x4 := toC16 n33_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len4 : 1 = n33_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 5 :=
  lowSearch n33_B n33_l4 (by decide +kernel)
def n34_T : Nat := 0xeac8eac8eac8eac8
def n34_R : List Nat := [0,1,2,3]
def n34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
def n34_Z : List SliceD := []
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by simp [n34_Z]
def n34_C : List (Nat × List (Nat × Nat × Nat)) := []
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [8,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n34_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x1000]
def n34_C16 := toC16 n34_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n34_PM n34_QM n34_C16 [] := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_h : List Nat := []
def n34_d3 := [[CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l3 : LevelN true n34_T 3 n34_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n34_cfg (LevelN_nil true n34_T 2) rfl rfl (by decide +kernel)
def n34_x3 := toC16 n34_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len3 : 1 = n34_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 4 :=
  lowSearch n34_B n34_l3 (by decide +kernel)
def n35_T : Nat := 0x9bf09bf09bf09bf0
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0x5555,3,[2,3,1],false) :=
  mkSlice (w := 0) n35_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s1 : SliceProp true n35_R n35_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n35_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s2 : SliceProp true n35_R n35_T (0x3333,4,[2,3,0],false) :=
  mkSlice (w := 0) n35_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s3 : SliceProp true n35_R n35_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n35_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s4 : SliceProp true n35_R n35_T (0xf0f0,4,[3,0,1],true) :=
  mkSlice (w := 4) n35_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s5 : SliceProp true n35_R n35_T (0xff00,4,[2,1,0],true) :=
  mkSlice (w := 8) n35_B n13_B n13_L (by decide +kernel)
def n35_Z : List SliceD := [(0x5555,3,[2,3,1],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[2,3,0],false),(0xcccc,3,[0,2,3],false),(0xf0f0,4,[3,0,1],true),(0xff00,4,[2,1,0],true)]
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n35_s0
  · exact n35_s1
  · exact n35_s2
  · exact n35_s3
  · exact n35_s4
  · exact n35_s5
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[(2,1,2)]),(2,[]),(3,[]),(1,[]),(5,[]),(4,[]),(2,[(2,0,2)]),(2,[(2,1,2),(2,0,3)]),(2,[(0,0,2)]),(5,[(0,0,2)]),(2,[(0,1,2)]),(4,[(0,0,1)]),(4,[(2,0,1)]),(5,[(2,0,1)]),(1,[(0,0,2)]),(4,[(0,0,2)]),(1,[(3,0,2)]),(4,[(2,0,2)])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[[]],[4,5,6,7,8,9,11,12,15],[0,1,2,3,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x800,0x1000,0x8000]
def n35_QM : List Nat := [1,2,4,8,0x400,0x2000,0x4000]
def n35_C16 := toC16 n35_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 19 19 127 9 7 128 0x102040810204081 0x7fffffffffffffff n35_PM n35_QM n35_C16 [] := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_h : List Nat := [5,0,2,3,4,1,6,11,17,15,10,12,14,18,8,7,9,13,16]
def n35_d3 := [[AP,CQ,DL,FR],[AW,BS,CQ,EK],[CI,DL,DQ,EK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3 : LevelN true n35_T 3 n35_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [8]) n35_cfg (LevelN_nil true n35_T 2) rfl rfl (by decide +kernel)
def n35_x3 := toC16 n35_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len3 : 3 = n35_d3.length := by decide +kernel
def n35_d4 := [[CQ,DL,DS,EK,FR],[CQ,DL,DU,EK,FR],[BS,CQ,DL,EK,FR],[CA,CQ,DB,EK,FR],[AW,CA,CQ,EK,FR],[BH,CQ,DL,EK,FR],[CI,DL,EE,EK,FR],[BH,CI,DL,EK,FR],[AU,CI,DL,EK,FR],[AU,BN,DL,EK,FR],[CQ,DL,DQ,EK,FR],[CQ,CX,DL,EK,FR],[AW,BX,CQ,EK,FR],[AW,CQ,CX,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l4 : LevelN true n35_T 4 n35_d4 :=
  levelStep_fast (nl := 3) (nx := n35_x3) (hintWords 32 102 [0x6218ab528285a00819986200427]) n35_cfg n35_l3 n35_len3 rfl (by decide +kernel)
def n35_x4 := toC16 n35_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len4 : 14 = n35_d4.length := by decide +kernel
def n35_d5 := [[AR,CQ,DL,EK,FR],[CA,CQ,DL,EK,FR],[CI,CQ,DL,EK,FR],[CI,DL,EK,FR],[BN,DL,EK,FR],[AU,CQ,DL,EK,FR],[CQ,DB,EK,FR],[AW,CQ,DL,EK,FR],[AW,CQ,EK,FR],[CQ,DL,EI,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l5 : LevelN true n35_T 5 n35_d5 :=
  levelStep_fast (nl := 14) (nx := n35_x4) (hintWords 64 85 [0xb10411a00c00b01900514410000400400400b00400401800600200300000a2975840000040090150050040020030000030840020c00005001404c01800c0000,0x208208208214f14f1453d03d608208238e0c20830c371b0837431430830c300310014514514504514170134114410410410410110404514514514b1452db2cc,0x61451451851451430830851440040051451454454451514915c20828034837c34430830c20830c20c21450830c20837831830c3003100145145142]) n35_cfg n35_l4 n35_len4 rfl (by decide +kernel)
def n35_x5 := toC16 n35_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len5 : 10 = n35_d5.length := by decide +kernel
def n35_d6 := [[CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l6 : LevelN true n35_T 6 n35_d6 :=
  levelStep_fast (nl := 10) (nx := n35_x5) (hintWords 32 102 [0x314bcde845c8b0230ae4292d52189414c82]) n35_cfg n35_l5 n35_len5 rfl (by decide +kernel)
def n35_x6 := toC16 n35_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len6 : 1 = n35_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 7 :=
  lowSearch n35_B n35_l6 (by decide +kernel)
def n36_T : Nat := 0x99b099b099b099b0
def n36_R : List Nat := [0,1,2,3]
def n36_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s0 : SliceProp true n36_R n36_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n36_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s1 : SliceProp true n36_R n36_T (0x3333,3,[2,3,0],false) :=
  mkSlice (w := 0) n36_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s2 : SliceProp true n36_R n36_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n36_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s3 : SliceProp true n36_R n36_T (0xf0f0,4,[3,1,0],true) :=
  mkSlice (w := 4) n36_B n13_B n13_L (by decide +kernel)
def n36_Z : List SliceD := [(0xaaaa,3,[1,2,3],false),(0x3333,3,[2,3,0],false),(0xf0f,4,[3,0,1],false),(0xf0f0,4,[3,1,0],true)]
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n36_s0
  · exact n36_s1
  · exact n36_s2
  · exact n36_s3
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(1,[]),(0,[]),(2,[]),(3,[(0,0,2)]),(3,[(3,0,2),(1,1,3)]),(3,[(3,0,2)]),(3,[(1,0,1),(0,2,3)]),(3,[(1,0,1)]),(3,[(2,0,1)])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[[]],[4,5,7,8,11,12,15],[0,1,2,3,6,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [16,32,0x80,0x100,0x800,0x1000,0x8000]
def n36_QM : List Nat := [1,2,4,8,64,0x200,0x400,0x2000,0x4000]
def n36_C16 := toC16 n36_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 10 10 511 7 9 512 0x40201008040201 0x7fffffffffffffff n36_PM n36_QM n36_C16 [] := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_h : List Nat := [0,2,1,3,5,7,4,6,8,9]
def n36_d3 := [[CQ,DO,EK,FR],[CK,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l3 : LevelN true n36_T 3 n36_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [61]) n36_cfg (LevelN_nil true n36_T 2) rfl rfl (by decide +kernel)
def n36_x3 := toC16 n36_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len3 : 2 = n36_d3.length := by decide +kernel
def n36_d4 := [[AR,CQ,DL,EK,FR],[CI,CQ,DL,EK,FR],[S,CQ,DL,EK,FR],[CQ,DL,EK,FR,FZ],[AW,CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4 : LevelN true n36_T 4 n36_d4 :=
  levelStep_fast (nl := 2) (nx := n36_x3) (hintWords 16 128 [0x93082b61a4302]) n36_cfg n36_l3 n36_len3 rfl (by decide +kernel)
def n36_x4 := toC16 n36_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len4 : 5 = n36_d4.length := by decide +kernel
def n36_d5 := [[CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5 : LevelN true n36_T 5 n36_d5 :=
  levelStep_fast (nl := 5) (nx := n36_x4) (hintWords 16 128 [0x30000e1d101012c2b20202a21]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_x5 := toC16 n36_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len5 : 1 = n36_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 6 :=
  lowSearch n36_B n36_l5 (by decide +kernel)
def n37_T : Nat := 0x999fb0b0999fb0b0
def n37_R : List Nat := [0,1,2,3,4]
def n37_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,17,25),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n37_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s1 : SliceProp true n37_R n37_T (0x33333333,5,[2,3,4,0],false) :=
  mkSlice (w := 0) n37_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s2 : SliceProp true n37_R n37_T (0xf0f0f0f,5,[4,0,1,3],false) :=
  mkSlice (w := 0) n37_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s3 : SliceProp true n37_R n37_T (0xf000f0,4,[4,1,0],true) :=
  mkSlice (w := 4) n37_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s4 : SliceProp true n37_R n37_T (0xff00ff,7,[0,1,4,2],false) :=
  mkSlice (w := 0) n37_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s5 : SliceProp true n37_R n37_T (0xff00ff00,6,[0,1,2,4],false) :=
  mkSlice (w := 8) n37_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s6 : SliceProp true n37_R n37_T (0xffff0000,5,[2,3,0,1],true) :=
  mkSlice (w := 16) n37_B n20_B n20_L (by decide +kernel)
def n37_Z : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,5,[2,3,4,0],false),(0xf0f0f0f,5,[4,0,1,3],false),(0xf000f0,4,[4,1,0],true),(0xff00ff,7,[0,1,4,2],false),(0xff00ff00,6,[0,1,2,4],false),(0xffff0000,5,[2,3,0,1],true)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n37_s0
  · exact n37_s1
  · exact n37_s2
  · exact n37_s3
  · exact n37_s4
  · exact n37_s5
  · exact n37_s6
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(5,[]),(4,[(2,0,1)]),(3,[]),(4,[(0,0,2)]),(6,[]),(4,[(3,1,2)]),(4,[])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[],[4,5,7,12,13,15,16,17,18,19,20,23,24,27,28,31],[0,1,2,3,6,8,9,10,11,14,21,22,25,26,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [16,32,0x80,0x1000,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x800000,0x1000000,0x8000000,0x10000000,0x80000000]
def n37_QM : List Nat := [1,2,4,8,64,0x100,0x200,0x400,0x800,0x4000,0x200000,0x400000,0x2000000,0x4000000,0x20000000,0x40000000]
def n37_C16 := toC16 n37_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 10 10 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n37_PM n37_QM n37_C16 [] := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_h : List Nat := [3,0,1,2,5,7,9,4,6,8]
def n37_d7 := [[CQ,DL,EK,FR,GC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7 : LevelN true n37_T 7 n37_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x33339351519313318070303010502726232315210420]) n37_cfg (LevelN_nil true n37_T 6) rfl rfl (by decide +kernel)
def n37_x7 := toC16 n37_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len7 : 1 = n37_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 8 :=
  lowSearch n37_B n37_l7 (by decide +kernel)
def n38_T : Nat := 0xeac8e0c0eac8e0c0
def n38_R : List Nat := [0,1,2,3,4]
def n38_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,5,13),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
def n38_Z : List SliceD := []
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by simp [n38_Z]
def n38_C : List (Nat × List (Nat × Nat × Nat)) := []
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[],[6,7,13,14,15,19,22,23,25,27,29,30,31],[0,1,2,3,4,5,8,9,10,11,12,16,17,18,20,21,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [64,0x80,0x2000,0x4000,0x8000,0x80000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def n38_QM : List Nat := [1,2,4,8,16,32,0x100,0x200,0x400,0x800,0x1000,0x10000,0x20000,0x40000,0x100000,0x200000,0x1000000,0x4000000,0x10000000]
def n38_C16 := toC16 n38_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 0 0 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n38_PM n38_QM n38_C16 [] := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_h : List Nat := []
def n38_d4 := [[CQ,DL,EK,FR,GC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4 : LevelN true n38_T 4 n38_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n38_cfg (LevelN_nil true n38_T 3) rfl rfl (by decide +kernel)
def n38_x4 := toC16 n38_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len4 : 1 = n38_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 5 :=
  lowSearch n38_B n38_l4 (by decide +kernel)
def n39_T : Nat := 0x7e7e7e7e7e7e7e7e
def n39_R : List Nat := [0,1,2]
def n39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
def n39_Z : List SliceD := []
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by simp [n39_Z]
def n39_C : List (Nat × List (Nat × Nat × Nat)) := []
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,3,4,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [2,4,8,16,32,64]
def n39_QM : List Nat := [1,0x80]
def n39_C16 := toC16 n39_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 0 0 3 6 2 4 0x555 0xfff n39_PM n39_QM n39_C16 [] := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_h : List Nat := []
def n39_d2 := [[BW,EH,EK],[CQ,DL,EP],[BZ,DL,EK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l2 : LevelN true n39_T 2 n39_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n39_cfg (LevelN_nil true n39_T 1) rfl rfl (by decide +kernel)
def n39_x2 := toC16 n39_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len2 : 3 = n39_d2.length := by decide +kernel
def n39_d3 := [[BW,CQ,DL,EK],[CQ,DL,EH,EK],[AC,CQ,DL,EK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l3 : LevelN true n39_T 3 n39_d3 :=
  levelStep_fast (nl := 3) (nx := n39_x2) (hintWords 16 128 [0xb400]) n39_cfg n39_l2 n39_len2 rfl (by decide +kernel)
def n39_x3 := toC16 n39_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len3 : 3 = n39_d3.length := by decide +kernel
def n39_d4 := [[CQ,DL,EK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l4 : LevelN true n39_T 4 n39_d4 :=
  levelStep_fast (nl := 3) (nx := n39_x3) (hintWords 32 102 [0x8a1497088359420]) n39_cfg n39_l3 n39_len3 rfl (by decide +kernel)
def n39_x4 := toC16 n39_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len4 : 1 = n39_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 5 :=
  lowSearch n39_B n39_l4 (by decide +kernel)
def n40_T : Nat := 0x1ffa1ffa1ffa1ffa
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0x5555,4,[2,3,1],false) :=
  mkSlice (w := 0) n40_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s1 : SliceProp true n40_R n40_T (0x3333,5,[0,2,3],false) :=
  mkSlice (w := 0) n40_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s2 : SliceProp true n40_R n40_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n40_B n5_B n5_L (by decide +kernel)
def n40_Z : List SliceD := [(0x5555,4,[2,3,1],false),(0x3333,5,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n40_s0
  · exact n40_s1
  · exact n40_s2
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(1,[(0,1,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(1,[(3,1,2)])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[],[1,3,4,5,6,7,8,9,10,11,12],[0,2,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [2,8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x1000]
def n40_QM : List Nat := [1,4,0x2000,0x4000,0x8000]
def n40_C16 := toC16 n40_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 7 7 31 11 5 32 0x4210842108421 0x7fffffffffffff n40_PM n40_QM n40_C16 [] := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_h : List Nat := [0,1,2,3,4,5,6]
def n40_d5 := [[CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l5 : LevelN true n40_T 5 n40_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x358c9251249440000000000]) n40_cfg (LevelN_nil true n40_T 4) rfl rfl (by decide +kernel)
def n40_x5 := toC16 n40_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len5 : 1 = n40_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 6 :=
  lowSearch n40_B n40_l5 (by decide +kernel)
def n41_T : Nat := 0x3abffcc03abffcc
def n41_R : List Nat := [0,1,2,3,4]
def n41_E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,16,20),(3,0,8),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s0 : SliceProp true n41_R n41_T (0x55555555,5,[3,1,2,4],false) :=
  mkSlice (w := 0) n41_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s1 : SliceProp true n41_R n41_T (0xaaaaaaaa,6,[1,2,3,4],false) :=
  mkSlice (w := 1) n41_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s2 : SliceProp true n41_R n41_T (0x33333333,5,[0,3,4,2],false) :=
  mkSlice (w := 0) n41_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s3 : SliceProp true n41_R n41_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n41_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s4 : SliceProp true n41_R n41_T (0xff00ff,5,[0,1,2,4],false) :=
  mkSlice (w := 0) n41_B n33_B n33_L (by decide +kernel)
def n41_Z : List SliceD := [(0x55555555,5,[3,1,2,4],false),(0xaaaaaaaa,6,[1,2,3,4],false),(0x33333333,5,[0,3,4,2],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff,5,[0,1,2,4],false)]
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n41_s0
  · exact n41_s1
  · exact n41_s2
  · exact n41_s3
  · exact n41_s4
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(4,[]),(1,[]),(2,[]),(3,[]),(1,[(0,1,3)])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[],[2,3,6,7,8,9,10,11,12,13,14,15,16,17,19,21,23,24,25],[0,1,4,5,18,20,22,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [4,8,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x80000,0x200000,0x800000,0x1000000,0x2000000]
def n41_QM : List Nat := [1,2,16,32,0x40000,0x100000,0x400000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n41_C16 := toC16 n41_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 6 6 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n41_PM n41_QM n41_C16 [] := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_h : List Nat := [0,3,4,1,2,5]
def n41_d6 := [[CQ,DL,EK,FR,GC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6 : LevelN true n41_T 6 n41_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x249924b2491b6db6db6db400000040000000]) n41_cfg (LevelN_nil true n41_T 5) rfl rfl (by decide +kernel)
def n41_x6 := toC16 n41_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len6 : 1 = n41_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 7 :=
  lowSearch n41_B n41_l6 (by decide +kernel)
def n42_T : Nat := 0x7f207f207f207f2
def n42_R : List Nat := [0,1,2,3]
def n42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0xaaaa,3,[3,1,2],true) :=
  mkSlice (w := 1) n42_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s1 : SliceProp true n42_R n42_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n42_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s2 : SliceProp true n42_R n42_T (0xcccc,4,[2,0,3],false) :=
  mkSlice (w := 2) n42_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s3 : SliceProp true n42_R n42_T (0xf0f,3,[3,0,1],false) :=
  mkSlice (w := 0) n42_B n1_B n1_L (by decide +kernel)
def n42_Z : List SliceD := [(0xaaaa,3,[3,1,2],true),(0x3333,4,[0,2,3],false),(0xcccc,4,[2,0,3],false),(0xf0f,3,[3,0,1],false)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n42_s0
  · exact n42_s1
  · exact n42_s2
  · exact n42_s3
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[]),(2,[]),(1,[(2,0,1),(1,2,3)]),(2,[(3,0,1),(2,2,3)]),(1,[(2,0,1)]),(2,[(3,0,1)]),(2,[(0,1,2)]),(1,[(2,0,2)])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[[]],[1,4,5,6,7,8,9,10],[0,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [2,16,32,64,0x80,0x100,0x200,0x400]
def n42_QM : List Nat := [1,4,8,0x800,0x1000,0x2000,0x4000,0x8000]
def n42_C16 := toC16 n42_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n42_PM n42_QM n42_C16 [] := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_h : List Nat := [0,2,1,3,4,5,6,7,8,9]
def n42_d3 := [[CQ,DL,EK,FT],[CQ,DL,EK,ET],[AC,DL,EK,FT],[AC,DL,EK,ET]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l3 : LevelN true n42_T 3 n42_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0xb2c]) n42_cfg (LevelN_nil true n42_T 2) rfl rfl (by decide +kernel)
def n42_x3 := toC16 n42_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len3 : 4 = n42_d3.length := by decide +kernel
def n42_d4 := [[DL,EK,EY,FR],[AC,CQ,DL,EK,FR],[AC,DL,EK,FR],[CI,CQ,DL,EK,FR],[S,CQ,DL,EK,FR],[CQ,DL,EK,FR,GB],[AI,CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l4 : LevelN true n42_T 4 n42_d4 :=
  levelStep_fast (nl := 4) (nx := n42_x3) (hintWords 16 128 [0x9811dc0076076ba32010011]) n42_cfg n42_l3 n42_len3 rfl (by decide +kernel)
def n42_x4 := toC16 n42_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len4 : 7 = n42_d4.length := by decide +kernel
def n42_d5 := [[CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l5 : LevelN true n42_T 5 n42_d5 :=
  levelStep_fast (nl := 7) (nx := n42_x4) (hintWords 32 102 [0x201784421082210c410380d0316a0040310042]) n42_cfg n42_l4 n42_len4 rfl (by decide +kernel)
def n42_x5 := toC16 n42_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len5 : 1 = n42_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 6 :=
  lowSearch n42_B n42_l5 (by decide +kernel)
def n43_T : Nat := 0x9898989898989898
def n43_R : List Nat := [0,1,2]
def n43_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
def n43_Z : List SliceD := []
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by simp [n43_Z]
def n43_C : List (Nat × List (Nat × Nat × Nat)) := []
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [8,16,0x80]
def n43_QM : List Nat := [1,2,4,32,64]
def n43_C16 := toC16 n43_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 0 0 31 3 5 32 0x421 0x7fff n43_PM n43_QM n43_C16 [] := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_h : List Nat := []
def n43_d1 := [[AV,CQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l1 : LevelN true n43_T 1 n43_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n43_cfg (LevelN_nil true n43_T 0) rfl rfl (by decide +kernel)
def n43_x1 := toC16 n43_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len1 : 1 = n43_d1.length := by decide +kernel
def n43_d2 := [[CQ,DL,EY],[AU,CQ,DL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l2 : LevelN true n43_T 2 n43_d2 :=
  levelStep_fast (nl := 1) (nx := n43_x1) (hintWords 2 512 [0]) n43_cfg n43_l1 n43_len1 rfl (by decide +kernel)
def n43_x2 := toC16 n43_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len2 : 2 = n43_d2.length := by decide +kernel
def n43_d3 := [[CQ,DL,EK]]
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
def n44_T : Nat := 0x7a407a407a407a4
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n44_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s1 : SliceProp true n44_R n44_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n44_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s2 : SliceProp true n44_R n44_T (0xcccc,4,[3,0,2],true) :=
  mkSlice (w := 2) n44_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s3 : SliceProp true n44_R n44_T (0xf0f,3,[3,1,0],false) :=
  mkSlice (w := 0) n44_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s4 : SliceProp true n44_R n44_T (0xff,4,[0,2,1],false) :=
  mkSlice (w := 0) n44_B n43_B n43_L (by decide +kernel)
def n44_Z : List SliceD := [(0xaaaa,4,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xcccc,4,[3,0,2],true),(0xf0f,3,[3,1,0],false),(0xff,4,[0,2,1],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n44_s0
  · exact n44_s1
  · exact n44_s2
  · exact n44_s3
  · exact n44_s4
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(4,[]),(2,[]),(1,[]),(1,[(0,0,2)]),(4,[(3,0,2)]),(4,[(1,0,2)]),(1,[(2,0,1)]),(2,[(3,0,1)]),(0,[(1,0,1)]),(4,[(1,1,2)]),(0,[(3,0,1)]),(4,[(3,1,2)]),(2,[(3,0,2)])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[[]],[2,5,7,8,9,10],[0,1,3,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [4,32,0x80,0x100,0x200,0x400]
def n44_QM : List Nat := [1,2,8,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n44_C16 := toC16 n44_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 15 15 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n44_PM n44_QM n44_C16 [] := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_h : List Nat := [0,3,4,2,1,11,13,10,12,6,7,5,8,9,14]
def n44_d3 := [[CQ,EK,FB,FR],[AG,CQ,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l3 : LevelN true n44_T 3 n44_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n44_cfg (LevelN_nil true n44_T 2) rfl rfl (by decide +kernel)
def n44_x3 := toC16 n44_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len3 : 2 = n44_d3.length := by decide +kernel
def n44_d4 := [[CQ,DL,EK,FR,FX],[CQ,DL,EK,FR,FT],[R,CQ,DL,EK,FR],[S,AC,DL,EK,FR],[AC,CQ,EK,FH,FR],[AC,AF,CQ,EK,FR],[S,CQ,DO,EK,FR],[S,CQ,DE,EK,FR],[CQ,DL,EK,EO,FR],[S,CQ,EK,FH,FR],[S,AF,CQ,EK,FR],[S,CQ,DL,EK,GB],[CQ,EK,FH,FR,GB],[AF,CQ,EK,FR,GB],[CL,CQ,DL,EK,FR],[CJ,CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4 : LevelN true n44_T 4 n44_d4 :=
  levelStep_fast (nl := 2) (nx := n44_x3) (hintWords 32 102 [0x120f1906730083]) n44_cfg n44_l3 n44_len3 rfl (by decide +kernel)
def n44_x4 := toC16 n44_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len4 : 16 = n44_d4.length := by decide +kernel
def n44_d5 := [[CA,CQ,DL,EK,FR],[AC,CQ,DL,EK,FR],[S,CQ,DL,EK,FR],[CQ,EK,FH,FR],[AF,CQ,EK,FR],[CQ,DL,EK,FR,GB],[V,CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5 : LevelN true n44_T 5 n44_d5 :=
  levelStep_fast (nl := 16) (nx := n44_x4) (hintWords 32 102 [0x18c22c635ac1b00c835e14b1a86a18c135005a12738108229042810411b8084b0c63a9042a4e41004201460208483190000000000425101e0000840006300020,0x400004e000400008400063003c00800010840100641939b0c43dd09a0e01b9634146008d2108d18c64]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_x5 := toC16 n44_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len5 : 7 = n44_d5.length := by decide +kernel
def n44_d6 := [[CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6 : LevelN true n44_T 6 n44_d6 :=
  levelStep_fast (nl := 7) (nx := n44_x5) (hintWords 32 102 [0x55a08441887324864144220c02f08c24]) n44_cfg n44_l5 n44_len5 rfl (by decide +kernel)
def n44_x6 := toC16 n44_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len6 : 1 = n44_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 7 :=
  lowSearch n44_B n44_l6 (by decide +kernel)
def n45_T : Nat := 0x98b898b898b898b8
def n45_R : List Nat := [0,1,2,3]
def n45_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0xff,3,[0,2,1],false) :=
  mkSlice (w := 0) n45_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s1 : SliceProp true n45_R n45_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n45_B n43_B n43_L (by decide +kernel)
def n45_Z : List SliceD := [(0xff,3,[0,2,1],false),(0xff00,4,[0,1,2],false)]
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by
  simp only [n45_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n45_s0
  · exact n45_s1
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(1,1,2)]),(1,[(3,1,2)])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[],[3,4,5,7,11,12,15],[0,1,2,6,8,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [8,16,32,0x80,0x800,0x1000,0x8000]
def n45_QM : List Nat := [1,2,4,64,0x100,0x200,0x400,0x2000,0x4000]
def n45_C16 := toC16 n45_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n45_PM n45_QM n45_C16 [] := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_h : List Nat := [0,1,2,3]
def n45_d4 := [[CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l4 : LevelN true n45_T 4 n45_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x41e4]) n45_cfg (LevelN_nil true n45_T 3) rfl rfl (by decide +kernel)
def n45_x4 := toC16 n45_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len4 : 1 = n45_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 5 :=
  lowSearch n45_B n45_l4 (by decide +kernel)
def n46_T : Nat := 0x7faa4c007faa4c
def n46_R : List Nat := [0,1,2,3,4]
def n46_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,1,9),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s0 : SliceProp true n46_R n46_T (0xaaaaaaaa,6,[1,2,3,4],false) :=
  mkSlice (w := 1) n46_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s1 : SliceProp true n46_R n46_T (0x3030303,4,[0,4,3],false) :=
  mkSlice (w := 0) n46_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s2 : SliceProp true n46_R n46_T (0xcccccccc,5,[4,2,3,0],true) :=
  mkSlice (w := 2) n46_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s3 : SliceProp true n46_R n46_T (0xf0f0f0f,5,[0,1,4,3],false) :=
  mkSlice (w := 0) n46_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s4 : SliceProp true n46_R n46_T (0xf0f0f0f0,7,[0,1,3,4],false) :=
  mkSlice (w := 4) n46_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s5 : SliceProp true n46_R n46_T (0xffff,5,[0,3,1,2],false) :=
  mkSlice (w := 0) n46_B n45_B n45_L (by decide +kernel)
def n46_Z : List SliceD := [(0xaaaaaaaa,6,[1,2,3,4],false),(0x3030303,4,[0,4,3],false),(0xcccccccc,5,[4,2,3,0],true),(0xf0f0f0f,5,[0,1,4,3],false),(0xf0f0f0f0,7,[0,1,3,4],false),(0xffff,5,[0,3,1,2],false)]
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
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(0,[]),(5,[]),(1,[]),(4,[]),(4,[(1,1,2)]),(4,[(2,1,2)]),(4,[(1,2,3)]),(4,[(2,2,3)])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[],[2,3,6,9,11,13,15,16,17,18,19,20,21,22],[0,1,4,5,7,8,10,12,14,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [4,8,64,0x200,0x800,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000]
def n46_QM : List Nat := [1,2,16,32,0x80,0x100,0x400,0x1000,0x4000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n46_C16 := toC16 n46_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 10 10 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n46_PM n46_QM n46_C16 [] := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_h : List Nat := [2,0,1,5,4,3,6,7,8,9]
def n46_d7 := [[CQ,DL,EK,FR,GC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l7 : LevelN true n46_T 7 n46_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x398330505505501413174614054150322322220222204114]) n46_cfg (LevelN_nil true n46_T 6) rfl rfl (by decide +kernel)
def n46_x7 := toC16 n46_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len7 : 1 = n46_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 8 :=
  lowSearch n46_B n46_l7 (by decide +kernel)
def n47_T : Nat := 0x1efe1efe1efe1efe
def n47_R : List Nat := [0,1,2,3]
def n47_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s0 : SliceProp true n47_R n47_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n47_B n0_B n0_L (by decide +kernel)
def n47_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by
  simp only [n47_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n47_s0
def n47_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000]
def n47_QM : List Nat := [1,0x100,0x2000,0x4000,0x8000]
def n47_C16 := toC16 n47_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n47_PM n47_QM n47_C16 [] := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_h : List Nat := [0,1,2]
def n47_d4 := [[CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l4 : LevelN true n47_T 4 n47_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x2400]) n47_cfg (LevelN_nil true n47_T 3) rfl rfl (by decide +kernel)
def n47_x4 := toC16 n47_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len4 : 1 = n47_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 5 :=
  lowSearch n47_B n47_l4 (by decide +kernel)
def n48_T : Nat := 0x6eee6eee6eee6eee
def n48_R : List Nat := [0,1,2,3]
def n48_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,7,15)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n48_B n0_B n0_L (by decide +kernel)
def n48_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n48_s0
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[],[1,2,3,5,6,7,9,10,11,13,14],[0,4,8,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000]
def n48_QM : List Nat := [1,16,0x100,0x1000,0x8000]
def n48_C16 := toC16 n48_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 5 5 31 11 5 32 0x4210842108421 0x7fffffffffffff n48_PM n48_QM n48_C16 [] := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_h : List Nat := [0,1,2,3,4]
def n48_d4 := [[CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l4 : LevelN true n48_T 4 n48_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x8c0440]) n48_cfg (LevelN_nil true n48_T 3) rfl rfl (by decide +kernel)
def n48_x4 := toC16 n48_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len4 : 1 = n48_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 5 :=
  lowSearch n48_B n48_l4 (by decide +kernel)
def n49_T : Nat := 0x7fafffa07fafffa
def n49_R : List Nat := [0,1,2,3,4]
def n49_E : List (Nat × Nat × Nat) := [(0,0,1),(1,25,27),(2,0,4),(3,0,8),(4,11,27)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s0 : SliceProp true n49_R n49_T (0x11111111,4,[2,3,4],false) :=
  mkSlice (w := 0) n49_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s1 : SliceProp true n49_R n49_T (0x33333333,5,[0,2,3,4],false) :=
  mkSlice (w := 0) n49_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s2 : SliceProp true n49_R n49_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n49_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s3 : SliceProp true n49_R n49_T (0xf0f0f0f,5,[0,3,1,4],false) :=
  mkSlice (w := 0) n49_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s4 : SliceProp true n49_R n49_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n49_B n12_B n12_L (by decide +kernel)
def n49_Z : List SliceD := [(0x11111111,4,[2,3,4],false),(0x33333333,5,[0,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,5,[0,3,1,4],false),(0xffff0000,6,[0,1,2,3],false)]
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by
  simp only [n49_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n49_s0
  · exact n49_s1
  · exact n49_s2
  · exact n49_s3
  · exact n49_s4
def n49_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(0,[]),(4,[])]
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,17,19,20,21,22,23,24,25,26],[0,2,16,18,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [2,8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000]
def n49_QM : List Nat := [1,4,0x10000,0x40000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n49_C16 := toC16 n49_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 5 5 511 23 9 512 0x40201008040201008040201008040201008040201008040201 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff n49_PM n49_QM n49_C16 [] := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_h : List Nat := [0,2,3,4,1]
def n49_d6 := [[CQ,DL,EK,FR,GC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l6 : LevelN true n49_T 6 n49_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x9249124924880002000000406db6db492481000]) n49_cfg (LevelN_nil true n49_T 5) rfl rfl (by decide +kernel)
def n49_x6 := toC16 n49_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len6 : 1 = n49_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 7 :=
  lowSearch n49_B n49_l6 (by decide +kernel)
def n50_T : Nat := 0x606060606060606
def n50_R : List Nat := [0,1,2]
def n50_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
def n50_Z : List SliceD := []
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by simp [n50_Z]
def n50_C : List (Nat × List (Nat × Nat × Nat)) := []
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [2,4]
def n50_QM : List Nat := [1,8,16,32,64,0x80]
def n50_C16 := toC16 n50_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 0 0 63 2 6 64 65 0xfff n50_PM n50_QM n50_C16 [] := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_h : List Nat := []
def n50_d1 := [[EY,FH],[AC,AF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l1 : LevelN true n50_T 1 n50_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n50_cfg (LevelN_nil true n50_T 0) rfl rfl (by decide +kernel)
def n50_x1 := toC16 n50_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len1 : 2 = n50_d1.length := by decide +kernel
def n50_d2 := [[CQ,EK,FH],[AC,DL,EK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l2 : LevelN true n50_T 2 n50_d2 :=
  levelStep_fast (nl := 2) (nx := n50_x1) (hintWords 2 512 [2]) n50_cfg n50_l1 n50_len1 rfl (by decide +kernel)
def n50_x2 := toC16 n50_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len2 : 2 = n50_d2.length := by decide +kernel
def n50_d3 := [[CQ,DL,EK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l3 : LevelN true n50_T 3 n50_d3 :=
  levelStep_fast (nl := 2) (nx := n50_x2) (hintWords 4 256 [0xc6]) n50_cfg n50_l2 n50_len2 rfl (by decide +kernel)
def n50_x3 := toC16 n50_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len3 : 1 = n50_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 4 :=
  lowSearch n50_B n50_l3 (by decide +kernel)
def n51_T : Nat := 0x35a035a035a035a
def n51_R : List Nat := [0,1,2,3]
def n51_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s0 : SliceProp true n51_R n51_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n51_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s1 : SliceProp true n51_R n51_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n51_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s2 : SliceProp true n51_R n51_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n51_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s3 : SliceProp true n51_R n51_T (0xf0f,3,[0,3,1],false) :=
  mkSlice (w := 0) n51_B n1_B n1_L (by decide +kernel)
def n51_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,3,[0,3,1],false)]
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by
  simp only [n51_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n51_s0
  · exact n51_s1
  · exact n51_s2
  · exact n51_s3
def n51_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[(1,0,2)]),(2,[(2,0,2)]),(3,[]),(2,[]),(0,[]),(1,[(1,0,1)]),(2,[(1,0,2),(1,1,2)]),(1,[]),(2,[(1,1,2)])]
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[[]],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [2,8,16,64,0x100,0x200]
def n51_QM : List Nat := [1,4,32,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n51_C16 := toC16 n51_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 9 9 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n51_PM n51_QM n51_C16 [] := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_h : List Nat := [3,4,5,2,0,7,6,1,8]
def n51_d3 := [[DL,EK,FY,GB],[AI,DL,EK,FY],[CS,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l3 : LevelN true n51_T 3 n51_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x16e]) n51_cfg (LevelN_nil true n51_T 2) rfl rfl (by decide +kernel)
def n51_x3 := toC16 n51_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len3 : 3 = n51_d3.length := by decide +kernel
def n51_d4 := [[DL,EK,FR,FY],[CQ,DL,EK,FR,GB],[AI,CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4 : LevelN true n51_T 4 n51_d4 :=
  levelStep_fast (nl := 3) (nx := n51_x3) (hintWords 16 128 [0xa374b378941a9050055050]) n51_cfg n51_l3 n51_len3 rfl (by decide +kernel)
def n51_x4 := toC16 n51_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len4 : 3 = n51_d4.length := by decide +kernel
def n51_d5 := [[CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5 : LevelN true n51_T 5 n51_d5 :=
  levelStep_fast (nl := 3) (nx := n51_x4) (hintWords 16 128 [0xb2a233337327333244494424423333]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_x5 := toC16 n51_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len5 : 1 = n51_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 6 :=
  lowSearch n51_B n51_l5 (by decide +kernel)
def n52_T : Nat := 0x3f5f70003f5f70
def n52_R : List Nat := [0,1,2,3,4]
def n52_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s0 : SliceProp true n52_R n52_T (0x55555555,6,[2,1,3,4],false) :=
  mkSlice (w := 0) n52_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s1 : SliceProp true n52_R n52_T (0xaaaaaaaa,6,[4,1,3,2],false) :=
  mkSlice (w := 1) n52_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s2 : SliceProp true n52_R n52_T (0x33333333,6,[2,0,4,3],false) :=
  mkSlice (w := 0) n52_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s3 : SliceProp true n52_R n52_T (0xcccccccc,6,[3,0,4,2],false) :=
  mkSlice (w := 2) n52_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s4 : SliceProp true n52_R n52_T (0xff00ff,5,[4,0,2,1],false) :=
  mkSlice (w := 0) n52_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s5 : SliceProp true n52_R n52_T (0xffff,5,[3,1,2,0],false) :=
  mkSlice (w := 0) n52_B n3_B n3_L (by decide +kernel)
def n52_Z : List SliceD := [(0x55555555,6,[2,1,3,4],false),(0xaaaaaaaa,6,[4,1,3,2],false),(0x33333333,6,[2,0,4,3],false),(0xcccccccc,6,[3,0,4,2],false),(0xff00ff,5,[4,0,2,1],false),(0xffff,5,[3,1,2,0],false)]
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by
  simp only [n52_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n52_s0
  · exact n52_s1
  · exact n52_s2
  · exact n52_s3
  · exact n52_s4
  · exact n52_s5
def n52_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(0,[]),(5,[]),(1,[]),(2,[]),(3,[]),(0,[(1,0,2)]),(1,[(1,2,3)]),(2,[(1,0,3)]),(3,[(1,0,3)]),(1,[(1,0,3)]),(2,[(2,0,2),(1,0,2)]),(1,[(1,2,3),(1,0,3)]),(3,[(1,0,3),(1,2,3)]),(2,[(1,0,2)]),(3,[(3,2,3),(1,0,3)]),(2,[(2,0,2)]),(0,[(2,0,3)]),(1,[(3,0,3)]),(3,[(3,2,3),(1,0,4)]),(3,[(3,2,3)]),(0,[(2,0,2)]),(0,[(1,2,3)]),(1,[(1,0,2)]),(2,[(1,2,3)]),(3,[(1,0,2)])]
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[[],[0,3]],[4,5,6,8,9,10,11,12,14,16,17,18,19,20,21],[0,1,2,3,7,13,15,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [16,32,64,0x100,0x200,0x400,0x800,0x1000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000]
def n52_QM : List Nat := [1,2,4,8,0x80,0x2000,0x8000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n52_C16 := toC16 n52_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 26 26 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n52_PM n52_QM n52_C16 [] := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_h : List Nat := [0,1,2,4,6,16,3,5,8,17,7,9,22,24,18,20,10,11,12,13,14,15,19,21,23,25]
def n52_d5 := [[K,CQ,DL,EK,FR,GX],[CQ,DL,FR,GB,GC,GX],[K,CQ,DL,FR,GB,GC],[CQ,DL,EK,FR,GC,HC],[Q,CQ,DL,EK,FR,GC],[CQ,DL,EK,FR,FS,GC],[C,CQ,DL,EK,FR,GC],[K,V,CQ,DL,FR,GC],[CQ,DL,EJ,EK,FR,GC],[AN,CQ,DL,EK,FR,GC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l5 : LevelN true n52_T 5 n52_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 102 [0x10a11c2a098c23094830c1e6039a662c0a]) n52_cfg (LevelN_nil true n52_T 4) rfl rfl (by decide +kernel)
def n52_x5 := toC16 n52_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len5 : 10 = n52_d5.length := by decide +kernel
def n52_d6 := [[CQ,DL,EK,FR,GB,GC],[K,CQ,DL,EK,FR,GC],[CQ,DL,EK,FR,GC,HB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l6 : LevelN true n52_T 6 n52_d6 :=
  levelStep_fast (nl := 10) (nx := n52_x5) (hintWords 64 85 [0x209758209a0a171051441041008249109a0207c008211040404345244105109e74290071b0000240001492042042040002402092061c31c6046046047186186,0x800800008e0762604604000658581581]) n52_cfg n52_l5 n52_len5 rfl (by decide +kernel)
def n52_x6 := toC16 n52_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len6 : 3 = n52_d6.length := by decide +kernel
def n52_d7 := [[CQ,DL,EK,FR,GC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l7 : LevelN true n52_T 7 n52_d7 :=
  levelStep_fast (nl := 3) (nx := n52_x6) (hintWords 32 102 [0x1038016fa207b401108201085200a4210841042308801080610842108421]) n52_cfg n52_l6 n52_len6 rfl (by decide +kernel)
def n52_x7 := toC16 n52_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len7 : 1 = n52_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_L : LowN true n52_R n52_T 8 :=
  lowSearch n52_B n52_l7 (by decide +kernel)
def n53_T : Nat := 0x7ee07ee07ee07ee
def n53_R : List Nat := [0,1,2,3]
def n53_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s0 : SliceProp true n53_R n53_T (0x5555,3,[1,3,2],false) :=
  mkSlice (w := 0) n53_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s1 : SliceProp true n53_R n53_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n53_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s2 : SliceProp true n53_R n53_T (0xf0f,5,[0,1,3],false) :=
  mkSlice (w := 0) n53_B n39_B n39_L (by decide +kernel)
def n53_Z : List SliceD := [(0x5555,3,[1,3,2],false),(0x3333,3,[0,3,2],false),(0xf0f,5,[0,1,3],false)]
theorem n53_Z_ok : ∀ s ∈ n53_Z, SliceProp true n53_R n53_T s := by
  simp only [n53_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n53_s0
  · exact n53_s1
  · exact n53_s2
def n53_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(2,[(1,0,1)]),(1,[]),(2,[(1,0,2)]),(2,[(3,0,2)]),(2,[(1,1,2)]),(2,[(3,1,2)])]
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[],[],[1,2,3,5,6,7,8,9,10],[0,4,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t :=
  mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [2,4,8,32,64,0x80,0x100,0x200,0x400]
def n53_QM : List Nat := [1,16,0x800,0x1000,0x2000,0x4000,0x8000]
def n53_C16 := toC16 n53_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 8 8 127 9 7 128 0x102040810204081 0x7fffffffffffffff n53_PM n53_QM n53_C16 [] := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_h : List Nat := [0,1,3,2,4,5,6,7]
def n53_d5 := [[CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l5 : LevelN true n53_T 5 n53_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0xef30c3a61041651]) n53_cfg (LevelN_nil true n53_T 4) rfl rfl (by decide +kernel)
def n53_x5 := toC16 n53_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len5 : 1 = n53_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_L : LowN true n53_R n53_T 6 :=
  lowSearch n53_B n53_l5 (by decide +kernel)
def n54_T : Nat := 0x25e025e025e025e
def n54_R : List Nat := [0,1,2,3]
def n54_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n54_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s1 : SliceProp true n54_R n54_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n54_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s2 : SliceProp true n54_R n54_T (0xff,4,[1,0,2],false) :=
  mkSlice (w := 0) n54_B n5_B n5_L (by decide +kernel)
def n54_Z : List SliceD := [(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false),(0xff,4,[1,0,2],false)]
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n54_s0
  · exact n54_s1
  · exact n54_s2
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(2,[(1,0,2)])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [2,4,8,16,64,0x200]
def n54_QM : List Nat := [1,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n54_C16 := toC16 n54_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n54_PM n54_QM n54_C16 [] := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_h : List Nat := [2,0,1,3]
def n54_d3 := [[AC,CQ,FH,FR],[X,CQ,EK,FH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3 : LevelN true n54_T 3 n54_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n54_cfg (LevelN_nil true n54_T 2) rfl rfl (by decide +kernel)
def n54_x3 := toC16 n54_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len3 : 2 = n54_d3.length := by decide +kernel
def n54_d4 := [[CQ,DL,EK,EY,FR],[AC,CQ,DL,EK,FR],[CQ,EK,FH,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4 : LevelN true n54_T 4 n54_d4 :=
  levelStep_fast (nl := 2) (nx := n54_x3) (hintWords 8 170 [0x5619104]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_x4 := toC16 n54_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len4 : 3 = n54_d4.length := by decide +kernel
def n54_d5 := [[CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5 : LevelN true n54_T 5 n54_d5 :=
  levelStep_fast (nl := 3) (nx := n54_x4) (hintWords 8 170 [0x10412481388492160249]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_x5 := toC16 n54_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len5 : 1 = n54_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 6 :=
  lowSearch n54_B n54_l5 (by decide +kernel)
def n55_T : Nat := 0x2e776e002e776e
def n55_R : List Nat := [0,1,2,3,4]
def n55_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,0,8),(4,6,22)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_B : baseOK n55_T n55_R n55_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s0 : SliceProp true n55_R n55_T (0x55555555,4,[1,3,2,4],false) :=
  mkSlice (w := 0) n55_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s1 : SliceProp true n55_R n55_T (0xaaaaaaaa,4,[1,3,4,2],true) :=
  mkSlice (w := 1) n55_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s2 : SliceProp true n55_R n55_T (0x3030303,3,[0,3,4],false) :=
  mkSlice (w := 0) n55_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s3 : SliceProp true n55_R n55_T (0xf0f0f0f,6,[0,1,4,3],false) :=
  mkSlice (w := 0) n55_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s4 : SliceProp true n55_R n55_T (0xf0f0f0f0,6,[0,3,1,4],false) :=
  mkSlice (w := 4) n55_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s5 : SliceProp true n55_R n55_T (0xff00ff,5,[0,4,1,2],false) :=
  mkSlice (w := 0) n55_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s6 : SliceProp true n55_R n55_T (0xffff,6,[3,2,0,1],false) :=
  mkSlice (w := 0) n55_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s7 : SliceProp true n55_R n55_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n55_B n10_B n10_L (by decide +kernel)
def n55_Z : List SliceD := [(0x55555555,4,[1,3,2,4],false),(0xaaaaaaaa,4,[1,3,4,2],true),(0x3030303,3,[0,3,4],false),(0xf0f0f0f,6,[0,1,4,3],false),(0xf0f0f0f0,6,[0,3,1,4],false),(0xff00ff,5,[0,4,1,2],false),(0xffff,6,[3,2,0,1],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n55_Z_ok : ∀ s ∈ n55_Z, SliceProp true n55_R n55_T s := by
  simp only [n55_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n55_s0
  · exact n55_s1
  · exact n55_s2
  · exact n55_s3
  · exact n55_s4
  · exact n55_s5
  · exact n55_s6
  · exact n55_s7
def n55_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(5,[]),(0,[]),(1,[]),(3,[]),(7,[]),(4,[(0,0,2),(1,1,4)]),(4,[(0,0,2),(1,3,4)]),(6,[]),(4,[(0,0,2),(1,1,2)]),(4,[(0,0,2)]),(6,[(1,2,3)]),(3,[(1,0,1)]),(4,[(1,0,2)]),(4,[]),(3,[(2,0,1)]),(6,[(2,2,3)]),(4,[(2,0,2)]),(4,[(2,0,2),(1,1,2)]),(4,[(3,0,2),(1,1,4)]),(4,[(3,0,2)]),(6,[(1,0,2)]),(3,[(1,0,3)]),(4,[(1,0,1)]),(3,[(2,0,3),(1,1,4)]),(3,[(2,0,3)]),(3,[(2,0,3),(1,2,4)]),(4,[(2,0,1),(1,3,4)]),(5,[(1,0,1)]),(6,[(3,0,2)]),(4,[(2,0,1)]),(3,[(1,1,3)]),(4,[(1,1,2)]),(6,[(1,0,3)]),(5,[(0,1,2)]),(4,[(1,1,2),(3,3,4)]),(3,[(1,1,3),(3,2,4)]),(5,[(3,1,2)]),(6,[(3,0,3)])]
def n55_t : Tabs := (n55_C.map (mkCut true n55_Z),[],[[]],[1,2,3,5,6,8,9,10,12,13,14,17,18,19,21],[0,4,7,11,15,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_tp : TabsP true n55_R n55_T n55_t :=
  mkTabsP (cutsGood n55_Z_ok (by decide +kernel)) (by decide +kernel)
def n55_PM : List Nat := [2,4,8,32,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x20000,0x40000,0x80000,0x200000]
def n55_QM : List Nat := [1,16,0x80,0x800,0x8000,0x10000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n55_C16 := toC16 n55_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_cfg : DagCfg true n55_R n55_T n55_E n55_t 39 39 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n55_PM n55_QM n55_C16 [] := mkDagCfg n55_B n55_tp (by decide +kernel)
def n55_h : List Nat := [2,0,3,1,8,4,5,14,31,35,12,15,32,33,28,36,37,13,17,22,25,6,7,9,18,19,24,26,27,34,10]
def n55_d2 := [[CQ,FZ,GA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l2 : LevelN true n55_T 2 n55_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n55_cfg (LevelN_nil true n55_T 1) rfl rfl (by decide +kernel)
def n55_x2 := toC16 n55_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len2 : 1 = n55_d2.length := by decide +kernel
def n55_d3 := [[CQ,FZ,GB,GR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l3 : LevelN true n55_T 3 n55_d3 :=
  levelStep_fast (nl := 1) (nx := n55_x2) (hintWords 64 85 [39]) n55_cfg n55_l2 n55_len2 rfl (by decide +kernel)
def n55_x3 := toC16 n55_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len3 : 1 = n55_d3.length := by decide +kernel
def n55_d4 := [[DL,EK,FR,FY,GR],[CQ,EK,FR,FZ,GR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l4 : LevelN true n55_T 4 n55_d4 :=
  levelStep_fast (nl := 1) (nx := n55_x3) (hintWords 64 85 [39]) n55_cfg n55_l3 n55_len3 rfl (by decide +kernel)
def n55_x4 := toC16 n55_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len4 : 2 = n55_d4.length := by decide +kernel
def n55_d5 := [[CQ,DL,EK,FR,FW,GC],[CQ,DL,EK,FR,GR],[BW,DL,EK,FR,FY,GC],[BW,CQ,EK,FR,FZ,GC],[U,CQ,DL,EK,FR,GC],[CQ,DL,EK,FR,FU,GC],[AR,CQ,EK,FR,FZ,GC],[T,AR,CQ,EK,FR,GC],[CQ,DL,EK,FR,FV,GC],[S,BC,DL,EK,FR,GC],[AX,CQ,DL,EK,FR,GC],[CQ,DL,DO,EK,FR,GC],[CQ,DL,EK,FR,GD],[P,CQ,DL,EK,FR,FZ],[P,CQ,DL,EK,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l5 : LevelN true n55_T 5 n55_d5 :=
  levelStep_fast (nl := 2) (nx := n55_x4) (hintWords 64 85 [0x9658e48e48e214571c6da38060200e0c521348300e3802689c51401c0a000029c2006]) n55_cfg n55_l4 n55_len4 rfl (by decide +kernel)
def n55_x5 := toC16 n55_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len5 : 15 = n55_d5.length := by decide +kernel
def n55_d6 := [[BW,CQ,DL,EK,FR,GC],[CQ,DL,EH,EK,FR,GC],[AR,CQ,DL,EK,FR,GC],[BC,CQ,DL,EK,FR,GC],[CQ,DL,EK,FR,FY,GC],[S,CQ,DL,EK,FR,GC],[CQ,DL,EK,FR,FZ,GC],[T,CQ,DL,EK,FR,GC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l6 : LevelN true n55_T 6 n55_d6 :=
  levelStep_fast (nl := 15) (nx := n55_x5) (hintWords 64 85 [0x2082202142042b0210008238f0820c208230d0c50c80eb0c10ce3030c400334c0822c30c30c200200a02a0000a9082002208082a050820429c20020020c2082,0x300882020b31420830800990800b20820831432020960c30010710c30175950c30c3081083a405000300c00830880c50c10ef0c00c00c20830cf46eb513c2400,0x4098100000002e0081450010003800001000000020c3088d45d0520884000e81f01f11f00106005f86104104004081f0c20c2b6a04179909d042082]) n55_cfg n55_l5 n55_len5 rfl (by decide +kernel)
def n55_x6 := toC16 n55_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len6 : 8 = n55_d6.length := by decide +kernel
def n55_d7 := [[CQ,DL,EK,FR,GC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l7 : LevelN true n55_T 7 n55_d7 :=
  levelStep_fast (nl := 8) (nx := n55_x6) (hintWords 64 85 [0x20120110410404410e10120820806eb4110e10410420820806cac1104104aa9a27]) n55_cfg n55_l6 n55_len6 rfl (by decide +kernel)
def n55_x7 := toC16 n55_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len7 : 1 = n55_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_L : LowN true n55_R n55_T 8 :=
  lowSearch n55_B n55_l7 (by decide +kernel)
def n56_T : Nat := 0x1357b8541f5fbc5c
def n56_R : List Nat := [0,1,2,3,4,5]
def n56_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,5,13),(4,0,16),(5,3,35)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_B : baseOK n56_T n56_R n56_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s0 : SliceProp true n56_R n56_T (0x5555555555555555,6,[4,2,5,1,3],false) :=
  mkSlice (w := 0) n56_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s1 : SliceProp true n56_R n56_T (0x33333333,5,[3,4,2,0],false) :=
  mkSlice (w := 0) n56_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s2 : SliceProp true n56_R n56_T (0xcccccccccccccccc,6,[4,2,5,0,3],true) :=
  mkSlice (w := 2) n56_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s3 : SliceProp true n56_R n56_T (0xf0f0f0f0,5,[4,1,0,3],true) :=
  mkSlice (w := 4) n56_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s4 : SliceProp true n56_R n56_T (0xff00ff00ff00ff,6,[4,1,5,2,0],false) :=
  mkSlice (w := 0) n56_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s5 : SliceProp true n56_R n56_T (0xffff0000ffff,8,[3,0,2,5,1],false) :=
  mkSlice (w := 0) n56_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s6 : SliceProp true n56_R n56_T (0xffff0000ffff0000,5,[1,0,2,3,5],true) :=
  mkSlice (w := 16) n56_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s7 : SliceProp true n56_R n56_T (0x9999999999999999,7,[3,2,5,4,0],false) :=
  mkEqSlice (src := 0) (dst := 1) n56_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s8 : SliceProp true n56_R n56_T (0x22222222,4,[3,4,2],false) :=
  mkSlice (w := 1) n56_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s9 : SliceProp true n56_R n56_T (0xa5a5a5a5a5a5a5a5,8,[3,1,5,0,4],false) :=
  mkEqSlice (src := 0) (dst := 2) n56_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s10 : SliceProp true n56_R n56_T (0x505050505050505,4,[4,1,3,5],false) :=
  mkSlice (w := 0) n56_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s11 : SliceProp true n56_R n56_T (0xa0a0a0a0a0a0a0a,5,[3,4,1,5],false) :=
  mkSlice (w := 1) n56_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s12 : SliceProp true n56_R n56_T (0xaa55aa55aa55aa55,7,[1,5,2,4,0],false) :=
  mkEqSlice (src := 0) (dst := 3) n56_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s13 : SliceProp true n56_R n56_T (0xaa00aa00aa00aa,4,[4,1,5,2],false) :=
  mkSlice (w := 1) n56_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s14 : SliceProp true n56_R n56_T (0x5500550055005500,5,[4,2,5,1],false) :=
  mkSlice (w := 8) n56_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s15 : SliceProp true n56_R n56_T (0xaa00aa00aa00aa00,6,[1,5,2,4],false) :=
  mkSlice (w := 9) n56_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s16 : SliceProp true n56_R n56_T (0xaaaa5555aaaa5555,8,[3,5,1,2,0],false) :=
  mkEqSlice (src := 0) (dst := 4) n56_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s17 : SliceProp true n56_R n56_T (0x555500005555,5,[2,5,1,3],false) :=
  mkSlice (w := 0) n56_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s18 : SliceProp true n56_R n56_T (0xaaaa0000aaaa,4,[3,1,2,5],false) :=
  mkSlice (w := 1) n56_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s19 : SliceProp true n56_R n56_T (0x55555555,5,[4,1,2,3],false) :=
  mkSlice (w := 0) n56_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s20 : SliceProp true n56_R n56_T (0xaaaaaaaa,5,[3,1,4,2],false) :=
  mkSlice (w := 1) n56_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s21 : SliceProp true n56_R n56_T (0x5555555500000000,4,[2,4,1,3],false) :=
  mkSlice (w := 32) n56_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s22 : SliceProp true n56_R n56_T (0xaaaaaaaa00000000,5,[3,1,2,4],false) :=
  mkSlice (w := 33) n56_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s23 : SliceProp true n56_R n56_T (0xc0c0c0c0c0c0c0c,5,[5,4,0,3],true) :=
  mkSlice (w := 2) n56_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s24 : SliceProp true n56_R n56_T (0xc0c0c0c0,4,[4,0,3],true) :=
  mkSlice (w := 6) n56_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s25 : SliceProp true n56_R n56_T (0x330033,3,[4,2,0],false) :=
  mkSlice (w := 0) n56_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s26 : SliceProp true n56_R n56_T (0x33003300,4,[2,4,0],false) :=
  mkSlice (w := 8) n56_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s27 : SliceProp true n56_R n56_T (0xcccc0000cccc,5,[2,5,0,3],true) :=
  mkSlice (w := 2) n56_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s28 : SliceProp true n56_R n56_T (0xcccccccc,5,[2,4,0,3],true) :=
  mkSlice (w := 2) n56_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s29 : SliceProp true n56_R n56_T (0x3333333300000000,5,[3,4,2,0],false) :=
  mkSlice (w := 32) n56_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s30 : SliceProp true n56_R n56_T (0xc0c0c0c00000000,4,[4,0,3],true) :=
  mkSlice (w := 34) n56_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s31 : SliceProp true n56_R n56_T (0xf000f000f000f,4,[4,1,0,5],false) :=
  mkSlice (w := 0) n56_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s32 : SliceProp true n56_R n56_T (0xf000f000f000f00,5,[0,4,1,5],false) :=
  mkSlice (w := 8) n56_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s33 : SliceProp true n56_R n56_T (0xf000f000,3,[4,1,0],true) :=
  mkSlice (w := 12) n56_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s34 : SliceProp true n56_R n56_T (0xf0f00000f0f,5,[1,0,3,5],false) :=
  mkSlice (w := 0) n56_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s35 : SliceProp true n56_R n56_T (0xf0f0,4,[1,0,3],true) :=
  mkSlice (w := 4) n56_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s36 : SliceProp true n56_R n56_T (0xf0f0f0f00000000,7,[0,3,4,1],false) :=
  mkSlice (w := 32) n56_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s37 : SliceProp true n56_R n56_T (0xf0f0f0f000000000,5,[4,1,0,3],true) :=
  mkSlice (w := 36) n56_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s38 : SliceProp true n56_R n56_T (0xff0000ffff0000ff,8,[3,1,5,2,0],false) :=
  mkEqSlice (src := 3) (dst := 4) n56_B n55_B n55_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s39 : SliceProp true n56_R n56_T (0xff000000ff,4,[1,2,5,0],false) :=
  mkSlice (w := 0) n56_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s40 : SliceProp true n56_R n56_T (0xff000000ff00,5,[0,2,5,1],false) :=
  mkSlice (w := 8) n56_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s41 : SliceProp true n56_R n56_T (0xff000000ff000000,4,[1,2,0,5],true) :=
  mkSlice (w := 24) n56_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s42 : SliceProp true n56_R n56_T (0xff00ff,4,[1,4,2,0],false) :=
  mkSlice (w := 0) n56_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s43 : SliceProp true n56_R n56_T (0xff00ff00,7,[0,1,4,2],false) :=
  mkSlice (w := 8) n56_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s44 : SliceProp true n56_R n56_T (0xff00ff00000000,4,[4,1,2,0],false) :=
  mkSlice (w := 32) n56_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s45 : SliceProp true n56_R n56_T (0xff00ff0000000000,7,[0,2,1,4],false) :=
  mkSlice (w := 40) n56_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s46 : SliceProp true n56_R n56_T (0xffff,7,[3,0,1,2],false) :=
  mkSlice (w := 0) n56_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s47 : SliceProp true n56_R n56_T (0xffff00000000,6,[3,0,2,1],false) :=
  mkSlice (w := 32) n56_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s48 : SliceProp true n56_R n56_T (0xffff000000000000,4,[0,1,3,2],true) :=
  mkSlice (w := 48) n56_B n34_B n34_L (by decide +kernel)
def n56_Z : List SliceD := [(0x5555555555555555,6,[4,2,5,1,3],false),(0x33333333,5,[3,4,2,0],false),(0xcccccccccccccccc,6,[4,2,5,0,3],true),(0xf0f0f0f0,5,[4,1,0,3],true),(0xff00ff00ff00ff,6,[4,1,5,2,0],false),(0xffff0000ffff,8,[3,0,2,5,1],false),(0xffff0000ffff0000,5,[1,0,2,3,5],true),(0x9999999999999999,7,[3,2,5,4,0],false),(0x22222222,4,[3,4,2],false),(0xa5a5a5a5a5a5a5a5,8,[3,1,5,0,4],false),(0x505050505050505,4,[4,1,3,5],false),(0xa0a0a0a0a0a0a0a,5,[3,4,1,5],false),(0xaa55aa55aa55aa55,7,[1,5,2,4,0],false),(0xaa00aa00aa00aa,4,[4,1,5,2],false),(0x5500550055005500,5,[4,2,5,1],false),(0xaa00aa00aa00aa00,6,[1,5,2,4],false),(0xaaaa5555aaaa5555,8,[3,5,1,2,0],false),(0x555500005555,5,[2,5,1,3],false),(0xaaaa0000aaaa,4,[3,1,2,5],false),(0x55555555,5,[4,1,2,3],false),(0xaaaaaaaa,5,[3,1,4,2],false),(0x5555555500000000,4,[2,4,1,3],false),(0xaaaaaaaa00000000,5,[3,1,2,4],false),(0xc0c0c0c0c0c0c0c,5,[5,4,0,3],true),(0xc0c0c0c0,4,[4,0,3],true),(0x330033,3,[4,2,0],false),(0x33003300,4,[2,4,0],false),(0xcccc0000cccc,5,[2,5,0,3],true),(0xcccccccc,5,[2,4,0,3],true),(0x3333333300000000,5,[3,4,2,0],false),(0xc0c0c0c00000000,4,[4,0,3],true),(0xf000f000f000f,4,[4,1,0,5],false),(0xf000f000f000f00,5,[0,4,1,5],false),(0xf000f000,3,[4,1,0],true),(0xf0f00000f0f,5,[1,0,3,5],false),(0xf0f0,4,[1,0,3],true),(0xf0f0f0f00000000,7,[0,3,4,1],false),(0xf0f0f0f000000000,5,[4,1,0,3],true),(0xff0000ffff0000ff,8,[3,1,5,2,0],false),(0xff000000ff,4,[1,2,5,0],false),(0xff000000ff00,5,[0,2,5,1],false),(0xff000000ff000000,4,[1,2,0,5],true),(0xff00ff,4,[1,4,2,0],false),(0xff00ff00,7,[0,1,4,2],false),(0xff00ff00000000,4,[4,1,2,0],false),(0xff00ff0000000000,7,[0,2,1,4],false),(0xffff,7,[3,0,1,2],false),(0xffff00000000,6,[3,0,2,1],false),(0xffff000000000000,4,[0,1,3,2],true)]
theorem n56_Z_ok : ∀ s ∈ n56_Z, SliceProp true n56_R n56_T s := by
  simp only [n56_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n56_s0
  · exact n56_s1
  · exact n56_s2
  · exact n56_s3
  · exact n56_s4
  · exact n56_s5
  · exact n56_s6
  · exact n56_s7
  · exact n56_s8
  · exact n56_s9
  · exact n56_s10
  · exact n56_s11
  · exact n56_s12
  · exact n56_s13
  · exact n56_s14
  · exact n56_s15
  · exact n56_s16
  · exact n56_s17
  · exact n56_s18
  · exact n56_s19
  · exact n56_s20
  · exact n56_s21
  · exact n56_s22
  · exact n56_s23
  · exact n56_s24
  · exact n56_s25
  · exact n56_s26
  · exact n56_s27
  · exact n56_s28
  · exact n56_s29
  · exact n56_s30
  · exact n56_s31
  · exact n56_s32
  · exact n56_s33
  · exact n56_s34
  · exact n56_s35
  · exact n56_s36
  · exact n56_s37
  · exact n56_s38
  · exact n56_s39
  · exact n56_s40
  · exact n56_s41
  · exact n56_s42
  · exact n56_s43
  · exact n56_s44
  · exact n56_s45
  · exact n56_s46
  · exact n56_s47
  · exact n56_s48
def n56_C : List (Nat × List (Nat × Nat × Nat)) := [(42,[]),(21,[]),(10,[]),(13,[]),(6,[]),(33,[]),(25,[]),(41,[]),(39,[]),(2,[]),(31,[]),(11,[]),(1,[]),(0,[]),(5,[(0,3,4)]),(47,[]),(14,[]),(32,[]),(34,[]),(17,[]),(22,[]),(5,[(3,2,3)]),(40,[]),(3,[]),(23,[]),(29,[]),(15,[]),(19,[]),(46,[]),(36,[]),(9,[]),(5,[]),(43,[]),(37,[]),(2,[(1,1,2)]),(17,[(1,0,1)]),(35,[]),(4,[]),(36,[(0,0,3)]),(44,[]),(26,[]),(45,[(0,0,2)]),(48,[]),(27,[]),(46,[(0,1,2)]),(36,[(0,0,3),(1,2,4)]),(11,[(2,2,3)]),(17,[(3,1,2)]),(14,[(3,2,3)]),(15,[(1,0,3)]),(16,[]),(7,[]),(5,[(3,1,4)]),(0,[(1,0,3)]),(0,[(0,2,3)]),(14,[(0,2,3)]),(17,[(0,1,2)]),(11,[(0,2,3)]),(34,[(0,0,3)]),(0,[(0,2,3),(1,1,5)]),(24,[]),(14,[(0,2,3),(1,1,4)]),(17,[(0,1,2),(1,0,4)]),(2,[(1,1,2),(3,3,5)]),(20,[]),(46,[(0,1,2),(2,3,4)]),(47,[(1,2,3)]),(8,[]),(2,[(1,1,2),(0,4,5)]),(46,[(0,0,3),(0,1,2)]),(47,[(1,2,3),(0,0,4)]),(19,[(0,2,3)]),(1,[(3,0,2)]),(34,[(0,0,1)]),(14,[(1,1,2)]),(14,[(3,1,2)]),(17,[(3,0,1)]),(15,[(1,0,2)]),(22,[(1,1,2)]),(20,[(1,1,3)]),(44,[(1,1,2)]),(15,[(1,0,2),(1,1,2)]),(15,[(1,1,2),(1,0,2)]),(15,[(2,0,2)]),(22,[(2,1,2)]),(5,[(1,1,4)]),(15,[(0,0,1)]),(15,[(0,0,1),(1,2,4)]),(19,[(0,1,3)]),(27,[(1,0,1)]),(15,[(2,0,1)]),(12,[]),(5,[(1,1,4),(0,0,5)]),(15,[(1,1,2)]),(2,[(3,1,2)]),(15,[(2,1,2)]),(18,[]),(46,[(1,1,2)]),(45,[(2,0,2)]),(28,[]),(47,[(2,1,3)]),(46,[(2,1,2)]),(8,[(2,0,1)]),(2,[(3,0,4)]),(24,[(3,0,2)]),(30,[]),(2,[(3,0,3)]),(23,[(3,1,2)]),(46,[(3,1,2)]),(36,[(3,0,3),(1,2,4)]),(47,[(3,1,3)]),(16,[(1,2,4)]),(24,[(3,0,1)]),(11,[(0,0,2)]),(19,[(1,0,1)]),(2,[(1,1,2),(3,0,3)]),(1,[(0,2,3)]),(1,[(2,2,3)]),(26,[(0,0,2)]),(2,[(3,0,3),(1,1,2)]),(20,[(0,0,3)]),(15,[(3,2,3)]),(36,[(3,0,3)]),(5,[(1,2,4)]),(3,[(2,1,2)]),(35,[(2,0,1)]),(5,[(1,2,4),(0,0,5)]),(36,[(3,0,3),(0,0,3)]),(22,[(1,1,2),(0,0,4)]),(47,[(3,1,3),(1,2,3)]),(5,[(3,1,4),(1,2,4)]),(5,[(0,3,4),(1,2,5)]),(9,[(0,1,2),(1,3,5)]),(2,[(1,1,2),(0,3,5)]),(46,[(3,1,2),(2,3,4)]),(46,[(0,1,3),(3,1,2)]),(46,[(0,0,3),(3,1,2)]),(5,[(3,1,4),(0,3,4)]),(15,[(1,2,3)]),(34,[(2,0,1)]),(5,[(1,1,2)]),(5,[(0,3,4),(1,1,2)]),(36,[(2,0,2)]),(43,[(2,0,3)]),(36,[(3,0,1)]),(36,[(1,0,2)]),(0,[(0,3,4)]),(11,[(2,0,1)]),(15,[(2,0,3)]),(36,[(2,1,2)]),(36,[(0,0,1)]),(45,[(1,1,2),(0,0,4)]),(16,[(1,2,3)]),(45,[(1,1,2)]),(36,[(0,0,1),(0,1,3)]),(43,[(1,1,3)]),(34,[(0,0,2)]),(45,[]),(46,[(0,0,1)]),(45,[(1,2,3)]),(16,[(1,2,4),(3,3,5)]),(45,[(2,2,3),(1,1,4)]),(45,[(2,2,3)]),(16,[(1,3,4)]),(16,[(1,3,4),(3,2,5)]),(14,[(1,0,1)]),(5,[(2,0,1),(2,4,5)]),(0,[(2,3,4)]),(1,[(1,0,1)]),(29,[(2,0,1)]),(5,[(2,0,1),(1,2,5)]),(45,[(1,1,2),(2,0,3)]),(5,[(2,0,1)]),(46,[(2,0,1)]),(45,[(2,0,3)]),(36,[(3,0,1),(2,3,4)]),(36,[(3,0,1),(0,0,3)]),(11,[(3,0,2)]),(2,[(0,0,3),(2,4,5)]),(11,[(3,0,2),(1,1,4)]),(45,[(0,0,3),(1,1,2)]),(14,[(1,0,3)]),(45,[(1,2,3),(0,0,4)]),(23,[(0,1,2),(2,3,4)]),(45,[(0,0,3),(1,2,3)]),(19,[(1,0,2)]),(45,[(0,0,3),(1,1,3)]),(36,[(2,1,2),(3,0,1)]),(12,[(0,3,4)]),(45,[(0,0,3)]),(8,[(0,0,2)]),(45,[(2,0,3),(1,2,3)]),(36,[(2,0,2),(2,1,4)]),(3,[(3,0,2)]),(45,[(2,0,3),(1,1,2)]),(5,[(3,2,4)]),(16,[(1,2,3),(1,1,3)]),(16,[(1,1,3),(1,2,3)]),(2,[(0,0,3)]),(16,[(2,2,3)]),(23,[(0,1,2)]),(0,[(2,0,3)]),(45,[(2,0,3),(1,2,4)]),(5,[(0,0,4)]),(36,[(2,0,2),(0,1,3)]),(5,[(2,0,4)]),(46,[(2,0,2)]),(45,[(1,2,3),(2,0,3)]),(16,[(3,1,2)]),(32,[(2,0,1)]),(5,[(2,0,2)]),(16,[(1,1,3)]),(32,[(0,2,3)]),(16,[(1,2,3),(3,4,5)]),(5,[(1,2,4),(0,1,5)]),(47,[(1,2,3),(0,1,4)]),(16,[(1,2,3),(0,0,5)]),(36,[(0,0,3),(2,1,4)]),(32,[(0,0,2)]),(35,[(0,0,2)]),(5,[(1,2,4),(3,1,5)]),(47,[(1,2,3),(3,1,4)]),(2,[(1,1,2),(0,0,3)]),(32,[(3,0,2)]),(45,[(1,1,2),(3,0,4)]),(5,[(3,2,4),(1,2,4)]),(36,[(0,1,3)]),(5,[(0,0,4),(1,2,4)]),(5,[(1,2,4),(0,0,4)]),(5,[(2,0,4),(1,2,4)]),(5,[(0,3,4),(1,2,4)]),(29,[(0,0,2)]),(38,[]),(36,[(0,1,3),(2,0,4)]),(5,[(1,2,4),(3,0,5)]),(36,[(3,1,3)]),(5,[(1,2,4),(0,3,5)]),(5,[(3,2,4),(0,3,5)]),(5,[(3,2,4),(0,0,4)]),(5,[(3,2,4),(2,0,4)]),(5,[(3,2,4),(0,3,4)]),(5,[(0,0,4),(1,2,5)]),(36,[(0,1,3),(1,2,4)]),(46,[(0,0,2)]),(42,[(1,0,1)]),(23,[(3,1,3)]),(43,[(1,2,3)]),(17,[(0,2,3)]),(5,[(2,0,4),(1,2,5)]),(43,[(1,1,2)]),(43,[(1,1,2),(0,3,4)]),(38,[(1,0,1)]),(36,[(3,2,3)]),(43,[(0,0,3)]),(23,[(0,0,2)]),(23,[(0,0,2),(0,0,3)]),(30,[(3,0,1)]),(43,[(0,0,3),(2,1,4)]),(23,[(0,0,3),(0,0,2)]),(23,[(2,0,2)]),(23,[(0,0,3)]),(46,[(0,1,3)]),(19,[(0,2,3),(1,0,2)]),(3,[(1,1,2)]),(46,[(0,1,3),(1,2,4)]),(46,[(0,1,3),(2,2,4)]),(46,[(3,1,3)]),(20,[(3,0,3)]),(43,[(3,0,3)]),(46,[(0,0,3),(0,1,4)]),(46,[(0,0,3),(1,1,4)]),(46,[(0,0,3),(2,1,4)]),(46,[(0,0,3),(3,1,4)]),(46,[(0,0,3)]),(43,[(3,1,3)]),(46,[(0,0,3),(0,2,4)]),(46,[(3,0,3)]),(36,[(2,0,1)]),(5,[(2,0,2),(1,4,5)]),(15,[(3,0,2)]),(5,[(2,0,2),(2,4,5)]),(15,[(0,0,2)]),(15,[(2,2,3)]),(36,[(1,1,2)]),(36,[(0,0,2)]),(43,[(1,2,3),(3,1,4)]),(2,[(0,0,4)]),(36,[(2,1,2),(2,0,4)]),(36,[(0,1,2)]),(15,[(0,0,3)])]
def n56_t : Tabs := (n56_C.map (mkCut true n56_Z),[],[[]],[2,3,4,6,10,11,12,13,15,16,17,18,19,20,22,24,25,26,27,28,34,36,38,43,44,45,47,48,49,50,52,54,56,57,60],[0,1,5,7,8,9,14,21,23,29,30,31,32,33,35,37,39,40,41,42,46,51,53,55,58,59,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_tp : TabsP true n56_R n56_T n56_t :=
  mkTabsP (cutsGood n56_Z_ok (by decide +kernel)) (by decide +kernel)
def n56_PM : List Nat := [4,8,16,64,0x400,0x800,0x1000,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x400000000,0x1000000000,0x4000000000,0x80000000000,0x100000000000,0x200000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x10000000000000,0x40000000000000,0x100000000000000,0x200000000000000,0x1000000000000000]
def n56_QM : List Nat := [1,2,32,0x80,0x100,0x200,0x4000,0x200000,0x800000,0x20000000,0x40000000,0x80000000,0x100000000,0x200000000,0x800000000,0x2000000000,0x8000000000,0x10000000000,0x20000000000,0x40000000000,0x400000000000,0x8000000000000,0x20000000000000,0x80000000000000,0x400000000000000,0x800000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n56_C16 := toC16 n56_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_cfg : DagCfg true n56_R n56_T n56_E n56_t 290 290 536870911 35 29 536870912 0x4000000200000010000000800000040000002000000100000008000000400000020000001000000080000004000000200000010000000800000040000002000000100000008000000400000020000001000000080000004000000200000010000000800000040000002000000100000008000000400000020000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n56_PM n56_QM n56_C16 [] := mkDagCfg n56_B n56_tp (by decide +kernel)
def n56_h : List Nat := [5,9,6,12,11,2,3,24,10,4,13,42,34,16,23,19,27,8,7,1,0,26,57,20,60,64,40,15,36,29,18]
def n56_d3 := [[CE,EA,FH,GC],[CF,CU,EZ,GK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l3 : LevelN true n56_T 3 n56_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n56_cfg (LevelN_nil true n56_T 2) rfl rfl (by decide +kernel)
def n56_x3 := toC16 n56_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len3 : 2 = n56_d3.length := by decide +kernel
def n56_d4 := [[CE,EB,FH,GC,HF],[CG,EA,FH,FR,GC],[CF,DL,EK,EZ,GM],[BD,CF,EK,EZ,GK],[CF,DL,EZ,GO],[CF,DL,EZ,FG,GM],[CF,CU,FG,FR,GK],[BD,CF,CU,EZ,GC],[BD,CF,EZ,FG,GK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l4 : LevelN true n56_T 4 n56_d4 :=
  levelStep_fast (nl := 2) (nx := n56_x3) (hintWords 512 56 [0x48e46ff919d60d068048a44b1]) n56_cfg n56_l3 n56_len3 rfl (by decide +kernel)
def n56_x4 := toC16 n56_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len4 : 9 = n56_d4.length := by decide +kernel
def n56_d5 := [[CF,DL,FG,FR,GJ],[CQ,DL,EZ,FG,GJ],[CQ,DL,FD,FG,FR,GJ],[H,CQ,DL,FG,FR,GJ],[CQ,CU,DL,EZ,GC],[BN,CM,DL,EK,HA,HD],[AM,BN,CM,DL,EK,HD],[BA,BN,CM,DL,EK,HD],[CQ,DD,FH,FR,GC,HF],[CG,DL,FR,GP,HF],[CG,DL,EK,FA,GN,HD],[CE,EB,EK,FH,GC,HD],[CG,EB,FH,FR,GC,HF],[CQ,DL,FA,FH,GN,HF],[BI,CF,DL,EK,EZ,GC],[BD,CF,EK,FG,FR,GK],[BD,CF,EK,EZ,GC],[BE,CQ,EK,EZ,FG,GC],[CQ,DL,EK,EZ,FG,GM],[BD,CQ,EZ,FG,GC],[CF,DL,FG,FR,GO],[BK,CF,DL,EZ,GC],[BI,CF,DL,EZ,FG,GC],[CF,DL,FG,FR,GK],[BD,CF,CU,FG,FR,GC],[BD,CF,FG,FR,GK],[BD,CF,EZ,FG,GC],[CQ,DL,EZ,FG,GO],[BK,CD,DL,EZ,FG,GC],[BK,DL,EZ,FG,GO],[E,BK,DL,FG,FR,GO],[BE,CQ,EZ,FG,GC],[CQ,DL,EZ,FG,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l5 : LevelN true n56_T 5 n56_d5 :=
  levelStep_fast (nl := 9) (nx := n56_x4) (hintWords 512 56 [0x23c0a4a753a40049241e8140123114881722589389c773b938ee73219dca2402002cee0a030f00c06030180c7c03018f03c031cc90063c1c0ec703a8e4e872,0x1e8924e3d028148e473c1e24c243c0140a787f8140a3e5cb0583262bb049c7060ae472395cae490064011c0c06030180c069211cd27c1e91c8e473ec94d27c,0x609e07a575f0f216573c090f106933060c7d3e0f47a80239f655293e11c7876951d4e43e3a1d8e9283a1c8e9293aa1650853b1c07c743b1d0e0743a9c8e872,0x42c00789392000be238180c3e218e4490b2b890f126]) n56_cfg n56_l4 n56_len4 rfl (by decide +kernel)
def n56_x5 := toC16 n56_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len5 : 33 = n56_d5.length := by decide +kernel
def n56_d6_0 := [[BT,CQ,DL,FG,FR,GC],[BW,CQ,DL,EZ,FG,GC],[CQ,ED,FH,GC,HF],[CQ,EG,FH,FR,GC],[CQ,DL,ED,FG,GC],[CQ,DL,EK,FA,GJ,HD],[CQ,DL,EK,FG,FR,GJ],[CQ,DL,FG,FR,GJ],[BC,CQ,FG,FH,FR,GC],[BC,CG,FH,FR,GC,HF],[BC,CG,EK,FA,GC,HD],[BC,CQ,FA,FH,GC,HF],[CQ,CU,DL,FG,FR,GC],[BC,CF,DL,FG,FR,GC],[BC,CQ,DL,EZ,FG,GC],[CG,CI,DB,EK,FH,GC,HD],[CG,CI,DL,EK,FA,GC,HD],[O,BY,CQ,DL,EK,GX,HD],[AM,CQ,DL,EK,FR,GQ,HD],[BA,CQ,DL,EK,FR,GQ,HD],[CH,CQ,DL,EK,FA,GC,HD],[BN,CG,DL,EK,FA,GC,HD],[O,BN,CQ,DL,EK,HA,HD],[BN,CM,DL,EK,FH,GC,HD],[O,CQ,CR,DL,EK,GW,HD],[O,AM,BN,CQ,DL,EK,HD],[BN,CM,DL,EK,GW,HD],[O,BA,BN,CQ,DL,EK,HD],[BN,CM,DL,EK,GX,HD],[AM,CQ,DL,EK,FO,FR,HD],[BA,CQ,DL,EK,FO,FR,HD],[CQ,DD,EK,FH,FR,GC,HD],[G,CQ,DL,EK,FA,GZ,HD],[G,CQ,DK,EK,FR,GW],[CG,DL,EK,FR,GP,HD],[BL,CG,DL,FR,GC,HF],[CE,CG,DL,EK,FA,GC,HD],[BJ,CG,DL,EK,FA,GC,HD],[CE,CG,DB,EK,FH,GC,HD],[BR,CG,DL,EK,FA,GC,HD],[CG,EB,EK,FH,FR,GC,HD],[CG,DL,FG,FR,GC],[CQ,DL,FH,FR,GP,HF],[CQ,DL,EK,FA,GP,HD],[BL,DL,FH,FR,GP,HF],[BL,DL,EK,FA,GP,HD],[F,BL,DL,EK,FR,GP,HD],[BL,DL,FG,FR,GC],[CM,CQ,DB,EK,FH,GC,HD],[CQ,DL,FA,FG,GC],[CE,CQ,DL,FA,FH,GC,HF],[BJ,CQ,DL,FA,FH,GC,HF],[CQ,DL,EK,FA,FH,GN,HD],[N,CQ,DL,EK,FA,GC,HD],[CM,CQ,DL,EK,FR,HA,HD],[CM,CQ,DL,EK,FR,GF,HD],[CM,CQ,DB,DL,EK,GX,HD],[AM,CM,CQ,DL,EK,FR,HD],[BK,CF,DL,EK,FR,GC],[CF,CQ,DL,EK,EZ,GC],[BD,CF,EK,FG,FR,GC],[CF,DL,EK,EZ,GC],[CQ,DL,EK,FG,FR,GO],[BK,DL,EK,FG,FR,GO]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l6_0 : LevelN true n56_T 6 n56_d6_0 :=
  levelStep_fast (nl := 33) (nx := n56_x5) (hintZip n56_h 1051 (hintWords 32 102 [0x18cffd8c6318cffd1ffa3e8fa18c43188213fff90842118c6318c41088f8b1f1085ff8be2c0802a085410be2d6042b7e10fffffb7ed4002821098017f36b03ff,0x318c63f4fd3ffa7f1467c4c6099f13182a0854b7edfcdbf6c7e9fb504c60bffffd8c6318c6318cffffffffffffd8c6318c21084210846318c63084213e4fffff,0x852b19f6319ff884cfc19fb7c63d0d83f8d8cd0b42fffff16b5af8be2f884210be2f8adfffc5fb0b36fdbff17fe2d7ff6fd856d084258be2f8adfb5ad617c42,0x3fff801ff801fffe1f16be2c0f0317c5fffff40028210c43603e2ce6d6fffff60190ffc4cffd9affd8cfffff67d08633ffffc21ffd8c8419f6319ffb09f2109f,0x42fffe21463f1085297fff9d23ff98ad323fff97f2403df07c1ff849f10b02f885fc0be2173e217fe217f021380215042a085f17f1fc7fffb7d8c6439ffffff,0x21f833ec67dbf0fc85fffe1e7fe1ffd8cfb19fce48c631902109fe10a561000213ff27fffffffffffe4ffd6bdffeb5ad625897f59be829625ffffffa0a86ffff,0x3fffff39fffffffffffffffffc9ffffe4f93ffffcdcfffffce7fffffffffffffffe4ffffffffe427c1c07c0e07c0e001c06318c6000c6000cffffff801fcc000,0x180701c0a028e0500ea304c1304015042a7f9ffb9c0039d4002826305f403e0f81c0701c00380c6318c0018c00199cdb39b6400b4320066cc6318fffffffff86,0x3f0ffddffe1dcff3ff003ffffc00fff1fffc00fd1c0f8bff1001fb3aceb7ed673ad607f2087ff0b7ed6fdbe0b4016b4fe007fe810bfffd25f37e9fffd08a23ff,0x2dfb7edfb2ed6ffed6e5bf6b5ac0e0380ffdc0f83e07001fc7f1f00318f81c0ff3fcffc00fffe0703ffc7f1ffffffffffffffffffffffc3ff87e10ffff3fffff,0x7fffb7edfb7ed9b7ed6ffedcb7ed6b5adfffedf]) (hintWords 512 56 [0x2b95cae5721938b0582c160b05229148a44e271389c4e271389c4e271389c5028138a05027140a04e28944a050271208e4723114883b1d8fc7e3e208ec763f,0x42a107680401c50080389c4e271389c4e27127138fa4f27138a27d3e1f0763b3e1f0e125384924673399dcee72399c8e472911c8e673381c0e073399c0e257,0x5c4a24eb5942dd6b275a2ce4eb24ba949a9726920f8782391a468893110ec743a1f0ea741f1d0e922439d0e8763a210e83b1d9d24c7c1f2190c3e3e2110a85,0x39b74ee77959dcee3e1f0f8763e1d8f4763b1d8ee5d2d4bcb49b2c269389c4e28cae564e351a8d44335134d46a3522cd46b3b9c1912a5d2e6532752ca564b8,0x5f11968572b9a9b871389a8d44e271dcee773b9dcee77271dce6433b944ee7727375bd2b3b9dce271351a89c4e3b9dcee773b9dcee4e3b9cc8677289dcee4e,0x3a1d09c4e270ec767d989d0d2743e1d1fc691e91c8e479811cd2ff2391c8e477f91c8e472391c7c3d1d8ecea752b8ece9285bc9d642797cb08d2f4b945ce46,0xc160b0582c1608b982c160b0582c160b0582b960b0582697fbfcd2ff7fbfdfeff2391e604734c088f3223c088e7c3e4ca027c1f1a4f83e3e0f47a69])) n56_cfg n56_l5 n56_len5 rfl (by decide +kernel)
def n56_d6_1 := [[CD,CQ,DL,EK,EZ,FG,GC],[BI,CQ,DL,EK,EZ,FG,GC],[BD,CQ,FG,FR,GC],[BK,CF,DL,FG,FR,GC],[BK,CF,DL,FR,GC],[CF,CQ,DL,EZ,FG,GC],[CF,EC,FG,FR,GC],[BD,CF,DL,FG,FR,GC],[BD,CF,FG,FR,GC],[CF,DL,EZ,FG,GC],[CQ,DL,FG,FJ,GC],[CQ,DL,FG,FI,GC],[CQ,DL,FG,FR,GO],[BK,CQ,DL,EZ,FG,GC],[BK,DL,FG,FR,GO],[BK,DL,EZ,FG,GC],[CD,CQ,DL,EZ,FG,GC],[CQ,DL,EZ,FG,FK,GC],[AA,CQ,DL,EZ,FG,GC],[BI,CQ,DL,EZ,FG,GC],[CQ,DA,DL,EZ,FG,GC],[BA,CM,CQ,DL,EK,FR,HD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l6_1 : LevelN true n56_T 6 n56_d6_1 :=
  levelStep_fast (nl := 33) (nx := n56_x5) (hintWords 512 56 [0x30a07a3d9a8187c3b1f0ec0c3b1e8189c1b1d86c363b060300c0c060180c0603018180606018183b0303018069809268fd820000a002395e0800028026704,0x1f0902e3e0b95c7a171ecdcae171c9382e3c6e86c481b2b8140a1b271d4363f1e0fc3675120f880409b090803e2b8140a403a2150a741e8187a061f1f4f83e,0x281401350311c883c2211c0c05028f4ae3d1f0f8863c1f15c7a3d2b8f8763e1d8f4763d1d86c363b0d86c76401f0e480401c900723d1c90072401c86c801b,0x1f214783d428f0788583a14783e1d8f8763d1d8f4763c0d86c781b0d8902e3d1e8f02e24238908f370b91c0a0523ce00a05238f08e3c239188e24239e08e00,0x3a0f0e8763a0f4e83c3a1f0e8750da14763c4286c76241f1d0e939849d0e87602814e88402814e83b1da150a3d840f47c3e1e41c7d071e0f47a3c1e2147885,0xbce00a0523cf078471e0f08e3d848f47c3e3e9f07c7c808f47b3c808f8763e1d8f4763d1d938361b848f8e93b849d0ec741e9d274743e1d0363c0d9d8783e,0xe40c05030e48e39238000a050010072050285c8e06238e40c051205c2e050b81448051205dfa051e0f0783c1e05c0a170285c7805028f048471211c2f37,0xb8140a17000f80c3c030000c060005c0c05030f8763e1d8000a050005c36050286c76061d86c0c050001400050b8142e000b8140a17000f00c3c030000c06,0x295cae572bb0572c185304ae5760cf4ae70219c086572b95cae3927304e0401cae472245c8e572395c90072b91ccd972395c8e572050001400050b8147c00,0x27304e024201008039200e66c402010072401cc2cae78121e04805238166e17239e00a059f1e078781e0908c783c4f448783c11c8e00028140006221100c05,0x1205cae051e0f0783c0b8140a171e0140a3c12090f13f121e02f370bcf80a053c0f0f03c3c15cae572bb0680c185304ae5760cfcae70219c086572b95cae39,0x28161c05028140a05220180a06000000a050001400471e8000c009f11c00000011c8c0086800ae5700000014103000003c030000005000142e050b8144805,0x9c0008e00000908c000050a2000003f5fa00000000c00030000a00028140abe028140047028008c05878140a05028140a05030148806000000b0e029180a05,0x252b20044c9000030f0a005000000006230022600890f0000000018003c1e2f80000239e000008842c0078]) n56_cfg n56_l5 n56_len5 rfl (by decide +kernel)
def n56_d6 : List (List Nat) := (n56_d6_0 ++ n56_d6_1)
theorem n56_l6 : LevelN true n56_T 6 n56_d6 := (LevelN_append n56_l6_0 n56_l6_1)
def n56_x6 := toC16 n56_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len6 : 86 = n56_d6.length := by decide +kernel
def n56_d7_0 := [[CQ,DL,EW,FR,GC,HF],[BU,CQ,DL,EK,FR,GC,GX,HD],[A,CQ,DL,EK,FR,GC,GR],[AI,CQ,DL,EK,FR,GC,GR,HD],[CQ,DL,EK,FR,GC,GR,HF],[O,CQ,DL,EK,FR,GR,HD],[BW,CQ,DL,EK,FA,GC,HD],[BW,CQ,DL,EK,FG,FR,GC],[BW,CQ,DL,FG,FR,GC],[BW,CQ,DL,EK,FR,GC,GG,HD],[O,BW,CQ,DL,EK,FR,GX,HD],[CQ,ED,EK,FH,GC,HD],[CQ,EH,FH,FR,GC,HF],[AF,CQ,ED,EK,GC,HD],[AS,CQ,DL,EK,FR,GC],[CQ,DL,EH,FG,FR,GC],[CQ,DJ,DL,ED,EK,GC],[CQ,DL,EF,EK,FR,GC],[A,CQ,DL,ED,EK,GC],[CQ,DL,ED,EK,GC,HF],[AO,CQ,DL,ED,EK,GC],[J,CQ,DL,EK,FR,GC,HF],[CQ,DL,EG,EK,FR,GC],[CQ,DL,EK,FR,GC,GH,HF],[AR,CQ,DL,FG,FR,GC],[CQ,DL,DX,EK,FR,GC],[CQ,DL,ES,FR,GC,HF],[CQ,DL,EK,FR,GJ,GW,HD],[A,CQ,DL,EK,FR,GC,GJ],[CQ,DL,EK,FR,GJ,GX,HD],[CQ,DL,EK,FR,GC,GJ,HF],[CQ,DL,EK,FH,FR,GJ,HD],[CQ,DJ,DL,EK,FR,GJ],[A,CQ,DL,EK,FR,GJ],[CQ,DL,EK,FR,GJ,GY,HD],[AK,CQ,DL,EK,FR,GJ,HD],[CQ,DL,EK,FR,GJ,HF],[AO,CQ,DL,EK,FR,GJ],[BC,CQ,DJ,EK,FH,FR,GC],[BC,CQ,DL,EK,FA,GC,HD],[BC,CG,EK,FH,FR,GC,HD],[BC,CQ,FH,FR,GC,HF],[BC,CQ,EK,FA,FH,GC,HD],[BC,CQ,EK,FF,FH,FR,GC],[BC,CQ,DL,EK,FG,FR,GC],[BC,CQ,DL,FG,FR,GC],[BC,CP,DL,EK,FR,GC,HD],[CQ,DL,EY,FG,FR,GC],[CQ,DB,DL,EK,FR,GC,GE,HD],[AC,CQ,DL,EK,FR,GC,GU,HD],[O,AC,CQ,DB,DL,EK,GC,HD],[AC,CQ,DL,EK,FN,FR,GC,HD],[AC,CQ,DL,FG,FR,GC],[CE,CQ,DL,EK,FH,FR,GC,HD],[CG,CI,DL,EK,FH,FR,GC,HD],[CI,CQ,DB,EK,FH,GC,HD],[CI,CQ,DL,EK,FA,FH,GC,HD],[CI,CQ,DL,EK,FR,GC,HA,HD],[M,CI,CQ,DL,EK,FR,GC,HD],[CI,CQ,DL,EK,FR,GC,GF,HD],[CI,CQ,DB,DL,EK,GC,GX,HD],[AM,CI,CQ,DL,EK,FR,GC,HD],[CI,CQ,DL,EK,FP,GC,GW,HD],[CI,CQ,DL,EK,EM,FR,GC,HD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l7_0 : LevelN true n56_T 7 n56_d7_0 :=
  levelStep_fast (nl := 86) (nx := n56_x6) (hintZip n56_h 2698 (hintWords 32 102 [0x16bf856b12c5f9ae739ae6b9afe35a1a949bf39ffe09cfe00701f180b3f940501405014e39cc63f8ce3380036140c017f32cfe52148521405394a57148329085,0x3f488bf13084640808318224c92912c0958a2990852525294c922495294ae735ad652ad6042d0bfac602acab1b16b1ac7ffad642aca52bd2932bf39ffebfac5f,0x3e318be318b4218b4218be3189c3188631319fd63e7c7c5ff88429898260b1039e1f8421f1b196f8fe3d0003b00033d863009c018c6218d8c11c4239cc211a9f,0x880903f47d1f47d010a0214210841084210842042108428211082111e4a2452c5292fc5f17ff8f8b5fffc4c130421084c1305ffffe2ffc5f87e10f8c4cfb20c,0x3ffffffffffff6318c6318c6318c6318c6318c67fec6318c6318c633ff6318c6318c21084f9084210842118c6318c6119ffffe108421084210908447fe422088,0x2769da610cc219fe799e67f9d8f3ce6610cc219ce7398bff1104821104411024091f47d0842102210442108821108211023884711c47104214084820882fffff,0x18cfb18cfb18cfe98c633ff6318c7318cc319f6318c6318c67d8c6318c65a1685a16866d0b620c1b18c6319067fffffec7b1edfb042108421084210da769da76,0x3ffffffffffff1ffff087e10fcf63dbf4fd2d43d03f1042209c4108a8215334cd336cd3e7ce694a5281c8adfb7ed6b5a9fb504108a9fb535fd7f18c63ffd6b1f,0x3fff9fe1104413882117c42ffeffbffffffefff882115ff7ffeff3dffffffe1c8affffffffffff3fcffffff087e1ffc3f085e1f084210842108421f8421087ff,0x5ff8b34cd0992229441c5416684a1297ffef921088222ff47ee8fa3e84210865fff3dd8761d88213e4631083b10427ff72108422084420844118c21fe7fffff,0x7721084210842108421084b9084630e45ad6422d6762d8c5ac8b5ce6b5ad0b020ab0146562cab21488223e8fa108423e2f8904113e840848210844108841088,0x18cfe18cfb98cfb18c1b3eb9cd652ad6042d0bf80ab2acec5ac6c5b18b590ab294bffffe42108421097bdef7bdef7bb0642108c3b0ec3b0ec6109f2318460eec,0x19f67d87614ec615839cc67b16c5b16c5294a5c4cb3f94f62b0e5ffffffe31fc63ffc618c6318c6318c633ffffffffff10fc21f6418c633ff633ff633ff633fa,0x13fb8017b8000b801f07c60000800100400000b8c0018ce338ce000d840300321000b908421080010840008419083ffffff94e5397e59e27f9fe7828e0799587,0x169225292afff4a4493253f4fd255afff5ff4b589cb5ffeb5fc3358beb588335cfeb5dd735cd6b5ad7f1ad375a5235a529925264c86bfa5245fd3f4a5223253f,0x3e6f8c7f19042fffe3f8ffff886227cdf37fff1fd739ad6b5ad6b5ac085a34b5fd630156522d6458d8558feb58c9f5ac855948b5912b4ad294a4694c92932504,0x16b5ac4b12c635fc6b18c4358d7a1685fb7ec2b685f17c421085f17c4310c421084318c5ff8c6218c56fffe2fd856b5ac2ffc4218c42bafeb18bff4a7e6d4bf2,0x124ffc8412d62210d29192917fe2f98df4ad2b4a6494993222d244a5245ffe9488893253f4fd24d2d62fad7f17f42fad6210842f8be2fad7715fe2fffff17fe2,0x842104318862188421088318c4210c4310c4b5ad77bad77be96bf8c6322d6421084b8d6b18feb58fe3f8c841fc832116bb908b59084210842106420fff21124,0x423184137c4631a86f9bf131bff318c6319060184631be10844208c63fd861fc03fb586318f4308ec318c21d0b4221084110821886210842188622108411082,0x6367fecfb3ecfe99ff908427c8421084210842319f27c832106420c841fc832107f2118c607f30ce1f087e1785ad087ff0909ff903f09084213e4294a50845f,0x7ff8c7a0007800067b0c601380318c431b19f08421188431fc7608601b5ac31e8611d86108421d7fffffc42087e1ffffff87e8421010fffffffffffffafebec,0x5f60ad0b4050b0b3685bf06418c60c5ff8c6317fe318c5a10c5a10c5f18c4e18c431898c66b18b62c2b684210ce31584c18c5fb3056c66d6b58f6b32cc1ffe3,0x320f806080320700f83e0e007ec003999181801e6d0b42c004336001d0ce6d685a04262042194a080044fd24000a551342d0b1fc7c5ad6be260c5f6084210983,0xeb7edfb001f7580087edfb7ff680396803e080340801c080320180766019618210f98b229bef37e294963237de94981f07c0e0380e001c0c8399c83f9c8340,0x1292a7dfa37e837fe60181f0ffe847fe8123e8ffd0822088fd7e8421084202840113837ffffca02fc2604e8d37d062d4610701f0381f03800703f83fce0062c0,0x3f5280a707e8d4a529ffa74280e527cc824e954a4a9115354ce8d318b5]) (hintWords 512 56 [0x271349a3d1e8f8583e1e8f6463e1d8f8763b1e90c763b1d90859221d8f87c3d1e8ec763a1609c4e2b1186432311809c4e2f170b85a191186432230c88c3219,0x21c98b0582c160ae572b95cae59210824c57219386056180bc5e30178c0a8542994c9c4e271389c4e271389c4e28944a2519293a48512713c9c4e27c909c4f,0x170b85c2e1709c5c271389c5c271389c4e271389c5c271b9686e381c0b85c2e1b8b870381b8dc5c2e1b0b86c2e1b0b86c2e1b0b86c2e1b0d85c361b0d8ac56,0x1d8f8763d1d8f4763b1d8ec843b218ec863b1d8ec763b26174ba5d2ec94be5f2f178bc5e2f09c4e2713974ba2713c904e27170b8b4272d09c5c271389c4e2e,0x351a8d46a351a8d46a1a8ccd43535174d619381a8de351809c4e2e370b8d42e369acd46a1a8d4ba5d25188942311928464a11928323d2c8f47c3e1f0f47a3e,0x1b0d8ba6b359ac3279301c0e06a350d46a70351bc6a70170b8d46a350b85c2e170b85c6a351b4e070351a8d46a94ca0e46a391c8d46a351a8d4603549cd419,0x361f6547138cb50071961c4e271389c4e24e271389c4e271389c4e27144a32a271f50252969489d2b271444c7f3a1f6584d95938e84d389c44e7e938acfb2a,0x4ccc89a4d4d10d325008936624d26cc92f31269352e3e1f0f87c3b1d8ec763b1d9091e3b499c4e2572b908ae57379b0b330364aa5e83214a4d92e9520c7528,0xa113a813827])) n56_cfg n56_l6 n56_len6 rfl (by decide +kernel)
def n56_d7_1 := [[BA,CI,CQ,DL,EK,FR,GC,HD],[CQ,DL,EK,FR,GC,GS,HD],[BY,CQ,DL,EK,FR,GC,GX,HD],[O,BY,CQ,DL,EK,GC,HD],[CQ,DL,EK,FH,FR,GC,GQ,HD],[CQ,DL,EK,FR,GQ,GW,HD],[CQ,DL,EK,FR,GQ,GX,HD],[CH,CQ,DL,EK,FH,FR,GC,HD],[BN,CG,DL,EK,FH,FR,GC,HD],[BN,CQ,DL,EK,FA,FH,GC,HD],[BN,CQ,DL,EK,FR,GC,HA,HD],[M,BN,CQ,DL,EK,FR,GC,HD],[O,BN,CQ,DL,EK,FH,GC,HD],[CQ,CR,DL,EK,FR,GC,GW,HD],[AM,BN,CQ,DL,EK,FR,GC,HD],[O,BN,CQ,DL,EK,GW,HD],[BA,BN,CQ,DL,EK,FR,GC,HD],[O,BN,CQ,DL,EK,GX,HD],[BN,CM,DL,EK,GC,HD],[CQ,DL,FH,FR,GC,GT,HF],[CQ,DL,EK,FA,GC,GT,HD],[CQ,DC,DL,EK,GC,HD],[CQ,DG,EK,FH,FR,GC,HD],[CQ,DL,EK,FH,FO,FR,GC,HD],[CQ,DL,EK,FO,FR,GW,HD],[CQ,DL,EK,FO,FR,GX,HD],[CQ,DL,EK,FE,FR,GC,HD],[G,CQ,DB,EK,FH,FR,GC,HD],[G,CQ,DL,FH,FR,GC,HF],[G,CQ,DL,EK,FA,FR,GC,HD],[G,CQ,DL,EK,FA,GC,HD],[G,CQ,DL,EK,FR,HA,HD],[G,CQ,DL,EK,EQ,FR,GC,HD],[G,CQ,DL,EK,FR,GF,HD],[G,AF,AW,CQ,EK,FR,GC,HD],[CQ,DD,DL,EK,FR,GC,HD],[G,CQ,DL,EK,FR,GU,HD],[G,CQ,DB,DL,EK,FR,GX,HD],[G,BQ,DL,EK,FR,GW,HD],[A,G,CQ,DL,EK,FR,GW],[G,AM,CQ,DL,EK,FR,HD],[G,CQ,DL,EK,FR,GW,HF],[B,G,CQ,DL,EK,FR,GW],[G,BA,CQ,DL,EK,FR,HD],[G,CQ,DK,DL,EK,FR,GC],[BR,CQ,DL,EK,FH,FR,GC,HD],[BL,CG,DL,EK,FR,GC,HD],[CG,CQ,DB,EK,FH,FR,GC,HD],[CG,CQ,DL,FH,FR,GC,HF],[CG,CQ,DL,EK,FA,FR,GC,HD],[CG,CQ,DL,EK,FA,GC,HD],[CE,CG,DL,EK,FH,FR,GC,HD],[BR,CG,DL,EK,FH,FR,GC,HD],[CG,DB,EK,FH,FR,GC,HD],[CG,DL,FH,FR,GC,HF],[CG,DL,EK,FA,FR,GC,HD],[CG,DL,EK,FA,GC,HD],[X,CG,DL,EK,GC,HD],[CG,DL,EK,FF,FR,GC],[CG,DB,DL,EK,FR,GC,HD],[CG,DJ,DL,EK,FR,GC],[O,CG,DL,EK,FR,GC,HD],[CQ,DL,EK,FH,FR,GP,HD],[BL,CQ,DL,FH,FR,GC,HF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l7_1 : LevelN true n56_T 7 n56_d7_1 :=
  levelStep_fast (nl := 86) (nx := n56_x6) (hintZip n56_h 1945 (hintWords 32 102 [0x17f4c529488c94fd798a5318a651f846468bfff8842118cf88851318c6f89bf1084217fc9489334d129925264c86b0252558e2948922325254b7fea4ccd286a5,0xc8f9bfe698c96a7f469be6535293793fa7fe6ffcc030108fc1bff99a001024ffdbff91a0320204a4894a4c9411698a5292afff499292a52948d2949932fafe9,0x4617cca699088a3fffffc8423e892108423e5420a82f908ffbf4f982d37c42fffe21463f1084214a421085ff884210b6217fdffd0c069bfff993ffd23ff99ad,0x3ff0101f87f39f8080e7f9ffffec1b07ff9084f908427884e10949ce30a17f32be25fbcb4fce70a3e22fbe2517ca6298a6298a5294a6298b434cd1344c5320ad,0x21a47f13d107fa2283a281ffc348883141c410a286a1a268990641846118df350df344df320df308c6318df350df318c6ffc06323ff098c2318c68988007c9f,0x3ff12405ff3ff2a422ffc3f314df2c9094a111414bfffe45294b294a4948bff908518c8521485fa465231a5237d0832be34a75f18fe3f885f1a105294bf2abe5,0x32000408211462f49800319204fff0fc21cfff9cffffffffff297fff109ee7084f801f213e007f8007fe3fb18cf8fde97c80423f49ce91fa489fc4d291b9c,0x3e5000b24a85ff98a62a3494fd7f4afff4a4c94ad234a5299252012529fa613324094a529fad3f5fd3f49929225294c9294fd3fff39ffff9ffc4c68d3ffa18c6,0x3fffffc427d6bfafeb58d6b5ac4b12d6bfafeb5afff5a53f5afe9fa7e94a53f4f9252191f5fd2bffd29325234a529324498a7edfffffffe939d229498c9fc826,0x3fffffffffffffbd2931bffffbfffa53f4dd29ba5294c93f4a53f4a56bffd6b5ad6bffd6b5fd7f5ffff5ad645ad6b22d6b5fd635ad7f5ffffffffffa53ff98df,0x39f300063000431021084209cc0f7909fe109f00085000a52942a51000fd1a6f9944348c84037ffafebffffcfefff8421f9cff6b7ed617fe2b39d61318216302,0x5439cc6420ce318c631cc67ca57000eff39ff801ffb080033ec2318c631c003bdfe7be007d842308c6318c001bf07fe4201082109ff90210fca128417b83ff,0x83e5283e0f93ff837ff3340020493837fff9bff09ce1083ff0739ce7c00f9c003fc3f08421a7ff48ff91300063080837d010844007c00f90a02fcc0018c5,0x5f85c0039c0001c00701f6018007dcc0038c601806000c0318c001cc6318c6318007d8c631ce001ceff39ff801f67d9f6318c67c0007c0d00000003e000000,0x1c070e001c0001c0700000004210802108420004200041ff839ce73e007ce001fe108421000000701c04e600700f00000000000140508020004a0007e007c85,0x184210800100420080010804210841ff80e001c0001c070042108021084200040d681ad6b5a0035a108421000006b40d68000001a100420681a007fe000000,0xfc000fc03f087e0fc01f6fced3843f08400080009cc0ffffe1094002801fffc3f2b4a0e03900400000000380e0000100401f81c0008421080010042108020,0x3fff93e6f9bff213ed001fce001fe7fedfb5ad6b5a09cc00035e5000bf087e56b4a0e03e0383e00000108421000210003f04000000100401f3c0000c03ffffff,0x18c633ec67d8c2001f2709f2001f0301f6108c2318c633e0013fe213fc213e0011846318c61184003f75fd79cffe94fcd597e5f37c84ffc9f27fffffffffffe4,0x7fec6672c]) (hintWords 512 56 [0x5dab67b3899cfa7b3513a7d3f3b9c4ea78359dcd04eb621ce96a279c2642d3913ce04eb14ccde6cb09ba5d5e439b25d5b3521cd0863555aa54d335429e66a4,0x159a8d48b4598116c056d017f3f13aac327d0c864d4433e89c4e271389d24924909cfc7138af97c4e211389c512710ca44e271388651289397b3e5ecf272bc,0x2190c8741491812492359acd6c9641acd66a35318fd4260b04566a3509c4e4221108ee772110884433b9dcb2c221108844255b118a1962311854135180c0c1,0x351aa80a4631a8c06b351a98c6b351c8d7433588cee7767b20d66b359acd46a359acd46a9fa81406b641acd42e63038d66a359a8d4356310d82436498086ca,0xa34b0e22713b60e337991352ed76ba5d2f4595b112e974bcc49b452713516d545d109a274b9c0d7433590c86433810c863a1d351a83a1d1acd66a351acd46a,0x1b8d86c361b0d856743a1d0567449248e874a598cc6633198cc747a34b2934626b5e96976bb5d2e97a2cadb6db4bb6a904da53669297a325e904d2698cc747,0x1389c4e28939ba51a2938854c289a8d46a35180d54d355309c6a351a8d44335134d46a351a8d46a6e1a8d544351a85667338ace8741c0e0714b1c0d87036])) n56_cfg n56_l6 n56_len6 rfl (by decide +kernel)
def n56_d7_2 := [[BL,CQ,DL,EK,FA,GC,HD],[BL,DL,EK,FH,FR,GP,HD],[BL,DB,EK,FH,FR,GC,HD],[BL,DL,FH,FR,GC,HF],[BL,DL,EK,FA,FR,GC,HD],[BL,DL,EK,FA,GC,HD],[BL,DL,EK,FF,FR,GC],[BL,DJ,DL,EK,FR,GC],[CQ,DB,EK,FH,FR,GC,GU,HD],[O,CQ,DB,EK,FH,GC,HD],[CQ,DL,FG,FH,FR,GC],[CQ,DJ,DL,EK,FA,GC],[CQ,DK,DL,FH,FR,GC],[CQ,DL,FA,FH,GC,HF],[CE,CQ,DL,EK,FA,FH,GC,HD],[BJ,CQ,DL,EK,FA,FH,GC,HD],[CQ,DL,EK,FA,FF,GC],[CQ,DL,EK,FA,FL,GC,HD],[Z,CQ,DL,EK,FA,GC,HD],[CQ,DL,EK,FA,GC,GZ,HD],[O,CQ,DL,EK,FR,HA,HD],[CM,CQ,DL,EK,FH,FR,GC,HD],[O,CQ,DL,EK,FR,GF,HD],[AF,CQ,DL,FG,FR,GC],[O,AF,CQ,DB,EK,GC,HD],[AF,CM,CQ,DL,EK,FR,GC,HD],[CQ,DL,EK,FC,FR,GC,GU,HD],[O,CQ,DB,DL,EK,GW,HD],[BB,CQ,DB,DL,EK,FR,GC,HD],[O,CQ,DB,DL,EK,GX,HD],[CM,CQ,DB,DL,EK,GC,HD],[BO,CQ,DL,EK,FR,GC,GW,HD],[O,CO,CQ,DL,EK,FR,GW,HD],[CO,CQ,DL,EK,FP,FR,GC,HD],[B,CO,CQ,DL,EK,FR,GC],[A,CO,CQ,DL,EK,FR,GC],[CO,CQ,DL,EK,FR,GC,HF],[O,AM,CQ,DL,EK,FR,HD],[CQ,DK,EK,FR,GC,GW],[CQ,DL,EK,FR,GC,GV],[CM,CQ,DL,EK,FR,GW,HD],[CN,CQ,DL,EK,FR,GC,HF],[CQ,DL,EM,FR,GC,HF],[I,CQ,DK,EK,FR,GC],[CF,CQ,DL,EK,FG,FR,GC],[CF,DL,EK,FG,FR,GC],[BK,CQ,DL,EK,FG,FR,GC],[BK,DL,EK,FG,FR,GC],[CQ,DL,EK,EZ,FG,GC],[CF,CQ,DL,FG,FR,GC],[CF,DL,FG,FR,GC],[CQ,DL,FG,FM,FR,GC],[Y,CQ,DL,FG,FR,GC],[BK,CQ,DL,FG,FR,GC],[BK,DL,FG,FR,GC],[CQ,DK,DL,FG,FR,GC],[CQ,DL,EZ,FG,GC],[O,BA,CQ,DL,EK,FR,HD],[CM,CQ,DL,EK,FR,GX,HD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l7_2 : LevelN true n56_T 7 n56_d7_2 :=
  levelStep_fast (nl := 86) (nx := n56_x6) (hintZip n56_h 2824 (hintWords 32 102 [0x3e007c84fdefffe73ffffff356bfffcdf213ff27c9ffffffffffff93fffffe4f93ff084df300dc370c6318c037cc130686f9bf131bfc318c63190601846098c6,0x1ce0000e00380fb00c003ee6000c0300c00180631800398c6318c63000fb18c63be00389cf93fc27c00233ec6318c233e0002a00000007c00000000041f003ff,0xe0003e0f9800300210840108426000c10002037cdce1bfc318c637cc0304c1300c0300c0300c0300c0318c0018003180030406000c6000c6318c6318c633800,0x336c8016b00160842105b200701cc8320000000581600000c8320fe4e00042108400080210840100039cdb39b6400b02d905800b0421083ff000c0300c031c00,0x190639c0039df6318c67fe00211ffa10812108fa3ff47c08ffd084210847d080225f07c1f0581600000084210800108001c832000000c8320f9f2000721ce6d9,0x3e7f8281f8bfcff280050e001c4108a9ffd01c07d80e3180fb180fe980603ff6000e0380e001c060c0c6318c6001f6318c631807319fe7fff003ff6658c0301f,0x18cd0b426318c1318c60982608421098c60c43108421758363062fffff16b426318c6304c6306210c620501401c07a001408822a085408802fd3f4a5294380f4,0x710422fd3ff37ffffa11fa37e837fff0b8007300c003ee6000c031c0001c00701f67c0c630007318c6318c6318c003ec7380073bfce7d8c0018cf801ffb18c,0x1060184631bff31bf431be689806300003191f004c6118c6318dfa7e80a0294a5280380e7a1c1ff9c14a001408822a04420d2821502200bfcff29ffd280050e0,0x3ed37fff317fe314c5185294c92902d205813f97d29fc9a94a5324fd348fe2634631344c00450047c1110232898068fe310001f000c6318c6f9a8601a2631806,0x4210c476080317ffff8800139c0039c3130ec11c6311c6311c4311c4311c031300310c6280c62c8c624a5324a44b025628a642149691a5294c9290093f4ce0f,0x3ffffc5ff8a3117fff14a5f10be21084217c514a509447f147c421083383fe5318a84210842108f884212048401084211f4210240040101c0709c00384c13047,0xb2348c591642937ff4fe8d309a949be94ffffffffffffe637cdf3185f318c6f98c8f98c6318c642228fffff423c84224847ce742108421084211f421a64fc42,0x165f94a564cb3290ab2a0a0294a528cac294b35cfe79cc3f9ae7f9fe7f99e62986739ccff9ce739ce694ce479cc3f4a67f9ca6799e61986694ccff9ce739ce72,0x6b3ad67ffd6bdfce759d673ad6739ce73ecff1ad631e87a1b183c1c675acfffad7bfff5af9ce738f181801f003ff07c0004a494c7e0f7fe0fce732cce564ca5,0xbffffffffffffbffffffff17fe210bffd8bff108494ad6b5e16bc7d6bf8ceb3ace75ace739cec1ad633b16b3b0ec3b187630f85af1f5affffffe739ce7630e3,0x17f0016bf0c0b5fc005ace00001f38d6bf8c675ac670006c381801ffeb5fffe5afdf003ee001c339c739ccb31ffe5fcca558cb32cca42aca8280a5294a32b0a5,0x10b5b3680c1f70210b7fe3830ec80c00fad62fad6711f4218d63588421086310c62fad7f16b423e30710c6238d625896318d6e18d621ac6258d635ad6b5fc0b,0x3f8f8018fb800c3b1f701c0c7f90e43e0041df77ff00381087f10c7e0e77feeffddf77fff84278c39d8e4390f8010fbac005bff8401f7021087f10fc3f0e43e0,0x1d6b72dcb001f0581f75b36b3816c82dfb5adfb63ffb5bfcb5be005a1685ac3059c0b66d61b1830001c0700e039c07001ffb80e07fee07fee07c0e07c10803f8,0x3ffc7ff80701c0380e03800701c0fd9c0fd9c0f81c0f833907f1fc7c00c5ae0061d8b380e062dce5bfcb7c00b3beefdb2070336c5bf6739d6759d675a16fdace,0x3fffc3fafc3f9843e38419feb2101fe10f81c070380e3be0703ff703ff7380e07c0e07c1fc7f1f7001877c00c63ee03818ff39ce39ce003eefbbe007fff701c0,0x38effddffe3f8e63f8fe1cec721f87e1f87fffffe1fc43ffffffc77ddfffffffff1fc7fffc39d8e7e1fffe1fffe1fffe1fffe1087dd087e10fe210ffff0ffff0,0x33000e0c0320307e10f83e0fe41cce41fce41fd641907ff9001c0701c00381080318c63e007d99181801e6c003ad0b42c0043f9cdb36801d085a16873ffe3b8e,0x2df87ff9ce6dffe739b7f39b6b39b42101e59666476ce6c0e03e0703e07000e07f18fe000c380077fffffc00fba108021f87e1fffe00e7e00ffe00803fa80200,0x6317fffe3b8ee3bff77ff8fe3f8ffff873b1fe67ffcff3fcfffffe719fffff771dc77feefff1fc7fffffedf76336fc336e4336fc336fc1d0866dffc219b6219,0x30e7631fc7f9fff3ff73bffffffffe31fd0b42761df16b4ec09831618210842630627319f18c5818c5a10c5a10c4c6306317ffff8b5a1630e763026304314079,0xa5797ffffffffa0a52fca42f905294a54a7fffffff003ffffff26cbf10253ff7ffffbb8ee73ffe7fffc7f1c]) (hintWords 512 56 [0x31d3ce2dda8b809cdda71468adb7037c9a4d26934d46a351a8d55035180d46aa79aa9c4e351a8d46a219a89a6a351a8d46a6e31a886a351c4e2633889cfd4d,0xa991936e22311aab549690886432118cc7533198d7cbe3198c84421054d369b2110c84434dd46972a6db6d325008b6db6930b36ea4192b15aa3513198ce271,0x7a19c2c67338c4cc193356526662190c8643acd6169529c934ce679c5604e2ba13a44e211398eaebe3198ea6635f2f8c66313ac6ab473f55a6c27aa5189a4d,0x1d0e875431d10d3ef57a99e7667ada81ea4a180b84e30170d85e271b0d46a275a9617af7ad198b0f73319aa4a7492f12492341a0ce6749d68cef57a99de8f3,0x7f0e9fa3b1d9e8743a1d0e832190c86432190c86432435088d90195c1c96afb392e2b7585c1c992b5330c46b3c1a8d486351a8d4743a1d0e93efa7d27c749f,0x821a4d25734c0e0703b095eb869818b8af5c34c0d063ab015ebefd34bf8d2fe349a5fcfe7f3f9fcfe7ed7108feaf3fabafd1f1a47c3d1e9a5fb5c423f8763b,0x1e90c7c3b828f876fd1e8edfa3d1dd9aca3b978ec76421f0ee0a3e1dbf47a3b1e8eec83b1d8ec4069821a6086934c12090482412095faed8ec469821a60904,0x1d8f4763b1d8ec843e1f5b51e20828ecae5721082d8572b95e150582bf5fb6b7ec15fafd82bf5fb0ab3596d569b40f60a3d1f0f87cfd1e8f6cefd1f10c7c3d,0x21908af0a2bc30af718610c86572b90e15708515caf05b359486572b95cae572bdbcae432195cae572b93a14572bd9aca434190add0a2b8f87c3e1f0f8763e,0x11f5cddeb0a5ad4f914f57a99cce6733cf63a673399ccf1ebba90ce1688c46282010445337688c46e36fb5d9eeb74b9dca6123211088443])) n56_cfg n56_l6 n56_len6 rfl (by decide +kernel)
def n56_d7 : List (List Nat) := (n56_d7_0 ++ (n56_d7_1 ++ n56_d7_2))
theorem n56_l7 : LevelN true n56_T 7 n56_d7 := (LevelN_append n56_l7_0 (LevelN_append n56_l7_1 n56_l7_2))
def n56_x7 := toC16 n56_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len7 : 187 = n56_d7.length := by decide +kernel
def n56_d8_0 := [[BW,CQ,DL,EK,FR,GC,HD],[AR,CQ,DL,EK,FR,GC,HD],[AR,BW,DL,EK,FR,GC,HD],[BW,CQ,DL,EK,EW,FR,GC,HD],[CQ,DL,EK,EW,FR,GC,HD],[BV,CQ,DL,EK,FR,GC,HD],[BU,CQ,DL,EK,FR,GC,HD],[CQ,DL,EK,FR,GC,GR,HD],[BW,DL,EH,EK,FR,GC,HD],[BW,CQ,DL,EK,FH,FR,GC,HD],[BW,CQ,DL,EK,FR,GC,GW,HD],[BW,CQ,DJ,DL,EK,FR,GC],[A,BW,CQ,DL,EK,FR,GC],[AI,BW,CQ,DL,EK,FR,GC,HD],[BW,CQ,DL,EK,FR,GC,GX,HD],[BW,CQ,DL,EK,FR,GC,HF],[AO,BW,CQ,DL,EK,FR,GC],[O,BW,CQ,DL,EK,FR,GC,HD],[CQ,EH,EK,FH,FR,GC,HD],[AF,CQ,EH,EK,FR,GC,HD],[CQ,DJ,DL,EH,EK,FR,GC],[A,CQ,DL,EH,EK,FR,GC],[AH,CQ,DL,EK,FR,GC,HD],[CQ,DL,ED,EK,GC,HD],[J,CQ,DL,EK,FR,GC,HD],[CQ,DL,EH,EK,FR,GC,HF],[AO,CQ,DL,EH,EK,FR,GC],[CQ,DL,EK,EP,FR,GC,HD],[AQ,CQ,DL,EK,FR,GC,HD],[CQ,DL,DU,EK,FR,GC,HD],[CQ,DL,EK,FR,GC,GH,HD],[AR,CQ,DL,EK,FR,GC,HE],[AR,CQ,DL,DW,EK,FR,GC],[AR,CQ,DJ,DL,EK,FR,GC],[A,AR,CQ,DL,EK,FR,GC],[AR,CQ,DL,EK,FR,GC,HF],[AO,AR,CQ,DL,EK,FR,GC],[O,AR,CQ,DL,EK,FR,GC,HD],[CQ,DL,EK,ES,FR,GC,HD],[CQ,DL,EK,FR,GC,GJ,HD],[CQ,DL,EK,FR,GJ,HD],[BC,CQ,DL,EK,FH,FR,GC,HD],[BC,CQ,EK,FH,FR,GC,HD],[AF,BC,CQ,EK,FR,GC,HD],[BC,CQ,DL,EK,FR,GC,GW,HD],[BC,CQ,DJ,DL,EK,FR,GC],[A,BC,CQ,DL,EK,FR,GC],[BC,CQ,DL,EK,FR,GC,GX,HD],[BC,CQ,DL,EK,FR,GC,HF],[AO,BC,CQ,DL,EK,FR,GC],[CQ,CZ,DL,EK,FR,GC,HD],[AV,CQ,DL,EK,FR,GC,HD],[CQ,DJ,DL,EK,EY,FR,GC],[L,CQ,DL,EK,FR,GC,HD],[CQ,DL,DP,EK,FR,GC,HD],[CQ,CY,DL,EK,FR,GC,HD],[CQ,DL,EK,ET,FR,GC,HD],[CQ,DL,EK,FR,GC,GE,HD],[AC,CQ,DB,DL,EK,FR,GC,HD],[I,AC,CQ,DL,EK,FR,GC,HD],[AC,CQ,DJ,DL,EK,FR,GC],[O,AC,CQ,DL,EK,FR,GC,HD],[CI,CQ,DL,EK,FH,FR,GC,HD],[AF,CI,CQ,DL,EK,FR,GC,HD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l8_0 : LevelN true n56_T 8 n56_d8_0 :=
  levelStep_fast (nl := 187) (nx := n56_x7) (hintZip n56_h 6438 (hintWords 32 102 [0x2731344d10c45fccaf2bca22b4a21ce631044110842114412ccb32a8aa288aa29ca52a8aa128a15287351473515ea515ea515a2515a251485515c55146a12945,0x20329e65795e5695a5086730842108421084a1096659954551545514a52942a5294a2fc6a9a8bb82a6a2bd4a2bd4a2b54a2b54a290aa29caa2854a528a29cc42,0x5398853989a26886229e65795e5115a5106730882208842108a2096659954551445114a52942a12a6554caa2a8a22a8a7294aa2854afa9451ce631ce636b5ad,0x8521405390aa290bf728a72a8a53a8a419484288b32bcaf288ad294bf994a518ca209445394a52a8a529545294a3280a32bcaf2b4a0290a52a8a5514a4194a5,0x145715451a84a5140ff80000001c03c60b96e0195e0e15c0795c0695a0f95c0f97ff700a0280a0280aa5141f18dc078ce338003094600806528c001940521485,0xc3104c110cca310c4328d49ce3434cd1344c3a17f32c4af298a82d07398e9110e26108c510ca6298a6298a6298a5294a6298a39a8a39a8af8a8af8a8ad51885,0x1ea1a9eaa47f1a1a868fccd89b5447fe88a3e832106a6bffd5222d44c31086640b4837cd4328d1328c6518ca320ca30874b99b4199b1f99b17994a3110e33504,0x1235a5695a94992e436cbe96a5f297d297cbe35fd637bc897248f7a52ffca5f1fd6bf8c2f1a42918de34a463d4a43f8fe31ad6a23d492254a7a929529b2929ea,0x811842218c421084d1344310ce313c872088d108210844108422084211042109c22088411044110842104411294a10842188621084218862f846108c434bd77,0x1e3084235ac7f08de34892318b5290ce338c230845f986631043f0bc4d6843f10463f8ce210421194a511455090a1504a738c21080630787f1e8001902320003,0x3ff17fe23c3f087c620fc300887f18c5b18c5f18c5a10c5a10c4718c4e18c43188621886218821f8bf30cc620884d1044210ce7284a10842110c41190a12ffe7,0x639e8439e84399c639fc6398c620866398e6298a631cfe398c621ce639cc731cc731cfe2f8be7c7c5ff8822088421082208862188421086318bff18c4318bff,0x222fc4c211902020c668853989e2f88a5688421094510aa41154513846f884a29be2f8be7c7c5ff8822088421082208bf3fcc53fccf79dcf3188330dc3b18e7f,0x3e52148419ce514e62295a268befc61ef795e5c602208abf2148a794a53bc8f3900b583de7a925725ea795e94bff293c80010847bc5811445108ed30846a7ff4,0x27fffe73fffffffc631fcb82e0bf29c7398c7f19c671fc7f28fe72fe659fca4290a4290a7294a72906729c84fcee5bcfe5f7fe5fffe5fffe5fffe5e93e5f97ee,0x305117e51886210842288652148511485394a581462194641f8632fc632e8432fc43290a32b8a328c6280ca310c421085f18c6210862194431946518862197f3,0x2a09084204816884217dff108421084dab4c211a9ffd3f1127e9147e614bf211902e20c668853989a2108a2c14421094510aa41154517c49f884a2a7e2f8be5,0x7ffffffffffffffe1084210842108421084242109ff9084210842108409021084210842108421087ff084215043d0842108421204242108421084210810a821,0x3008e1618fff18fff1ebfaf9064210642108421081210241848121024207ff21081204841908321084210842108418c6338c6719c6719c671842121c8a20c8a,0x35fd7cf63d8f63d821f8421d8421fe821087ff08421384213843f084210842109c21084210e4791e4791e6d91fcf9c8fe1c84390da1685a1685ad6b046108421,0x35f3fcff3fcff087e108761087fa08421ffc21084e1084e1084210842109c21084210feffbfeffbfffff8461084210dc371dc771dc7fb8cf71fc3708721b8fe3,0x211c020000000f709c01384e1000e10802020084010842100021080200840848306ee40101f190042380423c040340403801080645002118144180845035f,0x3e448dea484234a9e34908a4e6f7cff24fdc9f26099bdf35fd7e4fd481fdc3fc87e1f87e7f8481a87e4c9324a92a421084f93e4086a0bdc0000000a82a400080,0x84211872112b4ae4b966494cbf95fd64fbd38492b29103f5aff9085214bc32954270908b5bc844912f24a4f210842042f1aee9bac690853f9352d97d242392e,0x2ffffff921084210842108cddc84233f72108cf908cf108cffc84233ff2108c2108c21197bb0f761d8761d8763084f918c210ec21084b9084210842108421084,0x84fffe4213fff9084f9084f909f1fc7f1fc7f20c9f1921f21084210842108418c63193e320f23c8f23c8c992749920fe4ffc8319c7ffe46419077bdef7bdef7,0x1a5680e5380a701405014050154a280e709c01385e1000e128c0100ca128020280a4290a4290a0290aa290aa295452a8a4214812ebfaf908421084213ff213fe,0x2260884131441298a6298a6298a6294a5298a62fc6a9a8bb82a6a2be2a2be2a2b54621545395450a84a5140f700000001c03fe3382e5ddce0195e0395c0795c0,0xc4438cd410d4fffffa4441884c2088c81050130c4110cc6f9a8651a26518ca31946410ca310ca31946152738d0d3344d1342853ccb12bca62a0b40ce61a4441,0x3f0084690a46f085214bc3297c2709deb5a88f52489529ea4a54a6ca4a7a9ea7a82aa47f1a1a868fccd89bf447fe88a3083350839874b99b4199b1f99b17994a,0xa52942a5294a2fe0a9bd4a2bd4a2b54a2b54a29caa29caa2854a528a34bd7748d695a56a5264b941b2fa5a97ca494cbf05fd707bc897248f7a52fc4a470fd6b,0xb32cca15294a515ea515ea515aa515aa514e5514e55177054c2a529457ce6f6ce6d6b5ad840a7995e5795a5694219cc21084210842128425996655154551545,0x21f0c021087e3fc3fb087ff087ff087fa087e7087e7087e1087f008461fb5ad6bcaf2b4ad2cc731cc73196033cca10842108425084a10ce610a8aa2a8aa294a5,0x27f0867a086670866708661084619fe7f9fe7f99cf339e61806739cfe1fcffffffe73fcfff9c210842108421087e380e03f8e1080fe784061807fffffffffe1f,0xa529c84230e5fe0f3b97773cce5f7ce5ffce5ffce5ffce5214e5394852119f397fffffe73fcfff9c210842108421087f3fcff3fcef3bcc37084219ec219fc21,0xa42909f18cbf1c0701fc67840e3ffe0328c85817f018fb084065fce7fc7e73c63ffffe1087ca729cbf2b0f399cec3b3ecfb0ec29d8c2e2659e0a4290a4290a5,0x388318421ce636b5af2e3051842329085515bf6a7edfa8a9ffffff94e5397e5f8fe3f8fe328fe52148521485294a519064f8cbefc0bffc0bffc0bffc0a42c0a7,0x6e01c6719c001848a004031906000c602100421084000952108a0040451084200802106420dad6bfff7ffffffdbf6b44630bf46ff7f6d2294c7e66cbf26990d,0x7a948641fc635ac64229214a9e4255244d5e4949e42108379060bdc0000000a82a30101700c0f0108e0108e0100d010040101fb9000010047000020063003e3,0x952549a254842107f20c69baee91ac69baee91ac634c9721b65f4b53f96a554e93597c6bfac6ef912e4909f7913f4909594883fad7f185ea485231fde34fd23,0x611842118c431102651be151081084211806307fc31ffe31e8001fc232000308c211dee31dee3d5755f8c9fb8fe4f92a4d107f18fe3f8fe3d0f4320fe31e483,0x842106318c8419084210842108a087ff510842108418c632106420fe419083f908420c841842115c6108c410fc2f369a10fcc118fe320841f8c21f8c2118461,0x421086310c62d08421888318863188831886210c4310c421084418d43188635086250ba318843ffc63ffc7afebe1ffc3f187e1f87fa0ffe41909ff908321084,0x6738424087e30842110c430994657fe73842118d6b1bc23dbc69fa463d4a4338ce308c2110c6210842d0b421886418884210442084318884210442088421084,0x421084318c5ff8c6218c5685a0285859b5ac7b06010846210c6318bfb18c62ffc6318b4218b42188e3189c31886310c4310c431042115c6108c41109a609842,0x2e108462dec6318bff18c62d0862d086238c62f8c6218c4108462188421086317c6218c431886310c4310c431685a17ed8b0ada10462f84421084118be110c43,0x98c04411108421946ffd4421087210805ac1ef106933924190de7913f4909f948840008f2109a1685ffe3e2fe841104421084118be117effb8aff15ffff9fe1,0x642107f27c8321084b90842108421084210843908421077210772107bf10841ffe42107f2107f2107d210841fc842107f20c8420af71108d334dff908f23c84,0x3c318c5ff8c631684317c43110631106310c6220c6310c421084418c621086218c43188621886218af7bdef7bdef7d7f5f18c64210842109718ee319c6719c67,0x632e8432b443284aa2b8a328c62114652148511485394a539462290651954521545d0b422108411082188621084218c44188842104420884210841906318c5f,0x25ddc21095e1097e1097e1095a109465514e5094210a8a1290aa28863108421685a10c45f8cae2b8a22b8a21884310c43108421146270ca310ca310caf18cb8,0x17ce6d0b42c004339b66d001e16b42d0042c0cdef9cdef9ad6b53e4a7b94e5394e53942108421084210842129c21094852148521485214a52948128425f8c21,0x25f490aa4b8a448fe1487e34a8a4490aa483e0fe41cce41bce41a0641f002c0b0000042003e0ff3801f0e46008079b0016c832000000c8060c8060c8320fbb20,0x8a1854a0854a0a9415292b4ae4b966494cb992f16573d2e495c59173f5af99fbd384beb2954ae71485594844912521645294a5214851aee9bac692113f9352d,0x6a141ff7b7ed837ed790842108421084210810eee10843f184210fc210bc210b4210fc210902108c21084210842108421084810842a5288a2288a2288a2288a,0x1a26886219062210841108210c4218862188421086311062188621886278c62c0c62d08626886208c6220c625284250c445114251044228845094a1a84312941,0xcd890cd890ca51894413e88a00821904418862208821a9fffff488b1133442f98261882219902020df350ca344ca319462194621946300c8328c210c6210842,0x8b22c8421124490842248921252243eb5f20120d2148c8f4a5f894be4210845ad44229244a9445252a5125251144511445523f8b686a40d1f99b130e8433683,0x3183800d00013981fffbda728005003ff418c821485a7ff48b7f1f9bedd37e63184108866229a527c8a315081a5eb2246b4ad2b529325ca0d911244be524a644,0x200f8200d0200cc003b0401b0c030401000c1087f18c61ef3bcef7bc4b589e94bc5290bef104227bc13981e7f801f280057bca42154578c89213ea2a7edc63ff,0x35e5000bf39fe5210aa2b4844909f51520e03e0b02c00001fc1fe700316002df04000000100401f74000fc216fdbf6003e785a0087edfb7c1fb037680396,0xa51144400095f98a657ca4203ff07bfff1095fd5402841557ca40009f1fc210fc60034007f38007f8ffb7fffa0c6453ffa45298fcdf97e5f318c26fc4840273,0xa210882208421785f10844100431084710840153f314e141445f8984237c45294c62a8a21884710945153f3fce14fc7ff899adfb7e6fffffffc42ffd1ffa3e5,0x17c4240be811442]) (hintWords 512 56 [0x1bcaa52381b0e06c361b8d86c361b0b06c191a8d4681915ca0322b198964e2c934945b24160ac5627128a44f231389c4e250c8644a1991064421e0c8783819,0xc86494292508c464a1192832190c8643219118664c230c8a494190892832190cc88332c24c8c4e2792cac2230180bc5e30180bc5e30920844c371b8e07037,0x998b8ac5615882645621cc660542a150a85329cbca64f271389e4f271389e4d269349b2e274b49a299609c4e16938942c250b12c964c258b022190c88c324a,0x2f178ba5d2e9767137100466a5d971866e55158ac4a25304da6a5c128944b349910cb92f96894b6250e168b42e170b85c2b104d0b42e170b85c2e170b85c2e,0x1b0d86c431b10c6c361b0da66360e09487392190c86271290cc4271290c4e272189c381c2f97cbc612f17840112f4d8be5e2f178bc5e2f178bc5e2f178bc1c,0x1188c9423254ec473911988941125064602b180bc5e2f180c05e2f180c086431798cc6309818c6e2b1b8e070381b8dc70379d0e06c381b0dc6c371b0d86c36,0x1a4fe7c6c1a4f4573c10994c468158acce67330704e27128584a160b12cca4b26130965e2f178bc5e2f130864c2192c224b2f130965e2f070c82325128c44a,0x365229f4e07508d86c188c67a4e271389c4d269e89d4d3ea089b4c26d2c9c33a51344c2ba4864f548199ee822b0f51e8d45a250e84349ed046625129b28060,0xe0ac4a8e460944a6030158ac564695aa21c218943215a39b0225d2ed2c3346a0174233c0ca29155045cfd146e170b85c7a170b85c2e170b85d439f084f489,0x138952616498ac86430b0e070381c55842361b0d86c361b0d91e364a5548643aa1c4e243a9a49242713d484a713890d2352138944e901389d1e251398cc62b,0x962194d2d5d26a592c9bae56c9a25ad2592c994b2592c9b26d64864dac064329826936ae4d269352a68aa24d2627])) n56_cfg n56_l7 n56_len7 rfl (by decide +kernel)
def n56_d8_1 := [[CI,CQ,DB,DL,EK,GC,HD],[CI,CQ,DL,EK,FR,GC,GW,HD],[I,CI,CQ,DL,EK,FR,GC,HD],[CI,CQ,DL,EK,FR,GC,GX,HD],[CQ,DL,DV,EK,FR,GC,HD],[BY,CQ,DL,EK,FR,GC,HD],[CQ,DL,EK,EU,FR,GC,HD],[CQ,DL,EK,FR,GC,GQ,HD],[BN,CQ,DL,EK,FH,FR,GC,HD],[BN,CQ,DL,EK,FR,GC,GW,HD],[BN,CQ,DL,EK,FR,GC,GX,HD],[O,BN,CQ,DL,EK,GC,HD],[CQ,DL,EK,FH,FR,GC,GT,HD],[CQ,DH,DL,EK,FR,GC,HD],[AZ,CQ,DL,EK,FR,GC,HD],[A,CQ,DL,EK,FR,GC,GT],[AL,CQ,DL,EK,FR,GC,HD],[CQ,DL,EK,FR,GC,GT,HF],[CQ,DL,DM,EK,FR,GC,HD],[CQ,DG,DL,EK,FR,GC,HD],[CQ,DL,EK,EL,FR,GC,HD],[CQ,DL,EK,FO,FR,GC,HD],[G,CQ,DL,EK,FH,FR,GC,HD],[G,AF,CQ,DL,EK,FR,GC,HD],[G,CQ,DB,DL,EK,FR,GC,HD],[G,AW,CQ,DL,EK,FR,GC,HD],[G,CQ,DL,EK,FR,GW,HD],[A,G,CQ,DL,EK,FR,GC],[G,AI,CQ,DL,EK,FR,GC,HD],[G,CQ,DL,EK,FR,GX,HD],[G,CQ,DL,EK,FR,GC,HF],[CG,CQ,DL,EK,FH,FR,GC,HD],[CG,CQ,DL,EK,FR,GC,HD],[CG,DL,EK,FH,FR,GC,HD],[CG,DL,EK,FR,GC,HD],[BL,CQ,DL,EK,FH,FR,GC,HD],[BL,DL,EK,FH,FR,GC,HD],[BL,DL,EK,FR,GC,HD],[AF,CQ,DL,FH,FR,GC,HD],[CQ,DB,DL,EK,FH,FR,GC,HD],[CQ,DB,EK,FH,FR,GC,HD],[AW,CQ,EK,FH,FR,GC,HD],[CQ,DJ,DL,EK,FH,FR,GC],[CQ,DL,FH,FR,GC,HF],[CQ,DL,EK,FA,FH,FR,GC,HD],[CQ,DL,EK,FA,FH,GC,HD],[CQ,DL,EK,FA,FR,GC,HD],[CQ,DL,EK,FA,GC,HD],[X,CQ,DL,EK,FH,GC,HD],[AB,CQ,DL,EK,FR,GC,HD],[CQ,DL,EK,FR,GC,HA,HD],[M,CQ,DL,EK,FR,GC,HD],[CQ,DL,EK,FF,FH,FR,GC],[O,CQ,DL,EK,FH,FR,GC,HD],[CC,CQ,DL,EK,FR,GC,HD],[AD,CQ,DL,EK,FR,GC,HD],[CQ,DL,EK,EQ,FR,GC,HD],[CQ,DL,EK,FR,GC,GF,HD],[D,CQ,DL,EK,FR,GC,HD],[AE,AF,CQ,DL,EK,FR,GC],[AF,CQ,DB,EK,FR,GC,HD],[AF,AW,CQ,EK,FR,GC,HD],[AF,CQ,DJ,DL,EK,FR,GC],[O,AF,CQ,DL,EK,FR,GC,HD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l8_1 : LevelN true n56_T 8 n56_d8_1 :=
  levelStep_fast (nl := 187) (nx := n56_x7) (hintZip n56_h 6494 (hintWords 32 102 [0x3f447fe88a3e8a7ffffd222fc51f17fe8a1a8689a26419066b446f9a86f9a26f9906f984437cd5f90c6a1a868fcd5898e8320e6f88260fc4621826affe636b46,0xa63154510c49a884a2a69f9fe70a7c426fda66ffe610bfff97e5ffe3188a22ffcc5317ff7ca4f1ad63afdea494297a9e57fd224ede2fbceffbc6108e52a47f1,0x3e2f8bff314c5294929100b583de7a925725ea795ff4953e7948420004fbcef9485f10a221444214a4f12d627a522108e2f884210a52a4e74788c2118a2f9631,0x611043f1042f128431044d10427104241082210441104411084d1044110422134822348d134822108420941085422082108a939d0a5699a6423ff8c625897ff,0x431888d2344d691a221084188641886218862189e318be3189a21882250883189c318863128631106a10af7108421344d11c443dc4721c822344116ee11045f,0x2f7703f8c7d0002028180201a100020042008421100020885008052088010082108410c62108426fc4d688621fc62f93e4111a210c4218862189a21086218862,0x23f8a7e98c652893ff2116b6922a4912a892292263194a2421084691a0bdc0040100401030110d00d0d0110d0110a4110d41104020804010043508411042201f,0x3c4f93e46fc81018202108620004184280906800069bc5a91c5314c4844ca328b62a4b52d8c5a94b63fcafeb23a244b5248fe29fa63194a39fad7fc862348523,0x14657ff27c9e35ac6dfb4293052d27cdb7fd3f4fdef79ff838c211ca5ffd2fffff34fc7ff899adfb7e6f909ff9042ffd08421024080401084328cdfa884013e0,0xcd37fe8fa0848c6288a3fff8be2328ca212449100b581be211266a48421bcf227e9211e420004f90e494a97ffff9a7c42699a6ffc5f17fff47d1ffc63114446,0x228ffd14fffffa7e22ffe2817d06f9a8669a26f990669854350cf6c4cd8bcc8320df1185f37fe6a1a866b628320c2308df57cc6f994679946db7e6353ffa210d,0x6250c835081f2009f0101f85d7c5e61f090044902903c9c7a52f3565f97cdc213ff2008027c9ff84611ffe4213e42108427884219467f1442523f8fe88ffd1f,0x631084213c4f10c43f8c4f23c82268421884310c6278c421084310c4310c4310c411a84f18c5a10c4d10c4418c4e18c43188431888f23c4f208842106219062,0x2e4791e4390e4084210842f08421084210842123c8f23de47bc8f23c842108108421f8c2108777084211854178421f84216842120421384210842a084240a822,0x3f75dd67ffd6bffffff87e358563ffd6bfffffffffffdeffbfeebddfffffffffffffffff758d7758d6b5ad775dd7fbaff75e739fafeb7bdefcdef97bdef3e487,0xfdeee03def7d400a900020084010842108400084200802108420c0f010030108a0108f0100d0100f0108019020090605108021140bed7afdd775ffff5afff,0x32421084591642116b2108425eeb5fee7211645fc9f5affffffe4213e42108b5dc842108422fc4210842108421084201ef00000001e07900020000211e020000,0x21ffc21084e108481084210843f084210842109c210854a5415053d4f5354d51d4750c2a5042a5054a0a9445dd645dd6b5ad64daef75aef7f908b22fe4fad7f,0x5a10c4d10c4418c4e18c4a5084a189ea7a84a68beafa84a50d421894a08d4283fef6fdb06fdaf3c0e73c1e73bced69c21ddc21087e308421a842118421ab421,0xa00140521485214850148551485514aa295452148510c6210842689a21887f189fffbc4d688431086218c62f8c621084218c5f18862188621882318c55a8c63,0x24689946328c4328c4328c651906518407b80000000f81e305cb700caf054a4010ae034ad07cae015c0283e5700a0280aa5141f739c07ffefc00180946008065,0x4f8fe1087e3f7a519464691a3f336261cae66c8666c4866c5e6528dfa23ff47e28fc906420ce3110d410d4fffffa7e32fca26948c130e4190cc817d06f9a86,0x270fc5ef0c5f51d273fd424c373e4e10e3dff4fd3f7f1b2e4bffe73ffff3ffffffcfffff294bf2ffc427abc2148ae148407fe0213e007ffcfa809083eafa480,0xb4ffe8631b4dfb7e6fa1b84082110ccd5353ffb5464c63fe7fffffffff97ff2f884f1090dcff3843ef7fd3f4fdff94bfff94a5210a2ffc44208001100020c5f,0x27f83d297b7e5e70b2914842d3ffa18c66b4c86e10208451884cd5353ad35464fdbffffedfffffffe526fff09ce0f7fd3f4fdedf97fc2ca5131a3ff914d2d6a4,0x3f297fff5afff7bfff94bfffffff5afff27d244ffff94bffffffffffeb4ad35fd52922469fc932fa7e9fa47ffa7ff1a77bfffffffffffc9b2ffff131a3087e7b,0x17b9fe7f9de779de779deebfff53d7ff33fff3ffcf31fc330fc73dee7b5cf6b9ee7f9ef73fee70842739cff31cff31cd3f5a7eb92e5f92532ffd7f5ffff4fd3f,0x3ff91645ff3ff898d184e707a52f29652ff3ff515a4a93e5a7ff4318c0019000204d38a31719aa6a7ff6a8c9fad7fdfd7f5fffffff7f5fd7fffffffffffddff7,0x1725cbf24a65ff97eb2bdeff9645ffd6bffffe4fd3efca5f2ffe521565f1089227c521645294a5214855a569ffaa9491244fe4997d24f953f2913f4fd3ef179c,0x3f08437f2fd65e17e5dee73fef7f5fd7fffffff979fe17732cf65f10845f8a4290a5294a4290bb9dcb79eca422ffff97fff9485715c5217ff394fff97de2a569,0x2f0b5a10ffe139fff384e1087e529425083ff07f9cffc00ffc24500a1004e001fe1204210841ff83dfe7be007c812100021024084210800b9cd7bfce7bdfd6b,0xe12c26a2c26a2bd4a2bd4a2b54a2b54a29caa2b8aa2ffea528a1529451cd4584d457a9457a9456a9456a94521545715451a94a2f42a528aa5143f986708043c,0x70000009c0008421004210842007c2108421080e1083ff07f9cffc00fd43f09c003fc210842f9cded9cdad6b5b0817f32bcaf2b4ad287f39c201785e1685a5,0xee7b9ad387ff0fe01f85e1687e1384f05414f53d4d535475395ffabe1503ff0000000380f841ff840107e010041c0840f0841f6840107fe101c0707fe700007,0x84ffc8120421f842109020f9004e13e4003e10042037c24200042048108421013e0ff884ff084f800450484000810842120480041ff7b7ed837ed7fe07fba0f,0x20083ff080e0383ff38000200800000138001084200842108400f84210842101021013e0e7c9fe13e0013e1f848001021084810dee10e7210f03f356a10fcc1,0x337be737be6b5ad7f927ee4711c4711c40fee1fe43f0fc350d42709324c92b5256a4a92a421084a842407fe0000000701f083f708020fe42008381083e1082b5,0x3e418863108421004010820004400802208001108221044110441108431042110c62fffff100020840008462084221746310c4310c431084217c230046218862,0x3e80010447c9f47f54ffc3f1d031f8626d3421f98231fc6739c4207c610fc0108c230a0200050840c0240803183c3f8c21f84640006006bf509826f85a308463,0x28085040a01ff80080201f47c0807c00f801f07d156fc0d07d1f07d1fffc080200841d083a0630010347d1f40428fffe442104403ff07ffffa3e007d1ff801f,0x3e007fe0020080200800400080010050d080200a0e03a3ff3810040108421013801ff83ffffd00020210002140008081010a0280a3e1454210a0200a08142028,0x1b0841fd040107fe1000e038000004600842108400f84210842101c21f83e000000e87e0380e0f9fe0007e1ff3fff801ff872108020f860138007f84210841f,0x601be0f9000ffc3fffffdefffdeffffff59dfb3fdfb99c67d9ffb3ffeb3bf677ff67d9ffb3ecfffbd677bfff7bffffffffffffb19ffffecfb3e0e03e107021,0x3e1f801f38007f8421084000001c07e9ff83ffa023c0442607c000800000000e03c003400003e000000008400000100501003e80a10140400fa0281205f003ff,0xc207fe0083ff08020ffc2008381083e1000000701fa87e0380e0ffce0000e0384e0000000042108021084210842007c21084070841ff83fce7fe1f8420083e1,0xd7a0ccf8fcdf8bcc109bf447fe88a008718e8720e61988872086a7ffffd2220c426f8822f98261882219902020df350df347e6f9be6f988651886518c0320c1,0x1f0802107c1f07ffffffffffffffffe7fb8ee3b8ee3b8e1ffc3ff87e1f87e1f84e13fffffffffffffff9dce3fc21fd23f8fe9f37e9f37e3f37e3f30e97,0x3ff0041ff840107fe10041c0841f09c0707fe70000701c2700021084010842108421080e1083ff07f9ffd4350840107c2d09c003fc21084200001cf83fc07c3f,0xd4344d131e883fd1140106420d40ffe1a4441898423204041be6a1b86898c6318064182617c61a04dbb868133e213722137fe131c280845f504c135481328c0,0x3f4c9720542d905214fc3f94be94fe4702ceb004e00252704a400056b080210852908652084000816b054240a9214fc2a0fbe94ffdf94be7000e1084348fe34,0x252387eb5f3e10a429f0652f84e13fd6bff929f7e52f9dce3fc21f8d774dd6348429fc9a96cbe921c69738891f8290846957089271490a7770ac29f8c2b4ad2b,0xe000001180e0383ff38001084210801f084210042108021080e10ff9fffc00ffc390840107c30083ff01c003fc21084295a5725cbf24a65cfaf8b3bbc9724ee,0x10bfcffd1ffa3e84204817ff5e19a6ff1bff83ff0001ef7f9f0812107ffc4900020c211fc84f8380f841c0841f0841fd040107fe107c1f0000006c3f000e0,0xaa2a8a5514e528d4a2a94a2fc6a9a8bb82a6a2bd4a2bd4a2b54a2b54a290aa29caa2f46a528a152945528be003d4dff9ffd39f8813f48226fcb92f9b9cffffc,0xdf344c6318c0320c33087419874199f119b91198e33386818c4a30cc4328c39cc639cc6d6b5b0194f32bcaf2b4ad28cf39c06f1bc6d1b46519ca39966a2a8aa,0xf4888f130c42198261882219902020df350df344c63188651886518c0320c730a91fc686a1a268987447fe88a00831d0839a83ffc7488871308464080837cd4,0x25219c6718d6b190ea4912a3fbe94ffdf94be739ce339c748fe23a1a83344d137c67a5cdbb9e8333e2736a2f30c663d107fa228020e641d06098883a086a1fff,0x1b21a5c300c6250c6920d491a7773aee9f8ceb1a5691ac634c9721b6474b53f94be94fe471aceb19ce44852439ce93a4e7948e33ad67184e34852319c6948c67,0x431084217ce30746310c4316c63125695c9721492990c4bfac404a4e2948421ad6310d2910a5210c401096b17929f0a5211c003886310d6348d6349c69d4869,0x68189a3123e300d031546312062188020080701c4000862188e21086238c6300c5ffffe200047000e310ce311c6311c6311c4311c4311c6018c5018c5918c43,0x47121a268901080e2388e71086310902403e8d0103123e040100420e841d024090340d071a083420681a04318bffffd1a003e8400081a0641a0431086218862,0x620840318862d8c6218ba318a0318b231885ff884812008020e241c08020084210817fe2fffff400084000838907120e83a063411084110722087408e211c47,0x5f11043108e249c421892010040380e200041104471084311c2108062188621084218062f9c6010c62fffff10002380071882708843188e3188e3188e2188e2,0xf0842170001084240be81204240b42fd37f17ff417e224fd2289a5237c48434c610842100421104010842]) (hintWords 512 56 [0x4b2593d62ada2abca34528929614b27d3c3112d813c9fafd6d3e9e1890c6a35189bc62311390d3a27af10c4e272190c87592189d2492490944a25128944a25,0x1890d3f70b610c86b55adbc62b5b3ad4636e2689d202721db6d84d12dad324e2190ed419b3136d2ad572b2d0ae56ab2ce43b308554aab28654d64b18708696,0xc9ec9a4326ddaea4e2190c864d2690c4ead4e89d5973562744e2756ab2e2acb709d2765128582d740b0582c2713dcd588a482b6e56cb45904e9f1390ee2ac,0x1188cba5d2e976ea21179685e2f178845c2e178b8b42e2d0b85e2f178bcb45a2d1685c43218b85c2e178b85e2e178b85c2e170b85e2e178b9222f170704a19,0x350aefa432186433794c5f0c0604c5e1309812ab55c27565ed5c2713ab5597abc89d182546085188c0c8d06834bc180c06331954397712954225d1188c8619,0x21df597862190c86924909c4e9212a4b0a4321b058243219acd7842190c8643219af066bc110cf6430c8658ec730180d58135602fe42bf10982c121b0c566a,0x359a8d6721ae20626f1aad46a6b1a8c46a311a9a86b3dbd1bcd670379bcde6a1ab395ccd380ac566a3510f082b158ac862713b2c86ae65e1d984321b2c8643,0x17a385e8e180c11c2fc48bc56301810c56431590c5e30182b8603068340422168341a0304718cc78c0e1c83872c59cb146bc09ace06b356243872351a8866a,0x11e2c46ae251295c8ebf2b8941108929a61969b4c32b9472e51cc15ca3838b9c6e04e18760b043d7b51a8d46a338305828e691c0862b21b444e2708844602f,0xcf0af3a3319898c6636b098c79ccde6b339831e5cc6636b35b2d95c85284c26198cc4d94c9e48c7913198dacd6b5563214a3198d318fab928942311a38958e,0xcb89362b0890f3a437090c86e10f1e8f47ad490db86331b70f5a86e69f4da531e90c6dcd19343d903068b424e2698db84dc818cf7a026884439f130984c63,0xd4e7a90633198cc6993198cc64d15935cae20c867569b7126db6e34db89c4194c865c4e4d504422110c8649b7d26b8d3759d21372f912193456191389c5625,0xc909329b2106439ac2126537af4c8675c190c86532194c8643219215faea424ca6d3699d2e873192a58665c19730835a9b4d98cc663d618cc6e621b98869b,0x7109c4e9b4d8944f7f12a6d36253198dc463d918cfc7e4debcc6e23198cfc7ed3e8b3594d8ec2987e7109c4e9b4da65c4e2b5d6b4d99c9d5c9a420c8648419,0x7126d364d2698c42213198c4221319f84bb512b88c6e27118f5a63159f936253188442633f602ec7e12ed36625a4ca04e6310884c67e12a6c4a2574389c427,0xd4670c663a698cc62b318acc663b6d70562b12894387b740976c7b0f604f76cad89c4e271389c38e212878c6637598c40630b264c663319349aeacd935d49b,0x1389f04270c89c4e271390c3827138702db60b0948499210acce6715eac576e4de7c9a4d0c8642c160b0976e98763b041b24d98cc663d618d36ec21bb0869b,0xdd14c4e270e05b707bddee5e04321bc032190c864a78429bbf74192990ca6ee21b89da4321bb772190e09770c3c1b0c875d138704e27])) n56_cfg n56_l7 n56_len7 rfl (by decide +kernel)
def n56_d8_2 := [[AT,CQ,DL,EK,FR,GC,HD],[CQ,DB,DL,EK,FC,FR,GC,HD],[CQ,DL,EK,FC,FR,GC,HD],[AW,CQ,DB,DL,EK,GC,HD],[CQ,DB,DL,EK,FR,GC,GU,HD],[CQ,DL,EK,FR,GC,GU,HD],[CQ,DB,DL,EK,FR,GC,GW,HD],[CQ,DB,DL,EK,FR,GC,GX,HD],[O,CQ,DB,DL,EK,GC,HD],[BX,CQ,DL,EK,FR,GC,HD],[CQ,DL,EK,ER,FR,GC,HD],[CQ,DL,EK,FR,GC,GI,HD],[CO,CQ,DL,EK,FR,GC,GW,HD],[CO,CQ,DL,EK,FR,GC,HD],[BQ,CQ,DL,EK,FR,GC,GW,HD],[I,CQ,DL,EK,FR,GW,HD],[A,CQ,DL,EK,FR,GC,GW],[AM,CQ,DL,EK,FR,GC,HD],[CQ,DL,EK,FR,GC,GW,HF],[O,CQ,DL,EK,FR,GW,HD],[CQ,DL,EK,FP,FR,GC,GW,HD],[CQ,DL,EK,FP,FR,GC,HD],[B,CQ,DL,EK,FR,GC,GW],[CN,CQ,DL,EK,FR,GC,HD],[CQ,DL,EK,EM,FR,GC,HD],[CQ,DL,EK,FN,FR,GC,HD],[A,I,CQ,DL,EK,FR,GC],[I,AI,CQ,DL,EK,FR,GC,HD],[I,CQ,DL,EK,FR,GC,HF],[CQ,DL,EK,FG,FR,GC],[CQ,DL,FG,FR,GC],[CB,CQ,DL,EK,FR,GC,HD],[CQ,DL,DR,EK,FR,GC,HD],[CQ,CW,DL,EK,FR,GC,HD],[CQ,DL,EK,FR,GC,GG,HD],[CP,CQ,DL,EK,FR,GC,HD],[CQ,DI,DL,EK,FR,GC,HD],[BA,CQ,DL,EK,FR,GC,HD],[O,CQ,DL,EK,FR,GX,HD],[CQ,DL,EK,FQ,FR,GC,HD],[CQ,DK,DL,EK,FR,GC],[CM,CQ,DL,EK,FR,GC,HD],[CQ,DL,DN,EK,FR,GC,HD],[CQ,DF,DL,EK,FR,GC,HD],[CQ,DL,EK,EN,FR,GC,HD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l8_2 : LevelN true n56_T 8 n56_d8_2 :=
  levelStep_fast (nl := 187) (nx := n56_x7) (hintZip n56_h 4641 (hintWords 32 102 [0xd0197f32bcaf298ad28ff39c06f1bc661b4c51fca6298a6515e62b4c5328a5294a3314ca28cca2c0ca2bcca2bcca2b4ca290ca290aa2b8aa28cca284ca2a945,0x1484000819ce346a88fa228c20c74211f32108ffd0647cc8318634210340d02fa0281a0484010347d1f4210442103418683011a419a6423ff40e7318cd3334cd,0x1004010305d1700d0f0710e03d01410e86a3ff721c0fa3ff701004010e41d08f9d031a01f18dc038ce3400080a0600806840c001a01ff83fcffd000208850080,0x23f88e883fd1141d140ffe1a44418a06208514350d1344c8320c1188df350df344c7320c1308c63183430686884da898e8320260845f184da318c1303ff00100,0x91524895463f4a7f18ca51fffff1ffe3a47f131a2189b5189bf1344c3fc51846a231c44188a318c463f8e2b8be3188d261c4d18fe3f8ca2669a3f8ea31ffe34,0x246099bffebe118dff18d378dd238a62988c69946516c4296a7f18fd29fc7e35fd6374489724918a5318ca511fd6bf8c311a4291c6234a4718ca51f8fe31ad63,0x12672703f19e94bce720004948cd337ffffc8f23e9ff87e3a04426842608426ffc5a10ce7405073843f1863188a220ca411846b58fe11bc69124631042719c72,0x3e689be641be617cc6a98d4350dad44e8320e6f88260fc4679826dffe637cc637cd4ffe8846bed337ff37fe8fa3188c6288a0e7c6022088f291c0002d60f7be3,0xa3328b0328af328af328ad328a4328a42a8ae2a8a3328a1328aa51691fc7f447fe8fc51ffa29fffff4fc45ffc51f17fe8a1a867fe26fc5e641906ffc46f9a86,0x1007381fe7fe800104428040290800107084ef9cded34ccd334d0817f32bcaf298ad287539c201785e66b43a314e1298a62bcc5328ad314ca29ca52a8a651426,0x2294c632944f8f9f410e80e7000802008023e3382e8ddce01a1e03a1c07a068221a83a0e041c0802008721083a021400e709c01384e80010140c0100d0140020,0x210a5234de3748e298a6210a651945b11a5a9d463a4a751d7d7f59dd1225c9246294c6329443a5af5f0c4690a4710c5214c63a94b5109c27fad7f2454922551,0x14a2b54a2b54a290aa2b8aa28d4a2854a2a9450fe619c2010bda10ffef39ce50942108421785ea494290fd3f4fe523bc211ad63205ef1a7e9dbfff949e779de1,0x13f7fe52f9ce7384210a52f9cded9cdad6b5b0817f32bcaf2b4ad287f39c201785e1685a5384b32ccaa515ea2a9456a8a7294aa2a9450a8a39a8b09a8a4528af,0x12908a5211ce73882112d2b4fc234ea4990d2348d2118be348c690dee10e7210fea609bff39ce1090210842178429085267fd3f4fe5239c211ad63505fb7fd3f,0x37085615fc3bfad7bdff5af9ce7384210fc3f5ad6b5fd7f59ceb39d61f87ebfad215a42b92e4292532189675882948452908415ac220842294841104425ac41,0xe7084e306ee705c1f19c0438c073bc070340d0380108067080211814720087500235e8215857f0ebeb5ef670856159c275ace739ce1084210af610842108421,0x18c3ef6b5ef6439d645fcfefad7bf7ffff9ce739d8c383ce00000003ff07fc7000e0000e7700e00000039c27004e13840038420080e07381effffff7c00f9c00,0x3e91fc49f8869ffd3ffa4ebddcebbaffb3af6b5af6b3fd7bdad7bdfce759d7f3fbeb5efdf39ce722ceb21ceb59ce739cec3ad7fd9ce73b0ec3afc73b0ec3b187,0x3f2fcbff949e9fad3f5c97217db24b53f97c4bfac5ffa7e9f8a5210beb5fc5fffc5f94be2f8be212d62fa53ff8a5f90bffffc5ff89695a6bffa52d48d3bdcbe9,0x1020a0df350d2344df31be62194621946360c8304c297ff297e9294a414982997d324ca4b90db294869927729252739d12448e7948e10c631944419065209a46,0x17f949673ace75842b0857f5fd728ca32348d1f9bf130e5735e433362337e2f30426fd11ffa228920c7420e67188872086a7ffffd2329442690646098720c866,0xaa2b8aa28d4a2854a2a9450fd3f905214fe52fa53b91c214852709d2939e523842108429d84219482108437085214fc3bfa53bdfe52f9ce7384210fc3f5ad29,0x38ce718e7318e731b5ad6c065fccaf2bcad2b4a3fce701bde3fbc6d1b4651fcb32ccaa515ea2a8aa294a528d45528a39a8b09a8a4528af528ad528ad528a4,0x3e0f0c1705c0303c1f704043b80d0341f0381f07fee0001f3b8070000018c00f8c6e01c6719c00184e30040319c6000c60ffc1efffdf003e472804029c7,0x2e6bc8666c426d45e618cdaa23ff4451241908338c4439043535ffea9a8cb528987290cc130e4190cc816906f9a8691a26318c4328c4328c6f9906d1840ffc00,0x42108411045b5af62d6847c60e2084410af421af421ace31afe31ac6317c635dc6358d6b1ad62589631afe358c621ac6b1ac6b1ac6b9465191a468fcda89872,0xff5fddff917ff8fff22c9ffac5891e4210a221444b589e94884294842109e2f8a9ffd0e230846408088c5a6309c610c49f88433274b58b6b59c47d0b6108563,0x1dd3fce7fad6b5ffeb5fffe5afc318fcb59f07d1fe71ad7ff8c7e39cebf8ce338fe71fce3ffd6bfffcb5fbfad7cf8c1c6738febbaeebface75ffff5ffff5f49f,0x3fffffffef7fffffffffffffffffffffffffffffddc77ddffbbfffbba7fbbe7fbba7fbba7ff5c7f9fe7f9fe7db8fdc74ff3fcfd3ffffffffffffee77ffd3fddf,0x20f7bde66b4c5ffcb0314ca29945798ad314ca29545f94b5314ca28cca2c0ca2bcca2bcca2b4ca290ca290aa2fcaa28cca284ca2a945ffffffffffffffffffff,0x1e20886208be2084e20846210442088220882210be209c410882110bff17ffff8bff11ce73904a0842a1082113e737b4d3334cd34205fccaf2bca62b4b0fce70,0x4313c631606317c43104431046317c6310c6210c62fffff17fe23ffe710c621894320d4217fe210842f8be2388e7388e739c4738822ddc2208be308821f8821,0x223485238c5298c6528fffffb96b7122a4912a8c5298c6528fffffff1ff88631084217c5f10c43f8c5f3fce239fe71086210c4310c5f1084310c62f8c4310c43,0x26a2914a2bd4a2b54a2b54a290aa2f8aa28d4a2854a2a9451a6f1ba4714c531fb9328ca2d8912d4fe31fa53f8ffebfafff8912d4923f8a7e98c6528bbeb5f1c1,0x5ef7bc2d6847f78e218c43128641a84f9cded9cdad6b5b0817d32bcaf2b4ad2c3f39c20f7bded6b5a5f78b09966a2a9457a8aa2a8a5517c52fd45528a39a8b0,0x27084210854108481504431884210bc2f08621fc62f1fc711fc210c4218863178621084218c5e18862188621882318bc318b42189a21882318bc31886310863,0x3fffffffffbfef7bc739ce739ce739ce73842108421f042108421084e10843fffffeffbdef7ffff9ce7384210fc610843bb842108c210f8210fc210b42108c21,0x248f36496a7c8f811f5a3ff02108403eb5fc1ff27e9f23f297d08001005ac1e4a7df44bf24200047ffffad2b4d7df4a5a9227de413e84fd044fd3f4ffe9ffd3f,0xd790ccd890de8bccef1bd447be88a248f191e419e6223c821a9fffff48ca5137e52f98261c83219902020df350d2344c63188651886518c0320d83092b4ae48,0x1451994509945528bafeb7b3e0f83e8e7f8fe719c671f4fd1f7e71ec781e87a1f4fd1ffbfc0f7b1efffdff5af9f1838ce718f181ca328ba46938d1f1bd130e57,0x1a6840bf995ef2fde5315a587e73841ef7fdef335adf98bff94c5314ca2bcc5fb5462a8ca294a52d4c5328a3328b0328a4328af328bb6a8ca2914651485515c5,0x37708822f8c22087e208462088611045bf844109c410904208841107e20844110442f8441104410885ff8bffffc5ff88e739c825042150841089f39bda6999a6,0x421886218862188621882318c55f8c6317c4310443110631386310c6210c62fffff17fe2fffff10c621894320d4217fe210842f8be2388e7388e739c4738822,0x11f439c807dce703dfff90002028180201a1000200e703dfff900020885008052100023f8fe0431884210be2f88621fc62fffff17fe210c421886318be318be2,0x3ce001004010040c1745c0343c1f4340443d044351f4380870100fa1c043908]) (hintWords 512 56 [0x4fa7de62b15e199631a98c5e4431889c4a19d53cb7843218c44e271389c4e430f06432e212865321912884321926935e227128644e25713c77843269888643,0x65efd969d1389de6cbdeb2f75ab158944a160b09d9754330942c161285b80251389d38254e6fd96cbdf61d96f6af0644e27deb2de61621b2c8631128944af3,0x61dc2be1c4fa7f8b8921a7c1c633198cc663318788694188c71031188c67a31188c78dc5e270f846f1a8d46a35e098d44633198d281c2994df02913bcd3a27,0x7cbec389fe3bd76cf54f8702c1633be77a67338c785717cbd4d0317a99ccef90b3d42c160b7282c1637f2432114fa7cc7c8e362d3ef97ca7f8ec361e2986c3,0xc864f67b1286798193d88432193d9ec8761e590c86430cbe53e9fe26313e9f0718cc6633189596cb79a7c4e9f1389de6277c8953e2779bef86cbb00c53e1c,0xe873f9d56a8d3a52190c8643219e686432190c86432190c90d44190ca8832190886432190cf3032190c86796190c86528271384442437e09544271389c4f55,0xe20c40201008359d9418703883100804020ec75fadd5ea74e9f3a98ca9061c0e20d06201074840830e20c40200e0710620106e758830e07106201008041d1,0x884432110884422110884632438cc60221108844c66308844382b08844c6638b8ae2f16088442315088442211418703883418703883100804020ed081061c,0x960582c160b05bb8160b28cc6633198cc6633198fb6633198cc78db94763b620e094331ca804422110884422110884422118d844221108844221108c6a352b,0xb05838160b0582c63318582c160b0582cbdee2f795c0ddedee89de6f235c1cece3886434e89e402713c45ec2513a552a160b25439dbdb3db7f737b228d08a,0xb0582c16108582c160b1e4f2160b0642c160b0582c160b0582c160b0582c160b05a42439090cc663])) n56_cfg n56_l7 n56_len7 rfl (by decide +kernel)
def n56_d8 : List (List Nat) := (n56_d8_0 ++ (n56_d8_1 ++ n56_d8_2))
theorem n56_l8 : LevelN true n56_T 8 n56_d8 := (LevelN_append n56_l8_0 (LevelN_append n56_l8_1 n56_l8_2))
def n56_x8 := toC16 n56_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len8 : 173 = n56_d8.length := by decide +kernel
def n56_d9 := [[BW,CQ,DL,EK,FR,GC,HD],[CQ,DL,EH,EK,FR,GC,HD],[AR,CQ,DL,EK,FR,GC,HD],[BC,CQ,DL,EK,FR,GC,HD],[CQ,DL,EK,EY,FR,GC,HD],[AC,CQ,DL,EK,FR,GC,HD],[CI,CQ,DL,EK,FR,GC,HD],[BN,CQ,DL,EK,FR,GC,HD],[CQ,DL,EK,FR,GC,GT,HD],[G,CQ,DL,EK,FR,GC,HD],[CQ,DL,EK,FH,FR,GC,HD],[AF,CQ,DL,EK,FR,GC,HD],[CQ,DB,DL,EK,FR,GC,HD],[AW,CQ,DL,EK,FR,GC,HD],[CQ,DL,EK,FR,GC,GW,HD],[I,CQ,DL,EK,FR,GC,HD],[CQ,DJ,DL,EK,FR,GC],[A,CQ,DL,EK,FR,GC],[AI,CQ,DL,EK,FR,GC,HD],[CQ,DL,EK,FR,GC,GX,HD],[CQ,DL,EK,FR,GC,HF],[AO,CQ,DL,EK,FR,GC],[O,CQ,DL,EK,FR,GC,HD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l9 : LevelN true n56_T 9 n56_d9 :=
  levelStep_fast (nl := 173) (nx := n56_x8) (hintZip n56_h 2341 (hintWords 32 102 [0x3ed1b7ed7fc7fffc6fffdff6b7e3f8c7f1bc7f1e86d1fc7f18d5053d4f5354d57eaaafd551fd5fad7e3dab63fab6ffabefdabedaaaadfabbffabffeaab51ffea,0x3e4c12a4a92a1eeeb9a87ffae6a1fd6a1dd6a1fd6b5a87f5ad7e1f92a1e903fb87f90fc3f0d4350fcff092bf09324c92a4a92a4a9084256a4a92a1fd6a37fc63,0xe1ffc3f807e1785a1f84e13c15053d4f5354d51d5557fffa87eaffff0dabbbfc3eadbfeafbf6afb6aaab7eae9feaf9faaad43ffab37be737be6b5ad7f927ee4,0x343d0c9f1ffe31e4832549526895a9084f93fffd4951fc751ec751ff75ad47ffd6b51d7551d7551f4951fc9f1fea3ad4907fdedfb60dfb5ff81ff883cf87e1ad,0x3b72388e2388e27fe4cf6f7fe7ffc7eb5ad7f5a92a4fd48e710992649525495257ff27c9f276a4254951dee31dee3d5755f8c9fb8fe4f92a4d107f18fe3f8fe3,0x1c42288a2288a2288affc9f27d445115d27d5b27d5b27d5f27d5f27d5527d55f93e4fabe4fabbf566f7ce6f7cd6b5ad49bcd49dcd49fad49bad495ad495af724,0x15053d4f555b5556adaaaaaaaaaaac36aac3eaabfeaabf6aad5b5afd55af555afd55afd55aaa0ffbdbf6c1bf6bfb0275c4791c4711a4877fffc1ffc3f0d6fc8e,0x8dffdb5255a421084691bf6d49b6d49b6d49f6d495ab7a4a93e4f93eda93eda92b5241ff7b7ed837ed7fe1fffe0fffdff6b7f0fffff83fff7fead6ffffffff0,0x2f7fe7efa92a4fbdfffbeb5ad49ff908f23eb5254957eeaf23c8f2108423c8fcdef96ddb96fff56fff927ee4f93e4f91a4cfef7fe7fffffed6fc9ff908d2348d,0x155555555555f86d5b87d55abfedaaaadfabbffabfffabfffabfffab7b5549b7d49f7e5f77d7efcdef9abea4a92af7d6affe49fb93e4f92a4e91e4f92a4a933f,0x3f3f7a7fffffffffffffffffebff86a1fffff3b9c7ffc3f0fe0fdbdbb6c1bf6bff0dff70fbffffbfed6fe1fdeff0fbffffbfed6ffffffe0a82b757d5fb5354d,0x2a7f8fbf3f7a3f9ea3a9fe3fffffffffffffffe87bbeff61ff7ffd87fcf877ff87f5ffea1fffffeffa7ff7ae3b8ee3b8ee3ffa70f7e1ffc3f0ffe1f87ffef43d,0x7ffd6bf18fff18fff1ebfaff467efc6e3b8ee3b8e3e8c7f19c671fce33fc7de9fe7e8c7ff8fffffffad7cee71fe33fce3e8fbbe8f63ff7e3d9fe3f9f63f9ea3,0x7ff8f5ffff5ff8ffff8ffffffffd6bff1fc63f8fe3f8ffaa8ebfd7fe3ffc7f1ec7b1fc7bffc7ffec7ffebbff8fffe8eb518fff1d7f5ffffad7ff5fd7e3fd475,0x3e7fe0ff3e0ff3e8e1ffc3ff8741d57faa87fa0fcff09fffafebfafffad7cf8a9f410ebfffff61eeffff877af87fad87ffd74ff0fcfd0d6a1feaa1aebe11ffe3,0x3ff0d43ffeffffff7ff9ffb3fcfd0fc3d3ecff3e0f8387ff0fffbd8761fff7fd87e1f84e13ff7bfd7ff0d43ffeffffff7ffffe7c60ff087fffffffd6bfafebff,0x3e31fc7bfefffd8f43d0fe3f8c7ff8f7ffeffad7fffffc7ff8fe3d8f63f8ffffff551d75f1f7ff1fffd1ef63ffea3affe3f87bbfff61ffffffef7ffffffdeff5,0x37deeffdef77ddfffffffbffffbfefffffffffff7ffeffffffffffffbffffffff7bdefffffffffff7ffeffffffffff8fff18fff1ebfadfc7fffc7bfff7fd6be3,0x2bfffffffb9dfae2bfeff6edffaedffeefff6eef7f5afffffbbfffbbffababffbb7ffef7deefbdef77ffeffffffbdef77ffeffffffbdef7fffff7bdefbbeefbd,0x3df77ddff7bfff63f8ff9cef3bff757df755dff7bfffffdfffffe73bdfc63eeffddfffddfffffd77faefbbeefd7bfaffbf777fffbbffc7ffffffee77ddffbabf,0x3bddeffddfffbfffffef7bfef7bddefbddfffbfffffef7bdfffffebb7edbbbe77bfeeffceffdd5f7dd577fdeffffff75deebbdbdfb7eefb7ff3bcef3bbfffddf,0x3ffffffffffffafebffffffffffdeffbdef7ffffffffffbdef7ffffffffffbdef7ffffffdeffbdef7bdef7bdeffbdef7bbdef7deef7deefffdf7bddf7bbef7bd,0x1bfefffffffbafebfdffffdff7ffffffffffffffffdefffffffffffffffffffffffaeebfffebffffffffebfafebfaffffdff7fffeb5fef7fefffffffbf]) (hintWords 512 56 [0x9fcf83d3d91492793b2a870393a104e43d389bcd886559acd2472a0c86667320ccc43226984bc4d2e96cb04d2b1309a492a0e07065299449c4c1e934964724,0xab8783d564610d1955aa0783c1e0f54ea434a8d429e34a7536994b3d0cc66330e07e9549a407a446934d1e8d45a218e8643218cc6633920703942a08706540,0xb32584a25102593a964b5944a254ea592c20b258c4b6212a5ac3604b070641e9f49c4221af884435eaed703c1e0f0783c1e0f56c3d5a0f0783d590f5603c1e,0x470706577190c83d76190caea32195d064320e07c3973b90783f710e5c2de1f0f90edd6d12894409d565b04a9d102b0876b560944a43b516cb61cb4da03d67,0xc6e20c78c318acf78b4de2b13883188442633dde2dc7bb526d3760c3e1b0a1ec260f0581a652e692b0f873001f0fdfc3f7e475f4381f0fdf03f7bbd23af378,0xc86742c30ce833f9ec406432c3bc90d8643b0d366a1ccee73379acce23301e3188442633188442633de5d367b318732c63cae50f793106493791c863f1c63,0xc86754251009440194e86596e2d4b2c4ae2710953a2065ea34a207167b15890e07196e8d3e9841a57166749a30c866f4cb12882c425ae38887a221c9c3219,0xd75f03e1f0fdadf2f9b1d3a5863669a4c663318944a2031a759a254e98c4063106973f8b319a4c77b668944a1c0e080c69d31871d1ad1069727acd5cf83219,0xe07f621fddba0579cdd0af7243218c839b831870381c3198cc7b10f87cc6637cba36fb6da87c3e1f0e18f69b3ca07f64630e18f621f0fbe7506331ec065af,0xe7037e1c0e038381c0708040201057aad4fa1cda5a1c0e07038190c864321f0e0677c190f87f7afcde0703fb10f8ac56190c87c3e43b210eba437e10c861c,0xc9f082399e0844221e4e88379b24e880409dbedc53a2010276a1449bcb8380e0e0701c0e0e038402007070380e100804020d06301c1c0e038381c0e070381c,0xfdb1ecf6b2d46602110844421108894222508844221108844222110881a5bd69094221112844222110df9a425088444a1108cbc221108ba38811088478611,0xa9d1a79320a854389d1072b7db44e880409dc6e02e69d100813b52a2cee62210f88442e8e4f203e1f0f87c42210e71f3994e307c3ef6d4884421ee2dfc3e1f,0xb096be95a3ccc38161285838250b0582ce812f382c25e6859d025e6059d025e58584a16190942a1c0e0542a150a87038151008040200a8703815100804020,0x582c16128584a160b05838954ea543e160ff203e16128582c250e274381c0f8583fb50f8584a200b05b54254ae872e950e0583e16b68942c20])) n56_cfg n56_l8 n56_len8 rfl (by decide +kernel)
def n56_x9 := toC16 n56_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len9 : 23 = n56_d9.length := by decide +kernel
def n56_d10 := [[CQ,DL,EK,FR,GC,HD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l10 : LevelN true n56_T 10 n56_d10 :=
  levelStep_fast (nl := 23) (nx := n56_x9) (hintWords 512 56 [0xfce0401f9b8743b360e8743e1d9a87e681d1007439330e876641c0fcc6601f97880412e0ecb6581d0e0743a1c0fcae541f9488041280ec9e4c1d92c924722,0xe07c3a1f0e0743a1c]) n56_cfg n56_l9 n56_len9 rfl (by decide +kernel)
def n56_x10 := toC16 n56_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len10 : 1 = n56_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_L : LowN true n56_R n56_T 11 :=
  lowSearch n56_B n56_l10 (by decide +kernel)

def raw : Nat := 1393785281137589340
def wit : Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.or, [2, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [10, 7]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [12, 0]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [11, 9]⟩, ⟨.and, [15, 13]⟩, ⟨.not, [16]⟩, ⟨.and, [17, 14]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n56_T) (V := 13) (p0 := 2) (p1 := 7) (p2 := 15) (p3 := 31)
    (by decide +kernel) (by decide +kernel) n56_B n56_L h hlt
end PEqualNP.Outside.V_meta_127824__k13
theorem PEqualNP.Outside.V_meta_127824__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1393785281137589340 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1393785281137589340 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127824__k13.upper, PEqualNP.Outside.V_meta_127824__k13.lower⟩
