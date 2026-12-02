import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127593__k13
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
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []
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
def w0:=0xaaaaaaaaaaaaaaaa
def w1:=0xf0f0f0f0f0f0f0f0
def w2:=0xcccccccccccccccc
def w3:=0xff00ff00ff00ff00
def w4:=0xffff0000ffff0000
def w5:=0xffffffff00000000
def w6:=0xf0f00000f0f0
def w7:=0xcc00cc00cc00cc00
def w8:=0x3030303030303030
def w9:=0x8888888888888888
def w10:=0xa0a0a0a0a0a0a0a0
def w11:=0xffff00000000
def w12:=0xaaaaaaaa00000000
def w13:=0xf000f000f000f000
def w14:=0xaaaa0000aaaa0000
def w15:=0xc0c0c0c0c0c0c0c0
def w16:=0xcc0ccc0ccc0ccc0c
def w17:=0xffff000000000000
def w18:=0x22aa22aa22aa22aa
def w19:=0xf000f000f000f0
def w20:=0xc0c0c0c0c0c0c0c
def w21:=0xf0f00000f0f0000
def w22:=0xaa00aa00aa00aa00
def w23:=0xaaaa0000aaaa
def w24:=0x30f030f030f030f0
def w25:=0x5555555500000000
def w26:=0x4c4c4c4c4c4c4c4c
def w27:=0x5555000055550000
def w28:=0xff000000ff000000
def w29:=0xffaaff00ffaaff00
def w30:=0xcc00cc00cc00cc
def w31:=0xa0a0a0a0a0a0a0a
def w32:=0xf0f00000f0f00000
def w33:=0xaaaaffff00000000
def w34:=0xffffffffffff0000
def w35:=0xa0a00000a0a0
def w36:=0x8800880088008800
def w37:=0x44cc44cc44cc44cc
def w38:=0xfffff0f0fffff0f0
def w39:=0xfff0fff0ff00ff00
def w40:=0xffffaaaaffffaaaa
def w41:=0xc0c00000c0c0
def w42:=0x5050505050505050
def w43:=0x5555ffff00000000
def w44:=0xeeaaeeaaeeaaeeaa
def w45:=0xfaaafaaafaaafaaa
def w46:=0xfafafafafafafafa
def w47:=0xffff555500000000
def w48:=0x70f070f070f070f0
def w49:=0x8080808080808080
def w50:=0xe0a0e0a0e0a0e0a0
def w51:=0xf0f0f0f000000000
def w52:=0x505000005050
def w53:=0x2222222222222222
def w54:=0x4444444444444444
def w55:=0x7070707070707070
def w56:=0x8808880888088808
def w57:=0xaaaaaaaaaaaa
def w58:=0xf000f000f000f00
def w59:=0x22a222a222a222a2
def w60:=0xffffaaaaffff0000
def w61:=0xff000000ff0000
def w62:=0x50f050f050f050f0
def w63:=0x5500550055005500
def w64:=0xaaaaaaaaaaaa0000
def w65:=0xeca0eca0eca0eca0
def w66:=0xfff0ff00fff0ff00
def w67:=0xffff0000
def w68:=0xe0a00000e0a0
def w69:=0xccc0ccc0ccc0ccc
def w70:=0x4400440044004400
def w71:=0x55550000ffff0000
def w72:=0xa2a2a2a2a2a2a2a2
def w73:=0xaaaa0000aaaaaaaa
def w74:=0xf0f0f0f0
def w75:=0x70f0000070f0
def w76:=0xf0000000f000
def w77:=0xf0f0f0f00000000
def w78:=0x20a020a020a020a0
def w79:=0x88cc88cc88cc88cc
def w80:=0xa0f0a0f0a0f0a0f0
def w81:=0xaaaaaaaa0a0a0a0a
def w82:=0xfff0fff0fff0fff0
def w83:=0xfff00000fff0000
def w84:=0x4c0c4c0c4c0c4c0c
def w85:=0x8c0c8c0c8c0c8c0c
def w86:=0xaa0aaa0aaa0aaa0a
def w87:=0xb0f0b0f0b0f0b0f0
def w88:=0xbb00bb00bb00bb00
def w89:=0xcfcfcfcfcccccccc
def w90:=0xf0a0f000f0a0f000
def w91:=0xeca00000eca0
def w92:=0xf0f0f000f0f0f0
def w93:=0xf00ff000f00ff00
def w94:=0x2a2a2a2a2a2a2a2a
def w95:=0x3300330033003300
def w96:=0x5555ffff55550000
def w97:=0x7700770077007700
def w98:=0x8a0a8a0a8a0a8a0a
def w99:=0xa000a000a000a000
def w100:=0xaaaaffffaaaa0000
def w101:=0xcc88cc88cc88cc88
def w102:=0xf0ff0000f0ff0000
def w103:=0xfcccfcccfcccfccc
def w104:=0xff0f0000ff0f0000
def w105:=0xfff0f0f0fff0f0f0
def w106:=0xffff8800ffff8800
def w107:=0xaaaaaaaa
def w108:=0xf0a0f000f0a0f00
def w109:=0x3333303033333030
def w110:=0x3333333333330000
def w111:=0x4404440444044404
def w112:=0x5f005f005f005f00
def w113:=0xaaaa0000ffff0000
def w114:=0xaaaaaaaa0000aaaa
def w115:=0xaaaaffffaaaaaaaa
def w116:=0xc000c000c000c000
def w117:=0xcececececececece
def w118:=0xcfcfcccccfcfcccc
def w119:=0xeeaeeeaeeeaeeeae
def w120:=0xf000ff00f000ff00
def w121:=0xfafa0000fafa0000
def w122:=0xff00f000ff00f000
def w123:=0xffa0ffa0ffa0ffa0
def w124:=0xffff5555ffff0000
def w125:=0xffffaaaa00000000
def w126:=0x30f0000030f0
def w127:=0xc0000000c000
def w128:=0xeeaa0000eeaa
def w129:=0xfafa0000fafa
def w130:=0xff000000ff00
def w131:=0x88008800880088
def w132:=0xaa00aa00aa00aa
def w133:=0x3232323232323232
def w134:=0x3333333330303030
def w135:=0x5050f0f05050f0f0
def w136:=0xaa22aa22aa22aa22
def w137:=0xaaaa0a0aaaaa0a0a
def w138:=0xaaaafafaaaaafafa
def w139:=0xcccc0ccccccc0ccc
def w140:=0xcccc4c4ccccc4c4c
def w141:=0xcccc8c8ccccc8c8c
def w142:=0xf5f50000f5f50000
def w143:=0xff003f00ff003f00
def w144:=0xff005f00ff005f00
def w145:=0xff00af00ff00af00
def w146:=0xff88ff88ff88ff88
def w147:=0xffff0f00ffff0f00
def w148:=0xffff8a0affff8a0a
def w149:=0xfffff000fffff000
def w150:=0xfffffffff0f0f0f0
def w151:=0xaaaa00000000
def w152:=0xaaaaffffaaaa
def w153:=0xeeae0000eeae
def w154:=0xffaa0000ffaa
def w155:=0xffff0000aaaa
def w156:=0xffff0000f0f0
def w157:=0xffffaaaaaaaa
def w158:=0xffffffff0000
def w159:=0xfa00fa00fa00fa
def w160:=0xa0aaaaa0a0aaaaa
def w161:=0xaaa0aaa0aaa0aaa
def w162:=0xc4c0c4c0c4c0c4c
def w163:=0xf0f0a0a0f0f0a0a
def w164:=0xf0ff0f00f0ff0f0
def w165:=0xf0fffff00000000
def w166:=0xfff00f00fff00f0
def w167:=0x2aaa2aaa2aaa2aaa
def w168:=0x3000300030003000
def w169:=0x3232303032323030
def w170:=0x3333222233332222
def w171:=0x40c040c040c040c0
def w172:=0x40f040f040f040f0
def w173:=0x440c440c440c440c
def w174:=0x44c444c444c444c4
def w175:=0x44f444f444f444f4
def w176:=0x5555555555550000
def w177:=0x55555555ffff0000
def w178:=0x5555aaaa5555aaaa
def w179:=0x66a666a666a666a6
def w180:=0x80c080c080c080c0
def w181:=0x80f080f080f080f0
def w182:=0x88f888f888f888f8
def w183:=0x8c8c8c8c8c8c8c8c
def w184:=0xa0aaa0aaa0aaa0aa
def w185:=0xa888a888a888a888
def w186:=0xaaa0aaa0aaa0aaa0
def w187:=0xaaaa000000000000
def w188:=0xaaaa0aaaaaaa0aaa
def w189:=0xaaaa2a2aaaaa2a2a
def w190:=0xaaaaa0a0aaaaa0a0
def w191:=0xaaf0aaf0aaf0aaf0
def w192:=0xacacacacacacacac
def w193:=0xafafafaf00000000
def w194:=0xb0b0b0b0b0b0b0b0
def w195:=0xb8f8b8f8b8f8b8f8
def w196:=0xc0ccc0ccc0ccc0cc
def w197:=0xc0f0c0f0c0f0c0f0
def w198:=0xc8c8c8c8c8c8c8c8
def w199:=0xd0d0d0d0d0d0d0d0
def w200:=0xe2a2e2a2e2a2e2a2
def w201:=0xeaeaeaeaeaeaeaea
def w202:=0xeea2eea2eea2eea2
def w203:=0xeeeeeeeeeeeeeeee
def w204:=0xf000f0f0f000f0f0
def w205:=0xf0a0f0a0f0a0f0a0
def w206:=0xf0f01050f0f01050
def w207:=0xf0f030f0f0f030f0
def w208:=0xf0f05050f0f05050
def w209:=0xf0f08000f0f08000
def w210:=0xf0f0a0a0f0f0a0a0
def w211:=0xf0f0c000f0f0c000
def w212:=0xf0f0ffff00000000
def w213:=0xf0fff0f0f0fff0f0
def w214:=0xf5f5f5f500000000
def w215:=0xfafaf0f0fafaf0f0
def w216:=0xfafafafa00000000
def w217:=0xfcfcfcfcfcfcfcfc
def w218:=0xff000f00ff000f00
def w219:=0xff00ff00ffffff00
def w220:=0xff0ff000ff0ff000
def w221:=0xff0fff00ff0fff00
def w222:=0xffaaffaaffaaffaa
def w223:=0xffccffccffccffcc
def w224:=0xfff00000fff00000
def w225:=0xffff000055550000
def w226:=0xffff0000aaaa0000
def w227:=0xffff0000f0f00000
def w228:=0xffff0000ffffaaaa
def w229:=0xffff0a0affff0a0a
def w230:=0xffff0c0cffff0c0c
def w231:=0xffff5555aaaa0000
def w232:=0xffff8808ffff8808
def w233:=0xffffaaaa0000aaaa
def w234:=0xffffaaaa55550000
def w235:=0xffffaaaaaaaaaaaa
def w236:=0xffffffff0000aaaa
def w237:=0xffffffff55550000
def w238:=0xffffffffaaaa0000
def w239:=0xffffffffaaaaaaaa
def w240:=0x44cc000044cc
def w241:=0x50f0000050f0
def w242:=0x707000007070
def w243:=0x808000008080
def w244:=0xa0000000a000
def w245:=0xa0f00000a0f0
def w246:=0xaaaaf0f0fafa
def w247:=0xb0b00000b0b0
def w248:=0xf0f0f0f0f0f0
def w249:=0xfafafafafafa
def w250:=0xff880000ff88
def w251:=0xfff00000ff00
def w252:=0xfff00000fff0
def w253:=0x5000f0005000f0
def w254:=0xf050f000f050f0
def w255:=0xf0a0f000f0a0f0
def w256:=0xff00f000ff00f0
def w257:=0xfff0f000fff0f0
def w258:=0x444044404440444
def w259:=0x505ffff00000000
def w260:=0xa0a0a0aaaaaaaaa
def w261:=0xa0affff00000000
def w262:=0xa0affff0a0a0a0a
def w263:=0xf0000000f000000
def w264:=0xf00fff00f00fff0
def w265:=0xf0a0f0a0f0a0f0a
def w266:=0xf0f0000ffff0000
def w267:=0xf0f0f000f0f0f00
def w268:=0xf0f0f0f0a0a0a0a
def w269:=0xf0faaaa0f0faaaa
def w270:=0xf0fff000f0fff00
def w271:=0xff00ff00ff00ff0
def w272:=0xffff0f00ffff0f0
def w273:=0x2a0a2a0a2a0a2a0a
def w274:=0x3030323230303232
def w275:=0x3030333330303030
def w276:=0x3232323230303030
def w277:=0x3333222233330000
def w278:=0x3333303030303030
def w279:=0x3333333322222222
def w280:=0x3cfc3cfc3cfc3cfc
def w281:=0x3f003f003f003f00
def w282:=0x40cc40cc40cc40cc
def w283:=0x4ccc4ccc4ccc4ccc
def w284:=0x50500000f0f0f0f0
def w285:=0x50505050f0f0f0f0
def w286:=0x5050ffff00000000
def w287:=0x5050ffff50505050
def w288:=0x5550550055505500
def w289:=0x5550555055005500
def w290:=0x5550fff05500ff00
def w291:=0x55550000f5f50000
def w292:=0x55550000f5f5f0f0
def w293:=0x55555050fffff0f0
def w294:=0x5555f0f05555f0f0
def w295:=0x5555f5f500000000
def w296:=0x5555f5f50000f0f0
def w297:=0x5555ffff5050f0f0
def w298:=0x5f5f00005f5f0000
def w299:=0x5f5f5f5f00000000
def w300:=0x7030703070307030
def w301:=0x7788778877887788
def w302:=0x80cc80cc80cc80cc
def w303:=0x88aa88aa88aa88aa
def w304:=0x8a8a8a8a8a8a8a8a
def w305:=0xa0a0a0a0aaaaaaaa
def w306:=0xa0a0aaaaa0a0aaaa
def w307:=0xa0a0f0f000000000
def w308:=0xa0a0ffff00000000
def w309:=0xaaa0aa00aaa0aa00
def w310:=0xaaa0aaa0aa00aa00
def w311:=0xaaaa0000fafaf0f0
def w312:=0xaaaaaaaaa0a0a0a0
def w313:=0xaaaaaaaafafafafa
def w314:=0xaaaafafa0000f0f0
def w315:=0xaaaaffaaaaaaffaa
def w316:=0xaaccaaccaaccaacc
def w317:=0xaaeeaaeeaaeeaaee
def w318:=0xaf00af00af00af00
def w319:=0xafa0afa0afa0afa0
def w320:=0xafaaafaaafaaafaa
def w321:=0xafaf0000afaf0000
def w322:=0xafafaaaa0f0f0000
def w323:=0xb030b030b030b030
def w324:=0xc0c08080c0c08080
def w325:=0xcc44cc44cc44cc44
def w326:=0xcf00cf00cf00cf00
def w327:=0xdcdcdcdcdcdcdcdc
def w328:=0xdd00dd00dd00dd00
def w329:=0xe0e0e0e0e0e0e0e0
def w330:=0xf0000000f0000000
def w331:=0xf0c0f0c0f0c0f0c0
def w332:=0xf0f00000f0f0f0f0
def w333:=0xf0f00000ffff0000
def w334:=0xf0f000f0f0f000f0
def w335:=0xf0f050f0f0f050f0
def w336:=0xf0f07070f0f07070
def w337:=0xf0f08080f0f08080
def w338:=0xf0f0a000f0f0a000
def w339:=0xf0f0f000f0f0f000
def w340:=0xf0f0f0f0a0a0a0a0
def w341:=0xf0f0fafaf0f0fafa
def w342:=0xf0f0fff0f0f0fff0
def w343:=0xf0f0fffff0f0f0f0
def w344:=0xf0fff000f0fff000
def w345:=0xf2f2f2f2f2f2f2f2
def w346:=0xf444f444f444f444
def w347:=0xf5f5555500000000
def w348:=0xf5f55555f0f00000
def w349:=0xfa00fa00fa00fa00
def w350:=0xfaaaffaafaaaffaa
def w351:=0xfafa0000fafafafa
def w352:=0xfafaaaaaf0f00000
def w353:=0xfafafafaf0f0f0f0
def w354:=0xffa0fff0ff00ff00
def w355:=0xffaaff00ff00ff00
def w356:=0xffaaff00ffffff00
def w357:=0xfff00000ff000000
def w358:=0xfff000f0fff000f0
def w359:=0xfff00f00fff00f00
def w360:=0xfff0ff00ffffff00
def w361:=0xfffaff00fffaff00
def w362:=0xffff00000f0f0000
def w363:=0xffff0000fffff0f0
def w364:=0xffff00f0ffff00f0
def w365:=0xffff050500000000
def w366:=0xffff0a0a00000000
def w367:=0xffff0a0a0a0a0a0a
def w368:=0xffff0f0f00000000
def w369:=0xffff0f0fffff0000
def w370:=0xffff505000000000
def w371:=0xffff505050505050
def w372:=0xffff5050ffff5050
def w373:=0xffff5555f0f05050
def w374:=0xffff8c0cffff8c0c
def w375:=0xffffa0a000000000
def w376:=0xffffa0a0ffffa0a0
def w377:=0xffffaaaa0f0f0a0a
def w378:=0xffffaaaaffff0a0a
def w379:=0xfffff0f000000000
def w380:=0xfffff0f0f0f0f0f0
def w381:=0xfffff0f0ffff0000
def w382:=0xffffff00ffffff00

def s0_T : Nat := 3327647950551526958
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32]
def s0_QM : List Nat := [1,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2:=[[w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 786453085251308266
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,8,32,64,128,512,2048]
def s1_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_3:=[[w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 623758066183571624
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,32,128,2048]
def s2_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 4095 4 12 4096 68736258049 281474976710655 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_3:=[[w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 12172289627275438316
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s3_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_3:=[[w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 39070638895976074
def s4_R : List Nat := [0,1,2,3,4]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,2,10),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (17361641481138401520,4,[1,0,3,4],false) := mkSlice (w := 4) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (281470681808895,4,[1,0,3,2],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(1085102592571150095,4,[0,1,3,4],false),(17361641481138401520,4,[1,0,3,4],false),(281470681808895,4,[1,0,3,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_2
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,3,7,9,10,11,14,15,17,19,23],[0,2,4,5,6,8,12,13,16,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,8,128,512,1024,2048,16384,32768,131072,524288,8388608]
def s4_QM : List Nat := [1,4,16,32,64,256,4096,8192,65536,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 3 3 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_4:=[[w130,w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 3) rfl rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 1 = s4_d_4.length := rfl
def s4_d_5:=[[w0,w2,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 1) (nx := s4_x_4) (decHints s4_P 6 [0x320110]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 434041037028460038
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4]
def s5_QM : List Nat := [1,8,16,32,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 63 2 6 64 65 4095 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1:=[[w31,w20],[w46,w217]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2:=[[w31,w2,w1],[w20,w0,w1],[w0,w1,w217],[w2,w1,w46]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 4 [0x1100]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3:=[[w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [0x1203]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 3182967604875373612
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32]
def s6_QM : List Nat := [1,2,16,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 31 3 5 32 1057 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1:=[[w2,w329],[w327,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2:=[[w53,w2,w1],[w42,w2,w1],[w10,w2,w1],[w2,w203,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 2 [1]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := rfl
def s6_d_3:=[[w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (decHints s6_P 4 [0x1203]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 164946853241684554
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (71777214294589695,4,[1,0,2],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(71777214294589695,4,[1,0,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,6,9],[0,2,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,64,512]
def s7_QM : List Nat := [1,4,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 2 2 4095 4 12 4096 68736258049 281474976710655 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,3,2,4,5,6]]
def s7_d_3:=[[w159,w0,w2,w1],[w31,w42,w2,w3],[w26,w0,w1,w3],[w0,w198,w1,w3],[w0,w2,w1,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 5 = s7_d_3.length := rfl
def s7_d_4:=[[w31,w0,w2,w1,w3],[w42,w0,w2,w1,w3],[w10,w0,w2,w1,w3],[w0,w2,w1,w46,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 5) (nx := s7_x_3) (decHints s7_P 10 [0x3105164022]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 4 = s7_d_4.length := rfl
def s7_d_5:=[[w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 4) (nx := s7_x_4) (decHints s7_P 12 [0x1e17e01e123541e0]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 12948046500200494
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,32]
def s8_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 4095 4 12 4096 68736258049 281474976710655 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3:=[[w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 4485090715960753726
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,16,32]
def s9_QM : List Nat := [1,64,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 7 5 3 8 4681 32767 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_1:=[[w2,w345],[w117,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 2 = s9_d_1.length := rfl
def s9_d_2:=[[w31,w2,w1],[w53,w2,w1],[w2,w203,w1],[w2,w1,w46]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 2) (nx := s9_x_1) (decHints s9_P 2 [1]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 4 = s9_d_2.length := rfl
def s9_d_3:=[[w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 4) (nx := s9_x_2) (decHints s9_P 4 [786]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 17451714848096318
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s10_B s5_B s5_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,4,5],[0,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,16,32]
def s10_QM : List Nat := [1,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4:=[[w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [0x7e0]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 1079191527864536826
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s11_B s6_B s6_L (by decide +kernel)
def s11_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,16,32,64,128,512,1024,2048]
def s11_QM : List Nat := [1,4,256,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4:=[[w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [0x5e0]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 13016216221138478
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,4,12),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,6,[1,3,2,4],false) := mkSlice (w := 0) s12_B s7_B s7_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,6,[1,3,2,4],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,5,9,10,11,12,13,17,18,19,21],[0,4,6,7,8,14,15,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,32,512,1024,2048,4096,8192,131072,262144,524288,2097152]
def s12_QM : List Nat := [1,16,64,128,256,16384,32768,65536,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_6:=[[w0,w2,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [0x1afe0]) s12_cfg (LevelN_nil true s12_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 7668058320836127338
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,32,64]
def s13_QM : List Nat := [1,4,16,128]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 15 4 4 16 4369 65535 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2,3,4]]
def s13_d_1:=[[w0,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_1 : LevelN true s13_T 1 s13_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 0) rfl rfl (by decide +kernel)
def s13_x_1 := toC16 s13_d_1
theorem s13_n_1 : 1 = s13_d_1.length := rfl
def s13_d_2:=[[w20,w0,w2],[w8,w0,w1],[w0,w15],[w0,w15,w2],[w0,w15,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 1) (nx := s13_x_1) (decHints s13_P 2 [0]) s13_cfg s13_l_1 s13_n_1 rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 5 = s13_d_2.length := rfl
def s13_d_3:=[[w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 5) (nx := s13_x_2) (decHints s13_P 5 [0x10243]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 2893606913523066920
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [8,32]
def s14_QM : List Nat := [1,2,4,16,64,128]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 63 2 6 64 65 4095 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,3]]
def s14_d_1:=[[w31,w53],[w9,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_1 : LevelN true s14_T 1 s14_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 0) rfl rfl (by decide +kernel)
def s14_x_1 := toC16 s14_d_1
theorem s14_n_1 : 2 = s14_d_1.length := rfl
def s14_d_2:=[[w31,w0,w2],[w53,w0,w1],[w9,w0,w1],[w10,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 2) (nx := s14_x_1) (decHints s14_P 4 [0x1100]) s14_cfg s14_l_1 s14_n_1 rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 4 = s14_d_2.length := rfl
def s14_d_3:=[[w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 4) (nx := s14_x_2) (decHints s14_P 4 [786]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 2938643597002025160
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(17361641481138401520,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false),(14757395258967641292,3,[0,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_3
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(3,[]),(0,[(0,1,2)]),(1,[(2,0,1)]),(0,[(2,1,2)]),(2,[(0,0,2)]),(2,[(0,0,1)]),(2,[(2,0,2)]),(1,[(0,0,2)]),(2,[(2,0,1)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,6,7,11,13],[0,1,2,4,5,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,64,128,2048,8192]
def s15_QM : List Nat := [1,2,4,16,32,256,512,1024,4096,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 12 12 2047 5 11 2048 17600780175361 36028797018963967 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,2,3,4,5,12,6,7,13,14,16,21,22,28,15],[18,19,20,24,25,8,17,23,26,27,29,30,36,37,45,50],[9,38,39,40,41,46,47,48,51,52,54,10,11,31,32,33],[34,35,42,43,44,49,53,55,56,57,58,59]]
def s15_d_2:=[[w185,w15,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_2 : LevelN true s15_T 2 s15_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 1) rfl rfl (by decide +kernel)
def s15_x_2 := toC16 s15_d_2
theorem s15_n_2 : 1 = s15_d_2.length := rfl
def s15_d_3:=[[w19,w9,w10,w2],[w69,w168,w0,w1],[w69,w95,w0,w1],[w69,w0,w15,w13],[w53,w0,w15,w13],[w273,w2,w1,w3],[w94,w15,w2,w13],[w167,w2,w13,w1],[w167,w2,w1,w3],[w24,w0,w2,w13],[w62,w0,w2,w13],[w55,w0,w2,w13],[w9,w10,w15,w3],[w9,w0,w15,w13],[w185,w2,w13,w1],[w0,w15,w13,w103],[w0,w197,w2,w13],[w0,w2,w199,w13],[w15,w2,w201,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 1) (nx := s15_x_2) (decHints s15_P 6 [0x466044]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 19 = s15_d_3.length := rfl
def s15_d_4:=[[w19,w53,w0,w2,w1],[w19,w9,w0,w2,w1],[w19,w10,w0,w2],[w161,w0,w2,w13,w1],[w161,w0,w2,w1,w3],[w69,w0,w2,w13,w1],[w69,w0,w2,w1,w3],[w53,w0,w15,w1,w3],[w53,w0,w2,w13,w1],[w18,w0,w2,w1,w3],[w94,w0,w2,w1,w3],[w94,w15,w2,w1,w3],[w94,w2,w1,w3],[w168,w0,w2,w13,w1],[w8,w9,w0,w1,w3],[w24,w0,w2,w1,w3],[w95,w0,w2,w13,w1],[w281,w0,w2,w1,w3],[w37,w0,w2,w1,w3],[w26,w0,w2,w1,w3],[w62,w0,w2,w1,w3],[w112,w0,w2,w1,w3],[w55,w0,w2,w1,w3],[w97,w0,w2,w1,w3],[w49,w0,w2,w1,w3],[w36,w0,w2,w1,w3],[w9,w10,w2,w1,w3],[w9,w22,w2,w1,w3],[w9,w0,w15,w1,w3],[w9,w0,w2,w13,w1],[w303,w0,w2,w1,w3],[w304,w0,w2,w1,w3],[w99,w0,w2,w13,w1],[w99,w0,w2,w1,w3],[w10,w0,w15,w2,w3],[w22,w0,w7,w2,w1],[w22,w0,w2,w13,w1],[w0,w116,w2,w13,w1],[w0,w116,w2,w1,w3],[w0,w15,w2,w13],[w0,w15,w2,w13,w3],[w0,w197,w2,w1,w3],[w0,w7,w2,w13,w1],[w0,w2,w326,w1,w3],[w0,w2,w199,w1,w3],[w0,w2,w328,w1,w3],[w0,w2,w13,w1,w103],[w15,w2,w201,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 19) (nx := s15_x_3) (decHints s15_P 110 [0x15c4107600878765,0xb00b52a04b9015c0,0x1b093b555b20b4f,0x8b052cb22b01a3b0,0xb9b4cb09b8b0ab16,0x6b442b0028b28842,0xb9b45b40c47b21b,0xbb231144beb1100,0x1eb4db2fb51b03b,197]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 48 = s15_d_4.length := rfl
def s15_d_5:=[[w19,w0,w2,w1],[w53,w0,w2,w1,w3],[w8,w0,w2,w1,w3],[w95,w0,w2,w1,w3],[w9,w0,w2,w1,w3],[w10,w0,w2,w1,w3],[w22,w0,w2,w1,w3],[w0,w15,w2,w1,w3],[w0,w7,w2,w1,w3],[w0,w2,w13,w1],[w0,w2,w13,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 48) (nx := s15_x_4) (decHints s15_P 229 [0x35e0a076790107e1,0xe23ed113dd0030e2,0x8d22367b1d336b51,0x2e033dbcd1130300,0x1313bd003117d223,0xc5d001c0e2313b0e,0xc27c26c23226d112,0x331c0099cababdb8,0xe026c4d113c022d,0xc332c11a81e0ac2,0xe10d227c123d003c,0xb200f21c1cc1bc20,0x30e0ac6b8c28bcb2,0xdcec030e0fb114c0,0x4c0e1bc21b22c00,0x7b49c1fc31e13eb0,0xbfdad42e044b49d4,0xb23c012e0dc09bb,0xec35b34c411cc402,0x113e013b11fc0]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 11 = s15_d_5.length := rfl
def s15_d_6:=[[w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 11) (nx := s15_x_5) (decHints s15_P 26 [0xb2115b200bb2920b,0x101b2b4b117ba006,6]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 7 := lowSearch s15_B s15_l_6 (by decide +kernel)

def s16_T : Nat := 9404222468949967490
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,128]
def s16_QM : List Nat := [1,4,8,16,32,64]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 63 2 6 64 65 4095 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1,2,3]]
def s16_d_1:=[[w31,w9],[w53,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_1 : LevelN true s16_T 1 s16_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 0) rfl rfl (by decide +kernel)
def s16_x_1 := toC16 s16_d_1
theorem s16_n_1 : 2 = s16_d_1.length := rfl
def s16_d_2:=[[w31,w0,w2],[w53,w0,w1],[w9,w0,w1],[w10,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 2) (nx := s16_x_1) (decHints s16_P 4 [0x1010]) s16_cfg s16_l_1 s16_n_1 rfl (by decide +kernel)
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 4 = s16_d_2.length := rfl
def s16_d_3:=[[w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 4) (nx := s16_x_2) (decHints s16_P 4 [786]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 2948213892241303786
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12297829382473034410,4,[3,2,1],true) := mkSlice (w := 1) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s17_B s0_B s0_L (by decide +kernel)
def s17_Z : List SliceD := [(12297829382473034410,4,[3,2,1],true),(18374966859414961920,4,[0,1,2],false),(14757395258967641292,3,[0,2,3],false),(17361641481138401520,3,[0,1,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_3
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,5,6,7,11,13],[0,2,4,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,8,32,64,128,2048,8192]
def s17_QM : List Nat := [1,4,16,256,512,1024,4096,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 4 4 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,2,4,3]]
def s17_d_3:=[[w94,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 1 = s17_d_3.length := rfl
def s17_d_4:=[[w0,w15,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 1) (nx := s17_x_3) (decHints s17_P 3 [560]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 1 = s17_d_4.length := rfl
def s17_d_5:=[[w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 1) (nx := s17_x_4) (decHints s17_P 8 [0x5e124239e0]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 12442509728149187756
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,8,32,128]
def s18_QM : List Nat := [1,2,16,64]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 15 4 4 16 4369 65535 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_2:=[[w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 3 := lowSearch s18_B s18_l_2 (by decide +kernel)

def s19_T : Nat := 4390513680654941422
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s19_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (12297829382473034410,4,[3,2,1],true) := mkSlice (w := 1) s19_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s19_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (3689348814741910323,3,[2,0,3],false) := mkSlice (w := 0) s19_B s18_B s18_L (by decide +kernel)
def s19_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[3,2,1],true),(17361641481138401520,4,[0,1,3],false),(3689348814741910323,3,[2,0,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_3
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(0,[(0,1,2)]),(1,[]),(1,[(0,0,1)]),(3,[]),(1,[(2,0,2)]),(1,[(0,0,1),(2,0,2)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,5,6,7,10,11,12,13],[0,4,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,8,32,64,128,1024,2048,4096,8192]
def s19_QM : List Nat := [1,16,256,512,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 8 8 63 10 6 64 18300341342965825 1152921504606846975 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,1,2,3,4,8,9,5,10,6,7]]
def s19_d_3:=[[w95,w0,w2,w13],[w0,w2,w13,w223],[w0,w2,w331,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 3 [674]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 3 = s19_d_3.length := rfl
def s19_d_4:=[[w95,w0,w2,w1,w3],[w0,w2,w13,w3],[w0,w2,w1,w3,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 3) (nx := s19_x_3) (decHints s19_P 21 [0x1560e24224245903,0x186031]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 3 = s19_d_4.length := rfl
def s19_d_5:=[[w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 3) (nx := s19_x_4) (decHints s19_P 18 [0x7871e10e036e0300,0x1e1615]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 12163282290579646668
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,8,64,128,2048,8192,32768]
def s20_QM : List Nat := [1,2,16,32,256,512,1024,4096,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_3:=[[w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 1080317444951510782
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s21_B s0_B s0_L (by decide +kernel)
def s21_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s21_QM : List Nat := [1,256,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3:=[[w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 1071873066799206112
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s22_B s14_B s14_L (by decide +kernel)
def s22_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[5,6,7,9,10,11],[0,1,2,3,4,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [32,64,128,512,1024,2048]
def s22_QM : List Nat := [1,2,4,8,16,256,4096,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4:=[[w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [736]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 1072132594493094634
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (6148914691236517205,7,[1,2,3,4],false) := mkSlice (w := 0) s23_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s23_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s23_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s23_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s23_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SliceProp true s23_R s23_T (2459565876494606882,4,[4,3,2],true) := mkSlice (w := 1) s23_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_6 : SliceProp true s23_R s23_T (1085102592571150095,4,[3,0,1,4],false) := mkSlice (w := 0) s23_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_7 : SliceProp true s23_R s23_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_8 : SliceProp true s23_R s23_T (71777214294589695,4,[2,0,1,4],false) := mkSlice (w := 0) s23_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_9 : SliceProp true s23_R s23_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s23_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_10 : SliceProp true s23_R s23_T (9838263505978427528,4,[4,3,2],true) := mkSlice (w := 3) s23_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_11 : SliceProp true s23_R s23_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s23_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_12 : SliceProp true s23_R s23_T (14699973487531969536,4,[0,2,4],false) := mkSlice (w := 10) s23_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_13 : SliceProp true s23_R s23_T (6148820867675914240,4,[1,2,3],false) := mkSlice (w := 16) s23_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_14 : SliceProp true s23_R s23_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s23_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_15 : SliceProp true s23_R s23_T (5787213827046133840,3,[1,3,4],false) := mkSlice (w := 4) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_16 : SliceProp true s23_R s23_T (868082074056920076,3,[3,0,4],false) := mkSlice (w := 2) s23_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_17 : SliceProp true s23_R s23_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_18 : SliceProp true s23_R s23_T (3674993371882992384,3,[0,2,4],false) := mkSlice (w := 8) s23_B s0_B s0_L (by decide +kernel)
def s23_Z : List SliceD := [(6148914691236517205,7,[1,2,3,4],false),(3689348814741910323,6,[0,2,3,4],false),(14757395258967641292,6,[0,2,3,4],false),(18374966859414961920,5,[0,1,2,4],false),(18446462603027742720,5,[0,1,2,3],false),(2459565876494606882,4,[4,3,2],true),(1085102592571150095,4,[3,0,1,4],false),(17361641481138401520,4,[0,1,3,4],false),(71777214294589695,4,[2,0,1,4],false),(4919131752989213764,4,[2,3,4],false),(9838263505978427528,4,[4,3,2],true),(6124988953138320640,4,[1,2,4],false),(14699973487531969536,4,[0,2,4],false),(6148820867675914240,4,[1,2,3],false),(3689292520605548544,4,[0,2,3],false),(5787213827046133840,3,[1,3,4],false),(868082074056920076,3,[3,0,4],false),(3472328296227680304,3,[0,3,4],false),(3674993371882992384,3,[0,2,4],false)]
set_option maxHeartbeats 0 in
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_18
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(4,[]),(6,[]),(11,[]),(5,[]),(7,[]),(12,[]),(8,[]),(13,[]),(14,[]),(0,[]),(1,[]),(2,[]),(16,[]),(15,[]),(17,[]),(0,[(0,1,2)]),(5,[(0,0,1)]),(0,[(0,1,3)]),(1,[(0,1,2)]),(0,[(0,2,3),(3,1,3)]),(0,[(0,2,3)]),(0,[(3,1,3)]),(5,[(2,0,1)]),(10,[]),(0,[(3,1,2)]),(14,[(0,1,2)]),(14,[(3,1,2)]),(2,[(3,1,3)]),(0,[(3,1,2),(3,4,3)]),(2,[(0,2,3),(3,1,3)]),(18,[]),(1,[(0,1,3)]),(1,[(0,2,3)]),(2,[(0,2,3)]),(0,[(0,1,2),(3,4,3)]),(1,[(0,1,3),(3,4,2)]),(1,[(0,2,3),(0,1,2)]),(9,[]),(1,[(3,1,2)]),(11,[(2,0,1)]),(0,[(0,1,2),(2,0,4)]),(0,[(0,1,3),(3,4,2)]),(0,[(0,2,3),(0,1,2)]),(0,[(3,1,3),(3,4,2)]),(1,[(0,1,2),(3,4,3)]),(2,[(1,1,3)]),(5,[(2,0,2)]),(10,[(2,0,1)]),(11,[(2,1,2)]),(0,[(0,1,2),(0,4,3)]),(0,[(0,1,2),(1,0,4)]),(0,[(0,2,3),(2,1,4)]),(2,[(1,1,3),(0,2,3)]),(0,[(3,1,3),(0,2,3),(2,1,5)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[3,6,12,14,15,21,22,23,25,26,27],[2,4,10,19,20,24,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [8,64,4096,16384,32768,2097152,4194304,8388608,33554432,67108864,134217728]
def s23_QM : List Nat := [4,16,1024,524288,1048576,16777216,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 55 55 127 11 7 128 (ofL [72624976668147841,1032]) (ofL [1152921504606846975,131071]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,1,3,2,6,4,5,8,9,7,13,15,14,10,11,16],[17,12,18,19,20,21,22,57,58,80,23,56,60,55,59,71],[97,25,26,61,79,86,27,35,62,65,66,70,87,90,28,29],[30,63,64,72,75,77,81,82,88,92,94,96,99,104,24,31],[32,33,34,36,37,42,67,69,73,76,78,84,85,89,91,93],[95,100,101,102,103,105,106,38,39,40,41,43,44,45,68,74],[83,98,46,47,48,49,50,51,52,53,54,107,108,109,110,111],[112,113,114,115,116,117]]
def s23_d_4:=[[w21,w272,w0,w2,w3],[w21,w2,w1,w45,w28],[w166,w0,w2,w1,w28],[w0,w2,w1,w28,w220],[w0,w2,w1,w122,w104],[w2,w1,w45,w28,w38],[w1,w346,w45,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [91]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 7 = s23_d_4.length := rfl
def s23_d_5:=[[w19,w21,w0,w2,w1,w28],[w19,w0,w2,w1,w102,w4],[w19,w0,w2,w1,w28,w38],[w19,w0,w2,w1,w122,w4],[w92,w21,w0,w2,w28,w3],[w92,w21,w0,w2,w3],[w92,w21,w0,w2,w3,w4],[w61,w69,w0,w13,w1,w4],[w61,w93,w0,w2,w1,w4],[w61,w0,w2,w120,w1,w4],[w61,w2,w13,w1,w45,w4],[w61,w2,w1,w45,w4],[w257,w0,w2,w1,w28,w3],[w258,w13,w1,w45,w3,w4],[w69,w83,w0,w1,w3,w4],[w58,w138,w2,w1,w3,w4],[w93,w21,w0,w2,w1,w3],[w93,w0,w2,w1,w3,w38],[w264,w0,w2,w1,w3,w4],[w21,w270,w0,w2,w1,w3],[w21,w0,w2,w13,w1,w28],[w21,w0,w2,w204,w3,w4],[w21,w0,w2,w120,w1,w28],[w21,w0,w2,w1,w28,w221],[w21,w0,w2,w1,w218,w3],[w21,w0,w2,w1,w3,w104],[w21,w0,w2,w28,w3,w105],[w21,w2,w1,w45,w3,w4],[w21,w2,w1,w350,w3,w4],[w164,w0,w2,w1,w3],[w271,w0,w2,w1,w4],[w83,w0,w2,w1,w3,w4],[w83,w0,w1,w103,w3,w4],[w83,w2,w1,w45,w3,w4],[w166,w0,w2,w1,w3,w4],[w0,w2,w13,w1,w102,w4],[w0,w2,w13,w1,w344,w4],[w0,w2,w13,w1,w28,w38],[w0,w2,w13,w1,w224,w4],[w0,w2,w13,w105,w4],[w0,w2,w32,w213,w3,w4],[w0,w2,w32,w3,w105,w4],[w0,w2,w1,w102,w3,w4],[w0,w2,w1,w28,w358,w4],[w0,w2,w1,w3,w104,w38],[w0,w2,w1,w3,w220,w4],[w0,w2,w1,w3,w359,w4],[w0,w1,w103,w3,w4,w149],[w138,w2,w1,w3,w82,w4],[w2,w1,w45,w28,w4],[w2,w1,w45,w3,w4,w149],[w2,w1,w45,w3,w4,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 7) (nx := s23_x_4) (decHints s23_P 126 [0x832c33c140fdb0cb,0x2fb92f4fb4f2f0ea,0xe1f8c03efb924b25,0x5d082f5d0cdb80f3,0xe240b3677550c0e3,0x45929436446330,0xb66cb90fe2f1c0cb,0xe60b991b1b991b1,0x3c440f004690b0b,0x551e5b3a54990db1,0x9220e5b90c1c5b5b,0x291c3a529]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 52 = s23_d_5.length := rfl
def s23_d_6:=[[w6,w58,w0,w2,w1,w3,w4],[w6,w21,w0,w2,w1,w3],[w6,w0,w2,w1,w3,w82,w4],[w130,w21,w0,w2,w1,w3],[w19,w58,w0,w2,w1,w4],[w19,w21,w0,w2,w1,w3,w4],[w19,w0,w2,w1,w28,w4],[w19,w0,w2,w1,w3,w4,w38],[w92,w0,w2,w1,w28,w3,w4],[w92,w0,w2,w1,w3,w4],[w61,w21,w0,w2,w1,w3,w4],[w61,w0,w2,w13,w1,w4],[w61,w0,w2,w32,w1,w3,w4],[w256,w0,w2,w1,w4],[w69,w0,w13,w1,w3,w4],[w263,w0,w2,w1,w3,w4],[w58,w0,w2,w13,w1,w4],[w58,w0,w2,w32,w1,w3,w4],[w58,w0,w2,w1,w102,w3,w4],[w58,w0,w2,w1,w3,w4,w147],[w93,w0,w2,w32,w1,w3,w4],[w93,w0,w2,w1,w3,w4],[w21,w0,w2,w13,w1,w3,w4],[w21,w0,w2,w120,w1,w3,w4],[w21,w0,w2,w32,w1,w3],[w21,w0,w2,w32,w1,w3,w4],[w21,w0,w2,w1,w28,w3],[w21,w0,w2,w1,w28,w3,w4],[w21,w0,w2,w1,w3,w221,w4],[w267,w0,w2,w1,w3,w4],[w83,w0,w2,w13,w1,w3,w4],[w83,w0,w2,w1,w3,w4],[w0,w2,w330,w1,w3,w4],[w0,w2,w13,w1,w28,w4],[w0,w2,w13,w1,w3,w4,w149],[w0,w2,w13,w1,w3,w4,w38],[w0,w2,w13,w1,w82,w4],[w0,w2,w204,w1,w3,w4],[w0,w2,w120,w1,w3,w4],[w0,w2,w32,w1,w28,w3,w4],[w0,w2,w32,w1,w3,w66,w4],[w0,w2,w32,w1,w3,w82,w4],[w0,w2,w32,w1,w3,w38],[w0,w2,w334,w1,w3,w4],[w0,w2,w339,w1,w3,w4],[w0,w2,w1,w342,w3,w4],[w0,w2,w1,w102,w3,w4],[w0,w2,w1,w213,w3,w4],[w0,w2,w1,w28,w3,w105,w4],[w0,w2,w1,w28,w3,w38],[w0,w2,w1,w218,w3,w4],[w0,w2,w1,w122,w3,w4],[w0,w2,w1,w122,w4],[w0,w2,w1,w3,w104],[w0,w2,w1,w3,w104,w4],[w0,w2,w1,w3,w224,w4],[w0,w2,w1,w3,w105,w4],[w0,w2,w1,w3,w364],[w0,w13,w1,w103,w3,w4],[w138,w2,w1,w3,w4],[w315,w2,w1,w3,w4],[w2,w13,w1,w45,w3,w4],[w2,w1,w45,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 52) (nx := s23_x_5) (decHints s23_P 1309 [0x70e101f61320dd0f,0x67711869c131811b,0x63a871f291f36633,0xb80e11b70e142f1,0x3e7001188229b131,0x4622003011f601e8,0xf36446330e20c600,0x9004022c306eb121,0x63e43e20011062f0,0xf61f10f1002ccb6,0x993010160dbcb644,0x100133534323533c,0x3a2f3d2fa0031130,0xac01c8c0e3930ea,0x4020117d09be0f66,0x2fcec0e2900631f0,0x5c011002e4dc0e42,0xe200fe06d0351f30,0xa5e1414466441e17,0xe1f5353a9a34348b,0x38390e3f1f93f1f3,0x452552dc93343c0f,0x60b1e1b5c690e656,0x2d62e0a622660b0b,0x1671f00aa62e31ba,0x5524c3305c10e62d,0x5c00633100154452,0xc9bcbca0f9a0fa0f,0x6d94c8d3380f80fb,0x9d1383d7cd0661f,0x186ad1383d752f66,0x1638336731ba1101,0xeb1188221e14c31,0x71e9bad0e0f0f30e,0x3bd35d5d1e89b9b7,0x903006112c9d1c3c,0xe21ebf0f906118c6,0x641e21e13e056451,0xdccdd06100110014,0x54452552933c0f1,0xc7c1ecc339006011,0x3b2fa993322f22f7,0x3353543433232535,0xf02f33ac390e30ea,0xf941e29920f95b02,0xf90f0b97c7c4970,0xfd96911960e19009,0x881f7a1f009ded69,0xb872f7b1f099ac13,0x32209ed3621f1348,0x440e0460e302323,0x22041f360311f030,0x4335432332325323,0xe0f300ac1133e00e,0xb95292595212f12f,0x97c7c459549450e1,0x6ac0036601100e0b,0x300f9b9060037d96,0x367377d0fa890311,0x38d31e150f183683,0x3253770e136301f1,0x30e11e8335437737,0x30e193130e011900,0x3543023232232211,0xe1001e13e0140443,0x6568175252767700,0x1600911690e1845,0xbc4d4d52524d4d10,0x2d01010b0b4545bc,0x45e299669003660c,0x51f1e06000e45656,0x6948006115c3e066,0x4e8125e701013bd9,0xe19bcbed331160f1,0x525277010011b0f0,0x303189845458897,0x277110110119c133,0x9454588179779525,0x116db69606018988,0x7797664e71e10110,0x98898866881e1719,0x3e25e16db691e181,0x31e431e21e03223,0x310f31e04544541e,0x2e4545447e21e0eb,0xe27e0eb310f31313,0x161041f0e4545445,0xb525260e1b5e00e6,0xb4645656560b1b1,0x161600f1e6fd960b,0x32233e201106010,0xe04031e431e11e02,0x101e11e02e151511,0xf3c1f30f330f31e0,0x43540e349c2f43c1,0x1e43343431d381f3,0x1e13e531e531e549,0x391f31e11e531e53,0xe12155229e57e10d,0x2291e15155225e51,0xa3353530f3a35e19,0x393220e30ea932fa,0xec94b93323dd3a1f,0x3535e5225e531e53,0x2255cd3b1f393232,0xfc29220f93e5]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_x_6 := toC16 s23_d_6
theorem s23_n_6 : 63 = s23_d_6.length := rfl
def s23_d_7:=[[w6,w0,w2,w1,w3,w4],[w130,w0,w2,w1,w3,w4],[w19,w0,w2,w1,w3,w4],[w61,w0,w2,w1,w3,w4],[w58,w0,w2,w1,w3,w4],[w21,w0,w2,w1,w3,w4],[w0,w2,w13,w1,w3,w4],[w0,w2,w32,w1,w3,w4],[w0,w2,w1,w28,w3,w4],[w0,w2,w1,w3,w82,w4],[w0,w2,w1,w3,w4,w38],[w0,w2,w1,w3,w4,w382]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 63) (nx := s23_x_6) (decHints s23_P 794 [0xe12b21e173f51e1,0x10100e17b1150e14,0xe731e733e70e1a1f,0xe1811e831e831e11,0x56e10c2e12c3cb31,0x16b41e12b21e183f,0x2f0e161f0e13b51e,0x727727420e0ab116,0x4881e12127007272,0x91e181480084488,0xe011e011db2e190,0xb0050e040e020e02,0x3f23f1e053f14e04,0x1e21e02032233e21,0x2e03e41e04031e43,0x24e08c01c3dc303c,0xf0e050e040e020e0,0x7e2ab2e0ed0e081,0xe42e03e4211222e,0xc11b0f1e0fc04411,0x56225651b2213e0e,0x64b4c90e050b4644,0x4271fd0f16142f0d,0x20021b2626c0b26c,0xd1f66d1f0b6c26c2,0x940b0b40b0b40044,0x962c68d03c0e04c,0x40b56275651b2609,0x6052f0d60e15846,0xbbb77b9ceb41ff0f,0xb7bb1b6bb67bb87b,0x668871b111b7bb7b,0xb110b83d83d80b8,0xc0e19ceb61c6ad8,0x24b42ecdb11bdcd1,0x2a3f93f54b234b4b,0x4b2324b3532b4b2,0x3f44534b24b224b0,0x48b3433bc0f5a6b6,0x8b8b48b008b438ba,0xd36c4c90e048b8b4,0x31f0ac11f13121f1,0xdd9ad32d34c90e0,0x7b237b877ba7fc09,0xb77b377b7b353275,0x43584a5371177b77,0x1150f8a8a8388a83,0x3051f1d30e1850f,0x300f3bb9cebe0f9d,0x11fd9ceb0e15c18d,0xb2ab2ab82ab42b0f,0x20ab0259225ab22a,0x59488488721122ab,0x70f4070f00e45844,0x91f1d9460f1160f8,0xc00dd90d97d6d43f,0xe1bdcd120f1fd98,0x22e07e2000e12e0,0x52e04466442e22e,0x31f03e46b042e03b,0x5e06cb600f06c3e0,0xe7665e70010e033f,0x8668852e122e1713,0x142e13b152e1813e,0xbb3e15c16dc62d6b,0x103f1b1f2e120f11,0x7e20e132f100e10,0x3e422e0201e11e02,0x42e0501e1411e040,0x1f2e010f01e11e0,0x15e0100]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_x_7 := toC16 s23_d_7
theorem s23_n_7 : 12 = s23_d_7.length := rfl
def s23_d_8:=[[w0,w2,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_8 : LevelN true s23_T 8 s23_d_8 := levelStep_fast (nl := 12) (nx := s23_x_7) (decHints s23_P 30 [0x3b3b6b3b3b00fe2b,0x6b3b3b6b3b6b3b6b,0xdc3ccb7d8c6b3b3b,0xdb0cfc6d1c2cec]) s23_cfg s23_l_7 s23_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 9 := lowSearch s23_B s23_l_8 (by decide +kernel)

def s24_T : Nat := 16910711687805332142
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s24_B s16_B s16_L (by decide +kernel)
def s24_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,2,3,5,7,9,11,13,14,15],[0,4,6,8,10,12])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,4,8,32,128,512,2048,8192,16384,32768]
def s24_QM : List Nat := [1,16,64,256,1024,4096]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4:=[[w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [0x7e0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 11259170869739560
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s25_B s5_B s5_L (by decide +kernel)
def s25_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[3,5],[0,1,2,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [8,32]
def s25_QM : List Nat := [1,2,4,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 16383 2 14 16384 16385 268435455 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4:=[[w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [0xae0]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 44985487468778
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (281470681808895,6,[0,1,2,3],false) := mkSlice (w := 0) s26_B s17_B s17_L (by decide +kernel)
def s26_Z : List SliceD := [(281470681808895,6,[0,1,2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,3,5,6,7,11,13],[0,2,4,8,9,10,12,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,8,32,64,128,2048,8192]
def s26_QM : List Nat := [1,4,16,256,512,1024,4096,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 33554431 7 25 33554432 (ofL [1125899940397057,1099511660544,1073741856]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_6:=[[w0,w2,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [0x1efe0]) s26_cfg (LevelN_nil true s26_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 48414434739880108
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [4,8,32,128]
def s27_QM : List Nat := [1,2,16,64,256,512,1024,2048,4096,8192,16384,32768]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 4095 4 12 4096 68736258049 281474976710655 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := []
def s27_d_3:=[[w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 66992899898606
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (281470681808895,6,[0,1,2,3],false) := mkSlice (w := 0) s28_B s19_B s19_L (by decide +kernel)
def s28_Z : List SliceD := [(281470681808895,6,[0,1,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,2,3,5,6,7,10,11,12,13],[0,4,8,9,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,4,8,32,64,128,1024,2048,4096,8192]
def s28_QM : List Nat := [1,16,256,512,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_6:=[[w0,w2,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [0x24fe0]) s28_cfg (LevelN_nil true s28_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def s29_T : Nat := 166072770328658510
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (71777214294589695,3,[1,0,2],false) := mkSlice (w := 0) s29_B s0_B s0_L (by decide +kernel)
def s29_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false),(71777214294589695,3,[1,0,2],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,4,8,64,512]
def s29_QM : List Nat := [1,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0,1,2,3]]
def s29_d_3:=[[w30,w0,w2,w1],[w31,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 2 = s29_d_3.length := rfl
def s29_d_4:=[[w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 2) (nx := s29_x_3) (decHints s29_P 4 [0x2130]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 2358074485006504
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,3,11),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (281470681808895,7,[2,0,1,3],false) := mkSlice (w := 0) s30_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s30_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s30_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s30_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s30_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (17294086455919964160,4,[0,1,4],false) := mkSlice (w := 12) s30_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (225176545447116,4,[2,0,3],false) := mkSlice (w := 2) s30_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_7 : SliceProp true s30_R s30_T (264913582878960,4,[0,1,3],false) := mkSlice (w := 4) s30_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_8 : SliceProp true s30_R s30_T (280375465148160,4,[2,1,0],false) := mkSlice (w := 8) s30_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_9 : SliceProp true s30_R s30_T (47851476196393130,3,[1,2,4],false) := mkSlice (w := 1) s30_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_10 : SliceProp true s30_R s30_T (187647121205930,3,[2,1,3],false) := mkSlice (w := 1) s30_B s0_B s0_L (by decide +kernel)
def s30_Z : List SliceD := [(281470681808895,7,[2,0,1,3],false),(14757395258967641292,6,[0,2,3,4],false),(12297829382473034410,5,[1,2,3,4],false),(71777214294589695,4,[0,1,2,4],false),(13889313184910721216,4,[0,3,4],false),(17294086455919964160,4,[0,1,4],false),(225176545447116,4,[2,0,3],false),(264913582878960,4,[0,1,3],false),(280375465148160,4,[2,1,0],false),(47851476196393130,3,[1,2,4],false),(187647121205930,3,[2,1,3],false)]
set_option maxHeartbeats 0 in
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_10
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(5,[]),(2,[]),(1,[]),(3,[]),(7,[]),(9,[]),(8,[]),(0,[]),(6,[]),(7,[(0,1,2)]),(2,[(2,1,3)]),(1,[(0,0,2)]),(2,[(2,0,2)]),(0,[(0,0,1)]),(1,[(3,0,2)]),(0,[(0,2,3)]),(0,[(0,1,3)]),(0,[(0,2,3),(0,1,2)]),(5,[(2,1,2)]),(0,[(0,1,2)]),(7,[(2,1,2)]),(0,[(0,2,3),(2,1,4)]),(1,[(2,0,2)]),(0,[(3,1,3)]),(1,[(1,0,2)]),(0,[(0,2,3),(3,4,0)]),(0,[(0,0,2)]),(0,[(2,0,1)]),(0,[(3,1,2)]),(5,[(2,0,2)]),(0,[(0,0,2),(0,1,2)]),(0,[(0,1,3),(3,4,2)]),(1,[(0,0,2),(3,4,1)]),(10,[]),(0,[(0,0,3)]),(0,[(2,2,3)]),(4,[(2,0,2)]),(5,[(1,1,2)]),(0,[(0,0,1),(0,1,2)]),(0,[(0,1,2),(0,4,3)]),(0,[(0,1,2),(3,4,0)]),(0,[(0,1,3),(3,4,0)]),(0,[(2,2,3),(0,0,1)]),(0,[(3,1,3),(3,4,0)]),(4,[(1,0,2)]),(0,[(0,0,2),(0,0,1)]),(0,[(0,1,0),(3,4,2)]),(0,[(0,1,2),(0,4,0)]),(0,[(0,2,3),(0,0,1)]),(0,[(0,2,3),(0,1,3)]),(0,[(2,2,3),(0,0,2)]),(0,[(3,1,2),(0,0,1)]),(0,[(3,1,2),(3,4,0)]),(0,[(3,1,2),(3,4,3)]),(0,[(3,1,3),(3,4,2)]),(1,[(2,0,2),(3,0,2)]),(0,[(0,2,3),(0,0,1),(0,1,2)]),(5,[(1,0,2)]),(0,[(0,1,0),(0,4,3)]),(0,[(0,1,0),(3,4,3)]),(0,[(0,1,2),(3,4,3)]),(0,[(0,2,3),(0,1,4)]),(0,[(0,2,3),(1,1,4)]),(0,[(2,0,1),(0,1,2)]),(0,[(2,2,3),(2,0,1)]),(0,[(3,1,0),(3,4,2)]),(0,[(3,1,0),(3,4,3)]),(1,[(0,0,2),(1,4,3)]),(1,[(1,0,2),(0,4,1)]),(0,[(0,0,2),(0,0,1),(0,1,2)]),(0,[(0,1,2),(0,2,3),(2,1,5)]),(0,[(0,1,2),(0,4,3),(3,5,0)]),(0,[(2,2,3),(0,0,2),(0,0,1)]),(6,[(0,0,2)]),(0,[(0,0,3),(0,0,1)]),(0,[(0,0,3),(0,1,3)]),(0,[(0,2,0),(0,4,3)]),(0,[(0,2,3),(2,0,1)]),(0,[(0,2,3),(3,1,3)]),(0,[(0,2,3),(3,1,4)]),(1,[(1,0,2),(2,4,3)]),(0,[(0,1,2),(0,2,3),(1,1,5)]),(0,[(0,1,3),(3,4,2),(0,2,3)]),(0,[(0,2,3),(0,1,4),(3,5,0)]),(0,[(0,2,3),(1,1,4),(0,5,0)]),(0,[(0,2,3),(2,0,1),(0,1,2)]),(0,[(0,2,3),(2,1,4),(3,1,4)]),(0,[(3,1,3),(0,2,3),(2,1,5)]),(0,[(0,1,2),(0,2,3),(1,1,5),(0,6,0)]),(0,[(0,2,3),(0,4,0)]),(0,[(0,1,0),(3,4,2),(0,2,3)]),(0,[(0,1,2),(3,4,0),(0,2,3)]),(0,[(3,1,3),(3,4,2),(0,2,3)]),(0,[(3,1,3),(3,4,2),(3,5,0)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[3,5,7,13,14,19],[1,4,6,9,10,12,15,18,23,25,27,29,30])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [8,32,128,8192,16384,524288]
def s30_QM : List Nat := [2,16,64,512,1024,4096,32768,262144,8388608,33554432,134217728,536870912,1073741824]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 95 95 8191 6 13 8192 (ofL [4504149450301441,32]) (ofL [1152921504606846975,262143]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0,1,5,2,6,4,7,10,3,9,11,12,13,8,14,21],[15,16,18,125,127,17,97,108,111,19,20,95,107,124,130,96],[98,101,104,105,109,110,112,119,122,128,129,135,140,22,99,106],[126,131,132,154,163,201,252,253,100,113,114,117,118,123,133,134],[136,138,139,144,166,178,102,115,116,121,137,142,143,149,160,165],[169,179,189,190,194,230,23,26,41,103,120,141,148,150,156,157],[159,164,167,168,170,172,173,176,177,183,195,198,202,203,233,246],[260,24,25,27,28,29,31,32,33,145,146,147,151,152,153,158],[161,171,180,181,182,188,191,193,204,218,224,240,264,30,34,35],[36,39,40,42,43,44,155,162,175,187,192,196,197,199,200,209],[210,217,226,232,234,238,239,242,243,259,261,262,295,296,38,46],[47,48,49,50,51,52,53,54,55,56,57,174,184,185,186,205],[206,207,208,211,212,213,214,219,220,221,222,225,227,231,235,236],[245,248,257,263,265,272,58,59,60,61,62,63,64,65,66,67],[68,69,70,71,72,73,215,216,223,228,237,241,244,247,251,254],[255,256,258,267,268,270,271,292,75,76,77,78,79,80,81,82],[83,84,85,86,87,88,89,229,249,250,266]]
def s30_d_2:=[[w68,w56,w3],[w6,w18,w84],[w6,w179,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_2 : LevelN true s30_T 2 s30_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 1) rfl rfl (by decide +kernel)
def s30_x_2 := toC16 s30_d_2
theorem s30_n_2 : 3 = s30_d_2.length := rfl
def s30_d_3:=[[w75,w20,w0,w7],[w75,w85,w0,w7],[w75,w0,w16,w3],[w68,w20,w0,w7],[w68,w162,w0,w7],[w68,w9,w7,w50],[w68,w9,w7,w1],[w68,w0,w16,w3],[w91,w20,w0,w7],[w91,w9,w7,w1],[w91,w9,w1,w3],[w153,w56,w1,w3],[w6,w20,w18,w70],[w6,w78,w9,w7],[w6,w59,w111,w3],[w6,w59,w54,w3],[w6,w59,w0,w7],[w6,w18,w24,w9],[w6,w18,w26,w7],[w6,w18,w26,w3],[w6,w18,w80,w2],[w6,w18,w72,w7],[w6,w18,w0,w16],[w6,w18,w87,w2],[w6,w24,w37,w0],[w6,w173,w0,w16],[w6,w37,w0,w16],[w6,w84,w0,w7],[w6,w26,w7,w44],[w6,w36,w0,w16],[w6,w56,w0,w7],[w6,w56,w119,w3],[w6,w9,w7,w50],[w6,w9,w7,w65],[w6,w9,w65,w3],[w6,w85,w0,w7],[w6,w72,w7,w44],[w6,w0,w88,w16],[w6,w0,w7,w200],[w6,w0,w7,w202],[w6,w0,w16,w143],[w6,w0,w16,w144],[w6,w0,w16,w145],[w20,w18,w87,w4],[w20,w0,w7,w148],[w18,w84,w1,w4],[w18,w195,w1,w4],[w179,w1,w3,w4],[w56,w50,w3,w4],[w9,w7,w206,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 3) (nx := s30_x_2) (decHints s30_P 15 [0xc770e4cbb4c0c0c,0xcbb4c1e7bb]) s30_cfg s30_l_2 s30_n_2 rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
theorem s30_n_3 : 50 = s30_d_3.length := rfl
def s30_d_4:=[[w126,w6,w0,w16,w3],[w240,w0,w1,w3,w106],[w52,w6,w30,w0,w15],[w52,w6,w9,w15,w3],[w52,w6,w9,w7,w1],[w52,w6,w86,w2,w3],[w52,w6,w0,w16,w3],[w75,w48,w0,w7,w2],[w75,w48,w0,w2,w3],[w75,w0,w7,w2,w1],[w75,w0,w2,w1,w3],[w35,w41,w30,w0,w1],[w35,w41,w9,w1,w3],[w35,w6,w30,w0,w15],[w35,w6,w9,w15,w3],[w35,w6,w9,w7,w1],[w35,w6,w86,w2,w3],[w35,w6,w0,w16,w3],[w127,w6,w0,w16,w3],[w41,w6,w30,w10,w0],[w41,w6,w26,w0,w3],[w41,w6,w9,w10,w3],[w41,w6,w0,w16,w3],[w68,w0,w7,w2,w50],[w68,w0,w7,w2,w1],[w91,w0,w7,w2,w1],[w91,w0,w2,w1,w3],[w128,w20,w0,w7,w1],[w128,w9,w7,w1],[w153,w0,w16,w1,w3],[w6,w19,w18,w0,w2],[w6,w19,w37,w0,w2],[w6,w19,w36,w0,w2],[w6,w19,w9,w0,w7],[w6,w19,w0,w88,w2],[w6,w19,w0,w2,w143],[w6,w19,w0,w2,w144],[w6,w19,w0,w2,w145],[w6,w254,w0,w2,w3],[w6,w255,w0,w2,w3],[w6,w20,w18,w0,w7],[w6,w20,w70,w0,w7],[w6,w20,w36,w0,w7],[w6,w20,w0,w7,w44],[w6,w78,w0,w7,w2],[w6,w78,w0,w2,w3],[w6,w59,w0,w16,w3],[w6,w59,w0,w2,w3],[w6,w18,w24,w0,w2],[w6,w18,w70,w2,w1],[w6,w18,w63,w2,w1],[w6,w18,w9,w7,w1],[w6,w18,w10,w7,w2],[w6,w18,w10,w2,w3],[w6,w24,w36,w0,w2],[w6,w24,w9,w0,w7],[w6,w24,w9,w0,w3],[w6,w24,w22,w0,w2],[w6,w24,w0,w7,w16],[w6,w171,w0,w2,w3],[w6,w172,w0,w2,w3],[w6,w111,w0,w16,w3],[w6,w54,w0,w16,w3],[w6,w174,w0,w2,w3],[w6,w37,w0,w15,w3],[w6,w37,w0,w7,w1],[w6,w175,w0,w2,w3],[w6,w84,w0,w2,w3],[w6,w26,w49,w0,w3],[w6,w26,w9,w10,w3],[w6,w26,w9,w0,w3],[w6,w26,w10,w0,w7],[w6,w26,w0,w7],[w6,w26,w0,w7,w3],[w6,w62,w0,w7,w2],[w6,w48,w0,w7,w2],[w6,w48,w0,w2,w3],[w6,w49,w9,w0,w7],[w6,w180,w0,w2,w3],[w6,w181,w0,w2,w3],[w6,w56,w0,w16,w3],[w6,w56,w0,w2,w3],[w6,w9,w10,w0,w7],[w6,w9,w10,w7],[w6,w9,w10,w7,w3],[w6,w9,w0,w16,w3],[w6,w9,w7,w44,w1],[w6,w79,w0,w15,w3],[w6,w79,w0,w7,w1],[w6,w98,w0,w7,w2],[w6,w98,w0,w2,w3],[w6,w85,w0,w2,w3],[w6,w10,w188,w2,w3],[w6,w10,w189,w2,w3],[w6,w10,w7,w2,w44],[w6,w80,w0,w7,w2],[w6,w72,w0,w7],[w6,w22,w0,w191,w2],[w6,w22,w0,w16],[w6,w22,w0,w16,w2],[w6,w86,w0,w7,w2],[w6,w0,w87,w7,w2],[w6,w0,w324,w2,w3],[w6,w0,w15,w139,w3],[w6,w0,w15,w140,w3],[w6,w0,w15,w141,w3],[w6,w0,w7,w16],[w6,w0,w7,w139,w1],[w6,w0,w7,w140,w1],[w6,w0,w7,w141,w1],[w6,w0,w7,w2,w50],[w6,w0,w7,w2,w65],[w6,w0,w7,w2,w207],[w6,w0,w7,w2,w211],[w6,w0,w16,w119,w3],[w6,w0,w2,w65,w3],[w6,w0,w2,w207,w3],[w6,w0,w2,w335,w3],[w6,w0,w2,w336,w3],[w6,w0,w2,w337,w3],[w6,w0,w2,w338,w3],[w6,w0,w2,w211,w3],[w20,w78,w0,w7,w4],[w20,w18,w24,w0,w4],[w20,w18,w70,w1,w4],[w20,w18,w10,w7,w4],[w20,w24,w36,w0,w4],[w20,w48,w0,w7,w4],[w20,w98,w0,w7,w4],[w20,w10,w7,w44,w4],[w20,w0,w87,w7,w4],[w20,w0,w7,w50,w4],[w20,w0,w7,w65,w4],[w20,w0,w7,w1,w106],[w162,w0,w7,w50,w4],[w78,w9,w7,w1,w4],[w59,w111,w1,w3,w4],[w59,w54,w1,w3,w4],[w59,w0,w7,w1,w4],[w18,w24,w9,w1,w4],[w18,w26,w7,w1,w4],[w18,w26,w1,w3,w4],[w18,w9,w101,w1,w4],[w18,w80,w2,w1,w4],[w18,w72,w7,w1,w4],[w18,w0,w16,w1,w4],[w18,w87,w2,w1,w4],[w24,w280,w0,w7,w4],[w24,w37,w0,w1,w4],[w173,w0,w16,w1,w4],[w37,w0,w16,w1,w4],[w84,w0,w7,w1,w4],[w26,w7,w44,w1,w4],[w55,w9,w10,w7,w4],[w48,w85,w0,w7,w4],[w48,w0,w16,w3,w4],[w301,w0,w2,w1,w4],[w36,w0,w16,w1,w4],[w56,w0,w7,w1,w4],[w56,w119,w1,w3,w4],[w9,w7,w50,w1,w4],[w9,w7,w50,w4],[w9,w7,w65,w1,w4],[w9,w65,w1,w3,w4],[w182,w0,w7,w1,w4],[w85,w0,w7,w1,w4],[w10,w0,w192,w7,w4],[w72,w7,w44,w1,w4],[w0,w195,w7,w1,w4],[w0,w88,w16,w1,w4],[w0,w7,w2,w206,w1],[w0,w7,w2,w209,w1],[w0,w7,w2,w1,w148],[w0,w7,w200,w1,w4],[w0,w7,w202,w1,w4],[w0,w16,w50,w3,w4],[w0,w16,w1,w3,w232],[w0,w2,w209,w1,w3],[w0,w2,w1,w3,w232],[w0,w2,w1,w3,w148],[w0,w2,w1,w3,w374]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 50) (nx := s30_x_3) (decHints s30_P 295 [0xb9f7f0f17f7f7701,0x78cf004b224b0c4c,0x224b70d25f50f117,0x1f7c5c6c3ddd0d11,0xb0f1b480f6c5c8ce,0xd7d8b2c2e0f00f4d,0xd0fdb0f0f250f270,0x3c0c71c0dc1c00f,0x11cb130f06d75c2c,0xbc00f1dbac1db9c0,0xded1bccbc0f1c10f,0xc11bc1cb8bcc2c7f,0xac7d119c7d0e0c,0xed20f1100990dccc,0x2cbb7003c3cfd11,0xec11007708b28b5d,0xb009b6c12cfc11cb,0x799c0fdc120f73c8,0x177d0f6ddb40f007,0x10f8be0f2cf1f2c1,0xdb8b00f2c99770dc,0x637f6eb1ec19b2e0,0xf1eb6fc105d7b0f1,0x70f0c01c60f1d137,0xcb03d0ce1f5c60f0,0xedbc02fdbac9c01f,0xf1d00fd0fc0f1dfd,0xde0ff1fcc0010f60,0xf8b2c0bb4c20fdc1,0x9bbcf6c5d4d11f01,0x8c3ec7c4ddbcf1b4,0xf7d002f06d003cfc,0xf11f40f30f70f80,0xbbb]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_n_4 : 181 = s30_d_4.length := by decide +kernel
def s30_d_5:=[[w126,w6,w0,w7,w2,w1],[w126,w6,w0,w2,w1,w3],[w52,w6,w30,w0,w2,w1],[w52,w6,w19,w0,w2,w3],[w52,w6,w9,w2,w1,w3],[w52,w6,w0,w15,w2,w3],[w52,w6,w0,w7,w2,w1],[w241,w6,w0,w2,w1,w3],[w242,w6,w0,w2,w1,w3],[w243,w6,w0,w2,w1,w3],[w244,w6,w0,w2,w1,w3],[w35,w41,w0,w2,w1,w3],[w35,w76,w0,w2,w1,w3],[w35,w6,w30,w0,w2,w1],[w35,w6,w19,w0,w2,w3],[w35,w6,w54,w2,w1,w3],[w35,w6,w9,w2,w1,w3],[w35,w6,w0,w15,w2,w3],[w35,w6,w0,w7,w2,w1],[w35,w6,w0,w2,w208,w3],[w245,w6,w0,w2,w1,w3],[w247,w6,w0,w2,w1,w3],[w127,w6,w0,w7,w2,w1],[w127,w6,w0,w2,w1,w3],[w41,w76,w0,w2,w1,w3],[w41,w6,w30,w0,w1],[w41,w6,w19,w0,w2,w3],[w41,w6,w9,w0,w1,w3],[w41,w6,w10,w0,w2,w3],[w128,w0,w7,w2,w1],[w76,w6,w10,w0,w2,w3],[w76,w6,w22,w0,w2,w1],[w76,w6,w0,w15,w2,w3],[w76,w6,w0,w7,w2,w1],[w6,w30,w10,w0,w2],[w6,w30,w0,w15],[w6,w19,w54,w0,w2,w3],[w6,w19,w9,w0,w2,w3],[w6,w19,w22,w0,w2],[w6,w19,w0,w7,w2],[w6,w20,w0,w7],[w6,w18,w0,w7,w2,w1],[w6,w18,w0,w2,w1,w3],[w6,w24,w0,w7,w2],[w6,w24,w0,w7,w2,w3],[w6,w24,w0,w2,w3],[w6,w70,w0,w7,w2,w1],[w6,w54,w10,w2,w3],[w6,w37,w0,w2,w1,w3],[w6,w26,w10,w0,w2,w3],[w6,w26,w0,w2,w3],[w6,w62,w22,w0,w2,w3],[w6,w62,w0,w2,w3],[w6,w63,w0,w15,w2,w3],[w6,w63,w0,w7,w2,w1],[w6,w112,w10,w0,w2,w3],[w6,w97,w0,w2,w1,w3],[w6,w49,w9,w0,w2,w3],[w6,w49,w10,w0,w2,w3],[w6,w49,w0,w2,w3],[w6,w36,w0,w7,w2,w1],[w6,w36,w0,w2,w1,w3],[w6,w9,w10,w0,w2,w3],[w6,w9,w10,w2,w3],[w6,w9,w0,w15,w3],[w6,w9,w0,w7,w1],[w6,w9,w0,w7,w1,w3],[w6,w79,w0,w2,w1,w3],[w6,w99,w10,w0,w2,w3],[w6,w10,w22,w0,w2,w3],[w6,w10,w0,w7,w2],[w6,w10,w0,w7,w2,w3],[w6,w80,w0,w2,w3],[w6,w72,w0,w2,w3],[w6,w22,w0,w15,w2,w3],[w6,w22,w0,w7,w2,w1],[w6,w86,w0,w2,w3],[w6,w186,w0,w2,w3],[w6,w188,w0,w2,w1,w3],[w6,w189,w0,w2,w1,w3],[w6,w0,w194,w2,w3],[w6,w0,w88,w2,w1,w3],[w6,w0,w7,w2,w44,w1],[w6,w0,w16,w2,w3],[w6,w0,w16,w3],[w6,w0,w139,w2,w1,w3],[w6,w0,w140,w2,w1,w3],[w6,w0,w141,w2,w1,w3],[w6,w0,w2,w1,w143,w3],[w6,w0,w2,w1,w144,w3],[w6,w0,w2,w1,w145,w3],[w250,w9,w0,w2,w1,w3],[w154,w0,w7,w2,w1],[w131,w97,w0,w2,w1,w4],[w131,w9,w0,w7,w1,w4],[w30,w10,w0,w15,w4],[w19,w18,w0,w2,w1,w4],[w19,w37,w0,w2,w1,w4],[w19,w55,w0,w2,w3,w4],[w19,w36,w0,w2,w1,w4],[w19,w9,w0,w7,w1,w4],[w19,w0,w88,w2,w1,w4],[w20,w18,w0,w7,w1,w4],[w20,w24,w0,w7,w4],[w20,w70,w0,w7,w1,w4],[w20,w36,w0,w7,w1,w4],[w20,w10,w0,w7,w4],[w20,w0,w7,w44,w1,w4],[w78,w0,w7,w2,w1,w4],[w78,w0,w2,w1,w3,w4],[w59,w0,w16,w1,w3,w4],[w59,w0,w2,w1,w3,w4],[w18,w24,w0,w2,w1,w4],[w18,w70,w2,w1,w4],[w18,w63,w2,w1,w4],[w18,w9,w7,w1,w4],[w18,w10,w7,w2,w1,w4],[w18,w10,w2,w1,w3,w4],[w24,w36,w0,w2,w1,w4],[w24,w9,w0,w7,w1,w4],[w24,w9,w0,w1,w3,w4],[w24,w22,w0,w2,w1,w4],[w24,w0,w7,w16,w1,w4],[w171,w0,w2,w1,w3,w4],[w282,w0,w2,w1,w3,w4],[w172,w0,w2,w1,w3,w4],[w111,w0,w16,w1,w3,w4],[w54,w0,w16,w1,w3,w4],[w174,w0,w2,w1,w3,w4],[w37,w9,w0,w1,w3,w4],[w37,w0,w15,w1,w3,w4],[w37,w0,w7,w1,w4],[w37,w0,w2,w13,w1,w4],[w175,w0,w2,w1,w3,w4],[w84,w0,w2,w1,w3,w4],[w26,w49,w0,w1,w3,w4],[w26,w9,w10,w1,w3,w4],[w26,w9,w0,w1,w3,w4],[w26,w10,w0,w15,w3,w4],[w26,w10,w0,w7,w1,w4],[w26,w0,w7,w1,w3,w4],[w26,w0,w7,w1,w4],[w283,w0,w2,w1,w3,w4],[w42,w9,w7,w1,w4],[w62,w10,w0,w2,w3,w4],[w62,w0,w7,w2,w1,w4],[w300,w0,w2,w1,w3,w4],[w55,w49,w0,w2,w3,w4],[w55,w9,w10,w2,w3,w4],[w55,w9,w0,w15,w3,w4],[w55,w9,w0,w7,w1,w4],[w55,w10,w0,w2,w3,w4],[w48,w9,w0,w2,w3,w4],[w48,w0,w7,w2,w1,w4],[w48,w0,w7,w2,w4],[w48,w0,w2,w1,w3,w4],[w48,w0,w2,w3,w4],[w49,w9,w0,w7,w1,w4],[w180,w0,w2,w1,w3,w4],[w302,w0,w2,w1,w3,w4],[w181,w0,w2,w1,w3,w4],[w36,w79,w0,w2,w1,w4],[w36,w0,w2,w1,w146,w4],[w56,w0,w16,w1,w3,w4],[w56,w0,w2,w1,w3,w4],[w9,w10,w0,w15,w3,w4],[w9,w10,w0,w7,w1,w4],[w9,w10,w15,w3,w4],[w9,w10,w7,w1,w3,w4],[w9,w10,w7,w1,w4],[w9,w10,w2,w13,w3,w4],[w9,w0,w7,w101,w1,w4],[w9,w0,w7,w1,w146,w4],[w9,w0,w16,w1,w3,w4],[w9,w0,w2,w1,w3,w106],[w9,w7,w44,w1,w4],[w79,w0,w15,w1,w3,w4],[w79,w0,w7,w1,w4],[w182,w0,w2,w1,w3,w4],[w98,w0,w7,w2,w1,w4],[w98,w0,w2,w1,w3,w4],[w85,w0,w2,w1,w3,w4],[w183,w0,w7,w1,w4],[w10,w0,w192,w2,w3,w4],[w10,w0,w319,w2,w3,w4],[w10,w0,w196,w3,w4],[w10,w0,w2,w3,w230],[w10,w0,w2,w3,w147],[w10,w7,w2,w44,w1,w4],[w80,w0,w15,w2,w3,w4],[w80,w0,w7,w2,w1,w4],[w72,w0,w7,w1,w4],[w22,w0,w316,w2,w1,w4],[w22,w0,w191,w2,w1,w4],[w22,w0,w16,w2,w1,w4],[w22,w0,w16,w1,w4],[w86,w0,w7,w2,w1,w4],[w136,w0,w7,w1,w4],[w0,w323,w2,w1,w3,w4],[w0,w87,w7,w2,w1,w4],[w0,w7,w16,w1,w4],[w0,w7,w101,w1,w4],[w0,w7,w2,w50,w1,w4],[w0,w7,w2,w50,w4],[w0,w7,w2,w65,w1,w4],[w0,w7,w2,w205,w4],[w0,w7,w2,w1,w106],[w0,w16,w119,w1,w3,w4],[w0,w2,w65,w1,w3,w4],[w0,w2,w1,w3,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 181) (nx := s30_x_4) (decHints s30_P 1376 [0xcaf17737f7778f10,0xb4b4b95f737f0e70,0xb9f6cdd27d1130fb,0x36f016f03d5c265f,0x7fd4f0bb5cd20df2,0xfd1fb8fbaf773d77,0x2a14d221ca098fa8,0xfcb4b4d4b2af225f,0x5f25fbcdb26d1140,0xac9c21c21af0223,0x9c520df2226f035f,0x277ac770cf23f0cb,0x768f13f35f35f220,0x40df07eb788f77eb,0xebeb909ebeb0e01a,0xc1190fd0eb094b4d,0x9d0f01c92eb00f23,0xccfdd0fc0f2a4fa9,0xb0e420f3cf0e499f,0x2112e5fa66dc3cf1,0x613f001103f06016,0x2e10fd4b4b66112,0x1e04bbb4bcb1e14e,0xfc142f154f5e01e1,0xf122ec19b74fc2f1,0xd9b11c4f91f0e1f5,0x11e0f2f17022195,0xe7090010ec8b9bad,0xf0e0ad00b4f2e05,0xf070f0150f0d60ff,0x1d0d11f04ff3f80,0xf7077698be3f12f0,0x1fad034f1e018f70,0x10010101022f11f2,0x10028f1d7170221,0x10e0124f014f1e01,0x2250f80f06f0e2f1,0xf52f008d00110a00,0x290f62f09d005d31,0x41f1109d0e0c0f2,0x1122110e072f82f0,0x2f0151f110038f8d,0xf81f0e2f00194f0b,0x1f0008f01100e1e3,0x109d00229d00a2f4,0x21f92f031f7c7001,0x1f009b64f08c2f0f,0xa0e0d0f22d2fa04,0x200a0f61f062f011,0xac7700111e05c9c2,0x4f1e0a2f110e093d,0x2f0e0a0f0d2ff3f8,0x2fec014f61fa1012,0xe100e1e2f94f00b,0x70f58f00707769,0xd2f04f71f72f090f,0x82f1d56f0100a0f0,0x220e161f12fa11,0x181f0e1a00c5fb2f,0x4f101100112e02e2,0x31f01152f08d0e0b,0x11dddb22124f51f0,0xe21f2f110044fc2f,0xf06001100111e012,0x10e0a0022a4f09e5,0xf84f7ccfcb5f0e01,0xf22048f60f0171,0x74f01fc2f71700,0xad13e01191f42f,0x170c7ed76c7bc011,0x132f02f46fd5f72e,0xf0060e01ad2e1c4f,0x3f26f035f4b13f03,0x902ebd4f36f016f2,0x7d30f026d40f023c,0x1b10b3bf1e11e411,0xaafaaf1e0101e1,0xf8b05f40aaf04b4b,0xccde6f9b0bd55d59,0x5fb6f33f0fc15fe,0xde4fd8fc8f066f,0x7700daf66f1e0c6f,0x9f0043f77e4fe8f,0xf8f0bd053f50fc8f,0xe0f6f0f0fe8f9eaf,0x7d8ff4f7766f19f3,0x9076ff4f9bf007f7,0x70f66fa1f1060fdc,0x102f33f29f011d01,0x5f41001f33f86f0,0xf5445411fe4f496f,0xc8fe7f59cf0bf5e7,0xa6f5e7f55480f9cf,0x1f4400e3facf5acf,0xaf96f44faf8af44a,0xf439f510f3f8af48,0xbd12f4549f004fd8,0xfcd89f21fe8f0d6f,0x100322f496f014a1,0x1e024f10d6f114f4,0xf15f0b5f0508d34f,0x42f86f15f1132f29,0x51e01152f51e044f,0x31f5cf55cfd6f0e,0xf39d0c5f43f54f05,0x9f1190f2e041f062,0x39f2bf00110082f4,0x4005072fb50df0e0,0x1e040e01148cf00e,0xf300e50df051f53f,0x40c50df69f2e069,0xf6cff8fd3f7c653f,0x55b0f6cfdcfd3f92,0xf64f9af8c2d3f544,0x9afd3fd3f5e1f9a,0x7f008f050b2fa2f0,0xbf0bdecf043bf1be,0x111df5d5fcd4bf6b,0x2f41e030e0c2fcd2,0xaf7af30e01135e0d,0x447bf1107af0047,0x9f69f0e0112e061f,0x1e04f7ff7f04a1f7,0x4faf10e411a0ff7f,0x1b4474f031bd0190,0xcf2e46bf5bf1e45b,0x94f0e084f4cf20f4,0xf00e2fd50df553e0,0x8fdaf468bf50cde6,0x1df528f42211df51,0x400110038f53f231,0x113e0f6f0e04000e,0x1022111e02120e0,0xf20e01100110020e,0x3f010071f0f4f12b,0xfd01df0081f1a6f4,0xe07700b6f07f0033,0xf59fbdf5f01b4f70,0xe11e6001bfbd1191,0x1e011f2f0cdc4f60,0x43f00bf011461144,0x33fcd05fbd06f09f,0x10044ad62e0661e0,0xaf105bf110011641,0xe448f7cfcc676f6,0xcf6af1b0e46bf6af,0x19f10479f10f7cfc,0x553e11e458ff1f64,0xcfcfeaf5af5af544,0x46f2c6100abf4bf7,0xaf556f4e0f2037bf,0x8ca9f4c75f5]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_x_5 := toC16 s30_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_n_5 : 210 = s30_d_5.length := by decide +kernel
def s30_d_6:=[[w52,w6,w0,w2,w1,w3],[w35,w6,w0,w2,w1,w3],[w41,w6,w0,w2,w1,w3],[w76,w6,w0,w2,w1,w3],[w6,w30,w0,w2,w1],[w6,w19,w0,w2,w3],[w6,w31,w0,w2,w3],[w6,w20,w0,w2,w3],[w6,w54,w0,w2,w1,w3],[w6,w42,w0,w2,w1,w3],[w6,w63,w0,w2,w1,w3],[w6,w9,w0,w2,w1,w3],[w6,w10,w0,w2,w1,w3],[w6,w10,w0,w2,w3],[w6,w22,w0,w2,w1,w3],[w6,w0,w15,w2,w3],[w6,w0,w7,w2,w1],[w6,w0,w7,w2,w1,w3],[w6,w0,w2,w3,w82],[w129,w0,w2,w1,w3],[w154,w0,w2,w1,w3],[w252,w0,w2,w1,w3],[w131,w9,w0,w2,w1,w3,w4],[w132,w9,w0,w2,w1,w3,w4],[w132,w0,w7,w2,w1,w4],[w30,w42,w0,w2,w1,w4],[w30,w63,w0,w2,w1,w4],[w30,w10,w0,w2,w1,w4],[w30,w22,w0,w2,w1,w4],[w30,w136,w0,w2,w1,w4],[w30,w0,w317,w2,w1,w4],[w30,w0,w15,w1,w4],[w30,w0,w7,w1,w4],[w19,w54,w0,w2,w1,w3,w4],[w19,w9,w0,w2,w1,w3,w4],[w19,w22,w0,w2,w1,w4],[w19,w0,w7,w2,w1,w4],[w159,w0,w2,w1,w4],[w31,w42,w2,w3,w4],[w20,w10,w0,w2,w3,w4],[w20,w0,w7,w1,w4],[w58,w10,w0,w2,w3,w4],[w265,w0,w2,w3,w4],[w18,w0,w7,w2,w1,w4],[w18,w0,w2,w1,w3,w4],[w24,w0,w7,w2,w1,w3,w4],[w24,w0,w7,w2,w1,w4],[w24,w0,w2,w1,w3,w4],[w70,w0,w7,w2,w1,w4],[w54,w10,w2,w1,w3,w4],[w37,w22,w0,w2,w1,w3,w4],[w37,w0,w2,w1,w3,w4],[w26,w10,w0,w2,w1,w3,w4],[w26,w0,w2,w1,w3,w4],[w42,w9,w2,w1,w3,w4],[w42,w0,w7,w2,w1,w4],[w62,w22,w0,w2,w1,w3,w4],[w62,w0,w2,w1,w3,w4],[w63,w0,w15,w2,w1,w3,w4],[w63,w0,w7,w2,w1,w4],[w112,w10,w0,w2,w1,w3,w4],[w112,w0,w2,w1,w3,w4],[w55,w9,w0,w2,w1,w3,w4],[w55,w0,w2,w1,w3,w4],[w97,w9,w0,w2,w1,w3,w4],[w97,w0,w2,w1,w3,w4],[w49,w9,w0,w2,w1,w3,w4],[w49,w10,w0,w2,w1,w3,w4],[w49,w0,w2,w1,w3,w4],[w36,w9,w0,w2,w1,w3,w4],[w36,w0,w7,w2,w1,w4],[w36,w0,w2,w1,w3,w4],[w9,w10,w0,w2,w1,w3,w4],[w9,w10,w2,w1,w3,w4],[w9,w22,w0,w2,w1,w3,w4],[w9,w0,w15,w1,w3,w4],[w9,w0,w7,w1,w3,w4],[w9,w0,w7,w1,w4],[w9,w0,w2,w13,w1,w3,w4],[w9,w0,w2,w1,w3,w146,w4],[w79,w0,w2,w1,w3,w4],[w183,w0,w2,w1,w3,w4],[w99,w10,w0,w2,w1,w3,w4],[w99,w0,w2,w1,w3,w4],[w10,w22,w0,w2,w1,w3,w4],[w10,w0,w15,w2,w3,w4],[w10,w0,w7,w2,w1,w3,w4],[w10,w0,w7,w2,w1,w4],[w10,w0,w2,w13,w3,w4],[w184,w0,w2,w1,w3,w4],[w184,w2,w1,w3,w4],[w80,w0,w2,w1,w3,w4],[w72,w0,w2,w1,w3,w4],[w22,w0,w15,w2,w1,w3,w4],[w22,w0,w7,w2,w1,w4],[w22,w0,w2,w13,w1,w4],[w86,w0,w2,w1,w3,w4],[w136,w0,w2,w1,w3,w4],[w186,w0,w2,w1,w3,w4],[w0,w318,w2,w1,w3,w4],[w0,w194,w2,w1,w3,w4],[w0,w88,w2,w1,w3,w4],[w0,w116,w7,w2,w1,w4],[w0,w116,w2,w1,w3,w4],[w0,w196,w1,w3,w4],[w0,w198,w1,w3,w4],[w0,w7,w2,w44,w1,w4],[w0,w7,w2,w13,w1,w4],[w0,w7,w2,w1,w222,w4],[w0,w16,w2,w1,w3,w4],[w0,w16,w1,w3,w4],[w0,w325,w2,w1,w3,w4],[w0,w101,w2,w1,w3,w4],[w0,w101,w1,w3,w4],[w0,w2,w205,w3,w4],[w0,w2,w1,w349,w4],[w0,w2,w1,w3,w229],[w0,w2,w1,w3,w230],[w0,w2,w1,w3,w147],[w320,w2,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 210) (nx := s30_x_5) (decHints s30_P 2996 [0x1a3b2a94f00a0e2a,0xa1e2aa3d3e2a28f1,0xe2a5c2bb6c2ddb9f,0x8c93f2fd84f007c0,0xc0e24d2a0e218f11,0x5f25f1e23bacdb21,0xa7c009c2cbed2bc2,0x2f1110f9090208fa,0xdc2cc0220e024de,0xf1feb0e022e020f,0x10fb2faa8c11e0f,0x22cc21c1261674f0,0x1ec19b15d18b21e1,0xf04bbb4bcb3e120e,0x100101e1062e0f1,0x12112e03c4e0fc6e,0xe1200e0f25c29c0e,0xf110101164f2e122,0xf16d007d0e061fa0,0x2020011040f2e130,0x15e03b001e11e03e,0x201e2024e01e14e0,0x12e082f2e01e11e0,0x2a2e00d1001e14e0,0xa3e0a0e09aac2d0f,0xa0e0ac2f11ad5f0,0xa4e04e26d4e001f,0x2e0111e0a001e13b,0x5f00a0e162c0f2a1,0xa1a1a72f1a0e011c,0x27c0e121f112f0e1,0xa0e090dc3ddb2e1f,0xf1132f2e08d024f0,0x1e044f042fa0e014,0xd0e031f54f0e052f,0xa5e01e10a4e04e27,0x22a223b01013e011,0x18b20020f22a223b,0xf80f008d34f0e021,0x44f42f22f1e19de3,0x90fa1e162f01fa00,0x62b0f28c0fc1041f,0x1111f0032f0e15d1,0x162f1a04f1f3f0e0,0x30f2e192f151fa1e,0x9b22e022e02dd2bc,0xf1e052f2e08d0211,0xc14e014e012f1151,0x70c700f76c7ed03,0xf50fd2fb5f09072e,0x12e041f2e031f002,0x210f00d4e060f3e0,0xa32f711ec067024c,0x192f090f054faf0f,0xe01d070f3e0121f1,0x2040f13e0110e013,0x12e0201e1211e01e,0x201e301ee0a2f01e,0x1e11e032e01e17e0,0x11e37e13e61e3be0,0x1e25e1e5f6e132e,0xb5be01e15e01e17e,0x140500171fa4f140,0x140100e14151434,0xe164114433414110,0x1b4e06e16611461,0x4b1e01b0061b2af6,0x1b11b1002af0e01b,0xe610015b001b1151,0x1b3e01006e166111,0x4b1b2e0695f95f60,0xe095f0e081f004b,0x15113f11df1fc95f,0x610010b000b0e161,0xe11b11b0e166111e,0xb0e1611cbf0b0,0x6110b0b1e610010b,0xb5b11411b11b3e16,0x111e610011b005b1,0x2e12e012e03e166,0x997f97f91e081f2e,0x103c97f4e097f4e0,0x52e11e010e0cbf2e,0x1001146461001544,0xaf10110116656651,0xdf16d06f1f8f031e,0xfc4f09bf0e6f1111,0x13021df17df2f191,0x1611221df121df1e,0xe1662200f5f91f0e,0x4e0321df14130f60,0x4f91f61610117f01,0xf62e0220e010f2fb,0xe37e01e17e01e140,0xfe036e025e0321,0xe1027e00e32331e1,0xf2012e030611df01,0x221100223e0911d,0xe11df2e020e0ad1,0x16f13f36f9e017f0,0x2e097791e0ad026f,0xf000d73e0977903f,0x811df3e0330711d,0x100111e0a11df201,0x31e106fe02120e01,0xe4551e1027e0321e,0x4640023f40040110,0x6fb1f478f544542d,0xf4b1f42d4488f445,0x50f2d16fb1f42d68,0x1140400d4f100155,0x498f4b1f22d42004,0x2db1f42d446f5445,0x42df0f2db4f42d,0x3f70f05110511e01,0xf066f4e0211df442,0xfa8f6c1fc1f60517,0x70e05101400b8f68,0x60fc1f0e003f1e07,0x1011e0311df33d4f,0xbaf2c1fc1f25e05,0x110e011e01caf40,0x45171dc1f3e01c1f,0x621df005a9f5b0e5,0x54478f5455652cf5,0x30002f2cf26f5b1b,0xa7f030023110e030,0xa7f1e04a7f2e0a7f,0x5100151b5513001f,0xb031b521df00e4f5,0xbf4f2c3fc3f23000,0x76f50b0b09f1b1b0,0x3ff5f19fc3f0b50b,0xf030e0c3fc3f11fc,0x80f96f33f29f0a1,0x57f251152e0a1f1e,0x49f39f1e086f257f,0xe3f57f0e057f0e0,0x10e0331af030e030,0x1af0e0a6f40e0221,0x11df042e054451e0,0xa6f00e4640cf4045,0x32e04001471e0400,0xe4f1001f3f51511,0x85f2100115411df0,0x5fd3f1e1b6f285f,0x4f85f2e185f85f1,0x1c11df0bbf0cd003,0xe01e50e0551112f1,0x5d11df005a9f5b50,0xe14446f5455651cf,0x41150301121f1cf1,0x14bf005001e1022f,0x50e1525d9f515100,0x30e052e1d9fd9f1,0xd1f59f1bfd6f0c6f,0xfd1f251150c6f5e0,0xc4f0d1f3e043f2d1,0xa4f503100d1fd1f0,0x55bf005300301104,0x9f5b5b54525e9f0e,0xc6f086f0014fe9fe,0x4fa1f043f0024fbd,0x251150c6f0a1f003,0xe067f0e0267f67f,0x2bf0f4fb1f18d67f,0xe5454579f9d01df,0xcf69f50e05576f0b,0x49655d21dff9f55d,0x5f9fa8f50b5440e5,0xb545b5ff9f36f0b,0xf1e53bfecf50e055,0xb5542255031df75,0xf32f75f91f575f0b,0x3086f043f2e0575,0xe032e042ff6f53f3,0x329f0e02211d6f1,0x9f0e007f0065f65f,0x1e099f65f0e015f8,0xf4f051010544f65f,0xb3f111bf1e033e04,0x7f053f30e0b3f,0xe0b3f00400b3fb3f,0x30e130052fb3f0,0x37b7b41171f18bf4,0xbaf47b3e489f3434,0x54f7b0f2f0447b00,0xf27ffcf40e0947b4,0xb7b959f1e0bd4171,0xff6f456f4abf4497,0x440e7b49a6f40015,0x7b07b9947b4b8f00,0x40499f155115031f,0x1038f9038bf5179f,0x56bf0bf00cd3301,0x1e32d7fd7f25005b,0x5b55ba9f55b5bbbf,0x2e031e0c5fd7fd7f,0x33023af3af25115,0x3af0e0511df41e,0xaf005119d51b6f11,0xf151125c9f51515f,0xf01510100e1c9fc9,0x33f1e033e062f4b6,0x7f053f30e047f47f,0x47f004002211000,0xf21df547f081f10e,0x98f3511539f05d4f,0x90f0411041189f,0x96f2e0523fb21df5,0xdf677f77f60449f0,0x2e015f0f6f88fb11,0x7f0e0ad2e0401774,0x9f40e131e10041f7,0xbf14141e1431e149,0x1e17e0124100dbfd,0x20e01e21e15e01e2,0xe01e21e15e0211e0,0xcd0110121e1ae02b,0xfa5f2100113ccf00,0xf1c11df0e13312a5,0x5f2e1a5fa5f1d11d,0x1e01e21e17e072fa,0xe0e11df10e02211,0xf0e4f00582f20e02,0xe0351151f0e1509,0xf00576f0b5000e53,0x114435536587f505,0xf87f0b11587fcaf5,0x30e0119f51192f87,0xbf151430e1255001,0xe6f1e150e1ebfe,0x1266210011001daf,0x62e1661321df661e,0xe10010b0051164f,0xe10b0b266211b0e0,0x16611cbf10b111b0,0x11e01e21e17e062e,0xa2f22e01020e0221,0x531e13011010121,0x254af5131001c8f0,0x31e052e14af4af15,0xb7f25115031e0300,0x7f1e04b7f2e02b7f,0xb0051e30101d5fb,0xb525c7f533d8f005,0xc2fc7f06f5c7f0b0,0xe04044554455c7f,0x10165a50df505101,0x40434351e07551e0,0x25fbf50e0501150,0x2e0151e0fbf0112e,0xe01e21e11e0811df,0xe032e0121e1ae02b,0x8e02be0321e31e13,0x44abf73f454541e1,0x41b40af44b11df55,0x73f0401027f473f4,0x40a21df921df413f,0xaf42c0af44964400,0x10451150445d2f0,0x5010e0112e02559e,0x116415111e400151,0x101027f173f0e14,0x60e101010c21df11,0x358f3e6f1e5f6119,0x11121dff8f009bf,0x10017f12e026629e,0xbf16a0f63e060601,0x1001e8f48fe21df7,0x10011e61e1221df1,0x10013e60e0117f1,0xe161061f60e10110,0xe16440e14404051,0x11246200e1004100,0x2e303042e1661e14,0x73f1000e1631311,0x173f1e1266200e10,0xe11e3111e62e127f,0x27f2e1361e31e134,0x32e11e3be13e61e1,0xe1c21df2e11e31e1,0xe11e032e0be13e61,0xe01e18e02be01e31,0x1e108fe01e21e15,0x1e21e11e0911df2e,0xe01e18e026e015e0,0x1e21e11e0a11df2,0x2e01e14e012e02be,0xe02be01e31e11e03,0x1e18]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_x_6 := toC16 s30_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_n_6 : 120 = s30_d_6.length := by decide +kernel
def s30_d_7:=[[w6,w0,w2,w1,w3],[w132,w0,w2,w1,w3,w4],[w30,w0,w2,w1,w3,w4],[w30,w0,w2,w1,w4],[w19,w0,w2,w1,w3,w4],[w31,w0,w2,w1,w3,w4],[w20,w0,w2,w1,w3,w4],[w58,w0,w2,w1,w3,w4],[w54,w0,w2,w1,w3,w4],[w42,w0,w2,w1,w3,w4],[w63,w0,w2,w1,w3,w4],[w9,w0,w2,w1,w3,w4],[w10,w0,w2,w1,w3,w4],[w22,w0,w2,w1,w3,w4],[w0,w15,w2,w1,w3,w4],[w0,w7,w2,w1,w3,w4],[w0,w7,w2,w1,w4],[w0,w2,w13,w1,w3,w4],[w0,w2,w1,w46,w3,w4],[w0,w2,w1,w3,w222,w4],[w0,w2,w1,w3,w82,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := levelStep_fast (nl := 120) (nx := s30_x_6) (decHints s30_P 1235 [0x2b2b2200bb20c24c,0xcb1ce1f004d2115c,0xac08c119c7c6c00,0x103d10dbbc0b0f0,0x100e1ab110dd1ed,0xe165e10100e158f1,0x6138e13b1f310f20,0x3e61e1cc2e130e63,0x11f5f0e131e16de1,0x160e10e0111e0118,0x120f11001800820e,0x8110e0101e6e0f2e,0x1106880811e09b1,0xe16101101100110,0x189b82c18b0e16,0xf1f00dc800861611,0x880e05d0655f55f6,0xd55f055f6055f880,0x1011b4f0e130e103,0xe148fd4f110080,0xec00fc20e160e10e,0xe026621e13c11001,0x1100e60201106d11,0x210dd60e100e11e0,0x10e01be03b001e1,0x36e02b21e088f21e,0xde030e2321e130f0,0xe01e106c27e01002,0x10e016e0e5f0e030,0x2e02b21e098f21e0,0x16e01e21e11e040f,0xe10b0f28e026e00d,0x8f18f1e0b8f31e01,0x12e026f2e082e02,0xf2e02b21e0a8f21e,0x2be01e21e11e050,0x330e0121e13e014e,0x1310e3f2f31e0338,0x3320e3a3f0e306f3,0x3f7e30080f3030e0,0xf88080880881e03a,0xa3f0a3f90ec040a3,0x330e094a3f40e1f,0x31e1333b33c2f31e,0x1f320e393f0e391f,0x1330f030e01e3002,0x22f41e01e32331e,0x10100e93f020f1f1,0x1e141207c2093f20,0x10133d5f30300e3,0xe363f0e3ab3338f3,0x3130e10e3112e320,0xf118d55b1134f1e,0xf61e160e63f5b65e,0xe0151518c63f163,0x4f42f1e09d54f0e3,0xf100f108f90f62f4,0x30291efb2931f52,0x21f30082f72f330e,0x30efb39310f351f,0xa2f64f0e80e092f,0xc0b2f0fb88088088,0xfbfb904dfb0fb90f,0xf04f1e09dc5f0e09,0x5f1e1a0fd2f0e312,0xf72f221e3b2232fb,0xf330e03080f30082,0x4f0233b32231e161,0xc1094f84f040f007,0x10e2f100e3b020d,0xcb3b1c23b03b250f,0x500b90f51e13b120,0xf0101a0f5f3fe3f0,0xb5abab250e324f14,0x31161f30b351f26a,0x1a4f3ab36330e131,0xb6520f1171f50b1,0xb613c1181f160eab,0x1ab5ab1519cab1a,0x74f2e092f032e09d,0xf83f234f11a4f1e0,0xe010e003f4e0283,0xd17e082e083f0e02,0xac83f8e083f2e05,0x70f43490f5183f12,0x40084f880064f835,0x468d5cc123f171f5,0xf1d1e003f50e146b,0x266b56b6b250e001,0x9b18110e010100,0x6d10013f106b8808,0x6b1950bc6b06b600,0x11f60fad41f916b5,0x22f0094f8800a2f8,0xf0016f89b896b6b9,0x800d080096b6b902,0xb2f0db6b06b9080,0xe2f132e1a0f140,0x1245f421e181f0e1,0x1013f13e0110003f,0xe00e100e45f0201,0xe1001145f0e121,0x32e01e1210110110,0x4e0321e31e1033e0,0xf1de027e084e036f,0xe02b21e07d11e056,0x34e11e31e100fd21,0x23f2e1361e3133e1,0xe10178f168f2e1,0xe10146f4e13e681,0xf61e12b2ce1f0f10,0xe0c4f01e15e011c0,0x10e0204fe01e232,0x121e10100ed2ae,0xd0f21e02b2]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_x_7 := toC16 s30_d_7
theorem s30_n_7 : 21 = s30_d_7.length := rfl
def s30_d_8:=[[w0,w2,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_8 : LevelN true s30_T 8 s30_d_8 := levelStep_fast (nl := 21) (nx := s30_x_7) (decHints s30_P 38 [0xb7cdded1ce1f884d,0x6c89c1e2b8c4cfdc,0x2b82b85cbb8dbac8,0xe2bb0f3dc0fbc80e,0x2e2b0c1]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 9 := lowSearch s30_B s30_l_8 (by decide +kernel)

def s31_T : Nat := 461063047115834982
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s31_B s5_B s5_L (by decide +kernel)
def s31_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,2,5,6,9,10],[0,3,4,7,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,4,32,64,512,1024]
def s31_QM : List Nat := [1,8,16,128,256,2048,4096,8192,16384,32768]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_4:=[[w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [736]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 39066240849463946
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,6,14),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s32_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (17361641481138401520,4,[1,0,3,4],false) := mkSlice (w := 4) s32_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (18374966859414961920,4,[1,0,2,4],false) := mkSlice (w := 8) s32_B s27_B s27_L (by decide +kernel)
def s32_Z : List SliceD := [(14757395258967641292,4,[0,2,3,4],false),(17361641481138401520,4,[1,0,3,4],false),(18374966859414961920,4,[1,0,2,4],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_2
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,3,7,9,11,14,15,17,19,23],[0,2,4,5,6,8,10,12,13,16,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [2,8,128,512,2048,16384,32768,131072,524288,8388608]
def s32_QM : List Nat := [1,4,16,32,64,256,1024,4096,8192,65536,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 3 3 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0,1,2]]
def s32_d_5:=[[w0,w2,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 4 [18]) s32_cfg (LevelN_nil true s32_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 6 := lowSearch s32_B s32_l_5 (by decide +kernel)

def s33_T : Nat := 13017315732766510
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (6148914691236517205,5,[1,3,2,4],false) := mkSlice (w := 0) s33_B s29_B s29_L (by decide +kernel)
def s33_Z : List SliceD := [(6148914691236517205,5,[1,3,2,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,2,3,5,8,9,10,11,12,13,17,18,19,21],[0,4,6,7,14,15,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,4,8,32,256,512,1024,2048,4096,8192,131072,262144,524288,2097152]
def s33_QM : List Nat := [1,16,64,128,16384,32768,65536,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_5:=[[w0,w2,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [0x5e0]) s33_cfg (LevelN_nil true s33_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 6 := lowSearch s33_B s33_l_5 (by decide +kernel)

def s34_T : Nat := 66127833355448042
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
def s34_Z : List SliceD := []
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := fun _ h => by cases h
def s34_C : List (Nat × List (Nat × Nat × Nat)) := []
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,3,5,6,7,9,10,11,13,14,15,17,19,21,22,23],[0,2,4,8,12,16,18,20,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192,16384,32768,131072,524288,2097152,4194304,8388608]
def s34_QM : List Nat := [1,4,16,256,4096,65536,262144,1048576,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 0 0 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := []
def s34_d_4:=[[w0,w2,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 5 := lowSearch s34_B s34_l_4 (by decide +kernel)

def s35_T : Nat := 11325141567421480
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (6148914691236517205,5,[3,2,1,4],false) := mkSlice (w := 0) s35_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s35_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SliceProp true s35_R s35_T (281470681808895,5,[0,3,2,1],false) := mkSlice (w := 0) s35_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_3 : SliceProp true s35_R s35_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s35_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_4 : SliceProp true s35_R s35_T (3689348814741910323,4,[2,0,3,4],false) := mkSlice (w := 0) s35_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_5 : SliceProp true s35_R s35_T (14757395258967641292,4,[0,3,4,2],false) := mkSlice (w := 2) s35_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_6 : SliceProp true s35_R s35_T (1085102592571150095,4,[1,0,3,4],false) := mkSlice (w := 0) s35_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_7 : SliceProp true s35_R s35_T (17361641481138401520,4,[0,3,4,1],false) := mkSlice (w := 4) s35_B s8_B s8_L (by decide +kernel)
def s35_Z : List SliceD := [(6148914691236517205,5,[3,2,1,4],false),(12297829382473034410,5,[1,2,3,4],false),(281470681808895,5,[0,3,2,1],false),(18446462603027742720,5,[0,1,2,3],false),(3689348814741910323,4,[2,0,3,4],false),(14757395258967641292,4,[0,3,4,2],false),(1085102592571150095,4,[1,0,3,4],false),(17361641481138401520,4,[0,3,4,1],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_7
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(4,[]),(5,[]),(6,[]),(7,[]),(1,[]),(3,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[3,5,10,11,12,13,19,21],[0,1,2,4,6,7,8,9,14,15,16,17,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [8,32,1024,2048,4096,8192,524288,2097152]
def s35_QM : List Nat := [1,2,4,16,64,128,256,512,16384,32768,65536,131072,262144,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 8 8 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0,1,2,3,4,5,6,7]]
def s35_d_6:=[[w0,w2,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_6 : LevelN true s35_T 6 s35_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 23 [0x1323232324e067e0,0x175e154541e]) s35_cfg (LevelN_nil true s35_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 7 := lowSearch s35_B s35_l_6 (by decide +kernel)

def stop_T : Nat := 1517759392411959040
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,16,17),(1,12,14),(2,10,14),(3,0,8),(4,1,17),(5,5,37)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3689348814741910323,9,[3,2,4,0,5],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (71777214294589695,9,[4,0,2,5,1],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (12297829382473034410,7,[3,4,5,2,1],false) := mkSlice (w := 1) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (14757395258967641292,7,[3,0,4,5,2],false) := mkSlice (w := 2) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (17361641481138401520,7,[3,4,0,5,1],false) := mkSlice (w := 4) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18446744069414584320,7,[3,0,4,2,1],false) := mkSlice (w := 32) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (14355442858917939,7,[2,4,0,5],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (281470681808895,6,[3,0,5,2,1],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (18446462603027742720,6,[3,2,1,0,5],false) := mkSlice (w := 16) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (6148914691236517205,6,[3,4,5,2,1],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (217020518514230019,6,[3,0,4,5],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (868082074056920076,6,[3,0,4,5],false) := mkSlice (w := 2) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (3472328296227680304,6,[3,4,0,5],false) := mkSlice (w := 4) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (47851476196393130,6,[4,2,5,1],false) := mkSlice (w := 1) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (4294967295,5,[3,4,0,2,1],false) := mkSlice (w := 0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (2459565876494606882,5,[3,2,4,5],false) := mkSlice (w := 1) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (11574427654092267680,5,[3,4,5,1],false) := mkSlice (w := 5) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (14699973487531969536,5,[2,5,4,0],true) := mkSlice (w := 10) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (17294086455919964160,5,[1,5,4,0],true) := mkSlice (w := 12) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (3689348813882916864,5,[2,3,0,4],false) := mkSlice (w := 32) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (14757395255531667456,5,[3,0,4,2],false) := mkSlice (w := 34) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (71777214277877760,5,[2,0,4,1],false) := mkSlice (w := 32) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (18374966855136706560,5,[0,4,2,1],false) := mkSlice (w := 40) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (71776119077928960,5,[0,2,5,1],false) := mkSlice (w := 16) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (1229782938247303441,4,[4,3,2,5],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (9838263505978427528,4,[3,4,5,2],false) := mkSlice (w := 3) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (187647121205930,4,[3,5,2,1],false) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (56294136361779,4,[0,3,2,5],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (3689292520605548544,4,[2,3,0,5],false) := mkSlice (w := 16) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (14757170082422194176,4,[3,0,5,2],false) := mkSlice (w := 18) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (264913582878960,4,[0,3,5,1],false) := mkSlice (w := 4) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (1431655765,4,[3,4,2,1],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (6148914689804861440,4,[4,3,2,1],false) := mkSlice (w := 32) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (12297829379609722880,4,[3,2,1,4],false) := mkSlice (w := 33) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (16711935,4,[4,0,2,1],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (4294901760,4,[0,3,2,1],false) := mkSlice (w := 16) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (281470681743360,4,[0,3,2,1],false) := mkSlice (w := 32) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (18446462598732840960,4,[3,2,1,0],false) := mkSlice (w := 48) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (216176080698999552,4,[5,4,0],true) := mkSlice (w := 8) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (217020518463700992,4,[3,0,4],false) := mkSlice (w := 32) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (67555025202708480,4,[0,4,1],false) := mkSlice (w := 36) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (2314885530818453536,4,[3,4,5],false) := mkSlice (w := 5) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (9570295239278626,4,[2,4,5],false) := mkSlice (w := 1) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (45036683478958240,4,[4,5,1],false) := mkSlice (w := 5) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (868082073854803968,4,[3,0,4],false) := mkSlice (w := 34) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (14699973484109365248,4,[0,4,2],false) := mkSlice (w := 42) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (17294086451893370880,4,[0,4,1],false) := mkSlice (w := 44) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (144680345676153346,3,[3,4,5],false) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (1431633920,3,[3,2,1],false) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (217017207094444032,3,[3,0,5],false) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (578721382704613384,3,[3,4,5],false) := mkSlice (w := 3) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51 : SliceProp true stop_R stop_T (52982716575792,3,[0,3,5],false) := mkSlice (w := 4) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52 : SliceProp true stop_R stop_T (868068828377776128,3,[3,0,5],false) := mkSlice (w := 18) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53 : SliceProp true stop_R stop_T (187647121162240,3,[3,2,1],false) := mkSlice (w := 33) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54 : SliceProp true stop_R stop_T (16711680,3,[0,2,1],false) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
def stop_Z : List SliceD := [(3689348814741910323,9,[3,2,4,0,5],false),(71777214294589695,9,[4,0,2,5,1],false),(12297829382473034410,7,[3,4,5,2,1],false),(14757395258967641292,7,[3,0,4,5,2],false),(17361641481138401520,7,[3,4,0,5,1],false),(18446744069414584320,7,[3,0,4,2,1],false),(14355442858917939,7,[2,4,0,5],false),(281470681808895,6,[3,0,5,2,1],false),(18446462603027742720,6,[3,2,1,0,5],false),(6148914691236517205,6,[3,4,5,2,1],false),(217020518514230019,6,[3,0,4,5],false),(868082074056920076,6,[3,0,4,5],false),(3472328296227680304,6,[3,4,0,5],false),(47851476196393130,6,[4,2,5,1],false),(4294967295,5,[3,4,0,2,1],false),(2459565876494606882,5,[3,2,4,5],false),(11574427654092267680,5,[3,4,5,1],false),(14699973487531969536,5,[2,5,4,0],true),(17294086455919964160,5,[1,5,4,0],true),(3689348813882916864,5,[2,3,0,4],false),(14757395255531667456,5,[3,0,4,2],false),(71777214277877760,5,[2,0,4,1],false),(18374966855136706560,5,[0,4,2,1],false),(71776119077928960,5,[0,2,5,1],false),(1229782938247303441,4,[4,3,2,5],false),(9838263505978427528,4,[3,4,5,2],false),(187647121205930,4,[3,5,2,1],false),(56294136361779,4,[0,3,2,5],false),(3689292520605548544,4,[2,3,0,5],false),(14757170082422194176,4,[3,0,5,2],false),(264913582878960,4,[0,3,5,1],false),(1431655765,4,[3,4,2,1],false),(6148914689804861440,4,[4,3,2,1],false),(12297829379609722880,4,[3,2,1,4],false),(16711935,4,[4,0,2,1],false),(4294901760,4,[0,3,2,1],false),(281470681743360,4,[0,3,2,1],false),(18446462598732840960,4,[3,2,1,0],false),(216176080698999552,4,[5,4,0],true),(217020518463700992,4,[3,0,4],false),(67555025202708480,4,[0,4,1],false),(2314885530818453536,4,[3,4,5],false),(9570295239278626,4,[2,4,5],false),(45036683478958240,4,[4,5,1],false),(868082073854803968,4,[3,0,4],false),(14699973484109365248,4,[0,4,2],false),(17294086451893370880,4,[0,4,1],false),(144680345676153346,3,[3,4,5],false),(1431633920,3,[3,2,1],false),(217017207094444032,3,[3,0,5],false),(578721382704613384,3,[3,4,5],false),(52982716575792,3,[0,3,5],false),(868068828377776128,3,[3,0,5],false),(187647121162240,3,[3,2,1],false),(16711680,3,[0,2,1],false)]
set_option maxHeartbeats 0 in
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_34
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_35
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_36
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_37
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_38
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_39
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_40
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_41
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_42
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_43
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_44
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_45
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_46
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_47
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_48
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_49
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_50
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_51
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_52
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_53
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_54
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(2,[]),(10,[]),(4,[]),(8,[]),(16,[]),(5,[]),(9,[]),(13,[]),(14,[]),(20,[]),(31,[]),(3,[]),(15,[]),(22,[]),(19,[]),(23,[]),(30,[]),(40,[]),(12,[]),(39,[]),(17,[]),(26,[]),(0,[]),(18,[]),(21,[]),(11,[]),(1,[]),(29,[]),(33,[]),(32,[]),(35,[]),(34,[]),(43,[]),(24,[]),(36,[]),(41,[]),(27,[]),(25,[]),(6,[]),(9,[(2,3,4)]),(53,[]),(45,[]),(49,[]),(37,[]),(38,[]),(54,[]),(42,[]),(28,[]),(0,[(0,2,4)]),(0,[(0,3,4)]),(0,[(3,2,4)]),(0,[(0,2,3)]),(0,[(3,2,3)]),(47,[]),(10,[(0,1,2)]),(0,[(3,2,4),(0,3,4)]),(1,[(0,0,3)]),(46,[]),(51,[]),(48,[]),(0,[(0,3,2),(3,5,4)]),(1,[(0,0,1)]),(0,[(2,3,2),(3,5,4)]),(7,[(0,0,3)]),(44,[]),(1,[(0,1,3)]),(23,[(2,1,3)]),(1,[(0,0,2)]),(1,[(3,0,3)]),(24,[(3,0,3)]),(3,[(0,1,2)]),(6,[(0,1,2)]),(13,[(0,0,2)]),(15,[(3,2,3)]),(1,[(0,2,3)]),(13,[(3,0,2)]),(0,[(3,3,2),(3,5,4)]),(0,[(3,3,4)]),(1,[(2,2,4)]),(1,[(3,0,1)]),(9,[(0,0,3)]),(12,[(3,1,3)]),(15,[(1,2,3)]),(1,[(3,0,3),(0,1,3)]),(9,[(2,0,3)]),(13,[(0,0,1)]),(34,[(2,2,3)]),(0,[(0,2,4),(2,3,5)]),(0,[(3,2,4),(3,5,3)]),(1,[(2,2,4),(0,0,1)]),(50,[]),(0,[(1,2,3)]),(0,[(2,2,3)]),(35,[(2,2,3)]),(0,[(0,3,2),(1,5,0)]),(0,[(0,3,4),(0,2,3)]),(1,[(0,1,0),(3,5,3)]),(1,[(2,1,0),(3,5,3)]),(10,[(0,1,2),(3,4,0)]),(32,[(2,1,2)]),(43,[(3,0,1)]),(0,[(0,3,4),(3,5,2)]),(1,[(0,0,3),(2,1,5)]),(52,[]),(1,[(2,0,2)]),(1,[(2,2,3)]),(1,[(3,2,3)]),(6,[(0,1,3)]),(6,[(0,2,3)]),(7,[(0,0,1)]),(12,[(0,2,3)]),(13,[(1,0,2)]),(13,[(2,1,3)]),(19,[(0,2,3)]),(38,[(2,0,2)]),(0,[(0,3,2),(0,5,4)]),(0,[(0,3,4),(1,5,2)]),(0,[(1,2,4),(0,3,5)]),(0,[(3,2,4),(0,2,4)]),(0,[(3,3,4),(0,2,3)]),(1,[(0,1,0),(3,5,2)]),(1,[(0,1,3),(0,0,1)]),(1,[(3,0,1),(2,2,4)]),(1,[(3,0,3),(3,5,1)]),(6,[(0,1,3),(2,2,4)]),(12,[(3,1,3),(0,2,3)]),(0,[(0,3,4),(3,5,2),(3,2,4)]),(1,[(2,1,0),(3,5,3),(3,4,2)]),(0,[(1,2,4)]),(0,[(1,3,4)]),(0,[(2,2,4)]),(0,[(2,3,4)]),(1,[(0,1,2)]),(1,[(1,0,2)]),(1,[(1,0,3)]),(1,[(1,2,3)]),(1,[(2,0,3)]),(1,[(2,1,2)]),(1,[(2,1,3)]),(1,[(3,0,2)]),(13,[(2,0,2)]),(13,[(2,1,2)]),(16,[(3,1,2)]),(21,[(0,1,2)]),(21,[(1,1,2)]),(21,[(3,1,2)]),(40,[(3,0,1)]),(43,[(1,0,1)]),(54,[(2,1,2)]),(0,[(0,2,4),(0,3,4)]),(0,[(0,2,4),(1,3,5)]),(0,[(0,2,4),(3,3,4)]),(0,[(0,3,2),(1,5,1)]),(0,[(0,3,2),(1,5,4)]),(0,[(0,3,2),(3,5,1)]),(0,[(1,2,3),(0,2,3)]),(0,[(1,2,3),(0,2,4)]),(0,[(1,2,4),(0,2,3)]),(0,[(1,2,4),(0,2,4)]),(0,[(1,2,4),(0,3,4)]),(0,[(1,2,4),(2,2,3)]),(0,[(1,2,4),(3,3,5)]),(0,[(1,3,2),(0,5,4)]),(0,[(1,3,4),(0,2,5)]),(0,[(1,3,4),(3,2,5)]),(0,[(2,2,3),(0,3,4)]),(0,[(2,2,4),(1,2,3)]),(0,[(2,2,4),(1,5,0)]),(0,[(2,2,4),(3,2,3)]),(0,[(2,2,4),(3,2,4)]),(0,[(2,2,4),(3,5,3)]),(0,[(2,3,2),(0,5,4)]),(0,[(2,3,2),(1,5,4)]),(0,[(2,3,4),(1,5,2)]),(0,[(2,3,4),(3,2,4)]),(0,[(2,3,4),(3,5,2)]),(0,[(3,2,3),(0,2,3)]),(0,[(3,2,3),(0,2,4)]),(0,[(3,2,3),(2,2,3)]),(0,[(3,2,4),(0,2,3)]),(0,[(3,2,4),(1,5,3)]),(0,[(3,2,4),(2,2,3)]),(0,[(3,2,4),(3,3,4)]),(0,[(3,3,2),(1,5,4)]),(0,[(3,3,4),(1,5,2)]),(0,[(3,3,4),(3,5,2)]),(1,[(0,1,0),(0,2,5)]),(1,[(0,1,0),(0,5,3)]),(1,[(0,1,0),(3,2,5)]),(1,[(0,1,3),(3,5,0)]),(1,[(0,2,0),(2,1,5)]),(1,[(0,2,0),(3,5,3)]),(1,[(0,2,3),(0,0,1)]),(1,[(2,2,3),(0,0,1)]),(1,[(2,2,3),(3,0,1)]),(1,[(2,2,3),(3,5,1)]),(0,[(0,2,4),(1,2,4),(3,5,6)]),(0,[(0,2,4),(2,3,5),(1,2,4)]),(0,[(0,2,4),(2,3,5),(3,5,4)]),(0,[(0,3,2),(0,3,4),(1,6,2)]),(0,[(0,3,2),(1,2,4),(3,5,6)]),(0,[(0,3,2),(1,3,2),(0,6,4)]),(0,[(0,3,2),(1,3,2),(3,5,6)]),(0,[(0,3,2),(1,5,0),(2,1,6)]),(0,[(0,3,2),(1,5,0),(3,3,4)]),(0,[(0,3,2),(1,5,0),(3,5,4)]),(0,[(0,3,2),(1,5,1),(3,5,4)]),(0,[(0,3,2),(3,2,4),(1,6,5)]),(0,[(0,3,2),(3,3,4),(1,6,5)]),(0,[(0,3,2),(3,5,1),(3,3,4)]),(0,[(0,3,2),(3,5,1),(3,5,4)]),(0,[(0,3,2),(3,5,3),(3,6,4)]),(0,[(0,3,4),(1,2,4),(3,5,6)]),(0,[(0,3,4),(1,5,2),(0,2,4)]),(0,[(0,3,4),(1,5,2),(3,2,4)]),(0,[(0,3,4),(3,2,4),(1,6,3)]),(0,[(0,3,4),(3,2,4),(3,6,3)]),(0,[(1,2,4),(0,3,4),(0,2,3)]),(0,[(1,2,4),(2,2,3),(0,3,4)]),(0,[(1,3,2),(0,2,4),(3,6,5)]),(0,[(1,3,2),(2,2,4),(3,6,5)]),(0,[(2,2,4),(3,5,3),(3,2,4)]),(0,[(2,3,2),(3,5,4),(3,3,2)]),(0,[(2,3,4),(3,2,4),(1,5,6)]),(0,[(3,2,4),(0,3,4),(0,2,3)]),(0,[(3,2,4),(2,2,3),(0,3,4)]),(0,[(3,3,2),(0,3,4),(1,5,6)]),(0,[(3,3,2),(1,2,4),(0,3,6)]),(0,[(3,3,2),(3,5,4),(1,2,4)]),(0,[(3,3,2),(3,5,4),(3,2,4)]),(0,[(3,3,4),(0,2,4),(2,3,6)]),(0,[(3,3,4),(1,5,2),(0,2,4)]),(0,[(3,3,4),(3,2,4),(3,6,3)]),(0,[(3,3,4),(3,5,2),(3,2,4)]),(1,[(0,1,0),(3,5,3),(3,4,2)]),(1,[(2,1,0),(3,5,3),(2,2,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[10,11,12,19,20,21,27,29,37,43,45,52,58,60],[3,4,5,15,18,31,35,42,44,47,50,54,59,61,62])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [1024,2048,4096,524288,1048576,2097152,134217728,536870912,137438953472,8796093022208,35184372088832,4503599627370496,288230376151711744,1152921504606846976]
def stop_QM : List Nat := [8,16,32,32768,262144,2147483648,34359738368,4398046511104,17592186044416,140737488355328,1125899906842624,18014398509481984,576460752303423488,2305843009213693952,4611686018427387904]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 237 237 32767 14 15 32768 (ofL [35185445863425,35185445863425,35185445863425,32769]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1073741823]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[2,0,5,1,4,3,10,18,8,6,7,11,14,9,16,17],[20,13,15,28,29,33,30,31,21,19,22,36,32,34,35,12],[41,40,43,24,37,46,42,23,25,55,45,49,26,50,51,52],[53,67,44,56,27,57,59,48,61,63,38,62,237,54,70,64],[238,245,74,239,242,251,39,66,240,243,252,264,276,277,58,68],[69,241,244,246,247,257,274,278,72,73,248,250,253,258,260,269],[271,289,290,291,75,76,77,249,254,255,256,259,263,267,268,272],[273,275,279,284,286,287,78,79,80,81,84,261,265,266,270,280],[281,283,285,288,395,85,86,87,88,89,90,262,282,317,326,327],[329,334,345,446,60,65,92,93,94,95,96,97,98,99,293,294],[295,296,297,300,301,304,307,312,313,314,315,316,318,321,322,324],[328,331,332,333,335,336,341,342,343,344,346,347,349,351,352,354],[359,362,364,365,366,374,376,377,378,382,391,394,399,404,409,82],[100,101,102,103,125,292,298,299,302,303,305,306,310,311,319,320],[323,325,330,337,338,339,340,348,350,353,357,360,361,363,368,369],[375,381,383,384,385,386,387,388,389,390,393,396,398,407,408,411],[412,414,415,416,417,418,419,420,421,428,83]]
def stop_d_5:=[[w8,w96,w12,w1,w3,w4],[w8,w12,w100,w1,w3,w4],[w8,w64,w33,w1,w3,w4],[w96,w12,w15,w1,w3,w4],[w12,w100,w15,w1,w3,w4],[w64,w33,w15,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 6 = stop_d_5.length := rfl
def stop_d_6:=[[w57,w11,w8,w0,w1,w3,w4],[w57,w8,w25,w1,w3,w4,w5],[w57,w8,w0,w1,w3,w4,w34],[w152,w8,w0,w1,w3,w4,w5],[w11,w157,w8,w0,w1,w3,w4],[w11,w8,w27,w12,w1,w3,w4],[w11,w8,w71,w12,w0,w1,w3],[w11,w8,w71,w0,w1,w3,w5],[w11,w8,w14,w12,w1,w3,w4],[w11,w8,w73,w12,w1,w3,w4],[w11,w8,w113,w0,w1,w3,w5],[w11,w8,w12,w0,w1,w3,w60],[w11,w8,w12,w115,w1,w3,w4],[w11,w8,w114,w0,w1,w3,w4],[w11,w8,w0,w33,w1,w3,w4],[w11,w12,w2,w1,w121,w3],[w11,w12,w2,w1,w29,w4],[w158,w8,w0,w1,w3,w4],[w108,w25,w14,w2,w29,w4,w5],[w108,w43,w0,w2,w29,w4,w5],[w8,w27,w12,w1,w3,w4,w34],[w8,w27,w64,w1,w3,w4,w5],[w8,w27,w1,w3,w4,w47,w5],[w8,w25,w14,w1,w29,w4,w5],[w8,w25,w73,w1,w3,w4,w5],[w8,w177,w12,w0,w1,w3,w4],[w8,w178,w1,w3,w4,w5],[w8,w43,w0,w1,w3,w4,w5],[w8,w43,w0,w1,w29,w4,w5],[w8,w96,w0,w1,w3,w4,w5],[w8,w14,w12,w1,w3,w4,w34],[w8,w14,w0,w90,w29,w4,w5],[w8,w14,w1,w3,w4,w47,w5],[w8,w14,w1,w3,w4,w231,w5],[w8,w14,w1,w3,w4,w125,w5],[w8,w14,w1,w3,w60,w5],[w8,w12,w1,w3,w4,w234,w5],[w8,w0,w33,w1,w3,w4,w34],[w8,w0,w100,w1,w3,w4,w5],[w8,w0,w1,w3,w17,w124,w5],[w8,w0,w1,w3,w17,w60,w5],[w8,w0,w1,w3,w4,w47,w5],[w8,w0,w1,w3,w4,w233,w5],[w169,w43,w0,w1,w3,w4,w5],[w110,w0,w33,w1,w3,w4],[w290,w0,w2,w1,w4,w5],[w25,w14,w2,w90,w29,w4,w5],[w43,w0,w2,w90,w29,w4,w5],[w96,w12,w2,w1,w3,w4],[w12,w100,w2,w1,w3,w4],[w81,w33,w2,w1,w3,w4],[w64,w33,w2,w1,w3,w4],[w0,w33,w2,w1,w354,w4],[w0,w33,w2,w1,w39,w4],[w0,w2,w1,w39,w4,w47]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 6) (nx := stop_x_5) (decHints stop_P 166 [0x5b887733bc50f10f,0xe1b3c0e770f775b,0xb0b1b0b1b0b1e87,0xc1b1b3c0ebc31fbc,0x72c4b77b61b1bac3,0xa4ff80dfab1b1b2c,0xb26b2280f650f59f,0x4b8b4b8b0e2ab8b4,0xab10fbc10f226cab,0xd7c8b0e6c2c0e8b2,0xf6280f0cfd220e6,0xb3bfdfd20f0efd25,0x3e3f1b1e26facac3,0xfd0f70f9b9b3b3b3,0xf3b0e0bacac10f70,0xbacac50f30f61f30,0xf3b0b2ab0e20c70,0x2bacac80f30f90f3,0xc2b1c1c0eab20f1c,0xcb0b1e1c0eab20f1,0x1c2b1e1c1e7c]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 55 = stop_d_6.length := rfl
def stop_d_7:=[[w107,w11,w8,w0,w1,w3,w4],[w74,w0,w33,w2,w1,w3,w4],[w74,w0,w2,w1,w3,w4,w47],[w67,w23,w8,w0,w1,w3,w4,w5],[w67,w11,w8,w0,w1,w3,w4],[w67,w8,w0,w1,w3,w4,w40,w5],[w151,w8,w0,w1,w3,w4,w5],[w23,w8,w27,w1,w3,w4,w5],[w23,w8,w14,w1,w3,w4,w5],[w23,w8,w0,w1,w3,w17,w4,w5],[w23,w8,w0,w1,w3,w4,w47,w5],[w23,w8,w0,w1,w3,w4,w5,w236],[w23,w274,w0,w1,w3,w4,w5],[w23,w134,w0,w1,w3,w4,w5],[w23,w0,w2,w1,w3,w227,w5],[w23,w0,w2,w1,w66,w4,w5],[w23,w0,w2,w1,w39,w4,w5],[w23,w0,w118,w1,w3,w4,w5],[w23,w0,w89,w1,w3,w4,w5],[w57,w11,w0,w2,w1,w3,w4],[w57,w8,w0,w1,w3,w17,w4,w5],[w57,w8,w0,w1,w3,w4,w5],[w57,w25,w2,w1,w3,w4,w5],[w57,w0,w2,w1,w3,w4,w34],[w246,w0,w2,w1,w3,w4,w5],[w152,w0,w2,w1,w3,w4,w5],[w6,w0,w33,w2,w1,w3,w4],[w129,w0,w2,w1,w3,w17,w5],[w249,w0,w2,w1,w3,w4,w5],[w251,w0,w2,w1,w39,w4,w5],[w11,w157,w0,w2,w1,w3,w4],[w11,w31,w12,w2,w1,w3,w4],[w11,w8,w27,w0,w1,w3,w4,w5],[w11,w8,w25,w0,w1,w3,w4,w5],[w11,w8,w14,w0,w1,w3,w4,w5],[w11,w8,w73,w0,w1,w3,w4,w5],[w11,w8,w12,w0,w1,w3,w4],[w11,w8,w12,w0,w1,w3,w4,w5],[w11,w8,w0,w115,w1,w3,w4,w5],[w11,w8,w0,w1,w3,w17,w4],[w11,w8,w0,w1,w3,w17,w4,w5],[w11,w275,w0,w1,w3,w4,w5],[w11,w133,w0,w1,w3,w4,w5],[w11,w27,w12,w2,w1,w3,w4],[w11,w71,w12,w0,w2,w1,w3],[w11,w71,w0,w2,w1,w3,w5],[w11,w10,w2,w46,w3,w4,w5],[w11,w14,w12,w2,w1,w3,w4],[w11,w73,w12,w2,w1,w3,w4],[w11,w113,w0,w2,w1,w3,w5],[w11,w12,w0,w2,w1,w3,w60],[w11,w12,w115,w2,w1,w3,w4],[w11,w12,w2,w1,w46,w3,w4],[w11,w114,w0,w2,w1,w3,w4],[w11,w0,w33,w2,w1,w3,w4],[w11,w0,w193,w2,w1,w3,w4],[w11,w0,w2,w1,w121,w3,w5],[w11,w0,w2,w1,w216,w3,w4],[w11,w0,w2,w1,w123,w4,w5],[w11,w0,w2,w1,w29,w4,w5],[w11,w0,w2,w1,w66,w4,w5],[w11,w0,w2,w1,w39,w4,w5],[w11,w0,w117,w1,w3,w4,w5],[w11,w0,w118,w1,w3,w4,w5],[w11,w0,w89,w1,w3,w4,w5],[w155,w8,w0,w1,w3,w4,w5],[w156,w14,w0,w2,w1,w3,w5],[w158,w0,w2,w1,w3,w4],[w253,w14,w0,w2,w1,w29,w4,w5],[w259,w0,w2,w1,w3,w4,w5],[w160,w25,w2,w1,w3,w4,w5],[w261,w0,w2,w1,w3,w4,w5],[w262,w0,w2,w1,w3,w4,w5],[w108,w14,w0,w2,w29,w4,w5],[w108,w0,w2,w29,w4,w5],[w21,w137,w0,w2,w3,w4,w5],[w163,w0,w2,w3,w17,w4,w5],[w269,w0,w2,w1,w3,w4,w5],[w164,w0,w2,w3,w4,w5],[w165,w12,w0,w2,w1,w3,w4],[w8,w27,w12,w1,w3,w4,w5],[w8,w27,w0,w1,w3,w4,w5,w34],[w8,w71,w12,w0,w1,w3,w4,w5],[w8,w71,w0,w1,w3,w4,w5],[w8,w25,w14,w1,w3,w4,w5],[w8,w25,w0,w1,w3,w17,w4,w5],[w8,w176,w1,w3,w4,w5],[w8,w43,w14,w0,w1,w3,w4,w5],[w8,w43,w0,w1,w3,w4,w5],[w8,w187,w0,w1,w3,w4,w5],[w8,w14,w12,w1,w3,w4,w5],[w8,w14,w0,w1,w3,w4,w5,w238],[w8,w14,w0,w1,w3,w4,w5,w34],[w8,w14,w0,w1,w29,w4,w5],[w8,w14,w1,w3,w4,w40,w5],[w8,w73,w0,w1,w3,w4,w5],[w8,w113,w0,w1,w3,w4,w5],[w8,w12,w0,w1,w3,w17,w4,w5],[w8,w12,w0,w1,w3,w4,w60,w5],[w8,w12,w0,w1,w3,w4,w34],[w8,w114,w0,w1,w3,w4,w5],[w8,w64,w0,w1,w3,w4,w5],[w8,w64,w1,w3,w4,w5],[w8,w0,w33,w1,w3,w4],[w8,w0,w33,w1,w3,w4,w5],[w8,w0,w1,w3,w17,w4,w235,w5],[w8,w0,w1,w3,w17,w4,w40,w5],[w8,w0,w1,w3,w17,w4,w34],[w8,w0,w1,w3,w225,w4,w5],[w8,w0,w1,w3,w226,w4,w5],[w8,w0,w1,w3,w4,w228,w5],[w8,w0,w1,w3,w4,w47,w5],[w8,w0,w1,w3,w4,w124,w5],[w8,w0,w1,w3,w4,w125,w5],[w8,w0,w1,w3,w4,w60,w5],[w8,w0,w1,w3,w4,w237],[w8,w0,w1,w219,w4,w5],[w8,w0,w1,w29,w4,w5],[w169,w14,w0,w1,w3,w4,w5],[w276,w12,w0,w1,w3,w4,w5],[w133,w0,w1,w3,w17,w4,w5],[w277,w12,w0,w1,w3,w4,w5],[w170,w0,w1,w3,w17,w4,w5],[w278,w0,w1,w3,w17,w4,w5],[w109,w14,w0,w1,w3,w4,w5],[w109,w12,w0,w1,w3,w4,w5],[w109,w0,w1,w3,w17,w4,w5],[w134,w14,w0,w1,w3,w4,w5],[w110,w27,w0,w1,w3,w4,w5],[w110,w14,w0,w1,w3,w4,w5],[w284,w0,w33,w2,w1,w3,w4],[w135,w25,w14,w2,w1,w3,w4,w5],[w135,w43,w0,w2,w1,w3,w4,w5],[w286,w0,w2,w1,w3,w4,w5],[w287,w0,w2,w1,w3,w4,w5],[w288,w0,w2,w1,w66,w4,w5],[w289,w0,w2,w1,w39,w4,w5],[w27,w12,w2,w1,w3,w4,w34],[w27,w81,w2,w1,w3,w4,w5],[w27,w64,w2,w1,w3,w4,w5],[w27,w0,w2,w1,w39,w4,w5],[w27,w2,w1,w3,w4,w47,w5],[w291,w81,w2,w1,w3,w4,w5],[w292,w0,w2,w1,w3,w4,w5],[w293,w0,w2,w1,w3,w4,w5],[w25,w14,w2,w1,w29,w4,w5],[w25,w73,w2,w1,w3,w4,w5],[w25,w137,w2,w1,w3,w4,w5],[w25,w0,w2,w1,w66,w4,w5],[w25,w0,w2,w1,w39,w4,w5],[w25,w2,w1,w142,w3,w4,w5],[w25,w2,w1,w29,w4,w5],[w177,w12,w0,w2,w1,w3,w4],[w178,w2,w1,w3,w4,w5],[w294,w0,w2,w1,w3,w4,w5],[w295,w0,w2,w1,w3,w4,w5],[w296,w0,w2,w1,w3,w4,w5],[w43,w0,w2,w1,w215,w3,w4,w5],[w43,w0,w2,w1,w3,w4,w5],[w43,w0,w2,w1,w29,w4,w5],[w297,w0,w2,w1,w3,w4,w5],[w96,w0,w2,w1,w3,w4,w5],[w10,w2,w46,w3,w17,w4,w5],[w307,w0,w33,w2,w1,w3,w4],[w308,w0,w2,w1,w3,w4,w5],[w309,w0,w2,w1,w66,w4,w5],[w310,w0,w2,w1,w39,w4,w5],[w14,w12,w2,w1,w3,w4,w34],[w14,w0,w2,w90,w1,w29,w4,w5],[w14,w0,w2,w90,w29,w4,w5],[w14,w0,w2,w1,w39,w4,w5],[w14,w0,w89,w1,w3,w4,w5],[w14,w2,w1,w3,w4,w47,w5],[w14,w2,w1,w3,w4,w231,w5],[w14,w2,w1,w3,w4,w125,w5],[w14,w2,w1,w3,w60,w5],[w311,w0,w2,w1,w3,w4,w5],[w190,w0,w2,w32,w3,w4,w5],[w12,w0,w2,w1,w212,w3,w4],[w12,w0,w2,w1,w66,w4,w5],[w12,w0,w2,w1,w39,w4,w5],[w12,w0,w118,w1,w3,w4,w5],[w12,w0,w89,w1,w3,w4,w5],[w12,w2,w1,w142,w3,w4,w5],[w12,w2,w1,w121,w3,w4,w5],[w12,w2,w1,w3,w4,w234,w5],[w12,w2,w1,w29,w4,w5],[w81,w2,w1,w3,w4,w378,w5],[w81,w2,w1,w3,w4,w40,w5],[w0,w314,w2,w1,w3,w4,w5],[w0,w33,w2,w51,w1,w3,w4],[w0,w33,w2,w1,w3,w4,w34],[w0,w100,w2,w1,w3,w4,w5],[w0,w322,w2,w1,w3,w4,w5],[w0,w2,w90,w29,w4,w5],[w0,w2,w210,w3,w17,w4,w5],[w0,w2,w51,w1,w3,w4,w47],[w0,w2,w1,w347,w3,w4,w5],[w0,w2,w1,w348,w3,w4,w5],[w0,w2,w1,w214,w3,w17,w4],[w0,w2,w1,w351,w3,w4,w5],[w0,w2,w1,w352,w3,w4,w5],[w0,w2,w1,w3,w17,w124,w5],[w0,w2,w1,w3,w17,w60,w5],[w0,w2,w1,w3,w4,w365,w5],[w0,w2,w1,w3,w4,w366,w5],[w0,w2,w1,w3,w4,w367,w5],[w0,w2,w1,w3,w4,w370,w5],[w0,w2,w1,w3,w4,w371,w5],[w0,w2,w1,w3,w4,w47,w5],[w0,w2,w1,w3,w4,w373,w5],[w0,w2,w1,w3,w4,w375,w5],[w0,w2,w1,w3,w4,w233,w5],[w0,w2,w1,w3,w4,w377,w5],[w0,w2,w1,w123,w17,w4,w5],[w0,w2,w1,w355,w4,w5],[w0,w2,w1,w356,w4,w5],[w0,w2,w1,w357,w39,w4,w5],[w0,w2,w1,w66,w4,w40,w5],[w0,w2,w1,w360,w4,w5],[w0,w2,w1,w39,w17,w4,w5],[w0,w2,w1,w39,w4,w40,w5],[w0,w2,w1,w361,w4,w5],[w0,w117,w1,w3,w17,w4,w5],[w0,w89,w1,w3,w17,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := levelStep_fast (nl := 55) (nx := stop_x_6) (decHints stop_P 6546 [0x77224b6768d661f6,0x29b0e3223e77b0e6,0x22b6b9b0c6b22a3f,0x550019bcb189bab8,0xabbbba21c0e20c77,0xbbce0df2b2b8b8ba,0x1c001e7c3c0ebb44,0x4babd5fd0f77551c,0x6d70e602f6d2f8b6,0xabd5f4b77b0e64b6,0xbeb04b5b4bbd673f,0x7dbdb705506c8b0e,0xc8b8b2c8bc1f0e8b,0x2ab8b13f28b0e6d7,0x4b28b4b26b03f8b2,0x24b8b4b8b0e2ab22,0xb8b42f8b22ab8b02,0x2f8b73f4b7c220e4,0x6ebeb6c1f60e8b64,0xb227dbdb7255224b,0xb0e24b28b22fb668,0x7055024b67b7b62a,0xb22bb998b2271b1b,0x7b7b112ab0e24b28,0xe20c1399121b1b55,0xb4b003bdb0112ab0,0xb3b13bfb1b1b3b03,0xc7c9c0e13b1fb1b1,0xb13b3b860df7c7c9,0x7000bdb00b0b3b13,0xbcb0b1c0b1b0b00b,0x82f2b0b0b1b0b0b2,0xac7cac2e7ccb0e0b,0xb70550066011ab0b,0x1121fb668b127dbd,0xb660b20b2ab0e28b,0x2b2270bdb0b0550e,0xab0e28b0e20b2b66,0x10e0b113b0b11992,0xf9c7c0df9c11fb0b,0xf4b4b217d1c1c10,0x705504b4b0ebeb01,0xc1f228b62267dbdb,0xf6c4b4b99f6c2c2c,0xba10f80f99f99f50,0xb3a3a99a1b226ba2,0x2c7e0df2caa11bb2,0xbbb2b1c1c2bbb50f,0xb113b3b112bfb2bb,0xf9cfbbb11fbbbfbb,0xcacbbbb80f9c6c0d,0x6601fb0e3fb10b1a,0x4133181b1b805500,0x1e1ac2e7cfbfb455,0xe181b1b805500660,0x9ccd0df9c1143341,0xb2b2332113b3bd0f,0x8116bcb4b6b2b9b4,0xe20ccb221128cb4b,0xb441b11212abcb10,0xb6b6b0e4bcd33494,0x66013314488553b3,0x4133181b1b815510,0xe4b70e4bbd1e7433,0xdbdb00bcbab0b0,0xb1b1b2b0e1bcb077,0x1c1bdb0e7db1c1b2,0xcb2e1bcb1b3b1e1b,0x5b0b660b0b991e1b,0xb113b0b11990b1b,0xcdc61f7b0e0df7b7,0x80b0b331e0b1b1bd,0xb8d7b0e0b9970b8,0xb70e0b3c0b0b1b7,0xf628b24f4e730f0b,0x4f228b01f290fa0,0xbc28b63f68d91f8b,0xf64b8b8b260f64b7,0xf22c2f4b0e2a0f81,0xe70dfe70df667781,0xe0ff1f4b77668d8d,0x4f90f60fbcbc774b,0xc24b228bbcbcc4fc,0xc2f6c28b6671f8b6,0xf4b4b8b6600e6a0f,0x7e64b8b74b4b7c10,0x4b662e75573c228b,0xe64b62e765c7b1e6,0x6877805506c338b4,0xb62e765c7b1e64b6,0xb883374f3ccb0e64,0xb1b777b7bcb3c9b9,0x70f9b9b3b3b0b0b1,0xbacac90f70f2e0df,0xb1c0e2b119b2b3cc,0xb0b2b1b1b9b0b2b9,0xb9b0b9b2b2b4b9b2,0xff70df30f0b9b0b9,0x2baa12b1c1ce0f30,0xc0b2b114111b111c,0xc9b2b71f9cf70df9,0x2209b2b2b4b1c1,0xb80b787330b00b5b,0xe75b70e0b70e0b70,0xe0b4b0b0b0e70b2,0xb0b99bb0b883393f,0xb0e0b12f1b0b0b77,0xe0df30f0b0b3b0bc,0xcacac3ccb60f30f1,0xc0e2b0b2b3ccbcb3,0x1b0b77b0b99bb2b1,0xf2b2b3b2bcb0b0b,0x1c1c81f30f9d0df3,0x1b0e1883312b1ccb,0x91f9cae0df9c1411,0xb2b991c2e2b1c1c,0xb9b9b0b9b2b3b2b,0x7d0df30f9b0b0b9b,0x1b1c1c9b9bf1f30f,0x88226b2b0b2b331b,0x2b2b3b2b0b2b9b2b,0xfcb0b0b1b0b77b0b,0xc1cc2f70f8d0df70,0x5b77883c7331ccb1,0x77b0e770f9b9b0e7,0x3c71b1b0b0b77b8d,0xb0e191e0b1e7f0f,0xb1b0b4b7b0b113b,0xdc02f7bed0df7b11,0x2b3c2b110b332bdc,0x2b82b1c83c222b6b,0xdf9c112b13b2b991,0x31cb1c1ca0f9c6e0,0x2b88002b5b131313,0x2b0b0b70b5b0b997,0xcb1c2e5b12b2b13b,0x118817556b6b331c,0x79c77f0f75c0e75c,0x3771190e11b1b12e,0x2b8813131556b2b3,0xb2b2e770f990b0b7,0x5b0a22a7712b2b13,0xb0b1b220b022000b,0xb0b1b1b1e5b1e0b1,0xb0ba88a0b1b0b0b1,0x1b83c0b4b0b2c0bd,0xb10b1b0b0e10b80b,0xc31f9c0b0b12f0b0,0x11b3b11b1b13bbc9,0xc3bfb3b110b11b0b,0xe1b03b4b003b5b03,0x1b1e5b1b5c3b1e12,0xb11b13b1b1b3b11b,0xb2b0b2b111b11b1,0xb1b2b02b7002b5b0,0x75b0b0e2b1b2b1b2,0x1b2b2b1b2b3e1b0e,0x70b05501e6a22a2b,0x667b660b60b6670b,0xc228b0e60b60b1e7,0xe161e7055006603,0x616710e7667b665c,0x5506002b0b222b11,0x660e2b62b72b72b0,0xb62b2b62b1e7667b,0x21e705501e206602,0x770e271e26622e62,0x557b7b4434342466,0x2bb23b993b0e1b4b,0xcbfbfb5c23b0e20c,0x3b5b4b4b5b7b667b,0xb7b667b1e13b1b1b,0x13b1b1b3b5b4b4b5,0x7b7b65c0df7b7b1e,0xb3b1e161b67bd2f6,0xa8ab5e13b3b1b1b3,0x43344bcc0dfab40f,0x182b1b8055002b60,0xb2e79c0b2b0b0b3e,0x22a1b336ba2a1172,0x5ba211bb20025b99,0x2b60a33a25b0e2,0xb2b3e182b1b8055,0x172b72b772b1e79c,0x1b80330066003301,0xb70b1551144180b,0xb0b70e0b2e720f1e,0x4f4b40f4b2c2c5e4,0x4b7ab4bfc4bdb4ba,0xdf22a4ff2f1b1b0e,0xe2fa4f0e4bab2db0,0x4b59f59f4b4bbdbd,0xdb4b0edb4b8c4b8c,0xe4b1b8c1bd1fdb8c,0x1b20e1b1edb1e1b1,0x1b4ba4fab4b1b21b,0x5e1b4bdbdb4bdb8e,0x3b200201e28e1b7,0xb7b4423b553b3b3e,0xe4b54b53b3b7b4b4,0x3b84b6b8b6b3fb31,0xe144b2e44b3b43b8,0xb1b8033430406601,0xc11222b992b1e181,0x4b2295f1123b0e20,0xcb1e180e3b83b3e0,0xe123b23b1e04b74b,0x101e11e0272cb141,0x14111e3b141e11e0,0x99882b332b13131e,0xb1172b002b5b0b2b,0xb0b1c0b0b70b5b0,0xf226b20c1c2e5bcb,0xb226626c22ab2253,0xabab2ab228b8baba,0x3fb1f60cfd90fa1f,0x26268b222fa1f8b6,0xc4b0eb0e0f6c6c4b,0xbdb4b055062264b9,0xb224b664b24b4b74,0x90df4b4b590df6c4,0x226b0c0c71f0e4b3,0x2f226c228bab234f,0x2ab6622ababbcab3,0x50f24b11f4b2c1f2,0xe2701fe29e6262e2,0xdf14f28b6e61e79,0xddeb0eb06c4b4bbe,0xbdb705506c228bdd,0x4f6c6c4b4b26627d,0xb04b4b69f69fc4fc,0xb4b2c4b04b0eb4be,0xb4b004b0e54b06c4,0xf0e4b774b4bdbdb4,0xc2c0c0c0e4bc4f01,0xbcbc6c228b0e66c2,0xabab6c666c226c6c,0xdf226c8b43f8b6c,0xf23fabab170df17,0x6c01f64b7bc0b0b6,0x24f64b7bc0cec26c,0xdbbd4b4b26c23f8b,0xab2e4b6c4b4b2c4b,0x1f6c14f4bbc0e4b7,0xb33f32f6c0e4babd,0x224b4b228b4b26b4,0xb4b8b2e2ab13f24b,0xeb0252f4b8b24b2a,0x705508b8b2c2ceb0,0x1f224b26627dbdb,0xe6d04f6c8b8b6d6c,0x5502e26b4b0eb01,0x22774b4bdbdb4b4b,0xab4b2ab2201f664b,0x4b21f28b24b91f4b,0xc4b8b6c0c668d6c2,0x1e67b0e626f1f266,0x23f1e7605f4b4b77,0x68d62e726226a1f,0x1e70550667b1e606,0x774b4b26624b224b,0x606002f677664b4b,0x8b21e70550667b3e,0x8b8b6c5e7266228b,0xe67b4e60e71e622f,0x1e622f8b8b6c5e79,0xe25e6761e71e67e7,0xc4b1eab26b21e0c1,0x4b1eab02fe24b0c0,0x4b5e2ab24ba0fb1f,0xc26beb0eb04babab,0x7dbdb705505e21e0,0xeab2e2ab224b664b,0x4b0b6a0f4bb1f4b1,0xf4b5bbd66c4b5b2,0x8b4b80f4b1e67b6d,0x64b664b771e4b766,0xb7760607b664bd2f,0x504b7666c4b26c24,0xe21e64b74b774b50,0xe6060264b1e64b0,0x4b22505027264e27,0x607b4e6224b74b77,0x507728b26c8b6c60,0xeded6223e64e750,0xb03f42f8b8beb0eb,0x506d6d6c6c26c24,0x80dfdb7db77c7c5,0x26b1e8b2626080df,0x4e28b2e28beb0eb0,0xb7db78bab50502ab,0xb8b66c1f8b11f22d,0xab4e252feb0eb026,0x6ababdb7db750502,0x8b07c8b220e8b68b,0x3f8b6ceb8beb0eb0,0x7c8b26268b68b8b4,0xdb7db78b6d50506d,0x6628b21f8b8b6d6d,0x66e272e29e6263e2,0xbe64b774b9e272e2,0xf4b4e74b4b79e67b,0xb74b771e64bd5fd5,0x4b1e74b1e61e4b74,0xb4b1edb8c3edb5e6,0xc4b4b8c1edb4bdbd,0xc6c4b6cab4b3edb8,0xb4bdbdbbcab6cabb,0xb8c4b8c1e4bdb4bd,0xc4b1edb4bdbdb4b4,0x22c224b6eb6bc4bb,0xbdbdb4b4b255224b,0xab44f664b22774b4,0x21e62ab26c24b0e2,0x4b1e725522626226,0x60e26c72e24b8b8b,0x1e67b0e65c667272,0x87850504b73fb34b,0xe64b1e64b664b74b,0x3b1dcb9b1d3e65b6,0xe69b9b44cb3bdbdb,0xe6cb66cbbcbc9b1,0x3b4fb3fb3fb3e65b,0xb43b83b821d2fb3b,0xb1e67b0e6462e463,0x4b54b54b4b727d24,0x4b1e64b664b74b77,0xb05504420c220606,0x64b421e3bdb3b4b3,0x23b2cb20e423bcb6,0xb0550262622621e6,0xb72e24b444b3b773,0xe6cb66727260e2c,0x3b3b27d24b06067b,0x62e463b41e3b5050,0x24b20c227b67b64,0x2774b0e1b4b4b055,0xb24b0e2bbbb994b2,0xf0efd7b67b62ab2b,0x3b5b775b443bfd20,0xe99b9b49b3b1b1b,0xe49b3b3b54f9b9b,0xcdcdec7b67b61e3b,0x3b5b775b443b7cec,0x9bb49b0e3b0e1bbb,0xe3b9b1e43b3bbb9,0x29b0e3224bb3b3b4,0x22b6b9b0c6b22a3f,0x2219bcb189bab8,0x1c0e20c9bab0e22b,0x2d0df370df22cb22,0x43d0df022b4b5020,0xb1b8055002b60433,0xe5b0b2b0b0b3e182,0x6604334115b2b1c2,0x1144181b1b805500,0x2fa2f2e5b0b0b133,0x4b00dbdb01b1b5ba,0xe1b13b3b11bfb03b,0xb0e1bfb8cfbdbdb1,0xbdbdb8cdb1b1bfbf,0x81b221b1b6b6b1b6,0xb07700dbdb01b1b8,0xb1b2baccbcb1c0b0,0xb0b1b0b77dbdb2b1,0x6b0e7db1b1babac1,0x1b1b221b1b6b6b1b,0x777b7b9b9b1b1b1c,0xb93f9b9bbb9b1b1b,0xfbd0dffcffbfb3b3,0xb88cb3cacaca1ffc,0x1b202200260a29bc,0xaa3f0b229922a272,0xbab2ab0e22c33448,0xb5b775b7b667b449,0xe99b0b4a3b1b1b3,0xc330e4a8a84f0b9b,0x40e3b22f2c4e0df2,0xdbdb0cbcb40b3b3b,0xb0b1c1b1b1c07700,0x72f2bab0e1bab2b0,0xf0ecb0bcb0babac,0xb4a0eab0eac0eab2,0xb03fcdfd0dfcd1ef,0x883b43ccb3b3b8b8,0xe4fb443fb3433b3b,0xb1b702200660a9b0,0x3f0b9b0e99b2aa71,0xf2cfb1ea9ba9baa,0x5f290df20f20f2c2,0x660e09b33209b9,0x521100181b1b8011,0x20c29b3c22ab1125,0xab0e29b2ab9b0c0e,0xb80110066023329b,0xe20c3553100181b1,0x8a8cb0e7270e20c2,0xf20dfabc0ea83bbb,0xba8a8a370dfaaba,0xf32f2cdc0df2c0ba,0xea443b2ba2be2f64,0xdf2c1e3a1b226b0,0x25ba21c1c04f2c9e,0x1b336baa2443b200,0xb1b25b0e25b9933a,0xe1b04b4b005b5b01,0x75b5b1bfb13b3b11,0xe5b0e1b0efb1b1b7,0x2b5b00b2b1e1b1,0xcb2b1b2b1b2b02b7,0xb0b75b0b2b2bcb2b,0xb2b0b2b2bcb0b0b1,0x2b1b2b1e1b0e75b1,0xb0e20ca0e270e21b,0xb1b0e27330cfb6b6,0xea1e81bae899221,0xb0ebcabab31fbcbc,0xb1b0bfbbcbcfb1e1,0xbfbacabfb3e1b0b1,0x1b1b0b1e80b1b1b0,0x3930e90b1b1b0b0b,0xb1b5b5b669933883,0xb1b1b777b7bfbfb1,0xc05f7b5d0df7bfbf,0x27c6b8bfb6b77dcd,0xb3cfbcb1e11e8fb2,0x8b6b22bc0df6b6bf,0x8b6b0e14111e813f,0xb141e18282888b6b,0x111e80e141123c2c,0x81e1066003300e14,0x3b2b992b1e181b1b,0x1123b0e20c2cb112,0x1b8033002b600330,0x1c2e5b1ea144182b,0x66003304b2b5b2b,0xa155181b1b81331,0xb5224b25b0e25ba0,0x4fddfc0dfabb550b,0x5002b604334bb2b4,0xd2caa3e182b1b805,0x11bb2b1c1c01f2cd,0xbb0bdb0ba8a0b0ea,0xe180b1b8bb0b4b0b,0xf2c0b1ea0e1a5ca3,0xbf2f83f14f2cec0d,0x5510660433411bb0,0xc1001155181b1b81,0x6043343442ab0e20,0xb8e181b1b8055006,0xbbbb74fbbbb113b3,0x1e3b24f9c9c0df9c,0xb202070e0b4b0b11,0x4b30b0b05b00e4b5,0xb0b4b70b8784b4b3,0xe23320e0b4b0b0b4,0xc2b822b6b2b0c2b0,0x12bcb1882b2b62f1,0xe20c1c2b2b0e200,0x55002b60233221c,0xe25b223e182b1b8,0xb115b2b0e25b5b2b,0xb03b4b00dbdb01b1,0xbdb1e1b13b3b11bf,0xe60dffb0e1b8c8cd,0xbdb8cdb1b1be60df,0xbdb00b0b1e1bd,0xac0bcb0b1b0b00b7,0xb0b7db0b2b0b0b2b,0x7db0b0bac0e0b1b0,0x7b7b991b0b1e1b0e,0xbb9b9bbb0e1bbb77,0xbfb9b9b3b3b74fbb,0x270dfad0df270dff,0xb0b88cb3cacac23f,0xfabfc8c8cfc81810,0xdbdbfce3f40f4b33,0xb4f40ffc8c8cfcfc,0xf83f1b1b0e40fb4f,0xf0e40fe3fbb0dfe3,0xb4b7c7c2c2c64fe3,0xb7000bdb00b0b4,0x5f1c0b0b1b1b0b0b,0xc0b2b0b0b2bab0b1,0xeac1eec1e0bcb0ba,0x50eb660b20bab0b1,0x770b0bdbdb0b0b05,0x20b0e20b2b662b22,0x340ea2ab0e20c20b,0xb42f2c4d0df2caa3,0xb3b88bb0b3b3b0b8,0xba2e380ea1e4330,0x31e834f6b1d0df6b,0xdf6b1e0b3380b443,0x43c883c452f6bac0,0x340b1e40b0e42e84,0xdf2c2c1ea4a4bea3,0x3b43f8b2c2c8b8c0,0xe3b0b9b8b0b1e41e,0xb1e40b9b9b0b1e43,0xb0e3bb2e40b1e3b0,0x81b1b8011006604b,0xbb3c5cbb15511001,0xbb69f090df2eec0e,0xeb001e23bfb20055,0xeeb2cb4423bfb22,0x2b43b553b3bfb3b4,0x172b30e1355eb2b2,0xb0b232b232e20b1,0x1b1b9988270e20c2,0x1e1b04b4b005b5b0,0x775b5b1bfb13b3b1,0x5bfb0e1b3c3c1b1b,0xb5b00b2b5c4e1b1e,0xb1b2b1b2b02b7002,0x75b0b2b2bcb2bcb2,0xe2b0bcb0b0b1b0b,0xb1b1b2b1e1b0e75b,0x8b11e705501e6262,0x60e23c71e262218b,0xb22b5c667270e262,0x2b72b72b05506002,0xb0b1e26224b2b8b,0x662b270e2622b0e2,0xb6b0e72c2270ea2b,0x21b1b2277332c2c6,0x5b5b3c0e73c0e972,0x6b76b76b339b9b88,0x3881b83c2288221e,0xf73c771e83c9973,0x3e0df6b2e39ba8af,0x1e822886b6b53f6b,0xea1baea2e3cb9b99,0xc2c2cbc31f2c2c83,0xb3c2cbc2c1e1bbcb,0xcac3c3e1b0b1b1b0,0x81b1b0b1b1b0b3ca,0xb0e1b0b0b1e1b0b8,0x7c2c9ba9b1ea12f0,0x190df7c60607c2c,0xaa9b95f1b71b7202,0x200e22c2a112990b,0xb22020202ab26020,0x20b2a9bab1b22720,0xb815510660393929,0x4b5b3003155181b1,0x2232320e4b5b0e,0xb72b2b5521521512,0x822b0e20c2b6b0c2,0xcb1882b2b72f1c2b,0xf9b0b0b19921c12b,0xb113b3b39b30b384,0xb1f9c5e0df9c0e12,0x4f9bfd6b9b6b9b6b,0x8cb129b220f1c1c5,0xb43430e42b1ac89b,0xb0b93f0b0b113b0,0xe180b1b805500660,0xb3b63f9c0d0df9c8,0xc2121972113b0b3,0xb80550066023c2e2,0xe20c3113144181b1,0x1e8c1edb77cb2270,0x40fe3fb4f40f3e1b,0x1b1b01b3edb3e1b,0x8c1b8c2e1b1edb1b,0xb4fb3fb3fbde1b1e,0xb3b5b05b05b7b5b7,0x43b83b820203b3b5,0xe0baa45b2e45b3b,0xbb2b001e7c2b8bcb,0x545442b2b82f1c2b,0x72b52b52b51c1c54,0x601e5baafba3131,0x82b1b81c5b30302b,0xb0e2fb3131aa1331,0x825b303060600e25,0xd0ea11a133181b1b,0x40e54b7eb2b0e4bb,0x4b772b2b0e42b545,0xf1e734340b0b4b2b,0x877505060600e770,0xb771331144181b1b,0x1e5b9b3c19199b5,0xc5b505069b60605b,0x3144181b1b85bcba,0x2b44335b490df311,0x8b11fcd8e0dfcd0b,0xb1b488bb2b3b3b2b,0xd44aa4111e42b2b3,0xb3b4421fcd6d0dfc,0xe10e42b1b43b2b3,0xb72b0600e4bcd313,0x1b84b2b51513b3b2,0xcd1a1a1e431312b8,0x1513b3b2b0600e4b,0xb1e451512b81b85,0x4b20f0b0b101070e,0x130b10e4b760600e,0x510b81b80b0b30b3,0x601e5b3131455451,0xb81b810103b3b2b0,0x1e5b31311e431312,0x1b81010e1f5b6060,0xe4334fb5b31311b8,0xc1f2ced2caa31310,0x503b3b2b8b2b060,0x12b3b2b81b8bb2b5,0x20c313124b1e4313,0x502ab0cbb60600e,0x431311b81b8225,0xb0600e25b2212124,0x2b2b81b8101023b2,0xdf9c3e11e401013b,0x3b3b606073f9cdd0,0x4433e10b81b85050,0xe20c210109b023c3,0x323039b02ab60600,0x1419bab1b81b829b,0x5b01e5b2a2a35534,0x1b20b20201b1b0b0,0xb1b0b0b1b0b1b0b2,0xdbdb1ea1e19ea0e0,0xe11e1b0edb4b4b8c,0x1e13e1b2b1b1b2b1,0xb1b2b1e12b1b1b2b,0xe11e81b6e81e12b1,0xdb4b4b8cdbdb1e81,0x1e17e1b1e11e1b0e,0x1e11e1b181e11e1b,0xdb00e7db1c0bab0b,0xb1b1b70701b1bdb0,0xb1b2b1b1b2b0e1bc,0xc0e13b0e12e1bcb1,0x3b0b50df7c0eab9,0x3b03b3bdb3bdb03b,0xb1b41f8c3b4b03b0,0x5b3b1b1b5c3b11b3,0xb1e13e1b5b4b4b2e,0xb0e5b4b4b0e5b1e1,0xe1b1e17e1b1e13e1,0x2b1e11e1b11b1e11,0xb0e75b2b0b2b0b0b,0x701b1b2b05b01b1,0x2b1b1b2b1b1b2b2b,0xe2b1b2b2b1b2b1b,0xab7ccbabcb0bcb0b,0xbdb0db0cb0ac7c0e,0xcb7070cb0ab7cdbc,0xb0babcb1bcb1b1c7,0xe81b6e82b1b1b2b0,0x8cdbdb1e81b81e11,0xb1e13e1b0edb4b4b,0xb181e11e1b1e17e1,0x67b62a2a1b2e11e1,0x70b770b50504b73e,0xb22b0b1e60b664b,0x504b70602b667b62,0x2b62b4b72b772b50,0xe2b62b]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 225 = stop_d_7.length := by decide +kernel
def stop_d_8:=[[w107,w11,w0,w2,w1,w3,w4],[w107,w8,w0,w1,w3,w4,w5],[w74,w23,w0,w2,w1,w3,w4,w5],[w74,w27,w0,w2,w1,w3,w4,w5],[w74,w14,w0,w2,w1,w3,w4,w5],[w74,w0,w2,w1,w3,w4,w40,w5],[w67,w23,w0,w2,w1,w3,w4,w5],[w67,w11,w0,w2,w1,w3,w4],[w67,w8,w0,w1,w3,w4,w5],[w67,w0,w2,w1,w3,w4,w40,w5],[w151,w0,w2,w1,w3,w4,w5],[w23,w21,w0,w2,w1,w3,w4,w5],[w23,w77,w0,w2,w1,w3,w4,w5],[w23,w8,w0,w1,w3,w4,w5],[w23,w27,w2,w1,w3,w4,w5],[w23,w14,w2,w1,w3,w4,w5],[w23,w0,w2,w32,w1,w3,w4,w5],[w23,w0,w2,w208,w1,w3,w4,w5],[w23,w0,w2,w51,w1,w3,w4,w5],[w23,w0,w2,w1,w341,w3,w4,w5],[w23,w0,w2,w1,w3,w17,w4,w5],[w23,w0,w2,w1,w3,w4,w47,w5],[w23,w0,w2,w1,w3,w4,w5,w236],[w23,w0,w2,w1,w3,w4,w5,w150],[w57,w0,w2,w1,w3,w17,w4,w5],[w57,w0,w2,w1,w3,w4,w5],[w6,w21,w0,w2,w3,w4,w5],[w6,w27,w0,w2,w1,w3,w4,w5],[w6,w25,w0,w2,w1,w3,w4,w5],[w6,w14,w0,w2,w1,w3,w4,w5],[w6,w12,w0,w2,w1,w3,w4,w5],[w6,w0,w2,w1,w3,w17,w4,w5],[w248,w0,w2,w1,w3,w17,w4,w5],[w129,w0,w2,w1,w3,w4,w5],[w11,w31,w0,w2,w1,w3,w4,w5],[w11,w21,w0,w2,w1,w3,w4,w5],[w11,w77,w0,w2,w1,w3,w4,w5],[w11,w8,w0,w1,w3,w4,w5],[w11,w42,w0,w2,w1,w3,w4,w5],[w11,w27,w0,w2,w1,w3,w4,w5],[w11,w25,w0,w2,w1,w3,w4,w5],[w11,w10,w0,w2,w1,w3,w4,w5],[w11,w14,w0,w2,w1,w3,w4,w5],[w11,w73,w0,w2,w1,w3,w4,w5],[w11,w12,w0,w2,w1,w3,w4],[w11,w12,w0,w2,w1,w3,w4,w5],[w11,w0,w115,w2,w1,w3,w4,w5],[w11,w0,w2,w32,w1,w3,w4,w5],[w11,w0,w2,w332,w1,w3,w4,w5],[w11,w0,w2,w51,w1,w3,w4,w5],[w11,w0,w2,w1,w343,w3,w4,w5],[w11,w0,w2,w1,w46,w3,w4,w5],[w11,w0,w2,w1,w3,w17,w4],[w11,w0,w2,w1,w3,w17,w4,w5],[w155,w0,w2,w1,w3,w4,w5],[w156,w0,w2,w1,w3,w4,w5],[w31,w25,w2,w1,w3,w4,w5],[w31,w12,w2,w1,w3,w4,w5],[w31,w0,w2,w32,w3,w4,w5],[w31,w0,w2,w51,w3,w4,w5],[w31,w0,w2,w1,w3,w17,w4,w5],[w260,w0,w2,w1,w3,w4,w5],[w160,w0,w2,w1,w3,w4,w5],[w21,w10,w0,w2,w3,w4,w5],[w21,w12,w0,w2,w1,w3,w4,w5],[w266,w0,w2,w1,w3,w4,w5],[w163,w0,w2,w3,w4,w5],[w77,w10,w0,w2,w3,w4,w5],[w77,w14,w0,w2,w1,w3,w4,w5],[w77,w12,w0,w2,w1,w3,w4,w5],[w77,w0,w2,w1,w3,w17,w4,w5],[w268,w0,w2,w3,w4,w5],[w165,w0,w2,w1,w3,w4,w5],[w8,w27,w0,w1,w3,w4,w5],[w8,w25,w0,w1,w3,w4,w5],[w8,w14,w0,w1,w3,w4,w5],[w8,w12,w0,w1,w3,w4,w5],[w8,w0,w1,w3,w17,w4,w5],[w8,w0,w1,w3,w4,w40,w5],[w8,w0,w1,w3,w4,w5,w239],[w8,w0,w1,w3,w4,w5,w34],[w133,w0,w1,w3,w4,w5],[w170,w0,w1,w3,w4,w5],[w109,w0,w1,w3,w4,w5],[w279,w0,w1,w3,w4,w5],[w134,w0,w1,w3,w4,w5],[w110,w0,w1,w3,w4,w5],[w42,w0,w2,w1,w3,w17,w4,w5],[w285,w12,w0,w2,w1,w3,w4,w5],[w135,w14,w0,w2,w1,w3,w4,w5],[w27,w12,w2,w1,w3,w4,w5],[w27,w0,w2,w51,w1,w3,w4,w5],[w27,w0,w2,w1,w3,w4,w5,w34],[w71,w12,w0,w2,w1,w3,w4,w5],[w71,w0,w2,w1,w3,w4,w5],[w25,w14,w2,w1,w3,w4,w5],[w25,w0,w2,w32,w1,w3,w4,w5],[w25,w0,w2,w51,w1,w3,w4,w5],[w25,w0,w2,w1,w3,w17,w4,w5],[w176,w2,w1,w3,w4,w5],[w43,w14,w0,w2,w1,w3,w4,w5],[w43,w0,w2,w1,w3,w4,w5],[w298,w0,w2,w1,w3,w4,w5],[w299,w0,w2,w1,w3,w4,w5],[w10,w0,w2,w1,w3,w17,w4,w5],[w10,w2,w46,w3,w4,w5],[w305,w0,w2,w1,w3,w4,w5],[w306,w0,w2,w1,w3,w4,w5],[w187,w0,w2,w1,w3,w4,w5],[w14,w12,w2,w1,w3,w4,w5],[w14,w0,w2,w51,w1,w3,w4,w5],[w14,w0,w2,w1,w215,w3,w4,w5],[w14,w0,w2,w1,w3,w4,w38,w5],[w14,w0,w2,w1,w3,w4,w5,w238],[w14,w0,w2,w1,w3,w4,w5,w150],[w14,w0,w2,w1,w3,w4,w5,w34],[w14,w0,w2,w1,w29,w4,w5],[w14,w2,w1,w3,w4,w40,w5],[w73,w0,w2,w1,w3,w4,w5],[w113,w0,w2,w1,w3,w4,w5],[w137,w0,w2,w1,w3,w4,w5],[w190,w0,w2,w1,w3,w4,w5],[w12,w0,w2,w32,w1,w3,w4,w5],[w12,w0,w2,w51,w1,w3,w4,w5],[w12,w0,w2,w1,w353,w3,w4,w5],[w12,w0,w2,w1,w3,w17,w4,w5],[w12,w0,w2,w1,w3,w4,w60,w5],[w12,w0,w2,w1,w3,w4,w38,w5],[w12,w0,w2,w1,w3,w4,w34],[w12,w2,w1,w46,w3,w4,w5],[w114,w0,w2,w1,w3,w4,w5],[w81,w0,w2,w1,w3,w4,w5],[w81,w2,w1,w3,w4,w5],[w312,w0,w2,w1,w3,w4,w5],[w64,w0,w2,w1,w3,w4,w5],[w64,w2,w1,w3,w4,w5],[w0,w33,w2,w1,w3,w4],[w0,w33,w2,w1,w3,w4,w5],[w0,w321,w2,w1,w3,w4,w5],[w0,w193,w2,w1,w3,w4,w5],[w0,w2,w32,w1,w3,w4,w40,w5],[w0,w2,w32,w3,w4,w38,w5],[w0,w2,w333,w1,w3,w4,w5],[w0,w2,w210,w3,w4,w5],[w0,w2,w51,w1,w3,w17,w4,w5],[w0,w2,w51,w1,w3,w4,w40,w5],[w0,w2,w340,w3,w4,w5],[w0,w2,w1,w212,w3,w4,w5],[w0,w2,w1,w142,w3,w4,w5],[w0,w2,w1,w214,w3,w4,w5],[w0,w2,w1,w121,w3,w4,w5],[w0,w2,w1,w216,w3,w4,w5],[w0,w2,w1,w46,w3,w17,w4,w5],[w0,w2,w1,w3,w17,w4,w235,w5],[w0,w2,w1,w3,w17,w4,w40,w5],[w0,w2,w1,w3,w17,w4,w380,w5],[w0,w2,w1,w3,w17,w4,w38,w5],[w0,w2,w1,w3,w17,w4,w34],[w0,w2,w1,w3,w362,w4,w5],[w0,w2,w1,w3,w225,w4,w5],[w0,w2,w1,w3,w226,w4,w5],[w0,w2,w1,w3,w227,w4,w5],[w0,w2,w1,w3,w4,w228,w5],[w0,w2,w1,w3,w4,w363,w5],[w0,w2,w1,w3,w4,w229,w5],[w0,w2,w1,w3,w4,w368,w5],[w0,w2,w1,w3,w4,w369,w5],[w0,w2,w1,w3,w4,w372,w5],[w0,w2,w1,w3,w4,w47,w5],[w0,w2,w1,w3,w4,w124,w5],[w0,w2,w1,w3,w4,w376,w5],[w0,w2,w1,w3,w4,w125,w5],[w0,w2,w1,w3,w4,w60,w5],[w0,w2,w1,w3,w4,w379,w5],[w0,w2,w1,w3,w4,w381,w5],[w0,w2,w1,w3,w4,w237],[w0,w2,w1,w219,w4,w5],[w0,w2,w1,w123,w4,w5],[w0,w2,w1,w29,w4,w5],[w0,w2,w1,w66,w4,w5],[w0,w2,w1,w39,w4,w5],[w0,w117,w1,w3,w4,w5],[w0,w118,w1,w3,w4,w5],[w0,w89,w1,w3,w4,w5],[w313,w2,w1,w3,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := levelStep_fast (nl := 225) (nx := stop_x_7) (decHints stop_P 12959 [0x193bae98d9923f99,0xb0b30b30b0b10e9,0x1b80b5b0b70b7b66,0x70b7b660b0e9870b,0xc0b770b1b70b5b0b,0xb6fa0df7b7b3c0b5,0x67b61b67b10f67b7,0x75bdc71b1bdc767b,0x6061b1b71b1b775b,0x6065252062d6602e,0xe608f0e670e670e,0xe67b0e62260e275f,0x26c26c7272771e29,0x272772727761e266,0x10f6e6761e72626,0x4bb0fb004ffbbb04,0xb8b6baabb0e3bba4,0x8bb3c0df80b0b6b8,0x500660bbbb221441,0xe9bbbb2271b1b705,0x7c3c22bb80fbbbb0,0xb220bac7cbb0c1e,0xc71df29b110bbab,0x5bf29b0e32211202,0x9bab829b6b9b0c6b,0x55002601e214418,0x9b229922bb2721b2,0x20c29b3c1e2ab50f,0xab0e29b2ab9b0c0e,0xb0d91dfbbbb1109b,0xaabb0e3bba11bb0b,0xdf80b0b6bbbec6b,0xbbbb2214418bb2c,0xbb700bb0e5bb0066,0xbb99bb2277bb0e1b,0xecbbbb2bb3c25cbb,0x20be80dfecbb0c1e,0xf29b0e322bbab0b2,0x829b6b8b8b6b9a1d,0x332020144189bab,0x23c0e22c1df29b33,0xc626020200e20c1e,0x9b525050202ab9b0,0xb2bb9bab1b2270e2,0x8b1a13105f412929,0x11cb3b11cb1216b1,0x4b47b4641140e188,0xfb494143b41b45b4,0xf9c9a0df9c0e141,0x6f41140e1413b3bd,0xe13b3bce172f2e1a,0xb5b7b667b141de40,0x1e13b1b1b3b5b4b4,0xf67b7b6aa0df7b7b,0xb3b3b1e161b67b61,0x2e6065e13b3b1b1,0x5656068af62620e6,0xb0f71e6eaf71e606,0xb4b79e67b6e60d66,0xe64bd0f90f4b2e74,0x1e61e4b74b74b771,0x31661f6e64b1e74b,0xb11cb1216b18b1a1,0x1c1df40e18811cb3,0x7a0df9c0e140e141,0xb646447b47b90f9c,0x41744b445b45b3b3,0x949b40e1411b443b,0x540400e46404a0e4,0x2e480e41b0e40454,0x2c2c1ea3e49ea85f,0xe0f8b2c2c8bca0df,0xb2bbb8b2b1e41e3b,0xe42bbbbb2b1e43e3,0xe6f12e42b1e3b2b1,0x40554500404fb011,0x2131fb474143b43b,0x1415d6b11d2f8b11,0x41220b1bb0e1813b,0x141123b140e20c11,0xb5524245b20b5544,0xb1b0b0550066020,0xb0e23322b992b227,0x2ab0e25d6b22e2f8,0xc0e20b220b214418,0xb0b1e2ab0b0c0e20,0xf6c08beb8beb8b08,0x8b07c525208b4d60,0xb0e27abdb8bdb6d7,0xaf91f68b6f1fe0f8,0xc8b5d5d0c0c228bc,0x20c8b0c2e8bab8b0,0x1e260f6c2ab2ab1e,0xab26dab26c26c71f,0xb27c27c28b27c6d2,0xabb70dfab6d8b8ba,0x18bd0f8b81fb70df,0xf2e41318ae4ebf14,0x3b0df6b6b03fe1d8,0x14111e871f8b6b22,0x8282888b6b8b6b0e,0xe141123c2cb141e1,0xae43131e14111e80,0xc03fe139f2e41318,0x8b2c4b4b1b0df2c2,0x8b0b1e183b3b860f,0xb1e1883b3b880bbb,0xb83b81e10bbb4b0,0x4500421404fb03e1,0xfb474143b43b4055,0xb8b1e141fbfb1a31,0x1141417c9c7c9c16,0xb1bb0e18811f0f3b,0xa44140e14143b3b0,0xb1e4200452404fb0,0x3a31fb45b0e43b43,0x2cfb6b8b6b4244aa,0x3183b3b8447c2c7c,0x443b3b0bfbbb0b13,0x70b0b00406600b0b,0x1b0b0550e00b40b4,0x2b0b0e90b2b2270b,0xb220e0b3a3a1b1df,0xc0b1e7c0b6b8b0bc,0xb0b12fac0b8bb0b0,0xb2ac7c221441880,0x4eb4fb424ab0b20b,0xe43b43b40242551e,0xc42443130e2fb470,0x2f28b225d26b0e22,0x33123b284423b44c,0xb47b464112bb20b1,0xc1df143b41b45b44,0x11411a312b494141,0xb8b181f9c2b0df9c,0x14117c213b3b1416,0xa41144141e14183b,0x4fb4fb4fb4fb439f,0xb0e490b0e43b43b,0xced2caa3a314a2e4,0xb8b0b6b8b0b91f2,0xb8bb0b2bb20b3b3b,0xa2e431310b3b0b83,0x3b41b45b4747b464,0xa4a4485f0b40b5e4,0x1f2cda0df2c3130e,0xb3b0b6bfb0b0b8bf,0x80b3b2fb20bbb0b3,0x24b443131440b83b,0x2271b1b705500660,0xb554552424bb99bb,0xc3231e24bfb1df2f,0xb225d26b0cbb0e20,0x281e20b22ab02f28,0x2bb42414a0f21ab2,0x5b0b4b0b7b660b11,0x41e1310b3b0b1b0b,0x2e10b0e1fb0b2b99,0xd1a1f9cd4f9c2b2b,0xd117d7d11c1c12c7,0xb1f2f0b1e17d17d7,0x5a0a00ea6a0a2e10,0xa1180ea1b0ea0a5a,0xa85fa3a3a4a113a3,0x3f2ea11aa1189fae,0xf2c2cd4fd4f2c2c0,0x1e1f2cd4f2c22fd4,0xe1f0bbbbb0b12c7d,0x1e1fe1f89f89fe1f,0x7d10bbbbb0b17d7d,0x2fbb10bbbbb0b17d,0x2e0f6f101f2f0b13,0xe11e01013b8e0c6f,0x23b1e04e13b2e108,0x1e0272cb141e123b,0xe3b141e11e0101e1,0x2334f8f140e14111,0x414843b4116b44b4,0x151011d1414b44b,0xcb115b71e13b13b1,0xc2cb4141123b13f,0xb330114123b410e2,0xe322332020fbf24,0x825b6b666b8bf25b,0x222b992b2281b1b,0x413b28c20550025b,0xe2cbab1e25b5b214,0xe25b20e5b0e25b71,0x116b44b4a3342140,0x1410b44b414843b4,0x11fc3b110151011d,0x43b3bcb170e13b3b,0x410e4b9ccbcb1141,0xb0a04141e1413b3b,0xea4b05b0aa1df9b4,0x6b666baa5b0e35b0,0x992b2281b1b85b5b,0xe5cb005b5b0772b,0x14413b8c8c3b005b,0xcbcbacac775b5b22,0xcb225bac4e5b2772,0x640b44b4cb5b5bcb,0x147143b41b4117b4,0x4b5b4117d212b494,0x513b3b41105b10e,0x41e1413b3b0e1411,0x667b0b5b4b0b1141,0x514b3b1b1b3b117b,0xd7d15b4b2b9941e1,0xb5b105b10e4b5b17,0x7d12b2b2e14b0e14,0x4e311715b1e17d17,0x412e50500e464041,0xe490e40e380e480e,0xe56b504fe39b1df0,0xb6b76b1e46b41e83,0xf41e81e484be585e,0x531df0b0b552e401,0xb1d0a33a550b40b4,0xb78000b0e50b000,0xb0b6c9f63e0b70b8,0x413b0b1b0b70b3d7,0x71e0ba5f2b992b14,0x9f0b0b33f0b0b70b,0x70b770b0b75c2e74,0xc4245b140b4b0b0b,0x3b43b40550041d03,0x186f6110b15c1e14,0xe13b11b1413d7b1,0x40e79c75c75c2b19,0x13b3b1414113b3b1,0x151004002b554114,0xe52b002b600b222b,0x2b9972b1b2b002b0,0x6f62b2b0b2b0b2b9,0xb1b2b993d7b2b2b9,0x2b5b12b0e42b13b2,0xb977b77b92b0b0b9,0xb92b1b1b1e92b772,0x6eb8beb8b060e92,0xf43f28b263fe0f8b,0xbc7705b575705b77,0x1f21f0e677db8bdb,0xd3d5b49f649f60d1,0xb1e68b68b676bc63,0x8b52f7bcbc75b775,0x10f6653fb1f42f8b,0x5b75b6d0e76d734f,0x7bcbc7bc8b776677,0xe611f21f76d666d,0x371df5b3c334661f,0xb5b0a33a335b45b4,0xfb7788c8c8055005,0x3b0b0b7b667b775b,0xe95b2b14413b1b1b,0xb70b5b5ba9f2b5b0,0xf5c7ca2f3e5b5c70,0x41cf1475b7fb5ba2,0x4246b43c4a33430e,0xb16141e14843b43c,0x91e13b11b15b1717,0x14113b3b82f2b119,0xdf9ccb3c44fcb5c,0xb3b143b3b42f9c6b,0x494f2b2b33411413,0xbfa2b0e32ba1314a,0xb85b222b6b2b62b7,0x2b62b0e92b9982b1,0xb2b1b2b5b2b72b7b,0x92b93f12b0e42b13,0xb0b0b1b0b77b0b8d,0xf7b7b0df7b1e92bc,0x92b92b1b1bdcdc34,0xb424220b0040e,0xe50b000b5b0a33a,0xe0b70b80b8c8000b,0xf1b0b0b5b0b7b662,0x2b14413b3b0b0b56,0xb64f70b5b0b2b99,0xb0b5c5ba2f2e5b1e,0x5b0b0b5b0b31f7c0,0x33430e4da1df140b,0x43b43c4246b43c4a,0x5b1717b16141e148,0x2e13b3b1166f1b11,0xb0e143b0b2b0e19,0x4b0df9c0b0b83f0b,0xb14413b3b1452f9c,0xb0e430b411413b0,0xb43c43c42c43c1e4,0xb660b440b0e43b43,0x3b0b1b0b5b0b70b7,0xb2b990b9110b1441,0x2b0b74f2b0b443b0,0xb43b3b43fcde4fcd,0x2f2b2b0b0e43b0b3,0x84f0b2b12b32b338,0xc2b5c2b74f0b32b3,0x2b1c82b5c2b5c2b5,0x2b5c2b5c2b3e981c,0x1c2b1c3b2b5c2b5c,0x4fcb2ba3fcb12b3b,0xb8d5c0b5c8d0b15,0x5c0b5c33f0b62f5c,0xb83f0b1cf3f0bf3f,0xc53f4e8d44f5c0bc,0xc5ccbcb5c1c8d8d1,0xb5c1c1cf3ff3f1c1,0x5ccbf3fcb1c5ccbc,0x1a1334332b4a4f3f,0xb2b62baa2b0e32ba,0xb9982b1b85b222b6,0x2b72b7b2b62b0e92,0xe42b13b2b1b2b5b,0xb77b0b92b15f12b,0xd7b2b2e9cb0b0b1b,0xdcdc2b992bb1f7b8,0x2b992b1b1b2b992b,0xa0b40b331e42e92b,0x843b43c4246b43c4,0xb0b443b0b440b0e4,0xb7b660b2b0b84f2,0x4413b0b1b0b5b0b7,0xcd1990b982f2b0b1,0xb43b3b63fcd5b0df,0x3c4240b0e43b0b3,0xb43b40550714045b,0x415c5b10b5c1e143,0x1411e5b17b615b5c,0xe13b3b1176f1b114,0xb140e143b3b2b190,0x5b03c43c411413b3,0xb43b1e4700457404,0xb5b0b5c0b5b0e43,0x1e5b67b67b5b5c0b,0x9114413b1b1b3b44,0x3b42b2b443b3b2b9,0x2b600b222b70e40e,0xb0101554552b0040,0x972b1b2b002b0e52,0xb0b2b0b0b2b92b9,0x77b77b2b7b62b92b,0x2bb9f1b2b2b0e92b,0x712b0e42b13b3b2b,0x2b1b1b2b1e97792b,0xb43c43c4240e92b9,0x3b43b40747551e4e,0x5c5c0b70e0b4b0e4,0x767b63d77b0e77c7,0xb2b2b443b3b44c1f,0x1992b14413b1b1b3,0x1d0a33a70e40e3b4,0x334337474055001d,0x4b7787785b1df73c,0x70b64f70ba5f5c4b,0x70f7762f75c0e75b,0x73f767b63d77b0e7,0x173b1b1b3b770b0b,0x7946f2b71447436f,0xde474b74b1e72b99,0xbfb0bfb0b1413141,0x13b0b3b0bfb0b4b0,0x70df9c9c2e1f2f1e,0x1e3b11f8b9c4b4b7,0x40e13b9e13e3b5e1,0xb47b4640b40b43e1,0xb19143b41b45b44,0x770df7b2b992b10b,0x2b992b17b6121f7b,0x12b992b15b713b3b,0x9112b992b1413b1b,0xe4640414e30e1441,0xe480e40454540400,0xfe310e490e40e380,0x66b225a0df6b6b06,0x2881e962e41e8d9f,0x2e429291e45b4828,0xa43431e491e41e98,0xe412e50500e46404,0x400e40e580e41b0,0x21b23b1e52627b14,0xe57b529291e4e9f4,0x1e91e47b461b67b3,0xe41e91b2e4be53b5,0xe3b3f6b4e2323491,0xe2922bbf5e28220,0xa3e382e305e31d33,0xc6b0c6b1e83e26b2,0x5e89e2820b6b70b0,0x20a92090a20b770b,0xba20e32d7baa20ea,0x9aa2ccfa2aa2aa21,0xaa2a201ea1d1ea92,0x72c70e31ea82ea00,0x5b95f5b87780e722,0x78272880b770ba5f,0x878878782720b272,0x3e033f0b0e70b0b8,0xe54553b2e5052e05,0xb728c27730033e04,0x809fe02725c2fb24,0x4b78c4b0b2e05008,0xe053e05c4b74b1e7,0xe00e593e572e5053,0xb720b20b0b30033,0x809fe020b20b20b2,0x71e0b1e750072e08,0xd7b0b6cc1df66e0b,0x1153b0b1b0b4b0b0,0x10b50b5bb1df0b0b,0x2b0b0e90b2b1440e,0x70b4b1e0bbd4b1df,0xd00e4bbd0b0b3a3a,0xb50500b04b70b01,0xb70b8780b0b4b4b5,0xe0b4b0b0b4b0b4,0x80ea1b0ea00303be,0x5a3a32521a4a4a1a,0x2aa2a2a72a2aa9e0,0xb1e75e0707fe072a,0xe10b770b0b1e70,0x80ea1b0ea003038e,0xfa9a90ea113a3211,0xb0df2a2aa9e02b1d,0xb6f2a2aa11a211f,0x1001b4f6e010019e,0xb5b5b0b1abfc11e0,0x5353550500b15b10,0xe50e082e51e050e0,0xe040022ae05000b2,0x1e7fb78c7be09e2a,0xa1df9b21215c77fb,0xe23323a22aa2121e,0x1b0e22d6b22acf60,0x7cf2b2299225b282,0x773b055001d1d027,0x3c73e25b2214413b,0x270c0c0e20c270e2,0xe130e15c0e7cb1e,0xe100e100e100e1a,0xe143e180e11b0e10,0x1e71e11e7075e050,0x1e176e00e10119e0,0x2e11e7171e11e010,0xe582e502e5051e37,0x76beb446b1e8de35,0x474d6f2e8448eb6b,0x1e050e0535355050,0xae052e05b2e582e5,0xc7be09e26e023e02,0x5b0b21155e0b8c78,0xcf0c0e2332112525,0x4182ab0e24d6b223,0x550066020b0b214,0x22770b0b8c1b0b0b,0x20b0e20b222b992b,0xe2ab0b0c0e20c20b,0x20a03353305250b1,0xb22bcf622a220e32,0x5b25b2821b0e22d6,0x2b0e52002b602992,0xb2bcb2b72b1b2b00,0x91e20b0b3e20b224,0xb991e272b90e27b2,0xb2b0b2b0b2b2b992,0x90d7b2b2bdc1df62,0x2b01153b2b1b2b9,0x12b45b42b0e10545,0x7b20b22b0b0b92b1,0xb72b92b0604b7b4b,0xe92b502b052b504,0x92b991b1b2b71b2b,0x2e502e5051e32b2e,0x6b1e89e382e35e58,0xa2b5e91e81e966b6,0xb82bde0a0b32b30b,0x42b4711871b2b1b5,0x70b5c0b00b5e02e1,0xb0b0b07f2b10bcb1,0x11c8e010019e02b5,0xdf2b17cb13e0100,0x22b117112b5b770c,0x1eab26b4e202eb20,0x1e21e0c4b0c0c4b,0x270e2db0e2025252,0xb7f1e238f61e24d2,0xf271f7e2ab2e2baf,0xabab4b9e2ab2e225,0x42f4b17f4b1eab4b,0x26b20c4e202eb202,0xe21e60c60c676ab6,0xe2db0e202525201,0xd2287f0e218f0e27,0x267e227f22ab7e22,0xf7667ab7ab79e2ab,0xeceb0c04b34f6637,0xd4d0c0c220ceb4b0,0xbec0c4babec0cab4,0x5d60f6c0cec0cec4,0xf4f74b04b525204b,0x4fabdb4b48fdb7af,0x57f35f4b0e2b0f7f,0xfab1e26af47f64b6,0x6c67f22d1f2ab2d1,0x7f26c245f6c2260f,0x24bd1f2ab2d1fab2,0xabf4f4b2ec2ec24b,0x5f4bf4fabf4fab4b,0xc06eb0c0652f4b5,0x60df0c2f60df26eb,0x60c6760c62d2d5bf,0x705b525205b4e60c,0x35f6c77db6cdbbc7,0xaf3afe0f6c28f97f,0xbcabbc2727272e24,0x62225f26c245f6c2,0xdf272d60df7220e,0x7bc7262725b25bd6,0x7f665f7ab66ab7bc,0x5bbd6bd653fb1f6a,0x6ebbd0676bc60d0d,0x5b1e64b6bd6eb4b0,0x5f4b7bcbc75b4b4b,0x4b24b22fa1f2c7f3,0x37f6665f4b81fd7f,0xc60df4b74bc60df7,0x1e4b54b04b54b04b,0x4b77dbbc74b4b667,0x667bc4b7bcbc4bdb,0xe7f63d11f21f0e67,0xb26b2e211f21f0e6,0x202021e8bab8bab8,0xc8b0c8beb2eb200e,0x6e2ab9e267f7e20,0xbab1e25252025202,0x1eabdb2e272ab8b8,0xf28b90f8bd7f25d2,0x29e6264e260e2da,0x272e2eb26200e202,0x252020ae275e267e,0x2e2721e61e752520,0x62d9f2e2f7f21e67,0xe6060ae67b3e62,0xf8b8b55f5e7eb0e6,0xaaf69af2e6a7f617,0x2e67e75af620e626,0x72e6763e75606560,0x1e63d3e6e7f672e6,0x61e804c00e5001e3,0x50580de31e64c64c,0x6faf5e8505050505,0xc4c24c2061e373f6,0xe64c4460e84c8804,0xd2441d828288de31,0x46458f2e84482621,0xc604c00e5004c226,0xb05501e600464c64,0x6268f2441bf2db23,0x5050505055053b02,0x642bf7663b3b443b,0x804c4c24c2061e34,0x31e94c64c60e84c8,0x292925b25b2828de,0xe5004c2265e91e8,0x4c64c64c64c604c0,0x78f21b270550e099,0x5505dc02929202f2,0xe91b71b750505050,0x4c64c4c064c64c65,0x4464c4c64c4c604c,0xb1b3b5b775b1e94c,0x3b1e988f4498f3b1,0x97445b3b3b1b1b3b,0x942e93b91b443b1e,0xb0b0b7b667b4b4b4,0xdffb5b1133b1b1b3,0xb1440e15b35b3db1,0xb0b4b0b5b5b2b992,0xb5b05b01e5b3a3a4,0xc8505b05fb50e1f5,0xb5bfb77fb31ffb88,0x99a0e379522fb775,0x5b81b1b8aa6b666b,0xa5b0aa39235c5bcb,0x9ba7a9baa2a200a0,0xa9b0ea7a5ba229ba,0xbcb1c2e5b2a729ba,0x5125c5b5bab2b2b5,0xb8116bec4b6ba334,0x10bbb4b0b1e18ec4,0xcfc2e120e1011d1a,0x15b0e1970dfab11f,0xa0e12970df0ea4bf,0x4b4bb90df4b2c3bf,0xa1df33bb4b114bec,0x2e382e37337b2e36,0xa6ba9ba1e3990e3a,0x4a49ba88a88a9b22,0x226a0df6b6b0e39b,0x6bcb6b1e825f0c6b,0x828288cb6b9b6b3c,0xb7e829b2cb2cb23c,0x2244fcb9ba8f9bc,0xe02121772101026,0x20b2721b20020e52,0x3232ba1df2b22992,0xc6b2cbcb1e2ab22,0x29b0c0c0e20c0c6b,0x188ababc8fab20f8,0xbab29b0e2ab22144,0x1b15b1717b16141a,0x1ecf9b11991e13b1,0xb414113b3bda1df4,0x3b8f4a9b9ba8f9b9,0x17f9c1a0df9c3434,0xb3b88f4fd446b46b,0x4483b3b4124420f3,0x9a4a9b114140e13b,0x25b6b666b9339b39,0xe99b3aa81b1b85b2,0x4ba9ba9b0ea339b0,0xea9b11a9ba9ba9ba,0x9b2ea9ba9b9bafb1,0xc3af2c79f2caa9ba,0xbcb9b2b9bcbcb0e1,0x60e190e130e154f2,0xb0e100e150e100e1,0xba331e144e180e11,0xfbafbafba4bafbaf,0xf9c9cfbafba1a1e1,0xf9c4afbd9c4b4b79,0xb9b9bcb1e1ac9c79,0xac4beb0df4bacacc,0xdf1e14b9b4bcb1e1,0xf4e1cb9b9bcb1d80,0x4338ae3a91df3315,0xb6ba870df6baa2e3,0xbf8e8f8a3bf1e2a6,0xb9a90ba0e30e8ac,0xf0c6b22870df6b6b,0xb0bfb6bcb6b1e827,0xcb2fb8282880b6bb,0xfbbb0b5e82bb20b2,0xf5b2113025b0220b,0x20e5201123233b1d,0xb5b214413b28c200,0x2e23b6f5b2323225,0x5b66b66b71e2fbab,0x9bf1b5b820e5b0e2,0x5b2b992b22885b1b,0x230302600e25b0e2,0x20e520e0235355,0x20b92cb2cb2721b2,0xb0b2e2372b23232,0xe27b2b6b62b991e2,0x2babf1b2b82992b0,0xe272272b72b882b,0xb2b62b0e92b92b29,0xb2b1b2b5b2b4b2b7,0x1a34385f2b2b1133,0xb112b47b1df42b0e,0xb3a0b1b0b77b0b92,0x92bfb0b303f2ba32,0x2b37f7b890df7b0e,0xb22bdcdc2b92b6b6,0x91b1b2b81b892b25,0x4fe32b1e92b992b,0xaf66b222a0df6b6b,0x82881e96446b1e85,0x9844829292445b82,0x30b344a910b4942e,0xbb220b6b0bbb0ba3,0xdd1dd1a4e180bbb8,0xcf06f114bf109f1,0xa0e10b2e106f1c11,0xcdd2c0b1ea0e1a5c,0x4a11bb0bacac47f2,0x2b6bb02baa32b30b,0xbb52b5bb02b0bb6,0x118bb1b2b1bbb82b,0xa5ca5ca2e142b4bb,0x1acb11ca5ca5ca5c,0xc6af4edd2baa0baa,0xb2b1cbcb11cdddd1,0xc06f06f1c1c2bbbb,0xbbbbb2b1cbcb11c1,0xbbbba2f2b1cbcb12,0xe12b11bb112ba2f,0xe100e100e150e13,0xe180e11b0e130e10,0x1e25e0191df0e193,0xe10119e01e2121e1,0x1e11e0101e126e00,0x232521e1ab5b5bab,0x1b0e232e036e0523,0x2ce01242421280e2,0xb7cb77e0209fe0be,0xe0b2b772b2b772ba,0xf1b0b0b5b0b7b660,0x2110ad3b0b0b3c1d,0x2b1440e1200b020b,0xb19f4b0b5b0b2b99,0xb05b01e5b3a3a0b0,0x50b50500b0e1f5b0,0x1f0b88c80b0bfb5b,0xe0b5b0b0b70b31f3,0x35e084e03031e00,0x719f5e89e39e03e3,0x502a0e2020e564f7,0x210e2a0e2a232e53,0x2a20232320212424,0xb51e2a6e2a23e51e,0xb1eeb7ebeb73e5e,0x8c78c79e55b50b77,0x20e10b770b0b770b,0x2a232e53502a0e20,0x2a21132321122a0e,0x1e23e51e2a0e290e,0x73e5eb51e2112211,0xb770b1ebeb17ebeb,0xc11e515511e5ab50,0x110b1710b770b178,0x51e1001e14c61e1a,0x4c1df1b1e1001e15,0xe19ea94f2e1881e1,0xb4b470df2c2c1ea1,0xc470df1c35fbd2c4,0x1c2bbbbb2b1e11c2,0x1e11c4bcb0df4b1c,0xbbb2b1e12bbb4b2b,0xa4a9a990ea3e12bb,0xa1df1b3ea7aa7b2e,0xcea9a90ea0e31ea7,0xc0e3aa4a5cf40ea8,0xf5f2c2cf5ff5f2c2,0xcbcb2c82cf5f845f,0x70df880bbbbb0b3c,0x3ccbcb3c88a70dfa,0x883c8cb80bbbbb0b,0xbbb29fbb0b0b88bb,0xb10106600b0b83f0,0x550e00b10b170b0,0x22770b0bfc1b0b0b,0xac0e0b3a3a2b992b,0xb6bec0e0b20bcb2,0xf0b8bb0b0c0b1eec,0x441880b0b2cf1c0d,0xb0b20b0b2acac221,0x2123e1eb10c121a,0xf170e177118c8c11,0x2a0e122a3430e209,0x24d26b22990df22c,0x112ab11361df20c2,0xbb20b1e12ab28bb2,0x3b110151011d1412,0x1f8f40e13b3b118c,0xb34320e1423bcb17,0x444d46b140e20c2c,0xe140e123b1bf40c,0x1a14bb40b413b448,0x11b1b115b1717b16,0xca94f0b10b5e1771,0x3430ea0b1ea0e1a5,0xb57f2ca90df2c30b,0x70df0e0b6bbb0e0,0x8bb0b2bb20b070df,0x66024b5e10b8bb,0xe1b4b4b004b0e52,0x2121bb994b22774b,0x2bbd81df24b15155,0x32323a0e2bb24b0e,0x224d26b0cbb0e20c,0x81e20b22ab78f20c,0xbbe9f2414121ab22,0xb115b1717b161412,0xe192e13b3b111b1,0x114143b3b1cf41bb,0x43a4abbbb29fbbbb,0xb55f9ce90df9c343,0xb98f4740df444d46,0x483b3b41244ec3b3,0xe1a1e14141e13b4,0xc0e18c0e1fc0e1db,0xcf0e11b3e18811f,0x8f2ea2e1a100faea,0xbd2c4b4be5f2c2ce,0x1e1e5f2ce5f2c7af,0x1df591df0bbbbb0b,0xb1e11af4bf9f4b69,0xbbbb0b1e10bbb4b0,0x6b1e1ebf305fe10b,0x67f8b6b22c90df6b,0x8b6b3e30e14111e8,0x3141e18282888b6b,0x830e141123c2cb3e,0x30e14113111e81e3,0xea6a0a0e41e34cf,0xea1b0ea0a5a5a0a0,0xa3a3a1a1a1e41a80,0xf3ea1e4a3baea94f,0x2c2ce4fe4f2c2c7b,0xc3b2ce4f3b77fe4f,0xb3b0bbbbb0b3c442,0xc3b3bc70dfc70df3,0x43b0bbbbb0b3c443,0xb0b3b3bbb3b0b3b4,0xe130e130e14bb40,0x1e100e150e100e16,0x143e1881e15c1df8,0xe30e13119e394f0e,0xc6b22ab0df6b6b1,0xb6bbb6b1e11e887f,0x2bb2cb1e1828288c,0xe093f2e11e8181e1,0xea1b0ea00303019,0xa9a90ea1254541a8,0xa3b2a2aa9e0881df,0x7fe08bf2a2aa21e4,0x443b1e0c6f2e03b0,0x44b40b0b3b5b0b3b,0xe53502a0e2020e5,0x40412e2a2e2a2351,0x1e2a0e290e2a2120,0xe2a221e42e2a23e5,0xb3bebeb3b3e5eb51,0xe53b50b770beb44e,0x70b3b443b5e56cf2,0x5b5b0774740b0b3b,0x5ba6b1df5b9b11a0,0xb8c8c3b0550115ba,0x35b3a5b5b2214413,0x31f5c75c75b3a5ba,0x5b66b66b27723c3c,0x885b1b8cf1b5b85e,0x7f2b5b0e95b2b22,0x5b5bab25bcb2ac5b,0x235300a02b60995c,0xb002b0e52b030355,0x22cb2bcb2b72b1b2,0xb3a2ba32b3a7b0b,0x992cb0b0b1b0b0b7,0x2b77b77b2b6b62b2,0x82b2b9cf1b2b80e9,0x20e92772272b72b8,0x2aeba9ba2a2b992b,0xa9ba7a7a02a2552a,0x9223232a2e2a224b,0x6b0e22c2a0e2aa23,0x2722461df26222d2,0xcb25c21b2822bcb2,0xb62b995c0e739232,0xb1b2b5b2b4b2b7b2,0xe1344a32b311a3b2,0x2b112b48b1df42b0,0x2b3a0b1b0b77b0b9,0xb2b0e9cb0b3a2ba3,0x6b62b65f7b690df7,0x81b825b22bdcdc2b,0x8d92b0e92b1b1b2b,0x9ba9ba8b0ea2b1e9,0x9b441ea3ba9ba9ba,0xa9ba9b9ba9ba19ba,0x9ba39b3939a99b2e,0x6b97f2c570df2caa,0xc661df9b66b62d9b,0x1b8cb1c25b25b1c1,0xbcb9b2baa9bcb1b8,0x27339b0e99b3a3f2,0xb00cb0e52001d1d0,0x2552a2a14413b773,0x71e25b226bf29b55,0xc272232323a0e2cb,0x6222d26b0ccb0e20,0xb2281e2cb22768f2,0xe92922bcb725b771,0x3b75b775b7b667b0,0x9bbb9b1bb3b71b1b,0x7b7b667b7b9dbf91,0xfbb71e1b75b1e75b,0x930e9a8f9bbb9b29,0x7b60a0df7b7b3939,0xb67b61b67ba7f67b,0xbdc71b1bdc73e967,0x1b771b771e975b75,0x1da1d9ba98d2e989,0xa88a35b307220a6b,0x76b6b0e39ba9ba88,0x82e32d37b3776b22,0x6b76b5c6ba5f6b1e,0x2727278282883a37,0x395e3dcf3381e327,0x6a0a0e162f2e77e8,0xb0ea0a5a5a0a00ea,0x939113a3a1180ea1,0x2ea7aa7b2ea3940e,0x7b3e911aa110ea1b,0x8af67b7b6ba0df7b,0xc71e917b6161b67b,0x1e915b71dc71b1bd,0x72f919911e9171b1,0xea1b0ea00303be0,0x25259391a4a4a1a8,0x2aa72aa1b2aade03,0xe92995bf2aa9a1df,0xb796e0dc07fe0920,0x1ba5e05e9ab91b71,0xe9b71dfa8a1dfa7a,0xb71b75e0dc07fe01,0x2020e55e94c0df91,0xe2a232e53502a0e,0x2023212424210e2a,0x2a1e23e51e2a2320,0x67b3e57b5295e2a2,0x5dc51e967b67b61b,0x45e91b71b71e596e,0x5a5a0a00ea6a0a0e,0x1e41a80ea1b0ea0a,0xea60ea3910e9391a,0xb0ea5b0ea70ea7b0,0x9b8fa1e4aa3b0ea1,0x7b7b6670df7b7b5e,0x96447b61b67b9af6,0x5b3b3b1b1b3b3b1e,0x93b91b443b1e9744,0xa5ba7a7ba6a4942e,0x7b1e9b8f44a3ba1b,0xaaf67b7b6670df7b,0x3b1e96447b61b67b,0x97445b3b3b1b1b3b,0x942e93b91b443b1e,0xb2fb2f6b1331de34,0xe8f61df22091df6b,0xb2f6b6b182fecf11,0xb2f11e8baf0c6b22,0x1113f2182828816b,0xb5e3133102fe3188,0x5202b06b62b69b02,0x42b49b115e809b52,0xc6b22b2f6b6b2e1,0x6b2b16bcb11e8b7f,0x88b2f2b6b6bb2f9b,0xba1df2b1cb218282,0x5e818812250f9b22,0xe182f2b11ecf9b11,0x30e1311be3113130,0xe100e100e100e11e,0xe193e180e180e100,0xe10119e0271df0,0xe81e11e0101e186e,0xce307e306e31e11,0x5b42b45b12b5e8de,0x7e87e0809fe00e31,0x21231a9f2b75b72b,0x20c16b8b1e140e12,0x411d41d04040410e,0xe188117c1df3b11,0xe1423bcb19b1e6f4,0x13b443b545050400,0xb23b1e11e04745c4,0xcb1e56cf5141e123,0x101e11e0101e1272,0x52e13b4e11e054e0,0x3b1e53b5145e1f6f,0xeb1e50e14110111e,0x55b511a130e12eb2,0x12725b1e128c271e,0xeb73e5eb5110160e,0x1eb77eb1eb1e17eb,0xc1df1b1e100e150e,0xb500e143e1881e18,0x1e11e50e15111e55,0x2fe35b2e11e717,0xdf2e84485e0809fe,0xb2b0b0b2b45b40b1,0xb62b2b920b22b0b0,0x2b2b06077b77b2b7,0x2b9c1df1b2b2b0e9,0x4052b5110ad3b2b,0x92b112b4742b0e15,0xb0e9502b052b5077,0xe92b1b1b2b71b2b2,0xb0e232322b1e92b0,0xe20c8b6b8b6b1e2c,0x9b0ccb1d26020200,0x8cbcbac1dfabcb82,0x2733033202014418,0x22525050202ab227,0xb20babcb1b22729b,0x807fe002fe32922,0xb520b20b5e91e85e,0xb32a0b32a2b1e50,0xb27cf2b10b2120b2,0x76702b3e5eb5270,0xeb2b1ebeb11e762b,0x570e500e5052b0e7,0xb1b782b3e515511e,0x73e142b4711871b2,0x2b117112b1e72b17,0xa110130e11e52a2a,0xa2ccfa1a1e172a27,0x160e13e5eb5bbf2,0xeb1eb1e17ebeb711,0xb4f5110130e1eb77,0xb0e11e50e15111e5,0x31df0e193e180e11,0xe52a2a1e11e71e14,0xa2a2a2a320a320a1,0x2b3e5eb52aa2aa2,0x2b1eeb1e762b0767,0x5350535052b0e7eb,0x871b2b1b782bbe57,0x1e70e51742b4712b,0xe74b1df2b2b1e72b,0x83113130e17e32b0,0x1e3dcf30e13111e3,0xe8110160e13e56b5,0xe1eb6b76b16b1e11,0xe15111e585110150,0x1e1bc1df81e11e50,0x81e10af0e193e188,0x50efe336f2e11e81,0x62b06b6702b3e56b,0x76b2beb6beb6b1e8,0x80e500e5052b6b6b,0x1742b4712b5e8be5,0x46f2b0e72b7e80e3,0xb4b0b19f4b0bbdfb,0xe4bbd773a3a774b5,0xfaf4b67b60d4b7b0,0xb504b70b0b4b01d0,0xb3b1b1b3b504b054,0x1314f4b4b34b3114,0x92b101f44b4114b1,0x4b71e4b74b8782b9,0xe10b0e1fb0b4b4b7,0x7f9c790df9c2b2b4,0xb67b60e0b16bfd1c,0xe0b17d211c1c0b0,0x17d187d10e0b5b4b,0xb1a0b0e10b3b1b0b,0xa314992b110b2e10,0x9cd90df9c0e140e1,0x440d47b16b8b1d7f,0x5b17c213b3b58f46,0xb1d6f44b440b1df4,0xf40e11b443b14183,0xb4942b1141414105,0xfb0b4b0b17d21fb4,0x4b7b1eb7d10e4b9c,0xe14b70bf4b67b60d,0x1717712b2b4e14b0,0x7104b0e11b3b1b3b,0x17d214992b1172e1,0x1d10e4b9cfb440b,0xb2bf46440d47b141,0xb3b1e140e10513b3,0x5b40e11b443b1413,0x7b4942b114414141,0x1b3b5b4b4b5b7b66,0x4142e132f1e13b1b,0x7b7b6f90df7b7b3e,0x4145e161b67be7f6,0xe13b3b1b1b3b3b3e,0xe13b1e11e40e143,0x11a6f42e11e40e14,0xa130e171b1b75e04,0x10100e19e01e93e1,0x100e1dc6e00e101e,0x811b0e11e0103e10,0x153e11e90e11b1e1,0xba7ba6a0e191140e,0x130e177a1b7a5ba4,0xdf7b7b3e91a3e1a,0x1b67b75f67b7b60b,0xdc71e93e10160e16,0xe10150e1dc4b1b1b,0x1b1e1811b0e11e93,0x141e1334e11e90e1,0xe11e386e31e190e,0xb1e3930e131e1313,0xf7f66b224a0df6b6,0xe161e10160e11e8,0x10150e18282881e9,0x18180e1292915b3e,0xe193e11e90e181e,0x71e52627b0e19114,0xa0f3e1a130e121b2,0x1b67b3e57b529291,0x1e917b3e10160e16,0x51e10150e11e5dc5,0x1e1811b0e11e50e1,0x40e103e11e90e11b,0x5ba7a7ba6a0e1911,0xe434a2e4a43ba1ba,0xb6ea0df7b7b1e910,0x2e461b67b08f67b7,0x1b3b3b1e96400e40,0x54045402e43b3b1b,0x91b2e4841b2e41e9,0x343414494e41e93b,0x2e43b1b1b3b5e044,0xb11fe01e930e434a,0x4841b2e41e01ae03,0x1e40e01e93b91b2e,0xe52a2a4454541449,0x4043402e4a42a2a1,0x41e3b3e5eb52a2a1,0x77eb6400e402e4eb,0x35414e542e53b5eb,0x2e482e41e5353505,0xb1df2e40e51e3b1b,0xbfc0b5e04490e4a,0xb30ba2b4b440b3b,0x1fe02b0b0b2b32ba,0x3b443b9e012e03b1,0x2b1b2b83b1b5b82b,0xb5414b5412b2b3b7,0x2eb2eb0e0444b442,0x434a2e423b23b1e5,0x3b3e5eb52725b30e,0xb6400e402e4eb41e,0xe518e53b5eb77e,0xb1b2e482e43b43e5,0xe402e45b40e51e3,0x1fe07e3101fe3041,0x2e482e41e01ae081,0xe4cb1df2e40e32e8,0xfbafbafbafba4490,0x8ffb4439fa3bafba,0xa0baa32baa30b1ad,0xeded3bcaf4eed2ba,0xbb6bb02bfb44fb3b,0xed2bbbedbb2b62b0,0xfb3b3b16f16f3b3b,0x52b0bb5bb02bfb44,0x2b80fbbbb1b1df2b,0x83b1bbb82b3b443b,0xf2b3b16fbb2b1b2b,0x442b341fb3412b16,0xe3415e34ae32e4fb,0x8b6b229b0df6b6bb,0x6400e402e41e818f,0xe48282888b6b8b6b,0x842bb2cb54045402,0xdf40e32e82e482e4,0x4410e485f2e47b1,0x4543452e4241e25e,0x26e04c40afe01e21,0x41030e0303044e0,0x1e3b1b2e482e41e,0x4490e40c1df2e40e,0xb6b3e318e34cfae3,0x8daf0c6b223a0df6,0x6b69b02b5c446b1e,0x82882b6b9b2b62b0,0x209b5202b2445c82,0x12bce844829b22b5,0x3449b442b4419b44,0xba9ba9ba9ba8ba0e,0x9493e45cf4a43ba3,0xd7c9ba9ba410e434,0x8f8bcd7c8b570dfc,0x400e40402e41e3b2,0x3e3b8b9b8bcb4c46,0x9b9bcb54045402e4,0x3b1b2e482e43b4cb,0xe432e48b1df1e43e,0x20b1e520b20b3410,0xa0b32a2b2440b20b,0x3e5eb5220b222b32,0x702beb44eb3b773b,0x52b0e7eb2b62b076,0xb3e51500e506e53b,0x2b83b1b782b3b443,0x12b2b3b3b73b2b1b,0xe5447442b041704,0xe434a2e41e3b5e0,0xb6e04c40afe01e73,0x482e43b41e01ae03,0x2e4740e03e3b1b2e,0x311e386e35410e45,0x8b0df6b6b1e39313,0x16b611e838f66b22,0x2915b218282881e9,0x67b91911e9188129,0x71b1b775b775b7b6,0xdf7b7b1e91cbcb17,0xb67beaf67b7b68a0,0xb1bdc71e917b6161,0x1b711e915b71dc71,0x9e25e091911e9177,0xc1df7e25e0207fe0,0x8a8a8a8a56f1b1b3,0xfa1a8100f8a800fa,0xfd1ffccbf8a87a1d,0xdb48fdbd1f8cdbe5,0x1bbc1fcdb1db1b1b,0xc1b1bfa1df8cdb1b,0x1b1bfc1fc8c12af8,0xf11b11e1b181b18c,0xdf1b1b291df5e066,0x8cf1f0f7c1df1471,0x10011dae09bf1b1b,0x1b11e0100141f6e0,0x76f11b11e1b141f,0x571df1b1b391df5e,0xcfc8f12fac1df2cf,0xae01dae0abf1b1b9,0x24f1b6c1df5e092f,0x1b92f1b1b92f1b1b,0xe02ab9f1b1b9c1df,0x2a2a2a2a2a2a0550,0xc64c64c000e504c0,0x5055051d02e64c64,0x7667db7db7505050,0x2624cc9f66cc1df,0xcf1d2f212db27055,0x64c000e504c0262a,0x5051d01e6106164c,0x6717db1505010515,0x5502624c86f16176,0xcf2e2f23cf2db270,0x64c000e504c0262b,0x1d0e00e64c64c64c,0x7db7505050505505,0x96f66dc1df7667db,0xe85e0807fe002fe3,0x5e91]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 185 = stop_d_8.length := by decide +kernel
def stop_d_9:=[[w107,w0,w2,w1,w3,w4,w5],[w74,w0,w2,w1,w3,w4,w5],[w67,w0,w2,w1,w3,w4,w5],[w23,w0,w2,w1,w3,w4,w5],[w6,w0,w2,w1,w3,w4,w5],[w11,w0,w2,w1,w3,w4,w5],[w31,w0,w2,w1,w3,w4,w5],[w21,w0,w2,w1,w3,w4,w5],[w77,w0,w2,w1,w3,w4,w5],[w8,w0,w1,w3,w4,w5],[w42,w0,w2,w1,w3,w4,w5],[w27,w0,w2,w1,w3,w4,w5],[w25,w0,w2,w1,w3,w4,w5],[w10,w0,w2,w1,w3,w4,w5],[w14,w0,w2,w1,w3,w4,w5],[w12,w0,w2,w1,w3,w4,w5],[w0,w2,w32,w1,w3,w4,w5],[w0,w2,w51,w1,w3,w4,w5],[w0,w2,w1,w46,w3,w4,w5],[w0,w2,w1,w3,w17,w4,w5],[w0,w2,w1,w3,w4,w40,w5],[w0,w2,w1,w3,w4,w38,w5],[w0,w2,w1,w3,w4,w5,w239],[w0,w2,w1,w3,w4,w5,w150],[w0,w2,w1,w3,w4,w5,w34]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 185) (nx := stop_x_8) (decHints stop_P 2183 [0x90900e94c9092d99,0xe9b80df0e909595,0xe30cf0e919f0e98,0x3a73a37a3a3a3a3a,0x80df7b7b91e3993a,0xb81b6850f67b7b64,0x881b1b881e967b67,0x91b81b81e975b75b,0x30dcf31e010f6e98,0xa60dfbe04bf3bf00,0xf0e0091df0e080e0,0x1f71b1b75e050094,0xfe01e9d0f80f90f6,0xf91b71b797e0dc09,0xdf93139915e9a60d,0x590109914c901f61,0x1df980df0e910951,0xe90d919d80e91d9,0xb1b75b775b7b667b,0xb7b1e91e0f81f171,0xb60f67b7b6380df7,0xdc71e917b6161b67,0x11e915b71dc71b1b,0x71f1e911e91771b7,0x4c44c5d044df0fa9,0x40d2f545f2f0405d,0x40e388d3f4d3f3b8,0x91df22f94903f91f,0xfa3a3a3a3a3a3a5,0xf4e5d3a3aa0f1e3f,0x2e5d445d85d5d802,0xf4412f88d3fd3f88,0x48c2f80f32fe2ff1,0xf4a1fd3f8d3f83b4,0xbe0faf03030e04e0,0x90e050080e0c80df,0xcfc3b5e0291df0e0,0x5b23f01f4424f3bf,0xf3e03b09fe014f5b,0xb5b3b3b443b1e013,0x4f91f445b433ffc3,0x3d04361df44f3436,0x545a3f0403d4c44c,0xb51f451f3b84074f,0xe3d0d62f72f99483,0xf3b63f52f84fc1f1,0xf11f4473f3b51f51,0xe3d21f10f9954f15,0x443d3b3d3d3bb1f4,0xf51f3b3b3d993d3d,0x3f43f4483f3b3b51,0xf3b451f43b53f999,0x72f51f3b993b3b51,0xc552e0971f99462f,0xe50e3cc05055acf4,0x1df0e580e5a80df0,0xf0e590e59bf0e519,0x1e3003ebaeb30ab,0xa346fa3a3a73a37a,0xeb0505005eb036f3,0x580eb070eb0eb080,0x566f0550556f0550,0x76f78788c88c8550,0x1e7f531355152f77,0x5cc05051bcf4c550,0x18551960df5510e,0xeb208bf55195510,0xf2128c2700e586f0,0x5005eb027296f1f1,0xeb10ebeb170eb050,0x15505960df0eb070,0x78c1505013f00550,0x3530e543f1711e71,0x55ccf4c5500d7f5,0x80e5b60df3e5cc05,0xb71df0e5391df0e5,0x700e5a6f00eb21e0,0x20af2c2f2f9f28c2,0x70eb0505005eb029,0xebeb0eb90eb0eb0,0x50050505505b60df,0x6f79978c78c79005,0xccc0eb0eb053f99b,0xeb0eb0eb0eb0eb0c,0xc3fc3fb0f0550eb0,0xf1af02ff6fc6fb0f,0x5b0f02af50f07fd6,0xb0f50505050b0f50,0xfc3fb0fc3fb0fc3f,0x1f60f25fe6fc3fb0,0x80e303300e303e3b,0x5bf0e329f0e380e3,0x7e303b8f0e390e3,0xf5e85e0807fe09e3,0xc3310e363f5b5b47,0x3310331533103314,0xcf90e314d3183318,0x6e3571dfa8f0e315,0x345f3a0f2e311e38,0xf0c6b22c5f6b6b1e,0x5f6b16bc5f11e81a,0x1f21828288c5f6bc,0xe818812d0f257f10,0xe34c3e311f155f11,0xe380e300e350e300,0x1df0e3691df0e380,0x36f5e3b3f32d3346,0xb6b97e377f3382e3,0x1e82af0c6b22b3f6,0x3f996bb3f6bb3f6b,0xf214f287f828288b,0x9997f8992e829265,0xf1e00e35e050021f,0xe09d81e06cf580d,0xe090e0aaf0e02cf,0xc7f033030300baf,0x3a3a3a3a3a3a330,0x6f2e086f2e0807fe,0xb7ffc85b8fc8fc8a,0xd015df0fac1f5b5b,0x15caf0104d4c14c4,0xfeaf00f81035f5,0x319d800f800f17cf,0xaf8af919daf75f13,0x3a300fa3a3a3a3a9,0xfa31f0fa48f3300f,0x8c6f4e4d77f3a3f7,0x81e4d14d4d184d4d,0x24f18f18800f00f8,0xf1f9f61f28f08f1,0x138f100f800f8180,0xd4ca4c2d0a0e973f,0x8a06af5a51bf0a02,0x75fa88c0fac0fc0f,0x67f7af91fa39f2bf,0x98f3a2d3a32da0e3,0xa3c0fac0f3a346fa,0x330e93345f3a3f7f,0xe2d82d2d8d6f4e2d,0xf88c0fc0f882d992,0x990bf96f23f78f58,0x89988c0f8c0f80af,0x4f15f988f968fc0f,0xe031c9f030011e05,0x141ffcfc41f056f1,0x7f5b5b58f112fc8f,0xe011e01ae012e018,0x80e018cf41f0e014,0x31df00190015019d,0x100d8f0041f2e05,0x5b5b41f141ffc12e,0x9f034e083f15b1fc,0x7fcfc7066f1e030b,0x90bf57fe2fe8f08f,0x9cf92f13fe065f9,0x9f0e04cf0e09d81e,0xe093e092f2e0500d,0x92f9992f7fc7fc71,0xe3eb1e393f996bf7,0x398f6e385e3c7f00,0xcc3035050056b01e,0xeb0808017f34c2e3,0x50580353eb070eb0,0x380e383505050505,0xbf0e334f0e3bbf0e,0xf77dbf5e83390e3c,0xf76fdbfb7f1e0d84,0x4f3ebf75f11ead47,0x8f1a1ff8f13105f0,0xe0de6f4e0d97f996,0xd14c100d4c0d011,0xf013ead0d990d10d,0xffbf151042f5881d,0xead81b6f996bf133,0x9adad10ead1ad180,0xf93d62f72f991ad9,0x8fbe362f72f91909,0xc6b22b5f6b6b8e34,0x3b5f446b1e8f6f0,0x5f6b3af34c2e3cc3,0x4c8f828288b5f6bb,0xf352e3c71df30324,0x838448290f2e8fe9,0x1f4f8f35d32e82e3,0xeb203390e33cf348,0x4418f28c23b05500,0x78f30e535661df52,0xeb0505005eb0272,0xcc500ebeb0eb403b,0xeb0704af54c50055,0xe500d8f0055053b0,0x2e5853b443b50502,0xbf0e073b73b680df,0x5590e5a91df5474f,0xf6b6b4e397e386e3,0xb1e807f66b22280d,0x2e3cc3031e966b66,0xb25b82828827f34c,0x52e37bf303292925,0xe3831e91e8431df3,0x2f2e3d81df31e982,0x1b27055006203938,0xdf52929232f228f2,0x50057b030e535271,0xb909906060606050,0x7f54c50055cc500e,0x90050505505dc03,0x5851e91b71b72e50,0xe51cf51e9880df2e,0x75b7b667b0e0a9f2,0x4438f3b1b1b3b5b7,0x9371df2e988f955f,0xba7f9399434471df,0x5f67b7b6180df7b7,0x2e96447b61b67b2,0x3b5af94c90494cc9,0x97445b3b3b1b1b3b,0xb74473b59045402e,0xdf9949482e93b91,0xe93d4940e909f978,1]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 25 = stop_d_9.length := rfl
def stop_d_10:=[[w0,w2,w1,w3,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 25) (nx := stop_x_9) (decHints stop_P 37 [0x91fe0fe2f02f1ecc,0xf1fd0fa1fa0f1e9d,0x4eccc2f10f03ff0f,0x2f12f3e9d9ecc81f,0x50f32fd2f71f61f2,0x80f04ff2f5e9d60f,0x90f]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 16928984681297592575
def wit : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [11]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 14]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [12, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 8) (p2 := 40) (p3 := 41) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127593__k13

theorem PEqualNP.Outside.V_meta_127593__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16928984681297592575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16928984681297592575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127593__k13.upper, PEqualNP.Outside.V_meta_127593__k13.lower⟩
