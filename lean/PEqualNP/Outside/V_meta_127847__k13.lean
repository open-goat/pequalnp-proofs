import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127847__k13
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

def A : Nat := 0xf0f0f0f0
def B : Nat := 0xfafafafa
def C : Nat := 0xfff0fff0
def D : Nat := 0xffff0000
def E : Nat := 0xffffaaaa
def F : Nat := 0xffffcccc
def G : Nat := 0xfffff0f0
def H : Nat := 0x222200002222
def I : Nat := 0x303000003030
def J : Nat := 0x333000003330
def K : Nat := 0xaaaa0000aaaa
def L : Nat := 0xaaaaaaaaaaaa
def M : Nat := 0xaaaaffffaaaa
def N : Nat := 0xccc0fff0ccc0
def O : Nat := 0xcccc0000cccc
def P : Nat := 0xcccccccccccc
def Q : Nat := 0xccccffffcccc
def R : Nat := 0xeeee0000eeee
def S : Nat := 0xeeeeffffeeee
def T : Nat := 0xf0f00000f0f0
def U : Nat := 0xf0f0f0f0f0f0
def V : Nat := 0xfafa0000fafa
def X : Nat := 0xfafafafafafa
def Y : Nat := 0xfcfc0000fcfc
def Z : Nat := 0xfcfcfffffcfc
def AA : Nat := 0xff000000ff00
def AB : Nat := 0xfff00000fff0
def AC : Nat := 0xfff0fff0fff0
def AD : Nat := 0xffff00000000
def AE : Nat := 0xaa00aa00aa00aa
def AF : Nat := 0xcc00cc00cc00cc
def AG : Nat := 0xcccccc00cccccc
def AH : Nat := 0xec00ec00ec00ec
def AI : Nat := 0xee00ee00ee00ee
def AJ : Nat := 0xf000f000f000f0
def AK : Nat := 0xfc00fc00fc00fc
def AL : Nat := 0xff000000ff0000
def AM : Nat := 0xff00cc00ff00cc
def AN : Nat := 0xff00ee00ff00ee
def AO : Nat := 0xff00fc00ff00fc
def AP : Nat := 0xff00ff00000000
def AQ : Nat := 0x202020202020202
def AR : Nat := 0x300030003000300
def AS : Nat := 0x606060606060606
def AT : Nat := 0x808080808080808
def AU : Nat := 0xa0a0a0a0a0a0a0a
def AV : Nat := 0xaaa0aaa0aaa0aaa
def AW : Nat := 0xace0ace0ace0ace
def AX : Nat := 0xc0c0c0c0c0c0c0c
def AY : Nat := 0xcae0cae0cae0cae
def AZ : Nat := 0xe0e0e0e0e0e0e0e
def BA : Nat := 0xeee0eee0eee0eee
def BB : Nat := 0xf000f000f000f00
def BC : Nat := 0xf0a0f0a0f0a0f0a
def BD : Nat := 0xf0c0f0c0f0c0f0c
def BE : Nat := 0xf0f0c0c0f0f0c0c
def BF : Nat := 0xff00cc00ff00cc0
def BG : Nat := 0x2222222222222222
def BH : Nat := 0x22aa22aa22aa22aa
def BI : Nat := 0x22ee22ee22ee22ee
def BJ : Nat := 0x2a2a2a2a2a2a2a2a
def BK : Nat := 0x2aaa2aaa2aaa2aaa
def BL : Nat := 0x2f222f222f222f22
def BM : Nat := 0x3030303030303030
def BN : Nat := 0x3232323232323232
def BO : Nat := 0x3300330033003300
def BP : Nat := 0x3322332233223322
def BQ : Nat := 0x3330333033303330
def BR : Nat := 0x3333000033330000
def BS : Nat := 0x3333222233332222
def BT : Nat := 0x33aa33aa33aa33aa
def BU : Nat := 0x33cc33cc33cc33cc
def BV : Nat := 0x3c3c3c3c3c3c3c3c
def BW : Nat := 0x3f2a3f2a3f2a3f2a
def BX : Nat := 0x4444444444444444
def BY : Nat := 0x4444cccc4444cccc
def BZ : Nat := 0x44f444f444f444f4
def CA : Nat := 0x4c4c4c4c4c4c4c4c
def CB : Nat := 0x4f444f444f444f44
def CC : Nat := 0x5000500050005000
def CD : Nat := 0x5050505050505050
def CE : Nat := 0x50f050f050f050f0
def CF : Nat := 0x5454545454545454
def CG : Nat := 0x54fc54fc54fc54fc
def CH : Nat := 0x5500550055005500
def CI : Nat := 0x5544554455445544
def CJ : Nat := 0x5550444055504440
def CK : Nat := 0x5555000055550000
def CL : Nat := 0x5555444455554444
def CM : Nat := 0x5d0c5d0c5d0c5d0c
def CN : Nat := 0x5f4c5f4c5f4c5f4c
def CO : Nat := 0x6060606060606060
def CP : Nat := 0x6666666666666666
def CQ : Nat := 0x7070707070707070
def CR : Nat := 0x7700770077007700
def CS : Nat := 0x7722772277227722
def CT : Nat := 0x8080808080808080
def CU : Nat := 0x8888888888888888
def CV : Nat := 0x8888cccc8888cccc
def CW : Nat := 0x88aa88aa88aa88aa
def CX : Nat := 0x88f888f888f888f8
def CY : Nat := 0x8a8a8a8a8a8a8a8a
def CZ : Nat := 0x8e8e8e8e8e8e8e8e
def DA : Nat := 0x8f888f888f888f88
def DB : Nat := 0x9900990099009900
def DC : Nat := 0x9f069f069f069f06
def DD : Nat := 0xa000a000a000a000
def DE : Nat := 0xa0a0a0a0a0a0a0a0
def DF : Nat := 0xa0f0a0f0a0f0a0f0
def DG : Nat := 0xa2a2a2a2a2a2a2a2
def DH : Nat := 0xa8a8a8a8a8a8a8a8
def DI : Nat := 0xa8fca8fca8fca8fc
def DJ : Nat := 0xaa00aa00aa00aa00
def DK : Nat := 0xaa22aa22aa22aa22
def DL : Nat := 0xaa88aa88aa88aa88
def DM : Nat := 0xaaa08880aaa08880
def DN : Nat := 0xaaaa0000aaaa0000
def DO : Nat := 0xaaaa2222aaaa2222
def DP : Nat := 0xaaaa222a000a222a
def DQ : Nat := 0xaaaa8888aaaa8888
def DR : Nat := 0xaaaaaaaa00000000
def DS : Nat := 0xaaaaaaaa0000aaaa
def DT : Nat := 0xaaaaaaaaaaaaaaaa
def DU : Nat := 0xaaaaaaaaffffaaaa
def DV : Nat := 0xaaaaeeeafffaeeea
def DW : Nat := 0xaaaaeeeeaaaaeeee
def DX : Nat := 0xaaeeaaeeaaeeaaee
def DY : Nat := 0xab00ab00ab00ab00
def DZ : Nat := 0xacacacacacacacac
def EA : Nat := 0xae0cae0cae0cae0c
def EB : Nat := 0xaeaeaeaeaeaeaeae
def EC : Nat := 0xaf00af00af00af00
def ED : Nat := 0xaf8caf8caf8caf8c
def EE : Nat := 0xb0b0b0b0b0b0b0b0
def EF : Nat := 0xbb00bb00bb00bb00
def EG : Nat := 0xbb22bb22bb22bb22
def EH : Nat := 0xbb88bb88bb88bb88
def EI : Nat := 0xbbaabbaabbaabbaa
def EJ : Nat := 0xbcbcbcbcbcbcbcbc
def EK : Nat := 0xc0c0c0c0c0c0c0c0
def EL : Nat := 0xc0c0ccccc0c0cccc
def EM : Nat := 0xc0eac0eac0eac0ea
def EN : Nat := 0xc444c444c444c444
def EO : Nat := 0xc4c4c4c4c4c4c4c4
def EP : Nat := 0xc8fac8fac8fac8fa
def EQ : Nat := 0xcc00cc00cc00cc00
def ER : Nat := 0xcc40cc40cc40cc40
def ES : Nat := 0xccc0ccc0ccc0ccc0
def ET : Nat := 0xcccc0000cccc0000
def EU : Nat := 0xcccccccccccccccc
def EV : Nat := 0xccccccccffffcccc
def EW : Nat := 0xcccceeeecccceeee
def EX : Nat := 0xccccfcfcccccfcfc
def EY : Nat := 0xcceecceecceeccee
def EZ : Nat := 0xccfcccfcccfcccfc
def FA : Nat := 0xccffccccccffcccc
def FB : Nat := 0xce0ace0ace0ace0a
def FC : Nat := 0xcececececececece
def FD : Nat := 0xcf8acf8acf8acf8a
def FE : Nat := 0xcfcccfcccfcccfcc
def FF : Nat := 0xd0d0d0d0d0d0d0d0
def FG : Nat := 0xd5c0d5c0d5c0d5c0
def FH : Nat := 0xdc50dc50dc50dc50
def FI : Nat := 0xdcdcdcdcdcdcdcdc
def FJ : Nat := 0xdd00dd00dd00dd00
def FK : Nat := 0xddccddccddccddcc
def FL : Nat := 0xddd0ddd0ddd0ddd0
def FM : Nat := 0xddddccccddddcccc
def FN : Nat := 0xe0e0e0e0e0e0e0e0
def FO : Nat := 0xe8e8e8e8e8e8e8e8
def FP : Nat := 0xeac0eac0eac0eac0
def FQ : Nat := 0xeaeaeaeaeaeaeaea
def FR : Nat := 0xeca0eca0eca0eca0
def FS : Nat := 0xecececececececec
def FT : Nat := 0xee00ee00ee00ee00
def FU : Nat := 0xee0eee0eee0eee0e
def FV : Nat := 0xee22ee22ee22ee22
def FW : Nat := 0xeeaaeeaaeeaaeeaa
def FX : Nat := 0xeecceecceecceecc
def FY : Nat := 0xeee0eee0eee0eee0
def FZ : Nat := 0xeeeecccceeeecccc
def GA : Nat := 0xeeeeeeeeeeeeeeee
def GB : Nat := 0xf000f000f000f000
def GC : Nat := 0xf030f030f030f030
def GD : Nat := 0xf0f00000f0f00000
def GE : Nat := 0xf0f0c0c0f0f0c0c0
def GF : Nat := 0xf0f0c0f0f0f0c0f0
def GG : Nat := 0xf0f0d0d0f0f0d0d0
def GH : Nat := 0xf0f0e0e0f0f0e0e0
def GI : Nat := 0xf0f0f0c0f0f0f0c0
def GJ : Nat := 0xf0f0f0f000000000
def GK : Nat := 0xf0f0f0f0f0f0f0f0
def GM : Nat := 0xf2f2f2f2f2f2f2f2
def GN : Nat := 0xf3f0f3f0f3f0f3f0
def GO : Nat := 0xf500f500f500f500
def GP : Nat := 0xf5f05500f5f05500
def GQ : Nat := 0xf5f0f5f0f5f0f5f0
def GR : Nat := 0xf5f5c4c4f5f5c4c4
def GS : Nat := 0xf800f800f800f800
def GT : Nat := 0xf8f8f8f8f8f8f8f8
def GU : Nat := 0xf960f960f960f960
def GV : Nat := 0xfa00fa00fa00fa00
def GW : Nat := 0xfaaafaaafaaafaaa
def GX : Nat := 0xfafafafafafafafa
def GY : Nat := 0xfc00fc00fc00fc00
def GZ : Nat := 0xfc54fc54fc54fc54
def HA : Nat := 0xfca8fca8fca8fca8
def HB : Nat := 0xfcccfcccfcccfccc
def HC : Nat := 0xfcfcccccfcfccccc
def HD : Nat := 0xfcfcfcfcfcfcfcfc
def HE : Nat := 0xfefefefefefefefe
def HF : Nat := 0xff000000ff000000
def HG : Nat := 0xff00cc00ff00cc00
def HH : Nat := 0xff00ee00ff00ee00
def HI : Nat := 0xff00ff00ff00ff00
def HJ : Nat := 0xff00ff22ff00ff22
def HK : Nat := 0xff00ff30ff00ff30
def HL : Nat := 0xff0aff0aff0aff0a
def HM : Nat := 0xff22ff22ff22ff22
def HN : Nat := 0xff44ff44ff44ff44
def HO : Nat := 0xff50ff50ff50ff50
def HP : Nat := 0xff54ff54ff54ff54
def HQ : Nat := 0xff66ff66ff66ff66
def HR : Nat := 0xff88ff88ff88ff88
def HS : Nat := 0xffaaffaaffaaffaa
def HT : Nat := 0xffccccccffcccccc
def HU : Nat := 0xffccffccffccffcc
def HV : Nat := 0xfff00000fff00000
def HW : Nat := 0xfff0555055505550
def HX : Nat := 0xfff05550fff05550
def HY : Nat := 0xfff0ccc000000000
def HZ : Nat := 0xfff0ccc0fff0ccc0
def IA : Nat := 0xfff0fcf0fff0fcf0
def IB : Nat := 0xfff0ffc0fff0ffc0
def IC : Nat := 0xfff0fff000000000
def ID : Nat := 0xfff0fff0fff0fff0
def IE : Nat := 0xffff000000000000
def IF : Nat := 0xffff0000ffff0000
def IG : Nat := 0xffff000f00000000
def IH : Nat := 0xffff00aaffff00aa
def II : Nat := 0xffff00ccffff00cc
def IJ : Nat := 0xffff00f0ffff00f0
def IK : Nat := 0xffff00ff00000000
def IL : Nat := 0xffff222200002222
def IM : Nat := 0xffff2222ffff2222
def IN : Nat := 0xffff303000003030
def IO : Nat := 0xffff333300000000
def IP : Nat := 0xffff4444ffff4444
def IQ : Nat := 0xffff5050ffff5050
def IR : Nat := 0xffff555500000000
def IS : Nat := 0xffff8888ffff8888
def IT : Nat := 0xffffa0a0ffffa0a0
def IU : Nat := 0xffffaaaaaaaaaaaa
def IV : Nat := 0xffffaaaaffffaaaa
def IW : Nat := 0xffffc0c0ffffc0c0
def IX : Nat := 0xffffc4c4ffffc4c4
def IY : Nat := 0xffffccc0ffffccc0
def IZ : Nat := 0xffffcccc00000000
def JA : Nat := 0xffffcccccccccccc
def JB : Nat := 0xffffccccffffcccc
def JC : Nat := 0xffffcceeffffccee
def JD : Nat := 0xffffeeeeffffeeee
def JE : Nat := 0xfffff000fffff000
def JF : Nat := 0xfffff0f000000000
def JG : Nat := 0xfffff0f0f0f0f0f0
def JH : Nat := 0xfffff0f0fffff0f0
def JI : Nat := 0xfffffcfcfffffcfc
def JJ : Nat := 0xffffffff00000000
def JK : Nat := 0xffffffff0000f0f0
def JL : Nat := 0xffffffffaaaaaaaa
def JM : Nat := 0xfffffffff0f0f0f0
def JN : Nat := 0xffffffffffff0000
def n0_T : Nat := 0x2828282828282828
def n0_R : List Nat := [0,1,2]
def n0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t :=
  mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [8,32]
def n0_QM : List Nat := [1,2,4,16,64,0x80]
def n0_C16 := toC16 n0_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 0 63 2 6 64 65 0xfff n0_PM n0_QM n0_C16 [] := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_h : List Nat := []
def n0_d1 := [[CU,DE],[AU,BG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l1 : LevelN true n0_T 1 n0_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n0_cfg (LevelN_nil true n0_T 0) rfl rfl (by decide +kernel)
def n0_x1 := toC16 n0_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len1 : 2 = n0_d1.length := by decide +kernel
def n0_d2 := [[CU,DT,GK],[AU,DT,EU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2 : LevelN true n0_T 2 n0_d2 :=
  levelStep_fast (nl := 2) (nx := n0_x1) (hintWords 2 512 [2]) n0_cfg n0_l1 n0_len1 rfl (by decide +kernel)
def n0_x2 := toC16 n0_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len2 : 2 = n0_d2.length := by decide +kernel
def n0_d3 := [[DT,EU,GK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l3 : LevelN true n0_T 3 n0_d3 :=
  levelStep_fast (nl := 2) (nx := n0_x2) (hintWords 4 256 [0x6c]) n0_cfg n0_l2 n0_len2 rfl (by decide +kernel)
def n0_x3 := toC16 n0_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len3 : 1 = n0_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 4 :=
  lowSearch n0_B n0_l3 (by decide +kernel)
def n1_T : Nat := 0xbcbcbcbcbcbcbcbc
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := []
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by simp [n1_Z]
def n1_C : List (Nat × List (Nat × Nat × Nat)) := []
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t :=
  mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [4,8,16,32,0x80]
def n1_QM : List Nat := [1,2,64]
def n1_C16 := toC16 n1_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 0 0 7 5 3 8 0x1249 0x7fff n1_PM n1_QM n1_C16 [] := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_h : List Nat := []
def n1_d1 := [[CA,GK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l1 : LevelN true n1_T 1 n1_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n1_cfg (LevelN_nil true n1_T 0) rfl rfl (by decide +kernel)
def n1_x1 := toC16 n1_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len1 : 1 = n1_d1.length := by decide +kernel
def n1_d2 := [[CU,EU,GK],[BX,EU,GK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l2 : LevelN true n1_T 2 n1_d2 :=
  levelStep_fast (nl := 1) (nx := n1_x1) (hintWords 2 512 [1]) n1_cfg n1_l1 n1_len1 rfl (by decide +kernel)
def n1_x2 := toC16 n1_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len2 : 2 = n1_d2.length := by decide +kernel
def n1_d3 := [[DT,EU,GK]]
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
def n2_T : Nat := 0xee00ee00ee00ee0
def n2_R : List Nat := [0,1,2,3]
def n2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_s0 : SliceProp true n2_R n2_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n2_B n0_B n0_L (by decide +kernel)
def n2_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by
  simp only [n2_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n2_s0
def n2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[],[5,6,7,9,10,11],[0,1,2,3,4,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t :=
  mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [32,64,0x80,0x200,0x400,0x800]
def n2_QM : List Nat := [1,2,4,8,16,0x100,0x1000,0x2000,0x4000,0x8000]
def n2_C16 := toC16 n2_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n2_PM n2_QM n2_C16 [] := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_h : List Nat := [0]
def n2_d4 := [[DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l4 : LevelN true n2_T 4 n2_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n2_cfg (LevelN_nil true n2_T 3) rfl rfl (by decide +kernel)
def n2_x4 := toC16 n2_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len4 : 1 = n2_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 5 :=
  lowSearch n2_B n2_l4 (by decide +kernel)
def n3_T : Nat := 0xaee0aee0aee0aee0
def n3_R : List Nat := [0,1,2,3]
def n3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_s0 : SliceProp true n3_R n3_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n3_B n1_B n1_L (by decide +kernel)
def n3_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by
  simp only [n3_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n3_s0
def n3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[],[5,6,7,9,10,11,13,15],[0,1,2,3,4,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t :=
  mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [32,64,0x80,0x200,0x400,0x800,0x2000,0x8000]
def n3_QM : List Nat := [1,2,4,8,16,0x100,0x1000,0x4000]
def n3_C16 := toC16 n3_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n3_PM n3_QM n3_C16 [] := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_h : List Nat := [0]
def n3_d4 := [[DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l4 : LevelN true n3_T 4 n3_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n3_cfg (LevelN_nil true n3_T 3) rfl rfl (by decide +kernel)
def n3_x4 := toC16 n3_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len4 : 1 = n3_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 5 :=
  lowSearch n3_B n3_l4 (by decide +kernel)
def n4_T : Nat := 0x8aa08aa08aa08aa0
def n4_R : List Nat := [0,1,2,3]
def n4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,13,15),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_s0 : SliceProp true n4_R n4_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n4_B n1_B n1_L (by decide +kernel)
def n4_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by
  simp only [n4_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n4_s0
def n4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[],[5,7,9,11,15],[0,1,2,3,4,6,8,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t :=
  mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [32,0x80,0x200,0x800,0x8000]
def n4_QM : List Nat := [1,2,4,8,16,64,0x100,0x400,0x1000,0x2000,0x4000]
def n4_C16 := toC16 n4_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n4_PM n4_QM n4_C16 [] := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_h : List Nat := [0,1,2,3,4]
def n4_d4 := [[DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l4 : LevelN true n4_T 4 n4_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23440000]) n4_cfg (LevelN_nil true n4_T 3) rfl rfl (by decide +kernel)
def n4_x4 := toC16 n4_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len4 : 1 = n4_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 5 :=
  lowSearch n4_B n4_l4 (by decide +kernel)
def n5_T : Nat := 0x8ff08ff08ff08ff0
def n5_R : List Nat := [0,1,2,3]
def n5_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,0,4),(3,0,8)]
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
def n5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[],[4,5,6,7,8,9,10,11,15],[0,1,2,3,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t :=
  mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x400,0x800,0x8000]
def n5_QM : List Nat := [1,2,4,8,0x1000,0x2000,0x4000]
def n5_C16 := toC16 n5_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n5_PM n5_QM n5_C16 [] := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_h : List Nat := [0,1,2,3,4]
def n5_d4 := [[DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l4 : LevelN true n5_T 4 n5_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x4688000000]) n5_cfg (LevelN_nil true n5_T 3) rfl rfl (by decide +kernel)
def n5_x4 := toC16 n5_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len4 : 1 = n5_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 5 :=
  lowSearch n5_B n5_l4 (by decide +kernel)
def n6_T : Nat := 0x88fa88fa88fa88fa
def n6_R : List Nat := [0,1,2,3]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,8,16,32,64,0x80,0x800,0x8000]
def n6_QM : List Nat := [1,4,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n6_C16 := toC16 n6_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n6_PM n6_QM n6_C16 [] := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_h : List Nat := []
def n6_d3 := [[DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3 : LevelN true n6_T 3 n6_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n6_cfg (LevelN_nil true n6_T 2) rfl rfl (by decide +kernel)
def n6_x3 := toC16 n6_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len3 : 1 = n6_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 4 :=
  lowSearch n6_B n6_l3 (by decide +kernel)
def n7_T : Nat := 0x88fafa0088fafa00
def n7_R : List Nat := [0,1,2,3,4]
def n7_E : List (Nat × Nat × Nat) := [(0,8,9),(1,25,27),(2,8,12),(3,1,9),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s0 : SliceProp true n7_R n7_T (0xa0a0a0a,4,[1,3,4],false) :=
  mkSlice (w := 1) n7_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s1 : SliceProp true n7_R n7_T (0x33333333,5,[0,2,3,4],false) :=
  mkSlice (w := 0) n7_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s2 : SliceProp true n7_R n7_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n7_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s3 : SliceProp true n7_R n7_T (0xf0f0f0f,5,[0,1,3,4],false) :=
  mkSlice (w := 0) n7_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s4 : SliceProp true n7_R n7_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n7_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s5 : SliceProp true n7_R n7_T (0xff00ff00,4,[0,1,2,4],false) :=
  mkSlice (w := 8) n7_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s6 : SliceProp true n7_R n7_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n7_B n6_B n6_L (by decide +kernel)
def n7_Z : List SliceD := [(0xa0a0a0a,4,[1,3,4],false),(0x33333333,5,[0,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff00,4,[0,1,2,4],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by
  simp only [n7_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n7_s0
  · exact n7_s1
  · exact n7_s2
  · exact n7_s3
  · exact n7_s4
  · exact n7_s5
  · exact n7_s6
def n7_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(5,[]),(6,[]),(0,[]),(3,[]),(4,[]),(1,[])]
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[[]],[9,11,12,13,14,15,17,19,20,21,22,23,27,31],[0,1,2,3,4,5,6,7,8,10,16,18,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x8000000,0x80000000]
def n7_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x100,0x400,0x10000,0x40000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n7_C16 := toC16 n7_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 7 7 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n7_PM n7_QM n7_C16 [] := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_h : List Nat := [0,4,1,2,3,6,5]
def n7_d5 := [[DT,EU,GK,HF,HI,IF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l5 : LevelN true n7_T 5 n7_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x1946]) n7_cfg (LevelN_nil true n7_T 4) rfl rfl (by decide +kernel)
def n7_x5 := toC16 n7_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len5 : 1 = n7_d5.length := by decide +kernel
def n7_d6 := [[DT,EU,GK,HI,IF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l6 : LevelN true n7_T 6 n7_d6 :=
  levelStep_fast (nl := 1) (nx := n7_x5) (hintWords 8 170 [0x28f89484c012c0027000069364b925900018]) n7_cfg n7_l5 n7_len5 rfl (by decide +kernel)
def n7_x6 := toC16 n7_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len6 : 1 = n7_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 7 :=
  lowSearch n7_B n7_l6 (by decide +kernel)
def n8_T : Nat := 0xeac8eac8eac8eac8
def n8_R : List Nat := [0,1,2,3]
def n8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := []
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by simp [n8_Z]
def n8_C : List (Nat × List (Nat × Nat × Nat)) := []
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [8,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n8_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x1000]
def n8_C16 := toC16 n8_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n8_PM n8_QM n8_C16 [] := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_h : List Nat := []
def n8_d3 := [[DT,EU,GK,HI]]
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
def n9_T : Nat := 0xe8e8e8e8e8e8e8e8
def n9_R : List Nat := [0,1,2]
def n9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := []
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by simp [n9_Z]
def n9_C : List (Nat × List (Nat × Nat × Nat)) := []
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[],[3,5,6,7],[0,1,2,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [8,32,64,0x80]
def n9_QM : List Nat := [1,2,4,16]
def n9_C16 := toC16 n9_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 0 0 15 4 4 16 0x1111 0xffff n9_PM n9_QM n9_C16 [] := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_h : List Nat := []
def n9_d3 := [[DT,EU,GK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3 : LevelN true n9_T 3 n9_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n9_cfg (LevelN_nil true n9_T 2) rfl rfl (by decide +kernel)
def n9_x3 := toC16 n9_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len3 : 1 = n9_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 4 :=
  lowSearch n9_B n9_l3 (by decide +kernel)
def n10_T : Nat := 0xe8a8e8a8e8a8e8a8
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s0 : SliceProp true n10_R n10_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n10_B n9_B n9_L (by decide +kernel)
def n10_Z : List SliceD := [(0xff00,4,[0,1,2],false)]
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by
  simp only [n10_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n10_s0
def n10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[],[3,5,7,11,13,14,15],[0,1,2,4,6,8,9,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [8,32,0x80,0x800,0x2000,0x4000,0x8000]
def n10_QM : List Nat := [1,2,4,16,64,0x100,0x200,0x400,0x1000]
def n10_C16 := toC16 n10_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff n10_PM n10_QM n10_C16 [] := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_h : List Nat := [0]
def n10_d4 := [[DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l4 : LevelN true n10_T 4 n10_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n10_cfg (LevelN_nil true n10_T 3) rfl rfl (by decide +kernel)
def n10_x4 := toC16 n10_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len4 : 1 = n10_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 5 :=
  lowSearch n10_B n10_l4 (by decide +kernel)
def n11_T : Nat := 0xa880a880a880a880
def n11_R : List Nat := [0,1,2,3]
def n11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s0 : SliceProp true n11_R n11_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n11_B n9_B n9_L (by decide +kernel)
def n11_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by
  simp only [n11_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n11_s0
def n11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[],[7,11,13,15],[0,1,2,3,4,5,6,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t :=
  mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [0x80,0x800,0x2000,0x8000]
def n11_QM : List Nat := [1,2,4,8,16,32,64,0x100,0x200,0x400,0x1000,0x4000]
def n11_C16 := toC16 n11_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 1 1 4095 4 12 4096 0x1001001001 0xffffffffffff n11_PM n11_QM n11_C16 [] := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_h : List Nat := [0]
def n11_d4 := [[DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l4 : LevelN true n11_T 4 n11_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n11_cfg (LevelN_nil true n11_T 3) rfl rfl (by decide +kernel)
def n11_x4 := toC16 n11_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len4 : 1 = n11_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 5 :=
  lowSearch n11_B n11_l4 (by decide +kernel)
def n12_T : Nat := 0xe888e888e888e888
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s0 : SliceProp true n12_R n12_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n12_B n9_B n9_L (by decide +kernel)
def n12_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n12_s0
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[],[3,7,11,13,14,15],[0,1,2,4,5,6,8,9,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [8,0x80,0x800,0x2000,0x4000,0x8000]
def n12_QM : List Nat := [1,2,4,16,32,64,0x100,0x200,0x400,0x1000]
def n12_C16 := toC16 n12_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n12_PM n12_QM n12_C16 [] := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_h : List Nat := [0]
def n12_d4 := [[DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l4 : LevelN true n12_T 4 n12_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n12_cfg (LevelN_nil true n12_T 3) rfl rfl (by decide +kernel)
def n12_x4 := toC16 n12_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len4 : 1 = n12_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 5 :=
  lowSearch n12_B n12_l4 (by decide +kernel)
def n13_T : Nat := 0xe888e080e888e080
def n13_R : List Nat := [0,1,2,3,4]
def n13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s0 : SliceProp true n13_R n13_T (0xaaaaaaaa,4,[1,2,3,4],false) :=
  mkSlice (w := 1) n13_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s1 : SliceProp true n13_R n13_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n13_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s2 : SliceProp true n13_R n13_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n13_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s3 : SliceProp true n13_R n13_T (0xff00ff00,5,[2,0,1,4],false) :=
  mkSlice (w := 8) n13_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s4 : SliceProp true n13_R n13_T (0xffff,5,[2,0,1,3],false) :=
  mkSlice (w := 0) n13_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s5 : SliceProp true n13_R n13_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n13_B n12_B n12_L (by decide +kernel)
def n13_Z : List SliceD := [(0xaaaaaaaa,4,[1,2,3,4],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0,4,[0,1,3],false),(0xff00ff00,5,[2,0,1,4],false),(0xffff,5,[2,0,1,3],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by
  simp only [n13_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n13_s0
  · exact n13_s1
  · exact n13_s2
  · exact n13_s3
  · exact n13_s4
  · exact n13_s5
def n13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[]),(4,[]),(5,[]),(2,[])]
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[[]],[7,13,14,15,19,23,27,29,30,31],[0,1,2,3,4,5,6,8,9,10,11,12,16,17,18,20,21,22,24,25,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [0x80,0x2000,0x4000,0x8000,0x80000,0x800000,0x8000000,0x20000000,0x40000000,0x80000000]
def n13_QM : List Nat := [1,2,4,8,16,32,64,0x100,0x200,0x400,0x800,0x1000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000]
def n13_C16 := toC16 n13_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 6 6 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n13_PM n13_QM n13_C16 [] := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_h : List Nat := [2,3,0,1,5,4]
def n13_d4 := [[CR,DT,EU,GK,IF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l4 : LevelN true n13_T 4 n13_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n13_cfg (LevelN_nil true n13_T 3) rfl rfl (by decide +kernel)
def n13_x4 := toC16 n13_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len4 : 1 = n13_d4.length := by decide +kernel
def n13_d5 := [[CU,DT,EU,GK,HI,IF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l5 : LevelN true n13_T 5 n13_d5 :=
  levelStep_fast (nl := 1) (nx := n13_x4) (hintWords 8 170 [0x8f2]) n13_cfg n13_l4 n13_len4 rfl (by decide +kernel)
def n13_x5 := toC16 n13_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len5 : 1 = n13_d5.length := by decide +kernel
def n13_d6 := [[DT,EU,GK,HI,IF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l6 : LevelN true n13_T 6 n13_d6 :=
  levelStep_fast (nl := 1) (nx := n13_x5) (hintWords 8 170 [0x4926dd6d24aa3196ca28d34461b082145046]) n13_cfg n13_l5 n13_len5 rfl (by decide +kernel)
def n13_x6 := toC16 n13_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len6 : 1 = n13_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 7 :=
  lowSearch n13_B n13_l6 (by decide +kernel)
def n14_T : Nat := 0x3e3e3e3e3e3e3e3e
def n14_R : List Nat := [0,1,2]
def n14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := []
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by simp [n14_Z]
def n14_C : List (Nat × List (Nat × Nat × Nat)) := []
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [2,4,8,16,32]
def n14_QM : List Nat := [1,64,0x80]
def n14_C16 := toC16 n14_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 0 0 7 5 3 8 0x1249 0x7fff n14_PM n14_QM n14_C16 [] := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_h : List Nat := []
def n14_d1 := [[EU,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l1 : LevelN true n14_T 1 n14_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n14_cfg (LevelN_nil true n14_T 0) rfl rfl (by decide +kernel)
def n14_x1 := toC16 n14_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len1 : 1 = n14_d1.length := by decide +kernel
def n14_d2 := [[EU,GA,GK],[AU,EU,GK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l2 : LevelN true n14_T 2 n14_d2 :=
  levelStep_fast (nl := 1) (nx := n14_x1) (hintWords 2 512 [1]) n14_cfg n14_l1 n14_len1 rfl (by decide +kernel)
def n14_x2 := toC16 n14_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len2 : 2 = n14_d2.length := by decide +kernel
def n14_d3 := [[DT,EU,GK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l3 : LevelN true n14_T 3 n14_d3 :=
  levelStep_fast (nl := 2) (nx := n14_x2) (hintWords 4 256 [0x6c]) n14_cfg n14_l2 n14_len2 rfl (by decide +kernel)
def n14_x3 := toC16 n14_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len3 : 1 = n14_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 4 :=
  lowSearch n14_B n14_l3 (by decide +kernel)
def n15_T : Nat := 0x2e2e2e2e2e2e2e2e
def n15_R : List Nat := [0,1,2]
def n15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := []
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by simp [n15_Z]
def n15_C : List (Nat × List (Nat × Nat × Nat)) := []
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [2,4,8,32]
def n15_QM : List Nat := [1,16,64,0x80]
def n15_C16 := toC16 n15_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 0 0 15 4 4 16 0x1111 0xffff n15_PM n15_QM n15_C16 [] := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_h : List Nat := []
def n15_d2 := [[DT,EU,GK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l2 : LevelN true n15_T 2 n15_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n15_cfg (LevelN_nil true n15_T 1) rfl rfl (by decide +kernel)
def n15_x2 := toC16 n15_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len2 : 1 = n15_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 3 :=
  lowSearch n15_B n15_l2 (by decide +kernel)
def n16_T : Nat := 0x2eea2eea2eea2eea
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s0 : SliceProp true n16_R n16_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n16_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s1 : SliceProp true n16_R n16_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n16_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s2 : SliceProp true n16_R n16_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n16_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s3 : SliceProp true n16_R n16_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n16_B n15_B n15_L (by decide +kernel)
def n16_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f0,3,[0,1,3],false),(0xff00,3,[0,1,2],false)]
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n16_s0
  · exact n16_s1
  · exact n16_s2
  · exact n16_s3
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(0,[])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[[]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [2,8,32,64,0x80,0x200,0x400,0x800,0x2000]
def n16_QM : List Nat := [1,4,16,0x100,0x1000,0x4000,0x8000]
def n16_C16 := toC16 n16_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n16_PM n16_QM n16_C16 [] := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_h : List Nat := [0,1,2,3]
def n16_d4 := [[DT,EU,GB,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l4 : LevelN true n16_T 4 n16_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [1]) n16_cfg (LevelN_nil true n16_T 3) rfl rfl (by decide +kernel)
def n16_x4 := toC16 n16_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len4 : 1 = n16_d4.length := by decide +kernel
def n16_d5 := [[DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l5 : LevelN true n16_T 5 n16_d5 :=
  levelStep_fast (nl := 1) (nx := n16_x4) (hintWords 8 170 [0x28c01200024069364b000]) n16_cfg n16_l4 n16_len4 rfl (by decide +kernel)
def n16_x5 := toC16 n16_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len5 : 1 = n16_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 6 :=
  lowSearch n16_B n16_l5 (by decide +kernel)
def n17_T : Nat := 0x6a6a6a6a6a6a6a6a
def n17_R : List Nat := [0,1,2]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := []
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by simp [n17_Z]
def n17_C : List (Nat × List (Nat × Nat × Nat)) := []
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,8,32,64]
def n17_QM : List Nat := [1,4,16,0x80]
def n17_C16 := toC16 n17_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 0 0 15 4 4 16 0x1111 0xffff n17_PM n17_QM n17_C16 [] := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_h : List Nat := []
def n17_d1 := [[DT,EK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l1 : LevelN true n17_T 1 n17_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n17_cfg (LevelN_nil true n17_T 0) rfl rfl (by decide +kernel)
def n17_x1 := toC16 n17_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len1 : 1 = n17_d1.length := by decide +kernel
def n17_d2 := [[DT,EK,EU],[DT,EK],[AX,DT,EU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l2 : LevelN true n17_T 2 n17_d2 :=
  levelStep_fast (nl := 1) (nx := n17_x1) (hintWords 2 512 [0]) n17_cfg n17_l1 n17_len1 rfl (by decide +kernel)
def n17_x2 := toC16 n17_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len2 : 3 = n17_d2.length := by decide +kernel
def n17_d3 := [[DT,EU,GK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3 : LevelN true n17_T 3 n17_d3 :=
  levelStep_fast (nl := 3) (nx := n17_x2) (hintWords 8 170 [0x5458]) n17_cfg n17_l2 n17_len2 rfl (by decide +kernel)
def n17_x3 := toC16 n17_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len3 : 1 = n17_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 4 :=
  lowSearch n17_B n17_l3 (by decide +kernel)
def n18_T : Nat := 0x1e1e1e1e1e1e1e1e
def n18_R : List Nat := [0,1,2]
def n18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
def n18_Z : List SliceD := []
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by simp [n18_Z]
def n18_C : List (Nat × List (Nat × Nat × Nat)) := []
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [2,4,8,16]
def n18_QM : List Nat := [1,32,64,0x80]
def n18_C16 := toC16 n18_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 0 0 15 4 4 16 0x1111 0xffff n18_PM n18_QM n18_C16 [] := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_h : List Nat := []
def n18_d1 := [[GA,GK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l1 : LevelN true n18_T 1 n18_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n18_cfg (LevelN_nil true n18_T 0) rfl rfl (by decide +kernel)
def n18_x1 := toC16 n18_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len1 : 1 = n18_d1.length := by decide +kernel
def n18_d2 := [[DT,GA,GK],[GA,GK],[BG,EU,GK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l2 : LevelN true n18_T 2 n18_d2 :=
  levelStep_fast (nl := 1) (nx := n18_x1) (hintWords 2 512 [0]) n18_cfg n18_l1 n18_len1 rfl (by decide +kernel)
def n18_x2 := toC16 n18_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len2 : 3 = n18_d2.length := by decide +kernel
def n18_d3 := [[DT,EU,GK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l3 : LevelN true n18_T 3 n18_d3 :=
  levelStep_fast (nl := 3) (nx := n18_x2) (hintWords 8 170 [0x5458]) n18_cfg n18_l2 n18_len2 rfl (by decide +kernel)
def n18_x3 := toC16 n18_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len3 : 1 = n18_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 4 :=
  lowSearch n18_B n18_l3 (by decide +kernel)
def n19_T : Nat := 0x1ef01ef01ef01ef0
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s0 : SliceProp true n19_R n19_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n19_B n18_B n18_L (by decide +kernel)
def n19_Z : List SliceD := [(0xff00,4,[0,1,2],false)]
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n19_s0
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[],[4,5,6,7,9,10,11,12],[0,1,2,3,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [16,32,64,0x80,0x200,0x400,0x800,0x1000]
def n19_QM : List Nat := [1,2,4,8,0x100,0x2000,0x4000,0x8000]
def n19_C16 := toC16 n19_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n19_PM n19_QM n19_C16 [] := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_h : List Nat := [3,0,1,2]
def n19_d4 := [[DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l4 : LevelN true n19_T 4 n19_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x3fe40]) n19_cfg (LevelN_nil true n19_T 3) rfl rfl (by decide +kernel)
def n19_x4 := toC16 n19_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len4 : 1 = n19_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 5 :=
  lowSearch n19_B n19_l4 (by decide +kernel)
def n20_T : Nat := 0x6e6e6e6e6e6e6e6e
def n20_R : List Nat := [0,1,2]
def n20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := []
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by simp [n20_Z]
def n20_C : List (Nat × List (Nat × Nat × Nat)) := []
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [2,4,8,32,64]
def n20_QM : List Nat := [1,16,0x80]
def n20_C16 := toC16 n20_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 0 0 7 5 3 8 0x1249 0x7fff n20_PM n20_QM n20_C16 [] := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_h : List Nat := []
def n20_d1 := [[DG,EU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l1 : LevelN true n20_T 1 n20_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n20_cfg (LevelN_nil true n20_T 0) rfl rfl (by decide +kernel)
def n20_x1 := toC16 n20_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len1 : 1 = n20_d1.length := by decide +kernel
def n20_d2 := [[DE,DT,EU],[AU,DT,EU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l2 : LevelN true n20_T 2 n20_d2 :=
  levelStep_fast (nl := 1) (nx := n20_x1) (hintWords 2 512 [1]) n20_cfg n20_l1 n20_len1 rfl (by decide +kernel)
def n20_x2 := toC16 n20_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len2 : 2 = n20_d2.length := by decide +kernel
def n20_d3 := [[DT,EU,GK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l3 : LevelN true n20_T 3 n20_d3 :=
  levelStep_fast (nl := 2) (nx := n20_x2) (hintWords 4 256 [0xe4]) n20_cfg n20_l2 n20_len2 rfl (by decide +kernel)
def n20_x3 := toC16 n20_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len3 : 1 = n20_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 4 :=
  lowSearch n20_B n20_l3 (by decide +kernel)
def n21_T : Nat := 0x6aea6aea6aea6aea
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,7,15)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s0 : SliceProp true n21_R n21_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n21_B n20_B n20_L (by decide +kernel)
def n21_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n21_s0
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[],[1,3,5,6,7,9,11,13,14],[0,2,4,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [2,8,32,64,0x80,0x200,0x800,0x2000,0x4000]
def n21_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x8000]
def n21_C16 := toC16 n21_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n21_PM n21_QM n21_C16 [] := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_h : List Nat := [0,1,2,3,4]
def n21_d4 := [[DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l4 : LevelN true n21_T 4 n21_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x118000011]) n21_cfg (LevelN_nil true n21_T 3) rfl rfl (by decide +kernel)
def n21_x4 := toC16 n21_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len4 : 1 = n21_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 5 :=
  lowSearch n21_B n21_l4 (by decide +kernel)
def n22_T : Nat := 0x2c2c2c2c2c2c2c2c
def n22_R : List Nat := [0,1,2]
def n22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
def n22_Z : List SliceD := []
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by simp [n22_Z]
def n22_C : List (Nat × List (Nat × Nat × Nat)) := []
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [4,8,32]
def n22_QM : List Nat := [1,2,16,64,0x80]
def n22_C16 := toC16 n22_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 0 0 31 3 5 32 0x421 0x7fff n22_PM n22_QM n22_C16 [] := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_h : List Nat := []
def n22_d1 := [[EU,FN],[FI,GK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l1 : LevelN true n22_T 1 n22_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n22_cfg (LevelN_nil true n22_T 0) rfl rfl (by decide +kernel)
def n22_x1 := toC16 n22_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len1 : 2 = n22_d1.length := by decide +kernel
def n22_d2 := [[EU,GA,GK],[BG,EU,GK],[DE,EU,GK],[CD,EU,GK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l2 : LevelN true n22_T 2 n22_d2 :=
  levelStep_fast (nl := 2) (nx := n22_x1) (hintWords 2 512 [2]) n22_cfg n22_l1 n22_len1 rfl (by decide +kernel)
def n22_x2 := toC16 n22_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len2 : 4 = n22_d2.length := by decide +kernel
def n22_d3 := [[DT,EU,GK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l3 : LevelN true n22_T 3 n22_d3 :=
  levelStep_fast (nl := 4) (nx := n22_x2) (hintWords 4 256 [0xe4]) n22_cfg n22_l2 n22_len2 rfl (by decide +kernel)
def n22_x3 := toC16 n22_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len3 : 1 = n22_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 4 :=
  lowSearch n22_B n22_l3 (by decide +kernel)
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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 0 0 15 4 4 16 0x1111 0xffff n23_PM n23_QM n23_C16 [] := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_h : List Nat := []
def n23_d2 := [[DT,EU,GK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l2 : LevelN true n23_T 2 n23_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n23_cfg (LevelN_nil true n23_T 1) rfl rfl (by decide +kernel)
def n23_x2 := toC16 n23_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len2 : 1 = n23_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 3 :=
  lowSearch n23_B n23_l2 (by decide +kernel)
def n24_T : Nat := 0x1bf01bf01bf01bf0
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s0 : SliceProp true n24_R n24_T (0x5555,3,[2,3,1],false) :=
  mkSlice (w := 0) n24_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s1 : SliceProp true n24_R n24_T (0x3333,4,[2,3,0],false) :=
  mkSlice (w := 0) n24_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s2 : SliceProp true n24_R n24_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n24_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s3 : SliceProp true n24_R n24_T (0xff00,3,[2,1,0],true) :=
  mkSlice (w := 8) n24_B n23_B n23_L (by decide +kernel)
def n24_Z : List SliceD := [(0x5555,3,[2,3,1],false),(0x3333,4,[2,3,0],false),(0xcccc,4,[0,2,3],false),(0xff00,3,[2,1,0],true)]
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n24_s0
  · exact n24_s1
  · exact n24_s2
  · exact n24_s3
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[]),(2,[]),(2,[(1,0,1)]),(1,[(2,0,2)]),(2,[(3,0,2),(1,1,3)]),(1,[(2,1,2),(2,0,3)]),(2,[(3,0,2)]),(1,[(2,1,2)])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[[]],[4,5,6,7,8,9,11,12],[0,1,2,3,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x800,0x1000]
def n24_QM : List Nat := [1,2,4,8,0x400,0x2000,0x4000,0x8000]
def n24_C16 := toC16 n24_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n24_PM n24_QM n24_C16 [] := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_h : List Nat := [0,2,1,3,6,7,8,9,4,5]
def n24_d3 := [[DT,EU,GQ,HI],[DF,DT,EU,HI],[CH,EU,GQ,HI],[CH,DF,EU,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l3 : LevelN true n24_T 3 n24_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0xfbe]) n24_cfg (LevelN_nil true n24_T 2) rfl rfl (by decide +kernel)
def n24_x3 := toC16 n24_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len3 : 4 = n24_d3.length := by decide +kernel
def n24_d4 := [[DT,EU,GK,GX,HI],[CD,DT,EU,GK,HI],[DJ,EU,GK,HI],[CH,DT,EU,GK,HI],[CH,EU,GK,HI],[DT,EU,GB,GK,HI],[BB,DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l4 : LevelN true n24_T 4 n24_d4 :=
  levelStep_fast (nl := 4) (nx := n24_x3) (hintWords 16 128 [0x1100dc89098ba3211100054]) n24_cfg n24_l3 n24_len3 rfl (by decide +kernel)
def n24_x4 := toC16 n24_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len4 : 7 = n24_d4.length := by decide +kernel
def n24_d5 := [[DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l5 : LevelN true n24_T 5 n24_d5 :=
  levelStep_fast (nl := 7) (nx := n24_x4) (hintWords 32 102 [0x2010bc62084421084273401601605004200c40]) n24_cfg n24_l4 n24_len4 rfl (by decide +kernel)
def n24_x5 := toC16 n24_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len5 : 1 = n24_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 6 :=
  lowSearch n24_B n24_l5 (by decide +kernel)
def n25_T : Nat := 0x17bc17bc17bc17bc
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s0 : SliceProp true n25_R n25_T (0x5555,4,[3,1,2],false) :=
  mkSlice (w := 0) n25_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s1 : SliceProp true n25_R n25_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n25_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s2 : SliceProp true n25_R n25_T (0x3333,4,[2,3,0],false) :=
  mkSlice (w := 0) n25_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s3 : SliceProp true n25_R n25_T (0xcccc,3,[3,2,0],true) :=
  mkSlice (w := 2) n25_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s4 : SliceProp true n25_R n25_T (0xf0f,4,[1,3,0],false) :=
  mkSlice (w := 0) n25_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s5 : SliceProp true n25_R n25_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n25_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s6 : SliceProp true n25_R n25_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n25_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s7 : SliceProp true n25_R n25_T (0xff00,4,[0,1,2],true) :=
  mkSlice (w := 8) n25_B n9_B n9_L (by decide +kernel)
def n25_Z : List SliceD := [(0x5555,4,[3,1,2],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[2,3,0],false),(0xcccc,3,[3,2,0],true),(0xf0f,4,[1,3,0],false),(0xf0f0,3,[3,1,0],true),(0xff,4,[0,1,2],false),(0xff00,4,[0,1,2],true)]
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n25_s0
  · exact n25_s1
  · exact n25_s2
  · exact n25_s3
  · exact n25_s4
  · exact n25_s5
  · exact n25_s6
  · exact n25_s7
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(4,[]),(5,[]),(7,[]),(1,[]),(0,[]),(6,[]),(2,[(0,0,2)]),(2,[(0,1,2)]),(4,[(2,0,2)]),(6,[(0,0,2)]),(2,[(2,0,2),(2,1,3)]),(6,[(0,0,1)]),(2,[(2,0,2)]),(6,[(3,0,1)]),(2,[(2,1,2)]),(4,[(0,0,2)]),(4,[(2,1,2)]),(0,[(1,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(2,0,2),(1,1,3)]),(1,[(1,0,1)]),(1,[(2,0,1)]),(4,[(0,1,2)]),(0,[(2,0,1)]),(2,[(2,1,2),(2,0,3)])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[[],[1]],[2,3,4,5,7,8,9,10,12],[0,1,6,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [4,8,16,32,0x80,0x100,0x200,0x400,0x1000]
def n25_QM : List Nat := [1,2,64,0x800,0x2000,0x4000,0x8000]
def n25_C16 := toC16 n25_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 28 28 127 9 7 128 0x102040810204081 0x7fffffffffffffff n25_PM n25_QM n25_C16 [] := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_h : List Nat := [0,4,1,6,3,2,5,7,23,8,9,10,16,21,14,17,19,12,15,27,13,22,11,18,20,24,25,26]
def n25_d2 := [[DH,EK,HP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l2 : LevelN true n25_T 2 n25_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 102 [23]) n25_cfg (LevelN_nil true n25_T 1) rfl rfl (by decide +kernel)
def n25_x2 := toC16 n25_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len2 : 1 = n25_d2.length := by decide +kernel
def n25_d3 := [[DJ,ED,EU,GK],[DT,FP,HD,HI],[DT,EM,HD,HI],[DI,DT,EK,HI],[CF,DH,EK,HI],[DH,FO,HD,HI],[AK,DH,EK,HI],[DT,EK,HD,HP],[DT,DY,EK,HD],[CF,EK,HD,HP],[CF,DY,EK,HD],[DH,EU,GK,HP],[DH,DY,EU,GK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l3 : LevelN true n25_T 3 n25_d3 :=
  levelStep_fast (nl := 1) (nx := n25_x2) (hintWords 32 102 [0x719cbb397bdf9b]) n25_cfg n25_l2 n25_len2 rfl (by decide +kernel)
def n25_x3 := toC16 n25_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len3 : 13 = n25_d3.length := by decide +kernel
def n25_d4_0 := [[BX,FS,GK,HI],[DT,EQ,FS,GK,HI],[AF,DT,FS,GK,HI],[DT,EU,GS,GT,HI],[AH,DT,FS,GK,HI],[CA,CH,GK,HI],[CU,EC,EU,GK],[DT,EU,FR,GK,HI],[CN,DT,EU,GK,HI],[CX,DT,EU,GK,HI],[DA,DT,EU,GK,HI],[CU,DT,FE,GK,HI],[AF,BN,DT,GK,HI],[BA,DT,EU,GK,HI],[DT,EU,FY,GK,HI],[DT,EU,FU,GK,HI],[DT,EP,EU,GK,HI],[DT,EU,FB,GK,HI],[DT,EU,FL,GK,HI],[AW,DT,EU,GK,HI],[BL,DT,EU,GK,HI],[BX,DJ,GK,HD,HI],[BX,DJ,EU,GK,ID],[DT,DZ,EU,HD,HI],[BX,DH,GK,HD,HI],[DT,EU,FH,GK,HI],[BX,DT,GK,HB,HI],[DT,ED,EU,GK,HI],[BZ,DT,EU,GK,HI],[BX,DT,EZ,GK,HI],[CB,DT,EU,GK,HI],[AX,DT,FX,GK,HI],[DT,EU,FP,GK,HI],[DJ,DT,EK,HD,HI],[CG,DT,EU,GK,HI],[DT,EA,EU,GK,HI],[BD,DJ,DT,EU,GK],[BW,DT,EU,GK,HI],[DT,EK,HD,HI,HS],[DT,EU,GK,HA,HI],[DT,EU,FD,GK,HI],[AX,DT,EY,GK,HI],[DT,EM,EU,GK,HI],[AE,DT,EK,HD,HI],[DT,EU,GK,GZ,HI],[AY,DT,EU,GK,HI],[AE,DT,EU,FE,GK],[DT,EK,EU,GQ,HI],[DT,EU,FG,GK,HI],[CH,DT,EK,HD,HI],[DI,DT,EU,GK,HI],[CM,DT,EU,GK,HI],[DH,DT,EK,HD,HI],[DH,EK,HD,HI],[CF,DT,EK,HD,HI],[CF,EK,HD,HI],[BV,DT,HD,HI],[DT,EK,GY,HD,HI],[AK,DT,EK,HD,HI],[CF,DH,EU,GK,HI],[DH,EU,GK,GY,HI],[AK,DH,EU,GK,HI],[DT,EU,GK,HD,HP],[DT,DY,EU,GK,HD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4_0 : LevelN true n25_T 4 n25_d4_0 :=
  levelStep_fast (nl := 13) (nx := n25_x3) (hintWords 64 85 [0x179235c08810480602218085c05df5d70507c11011015c079e05714124075d10f1040027011871033880172292890c35835400d300104330d30c30c246208048,0x905a175e31678a00c1a274488810410405d704e9a50605ce80e]) n25_cfg n25_l3 n25_len3 rfl (by decide +kernel)
def n25_d4_1 := [[CF,EU,GK,HD,HP],[CF,DY,EU,GK,HD],[CF,EU,GK,GY,HI],[AK,CF,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4_1 : LevelN true n25_T 4 n25_d4_1 :=
  levelStep_fast (nl := 13) (nx := n25_x3) (hintWords 64 85 [0x9a85d7967]) n25_cfg n25_l3 n25_len3 rfl (by decide +kernel)
def n25_d4 : List (List Nat) := (n25_d4_0 ++ n25_d4_1)
theorem n25_l4 : LevelN true n25_T 4 n25_d4 := (LevelN_append n25_l4_0 n25_l4_1)
def n25_x4 := toC16 n25_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len4 : 68 = n25_d4.length := by decide +kernel
def n25_d5 := [[DT,EU,GK,HD,HI],[DT,EU,FS,GK,HI],[DT,EU,GT,HI],[CA,DT,GK,HI],[BX,DE,EU,GK,HI],[CH,CU,EU,GK,HI],[CU,DT,EU,GB,GK,HI],[CU,DT,EU,GK,HI,ID],[AF,DE,DT,EU,GK,HI],[BB,CU,DT,EU,GK,HI],[DT,EU,GX,HD,HI],[AX,DT,GA,GK,HI],[AZ,DT,EU,GK,HI],[DT,EQ,EU,GK,GX,HI],[DT,EU,GA,GK,HI,ID],[AF,DT,EU,GK,GX,HI],[BB,DT,EU,GA,GK,HI],[DT,EU,FC,GK,HI],[AU,DT,EQ,EU,GK,HI],[AU,DT,EU,GK,HI,HU],[AF,AU,DT,EU,GK,HI],[AU,BO,DT,EU,GK,HI],[DT,EU,FI,GK,HI],[DT,EU,GK,HN],[DT,EC,EU,GK],[BX,DJ,EU,GK,HI],[BX,DT,GK,HD,HI],[BX,DT,EU,GB,GK,HI],[BX,DT,EU,GK,HI,ID],[AF,CD,DT,EU,GK,HI],[BB,BX,DT,EU,GK,HI],[DT,EU,FX,GK,HI],[DJ,DT,EK,EU,GK,HI],[DJ,DT,EU,GK,HD,HI],[AX,DJ,DT,EU,GK,HI],[DJ,DT,EU,GK,HU],[DT,EK,EU,GK,HI,HS],[DT,EU,GK,HD,HI,HS],[AX,DT,EU,GK,HI,HS],[BC,DT,EU,GK,HI],[DT,EU,EY,GK,HI],[AE,DT,EK,EU,GK,HI],[AE,DT,EU,GK,HD,HI],[AE,AX,DT,EU,GK,HI],[AE,BB,DT,EU,GK],[DT,EU,FK,GK,HI],[CH,DT,EK,EU,GK,HI],[CH,DT,EU,GK,HD,HI],[AX,CH,DT,EU,GK,HI],[DT,EK,HD,HI],[DH,DT,EU,GK,HD,HI],[DH,EU,GK,HD,HI],[DH,EU,GK,HI],[CF,DT,EU,GK,HD,HI],[CF,EU,GK,HD,HI],[CF,EU,GK,HI],[DT,EU,GK,GY,HD,HI],[AK,DT,EU,GK,HD,HI],[DT,EU,GK,HB,HI],[DL,EU,GK,HI],[CI,EU,GK,HI],[BD,DT,EU,GK,HI],[DT,EU,EZ,GK,HI],[DT,EU,FE,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l5 : LevelN true n25_T 5 n25_d5 :=
  levelStep_fast (nl := 68) (nx := n25_x4) (hintZip n25_h 1008 (hintWords 32 102 [0xa528000000000000001384e00000008400c631f06420c6000060008223888228b82e08a2288451880210c43e086210862088e22084210082308c210c4329002,0x84290802008420c85421a5203833009c203833143c09878e1080291ef2f0a0e0021e5d8c6318a1bde2130c95c96e5a45c12f964a5242252b494a52f06318c65,0x81e10c3e084419804e104111c4410082108630084510c27e0844e0384204a41105c09c8530f84200a419b84108c43902410802110a4010a500042c806021004,0x14a571835ac42504215694a50d45294a5294a739ce5294a6334dc699a6684210842108000004210842681a0000002088e2208a2288461184210046108a411382,0x2e1c2a5007c0082230882288fc108420084110442188723846601384384bc198a1e04c3e708401c20e2d670941c00008e2063e0d0b42160070050000010a5c,0x2208822208a1170421004218861205a62048121080108852189c2048208b9c30f9c0840337021d98300879052830000215038708cc3270870f0c3e738210ca4,0x4000c2906631384e1868470423718c2f01c01b80104431104511c5c10a1008822108023084109f8d6942d09c27083840f0870f0c3e084129002e1c233003c,0x88123821710440b9c190a2011e4789224888248c6318de4191e34886248b82e08821085c208c2e709c173821709c118a40085c17000003800739ce738217380,0x21104411284a0842118c635084a104472084111c42114c23084310f8210b9ce1c420f39c22c8b1384e1104e318c63196422dc21385c1704410842e105ce0c5c,0x41114441004720842e1cc210c5c104411104508845108c210f82090420f0240904200844190c408421104411304c30421084c63198213021]) (hintWords 256 64 [0x4a45494748474645884342424140763b3f3d75313e3d3c3b3a7d7c327b3679313477323122742f722d70286f2a6d6c27261e69686167651c6621641f601e1d1c,0x4a27394036565f59555e585f5e535d5c5752575b5a595851577834505778345655544d47423d535251504f4d4e4d4b8f4c8f])) n25_cfg n25_l4 n25_len4 rfl (by decide +kernel)
def n25_x5 := toC16 n25_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len5 : 64 = n25_d5.length := by decide +kernel
def n25_d6 := [[CU,DT,EU,GK,HI],[DT,EU,GA,GK,HI],[AU,DT,EU,GK,HI],[BX,DT,EU,GK,HI],[DJ,DT,EU,GK,HI],[DT,EU,GK,HI,HS],[AE,DT,EU,GK,HI],[CH,DT,EU,GK,HI],[DT,EK,EU,GK,HI],[DT,EU,GK,HD,HI],[AX,DT,EU,GK,HI],[DT,EQ,EU,GK,HI],[DT,EU,GK,HI,HU],[AF,DT,EU,GK,HI],[BB,DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l6 : LevelN true n25_T 6 n25_d6 :=
  levelStep_fast (nl := 64) (nx := n25_x5) (hintZip n25_h 791 (hintWords 32 102 [0x26088e628b86308a6100401701c100631186619866180000006200c1ce7380000000001c18c631f06318c6000000180e0080200038500000e70000000000c00,0x31866e0cc619b8300c000001c3800107020000050001c00000000c0010a42f39ce148428c6319465190a518c6338c2408c6430c8018c9c180852979ce70c2,0x2108420084210f39ce04c10842108c2619866198673878139ce1e04fce7383184211878318c63e0c6318cc3194631f065180631f06018421e739c000000001c,0xc33706630cdc18c63298c6e18a6018c6e18060843c084210f0210843ce7381184210846318c6318c21094210f021080210f02108c210843c08421094210843c,0x3850039ce739c3706230b9c1f38527085e005c100a5294000000000385000e008020000a000000e739c294a50000000060300003842738427e739c08c2108c66,0x8427084fce73800000000c0600004290a000005000040039ce70a421400070003802408004e008000060010c0010e20f0223f0852140020802014a228804,0x1084a1087810840108c210982108421e0422088a10842109c411042100440103813042208b811842108781e739c0084038427000210802000007000a000380,0x128424294e109ca4214fc084e729085e739c294a1090073938701067310c719021084200842108000004210f39ce0000]) (hintWords 256 64 [0x3c8c4c4b4a6121894948888747464584444383824241407f3f7e3e3d3c75357b3b3a79383736352074337231302f2e2d2c6b2a692827662564232221605f1e5d,0x483a712c255b39302b249a5958573f782f6a6396772e29624c47423e271c55544d4b46413d535251504f4e762636664d4a4540])) n25_cfg n25_l5 n25_len5 rfl (by decide +kernel)
def n25_x6 := toC16 n25_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len6 : 15 = n25_d6.length := by decide +kernel
def n25_d7 := [[DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l7 : LevelN true n25_T 7 n25_d7 :=
  levelStep_fast (nl := 15) (nx := n25_x6) (hintWords 64 85 [0xab8df6e69a27d669648e2860b9eb2b7ed75c]) n25_cfg n25_l6 n25_len6 rfl (by decide +kernel)
def n25_x7 := toC16 n25_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len7 : 1 = n25_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 8 :=
  lowSearch n25_B n25_l7 (by decide +kernel)
def n26_T : Nat := 0x6eee6eee6eee6eee
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,7,15)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s0 : SliceProp true n26_R n26_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n26_B n20_B n20_L (by decide +kernel)
def n26_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n26_s0
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[1,2,3,5,6,7,9,10,11,13,14],[0,4,8,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000]
def n26_QM : List Nat := [1,16,0x100,0x1000,0x8000]
def n26_C16 := toC16 n26_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 5 5 31 11 5 32 0x4210842108421 0x7fffffffffffff n26_PM n26_QM n26_C16 [] := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_h : List Nat := [0,1,2,3,4]
def n26_d4 := [[DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4 : LevelN true n26_T 4 n26_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x8c0440]) n26_cfg (LevelN_nil true n26_T 3) rfl rfl (by decide +kernel)
def n26_x4 := toC16 n26_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len4 : 1 = n26_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 5 :=
  lowSearch n26_B n26_l4 (by decide +kernel)
def n27_T : Nat := 0xacccacccacccaccc
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n27_B n23_B n23_L (by decide +kernel)
def n27_Z : List SliceD := [(0xf0f0,3,[0,1,3],false)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n27_s0
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [4,8,64,0x80,0x400,0x800,0x2000,0x8000]
def n27_QM : List Nat := [1,2,16,32,0x100,0x200,0x1000,0x4000]
def n27_C16 := toC16 n27_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n27_PM n27_QM n27_C16 [] := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_h : List Nat := [0]
def n27_d3 := [[DT,EU,GK,HI]]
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
def n28_T : Nat := 0x3efe3efe3efe3efe
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s0 : SliceProp true n28_R n28_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n28_B n20_B n20_L (by decide +kernel)
def n28_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n28_s0
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n28_QM : List Nat := [1,0x100,0x4000,0x8000]
def n28_C16 := toC16 n28_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 5 5 15 12 4 16 0x111111111111 0xffffffffffff n28_PM n28_QM n28_C16 [] := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_h : List Nat := [0,1,2,3,4]
def n28_d4 := [[DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l4 : LevelN true n28_T 4 n28_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x8d1000]) n28_cfg (LevelN_nil true n28_T 3) rfl rfl (by decide +kernel)
def n28_x4 := toC16 n28_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len4 : 1 = n28_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 5 :=
  lowSearch n28_B n28_l4 (by decide +kernel)
def n29_T : Nat := 0x3cec3cec3cec3cec
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s0 : SliceProp true n29_R n29_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n29_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s1 : SliceProp true n29_R n29_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n29_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s2 : SliceProp true n29_R n29_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n29_B n14_B n14_L (by decide +kernel)
def n29_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xf0f0,4,[0,1,3],false)]
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n29_s0
  · exact n29_s1
  · exact n29_s2
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(1,[(0,0,2)]),(1,[(2,0,2),(2,1,3)]),(1,[(2,0,2)])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x1000,0x2000]
def n29_QM : List Nat := [1,2,16,0x100,0x200,0x4000,0x8000]
def n29_C16 := toC16 n29_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 6 6 127 9 7 128 0x102040810204081 0x7fffffffffffffff n29_PM n29_QM n29_C16 [] := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_h : List Nat := [0,2,1,4,3,5]
def n29_d3 := [[DT,EU,GC,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3 : LevelN true n29_T 3 n29_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n29_cfg (LevelN_nil true n29_T 2) rfl rfl (by decide +kernel)
def n29_x3 := toC16 n29_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len3 : 1 = n29_d3.length := by decide +kernel
def n29_d4 := [[DT,EQ,EU,GK,HI],[DT,EU,GK,HI,HU],[AF,DT,EU,GK,HI],[BO,DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4 : LevelN true n29_T 4 n29_d4 :=
  levelStep_fast (nl := 1) (nx := n29_x3) (hintWords 8 170 [0x22e4410c8]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_x4 := toC16 n29_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len4 : 4 = n29_d4.length := by decide +kernel
def n29_d5 := [[DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5 : LevelN true n29_T 5 n29_d5 :=
  levelStep_fast (nl := 4) (nx := n29_x4) (hintWords 16 128 [0x22222298762222010000000020010000]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_x5 := toC16 n29_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len5 : 1 = n29_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 6 :=
  lowSearch n29_B n29_l5 (by decide +kernel)
def n30_T : Nat := 0x2fe02fe02fe02fe
def n30_R : List Nat := [0,1,2,3]
def n30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s0 : SliceProp true n30_R n30_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n30_B n15_B n15_L (by decide +kernel)
def n30_Z : List SliceD := [(0x3333,3,[0,2,3],false)]
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n30_s0
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [2,4,8,16,32,64,0x80,0x200]
def n30_QM : List Nat := [1,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n30_C16 := toC16 n30_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n30_PM n30_QM n30_C16 [] := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_h : List Nat := [0]
def n30_d3 := [[DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l3 : LevelN true n30_T 3 n30_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n30_cfg (LevelN_nil true n30_T 2) rfl rfl (by decide +kernel)
def n30_x3 := toC16 n30_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len3 : 1 = n30_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 4 :=
  lowSearch n30_B n30_l3 (by decide +kernel)
def n31_T : Nat := 0x1a1a1a1a1a1a1a1a
def n31_R : List Nat := [0,1,2]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := []
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by simp [n31_Z]
def n31_C : List (Nat × List (Nat × Nat × Nat)) := []
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,8,16]
def n31_QM : List Nat := [1,4,32,64,0x80]
def n31_C16 := toC16 n31_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 0 0 31 3 5 32 0x421 0x7fff n31_PM n31_QM n31_C16 [] := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_h : List Nat := []
def n31_d1 := [[DT,EE],[FQ,GK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l1 : LevelN true n31_T 1 n31_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n31_cfg (LevelN_nil true n31_T 0) rfl rfl (by decide +kernel)
def n31_x1 := toC16 n31_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len1 : 2 = n31_d1.length := by decide +kernel
def n31_d2 := [[DT,GA,GK],[BX,DT,GK],[DT,EK,GK],[BM,DT,GK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l2 : LevelN true n31_T 2 n31_d2 :=
  levelStep_fast (nl := 2) (nx := n31_x1) (hintWords 2 512 [2]) n31_cfg n31_l1 n31_len1 rfl (by decide +kernel)
def n31_x2 := toC16 n31_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len2 : 4 = n31_d2.length := by decide +kernel
def n31_d3 := [[DT,EU,GK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l3 : LevelN true n31_T 3 n31_d3 :=
  levelStep_fast (nl := 4) (nx := n31_x2) (hintWords 4 256 [0xe4]) n31_cfg n31_l2 n31_len2 rfl (by decide +kernel)
def n31_x3 := toC16 n31_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len3 : 1 = n31_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 4 :=
  lowSearch n31_B n31_l3 (by decide +kernel)
def n32_T : Nat := 0x7f207f207f207f2
def n32_R : List Nat := [0,1,2,3]
def n32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s0 : SliceProp true n32_R n32_T (0xaaaa,3,[3,1,2],true) :=
  mkSlice (w := 1) n32_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s1 : SliceProp true n32_R n32_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n32_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s2 : SliceProp true n32_R n32_T (0xcccc,4,[2,0,3],false) :=
  mkSlice (w := 2) n32_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s3 : SliceProp true n32_R n32_T (0xf0f,3,[3,0,1],false) :=
  mkSlice (w := 0) n32_B n15_B n15_L (by decide +kernel)
def n32_Z : List SliceD := [(0xaaaa,3,[3,1,2],true),(0x3333,4,[0,2,3],false),(0xcccc,4,[2,0,3],false),(0xf0f,3,[3,0,1],false)]
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n32_s0
  · exact n32_s1
  · exact n32_s2
  · exact n32_s3
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[]),(2,[]),(1,[(2,0,1),(1,2,3)]),(2,[(3,0,1),(2,2,3)]),(1,[(2,0,1)]),(2,[(3,0,1)]),(2,[(0,1,2)]),(1,[(2,0,2)])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[[]],[1,4,5,6,7,8,9,10],[0,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [2,16,32,64,0x80,0x100,0x200,0x400]
def n32_QM : List Nat := [1,4,8,0x800,0x1000,0x2000,0x4000,0x8000]
def n32_C16 := toC16 n32_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n32_PM n32_QM n32_C16 [] := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_h : List Nat := [0,2,1,3,4,5,6,7,8,9]
def n32_d3 := [[DT,EU,GK,HL],[DT,EU,GK,GO],[AU,EU,GK,HL],[AU,EU,GK,GO]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l3 : LevelN true n32_T 3 n32_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0xb2c]) n32_cfg (LevelN_nil true n32_T 2) rfl rfl (by decide +kernel)
def n32_x3 := toC16 n32_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len3 : 4 = n32_d3.length := by decide +kernel
def n32_d4 := [[EU,GK,GX,HI],[AU,DT,EU,GK,HI],[AU,EU,GK,HI],[DJ,DT,EU,GK,HI],[AE,DT,EU,GK,HI],[DT,EU,GK,HI,ID],[BB,DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l4 : LevelN true n32_T 4 n32_d4 :=
  levelStep_fast (nl := 4) (nx := n32_x3) (hintWords 16 128 [0x9811dc0076076ba32010011]) n32_cfg n32_l3 n32_len3 rfl (by decide +kernel)
def n32_x4 := toC16 n32_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len4 : 7 = n32_d4.length := by decide +kernel
def n32_d5 := [[DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l5 : LevelN true n32_T 5 n32_d5 :=
  levelStep_fast (nl := 7) (nx := n32_x4) (hintWords 32 102 [0x201784421082210c410380d0316a0040310042]) n32_cfg n32_l4 n32_len4 rfl (by decide +kernel)
def n32_x5 := toC16 n32_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len5 : 1 = n32_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 6 :=
  lowSearch n32_B n32_l5 (by decide +kernel)
def n33_T : Nat := 0x388038803880388
def n33_R : List Nat := [0,1,2,3]
def n33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n33_B n31_B n31_L (by decide +kernel)
def n33_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n33_s0
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[],[3,7,8,9],[0,1,2,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [8,0x80,0x100,0x200]
def n33_QM : List Nat := [1,2,4,16,32,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n33_C16 := toC16 n33_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n33_PM n33_QM n33_C16 [] := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_h : List Nat := [0,1,2,3,4]
def n33_d4 := [[DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4 : LevelN true n33_T 4 n33_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x8d1000]) n33_cfg (LevelN_nil true n33_T 3) rfl rfl (by decide +kernel)
def n33_x4 := toC16 n33_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len4 : 1 = n33_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 5 :=
  lowSearch n33_B n33_l4 (by decide +kernel)
def n34_T : Nat := 0x1af01af01af01af0
def n34_R : List Nat := [0,1,2,3]
def n34_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s0 : SliceProp true n34_R n34_T (0x3333,4,[2,0,3],false) :=
  mkSlice (w := 0) n34_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s1 : SliceProp true n34_R n34_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n34_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s2 : SliceProp true n34_R n34_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n34_B n31_B n31_L (by decide +kernel)
def n34_Z : List SliceD := [(0x3333,4,[2,0,3],false),(0xcccc,4,[0,2,3],false),(0xff00,4,[0,1,2],false)]
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n34_s0
  · exact n34_s1
  · exact n34_s2
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(1,[(1,0,1)]),(1,[(1,0,1),(0,2,3)]),(1,[(2,0,1)])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[[]],[4,5,6,7,9,11,12],[0,1,2,3,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [16,32,64,0x80,0x200,0x800,0x1000]
def n34_QM : List Nat := [1,2,4,8,0x100,0x400,0x2000,0x4000,0x8000]
def n34_C16 := toC16 n34_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n34_PM n34_QM n34_C16 [] := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_h : List Nat := [0,1,2,4,3,5]
def n34_d3 := [[DT,EU,GK,GV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l3 : LevelN true n34_T 3 n34_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n34_cfg (LevelN_nil true n34_T 2) rfl rfl (by decide +kernel)
def n34_x3 := toC16 n34_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len3 : 1 = n34_d3.length := by decide +kernel
def n34_d4 := [[DE,DT,EU,GK,HI],[DT,EU,GK,GX,HI],[AU,DT,EU,GK,HI],[CD,DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l4 : LevelN true n34_T 4 n34_d4 :=
  levelStep_fast (nl := 1) (nx := n34_x3) (hintWords 8 170 [0x2aa2314d1]) n34_cfg n34_l3 n34_len3 rfl (by decide +kernel)
def n34_x4 := toC16 n34_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len4 : 4 = n34_d4.length := by decide +kernel
def n34_d5 := [[DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l5 : LevelN true n34_T 5 n34_d5 :=
  levelStep_fast (nl := 4) (nx := n34_x4) (hintWords 16 128 [0x1111210000009876211111]) n34_cfg n34_l4 n34_len4 rfl (by decide +kernel)
def n34_x5 := toC16 n34_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len5 : 1 = n34_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 6 :=
  lowSearch n34_B n34_l5 (by decide +kernel)
def n35_T : Nat := 0x7f007f007f007f0
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n35_B n31_B n31_L (by decide +kernel)
def n35_Z : List SliceD := [(0xaaaa,4,[2,1,3],false)]
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n35_s0
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[],[4,5,6,7,8,9,10],[0,1,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x400]
def n35_QM : List Nat := [1,2,4,8,0x800,0x1000,0x2000,0x4000,0x8000]
def n35_C16 := toC16 n35_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n35_PM n35_QM n35_C16 [] := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_h : List Nat := [0,1,2,3,4]
def n35_d4 := [[DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l4 : LevelN true n35_T 4 n35_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x4688000000]) n35_cfg (LevelN_nil true n35_T 3) rfl rfl (by decide +kernel)
def n35_x4 := toC16 n35_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len4 : 1 = n35_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 5 :=
  lowSearch n35_B n35_l4 (by decide +kernel)
def n36_T : Nat := 0x7a807a807a807a8
def n36_R : List Nat := [0,1,2,3]
def n36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s0 : SliceProp true n36_R n36_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n36_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s1 : SliceProp true n36_R n36_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n36_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s2 : SliceProp true n36_R n36_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n36_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s3 : SliceProp true n36_R n36_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n36_B n17_B n17_L (by decide +kernel)
def n36_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[3,0,1],false)]
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n36_s0
  · exact n36_s1
  · exact n36_s2
  · exact n36_s3
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(3,[])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[],[3,5,7,8,9,10],[0,1,2,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [8,32,0x80,0x100,0x200,0x400]
def n36_QM : List Nat := [1,2,4,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n36_C16 := toC16 n36_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n36_PM n36_QM n36_C16 [] := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_h : List Nat := [0,1,3,2]
def n36_d5 := [[DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5 : LevelN true n36_T 5 n36_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xff002005555004]) n36_cfg (LevelN_nil true n36_T 4) rfl rfl (by decide +kernel)
def n36_x5 := toC16 n36_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len5 : 1 = n36_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 6 :=
  lowSearch n36_B n36_l5 (by decide +kernel)
def n37_T : Nat := 0x35ff0a0035ff0a0
def n37_R : List Nat := [0,1,2,3,4]
def n37_E : List (Nat × Nat × Nat) := [(0,4,5),(1,24,26),(2,1,5),(3,4,12),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0xaaaaaaaa,5,[1,3,2,4],false) :=
  mkSlice (w := 1) n37_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s1 : SliceProp true n37_R n37_T (0xcccccccc,6,[2,0,3,4],false) :=
  mkSlice (w := 2) n37_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s2 : SliceProp true n37_R n37_T (0xffff0000,4,[2,3,1,0],true) :=
  mkSlice (w := 16) n37_B n8_B n8_L (by decide +kernel)
def n37_Z : List SliceD := [(0xaaaaaaaa,5,[1,3,2,4],false),(0xcccccccc,6,[2,0,3,4],false),(0xffff0000,4,[2,3,1,0],true)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n37_s0
  · exact n37_s1
  · exact n37_s2
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[(0,0,1)]),(1,[(2,1,2)]),(1,[]),(1,[(0,0,2)]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[(3,0,2)]),(1,[(0,0,3)]),(1,[(3,0,3)]),(1,[(0,2,3)]),(1,[(3,2,3)])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[],[5,7,12,13,14,15,16,17,18,19,20,22,24,25],[0,1,2,3,4,6,8,9,10,11,21,23,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [32,0x80,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x400000,0x1000000,0x2000000]
def n37_QM : List Nat := [1,2,4,8,16,64,0x100,0x200,0x400,0x800,0x200000,0x800000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n37_C16 := toC16 n37_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 13 13 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n37_PM n37_QM n37_C16 [] := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_h : List Nat := [0,4,1,2,3,5,6,7,8,9,10,11,12]
def n37_d6 := [[DT,EU,GK,HI,IF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6 : LevelN true n37_T 6 n37_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0xc11ba119876544114444444444444401100300000000200000]) n37_cfg (LevelN_nil true n37_T 5) rfl rfl (by decide +kernel)
def n37_x6 := toC16 n37_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len6 : 1 = n37_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 7 :=
  lowSearch n37_B n37_l6 (by decide +kernel)
def n38_T : Nat := 0x1616161616161616
def n38_R : List Nat := [0,1,2]
def n38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
def n38_Z : List SliceD := []
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by simp [n38_Z]
def n38_C : List (Nat × List (Nat × Nat × Nat)) := []
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,4],[0,3,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [2,4,16]
def n38_QM : List Nat := [1,8,32,64,0x80]
def n38_C16 := toC16 n38_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 0 0 31 3 5 32 0x421 0x7fff n38_PM n38_QM n38_C16 [] := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_h : List Nat := []
def n38_d1 := [[FQ,HD],[DT,EJ],[BJ,BV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l1 : LevelN true n38_T 1 n38_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n38_cfg (LevelN_nil true n38_T 0) rfl rfl (by decide +kernel)
def n38_x1 := toC16 n38_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len1 : 3 = n38_d1.length := by decide +kernel
def n38_d2 := [[DT,EU,GK],[DT,EU,GT],[BJ,EU,GK],[CU,GA,GK],[AU,FS,GK],[CU,GA,GT],[DT,FQ,HD],[DT,FS,GX],[FQ,HD],[AT,GA,GK],[BJ,EK,HD],[BV,DT,EU],[BV,DT,EK],[BV,DT,HD],[GA,GX,HD],[DH,EU,GX],[AU,EU,FF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l2 : LevelN true n38_T 2 n38_d2 :=
  levelStep_fast (nl := 3) (nx := n38_x1) (hintWords 16 128 [0x76c60220cd6cc]) n38_cfg n38_l1 n38_len1 rfl (by decide +kernel)
def n38_x2 := toC16 n38_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len2 : 17 = n38_d2.length := by decide +kernel
def n38_d3 := [[CU,DT,EU,GK],[DT,EU,GA,GK],[AU,DT,EU,GK],[AU,DE,EU,GK],[CT,DT,EU,GK],[CU,DT,EU,GT],[DT,EU,FQ,GK],[DT,EU,GT],[AT,DT,EU,GK],[BJ,EK,EU,GK],[BJ,DT,EU,GK],[BJ,EU,GK],[CU,DT,GA,GK],[CU,GA,GK],[AU,DT,EU,GX],[DT,EU,GX,HD],[AU,EU,GA,GK],[DH,DT,EU,GK],[DT,EU,GK,HE],[AZ,DT,EU,GK],[AQ,DT,EU,GK],[DT,EB,EU,GK],[CY,DT,EU,GK],[AU,BG,EU,GK],[AU,CD,DT,EU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l3 : LevelN true n38_T 3 n38_d3 :=
  levelStep_fast (nl := 17) (nx := n38_x2) (hintWords 128 73 [0x1690420aa461e80092120588f1c00a4e1332505a340c6014d04816e5663a30182c66e563240410a00060e301]) n38_cfg n38_l2 n38_len2 rfl (by decide +kernel)
def n38_x3 := toC16 n38_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len3 : 25 = n38_d3.length := by decide +kernel
def n38_d4 := [[CU,DT,EU,GK],[DT,EU,GA,GK],[AU,DT,EU,GK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4 : LevelN true n38_T 4 n38_d4 :=
  levelStep_fast (nl := 25) (nx := n38_x3) (hintWords 128 73 [0xf8607032e40d0ec252388320fc1325d61284e6c85ab336ca71af864e3835f0cdfbb6880fa82849b38d9c]) n38_cfg n38_l3 n38_len3 rfl (by decide +kernel)
def n38_x4 := toC16 n38_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len4 : 3 = n38_d4.length := by decide +kernel
def n38_d5 := [[DT,EU,GK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5 : LevelN true n38_T 5 n38_d5 :=
  levelStep_fast (nl := 3) (nx := n38_x4) (hintWords 32 102 [0x8a1497088359420]) n38_cfg n38_l4 n38_len4 rfl (by decide +kernel)
def n38_x5 := toC16 n38_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len5 : 1 = n38_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 6 :=
  lowSearch n38_B n38_l5 (by decide +kernel)
def n39_T : Nat := 0x77a077a077a077a
def n39_R : List Nat := [0,1,2,3]
def n39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s0 : SliceProp true n39_R n39_T (0xaaaa,4,[1,2,3],true) :=
  mkSlice (w := 1) n39_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s1 : SliceProp true n39_R n39_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n39_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s2 : SliceProp true n39_R n39_T (0xcccc,6,[0,2,3],false) :=
  mkSlice (w := 2) n39_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s3 : SliceProp true n39_R n39_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n39_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s4 : SliceProp true n39_R n39_T (0xff,4,[0,2,1],false) :=
  mkSlice (w := 0) n39_B n20_B n20_L (by decide +kernel)
def n39_Z : List SliceD := [(0xaaaa,4,[1,2,3],true),(0x3333,4,[0,2,3],false),(0xcccc,6,[0,2,3],false),(0xf0f,4,[0,3,1],false),(0xff,4,[0,2,1],false)]
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n39_s0
  · exact n39_s1
  · exact n39_s2
  · exact n39_s3
  · exact n39_s4
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(4,[]),(1,[]),(2,[]),(2,[(2,0,1)]),(2,[(2,0,2)]),(2,[(1,1,2)])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[],[1,3,4,5,6,8,9,10],[0,2,7,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [2,8,16,32,64,0x100,0x200,0x400]
def n39_QM : List Nat := [1,4,0x80,0x800,0x1000,0x2000,0x4000,0x8000]
def n39_C16 := toC16 n39_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 8 8 255 8 8 256 0x101010101010101 0xffffffffffffffff n39_PM n39_QM n39_C16 [] := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_h : List Nat := [0,4,1,2,3,5,6,7]
def n39_d6 := [[DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6 : LevelN true n39_T 6 n39_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x11e5388b846085044823]) n39_cfg (LevelN_nil true n39_T 5) rfl rfl (by decide +kernel)
def n39_x6 := toC16 n39_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len6 : 1 = n39_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 7 :=
  lowSearch n39_B n39_l6 (by decide +kernel)
def n40_T : Nat := 0x16aa16aa16aa16aa
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0x5555,4,[3,1,2],false) :=
  mkSlice (w := 0) n40_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s1 : SliceProp true n40_R n40_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n40_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s2 : SliceProp true n40_R n40_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n40_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s3 : SliceProp true n40_R n40_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n40_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s4 : SliceProp true n40_R n40_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n40_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s5 : SliceProp true n40_R n40_T (0xff00,6,[0,1,2],false) :=
  mkSlice (w := 8) n40_B n38_B n38_L (by decide +kernel)
def n40_Z : List SliceD := [(0x5555,4,[3,1,2],false),(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,6,[0,1,2],false)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n40_s0
  · exact n40_s1
  · exact n40_s2
  · exact n40_s3
  · exact n40_s4
  · exact n40_s5
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(4,[]),(0,[]),(1,[]),(3,[]),(5,[])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[],[1,3,5,7,9,10,12],[0,2,4,6,8,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [2,8,32,0x80,0x200,0x400,0x1000]
def n40_QM : List Nat := [1,4,16,64,0x100,0x800,0x2000,0x4000,0x8000]
def n40_C16 := toC16 n40_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n40_PM n40_QM n40_C16 [] := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_h : List Nat := [0,5,3,1,4,2]
def n40_d6 := [[DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6 : LevelN true n40_T 6 n40_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0xa61b2862b043aaa84c603]) n40_cfg (LevelN_nil true n40_T 5) rfl rfl (by decide +kernel)
def n40_x6 := toC16 n40_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len6 : 1 = n40_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 7 :=
  lowSearch n40_B n40_l6 (by decide +kernel)
def n41_T : Nat := 0x25e025e025e025e
def n41_R : List Nat := [0,1,2,3]
def n41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s0 : SliceProp true n41_R n41_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n41_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s1 : SliceProp true n41_R n41_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n41_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s2 : SliceProp true n41_R n41_T (0xff,4,[1,0,2],false) :=
  mkSlice (w := 0) n41_B n14_B n14_L (by decide +kernel)
def n41_Z : List SliceD := [(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false),(0xff,4,[1,0,2],false)]
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n41_s0
  · exact n41_s1
  · exact n41_s2
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(2,[(1,0,2)])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [2,4,8,16,64,0x200]
def n41_QM : List Nat := [1,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n41_C16 := toC16 n41_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n41_PM n41_QM n41_C16 [] := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_h : List Nat := [2,0,1,3]
def n41_d3 := [[AU,DT,HD,HI],[AK,DT,GK,HD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3 : LevelN true n41_T 3 n41_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n41_cfg (LevelN_nil true n41_T 2) rfl rfl (by decide +kernel)
def n41_x3 := toC16 n41_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len3 : 2 = n41_d3.length := by decide +kernel
def n41_d4 := [[DT,EU,GK,GX,HI],[AU,DT,EU,GK,HI],[DT,GK,HD,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l4 : LevelN true n41_T 4 n41_d4 :=
  levelStep_fast (nl := 2) (nx := n41_x3) (hintWords 8 170 [0x5619104]) n41_cfg n41_l3 n41_len3 rfl (by decide +kernel)
def n41_x4 := toC16 n41_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len4 : 3 = n41_d4.length := by decide +kernel
def n41_d5 := [[DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5 : LevelN true n41_T 5 n41_d5 :=
  levelStep_fast (nl := 3) (nx := n41_x4) (hintWords 8 170 [0x10412481388492160249]) n41_cfg n41_l4 n41_len4 rfl (by decide +kernel)
def n41_x5 := toC16 n41_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len5 : 1 = n41_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 6 :=
  lowSearch n41_B n41_l5 (by decide +kernel)
def n42_T : Nat := 0x25e5eaa025e5eaa
def n42_R : List Nat := [0,1,2,3,4]
def n42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,2,10),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0x33333333,7,[0,3,4,2],false) :=
  mkSlice (w := 0) n42_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s1 : SliceProp true n42_R n42_T (0xcccccccc,7,[0,2,3,4],false) :=
  mkSlice (w := 2) n42_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s2 : SliceProp true n42_R n42_T (0xf0f0f0f,6,[0,1,3,4],false) :=
  mkSlice (w := 0) n42_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s3 : SliceProp true n42_R n42_T (0x30303030,6,[0,3,4],false) :=
  mkSlice (w := 4) n42_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s4 : SliceProp true n42_R n42_T (0xff00ff,6,[1,0,4,2],false) :=
  mkSlice (w := 0) n42_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s5 : SliceProp true n42_R n42_T (0xff00ff00,6,[0,1,2,4],false) :=
  mkSlice (w := 8) n42_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s6 : SliceProp true n42_R n42_T (0xffff,6,[1,0,3,2],false) :=
  mkSlice (w := 0) n42_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s7 : SliceProp true n42_R n42_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n42_B n41_B n41_L (by decide +kernel)
def n42_Z : List SliceD := [(0x33333333,7,[0,3,4,2],false),(0xcccccccc,7,[0,2,3,4],false),(0xf0f0f0f,6,[0,1,3,4],false),(0x30303030,6,[0,3,4],false),(0xff00ff,6,[1,0,4,2],false),(0xff00ff00,6,[0,1,2,4],false),(0xffff,6,[1,0,3,2],false),(0xffff0000,6,[0,1,2,3],false)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n42_s0
  · exact n42_s1
  · exact n42_s2
  · exact n42_s3
  · exact n42_s4
  · exact n42_s5
  · exact n42_s6
  · exact n42_s7
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(1,[])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[],[1,3,5,7,9,10,11,12,14,17,18,19,20,22,25],[0,2,4,6,8,13,15,16,21,23,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [2,8,32,0x80,0x200,0x400,0x800,0x1000,0x4000,0x20000,0x40000,0x80000,0x100000,0x400000,0x2000000]
def n42_QM : List Nat := [1,4,16,64,0x100,0x2000,0x8000,0x10000,0x200000,0x800000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n42_C16 := toC16 n42_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 8 8 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n42_PM n42_QM n42_C16 [] := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_h : List Nat := [0,4,6,1,3,5,2,7]
def n42_d8 := [[DT,EU,GK,HI,IF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l8 : LevelN true n42_T 8 n42_d8 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x268eec5c8400000001c0bb5723291000]) n42_cfg (LevelN_nil true n42_T 7) rfl rfl (by decide +kernel)
def n42_x8 := toC16 n42_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len8 : 1 = n42_d8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 9 :=
  lowSearch n42_B n42_l8 (by decide +kernel)
def n43_T : Nat := 0xefa0efa0efa0efa
def n43_R : List Nat := [0,1,2,3]
def n43_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s0 : SliceProp true n43_R n43_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n43_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s1 : SliceProp true n43_R n43_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n43_B n14_B n14_L (by decide +kernel)
def n43_Z : List SliceD := [(0x3333,3,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n43_s0
  · exact n43_s1
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(1,0,1)]),(1,[(2,0,1)])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800]
def n43_QM : List Nat := [1,4,0x100,0x1000,0x2000,0x4000,0x8000]
def n43_C16 := toC16 n43_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n43_PM n43_QM n43_C16 [] := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_h : List Nat := [0,1,2,3]
def n43_d4 := [[DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l4 : LevelN true n43_T 4 n43_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x14e4]) n43_cfg (LevelN_nil true n43_T 3) rfl rfl (by decide +kernel)
def n43_x4 := toC16 n43_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len4 : 1 = n43_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 5 :=
  lowSearch n43_B n43_l4 (by decide +kernel)
def n44_T : Nat := 0x7e7e7e7e7e7e7e7e
def n44_R : List Nat := [0,1,2]
def n44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
def n44_Z : List SliceD := []
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by simp [n44_Z]
def n44_C : List (Nat × List (Nat × Nat × Nat)) := []
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,3,4,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [2,4,8,16,32,64]
def n44_QM : List Nat := [1,0x80]
def n44_C16 := toC16 n44_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 0 0 3 6 2 4 0x555 0xfff n44_PM n44_QM n44_C16 [] := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_h : List Nat := []
def n44_d2 := [[CU,GA,GK],[DT,EU,GM],[CY,EU,GK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l2 : LevelN true n44_T 2 n44_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n44_cfg (LevelN_nil true n44_T 1) rfl rfl (by decide +kernel)
def n44_x2 := toC16 n44_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len2 : 3 = n44_d2.length := by decide +kernel
def n44_d3 := [[CU,DT,EU,GK],[DT,EU,GA,GK],[AU,DT,EU,GK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l3 : LevelN true n44_T 3 n44_d3 :=
  levelStep_fast (nl := 3) (nx := n44_x2) (hintWords 16 128 [0xb400]) n44_cfg n44_l2 n44_len2 rfl (by decide +kernel)
def n44_x3 := toC16 n44_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len3 : 3 = n44_d3.length := by decide +kernel
def n44_d4 := [[DT,EU,GK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4 : LevelN true n44_T 4 n44_d4 :=
  levelStep_fast (nl := 3) (nx := n44_x3) (hintWords 32 102 [0x8a1497088359420]) n44_cfg n44_l3 n44_len3 rfl (by decide +kernel)
def n44_x4 := toC16 n44_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len4 : 1 = n44_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 5 :=
  lowSearch n44_B n44_l4 (by decide +kernel)
def n45_T : Nat := 0x6eea6eea6eea6eea
def n45_R : List Nat := [0,1,2,3]
def n45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0xcccc,5,[0,2,3],false) :=
  mkSlice (w := 2) n45_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s1 : SliceProp true n45_R n45_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n45_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s2 : SliceProp true n45_R n45_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n45_B n20_B n20_L (by decide +kernel)
def n45_Z : List SliceD := [(0xcccc,5,[0,2,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by
  simp only [n45_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n45_s0
  · exact n45_s1
  · exact n45_s2
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(0,[(0,0,1)]),(2,[(0,0,2)]),(1,[(0,0,2)]),(0,[(3,0,1)]),(1,[(2,0,2)]),(0,[(3,0,2),(2,1,3)]),(1,[(2,0,2),(2,1,3)]),(0,[(0,1,2)])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[[],[2]],[1,3,5,6,7,9,10,11,13,14],[0,2,4,8,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [2,8,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000]
def n45_QM : List Nat := [1,4,16,0x100,0x1000,0x8000]
def n45_C16 := toC16 n45_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 11 11 63 10 6 64 0x41041041041041 0xfffffffffffffff n45_PM n45_QM n45_C16 [] := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_h : List Nat := [0,1,2,4,3,6,5,10,8,7,9]
def n45_d3 := [[CD,DT,ER,GK],[DT,EN,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l3 : LevelN true n45_T 3 n45_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x94]) n45_cfg (LevelN_nil true n45_T 2) rfl rfl (by decide +kernel)
def n45_x3 := toC16 n45_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len3 : 2 = n45_d3.length := by decide +kernel
def n45_d4 := [[CD,DE,DT,EU,HI],[DD,DT,EU,GK,HI],[CE,DT,EU,GK,HI],[CC,DT,EU,GK,HI],[CD,DT,EU,GK,HO],[CD,DT,EC,EU,GK],[DF,DT,EU,GK,HI],[DF,DT,EU,HI],[CD,DT,EU,GB,HI],[DT,EU,GK,GW,HI],[AV,DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l4 : LevelN true n45_T 4 n45_d4 :=
  levelStep_fast (nl := 2) (nx := n45_x3) (hintWords 16 128 [0x702c12248887b54545540]) n45_cfg n45_l3 n45_len3 rfl (by decide +kernel)
def n45_x4 := toC16 n45_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len4 : 11 = n45_d4.length := by decide +kernel
def n45_d5 := [[DE,DT,EU,GK,HI],[CD,DT,EU,GK,HI],[DT,EU,GB,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l5 : LevelN true n45_T 5 n45_d5 :=
  levelStep_fast (nl := 11) (nx := n45_x4) (hintWords 32 102 [0x10000000021280a0a82af0a607568c04cc60180002fbc808427b80b304260008018c0358000c084c02c6108c00]) n45_cfg n45_l4 n45_len4 rfl (by decide +kernel)
def n45_x5 := toC16 n45_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len5 : 3 = n45_d5.length := by decide +kernel
def n45_d6 := [[DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l6 : LevelN true n45_T 6 n45_d6 :=
  levelStep_fast (nl := 3) (nx := n45_x5) (hintWords 16 128 [0x20d112211110011f22ec00b1111]) n45_cfg n45_l5 n45_len5 rfl (by decide +kernel)
def n45_x6 := toC16 n45_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len6 : 1 = n45_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 7 :=
  lowSearch n45_B n45_l6 (by decide +kernel)
def n46_T : Nat := 0x1818181818181818
def n46_R : List Nat := [0,1,2]
def n46_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
def n46_Z : List SliceD := []
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by simp [n46_Z]
def n46_C : List (Nat × List (Nat × Nat × Nat)) := []
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [8,16]
def n46_QM : List Nat := [1,2,4,32,64,0x80]
def n46_C16 := toC16 n46_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 0 0 63 2 6 64 65 0xfff n46_PM n46_QM n46_C16 [] := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_h : List Nat := []
def n46_d2 := [[CU,GA,GK],[DT,EU,GM],[DT,EE,EU],[DT,FS,GK],[BJ,EU,GK],[DH,EU,GK],[BN,DT,GK],[AU,CD,EU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l2 : LevelN true n46_T 2 n46_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n46_cfg (LevelN_nil true n46_T 1) rfl rfl (by decide +kernel)
def n46_x2 := toC16 n46_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len2 : 8 = n46_d2.length := by decide +kernel
def n46_d3 := [[CU,DT,EU,GK],[DT,EU,GA,GK],[BG,DT,EU,GK],[DE,DT,EU,GK],[DT,EU,GK,GX],[AU,DT,EU,GK],[BM,DT,EU,GK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l3 : LevelN true n46_T 3 n46_d3 :=
  levelStep_fast (nl := 8) (nx := n46_x2) (hintWords 16 128 [0xf76dc3a100]) n46_cfg n46_l2 n46_len2 rfl (by decide +kernel)
def n46_x3 := toC16 n46_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len3 : 7 = n46_d3.length := by decide +kernel
def n46_d4 := [[DT,EU,GK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l4 : LevelN true n46_T 4 n46_d4 :=
  levelStep_fast (nl := 7) (nx := n46_x3) (hintWords 16 128 [0x6cbad5439210]) n46_cfg n46_l3 n46_len3 rfl (by decide +kernel)
def n46_x4 := toC16 n46_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len4 : 1 = n46_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 5 :=
  lowSearch n46_B n46_l4 (by decide +kernel)
def n47_T : Nat := 0x8e8e8e8e8e8e8e8e
def n47_R : List Nat := [0,1,2]
def n47_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
def n47_Z : List SliceD := []
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by simp [n47_Z]
def n47_C : List (Nat × List (Nat × Nat × Nat)) := []
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [2,4,8,0x80]
def n47_QM : List Nat := [1,16,32,64]
def n47_C16 := toC16 n47_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 0 0 15 4 4 16 0x1111 0xffff n47_PM n47_QM n47_C16 [] := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_h : List Nat := []
def n47_d3 := [[DT,EU,GK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l3 : LevelN true n47_T 3 n47_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n47_cfg (LevelN_nil true n47_T 2) rfl rfl (by decide +kernel)
def n47_x3 := toC16 n47_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len3 : 1 = n47_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 4 :=
  lowSearch n47_B n47_l3 (by decide +kernel)
def n48_T : Nat := 0x178e178e178e178e
def n48_R : List Nat := [0,1,2,3]
def n48_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0x5555,3,[3,1,2],false) :=
  mkSlice (w := 0) n48_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s1 : SliceProp true n48_R n48_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n48_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s2 : SliceProp true n48_R n48_T (0x3333,3,[3,0,2],false) :=
  mkSlice (w := 0) n48_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s3 : SliceProp true n48_R n48_T (0xcccc,3,[3,2,0],true) :=
  mkSlice (w := 2) n48_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s4 : SliceProp true n48_R n48_T (0xf0f,5,[0,1,3],false) :=
  mkSlice (w := 0) n48_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s5 : SliceProp true n48_R n48_T (0xf0f0,5,[0,1,3],false) :=
  mkSlice (w := 4) n48_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s6 : SliceProp true n48_R n48_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n48_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s7 : SliceProp true n48_R n48_T (0xff00,4,[0,1,2],true) :=
  mkSlice (w := 8) n48_B n9_B n9_L (by decide +kernel)
def n48_Z : List SliceD := [(0x5555,3,[3,1,2],false),(0xaaaa,3,[3,2,1],true),(0x3333,3,[3,0,2],false),(0xcccc,3,[3,2,0],true),(0xf0f,5,[0,1,3],false),(0xf0f0,5,[0,1,3],false),(0xff,4,[0,1,2],false),(0xff00,4,[0,1,2],true)]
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
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(7,[]),(4,[(0,0,1)]),(5,[]),(4,[]),(6,[]),(4,[(1,0,1)]),(4,[(2,0,1)]),(5,[(0,0,1)]),(4,[(1,0,1),(0,0,1)]),(5,[(0,0,1),(1,0,1)]),(4,[(0,0,1),(1,0,1)]),(5,[(1,0,1)]),(5,[(1,0,1),(0,0,1)]),(5,[(1,0,2)]),(4,[(1,0,2)]),(5,[(3,1,2)]),(4,[(3,1,2)]),(4,[(0,0,2)]),(5,[(0,0,2)]),(4,[(2,0,2)]),(5,[(2,0,2)]),(5,[(2,0,1)]),(5,[(2,0,1),(1,2,3)]),(4,[(2,0,1),(1,2,3)]),(5,[(2,0,1),(2,2,3)]),(4,[(2,0,1),(2,2,3)]),(4,[(3,0,1),(2,2,3)]),(5,[(3,0,1),(2,2,3)]),(5,[(0,1,2),(1,0,3)]),(5,[(0,1,2),(2,0,3)]),(5,[(1,1,2),(0,0,3)]),(5,[(1,0,2),(3,1,3)]),(4,[(2,1,2),(1,0,3)]),(4,[(2,1,2),(2,0,3)]),(4,[(3,1,2),(1,0,3)]),(4,[(3,1,2),(2,0,3)])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[[],[0]],[1,2,3,7,8,9,10,12],[0,4,5,6,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [2,4,8,0x80,0x100,0x200,0x400,0x1000]
def n48_QM : List Nat := [1,16,32,64,0x800,0x2000,0x4000,0x8000]
def n48_C16 := toC16 n48_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 40 40 255 8 8 256 0x101010101010101 0xffffffffffffffff n48_PM n48_QM n48_C16 [] := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_h : List Nat := [0,1,4,8,3,2,7,6,5,9,14,10,15,11,13,25,12,17,18,19,20,21,22,23,24,26,27,16,30,31,28]
def n48_d1 := [[FO,HQ],[CZ,DB],[CU,DC],[GA,GU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l1 : LevelN true n48_T 1 n48_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n48_cfg (LevelN_nil true n48_T 0) rfl rfl (by decide +kernel)
def n48_x1 := toC16 n48_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len1 : 4 = n48_d1.length := by decide +kernel
def n48_d2 := [[GA,GT,HQ],[CP,FO,HI],[CP,CZ,HI],[CQ,DB,GA],[CU,FN,HQ],[AZ,CU,DB],[CO,CU,HQ],[AS,CU,DB],[CO,DB,GA],[AS,GA,HQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l2 : LevelN true n48_T 2 n48_d2 :=
  levelStep_fast (nl := 4) (nx := n48_x1) (hintWords 64 85 [0xae8a6baa9aa8a68a69a28]) n48_cfg n48_l1 n48_len1 rfl (by decide +kernel)
def n48_x2 := toC16 n48_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len2 : 10 = n48_d2.length := by decide +kernel
def n48_d3 := [[GA,GT,HI,HR],[CP,GA,GT,HI],[CU,FO,GA,HI],[CQ,CR,GA,HI],[CU,CZ,GA,HI],[CP,CQ,GA,HI],[CO,CP,DT,HI],[AS,CP,DT,HI],[CP,DT,GK,HQ],[CP,DB,DT,GK],[CU,GA,GK,HQ],[CU,DB,GA,GK],[CP,CU,FN,HI],[AZ,CP,CU,HI],[CO,CP,CU,HI],[AS,CP,CU,HI],[CP,CU,GK,HQ],[CP,CU,DB,GK],[CO,CP,GA,HI],[AS,CP,GA,HI],[CP,GA,GK,HQ],[CP,DB,GA,GK],[AI,CU,FN,HI],[AZ,CU,FT,HI],[DT,EG,EU,GK],[BH,CI,EU,GK],[DK,EI,EU,GK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l3 : LevelN true n48_T 3 n48_d3 :=
  levelStep_fast (nl := 10) (nx := n48_x2) (hintWords 64 85 [0xc31c69c2abeebeaba9b6aa6cb6bb28aabaa9a68]) n48_cfg n48_l2 n48_len2 rfl (by decide +kernel)
def n48_x3 := toC16 n48_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len3 : 27 = n48_d3.length := by decide +kernel
def n48_d4 := [[CU,GA,GK,HI],[DT,EU,GT,HI,HR],[CR,DT,EU,GT,HI],[CU,GA,GT,HI],[CQ,DT,EU,HI,HR],[CQ,CR,DT,EU,HI],[CQ,CU,GA,HI],[CU,GA,GK,HI,HR],[CR,CU,GA,GK,HI],[CP,DT,EU,GK,HI],[CP,DT,GK,HI],[CP,CU,GA,GK,HI],[CP,CU,GK,HI],[CP,GA,GK,HI],[CU,FN,GA,HI],[AZ,CU,GA,HI],[CU,FT,GA,GK,HI],[AI,CU,GA,GK,HI],[CS,DT,EU,GK,HI],[DT,EH,EU,GK,HI],[BI,DT,EU,GK,HI],[DT,EU,FV,GK,HI],[DT,EU,FN,FT,HI],[AI,DT,EU,FN,HI],[AZ,DT,EU,FT,HI],[AI,AZ,DT,EU,HI],[DT,EF,EU,GK,HN],[BG,DT,EU,GK,HN],[BG,DT,EF,EU,GK],[BH,DT,EU,GK,HU],[BU,DT,EU,GK],[BP,DJ,DT,EU,GK],[BT,DT,EU,GK],[BO,DK,DT,EU,GK],[AE,DT,EU,FK,GK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l4 : LevelN true n48_T 4 n48_d4 :=
  levelStep_fast (nl := 27) (nx := n48_x3) (hintWords 128 73 [0xe20b1f0102380b418a80817af1dba000000072e1bb60005ab45aa59b21a398b05eb800102004040c1d5a85601680583800c5635500503002900a00810000080,0x5bbb0a05c8106d88816c23f7c0000100f9f817e05a81]) n48_cfg n48_l3 n48_len3 rfl (by decide +kernel)
def n48_x4 := toC16 n48_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len4 : 35 = n48_d4.length := by decide +kernel
def n48_d5 := [[CU,DT,EU,GK,HI],[DT,EU,GA,GK,HI],[BG,DT,EU,GK,HI],[BG,CU,EU,GK,HI],[CU,DT,EU,GT,HI],[CQ,CU,DT,EU,HI],[CU,DT,EU,GK,HI,HR],[CR,CU,DT,EU,GK,HI],[CU,DT,EU,GA,GK,HI],[CU,DT,GA,GK,HI],[CU,GA,GK,HI],[CU,DT,EU,GK,HI,HS],[BO,CU,DT,EU,GK,HI],[BG,DT,GA,GK,HI],[DJ,DT,EU,GA,GK,HI],[AE,DT,EU,GA,GK,HI],[DT,EU,FN,GA,HI],[AZ,DT,EU,GA,HI],[DT,EU,FT,GA,GK,HI],[AI,DT,EU,GA,GK,HI],[BG,DT,EU,GK,HI,HM],[BG,DT,EU,GK,HM],[DT,EU,GK,HM],[BG,DT,EU,FJ,GK,HI],[BG,DT,EU,FJ,GK],[DT,EF,EU,GK],[BG,BX,DT,EU,GK,HI],[BG,BX,DT,GK,HI],[BG,DT,EU,GK,HI,HS],[BG,CH,DT,EU,GK,HI],[BG,DT,EQ,EU,GK,HI],[AE,BX,DT,EU,GK,HI],[DT,EU,FW,GK,HI],[BH,DT,EU,GK,HI],[DJ,DT,EU,GK,HS],[DJ,DT,EU,GK,HU],[DL,DT,EU,GK,HI],[BP,DT,EU,GK,HI],[DT,DX,EU,GK,HI],[DK,DT,EU,GK,HI],[AE,CH,DT,EU,GK],[AE,BO,DT,EU,GK],[DT,EI,EU,GK,HI],[CW,DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l5 : LevelN true n48_T 5 n48_d5 :=
  levelStep_fast (nl := 35) (nx := n48_x4) (hintZip n48_h 603 (hintWords 32 102 [0x1f07c050000702000f941f07c06400a00000028000f9402000a00006300042000c0580200002208c27484263040008420f940007ca018040318003a00008000,0x2e0f8436a83e10840000820f800429693f87e004a2e53941f87e1fb83f57c1f07e00fec1fffc21080200802008000f8400035010259ff801ff8be3003ff003e5,0x2f80800001f0084210882208992684010340c83e0200800007f068190100000fe00043fffc610ffe2f87e1f84810843f204c1487e1f9c2909021087e408438,0x1f280630002001807014010000100461384c0084a11fc21084a317c62f8c5ff8c41080200001f08020fffffff0bd28c6319463287a1e07e1284611900007c1e,0x10000110401384c1004a2087e1284222109f20be10948010884310e4084010800207c0408040300e00808000043087e2194a217c210041f083e00007f18000,0x307c0020c0101807004040001f1840108c6109c2609020084610fc8108442084a518be310021f803f0001f083e200040f80a0080021000601c05]) (hintWords 128 73 [0x24471d16b8fa74454282fbd7579944879f33188772e5cd972c17ee603e71060377ef9b60bea1dba72e1bb660bd72b6ad19b262c16aa5eb14ae5ab15aa52a1428,0x27da9a44ad9a64a5])) n48_cfg n48_l4 n48_len4 rfl (by decide +kernel)
def n48_x5 := toC16 n48_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len5 : 44 = n48_d5.length := by decide +kernel
def n48_d6 := [[CU,DT,EU,GK,HI],[DT,EU,GA,GK,HI],[BG,DT,EU,GK,HI],[DJ,DT,EU,GK,HI],[DT,EU,GK,HI,HS],[AE,DT,EU,GK,HI],[BO,DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l6 : LevelN true n48_T 6 n48_d6 :=
  levelStep_fast (nl := 44) (nx := n48_x5) (hintWords 128 73 [0x16e05b011e044e1ac070816a0d95d62c05851615a02be08282160b00066002801602b82560195d62c042f080022e10003875a143000c1960b0e02b5704a9580,0x1400c80df0e13506ac06d1101f8400f823d78200071418006321c0296a0d42b003c48f12200847610088741c0860ce4786021c3b8120f183c40c78312d5503,0x1102480c402cc4040820408092c2082a58b1510202000928215005807200d8008102038810003081003a881003a0810002040064519140f9838c0cc831514044,0x30023806e00204081c204001820401ec20401e8204002020008102060810084021c204081024d081008403e020408102770848891241040108042040928201,0x80810404f810203102019306504510810408284c994e20c1b4102040710201861020184080e988100e908100c204081288408102042e60c1709402040810017]) n48_cfg n48_l5 n48_len5 rfl (by decide +kernel)
def n48_x6 := toC16 n48_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len6 : 7 = n48_d6.length := by decide +kernel
def n48_d7 := [[DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l7 : LevelN true n48_T 7 n48_d7 :=
  levelStep_fast (nl := 7) (nx := n48_x6) (hintWords 64 85 [0x187187bb4cf21c6187d6db2b1c6187c6aa68]) n48_cfg n48_l6 n48_len6 rfl (by decide +kernel)
def n48_x7 := toC16 n48_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len7 : 1 = n48_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 8 :=
  lowSearch n48_B n48_l7 (by decide +kernel)
def n49_T : Nat := 0x8ee08ee08ee08ee0
def n49_R : List Nat := [0,1,2,3]
def n49_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s0 : SliceProp true n49_R n49_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n49_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s1 : SliceProp true n49_R n49_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n49_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s2 : SliceProp true n49_R n49_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n49_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s3 : SliceProp true n49_R n49_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n49_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s4 : SliceProp true n49_R n49_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n49_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s5 : SliceProp true n49_R n49_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n49_B n47_B n47_L (by decide +kernel)
def n49_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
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
def n49_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(4,[]),(5,[]),(0,[]),(3,[]),(2,[])]
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[[]],[5,6,7,9,10,11,15],[0,1,2,3,4,8,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [32,64,0x80,0x200,0x400,0x800,0x8000]
def n49_QM : List Nat := [1,2,4,8,16,0x100,0x1000,0x2000,0x4000]
def n49_C16 := toC16 n49_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n49_PM n49_QM n49_C16 [] := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_h : List Nat := [1,2,0,3,4,5]
def n49_d5 := [[DT,EU,GB,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l5 : LevelN true n49_T 5 n49_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x144924a9650c3]) n49_cfg (LevelN_nil true n49_T 4) rfl rfl (by decide +kernel)
def n49_x5 := toC16 n49_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len5 : 1 = n49_d5.length := by decide +kernel
def n49_d6 := [[DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l6 : LevelN true n49_T 6 n49_d6 :=
  levelStep_fast (nl := 1) (nx := n49_x5) (hintWords 8 170 [0x28e89584d09304b103]) n49_cfg n49_l5 n49_len5 rfl (by decide +kernel)
def n49_x6 := toC16 n49_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len6 : 1 = n49_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 7 :=
  lowSearch n49_B n49_l6 (by decide +kernel)
def n50_T : Nat := 0xe880e880e880e880
def n50_R : List Nat := [0,1,2,3]
def n50_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s0 : SliceProp true n50_R n50_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n50_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s1 : SliceProp true n50_R n50_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n50_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s2 : SliceProp true n50_R n50_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n50_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s3 : SliceProp true n50_R n50_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n50_B n9_B n9_L (by decide +kernel)
def n50_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by
  simp only [n50_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n50_s0
  · exact n50_s1
  · exact n50_s2
  · exact n50_s3
def n50_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[[],[2],[1],[2,1,2],[0],[0,2],[0,1],[0,2,1,2],[1,0,2,1],[2,1,0,1,2],[2,1,0,2,1,2]],[7,11,13,14,15],[0,1,2,3,4,5,6,8,9,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [0x80,0x800,0x2000,0x4000,0x8000]
def n50_QM : List Nat := [1,2,4,8,16,32,64,0x100,0x200,0x400,0x1000]
def n50_C16 := toC16 n50_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 4 4 2047 5 11 2048 0x100200400801 0x7fffffffffffff n50_PM n50_QM n50_C16 [] := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_h : List Nat := [0,1,2,3]
def n50_d3 := [[BK,EU,GK,HI],[CU,DE,EK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l3 : LevelN true n50_T 3 n50_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [1]) n50_cfg (LevelN_nil true n50_T 2) rfl rfl (by decide +kernel)
def n50_x3 := toC16 n50_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len3 : 2 = n50_d3.length := by decide +kernel
def n50_d4 := [[CT,DT,EU,GK,HI],[AV,DT,EU,GK,HI],[CU,DE,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l4 : LevelN true n50_T 4 n50_d4 :=
  levelStep_fast (nl := 2) (nx := n50_x3) (hintWords 32 102 [0xa1106c3]) n50_cfg n50_l3 n50_len3 rfl (by decide +kernel)
def n50_x4 := toC16 n50_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len4 : 3 = n50_d4.length := by decide +kernel
def n50_d5 := [[CU,DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l5 : LevelN true n50_T 5 n50_d5 :=
  levelStep_fast (nl := 3) (nx := n50_x4) (hintWords 64 85 [0x15414802401800400008c30c7742084000001]) n50_cfg n50_l4 n50_len4 rfl (by decide +kernel)
def n50_x5 := toC16 n50_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len5 : 1 = n50_d5.length := by decide +kernel
def n50_d6 := [[DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l6 : LevelN true n50_T 6 n50_d6 :=
  levelStep_fast (nl := 1) (nx := n50_x5) (hintWords 16 128 [0x232c131b121a030702060104]) n50_cfg n50_l5 n50_len5 rfl (by decide +kernel)
def n50_x6 := toC16 n50_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len6 : 1 = n50_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 7 :=
  lowSearch n50_B n50_l6 (by decide +kernel)
def n51_T : Nat := 0x177f8ee0177f8ee0
def n51_R : List Nat := [0,1,2,3,4]
def n51_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s0 : SliceProp true n51_R n51_T (0xaaaaaaaa,8,[1,2,3,4],false) :=
  mkSlice (w := 1) n51_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s1 : SliceProp true n51_R n51_T (0xf0f0f0f,7,[4,3,0,1],false) :=
  mkSlice (w := 0) n51_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s2 : SliceProp true n51_R n51_T (0xf0f0f0f0,8,[0,1,3,4],false) :=
  mkSlice (w := 4) n51_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s3 : SliceProp true n51_R n51_T (0xff00ff,7,[4,2,0,1],false) :=
  mkSlice (w := 0) n51_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s4 : SliceProp true n51_R n51_T (0xff00ff00,8,[0,1,2,4],false) :=
  mkSlice (w := 8) n51_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s5 : SliceProp true n51_R n51_T (0xffff,7,[0,1,2,3],false) :=
  mkSlice (w := 0) n51_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s6 : SliceProp true n51_R n51_T (0xffff0000,7,[0,1,2,3],true) :=
  mkSlice (w := 16) n51_B n50_B n50_L (by decide +kernel)
def n51_Z : List SliceD := [(0xaaaaaaaa,8,[1,2,3,4],false),(0xf0f0f0f,7,[4,3,0,1],false),(0xf0f0f0f0,8,[0,1,3,4],false),(0xff00ff,7,[4,2,0,1],false),(0xff00ff00,8,[0,1,2,4],false),(0xffff,7,[0,1,2,3],false),(0xffff0000,7,[0,1,2,3],true)]
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by
  simp only [n51_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n51_s0
  · exact n51_s1
  · exact n51_s2
  · exact n51_s3
  · exact n51_s4
  · exact n51_s5
  · exact n51_s6
def n51_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(1,[]),(3,[]),(0,[]),(2,[]),(4,[]),(6,[])]
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[],[5,6,7,9,10,11,15,16,17,18,19,20,21,22,24,25,26,28],[0,1,2,3,4,8,12,13,14,23,27,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [32,64,0x80,0x200,0x400,0x800,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000]
def n51_QM : List Nat := [1,2,4,8,16,0x100,0x1000,0x2000,0x4000,0x800000,0x8000000,0x20000000,0x40000000,0x80000000]
def n51_C16 := toC16 n51_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 7 7 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n51_PM n51_QM n51_C16 [] := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_h : List Nat := [0,6,1,4,2,3,5]
def n51_d9 := [[DT,EU,GK,HI,IF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l9 : LevelN true n51_T 9 n51_d9 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x1b01b04611b056a3211b056a3216db]) n51_cfg (LevelN_nil true n51_T 8) rfl rfl (by decide +kernel)
def n51_x9 := toC16 n51_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len9 : 1 = n51_d9.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 10 :=
  lowSearch n51_B n51_l9 (by decide +kernel)
def n52_T : Nat := 0x2ccc2ccc2ccc2ccc
def n52_R : List Nat := [0,1,2,3]
def n52_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s0 : SliceProp true n52_R n52_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n52_B n22_B n22_L (by decide +kernel)
def n52_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by
  simp only [n52_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n52_s0
def n52_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[],[2,3,6,7,10,11,13],[0,1,4,5,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [4,8,64,0x80,0x400,0x800,0x2000]
def n52_QM : List Nat := [1,2,16,32,0x100,0x200,0x1000,0x4000,0x8000]
def n52_C16 := toC16 n52_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n52_PM n52_QM n52_C16 [] := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_h : List Nat := [0,1,2,3,4]
def n52_d4 := [[DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l4 : LevelN true n52_T 4 n52_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23011]) n52_cfg (LevelN_nil true n52_T 3) rfl rfl (by decide +kernel)
def n52_x4 := toC16 n52_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len4 : 1 = n52_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_L : LowN true n52_R n52_T 5 :=
  lowSearch n52_B n52_l4 (by decide +kernel)
def n53_T : Nat := 0x8f008f008f008f0
def n53_R : List Nat := [0,1,2,3]
def n53_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s0 : SliceProp true n53_R n53_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n53_B n22_B n22_L (by decide +kernel)
def n53_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n53_Z_ok : ∀ s ∈ n53_Z, SliceProp true n53_R n53_T s := by
  simp only [n53_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n53_s0
def n53_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[],[],[4,5,6,7,11],[0,1,2,3,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t :=
  mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [16,32,64,0x80,0x800]
def n53_QM : List Nat := [1,2,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n53_C16 := toC16 n53_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n53_PM n53_QM n53_C16 [] := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_h : List Nat := [0,1,2,3,4]
def n53_d4 := [[DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l4 : LevelN true n53_T 4 n53_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x4688000000]) n53_cfg (LevelN_nil true n53_T 3) rfl rfl (by decide +kernel)
def n53_x4 := toC16 n53_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len4 : 1 = n53_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_L : LowN true n53_R n53_T 5 :=
  lowSearch n53_B n53_l4 (by decide +kernel)
def n54_T : Nat := 0x388ff000388ff00
def n54_R : List Nat := [0,1,2,3,4]
def n54_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,24,28),(3,0,8),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0xaaaaaaaa,6,[1,2,3,4],false) :=
  mkSlice (w := 1) n54_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s1 : SliceProp true n54_R n54_T (0xc0c0c0c,4,[0,3,4],false) :=
  mkSlice (w := 2) n54_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s2 : SliceProp true n54_R n54_T (0xf0f0f0f,5,[0,3,1,4],false) :=
  mkSlice (w := 0) n54_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s3 : SliceProp true n54_R n54_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n54_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s4 : SliceProp true n54_R n54_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n54_B n33_B n33_L (by decide +kernel)
def n54_Z : List SliceD := [(0xaaaaaaaa,6,[1,2,3,4],false),(0xc0c0c0c,4,[0,3,4],false),(0xf0f0f0f,5,[0,3,1,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n54_s0
  · exact n54_s1
  · exact n54_s2
  · exact n54_s3
  · exact n54_s4
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(4,[]),(3,[])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[],[8,9,10,11,12,13,14,15,19,23,24,25],[0,1,2,3,4,5,6,7,16,17,18,20,21,22,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x800000,0x1000000,0x2000000]
def n54_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n54_C16 := toC16 n54_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 5 5 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n54_PM n54_QM n54_C16 [] := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_h : List Nat := [0,3,1,2,4]
def n54_d6 := [[DT,EU,GK,HI,IF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6 : LevelN true n54_T 6 n54_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x1b6d800080001b6db24900401b6db492480009249]) n54_cfg (LevelN_nil true n54_T 5) rfl rfl (by decide +kernel)
def n54_x6 := toC16 n54_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len6 : 1 = n54_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 7 :=
  lowSearch n54_B n54_l6 (by decide +kernel)
def n55_T : Nat := 0x1bfc1bfc1bfc1bfc
def n55_R : List Nat := [0,1,2,3]
def n55_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_B : baseOK n55_T n55_R n55_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s0 : SliceProp true n55_R n55_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n55_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s1 : SliceProp true n55_R n55_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n55_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s2 : SliceProp true n55_R n55_T (0x3333,4,[2,3,0],false) :=
  mkSlice (w := 0) n55_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s3 : SliceProp true n55_R n55_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n55_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s4 : SliceProp true n55_R n55_T (0xff00,3,[2,1,0],true) :=
  mkSlice (w := 8) n55_B n23_B n23_L (by decide +kernel)
def n55_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[2,3,0],false),(0xf0f,4,[0,1,3],false),(0xff00,3,[2,1,0],true)]
theorem n55_Z_ok : ∀ s ∈ n55_Z, SliceProp true n55_R n55_T s := by
  simp only [n55_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n55_s0
  · exact n55_s1
  · exact n55_s2
  · exact n55_s3
  · exact n55_s4
def n55_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(2,[]),(0,[]),(1,[]),(3,[]),(2,[(0,1,2)]),(3,[(0,0,2)]),(2,[(2,1,2)]),(3,[(3,0,2)]),(1,[(1,0,1)]),(0,[(1,0,1)]),(2,[(2,0,2)]),(2,[(0,0,2)]),(1,[(1,0,2)]),(0,[(1,0,2)])]
def n55_t : Tabs := (n55_C.map (mkCut true n55_Z),[],[[]],[2,3,4,5,6,7,8,9,11,12],[0,1,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_tp : TabsP true n55_R n55_T n55_t :=
  mkTabsP (cutsGood n55_Z_ok (by decide +kernel)) (by decide +kernel)
def n55_PM : List Nat := [4,8,16,32,64,0x80,0x100,0x200,0x800,0x1000]
def n55_QM : List Nat := [1,2,0x400,0x2000,0x4000,0x8000]
def n55_C16 := toC16 n55_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_cfg : DagCfg true n55_R n55_T n55_E n55_t 15 15 63 10 6 64 0x41041041041041 0xfffffffffffffff n55_PM n55_QM n55_C16 [] := mkDagCfg n55_B n55_tp (by decide +kernel)
def n55_h : List Nat := [0,2,3,1,4,5,7,6,8,10,14,11,12,9,13]
def n55_d3 := [[CG,EU,GK,HI],[DI,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l3 : LevelN true n55_T 3 n55_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n55_cfg (LevelN_nil true n55_T 2) rfl rfl (by decide +kernel)
def n55_x3 := toC16 n55_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len3 : 2 = n55_d3.length := by decide +kernel
def n55_d4 := [[DJ,EU,GK,HD,HI],[BO,DJ,EU,GK,HI],[BB,DJ,EU,GK,HI],[CH,EU,GK,HD,HI],[BO,CH,EU,GK,HI],[BB,CH,EU,GK,HI],[DH,EU,GK,HD,HI],[CF,EU,GK,HD,HI],[BO,DT,GK,HD,HI],[BB,DT,EU,HD,HI],[DT,EU,GK,GY,HI],[AR,DT,EU,GK,HI],[BD,DT,EU,GK,HI],[DT,EU,GK,GN,HI],[BQ,DT,EU,GK,HI],[DT,EU,FE,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l4 : LevelN true n55_T 4 n55_d4 :=
  levelStep_fast (nl := 2) (nx := n55_x3) (hintWords 32 102 [0x10c620018b80de2]) n55_cfg n55_l3 n55_len3 rfl (by decide +kernel)
def n55_x4 := toC16 n55_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len4 : 16 = n55_d4.length := by decide +kernel
def n55_d5 := [[DJ,EU,GK,HI],[CH,EU,GK,HI],[DT,EU,GK,HD,HI],[DT,EU,GK,HI,HU],[BO,DT,EU,GK,HI],[DT,EU,GK,HI,ID],[BB,DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l5 : LevelN true n55_T 5 n55_d5 :=
  levelStep_fast (nl := 16) (nx := n55_x4) (hintWords 32 102 [0x360010010000118060008020002dd0019c1021b84812042193c7618862a894a0a6800226001d0791c4210c6318c6718cf1000d0000a62bca3108421084510845,0x401098a44840003af04431880001000013a000460180020080073801004379c02126b840004318800]) n55_cfg n55_l4 n55_len4 rfl (by decide +kernel)
def n55_x5 := toC16 n55_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len5 : 7 = n55_d5.length := by decide +kernel
def n55_d6 := [[DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l6 : LevelN true n55_T 6 n55_d6 :=
  levelStep_fast (nl := 7) (nx := n55_x5) (hintWords 32 102 [0x2a4a1261904818860310de21886208861]) n55_cfg n55_l5 n55_len5 rfl (by decide +kernel)
def n55_x6 := toC16 n55_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len6 : 1 = n55_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_L : LowN true n55_R n55_T 7 :=
  lowSearch n55_B n55_l6 (by decide +kernel)
def n56_T : Nat := 0xff80ff80ff80ff8
def n56_R : List Nat := [0,1,2,3]
def n56_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_B : baseOK n56_T n56_R n56_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s0 : SliceProp true n56_R n56_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n56_B n14_B n14_L (by decide +kernel)
def n56_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n56_Z_ok : ∀ s ∈ n56_Z, SliceProp true n56_R n56_T s := by
  simp only [n56_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n56_s0
def n56_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n56_t : Tabs := (n56_C.map (mkCut true n56_Z),[],[],[3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_tp : TabsP true n56_R n56_T n56_t :=
  mkTabsP (cutsGood n56_Z_ok (by decide +kernel)) (by decide +kernel)
def n56_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x400,0x800]
def n56_QM : List Nat := [1,2,4,0x1000,0x2000,0x4000,0x8000]
def n56_C16 := toC16 n56_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_cfg : DagCfg true n56_R n56_T n56_E n56_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n56_PM n56_QM n56_C16 [] := mkDagCfg n56_B n56_tp (by decide +kernel)
def n56_h : List Nat := [0,1,2,3,4]
def n56_d4 := [[DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l4 : LevelN true n56_T 4 n56_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x4688000000]) n56_cfg (LevelN_nil true n56_T 3) rfl rfl (by decide +kernel)
def n56_x4 := toC16 n56_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len4 : 1 = n56_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_L : LowN true n56_R n56_T 5 :=
  lowSearch n56_B n56_l4 (by decide +kernel)
def n57_T : Nat := 0xafc0afc0afc0afc
def n57_R : List Nat := [0,1,2,3]
def n57_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_B : baseOK n57_T n57_R n57_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s0 : SliceProp true n57_R n57_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n57_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s1 : SliceProp true n57_R n57_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n57_B n23_B n23_L (by decide +kernel)
def n57_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xf0f,3,[0,1,3],false)]
theorem n57_Z_ok : ∀ s ∈ n57_Z, SliceProp true n57_R n57_T s := by
  simp only [n57_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n57_s0
  · exact n57_s1
def n57_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n57_t : Tabs := (n57_C.map (mkCut true n57_Z),[],[],[2,3,4,5,6,7,9,11],[0,1,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_tp : TabsP true n57_R n57_T n57_t :=
  mkTabsP (cutsGood n57_Z_ok (by decide +kernel)) (by decide +kernel)
def n57_PM : List Nat := [4,8,16,32,64,0x80,0x200,0x800]
def n57_QM : List Nat := [1,2,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n57_C16 := toC16 n57_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_cfg : DagCfg true n57_R n57_T n57_E n57_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n57_PM n57_QM n57_C16 [] := mkDagCfg n57_B n57_tp (by decide +kernel)
def n57_h : List Nat := [0,1,2,3]
def n57_d4 := [[DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l4 : LevelN true n57_T 4 n57_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xe050]) n57_cfg (LevelN_nil true n57_T 3) rfl rfl (by decide +kernel)
def n57_x4 := toC16 n57_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len4 : 1 = n57_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_L : LowN true n57_R n57_T 5 :=
  lowSearch n57_B n57_l4 (by decide +kernel)
def n58_T : Nat := 0xacf0acf0acf0acf0
def n58_R : List Nat := [0,1,2,3]
def n58_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_B : baseOK n58_T n58_R n58_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s0 : SliceProp true n58_R n58_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n58_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s1 : SliceProp true n58_R n58_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n58_B n23_B n23_L (by decide +kernel)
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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_cfg : DagCfg true n58_R n58_T n58_E n58_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n58_PM n58_QM n58_C16 [] := mkDagCfg n58_B n58_tp (by decide +kernel)
def n58_h : List Nat := [2,3,0,1]
def n58_d4 := [[DT,EU,GK,HI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l4 : LevelN true n58_T 4 n58_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xafa4]) n58_cfg (LevelN_nil true n58_T 3) rfl rfl (by decide +kernel)
def n58_x4 := toC16 n58_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_len4 : 1 = n58_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_L : LowN true n58_R n58_T 5 :=
  lowSearch n58_B n58_l4 (by decide +kernel)
def n59_T : Nat := 0x3cfffa003cfffa0
def n59_R : List Nat := [0,1,2,3,4]
def n59_E : List (Nat × Nat × Nat) := [(0,4,5),(1,20,22),(2,1,5),(3,0,8),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_B : baseOK n59_T n59_R n59_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s0 : SliceProp true n59_R n59_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n59_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s1 : SliceProp true n59_R n59_T (0xaaaaaaaa,7,[1,2,3,4],false) :=
  mkSlice (w := 1) n59_B n55_B n55_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s2 : SliceProp true n59_R n59_T (0x33333333,5,[3,0,4,2],false) :=
  mkSlice (w := 0) n59_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s3 : SliceProp true n59_R n59_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n59_B n56_B n56_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s4 : SliceProp true n59_R n59_T (0x5050505,4,[3,4,1],false) :=
  mkSlice (w := 0) n59_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s5 : SliceProp true n59_R n59_T (0xf0f0f0f0,5,[1,0,3,4],false) :=
  mkSlice (w := 4) n59_B n57_B n57_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s6 : SliceProp true n59_R n59_T (0xff00ff,5,[1,0,4,2],false) :=
  mkSlice (w := 0) n59_B n58_B n58_L (by decide +kernel)
def n59_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0xaaaaaaaa,7,[1,2,3,4],false),(0x33333333,5,[3,0,4,2],false),(0xcccccccc,5,[0,2,3,4],false),(0x5050505,4,[3,4,1],false),(0xf0f0f0f0,5,[1,0,3,4],false),(0xff00ff,5,[1,0,4,2],false)]
theorem n59_Z_ok : ∀ s ∈ n59_Z, SliceProp true n59_R n59_T s := by
  simp only [n59_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n59_s0
  · exact n59_s1
  · exact n59_s2
  · exact n59_s3
  · exact n59_s4
  · exact n59_s5
  · exact n59_s6
def n59_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(2,[]),(6,[]),(0,[]),(4,[]),(3,[]),(1,[]),(1,[(0,0,3)]),(1,[(3,0,3)]),(1,[(1,2,3)]),(1,[(3,2,3)])]
def n59_t : Tabs := (n59_C.map (mkCut true n59_Z),[],[],[5,7,8,9,10,11,12,13,14,15,16,17,18,19,22,23,24,25],[0,1,2,3,4,6,20,21,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_tp : TabsP true n59_R n59_T n59_t :=
  mkTabsP (cutsGood n59_Z_ok (by decide +kernel)) (by decide +kernel)
def n59_PM : List Nat := [32,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x400000,0x800000,0x1000000,0x2000000]
def n59_QM : List Nat := [1,2,4,8,16,64,0x100000,0x200000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n59_C16 := toC16 n59_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_cfg : DagCfg true n59_R n59_T n59_E n59_t 11 11 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n59_PM n59_QM n59_C16 [] := mkDagCfg n59_B n59_tp (by decide +kernel)
def n59_h : List Nat := [4,0,2,1,3,5,6,7,8,9,10]
def n59_d7 := [[DT,EU,GK,HI,IF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l7 : LevelN true n59_T 7 n59_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0xa29204040402851571215240013346342346326400341451]) n59_cfg (LevelN_nil true n59_T 6) rfl rfl (by decide +kernel)
def n59_x7 := toC16 n59_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len7 : 1 = n59_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_L : LowN true n59_R n59_T 8 :=
  lowSearch n59_B n59_l7 (by decide +kernel)
def n60_T : Nat := 0x555a2eea0ffa2eea
def n60_R : List Nat := [0,1,2,3,4,5]
def n60_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,4,20),(5,21,53)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_B : baseOK n60_T n60_R n60_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s0 : SliceProp true n60_R n60_T (0x5555555555555555,7,[4,5,1,2,3],false) :=
  mkSlice (w := 0) n60_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s1 : SliceProp true n60_R n60_T (0xaaaaaaaaaaaaaaaa,7,[2,3,4,5,1],true) :=
  mkSlice (w := 1) n60_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s2 : SliceProp true n60_R n60_T (0xffff,6,[0,1,2,3],false) :=
  mkSlice (w := 0) n60_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s3 : SliceProp true n60_R n60_T (0x1111111111111111,5,[4,5,2,3],false) :=
  mkSlice (w := 0) n60_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s4 : SliceProp true n60_R n60_T (0x2222222222222222,5,[4,2,3,5],true) :=
  mkSlice (w := 1) n60_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s5 : SliceProp true n60_R n60_T (0x4444444444444444,5,[4,5,2,3],false) :=
  mkSlice (w := 2) n60_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s6 : SliceProp true n60_R n60_T (0x8888888888888888,5,[2,3,4,5],true) :=
  mkSlice (w := 3) n60_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s7 : SliceProp true n60_R n60_T (0xa5a5a5a5a5a5a5a5,7,[1,5,3,4,0],false) :=
  mkEqSlice (src := 0) (dst := 2) n60_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s8 : SliceProp true n60_R n60_T (0x5050505050505050,4,[4,5,1,3],false) :=
  mkSlice (w := 4) n60_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s9 : SliceProp true n60_R n60_T (0xa0a0a0a0a0a0a0a0,4,[3,4,5,1],true) :=
  mkSlice (w := 5) n60_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s10 : SliceProp true n60_R n60_T (0xaa55aa55aa55aa55,7,[1,5,2,4,0],false) :=
  mkEqSlice (src := 0) (dst := 3) n60_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s11 : SliceProp true n60_R n60_T (0x5500550055005500,4,[4,5,1,2],false) :=
  mkSlice (w := 8) n60_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s12 : SliceProp true n60_R n60_T (0xaa00aa00aa00aa00,4,[2,4,5,1],true) :=
  mkSlice (w := 9) n60_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s13 : SliceProp true n60_R n60_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n60_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s14 : SliceProp true n60_R n60_T (0x1111000011110000,4,[5,2,3],false) :=
  mkSlice (w := 16) n60_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s15 : SliceProp true n60_R n60_T (0x2222000022220000,4,[2,3,5],true) :=
  mkSlice (w := 17) n60_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s16 : SliceProp true n60_R n60_T (0xaaaaaaaa55555555,9,[0,1,4,2,3],false) :=
  mkEqSlice (src := 0) (dst := 5) n60_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s17 : SliceProp true n60_R n60_T (0x55555555,5,[1,4,2,3],false) :=
  mkSlice (w := 0) n60_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s18 : SliceProp true n60_R n60_T (0x5555555500000000,5,[4,1,2,3],false) :=
  mkSlice (w := 32) n60_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s19 : SliceProp true n60_R n60_T (0xaaaaaaaa00000000,5,[4,2,3,1],true) :=
  mkSlice (w := 33) n60_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s20 : SliceProp true n60_R n60_T (0x303030303030303,5,[0,3,4,5],false) :=
  mkSlice (w := 0) n60_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s21 : SliceProp true n60_R n60_T (0xc0c0c0c0c0c0c0c,5,[0,3,4,5],false) :=
  mkSlice (w := 2) n60_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s22 : SliceProp true n60_R n60_T (0x3030303030303030,6,[5,3,0,4],false) :=
  mkSlice (w := 4) n60_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s23 : SliceProp true n60_R n60_T (0xc0c0c0c0c0c0c0c0,4,[0,3,4,5],true) :=
  mkSlice (w := 6) n60_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s24 : SliceProp true n60_R n60_T (0x33003300330033,5,[0,2,4,5],false) :=
  mkSlice (w := 0) n60_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s25 : SliceProp true n60_R n60_T (0xcc00cc00cc00cc,5,[0,2,4,5],false) :=
  mkSlice (w := 2) n60_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s26 : SliceProp true n60_R n60_T (0x3300330033003300,6,[5,2,0,4],false) :=
  mkSlice (w := 8) n60_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s27 : SliceProp true n60_R n60_T (0xcc00cc00cc00cc00,4,[0,2,4,5],true) :=
  mkSlice (w := 10) n60_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s28 : SliceProp true n60_R n60_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n60_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s29 : SliceProp true n60_R n60_T (0xcccccccc33333333,10,[1,4,2,3,0],false) :=
  mkEqSlice (src := 1) (dst := 5) n60_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s30 : SliceProp true n60_R n60_T (0x33333333,6,[0,4,2,3],false) :=
  mkSlice (w := 0) n60_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s31 : SliceProp true n60_R n60_T (0x3333333300000000,5,[2,3,0,4],false) :=
  mkSlice (w := 32) n60_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s32 : SliceProp true n60_R n60_T (0xf00ff00ff00ff00f,7,[5,4,1,0,2],false) :=
  mkEqSlice (src := 2) (dst := 3) n60_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s33 : SliceProp true n60_R n60_T (0xf000f000f000f0,5,[1,0,4,5],false) :=
  mkSlice (w := 4) n60_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s34 : SliceProp true n60_R n60_T (0xf000f000f000f00,5,[1,0,4,5],false) :=
  mkSlice (w := 8) n60_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s35 : SliceProp true n60_R n60_T (0xf000f000f000f000,5,[5,4,1,0],false) :=
  mkSlice (w := 12) n60_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s36 : SliceProp true n60_R n60_T (0xf0f00f0ff0f00f0f,8,[1,5,3,0,2],false) :=
  mkEqSlice (src := 2) (dst := 4) n60_B n59_B n59_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s37 : SliceProp true n60_R n60_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n60_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s38 : SliceProp true n60_R n60_T (0x303000003030000,4,[0,3,5],false) :=
  mkSlice (w := 16) n60_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s39 : SliceProp true n60_R n60_T (0x3030000030300000,3,[0,3,5],true) :=
  mkSlice (w := 20) n60_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s40 : SliceProp true n60_R n60_T (0xf0f0f0f0,4,[0,1,4,3],false) :=
  mkSlice (w := 4) n60_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s41 : SliceProp true n60_R n60_T (0xf0f0f0f00000000,6,[1,0,3,4],false) :=
  mkSlice (w := 32) n60_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s42 : SliceProp true n60_R n60_T (0xf0f0f0f000000000,6,[1,3,4,0],false) :=
  mkSlice (w := 36) n60_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s43 : SliceProp true n60_R n60_T (0xff0000ffff0000ff,8,[1,5,2,0,3],false) :=
  mkEqSlice (src := 3) (dst := 4) n60_B n59_B n59_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s44 : SliceProp true n60_R n60_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n60_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s45 : SliceProp true n60_R n60_T (0x33000000330000,4,[0,2,5],false) :=
  mkSlice (w := 16) n60_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s46 : SliceProp true n60_R n60_T (0x3300000033000000,3,[0,2,5],true) :=
  mkSlice (w := 24) n60_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s47 : SliceProp true n60_R n60_T (0xff00ff00,4,[0,1,4,2],false) :=
  mkSlice (w := 8) n60_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s48 : SliceProp true n60_R n60_T (0xff00ff00000000,6,[1,0,2,4],false) :=
  mkSlice (w := 32) n60_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s49 : SliceProp true n60_R n60_T (0xff00ff0000000000,6,[1,2,4,0],false) :=
  mkSlice (w := 40) n60_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s50 : SliceProp true n60_R n60_T (0x33330000,4,[0,2,3],false) :=
  mkSlice (w := 16) n60_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s51 : SliceProp true n60_R n60_T (0xffff00000000,6,[0,1,2,3],false) :=
  mkSlice (w := 32) n60_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s52 : SliceProp true n60_R n60_T (0x3333000000000000,4,[2,3,0],false) :=
  mkSlice (w := 48) n60_B n18_B n18_L (by decide +kernel)
def n60_Z : List SliceD := [(0x5555555555555555,7,[4,5,1,2,3],false),(0xaaaaaaaaaaaaaaaa,7,[2,3,4,5,1],true),(0xffff,6,[0,1,2,3],false),(0x1111111111111111,5,[4,5,2,3],false),(0x2222222222222222,5,[4,2,3,5],true),(0x4444444444444444,5,[4,5,2,3],false),(0x8888888888888888,5,[2,3,4,5],true),(0xa5a5a5a5a5a5a5a5,7,[1,5,3,4,0],false),(0x5050505050505050,4,[4,5,1,3],false),(0xa0a0a0a0a0a0a0a0,4,[3,4,5,1],true),(0xaa55aa55aa55aa55,7,[1,5,2,4,0],false),(0x5500550055005500,4,[4,5,1,2],false),(0xaa00aa00aa00aa00,4,[2,4,5,1],true),(0x5555,4,[1,2,3],false),(0x1111000011110000,4,[5,2,3],false),(0x2222000022220000,4,[2,3,5],true),(0xaaaaaaaa55555555,9,[0,1,4,2,3],false),(0x55555555,5,[1,4,2,3],false),(0x5555555500000000,5,[4,1,2,3],false),(0xaaaaaaaa00000000,5,[4,2,3,1],true),(0x303030303030303,5,[0,3,4,5],false),(0xc0c0c0c0c0c0c0c,5,[0,3,4,5],false),(0x3030303030303030,6,[5,3,0,4],false),(0xc0c0c0c0c0c0c0c0,4,[0,3,4,5],true),(0x33003300330033,5,[0,2,4,5],false),(0xcc00cc00cc00cc,5,[0,2,4,5],false),(0x3300330033003300,6,[5,2,0,4],false),(0xcc00cc00cc00cc00,4,[0,2,4,5],true),(0xcccc,4,[0,2,3],false),(0xcccccccc33333333,10,[1,4,2,3,0],false),(0x33333333,6,[0,4,2,3],false),(0x3333333300000000,5,[2,3,0,4],false),(0xf00ff00ff00ff00f,7,[5,4,1,0,2],false),(0xf000f000f000f0,5,[1,0,4,5],false),(0xf000f000f000f00,5,[1,0,4,5],false),(0xf000f000f000f000,5,[5,4,1,0],false),(0xf0f00f0ff0f00f0f,8,[1,5,3,0,2],false),(0xf0f0,3,[0,1,3],false),(0x303000003030000,4,[0,3,5],false),(0x3030000030300000,3,[0,3,5],true),(0xf0f0f0f0,4,[0,1,4,3],false),(0xf0f0f0f00000000,6,[1,0,3,4],false),(0xf0f0f0f000000000,6,[1,3,4,0],false),(0xff0000ffff0000ff,8,[1,5,2,0,3],false),(0xff00,3,[0,1,2],false),(0x33000000330000,4,[0,2,5],false),(0x3300000033000000,3,[0,2,5],true),(0xff00ff00,4,[0,1,4,2],false),(0xff00ff00000000,6,[1,0,2,4],false),(0xff00ff0000000000,6,[1,2,4,0],false),(0x33330000,4,[0,2,3],false),(0xffff00000000,6,[0,1,2,3],false),(0x3333000000000000,4,[2,3,0],false)]
theorem n60_Z_ok : ∀ s ∈ n60_Z, SliceProp true n60_R n60_T s := by
  simp only [n60_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n60_s0
  · exact n60_s1
  · exact n60_s2
  · exact n60_s3
  · exact n60_s4
  · exact n60_s5
  · exact n60_s6
  · exact n60_s7
  · exact n60_s8
  · exact n60_s9
  · exact n60_s10
  · exact n60_s11
  · exact n60_s12
  · exact n60_s13
  · exact n60_s14
  · exact n60_s15
  · exact n60_s16
  · exact n60_s17
  · exact n60_s18
  · exact n60_s19
  · exact n60_s20
  · exact n60_s21
  · exact n60_s22
  · exact n60_s23
  · exact n60_s24
  · exact n60_s25
  · exact n60_s26
  · exact n60_s27
  · exact n60_s28
  · exact n60_s29
  · exact n60_s30
  · exact n60_s31
  · exact n60_s32
  · exact n60_s33
  · exact n60_s34
  · exact n60_s35
  · exact n60_s36
  · exact n60_s37
  · exact n60_s38
  · exact n60_s39
  · exact n60_s40
  · exact n60_s41
  · exact n60_s42
  · exact n60_s43
  · exact n60_s44
  · exact n60_s45
  · exact n60_s46
  · exact n60_s47
  · exact n60_s48
  · exact n60_s49
  · exact n60_s50
  · exact n60_s51
  · exact n60_s52
def n60_C : List (Nat × List (Nat × Nat × Nat)) := [(23,[]),(37,[]),(40,[]),(8,[]),(9,[]),(27,[]),(11,[]),(21,[]),(39,[]),(3,[]),(20,[]),(47,[]),(15,[]),(18,[]),(4,[]),(29,[(1,0,1)]),(29,[(2,0,1)]),(33,[]),(24,[]),(34,[]),(29,[(0,0,1)]),(29,[(3,0,1)]),(0,[]),(29,[(1,0,4)]),(29,[(2,0,4)]),(29,[(1,2,4)]),(29,[(2,2,4)]),(29,[(1,3,4)]),(29,[(1,1,4)]),(29,[(2,1,4)]),(29,[(0,0,2)]),(29,[(1,0,2)]),(29,[(2,0,2)]),(29,[(3,0,2)]),(29,[(0,0,3)]),(29,[(1,0,3)]),(29,[(2,0,3)]),(29,[]),(29,[(0,2,3)]),(29,[(1,2,3)]),(29,[(2,2,3)]),(29,[(3,2,3)]),(29,[(0,1,2)]),(29,[(1,1,2)]),(36,[]),(29,[(0,1,3)]),(29,[(1,1,3)]),(43,[]),(22,[]),(26,[]),(46,[]),(50,[]),(30,[]),(29,[(1,1,4),(0,0,5)]),(2,[]),(6,[]),(25,[]),(18,[(1,0,1)]),(38,[]),(45,[]),(3,[(2,0,1)]),(4,[(2,0,3)]),(19,[]),(20,[(2,2,3)]),(1,[]),(19,[(0,1,3)]),(34,[(1,0,1)]),(19,[(2,1,3)]),(28,[]),(29,[(1,0,1),(0,0,1)]),(19,[(1,0,3)]),(29,[(1,0,1),(3,0,4)]),(3,[(0,0,2)]),(4,[(0,0,1)]),(19,[(1,0,3),(0,1,4)]),(3,[(0,0,1)]),(21,[(0,2,3)]),(23,[(0,2,3)]),(4,[(0,0,3)]),(27,[(0,2,3)]),(25,[(0,2,3)]),(19,[(3,0,3)]),(41,[]),(48,[]),(29,[(3,1,4),(1,0,5)]),(29,[(3,0,4)]),(29,[(1,0,4),(0,0,1)]),(14,[]),(22,[(0,0,3)]),(21,[(2,2,3)]),(22,[(3,0,3)]),(25,[(2,2,3)]),(29,[(1,1,4),(3,0,5)]),(29,[(2,1,4),(1,0,5)]),(18,[(3,0,1)]),(0,[(0,0,1)]),(29,[(3,0,4),(0,0,1)]),(29,[(3,1,4),(2,0,5)]),(29,[(0,0,4)]),(29,[(1,0,1),(0,0,4)]),(24,[(0,1,2)]),(16,[(3,0,2)]),(16,[]),(0,[(1,0,2)]),(52,[]),(34,[(1,0,2)]),(17,[(1,0,1)]),(0,[(0,0,1),(1,0,2)]),(20,[(0,2,3)]),(26,[(0,0,3)]),(34,[(0,2,3),(1,0,2)]),(34,[(1,0,2),(0,2,3)]),(31,[]),(34,[(2,0,2)]),(17,[(2,0,1)]),(13,[]),(17,[]),(34,[(0,2,3)]),(29,[(0,2,4),(0,0,1)]),(35,[]),(33,[(1,0,2)]),(16,[(1,1,2),(0,0,2)]),(21,[(2,0,2)]),(16,[(1,1,2)]),(51,[]),(42,[(1,0,2)]),(33,[(0,2,3),(1,0,2)]),(40,[(1,1,2)]),(33,[(1,0,2),(0,2,3)]),(35,[(1,1,2),(0,0,1)]),(21,[(0,2,3),(2,0,4)]),(42,[(2,0,2)]),(42,[]),(16,[(0,0,2)]),(33,[(0,2,3)]),(29,[(1,2,4),(0,0,1)]),(35,[(0,0,1)]),(44,[]),(47,[(1,1,2)]),(49,[]),(10,[]),(5,[]),(35,[(1,1,2)]),(5,[(0,0,1)]),(35,[(0,0,1),(1,1,2)]),(0,[(1,0,2),(0,0,1)]),(29,[(3,3,4),(1,0,1)]),(29,[(3,3,4)]),(10,[(0,1,3)]),(29,[(3,3,4),(0,0,1)]),(7,[]),(41,[(1,0,3)]),(41,[(2,0,3)]),(4,[(0,0,2)]),(20,[(0,1,2)]),(12,[]),(7,[(0,1,3)]),(29,[(2,2,4),(0,0,1)]),(29,[(0,1,4)]),(0,[(0,3,4)]),(16,[(0,3,4)]),(2,[(0,2,3)]),(16,[(2,1,2)]),(16,[(1,3,4)]),(29,[(1,1,4),(0,0,1)]),(29,[(3,1,4)]),(29,[(3,1,4),(0,0,1)]),(1,[(0,0,1)]),(3,[(3,1,2)]),(0,[(0,1,3)]),(20,[(0,0,3)]),(21,[(0,0,3)]),(34,[(0,1,3)]),(38,[(0,0,2)]),(29,[(1,1,2),(0,0,5)]),(29,[(1,0,1),(2,0,2)]),(3,[(0,0,3)]),(16,[(1,1,3)]),(29,[(0,1,2),(1,0,5)]),(6,[(0,2,3)]),(29,[(3,1,2),(1,0,5)]),(29,[(1,0,2),(0,0,1)]),(36,[(0,1,4)]),(29,[(1,0,1),(3,3,5)]),(29,[(3,1,3),(2,0,5)]),(16,[(3,1,3)]),(29,[(1,2,3),(3,0,5)]),(29,[(1,0,1),(1,0,2)]),(29,[(3,0,2),(0,0,1)]),(24,[(2,2,3)]),(29,[(2,0,1),(3,0,1)]),(29,[(1,0,1),(2,0,1)]),(3,[(0,0,3),(0,0,2)]),(4,[(0,0,2),(0,0,1)]),(3,[(0,0,2),(0,0,3)]),(4,[(0,0,1),(0,0,2)]),(29,[(2,0,1),(1,0,1)]),(29,[(1,0,1),(3,2,5)]),(20,[(0,1,2),(0,2,3)]),(24,[(0,1,2),(0,2,3)]),(20,[(0,2,3),(0,1,2)]),(20,[(3,1,2)]),(29,[(1,0,1),(0,2,5)]),(29,[(0,0,1),(1,0,1)]),(29,[(0,0,1),(3,0,1)]),(29,[(1,0,1),(3,0,1)]),(4,[(0,0,3),(0,0,1)]),(4,[(0,0,1),(0,0,3)]),(36,[(1,0,4),(3,3,5)]),(4,[(0,0,3),(0,0,2)]),(41,[(1,0,3),(3,1,4)]),(48,[(1,0,3),(3,1,4)]),(16,[(0,3,4),(1,1,2)]),(32,[(1,1,2),(0,4,5)]),(52,[(1,0,1)]),(38,[(2,1,2),(2,0,3)]),(20,[(0,1,2),(3,3,4)]),(38,[(2,0,2),(2,1,3)]),(24,[(0,2,3)]),(16,[(1,3,4),(1,1,2)]),(0,[(1,0,2),(0,3,5)]),(36,[(1,0,4),(0,2,5)]),(42,[(1,0,2),(0,1,4)]),(36,[(1,0,4)]),(31,[(0,0,3)]),(36,[(1,0,4),(0,1,4)]),(21,[(2,1,2)]),(25,[(2,1,2)]),(31,[(0,1,3)]),(29,[(1,2,3),(2,0,1)]),(36,[(0,1,4),(1,0,4)]),(21,[(0,2,3),(2,1,4)]),(25,[(0,2,3),(2,1,4)]),(48,[(2,0,3)]),(29,[(1,2,3),(1,0,1)]),(29,[(1,0,1),(1,2,3)]),(16,[(2,3,4),(1,1,2)]),(49,[(1,0,2)]),(49,[(2,0,2)]),(43,[(2,0,4),(0,1,4)]),(41,[(1,0,3),(0,2,4)]),(49,[(1,0,2),(0,1,4)]),(20,[(0,1,2),(2,2,3)]),(24,[(0,1,2),(2,2,3)]),(20,[(2,2,3),(0,1,2)]),(24,[(2,2,3),(0,1,2)]),(43,[(1,0,4),(0,2,5)]),(21,[(3,2,3)]),(25,[(3,2,3)]),(48,[(1,0,3),(0,2,4)]),(36,[(0,1,4),(2,0,4)]),(43,[(1,0,4)]),(29,[(1,0,1),(2,0,3)]),(43,[(1,0,4),(0,1,4)]),(29,[(1,0,1),(0,3,5)]),(29,[(0,0,1),(2,0,1)]),(48,[(1,0,3)]),(16,[(0,0,2),(1,1,2)]),(29,[(3,0,1),(1,0,1)]),(29,[(3,0,1),(2,0,1)]),(29,[(2,0,1),(0,0,1)]),(16,[(2,1,2),(0,3,4)]),(29,[(3,0,1),(0,0,1)]),(16,[(0,3,4),(1,3,4)]),(38,[(2,0,2)]),(16,[(0,3,4),(0,0,2)]),(29,[(0,2,3),(0,0,1)]),(29,[(1,2,3),(0,0,5)]),(16,[(1,3,4),(3,1,5)]),(16,[(1,3,4),(0,2,5)]),(29,[(1,2,3),(0,1,5)]),(21,[(2,1,2),(2,3,4)]),(25,[(2,1,2),(2,3,4)]),(29,[(1,2,3),(3,1,5)]),(29,[(1,2,3),(0,0,1)]),(29,[(1,2,3),(3,0,1)]),(16,[(2,3,4)]),(29,[(0,0,1),(1,2,3)]),(43,[(0,1,4)]),(29,[(2,2,3),(0,0,1)]),(16,[(0,2,3)]),(16,[(0,2,3),(1,1,5)]),(43,[(2,0,4)]),(21,[(0,1,2)]),(24,[(2,1,2)]),(29,[(1,1,2),(0,0,1)]),(20,[(2,1,2)]),(29,[(3,1,2),(0,0,1)]),(16,[(2,2,4),(1,1,5)]),(29,[(2,1,3),(1,0,5)]),(29,[(2,1,2),(2,0,5)]),(16,[(2,2,4)]),(29,[(2,1,3)]),(16,[(0,0,3)]),(16,[(3,0,3)]),(16,[(2,0,4)]),(29,[(0,0,1),(1,4,5)]),(29,[(0,0,1),(1,0,4)]),(29,[(0,0,1),(2,4,5)]),(29,[(0,0,1),(1,2,5)]),(29,[(0,0,1),(1,0,2)]),(29,[(0,0,1),(3,0,2)]),(29,[(0,0,1),(2,2,5)]),(36,[(3,1,4)])]
def n60_t : Tabs := (n60_C.map (mkCut true n60_Z),[],[[],[2]],[1,3,5,6,7,9,10,11,13,17,19,20,21,22,23,24,25,26,27,33,35,37,38,39,41,42,43,45,49,51,52,54,56,58,60,62],[0,2,4,8,12,14,15,16,18,28,29,30,31,32,34,36,40,44,46,47,48,50,53,55,57,59,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_tp : TabsP true n60_R n60_T n60_t :=
  mkTabsP (cutsGood n60_Z_ok (by decide +kernel)) (by decide +kernel)
def n60_PM : List Nat := [2,8,32,64,0x80,0x200,0x400,0x800,0x2000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x200000000,0x800000000,0x2000000000,0x4000000000,0x8000000000,0x20000000000,0x40000000000,0x80000000000,0x200000000000,0x2000000000000,0x8000000000000,0x10000000000000,0x40000000000000,0x100000000000000,0x400000000000000,0x1000000000000000,0x4000000000000000]
def n60_QM : List Nat := [1,4,16,0x100,0x1000,0x4000,0x8000,0x10000,0x40000,0x10000000,0x20000000,0x40000000,0x80000000,0x100000000,0x400000000,0x1000000000,0x10000000000,0x100000000000,0x400000000000,0x800000000000,0x1000000000000,0x4000000000000,0x20000000000000,0x80000000000000,0x200000000000000,0x800000000000000,0x2000000000000000,0x8000000000000000]
def n60_C16 := toC16 n60_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_cfg : DagCfg true n60_R n60_T n60_E n60_t 304 304 268435455 36 28 268435456 0x100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n60_PM n60_QM n60_C16 [] := mkDagCfg n60_B n60_tp (by decide +kernel)
def n60_h : List Nat := [12,8,0,7,9,76,77,10,68,1,14,13,5,50,56,58,80,79,17,0x89,2,3,19,0x68,48,62,4,18,75,59,54]
def n60_d3 := [[DV,GB,HZ,IE],[DP,GB,HZ,IE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l3 : LevelN true n60_T 3 n60_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 256 64 [0xd7d6]) n60_cfg (LevelN_nil true n60_T 2) rfl rfl (by decide +kernel)
def n60_x3 := toC16 n60_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len3 : 2 = n60_d3.length := by decide +kernel
def n60_d4 := [[DM,DT,GB,HZ,IE],[CJ,DT,GB,HZ,IE],[DT,GB,HZ,IE,IU],[L,DT,GB,HZ,IE],[BF,DT,HZ,IE],[N,DT,GB,HZ,IE],[DT,GB,HW,IE,JB],[DV,GK,HI,HZ,IE],[DP,GK,HI,HZ,IE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l4 : LevelN true n60_T 4 n60_d4 :=
  levelStep_fast (nl := 2) (nx := n60_x3) (hintWords 512 56 [0x1acd698b459d306c9fdb0d640b1a63302693502d626b2104d6]) n60_cfg n60_l3 n60_len3 rfl (by decide +kernel)
def n60_x4 := toC16 n60_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len4 : 9 = n60_d4.length := by decide +kernel
def n60_d5 := [[DT,GE,HG,IO],[DT,GE,HG,IE],[DQ,DT,GK,HI,HZ,IE],[DT,GE,HH,IE],[CL,DT,GE,HI,ID,IE],[CL,DT,GK,HI,HZ,IE],[CL,DT,GE,HI,IB,IE],[DM,DT,GB,HZ,IF,JJ],[CJ,DT,GB,HZ,IF,JJ],[DT,GB,HY,HZ,IF],[DT,GB,HZ,IE],[DT,GB,ID,IE,IU,JB],[L,DT,GB,ID,IE,JB],[DT,GE,HG,ID,IE],[DT,GE,HI,HZ,IE],[Q,DT,GK,HI,HZ,IE],[DM,DT,GK,HI,HZ,IE],[CJ,DT,GK,HI,HZ,IE],[DT,GK,HI,HZ,IE,IU],[L,DT,GK,HI,HZ,IE],[U,DT,HI,HZ,IE],[N,DT,GK,HI,HZ,IE],[DT,GK,HI,HW,IE,JB],[DT,GE,HG,IA,IE],[Q,DT,GE,HG],[DT,GE,HG,HZ,IE],[DT,EU,GB,HW,IE,IF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l5 : LevelN true n60_T 5 n60_d5 :=
  levelStep_fast (nl := 9) (nx := n60_x4) (hintZip n60_h 312 (hintWords 32 102 [0x3e2127ff4fc4910bffba0bffffe535d05ffe3f8fcc5314d1317e0f83f18ffe6314a68fe3f37cdf344df00000fc63ff98df8fe3f37cdf344dfffffffc63ff98df,0x3ffffffffffff37e11294c529bf1818bf318d0898c5344a6318c62c4df31af73190834226894c6300c6fffff37fe6ffcdfffcbff97ff298c5fffffffcc6ffca5,0xc841a11344a6318c62c4c031be689bff8c7ff31bff8c7ff31be000006bdcc6420d089a25318c031be6fffe6ffe3ff9bff8c0c5ffffffffffffcbff98df2ffe5,0x3ff35ee6]) (hintWords 512 56 [0x2c1fcfec66b1fe68c83fcce647f98cc18cc63f960ff319823d9ed16723d9ec763b3d9ecf63b398ec76331990c763b198c6432269349a61b0986c261b0982c0,0x7a3d5eaf47a3cde6f27923dacd69b1fdace46b3826b389bb58fed63fa28fe7f45358fe7f3f9fd147f6b35a673268b3a63303f9fdc0cf47ccd053699358b535,0x3666c8f])) n60_cfg n60_l4 n60_len4 rfl (by decide +kernel)
def n60_x5 := toC16 n60_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len5 : 27 = n60_d5.length := by decide +kernel
def n60_d6_0 := [[X,DT,GK,HI,JB],[DT,GK,HI,IE,JC],[DT,GK,GR,HI,IE],[U,CH,DT,GK,HI,IE,JB],[Q,DT,GK,HI,JB],[DT,GE,HI,IO,JB],[O,DT,GE,HG,JJ],[DT,EU,GE,HG,IE],[DT,GE,HI,IE,JB],[AM,DT,GK,IE,JB],[DQ,DT,GK,HI,HZ,IF,JJ],[DQ,DT,GK,HI,ID,IE,JB],[DT,GE,HH,IF,JJ],[DT,GE,HI,IE,JD],[DT,GH,HI,IE,JB],[AN,DT,GK,IE,JB],[S,DT,GK,HI,JB],[DT,GK,HJ,IE,JB],[DT,GG,HI,IE,JB],[DT,GK,HI,IL,JB],[CL,DT,GE,HI,ID,IF,JJ],[CL,DT,GK,HI,HZ,IF,JJ],[CL,DT,GK,HI,ID,IE,JB],[CL,DT,GE,GK,HI,IE],[CL,DT,GE,HI,IB,IF,JJ],[CL,DT,GE,HI,IE,JJ],[CL,DT,GE,HI,IE],[Q,CL,DT,GK,HI,IE],[DT,GB,HZ,IF,JJ],[DT,GB,ID,IE,JB],[DT,GB,GK,HI,IE,IU,JB],[L,DT,GB,GK,HI,IE,JB],[DT,GE,HG,ID,IF,JJ],[DT,GE,HI,HZ,IF,JJ],[DT,GE,HI,ID,IE,JB],[DT,GK,HI,HZ,IE,JB],[DT,GK,HI,HZ,IF,IZ],[DM,DT,GK,HI,HZ,IF,JJ],[CJ,DT,GK,HI,HZ,IF,JJ],[DT,GK,HI,HY,HZ,IF],[DT,GK,HI,HZ,IE,IF],[DT,GK,HI,HZ,IE],[J,DT,GK,HI,IE],[DT,GK,HI,ID,IE,IU,JB],[L,DT,GK,HI,ID,IE,JB],[U,DT,HI,ID,IE,JB],[AC,DT,GK,HI,JB],[Q,DT,GK,HI,ID,IE,JB],[AJ,DT,GK,HI,IE,IU,JB],[L,AJ,DT,GK,HI,IE,JB],[AJ,DT,HI,IE,JB,JG],[AM,DT,GK,HG,IE],[DT,GE,GK,HG,HI,IE],[DT,GE,HG,IA,IF,JJ],[DT,GE,GK,HG,IE],[DT,GE,HI,IB,IE,JB],[DT,GE,HG,IE,JB],[DT,GE,HG,IF,IZ],[F,DT,GE,HG,IF],[DT,GE,HG,HZ,IF,JJ],[DT,GE,HG,IE,IF],[DT,GE,HG,IE,JJ],[DT,GE,HG,IE],[D,DT,GE,HG,IF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l6_0 : LevelN true n60_T 6 n60_d6_0 :=
  levelStep_fast (nl := 27) (nx := n60_x5) (hintZip n60_h 2172 (hintWords 32 102 [0x380e00c6e00a601b85414b1318b18fe3f298c6298c537cd1314a6373fc07e118f0a6370003181f018c6018df37fe6303e0fffe637c1f31800ffffff98dffffe0,0xc7f98dfffffffc63ff98df2c4c62c4a6318a6344dff98dffc63ff98df2a0bf8c7ff31bfffffffbffffffffffffe6fffe6f9be6f9be6f98a6280c637cdfe03ff,0x225314c5314c00001f8c7ff31be0094c53002cfb3e2f8be260bfffffff633ff10bff47fe1fffe16b18108841f87e1294c6294b1298df2fe31fc7e5398c731cd1,0xa6f94c62fc00f94c629611fc7f1298d1846112a0a5894c6f96118c230294c6f9be689be0298a6280000423187cc6fc7f1f9be6f9a26f94c0094c0094d0894d0,0xdf2c23184605298c5314d1314a0ffc1f07e3187cc628020f87e80019f67d816345f10c411044c10ffffffe1083ec67fe210cbfba0a031b9f188a8294c6314c6,0x3ffffca8294c6314c629bff318bf07fff318a5844c53163f8fe2531a308fe25414b1298df2c23184605318c531be6f9a26ffcc62fc1f07e3187cc6f95052c4a6,0xa6e0380e4231e7cc6e15052c4c62c63f8fca6318a6314df344c5298dcff01f8463c298dc2c4c62c4a6318a6344c52fcc62fff18ffe637ca5318a584630298c5,0xbfba3ff2fcc6fffff18bff403e3ffca5318a52c4c62c6308c0a6318a6314c5344c52fcc62f3fcff3f18f3e6370a8296263163184605318c531be6f9a26f80a6,0xa007ee0fc21f043e507fe0f94bff811ffc11ff97ffffd1fffffffffe887ffffffff403e3ffd05b9605f94b7814a5b83e0f94dc37017840a037cc0ff0df300c6,0x122f84584a7e34a4214fc6210fe9ffd290853f10bff18fe8ffffffffe8ffe1fffcbffffffffe1029788ff3fcfffe8fa217820b72c0bf2fee007c1f07e1ff801f,0x424204200442f84426084010bfffffffffffcff3fffffe8b97e5298a637cbf31bff37fe5298c5ffcbff97ff294a6317fffffe637fe52fde97a53ffbd22ffc5f,0x3e6314c6318c5318c62c4df31bff31b86f98a631be631af731bff318df34611344c6298c6318b137cc031be10ffe11082210842189821084360be2087ff08af7,0x21324c94a5214a5f34a4214a442127ff4fc491084210bec17ffffffff4ffe94884248842108421086c17cdf318dff98dff9be6898df34611344c629a3f318c6,0x230298c5414a5898b1314c6298c5314c6ffff737ff1ffff1f962637e26fffe6fc0c637cd031626fc0a5ffffff98df84630298c54a4c9081264fd214a6218a529,0xd7fc63ff98dfbfee637ef7fc63ff98dffdff72fffff97fffa3fff97ffffffffffff298dffffe5ffc1fba3ffffcc6e03e6f9bf747e3f8fcdf37cd1317e007e11,0x231f97ff2fff187e252c4a58c0b180230844a5ffcbffffe5ffcbfffcc6fa2f08c79f8fe3f8fcbff9ae647ff08ffe53150637e30316f131af1b98c6b98d137ee6,0x57b88484085f0885f0884c1080217ff0fc21f31be5f961f3163ffc4c52fe1f34626297e62c7f137cd1fc4d18c3ff84005ffca50461ffc7ff2ffff8c4bfb83ff,0xc637cc635ee637fe631be68c226898c5318c631626f980637ff0bc1062fee62fe062ffe62fcc5fdcdf317ff37ca5302e0443e0817ff300c5f97e601be10ffe1,0x18c70c421800000020007e80018e639816344310c411044c10c0000001081cc6386210fe5414b08c611814a6314c5344c5014a6298050000084630298c537cc5,0xa1004a1094250b425000010040000000835b028425087ff08af71090810be110be110982108436080217d81634411044c10c01081cc6386210fe0400200800e,0x1bff843f00000442f0416e5817e505c0887c102fc0500008442174420882208414b7414a82a0b02fca005d000210040110f8205f80a0403ad80401835b06c1e1,0x1a10b4210842d0fc01083ed6ffe10ffe0403ed]) (hintWords 512 56 [0x1e2f57a3f1f8f07a3d1e1fcd87f3f9b0fe4e3fa01027f3823d227f481f8fe7f479fcfe8045229148a451f90482271389c7e27208fe7f409fd007f3f9fc9c7f,0x989b0d86c361b18ec76331990c763b198c6432269349a61b0986c261b0982c098269349a4d26984c298190c864249209248249209248249207e3d1e0f4783d,0x45138784e1e138783c27138788a272289c8a27229144ea71b0d86c271389c4e271b266cf67b3d9ece254cc946425124944925124926424cca648a45229148a,0x251299e4a67928948f251299e4a67928947f479289536253411a499a33d9ecf679ae6b4f9a23c9d354c926684a68234923d1e8f47a3d361b0d86c45229148a,0x3ece5349a6aa68fa7d9c4dd349a1e144787f1e144e0513fa2914513f9fca251289387a513f978d65128cd99ecf67b3d9c8f6733d9ecf67b391ece67928944a,0x9f4d6644e4c4f9c2e19ecd11f3e3e9267ade6ea36788241368dc6c3f1b1213b481389c6c41ce8b0583f960fe6c3f9b1ac7f2c1fe793b3f960b06c364e8fa7d,0xa35089c6a9da28fe7f3f9fcfe702d514b07fafa28da7facd10fe583fcfa747fa1d08ff41a01c0fe583fce6829924ce281373f960fe5a9f9c0e0e13f9b6b258,0x3fa08fc7e271fcff3f453a4fe983839dd0e873b9cfe703fa28fe7f3f9fcfe7f3fd10fe7f3f9fcfe8a6b1fd147f3f9fd14d63f9fcfe7f3f9fd147fa1b59ad3c,0x6423d8c8f633198d476f269ba8d379bcde804031d8d3d6331d00c663160de6f40201b4ef45229008a6d22914da6d201008a77a28d88a45229148a3f229147f,0x592d96cb2599896cb6592cd251e8f7823d1f4978269ba8d98cc690989f385c3629b23cdec6633228ec8633199159])) n60_cfg n60_l5 n60_len5 rfl (by decide +kernel)
def n60_d6_1 := [[AD,DT,GE,HG,JJ],[DT,GE,HG,IF,JJ],[I,DT,GK,HG,IE],[AM,DT,GE,IE,JB],[Q,DT,GE,HI,IF],[Q,DT,GE,HI,IE],[Q,DT,GE,HI,JB],[DT,GI,HI,IE,JB],[AO,DT,GK,IE,JB],[Z,DT,GK,HI,JB],[DT,GK,HK,IE,JB],[DT,GF,HI,IE,JB],[DT,GK,HI,IN,JB],[AM,BE,DT,IE,JB],[Q,AM,DT,GK,IF],[Q,AM,DT,GK,IE],[Q,AM,DT,GK,JB],[DT,EU,GB,ID,IE,IF,IU],[L,DT,EU,GB,ID,IE,IF],[DT,GB,ID,IE,IF,JA],[J,DT,GK,HI,IG],[DT,EU,GK,HI,HW,IE,IF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l6_1 : LevelN true n60_T 6 n60_d6_1 :=
  levelStep_fast (nl := 27) (nx := n60_x5) (hintZip n60_h 812 (hintWords 32 102 [0x3e8296058fca5314a6014c008001fa00067d9f6058d17c5f104411305f0000000420fb19ff885f6fdbf0fc3f0b43f00000fb5bff843ffa000685a10842100401,0x2100421687e0084106b61f087e8004a1041ad87c21f800001505294c6298a0298a628000014c62fcb08c230894c68c2308c61181be6f9a26f80000423187cc6,0xc6f962531be5844a531a26f94c62c23187cc6f950584630f98df0000044208841082dd05817e50200887c102fc05294b082110817e8fa0a800000436010c1af,0x3e6314bf8c61f31bff07c05414a6318a637cdf298c5f801f298c52c4c62c7f1fc4a634611844a829625318b08c7f1f94c6314c6f9be689be5318bf003f08c61f,0xa637cdf344df014c531400003f18ffe637ca829625318b08c7f1f94c6314c6f9be689be5318bf003f08c61f31be5898c5894c6314c689be5318b08c61f31be5,0xa8294a6300a000005298a6298a6298b08c2308c23089a25314a6314a5898c58c611814c6314c6f9be689be5318a0000108c61f31be5414b1318b18fe3f298c6,0xa8294c628000046108fca8ffd00f97e02c3ff87fe5fc3f0fc3e5294a841500023f08421f08421984332842584c300cca10ce1384d130943328425000009c213,0x29fffff1fc7e6f9be689bff003ff8c7ff31be80001130226018c0318060192629921a2694a5294a52942ffffa7fe5318c5314c6294c629611298d184611]) (hintWords 512 56 [0x3f9fcfe8a45228d88a36229146c365207e3f1f8fc7e9847a3df4e61f8fc7e3f1fcc58cc6643198d3198990c89a4d268c8644d269f0f87bbddeef87c3ddef31,0x87c3e113ca535a768a45229148f45229148a45229148a45228d86c361b0d8da6d1b0d86c6d368d86c45228d88a36229146c360fc7e3f3f9fcfe7f3f9fcfe7f,0xd66b52a8c8a3f9fcff0f3f9fe2110])) n60_cfg n60_l5 n60_len5 rfl (by decide +kernel)
def n60_d6 : List (List Nat) := (n60_d6_0 ++ n60_d6_1)
theorem n60_l6 : LevelN true n60_T 6 n60_d6 := (LevelN_append n60_l6_0 n60_l6_1)
def n60_x6 := toC16 n60_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len6 : 86 = n60_d6.length := by decide +kernel
def n60_d7_0 := [[R,DT,GK,HI,JB,JJ],[DT,GA,GE,HI,IF,JJ],[DT,GA,GK,HI,IE,JB],[DT,GK,HI,IM,JB,JJ],[BG,DT,GK,HI,IE,JB],[BX,DT,GE,HI,IF,JJ],[DE,DT,GK,HI,IE,JB],[V,DT,GK,HI,JB,JJ],[DT,GK,GX,HI,IE,JB],[X,DT,EU,GK,HI,IF],[DT,GK,HI,IF,JC,JJ],[DT,EY,GK,HI,IE,IF],[DT,GK,HI,IF,IX,JJ],[DT,EU,GK,HI,IE,IH],[DT,GK,GR,HI,IF,JJ],[AE,DT,GK,HI,IE,JB],[CD,DT,GK,HI,IE,JB],[DT,EU,GK,GP,HI,IF,JJ],[U,CH,DT,EU,GK,HI,IE,IF],[DT,FZ,GK,HI,ID,IF,JJ],[DN,DT,EU,GB,ID,IF,JJ],[DT,GK,HI,IE,IV,JB],[M,DT,EU,GK,HI,IF],[DT,EU,GK,HI,ID,IF,IR],[K,DT,GK,HI,IE,JB],[DT,EU,GK,HI,HX,IF,JJ],[DT,FM,GK,HI,ID,IF,JJ],[CK,DT,EU,GB,ID,IF,JJ],[DT,EK,GK,HG,IF,JJ],[Y,DT,GK,HI,JB,JJ],[DT,GK,HD,HI,IE,JB],[AF,DT,GK,HT,IF,JJ],[BM,DT,GK,HG,IF,JJ],[BM,DT,GK,HI,IE,JB],[O,DT,GE,HI,IF,JJ],[D,O,DT,GK,HI,JB],[O,DT,GE,HI,JB,JJ],[F,O,DT,GK,HI,JB],[DT,EU,GE,HG,IF,JJ],[AM,DT,EU,GE,IF,JJ],[DT,EU,GE,HI,IE,JB],[DT,EU,GE,HI,IE,IF],[AM,BE,DT,EU,IF,JJ],[AM,DT,EU,GK,IE,JB],[AM,DT,EU,GK,IE,IF],[Q,DT,EU,GK,HI,IF],[Q,DT,EU,GK,HI,JB],[DQ,DT,GK,HI,ID,IF,JB,JJ],[DQ,DT,GK,HI,IE,JB],[DT,GE,HI,IF,JD,JJ],[DT,GH,HI,IF,JB,JJ],[AN,DT,GK,IF,JB,JJ],[DT,GK,HI,IE,JB,JD],[DT,GK,HJ,IF,JB,JJ],[DT,GG,HI,IF,JB,JJ],[H,DT,GK,HI,IE,JB],[CL,DT,GK,HI,ID,IF,JB,JJ],[CL,DT,GE,GK,HI,IF,JJ],[CL,DT,GE,HI,IF,JJ],[CL,DT,GK,HI,IE,JB,JJ],[CL,DT,GK,HI,IE,JB],[DT,GB,ID,IF,JB,JJ],[DT,GB,GK,HI,IE,JB],[DT,GE,HI,ID,IF,JB,JJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l7_0 : LevelN true n60_T 7 n60_d7_0 :=
  levelStep_fast (nl := 86) (nx := n60_x6) (hintZip n60_h 4242 (hintWords 32 102 [0x1cc10c4310bffffffffffec67fe217ce7f887f10c6cfb1c36084360be218c4210c426086421083208442118c2104227fe42048420461108816b1810884120481,0xc6298a6898a5314c5314c53238537f853422534225314c5314c5f98c5e7f9fe7e31e7cc6e141c003ff0019f6398e6385f11c5f11c4c11c5f17c40f8c5f18982,0xa6298a6017821fc431a82a507ff528811086167d8e1b0421b1816345f10c621086210441130435114452842191410914c61142110a8296263163184605318c5,0x1bff843ff87e109c20085cd0b4e109c2708467f95052c4c62c6308c0a6318a6314c5344c52fcc62f3fcff3f18f3e6370a6298a62981f2981f29a1129a11298a6,0x3fff94bf297e5f97e5f97e5e1780e0380e7f85f9785014a52f0a52f1052f2e52f2052f3e52f0a5ffcbc083e1001bf6fda10b43f09c210842d09ffffffe10ffed,0x1f07fff07fe52fcbf018a02881f10129fb5206884068922480421004268be9fa92a1080a6b7ea10bff401290240902442205214852212521484bf294a5294bf,0x2940a4214fc1fffe94007ff08289a2d34fd3f4a529405034fd000f80003181ffffff018a62980601bf707c06fa01f81bff01a1f018c6018df37cc53141f37cc6,0x1c6f38d10fe21cc0104c3f402642059364c6c1086c6059317c5318842188411044c10e64fcc62112610cdcc61062111210a689a269fa7c09007e00053f08021,0x29124490084200847488e913447491495084448429535a4508445ae7f9fe7fffff36b67f2fff0ffca5981bf015b3fa1a82fdbffb4ad2b66d6cffc07e1fff0bc,0x3100445ae7f0fe7ffffe10843ff87e1fffe50803f01421f803f07dbff8421086610cffc07c1fff3e10f03ce0440f8809024094ffe0490814fda90344203521,0x380e7fff8963f2fe3f8a3ff8dfff880112fff1ffcb18439f4fd29fffe94ffe94842917c49110201245f17c49124491244310c0210be2493e948429f900400844,0xbf2fcbf2fcbff97e5f83e0fffe0280a5f97e5297e5297e8297f7297f0297ff297e52fc05ffffffc631fc63f8ffff8c7fffffff846300463cff01f802008c39f,0x55ad6a94d569ad509ad409ad509ad7f5ad6a3fd5221d455a92a2ad6b5fd2ffa53f4f843fffd7fa575f4d7fffd7f508422ffc3aaeaa5f94a5294a5fffff297e5,0x1f003e003421037ad80401835bd6f40108401784a1004a10bc2f0b42f07c2100000ffc1f07dad07c2102535ad6b57a535ad6a9ad2a9aeab5ad6a7afea70d6a3,0x2b5426b5fd6b5abff54a5150d6a4a86b5ad5a10b4210842d0bc2008021685a10842107c215ffed6ffe10fc3ff840b0856b5b5ab5842b0ad61fffff004a128401,0x3f508455a86b5ad6b507c00684206b7ade802108021785e1685e000420e0380e01ade0021e0025094200fc0083401eb60128401784a100389a5574ad514ad409,0x1e94eb49aeab4d2755aeab5d1f5fd1c3ad0c5ad6b494eb29d6909d6809d6909d6bfad6b43fe9221e85ad2b42d6b5a086ab5d6a8a56baad649afeb5fd6b5ad6af,0x3e74a4e93a469108814b181488494852108001001bb6eda10b45f17e42088611345f1044110c20104430ec4118c5ffffff087ff6b7ff10be3088020a53ad6b5a,0x1ff299ff29a1129a11298c6298df37cd137ca5314c62ffe0fc231803e5314dfffcc6f886310d2c73123608436092248c4211c42608e9001231086e631c7108ff,0x1130627304318823100220826104c4314c4114c5f14c411044210a7ffce610cfe217fe217e6c9b02c0b07b6044267d9f615052c4c62c6308fca6298a6298a6,0xdf298c507c1f84630f98df298a6298a6f84a6404a6844a6844a6294df094c0094c17bc2f7b36cdb02cd8be2f882208982f83e0f802106d8cdfc42f844110462,0x3e040020004006fdbf6fc21fb42709ce109c210b427ffffff843ffb5bff843f39c27384670b9a169c21384e10fce107c25414b1318b18c230298c6298df37cd1,0x4c11ffffffe217fec67fe217fe839c2739c23385ac60422107e1f840d0840d004210042d0ffe10ffed6ffe10fc000b42d084210fc3f083e0fb5bff843ffffff,0x3e008c43100236084360c4210c4260bff10bff633ff10be3005ac60422107e1f847f1fd8cffc42ffffff802007c08004431886367d9f1b06217c7f608e238ce2,0x2e6398d6059f1098e608626398e60020007e80019f67d816345f17c411044c17c620046200462f83e11881f08c4e60c4e60c4310c43100000002107d8cffc42,0xdf294c530025300253422534225314c5314c0298a6280000423187cc6f8025314c00840008002f8be20882208822004620886218840000000841f10be008862,0x1006c021835b06c3e1080210fc3f0b43f28401f80a1094014143d685a008401784200040100000041ad87c21f802501425414b1298df2c23184605298df37cd1,0x1298a6004b08c230894c68c225314d08c230884000800208822004620800000021004621002310c41104431086210c431398e63581639821898e6398260c40,0x200fc05087e00a0bf0842198433f801f28425094a184ff00ffffffcbf0fc01ff5bf87e1f2a0a5318c5318a6294a62980129801298a6298a6298c500000298c5,0x3fffb42168421085a1f80a1007e028401eb401eb4017840178401f843ffb5bff843f0041f07c010200128560fb5bff843f0050541401fffff022610843f287e5,0x870a5ff0002f0a5e7fe81fc08180422162631625318c531a26f94a629a1129a11298a6298a6f98dffc63ff98df004a6298012a0bf8c7ff31be0094c53003f,0x18c0b1a2f8863188411044c10fffffc60ffc2107d8c77c42183e0040a504110bc00529405416e5817e5000bc280a0ff000e4380e1780e0000003fc003fc843fc,0x7f10c60083e1fa0005282cfb1c360c42f8dcc6058d17c4718842188411044c11d5f57d4210d410814c6394211c43f887f0041f0fd0000c0167d8e1b06217c6e,0xa629a262941f2fca6280bf07c1f8c61f318a21fc4398020987e804d4a08be298c4210c4208833faa6a108730866a1087364d837304310d93605831098e62982,0x436302c98be298c4210c42088226087327e63108930866e630831088529be5414a82fcb0894c537cb08962531be5846308c3e5298a629be5298a6298df294c6,0xa6017821fc4318020f87e8000840b3ec70d8210d8c0b1a2f88e31084310822089823fc9f20062188800848e63087108821fc4398020987e804c840b26c98d82,0x2f881f20be20085ffa07f023ff1fc42515052c4c62c6308c0a6318a6314c5344c5280a531780e03908c78531b8529be8297f02c4a6fc0b129be5298a6f94a6,0x3ff701c0723ff183e01b87f1ffffffc0007c1f07ddff801f1fffff80ff003ee77c0ef8c1ff83e31fc00ffc08ffc601806e1fc64538631843f07c62208810b9c3,0x1f003f7003f0803ff043e5283ff017e52fcbff83e007d1ffc000f83e8ffca007c1ffffff2ffff47d1ff83ffbffe0fffffffd1f87fff2ffffffc0007ffff8008,0x78109e91612938d23188433a4214e0634ffe91884348429c085838c6707c00800a5f83f0442f0014052fc1f2a0b72c0bf294052fc00fdc00f83e0fc3e0f9400,0xa52961f87ca5f94bf2fcbf294bffc0a5294bf294bf414bfb94bf814a52fca5297ffffff087fe52fcbff94052fc43188697a5e94ffef49ce116122c24621885f,0x10821ffc2208af7109081086210be21080110be11085f1304c108421086c17c4010be5f94a5]) (hintWords 512 56 [0x24920924824920924825128904e271389c4e271387245228e47245271389c4e27128944a251209048241209248249209248249209248249209046231188a45,0x43139067e3fa01027f981fcf27f369f8fc7f3f9ac9c7f271fc9c4e3f1389c46231e88c783d1e4d46f351bcd46c361b0d86c361b8d86d361ac944a321289248,0x59d4160b059d6620b1982c160b0582c160b3a8e468331c82c160b0582c160b4402c160b9882c160b0582c160b058e662391ca190d30431389c86271389c88,0x271b49c6c2723cd48f47a3d148a47a411e6e451bd028a45228dd88479ae626b35a29228a489b8d6583715caf323515c72391ca38f08d1c9e0160b0582c160b,0x1e0f0784e270f06633271389c4e27138ee06034ccd86c270180c06030180c06030180c064c1bf126f351b0d86c361b0d84e271389c4e371389c6c271389c4e,0x4d26934b04ca656099582c1607f3f9fcfe7f361fd667f361acd86c361148a9a4d26932b04cac132b04cac132b03ba6d3606030186633030189c3c270f09c3c,0x2492092489a920903f1e8f07a3c1e8f0783c5f2f57a3f1f8f07a3d1e4d0c86432190924824920924824920924824120d86c362cd666c36114d69a4d2686e37,0x9c1b0d937361b0d86c3632592c964b266e6432269349a9b269346432269343f1e8f07a3c1e8f0783c5f2f57a3f1f8f07a3d1e4d0c8649b1909248249209248,0x1f8f4783d1e0f478bd5e8fc7e3c1e8f4783f9a0f4783d1e0f4783c1e2f57a3f1f8f07a3d1e02c17390582c160b0582c160b0582c160b0582c160b5b1b0d86c,0x1c8e473411c8e6813fca64f2b3e9e9389c4e271389c469f9188c46234f88d92231188c4a2512a7a4a9e128924a24928924924924d53b48a45226b35cec733a,0xa4928944a25126904925124944924924924946924944925124924924924928d249268ed22512a8849249249267a311a8b9aa22368798a0d0b2e391cd087239,0x27139224e271391e4e2723c9c4e231188c512311b3ed32311a92d2271189c461c91872463f918724e1c918fe4e1c8e4fe463fa2914463f9fc8c4623128954a,0xa91f6a2dfa8511b8986d368d86c361b0d94d361b0d86c362869f4e50b69b46c361b0d66ca69f6987d3ed2f419da551e8c4e271389c4e])) n60_cfg n60_l6 n60_len6 rfl (by decide +kernel)
def n60_d7_1 := [[AB,DT,GK,HI,JB,JJ],[DT,GK,HI,HZ,IF,JB,JJ],[DT,GK,HI,HZ,IF,JJ],[J,DT,GK,HI,IF,JJ],[DT,GK,HI,ID,IE,IF,JB],[DT,GK,HI,ID,IE,JB],[AJ,DT,GK,HI,IE,JB],[DT,GK,HI,IE,JB,JH],[T,DT,GK,HI,IE,JB],[AM,DT,GK,HG,IF,JJ],[DT,GE,GK,HG,HI,IF,JJ],[DT,GE,GK,HG,IF,JJ],[DT,GE,GK,HI,IE,JB],[DT,GE,HI,IB,IF,JB,JJ],[DT,GE,HG,IF,JB,JJ],[DT,GE,HG,IF,JJ],[I,DT,GK,HG,IF,JJ],[AM,DT,GE,IF,JB,JJ],[DT,GE,HI,IE,IF,JB],[DT,GE,HI,IE,JB,JJ],[DT,GE,HI,IE,JB],[D,DT,GE,HI,IF,JB],[AD,DT,GE,HI,JB,JJ],[F,DT,GE,HI,IF,JB],[DT,GI,HI,IF,JB,JJ],[AO,DT,GK,IF,JB,JJ],[DT,GK,HI,IE,JB,JI],[DT,GK,HK,IF,JB,JJ],[DT,GF,HI,IF,JB,JJ],[I,DT,GK,HI,IE,JB],[AM,DT,GK,HI,IE,JB],[AM,BE,DT,IF,JB,JJ],[AM,DT,GK,IE,IF,JB],[AM,DT,GK,IE,JB,JJ],[AM,DT,GK,IE,JB],[D,AM,DT,GK,IF,JB],[AD,AM,DT,GK,JB,JJ],[F,AM,DT,GK,IF,JB],[Q,DT,GK,HI,IF,JB],[Q,DT,GK,HI,IF],[Q,DT,GK,HI,JB,JJ],[DT,GK,HI,IE,IU,JB],[L,DT,GK,HI,IE,JB],[DT,GK,HI,IE,JB,JG],[U,DT,GK,HI,IE,JB],[Q,DT,GK,HI,IE,JB],[Q,DT,GK,HI,IE],[Q,DT,GK,HI,JB],[O,Q,DT,GK,HI,IF],[DT,EU,GB,ID,IE,IF],[DT,EU,GB,GK,HI,IE,IF,IU],[L,DT,EU,GB,GK,HI,IE,IF],[DT,GK,HI,IF,IY,JJ],[BQ,DT,GK,HI,IE,IF],[AB,DT,EU,GK,HI,IE],[J,AB,DT,GK,HI,JJ],[AB,DT,EU,GK,HI,IG],[DT,EU,GK,HI,ID,IE,IF,IU],[L,DT,EU,GK,HI,ID,IE,IF],[U,DT,EU,HI,ID,IE,IF],[AC,DT,EU,GK,HI,IF],[AJ,DT,EU,GK,HI,IE,IF,IU],[L,AJ,DT,EU,GK,HI,IE,IF],[AJ,DT,EU,HI,IE,IF,JG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l7_1 : LevelN true n60_T 7 n60_d7_1 :=
  levelStep_fast (nl := 86) (nx := n60_x6) (hintZip n60_h 4087 (hintWords 32 102 [0x4210be21084210c421086c17c42fa842208001012c9b1206084060922480421004260be9001201081f633ff10bfe401290240902402110014b1814884948521,0x2c48d8217d82489224892e1085f1384360bee18d3ffa5210a7e217dcc6386210c5ff885f48821ffc3810457f8848488421102217d22f898217c4c1304218998,0x94fc090253f4012c9b12c0b122489224892260869001290852e631c31086348863100611b0436086210c4218862fa7e94ffff48bff17d22260201612c9b12c,0x3e6fc206818b1fc0a5f98dffffff07fe601bff84630298c50a7e14a52900529f853f498094812642529ba529425210c4314a5299a426499294a5294be6948429,0xa5897e58c4bfffff08c61f297e58962589628f9637f963f2c4a5ffca5880a58fffff9be5f98a6fffe6f9bf7ffee6f23fffc4c6fc63fffe3f2963f318df31bff,0xa1298062980607fe0f83ad818068340d3180dffdbf07cc0318c031be6f99a628000300c0000c607c00ffdadf94c6297e52c6312c63f8fca58c4bff97ff2fe05,0x19b1ffe39b26c9ed8e9b06360c6c70d8e031ce617e52b4212b53d6a4a90a4a14a5294b53f2842548009035a0fa53f2a4a12a4a1f95304943d494252a40928409,0x2e08442f8fe3fb5a377c4367fec10c7f77c4c6086d6886cfb05f1330c1318effdce00fff18c1d9f673fffb366d93639a064e63fce6d6cf6c60e7704e6d6cf6c,0xc0317ef0bde1ffdef43aeef842e4087fb887ff8861008617087ff887f17c5f10c2010443ffc5f18c40b81000840ef81c3ffc4010fe3f8802fbdfffbfeefbbe1,0x421084360be20085f2fca5294c6f97e5fc3f0f94a6298a537cc5fdcc5fc0c5ffcc5f94a6f98bfb98bf818bff98bf294df298a6282e0443ff817ff300c5f97ff,0xfd0007c600b1cc70dcc6058d10c4318c4208822608600000018c43100600840e631c3108621043ff844115ee21210210c4217c421002217c2210be260982,0x2260be0000000840e631df10be3188631006170d9f18c431880317c1f403fffa10ebbbee03903b8fe300dc3f8c1702000001df0387f00c62fa06318be818c01,0x41ad814212886310c6008001fa000180221886318841104000000310c430042018843731ccf8dcc6b02c1884c731cc004000fd00031cc7302c68be2f8822,0x11f2fca82c0bf280174000847c054140040110f8205f80a0007e040008001a0087e0eb7ad80401835b06c00f0fc2508025084a1285a128001004000002008000,0x100fb5bff843f00000ffd1f87ca5ffff0442f0ffcbf2dcb02fcbf017e5002e0443e0817e0294a8414a840000421084421744208820a5fa3f044110420a5ba0a5,0x3f0fc0f085a1f8000000010041f6b7ff087ff40000084270b42d084210802008001034010fc1d6b421681e1084210b43f0002008001083ed6ffe10ffe0403e0,0x43984337318e388471802360c42f8dcc6058d18c42088226086018862180210398c70c4218d03f8100080200398c70c4218000004000800dfb7e068021f83ad,0x6212449480091884348429188434b26c1b0421b12c0b062131cc7304318873004130fd0099ce164d931b06210dcc6059311c5318842188411044c11e6004c62,0xe529be547ca82fcb0894c537cb08962631631847ff294c5314c5298df37cd131405298a6014a6317e007e118c0a63144318869024094fd0048c011244918842,0x4208822608e000000188621802106d8cd9c423886310e6008261fa01339c2c9b26360c421b98c0b26238a631084310822089823cc0098c421cc219b98c71c42,0xa6298df37cd137c05314c50000084630f98df294df414bf8162537e05894df294c0294c0294c218c4318020007e8000e70b36cd8d8210d8c0b1a2388e310843,0x2258fe108a230fde30fc0b18c0bf2fff08163f894b08c61fb83f087e208c205f80b08461fbc61ffc4a5894bf8c2058c2008c21f895052c4a637cb08c611814a6,0x26004ca10941d6c2600c03d9ce73994219c2709886310c6008001fa0001802000003188401802100c4310c620882218862731cc1b98d6058e6398260c50fc0b0,0x108f94b7417e8294a82fca8f83f740008f80a507d00f97e02c3f7fc3e8fa3f0fffff2fe1f87e1f0003f0200044c0108401784a1004a1094330042004c0100413,0x210042098433f843f075b30867f0867f9fe7f0201f0227f08660982739ce7ffa3e5297e5416e5014a005c082fc05ffe10bc105fc0b0043e5fa1052a3e007d08,0x1cc1a07f02001004001884300000639ccf800107fff0fc0108401f801f00420f843ffffff075bff87fffffff403e00fc20f87e1f83e0ffffff80010042100421,0x3e0785e1284012842d094000040100000004010020d6c0a10940807c08000204020d6c0a1094000006008c4210c4208823108600840310863731ac0b062131cc,0x3e02ffe84210529000fa11042205420a80011d003af001fd7fde000000f83a0f81fe403e0477e8ebfe87a000f8001f83ad00401f83adeb6010060df81e100401,0xf80bf07ca045ee8fffff07c1f00000f83e002000f83e0f83e0414a8414be421084421f44208814a8821052fd052a0a52a0b02fca007d000210029410f8205,0x2e005ee8bdeff47ffffdc1c07f8800000ff01c0701c072ff2f0a0ff000043ffe7ff0e17ffe7fe5e7ffc07ca02fc0005c00f800000000f821f07e0045ee800000,0x3ff2fc1f2fca6b98a6b98a5fdee8ffe06b9a1fbfcc6bfffffffff35cc635cdf317e82fcdf2fcc505fe601bf7b98d7fdefffffff298c5bdd17b8017ba2f7bfd17,0xbf01610ba108840a5ba108297e800000fa0b7294a5294bfbdffef97fff97e82fcbf2ffe5fffff294a5fdef7f7ffffffffffcbf2fcbf2fee5fc3e5fffe5f94bf,0x2f7422f747ffffa2f747fffffffffffe847d1f47d1f47d1ffa3f041505fa3f042210ba210fa3e541505fa3e5420a5ba0a5817e5f8105417e0002e80010887c10,0x3ed6ffe10fc080002007dadffc21fffffffc000f5a00f5a00bc200bc20083e0083e00a000fc0a5fc3e5297e5817e5014a087c102fc05ff910fa205fa0a8003e8,0x3ffe7f9ffffff45feffa68f4d3e9a7e94fd1210a68fffff4fbfe54bc3f79429a3c3f2d3e1a51e1f87e148429a7ff4fd29ffffff094a16842d084210b43ff843f,0x5080254d10540681ffda1a5021284a200040481204a7ff024840b26c481821018c0b122489201084010922489823a48a4a842224214a98c2284227ffffffff,0x294a53f4fd001f828dffc21a50340029ffffffa53e10003f0253ff8534a253f28025480290a428427e1fa69ffd289a2694a529fa15210a688fd21ffc0b4a153f,0xfc094ffe14d2894fc00081200a4290b26c4892248982fa4004fd8cffc42ffd004a4090252c605221252148409100020304060802100420080200034ffe94,0x29442694a2294fd3f4a53e94fd25a5294fd294a52947fe8045d1ffffe8e7e94e53f4f811747ffffd3ffa5294a53f4fd001f828dffc21a50340029ffffffa53e1,0x27f997ffffd3fa5294ffd17ffffcffffffffff0fd344d134fd3f74dc3fbdc296ffe10d28148429ffffffd29f0dee1fd2e9a2ee9a7e9fa5294a5ef4b8697a5d34,0x7ff3ffff3]) (hintWords 512 56 [0x369fcb152ae9fcb07fa6d1a767fae56cfe58359acb05aac398d75a3e9f6b27dac1f4fb57d3d46987d3ed5aaa7d3ed52a67d1cb7c63a7a8d1674e271b8dc4e2,0x361b0d833199fc667f401fdcc7f3f9fcfe7e3f3b9148a36228d962451b11561b0228d86c45228b06c35969075f2c568b159a9961c35e2c1fcb07f36ea3668a,0x369b28e6e371b11e6c361acd966781a5349a6ea6aca9a4d26935a74d235348d4d2693564781a4d2693c1e0f0644d54134644d268d2693c1e2c6ed3c1e0f033,0x7c9f5c2f1a4a3d1f74b639ae771b9269349a4d26ae370b7dbadb6c7b376d68d46daad3689b59de3516feee90dc4c59ac86f37ee5c26c361b2a46c709b0d86c,0x9c5eef5793fde39a7fc79fcfe7f3fde2ef6a9c3e1f1707bbddeef87c3ddef38b7964b65b2c96595382d96cb259bb5d6e7c8b75a3798fdcb86cf4a9ea3d1f6d,0xb19b51e8a45229148a45229148a452291e8a4522914ed45229148a45229148abf5f5dd63452291481451b5148a47a41148a7e960d772361b0d86c365f3a37a,0x9a1c0e070bf72ba97422ce5148a453dd148a453ddee8a4522914f745229f08a7c22a728a45229148a45229148a45228b2592c96cb6b79c967017fbedcd1f8e,0x48240fc6a356dec35ca79ad226b359acd66d359acd658359acd64e27244da4e271609c4edb582b74e271389c4e271389c4e381c0b47047a3c8a4565968ae57,0x3f9fcfe7f36574fe6c3f9fe666e371a8d87f3f9b0fe6c3f9b0fe7f361b4fe6c3f9acfe6c3f9b0fe6d3f1f9207e3fa01027f73399c27f3fd88b06b359fcfe7e,0x9a0f07980e675aec5a47a3d9670381c106ee41a61d26a771a9306a419a88b34381c0e070381c2feeee5ba7aa83baa62bf4b3523d1e6b359fcde7f3f9b0fe6c,0x58d06782844229eda3a9b10c6c44605104e271b29c842c160b06c6b220b086a6e0cb06c3660b02582c1b11088360fc7a3c1e8f07a3c5eaf47e3f1e0f47a3c,0x271d3035b59938160b05a18660b05a18160b431d4ea330582f08e271b8dc4e2c202c160b430cc160b4302c16863a9d4660b05d68160b0582c16b30582eb40b,0xd80b0582c17620582d0c0b05c22c2860582d0c0bb0218164e0582c160b43578160b4302c16863a9d56c0b05b58160baeb5816d66b60ab985])) n60_cfg n60_l6 n60_len6 rfl (by decide +kernel)
def n60_d7 : List (List Nat) := (n60_d7_0 ++ n60_d7_1)
theorem n60_l7 : LevelN true n60_T 7 n60_d7 := (LevelN_append n60_l7_0 n60_l7_1)
def n60_x7 := toC16 n60_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len7 : 128 = n60_d7.length := by decide +kernel
def n60_d8_0 := [[DT,EU,GK,HI,IF,IS,JJ],[CU,DT,GK,HI,IF,JB,JJ],[D,CU,DT,EU,GK,HI,IF],[DT,EK,GA,GK,HI,IF,JJ],[BM,DT,GA,GK,HI,IF,JJ],[DT,GA,GK,HI,IF,JB,JJ],[O,DT,GA,GK,HI,IF,JJ],[R,DT,EU,GK,HI,IF,JJ],[DT,EU,GA,GK,HI,IE,IF],[D,DT,EU,GA,GK,HI,IF],[DT,EU,GK,HI,IF,IM,JJ],[BG,DT,GK,HI,IF,JB,JJ],[O,BG,DT,GK,HI,IF,JJ],[BG,DT,EU,GK,HI,IE,IF],[D,BG,DT,EU,GK,HI,IF],[DT,EU,GK,HI,IF,IP,JJ],[BX,DT,GK,HI,IF,JB,JJ],[D,BX,DT,EU,GK,HI,IF],[DT,EU,FS,GK,HI,IF,JJ],[DT,EU,GK,HI,IF,IT,JJ],[DE,DT,GK,HI,IF,JB,JJ],[O,DE,DT,GK,HI,IF,JJ],[DE,DT,EU,GK,HI,IE,IF],[DT,GK,GX,HI,IF,JB,JJ],[V,DT,EU,GK,HI,IF,JJ],[B,DT,EU,GK,HI,IF],[DT,EU,GK,GX,HI,IE,IF],[DT,EY,GK,HI,IF,JJ],[DT,EO,GK,HI,IF,JJ],[DT,EU,GK,HI,IF,IH,JJ],[AE,DT,GK,HI,IF,JB,JJ],[AE,DT,EU,GK,HI,IE,IF],[DT,EU,FI,GK,HI,IF,JJ],[DT,EU,GK,HI,IF,IQ,JJ],[CD,DT,GK,HI,IF,JB,JJ],[O,CD,DT,GK,HI,IF,JJ],[CD,DT,EU,GK,HF,HI,IF,JJ],[CD,DT,EU,GK,HI,IE,IF],[DT,EU,FZ,GK,HI,IF,JJ],[DT,FZ,GK,HI,IF,JJ],[BY,DT,GK,HI,IF,JJ],[DN,DT,EU,GB,GK,HI,IF,JJ],[DN,DT,EU,GK,HI,ID,IF,JJ],[AJ,DN,DT,EU,GK,HI,IF,JJ],[DT,GK,HI,IF,IV,JB,JJ],[O,DT,GK,HI,IF,IV,JJ],[BS,DT,EU,GK,HI,IF,JJ],[DT,EU,GK,HI,ID,IF,IV,JJ],[DT,EU,GK,HI,IE,IF,IV],[D,DT,EU,GK,HI,IF,IV],[E,DT,EU,GK,HI,IF],[DT,EU,EW,GK,HI,IF,JJ],[DT,EU,GK,HI,IF,IR],[K,DT,GK,HI,IF,JB,JJ],[K,O,DT,GK,HI,IF,JJ],[K,DT,EU,GK,HI,ID,IF,JJ],[K,DT,EU,GK,HI,IE,IF],[D,K,DT,EU,GK,HI,IF],[DT,EU,FM,GK,HI,IF,JJ],[DT,FM,GK,HI,IF,JJ],[CV,DT,GK,HI,IF,JJ],[CK,DT,EU,GB,GK,HI,IF,JJ],[CK,DT,EU,GK,HI,ID,IF,JJ],[AJ,CK,DT,EU,GK,HI,IF,JJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l8_0 : LevelN true n60_T 8 n60_d8_0 :=
  levelStep_fast (nl := 128) (nx := n60_x7) (hintZip n60_h 6424 (hintWords 32 102 [0x816adbbb3761b076d6842d0ac27904e1904e1084210b42700561184040fc0309021c008100481685a108421511445288150484510212114d691410900120081,0x2d0fc2700421004210842d09d445114a0a82450424535a450424ffc01ffc0100020080200802e6803f6b8230803f08c2319001fac0b587ff0000102c3ff8004,0x1bff843f5857f02fe00ac200ac3d6ac3d6ac2f0ac2f0ac395856bf816b5b5ab5842b5856b587ffffd615ad6b58420f84000041f0ffe0010816fdbb03421035a1,0xfa2689a2115a22b44d109a2695ad0882208840088e1104420c822105a2689a2689a2689ad6b4426b44168846842d084210b43f08020085a168421087e10ffed,0x34f20f441e99a733432687a26b44d1344d134cd135ad68e7d0c5f10c6200c4e6098311082f9062d0f4411064d0f441001ff801ffff7fdff7afe8e0d1f433e8fa,0x5f20c5f20c4320862f8c8218be02106201083139831398310c4310c4a22883510421908a2288a6308a1088301008ffd0867d8e6398ed7f47d1f47d3347d1344,0x842108421084210842108421083211c421084190842108421084210821fc4318000fffe800084233ec70d8310be37318e6385f10c621885f18c421886260863,0x815103b6903669027090320902409081207e4204842048420400ffc0047ffb06c1b47fe701c07d9f07510845108451084510845108451084510845108421084,0x39fe7f9fe001c0701c00381064200372d734216872118421085a119024090240fc04087ad0b48178421204842108409024235a42042409084207ff21081fac84,0x179cfffffff39c820082208800a02a0a82c0bf283e0e03e0e03e8e03ffe03ffe03fde03ffe03efe14a0e7c052f0a0e7cbc4178507105e141c0039fe7f9fe7f9f,0x8107c1f07c1ffffffcfc1fcfc1fcffffcffbfcffffcfdfff83e0ffd1fffc1f47fff07d6bffffffffffffffffe73fcfd7f02fe0ce72bcaf2bcaf3f5ff3f5ff3f,0x4205ab6bacd50541db5a10b42b08e4150541384210842d08d4150541fa881528240a82a0fc0a085a168421085445114a205412114408484535a4504245048a,0x421884310c4c10d445106a50942191445114c611421100a1880a18be3508621a8431014a18be0528627306273062188621886200c8a0fd6a5283ffa94102c20,0x8422884228842288422884228842288422884228842108421084210642108421084210842108421043f88630001fffd000108467d8e1b0421b18e6385f10c62,0xbcff3fcff3fcff3fcff3fc00380e0380f8380f8380fff80fff80fff80fff80fff80fff8007000e001ff8008fff60d8368ffce0380fb3e0e4210842108421084,0x3ebf83ebf83ebf83ebf83ebf83ebfe57f5afe05ad6b5ad6b5ad7f5ad7ffffff5fd7f5fd7f5ad608020882200280a82a0b02fca52839f014bc2839f2f0bc2f0bc,0x240870020401207ad0b40178421005445114a205412114a0a824535a450424080840041f07c1f07ffffffe0f83fffffffffffffffffffffffffff02febfafe0,0x20080200b9a00f5ae08c200bc2308c64007eb06561ffc00004190ffe0010816e5bbb3761b076d6ec21db43909e413864138427084e10b42700721184040fc03,0x3fffff215af3958420f84000041f0ffe0010816fdbb037610fc1b6b421687e138027087e0384210842d09d44511440848450424535a450424ffc01ffc0100020,0x344168846842d084210b43f08020087ad0b40178421007e10ffed6ffe10fc0bfe7eb08039080390f5b90f5b90bc390bc390ad61ce7e0ce72d6af210af215e721,0x1ec5b1cc731da5e8fa3e8fa668e3d108bd1083d1083d1083d1183d118ad1347d1342208822106220c4c1118716b4411082d1344d1344d3344d6b5a2689a2689a,0x840b56ded9bbd5b5b6b4216e97a3cb4ad4b47d68e1d1c3a6e8e30ac2309343d1021004010b42d0875a0e89a22b44d2b44d6881d109a6e89ad6b5a268207ad6f,0x7f07de3ffce319c6338ce338ce33fc9f20c83200802009f20ce320c0347c64bfc6418c6418c6478c6400c6470c64f8c6418cff1901afac0b5ebc80002058400,0x8421084210842108721104213e4211e42100421364213e421144210842108421064210842108421084210842108420c7ff8c6f03fffffdef2109ffffe318c63,0x39f2f0bc2f3fcff01c0701c0701cff01fff1e00739ce3fe0e001fe23ffe5fffe77ffe7fffe001f073fc7f01cfff807ffef7ffffffc1f79fff39ce739ce739084,0x4017c004805e0012e17fe013be248920108401092248862183e24fd4950840484295015f18d435004300d6b5fc1f7fffffbfe0fbfefffffff94afe7de52f0af,0x2a507e802569fac090254a4ed360d93b09d244c9274912308d240912a0a9240881f1012048129ffc0952829ffd2000840fa4214805fb812017d004804310c40,0x16a5a96a5a94a57aeb07d725fd785c96a5fd4b52969025204a72d4a6410c9294a5324a6494a5a992439481200fc000a5a16842948539525490a829535b252520,0x1344d294a53f4f83f402401f80014d001f829f0802008280a0021a50290853407e9f07fe007c1f051e0007ff0fe4094812c4a529030af815257d5f5494a5a96a,0x16bfa2cb5baceb3beb58fe3f8dc3b0c645907f27c64190641906459164f93e4712c4193e421084ce52908534ffe80a0120a0120a7ee0a029f40280a7fe0a77f4,0x261084219917354c81504939902124c13992c1090242041f5affffad7bfec1b92d6791e47d9e47f91640609f01364d90e439144511445114451144510842111f,0x60fff663e3639c4007eb04d61f2013004130ffe0990819ce73b4f6150773b4c360cc2b0ce413864138436086c10cc369856118700207e01848108020085a1,0x38cffd9f9fe7f9cffffcc846b26c9fd8c67d8c9b273ffe7ffb19ffcdad9b98c74c9f9818c24dad9b80e031c4f900444fecbcfecfffec1b3e3fb3ec44c0c04fec,0x1ad9fffffffffffe7f6ffff6cfff6ffff6ffedfb7ed9b5b3ff01ff8000fff9fe038de71be47e60ffc1f9ffe8ffff7fffe007dffffffffffe0fb7fffa3ed07fff,0x19538eaa52eaa50eaa50eaa50eaa60eaa612a4a9eaaa888220944188825306261c55aa84a509555555555555656b5ad5552555525544aa8555ae7f9fe7fffff3,0x1b5cd4f2a92b2a9eb5386a70d5b538c3908c24a8ea4084010042d0b421ad42aaaaaaa92aaa92aa55541aaaadad6b5a86aaa8019c800ccb1cc731d5cd4f53d4f5,0xe338ceafabea1a86a0280afa80300c6a19d1f1aaff1a8631a8631a8031a8031a9c31abe31a8633806a057eb06575fa000083210014a0b72ded9bbadabb6b421,0x14afa94a0294a0294ada94afa94a2108a5294a229441a94a2288a228842108a5108a510831ffe318000fffff0014a57ffff8c6318c7f07c03ffce319c6338ce3,0xf53801ff8d5220e4326abaaa649b26d74a5ad4ee73ded355375f6d549d4acd739a94801ff801ffffff07c07ffce739ce739cea2288a2288a228872114a2110a,0x3e5283ff014bf283ff2fcbf2fffffffe0f83e0f83fff83e0003e0ffffff8000f8000fa000fdc00ff7e0fffe0ffc1f07c1f07c1f003e007e56ffd6b97ff297ff5,0x1831118711043110431108b1108311083110831118311183110431104420884210842108c610821108420882210842088221339cfc1f07ffff83e0fbfeffffff,0x16b721c07216b1a0601b87f18c8b20fe4f8c8320c8320c8b22c802008e20083200842108002d600316c731cc70962188621898218c4422c442284420c4420c44,0x3fbb5b67948e73809fa83e021ea73fc631fcfff83cb5f9085af7dd83685acef380fb3e0ea2288a2288a2288a2288822c80f93e026c9b21c8721084203cb5f908,0x2b5fd6b5afff54a515fd6a4a92b54d6b5ad6954d755056a4ad655a92b5fd7f5ad6b5c06b5f8ab5ad5efaffffaa56b4a4004d6bffbdff27c9ffbfeaaaabffffef,0xa028010000a6b40a084139feb5fce7ffcffffcfffffffff9ff2f9dbff8d9ffffe9fcfe9fcff5affe4ffff5ffea4afcfffcbff257e94d569ad509ad409ad509,0x81083e100001ffc1f007e807c01184610040107c3ff800a504000b7ede81a1081bd6b8200b9ad085a1f85e0084200bc230802308421085a17abeaf814108000,0x141fa14a083e1000840b7edef5aa0a83b6b421687e17bc2a0a82708421085a17a88a2294a528810108a6b48a0848a5054a0a8240a82408141685a1084215102a,0x1a2c88620882260862088225046208982608421288a228212298c22842228225082a0ac4a08c440904a08c4a60c4a60c4a10c4a11c4a508815094120941ffd4a,0x3e10803ff875ffeb5fa6821ad7595eb5f46a5aaab5a56abfd6b400eb5f0ebfad7f5faeabad6b5a7ff42d68210ff41d695a0eb5aaa6bad6b41064200332c7302c,0x3ff58001f83e0ce73d680200f5ad0043d6b7adebc200802f084010bc21785e1685e008020080200803f000210003f005a16842108400f83e008000f83e0fb5a0,0x14b5296b587adc8721eb5a10b5e1c8721784210842d0bc01c87210042008021685a108421ce7f9fac205afed6afe10ac3ff87f9ce419ce5ad5e4215e42bce42b,0x182230621088221044210840848463084108840904411021208440f400ebc007f5ff783eaf815f57d5f57d4a5a96a5a96a5a96a5295ffac1f5f57f5bd7f5a97f,0x9e013a4e91e47916459004010040100401084210205840062d8e6058d12c431044113043188815888118881508811888c1888c3888218882104411102310462,0x1a17fc9f2000108080000010100d69001093c807c01ffc1f0040118461004000b9a00f5ae08c200bc230800407d6bfa10b5f7a00750b5bde003faffbfe45901e,0x21090812103e410840ffe42102a2076d207ad204e1205e12048421024090240841f08000083e1ffc002102dfb7a0684206b4010f5a1f85e008420084010bc21,0x2b5ad6b5afe95afff5aeabfad495acab5256bfafeb5ad6a1a8ab5a841f0800dfb7ad085a1f85e108421685e421080210812108d6908109084090810102d0b421,0x2d08421080000041c0701c035bc0043c0f3810003ff801d6803d6802f0802f08020080200802007021aad75afd15a8035afc35afeb5ad5ffa843fa86b525429,0x1610fc3ff872b0f5ab0f5ab0bc2b0bc2b0802b0802b0ad7f02d6b6b56b0856b0ad6b0fd6bffd6b5ad6b6842d6f5bd084210bc2f0b42f00401f800108001f802d,0x144c894418944189441894c1894c18942189425284a2288a2288a6308a1088a5104a1108a2284a1288d085a108421685e1004010b42d084210816b5857f5b5bf,0x1c3f8c6aca87f57c6a1a86a1a86a565595014057d4e57d435294a00339001996398e6385910c4310c4c10c625296252882210625286253062530e25086250862,0x3fffa8fa39de318fe77bc1ece7c84673beec1b4672779c07d9f0751144511445114451144f932407c9f01364d90e4390842101ece7c84672e4380e4672340c03,0x35a56889aeabad6b54d2755aff5a55752ae95ad7f5fd6ab5d603ad7c5ad6b4f7ebfffe92b5a5200275affdeff93e47fdffd1344ffffffff76b6cf291ce77abfa,0x9cffad7e739ffffffe7ffffffffcff97cedffc6cfffff4fe7f4fe7fd69ff27ffffeb5f56be7ffe5ffab5f4a7594eb484eb404eb484eb5fd6b5afff494ff5f]) (hintWords 512 56 [0x234c88db1234c48e0f0b4c086432190c86162090484412090884411f8f4783d1e0f4783c1e0f0783d1e8f072391a0cc72391b8e46e391b8dc2a351a8d0660f,0x1e0f4783d1e0f4783c1e0f0783c1e8f4783c1e0f07a3d1e1609c4e27138284e2b9389c57274c8ac4e271389c4e271389d300a050a81028944a251289448c46,0x2f178bc391c8e668391c976665c0a05021332d96cb2592d964b4591e8f07a3c1e95c783d1e0f4ae3c1e8f0b23c2c8f0b23c2c8f0b23c2c8f0783d1e0f4783d,0x1e0f0783c1e8f07a3c1e8f07a3c1e8f07a3c1e0f0783c1e0f47a3c1e0f47a3c2c4d0c04e271389c4e271389c4e27138be4e2f938be4e2f938be4e2f978bc5e,0x1e0f0783c1e8f47846230d06646da91a6a632303c8c153098468330796cb6592c96cb25a2c96478591e16478591e16478591e0f4783d1e0f4783d1e0f4783d,0x2f97cbe5f2f97cea5f369d4be6c2f97cbe5e2f1c4bc5e391c4e25e2f1c062391c8e47336351a47239351a4d2391c8e472691c8e46267328fc7a3c1e8f07a3c,0x43a189c4e272189c4e27138ee7c3b8dd08771bcdd0a84234e0fa46231e0f87b9b8c4f07833918f0753a9d4e8753a1b0d86c361d4d875364d8ec6c361d4d85f,0x3515d1a8d1c8e51a8e469a472693399f7c8d33ce8ce67339a4ce6932cf4673a420d066773b8ce788b9d9dcee7718ce82c163ba191139429b50c8643218bf38,0x3aa3caf3f2ba3c16574aa54160b059d5100b05a50165f3a97c173d2f97c160b2f82c165f0582cea5f05960ea5f058d0be5f05cecbe0b2f97d1a394915caf3f,0x4d9d1369b4d2693299e0944a27128944e67138944a270189188c46235012e6923118e669349188c46231a48c4618a110a0b0582c160b0582cea88059d4160b,0x3a9d784753a1b0d86c361d4d8753613a804e272749c4e271b09c6c271389c4e27138ea4e4e138d84e271389c4e271389c75271b4ea4e2f9b09c4e271389c9b,0x30180c06030180c060327c0c061b8180c06030180c06030180d44030dc0c06a181a8806030186e374fa7d3ea14fa813e9f3b9dd3e9f4fa7c200fa18401e75,0x521389c4e271389c4e2721108a3199cce6064da6d36373e0cd4451289448c7c19918f646235146646231188c06030180c06058180c9b030180c06030180c06,0x398180c8da3a8d474903018bc5e2f28866391cd2066391c8e472393d8cc72150a51cc2843e1f06e371b8dc28330a8cc66371e8f47a3d1e8f4cc3d1ed186745,0x4d819369b0326e969b1b8dcae9b03529374b4da6d36371ba7d3ea053a114e9f4f9dcee7753a9c6e1007d28200f3399c783c1e0f0783c1e0f28d48531986633,0x9b4d819360605a6d36060326c0c064da6d369b4da6d369b4da6d369b4da6d36374da6d369b])) n60_cfg n60_l7 n60_len7 rfl (by decide +kernel)
def n60_d8_1 := [[A,DR,DT,EU,GK,HI,IF],[DT,EU,GK,HI,IF,IW,JJ],[DT,EK,GK,HI,IF,JB,JJ],[DT,GK,HD,HI,IF,JB,JJ],[Y,DT,EU,GK,HI,IF,JJ],[DT,EU,GK,HD,HI,IE,IF],[DT,EU,GK,HI,IF,II,JJ],[AF,DT,GK,HI,IF,JB,JJ],[AF,DT,EU,GK,HF,IF,JJ],[BM,BO,DT,GK,HI,IF,JJ],[BM,DT,GK,HI,IF,JB,JJ],[BM,DT,EU,GK,HI,IE,IF],[O,DT,GK,HI,IF,JB,JJ],[O,DT,GK,HI,JB,JJ],[DT,EU,GE,HI,IF,JB,JJ],[DT,EU,GE,HI,IF,JJ],[AM,DT,EU,GK,IF,JB,JJ],[AM,DT,EU,GK,IF,JJ],[DT,EU,GK,HI,IE,IF,JB],[DT,EU,GK,HI,IE,JB],[D,DT,EU,GK,HI,IF,JB],[F,DT,EU,GK,HI,IF,JB],[DQ,DT,GK,HI,IF,JB,JJ],[DT,GK,HI,IF,JB,JD,JJ],[H,DT,GK,HI,IF,JB,JJ],[CL,DT,GK,HI,IF,JB,JJ],[DT,GB,GK,HI,IF,JB,JJ],[DT,GK,HI,ID,IF,JB,JJ],[AJ,DT,GK,HI,IF,JB,JJ],[DT,GK,HI,IF,JB,JH,JJ],[T,DT,GK,HI,IF,JB,JJ],[DT,GE,GK,HI,IF,JB,JJ],[DT,GE,HI,IF,JB,JJ],[DT,GK,HI,IF,JB,JI,JJ],[I,DT,GK,HI,IF,JB,JJ],[AM,DT,GK,HI,IF,JB,JJ],[AM,DT,GK,IF,JB,JJ],[DT,GK,HI,IE,IF,JB],[DT,GK,HI,IE,JB,JJ],[DT,GK,HI,IE,JB],[D,DT,GK,HI,IF,JB],[AD,DT,GK,HI,JB,JJ],[F,DT,GK,HI,IF,JB],[D,O,DT,EU,GK,HI,IF],[O,DT,DW,GK,HI,IF,JJ],[O,DO,DT,GK,HI,IF,JJ],[O,DT,GK,HI,IF,IO],[O,DT,GB,GK,HI,IF,JJ],[O,T,DT,GK,HI,IF,JJ],[O,DT,GK,HI,IE,IF],[D,O,DT,GK,HI,IF],[BR,DT,EU,GK,HI,IE],[DT,EU,GK,HB,HI,IF,JJ],[DT,EU,GK,HI,IF,JE,JJ],[DT,EU,GB,ID,IF,JJ],[DT,EU,GB,GK,HI,IE,IF],[DT,ES,GK,HI,IF,JJ],[BQ,DT,GK,HI,IF,JJ],[DT,EU,GK,HI,HV,JJ],[AB,DT,EU,GK,HI,IF,JJ],[AB,DT,EU,GK,HI,JJ],[DT,EU,GK,HI,IC,IF],[C,DT,EU,GK,HI,IF],[DT,EU,GK,HI,ID,IE,IF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l8_1 : LevelN true n60_T 8 n60_d8_1 :=
  levelStep_fast (nl := 128) (nx := n60_x7) (hintZip n60_h 6377 (hintWords 32 102 [0x80088020a7ff4d5354d7f5fa7dff7d3ffffffad7e9aaeabaaeb5ad6bfafeb94d52bae5755aeb55d735afebfaad75451345a7f45d16bfae945d3f552d54aad74,0x1bb6eecdd8ac2db5a10b44711c1211c5217c071004708807089a23882208c4020be01888216004080440f44110022009e21288a229441284422821229ad22842,0x6310862188020886113447f8861f886118c4010c2010c2e10c3d10c23189445114a1284450424535a450844184020086100beb00162ffc00004000ffe001081,0x1e748c4e60c4e6092248c4710867109224898238c624fc0918843484297318e01c6218be73884710c6218c010003ff8004205bb6ec6d1885f1edad085a2388f8,0x16749d233a769386c9384e9224e93a48939c274fc870912a0a9240886310d2f4bd29fa1e939c2c73123608436302c48c4f48c4f48c4338862f8ce218be03a462,0x1487c1007ff4053fffd29f094a1481290252e6a52e085c94a5293a5274a52d49d213a4e9387e03852d0b4270a5270a4004a4214b9ad71d29384e70ffe74ad3f,0x810926a9cc8a084812102f425210a690fd3f4024147a7f47d3f47d3b47fd147fe89a2694a529fa7c00a152f0fde50a68f0fcb4284a17bc2f0828f005210a688,0x130ffe0990819ce73fb9d3d846176e6074c2e0ba613867209c2e09c2138427086613cc2e08c2e207ee184810e0040b8240b9a19b8210843322a6a9902a09273,0x18cfbb6c0302c74c270cdc1631c1084210b187991535318498433531845042474c0c74c0c7398e0818e081831b061031c11b1c4031c4031c1fadd3587ff74c01,0x3f087e10b433987610ec2e08473d87fb1b42108433ffe73086736b67f087e1ffc330cc21d85c10ef7308421dec3f0fc2c7398e98020987ff04c840b26c9b99b,0x4713047ffffffffffdb19b388471886218c4f188e760c4310c6210c62f8c4310c4318ba310d831386c10c6218c5f1886218be31884104c209ce739db730fc33,0x431082208982383e0ffc62188600840e631c7108ff08c5f08c5f18c4310c62189e308c5800c23139831398310c62f8462004627a10f4219b66d9b66c4711c47,0x200200887ff0f843f784a8285e100401787e17fd017ffa17ffe17fc000bde1f841f007ff10c6218de17bc3f43de73858e6386c1885f1b98c0b1c2388e318843,0x2a0908a6b48a0849ff80000ffe00002e6803d6b8230802f08c20200202002f43fe10c3f0fc0210843f0fc3f0fca1787ef28425787e50a0a12bc2f005e100401,0x9b21c87210842003ff80000ffe00003f400000fd000376ddfc1d6ec200fc1b6f5bb0803b684e13e00f09c200fc070bc2708027085a13a88a229440a82422944,0x4e60c4310c43100000006310c40180210398c71c423802310c4008fe81ffe8dff7f70c7fda0ff3e0671fcfb3e0ea2288a2288a2288a2289ffe104fffe4ffc1b,0x3ad671fe03fce3f8ce317d0318c5ff8c6008001fa00039c2c731df1b98310c5f1b98c0b1a2388ff18c4208822608e3100231002318862f80e101c2313983,0x4310060084031086008c431002e6399f1b98d605831098e60c431398e63980fa01f459d6759d6720f73fce03b8f638ce338fe7f8cff19c7f39fe7f9ce0b8100,0xeb3aceb3ac3b387f70fe373aceb0c5f40c6317fe318020007e800060088621fc6310c4317c631082208c4008c4008c6218be01840308c4310c431000000063,0xa00fca00f5a00f5a00bc200bc200800008020000000802000000041ad8142128020280a0083e807d1f1fc7f1806300c03f83e300c63182e04000000fe018063,0x5280170221f040bf017e0f97e5f80000fc0800100f83ad00401f83adeb6010060d6c1b0f81e100401f81e1784a1004a1094250b4250003e0143f0003f0003f,0x1083ed6ffe10fc0107c1f007e0f83e0403ed6ffe10fc01fffff00400003ff47e052fe0885e1f294bf2a0b72c0bf2fbe5f97e0f97e0f97f0f97f0f97e5f97e5,0x100080200398c70c421802310c400800000001f83ad00401f83ad6842df81e100401f81e1084210b43f000200fc0008001eb401eb4017840178401c8161c8560,0x83007e37306218be373181637e31886218be3188411044c10c6310c5f00c201846273062730621886218b2358b2258c01081cc6386210c0118862007e3f8fe0,0x3fff80042111ffb80e18c0e0380e47fe300c6300c0300dc3f8fe4f900019060180040008e2008320080ffc80ffc800000001000011cef900071063f900019063,0x2a5059f63be37306218be37306c1885f1b98c0b1a2f887f18c4310c5f18c4310c42f8c62104411304357d5f1814350c4300d410814c6394210c60ffc000001f,0x3e4f906018c43200212398c20c4227fe3f8c5f40fe310c62f8061fb86c18bee1b062f8c6218be31886200c8317d03f8c5ff8fe21fc4318c620041f0fd0007c60,0x140001405014e50143ffc0abfc0a00000001400014e7015f039431815f00d431a843f88630041f0fd000108167d8e1b0421b1816345f10c62108621044113043,0xee18c633fffff8c631bdef7edced9c6338cff1806338c1ff8000003ffffc0052948ffdc070063f83ee0380e47fe300c031fc1f180601b87f1abeaf8c031a800,0x13f10be908520c7c4017f0e631c31086318c631bdef7bfff7bce73bb6ed8c6318c6edbb6338ce319c6338ce338c633fdc31a0633dc6338c6338c633bc6338063,0x6360bff17d3f4fd29fffe9c7c2817ef84dc5e4613817c7810c5ffe05f17c184805e4612c9b13f6085f6302c48c6c12449c0842f8849125ce1384367dc31a7ff,0x1f37ce7ffbe673b59364c6c6306c64d9399c7318d8c19e6d6cdc318d833cfff98d8c1cdad9b98c71c633a26365e6360d8360d8363e636026367c6c18cff18d80,0x4010c40101204a7ff02463480014fda9eb5c2009cd03442035210a4491241f100421004010d201a44d10d20024000080200002101210a7ed6fc6210d831b073,0x1291a4291840348d234a5a93a40048c211a401081206b4074a4fe40d234ffe348d2348c2348c201a5c9187a91846348123081230805ff8120179004880010123,0x67f8867b886718c5f10c2010c2e10cff10ce318817023e310c430042077fee19fe20086719fe20086748c611a4090253ff81273853d6a46d0846d48021ea529,0x771ffe3f8c0370fe305c08f807f18000001df0387f00c4318863785ef0ffef79ce1fbbee18c6217c7f1fc21720433dc433fc6310c4318be218402185c219fe2,0x5f1b983608436302c489224fc6310c4310c6212449130434800900c621880318843484297318e188431fd03fffe0fa01fffd1ff810ebbbeef8c7fffddd701c8,0x210398c71c423ffe318c5f40c6310c62c0061fb86c18bee1b062f8c6200c6200c6218be81a462ffc6910c621a463101204a7e8027e3024600b1cc4fc6e60c43,0x27763a7f639cc74c0c74fec18d831e18e70d8e7018e77d8218c4318020007e8000e70b1cc70d8310be3731816344711c6310c431082208982380000006218860,0x1c07747f70dc077d8e731d3ecfb39fffd9bbad431d3bb1d31b98367dce6758e9818e9cc7f9b86c638736b66e70d9f60c73b826e631d36b66e77d80639c3f806e,0x3bf7801f7f9ff07c1e7a1f77f5ff780000781f07c1e002e0403e0e83e078fe81ffff07d00fffe8ffc081dc7f18c7f1bc60182e0400630000000fe01baee47fee,0x11fffffff23fe4791fbfefe47fe847fe8bdd1e47effbf91ffa11ffa2f747fffffd1fbfefe47d08fa2f747fffffffffffe0fffc8ff91fe801fefbbf07c1eea3b7,0x3fde801dfbc00fbde003faffbc00000000001f0741f03fffffffff23a8ff5e8fbfe0023fffffffffffefffdffffffffbfff7ffffffffffffff7fffffffffffff,0x3e01fffffffe807c1ffbae870ee81a000b83e807fe8edfbfe801fea1f77fde007dfd7fde0b810000000f83a0f81ffff91f0001f0741d03c0f0000007fe0ff400,0x3e0f8020007ad007ad005e1005e1004000aff90e7eb08100fb5bff843f007e040001ffffff8100ffc1f70c7f775c077c631fc6f1806e1fc6018c000000ef81c3,0x8a21084228842108a2108421084210802110421084410842108421084210846842d084210b43f0003f000200f5a00f5a00bc200bc200fc21ffdadffc21f8020,0x144211442108421084210802108421084210842108421084003ff0011ffec1b06d1ff9c0701f67c1d44211442114421144211442114421144211442108421084,0x8a2288a2288a27ffffff00d9364390e421084003ff0011ffec1b06d1ff9c0701f67c1c8421084228842108a2108422884510845108451084510845108451084,0x3e739de739c0739f6739ce7fffff7bdefdef7b39ce751c8751c8739ce739c6739ce739ce739ce439ce439ce7383e807fe8dff7dd83683fcef380fb3e0ea2288a,0x1293f90749d3ff9d27480e9da4e1ea4e139d244a82a49027484e748ce1685a138527484e1384e1224e9205ef7bdefdef7bdef7b39ce739ce739ce7c6ce741ce7,0x3c8e801d476fd7800f43eefebfef0000005c0807c1d07c0ffffe0fffffe83a0781e000000481290253d6a520087a94a52901d2749d296a4e900129085206b407,0x205294a0b8110f8205f80a029400f97e02c0b0294a52fffe280a02f400ebc007f5ff78000003e0e83e07ffe0e83a0781e000000ff91d47faf47dff0011fff91f,0x8c188ec11c4711c4713047208e2388e211c4711ce311c62608ec39c471084717fffffffffed8cda8e41284439c4239c6211ce885e082dcb02fca5f03e501605,0xe1904e109c213842d09c6118461204612042008021685a10842100000500815048000420db5bb3842708c617bdef7bd9b66d9b66c6259d6239c6239c6239c62,0x2587cb18f9fe7f9fe7c7e4338ce3c1fe33e0671e0e739cfffffff7bff894b07ffce718ce00fd6002c3e400010002001ce16edbbb3761b076d6ec21db42709e41,0x3effbfffebfeff83e0fbfe8fbff7fbffd7fdeff94afffde52fcafffcbf2fcbffffff7fc1f7fc1f7bdeffffffffffffffff07fff07ffff94bf7ffefffe58c4b18,0x10347c7840dc370c6318fe3f8c1ff83ffb6edbb6edb91e4791e47d9e47f93e40609f01364d90e43914451144511445114451084211ff7fffffffffffffffffff,0x2d2b4ad2b4a5695a5695a5294bffffd184790895ad2b4a5647fe847fe895ad2b4a56c211847d08fa2ceb3aceb3a4390e4390dc390ffffa3fffa1d6b387290fe3,0x1204e0000fc000812d0cc214a4290012048020081329ce564a6c10003e4012b4fd604813292769386c9d84e9da6493a489f8c011a70400489505492051f423c8,0x2d2b4a5297c1f04ad695a52b02e0fcad695a52b000007fe0ffc12b5a5694ac0f8018000000013ff81204ffe04a6734d9320d8324a5294c9364c9364a66992420,0x1795e5795e5795faebbfd725d9765c97f5fd6b5ad7f4211e45a5695a5694ad2b4ad2b4a5292308f211f47ff2b5a5694ac8ffd08ffd12b5a5694adf423f695a52,0x3b47fffd7ffe9f87fff8534f87ffa7fe808288a7fe00b7ff086940a4214d3ffa03ffa029ffffffffe94f87ff0da5694ad2b4a5295f1ffdff2b5a5694ad95e579,0x1ffa7f4f83e9053c8fa7f4fdff4bd3c8fd3e1fa69fffff47bff44d134fd3f4a77b4]) (hintWords 1024 51 [0x6c538b52206c17c5f1b06c1b14d050142d010538b25343719c340cd4c2bc0f054ae2b8340cc2c03cad2b0aa2a8a82acab2a0ab2a0aa2a0a82a0a82a08b2a4a8,0x5f1b151540370dc3703cbb0b0670dc370dc370dc370dc370dc372e89a2689a53cb0264992c0b02c0b02c0340cc53054b82e0340ccb703c882d8b62d46c1b06c,0xc555155310c41c0317507055045114bf2fcbf03c102f8be0401054c340c5d2548451140f03c751d4751b06c1b06c544bc1d4751b06c0506c1b06c1606c17c6c,0x8f23c344d1320d15d571d9771590d0cb1144522d5c1dc771dc312dc770c43122cb72dd5b569570c42f149590b152329d0730521488d4d531148ca3295855d56,0x8b14c8414955094151148b14c841485954c5b16c5916459164250544516c5b1645933459334595783456dd876d58160cc114341144574434738345443453834,0x390e43903c0f0e47b0e53379965599e51f04603c0f11846119644c04658de27844678d6258446118390e4390e5601a8390e4390e55f0e4390e4670e46719c67,0xe51f1735c97137d700c5ef5bd6d36c7d5a15f19c675b8975b4d43507d2846711846118465b16b118467a9e9118465a9695a04611863118462348d0e43959c39,0x1f937d7d5a9612348d5f0971a4695ed7a1a5f937d6f2bcdf0c5691a469234675e0331f0331f0335dc331e0df1e0785d8ed3b07d3ac671f47d3a87d1f5751f574,0x310c58f6048d3f9790c48d638ed5e48e0c48d238fc3ec676358003c0f1f20c62cca1f00f03d8a53589820c561cca329866158460d8255152606005fd7e7ecc5,0x2034007c1f2111f58325c7d3b47d25d014047c5ac6a4006a3b46a25c6a1f46a0d0ff65d9633590809f87de10609785dd745214515c57654b72dd9464d9264590,0x19f6799d6498e8360a811fc8721b84a0e6358a6117c6719b7d9765d56e5b167591601e59a665c04fdb86d9406fd384d8cb32c7c32ccb32ccb2fd981f07c644ed,0x15d5550365607855871f48d2340f05502114451f0cd334cd1f0c43119481a146187d15c571144503cc454d0364e0584d851f45715c2503c1540845114330cc33,0x1041f0331c10541483284be411041c07005010410cb32c5e1785e1785e1785114451144511443f54c3d0f03d0f03d0f03c0f03c0f0bd2f43f0fcbe0f03d0f43c,0x771dc771496d41d072108452d441dc77210370dc370dc370dc370dc584188f23d06050cb32c5a15c5740953410330cc3365da02f85815c5732ccb0d02505010,0x881b0881b0881b0881b0da1b06c5b86c1b10a1b06c1b06c1b06c1b06c1b06c1b10968da2284da1d4753686c218861b06c17c882205f1b06c1b084211a121077,0x845cc844390e4390e434841cc73211a50dd0c0dc37234372e9730dc37210330d0330cd0b690841d4da1d4da1d4da1d4da2186c2186c2186c2186c3686c68486,0x112449a5160341600b02daa6a45817c5f1608602c0b218751d458160701f070210ba1c08442d0b42c330cc741d0330cd11444336a0332103369c840cda60cd70,0x44c842d9a6160582d9ac1605802c0b8ac0b1b40b02dab1600b68486160585d57416058])) n60_cfg n60_l7 n60_len7 rfl (by decide +kernel)
def n60_d8_2 := [[DT,EU,GK,HI,IF,IJ,JJ],[AJ,DT,EU,GK,HI,IE,IF],[DT,EU,GK,HC,HI,IF,JJ],[DT,GK,HC,HI,IF,JJ],[AG,DT,GK,HI,IF,JJ],[T,DT,EU,GK,HF,HI,JJ],[DT,EU,GK,HI,IE,IF,JH],[DT,EU,GK,HI,IF,JF],[G,DT,EU,GK,HI,IF],[DT,EU,EX,GK,HI,IF,JJ],[DT,EU,GK,HI,IF,JK],[DT,EU,GK,HI,IF,IK],[T,AA,DT,EU,GK,HI,JJ],[T,DT,EU,GK,HI,IE,IF],[DT,FA,GK,HI,IF,JJ],[DT,EL,GK,HI,IF,JJ],[D,DT,EU,GK,HI,IE],[DT,EU,GK,HI,IE,IF,IU],[L,DT,EU,GK,HI,IE,IF],[P,DT,GK,HI,IE,IF],[DT,EU,GK,HI,IE,IF,JG],[U,DT,EU,GK,HI,IE,IF],[D,DT,DU,EU,GK,HI,IF],[D,DS,DT,EU,GK,HI,IF],[D,DT,EU,EV,GK,HI,IF],[D,DT,EV,GK,HI,IF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l8_2 : LevelN true n60_T 8 n60_d8_2 :=
  levelStep_fast (nl := 128) (nx := n60_x7) (hintZip n60_h 2361 (hintWords 32 102 [0x1308267386739ce53d8641dce530c83309c33904e1904e109c213843309e611846120461204200802168661084219801354c81504939843394e723842708c61,0x3fd7fdff7fcb37b7ef2b67f7b7e5fb7ff6fdbf6cdad9fffffffffffffffb4a56be60f827ffa3effdfffffdff7bfe06bfef683fff83e0ffff20fd729ac3e44a61,0xe7208e238be738862384623846238462384623b0623b0e711c5f39c4711ce207c1f004207318e51c82508873884738462188e17fe7f9fe7fffff36b67f7ffff,0x1c338ce3f9fe338ce33a0f83fcef3b8f63fce73fcffffd1f7fd0eb59c718ce7ffce17bc2f7b1cc7302c70c4b3ac4738c4408c4708c4760c47608e23882208982,0x129b2529936496cac9959296a5a96a5a0f201e4237fdff60dc8f23c8f23ecf23a88a2288a2288a2288a2388e23be4fb89b26c8721c842108ff21fe459d6759d6,0x1a168434a040005014001210a680053ed6fc14a00200053f6a5294a6526a5294a5a9fc929925296fd2dfb5bf6a64d9353f4a5a9b813f6b7e96b53f4a7edffdb6,0xc03c00481f93e52002e04000004be0902527800000009f83f407d3d68280a75a908534fb680fd0140240f4d294a51b4f8020a0280081200fc000a6800fc14,0x4a110211083f90252049f294a40c03e00481f93e52065795e5795e5795e5795ffeb07d725fd6f5c9605fd6b5ad60fa01f47e5f97e40949f27c8127ca5297c1f,0x32b481290258e6258162449124491244c11c625a5623a4623a462224623b0623b0e2208e2388411244708c491304c38842388e7124004a4214b98c71c423a824,0x25b76ddb77b7e76f7bdeddb76c17020000037f06c1293f6e76c1f5afffb2d7db02ddfad67f9c07b1ec71ad671fcff19c6719ce739d6b5af2bcaf2bcaf2bcaf2b,0x210800007dadffc21f87ff0ca419483293641906520842108641906d60dac193641959a195821084360d8320c83f9582107d00fa11bbeffb06e4f93e4093f72,0x13f2a401f80a14a401f952d0b4214a420484014a400481ad07d29f84a508009ffc09ea401ea401781204802048020480204802dfb7e1f87e1687ff0fc2d0b421,0x1445114421084efd1df22ceb3aceb3be3f8fe3f8dc3b0c681fc7fefc7d1fdc3fb86318ffffa3fdfa1d6b387ff8fe31fc1f4a4010f529eb520fa409025294a52d,0x11f47d1f47f2bcaf2bcaf2bcaf2bcafffffd7f5fd7f5ffff5ffff42d6b5ac1f403c8feffbfec1b91e4791e47d9e47413e407c9f01364d90e4391445114451144,0x8bdd1f003e0fbc0000008bdd1ffffe0f83e0f83e0003ff0001f003ff07c1f07c1f07c00f83e0f8000f8008003e0f83e0f83ffffd17ba117ba3ffffffe47fff,0x3f7e7ffc4711c4711c40380ff1000001fe0380e0380e739ce23e0e001fe0000efffcffffc7fffcffffc073fcff01cfff80003e0f8000f8339cfc00f83fd00000,0x1080ffc8e801d476fd7800f43eefebfef0000005c0807c1d07c0ff83e0fffe007fffe83a0781e0000005ad6800108bdeff42000422f7bfd1fffff705f9fbdc1c,0x1097be97ba7ffed2f4efd210a69ffd3ffa7e89a213fa3e887d29fffe9ff8414fd001ba6e1fdee14d2e1ffe9f0fc21a5020bfe80a7ee908534bde9ffffefa51e1,0x11fa3e8fa51fffd3e54bfff794a9a3fff2d0bf2fff4a7d2f7a697bdfd4ffffffd29ff94bf7d009051e9fbe9da3fffa3fef7d0147fdf407ff407c14ffc09fd014,0x3eb5e7eb5e7eb5e7eb5e7eb5e7eb5e7ebfe7ebfe7ebfad7f5af3f5fd6bcfd7ffffeb5fc0b5ad6b5ad6b5afeb5afeb5ad6b5fd6b5bee94bfe9a5efff51f44d1e9,0x17fcafffffff95aff95aff95aff95aff95aff95aff9faff9fafeb5ffeb5fd6b5ad7f5ad6b5afeb5afeb5ad6b5fd6b580000000007ffff801f003e0f83e0f83f9,0x11fffd6b5e5795e5795e5795e72b5e72b5e72b5e72b5ffe847d685fd6858000f83e05ac0b5ad6b5a0004200047ffff83fff83e8fa3e8fa3f95fd6bfad7fcafeb,0x3fffa3e8fa3e8fe5795e5795e5795e5795ffff47d7f5fd7f5ffff5ad6befc1f7fc1ffffffffc0007fffeffff47fbf7ffff47dffffd00ffd0047fff47fff47fff,0x23ff423ff47ffffffe8]) (hintWords 1024 51 [0xb02c0b02c6c6bc8602c8602c6c5d80b45c0b02c0b1b06c02dae6b40b2180b02c861b0862186c02d1602c0b02c0b4580b4540b1b00b02c5f2180b2185f02c84,0x772b8ae1dc77148330cc862d8865dd1d218864709a46c9a2689a4711c2689a46d1b1c11a0400f0400f37dcf14837464370dc37234370b1cf0dc372100b02c0b,0x371dc770dc370ccb61b17847c6c1b0840cd1c4711e4791e388e24711c4791e388e2444150502f15c15050330cc2c1f07c1dc7c1dc140cc151dc33054141dc77,0x4e1384e1384e210842108441906419060cc330cc3305015418330cc330cccc330cc32ccb210841dc771dd220400f22c771dc771dd210400f0c4310dd200dc37,0x5f17c5f17c5f1b45f17c5f17c5817c5f17d2917c5f1384e17c6d1384e1604e13a2d6b5a96884e1384e1384e6644e139281384e1384e1384e1384e1384e1384e,0x6c2d86d21886218882d8b62d8b66bc86160864b52c66d2b4ac862205f17c8622088218be1605715cff3fccb32c3405010410741d22e6b9aa68d9a4a92a4a85f,0x3d0f43d0f43d0f43d0f43d0f43d0f43d0f43d0f43d0f43d0f4751d52f1b1ab1b06c6706c4b86c1b06c1b1421d4751d06c1b06c1b12b1b06d1b06c1b05f1b05f,0x84210330f0330f03c0f03c0f03c0f03c0f03c0f03c0f03c0f03c0f03c0f03c0f03c0f03c0f03c17c330cc3c0f03c21084210840f43d0f43d0f43d0f43d0f43d,0x3303c154085b16c591645b1645a1641516459055021647016c5916c591c0591645940859408591643316c590cc5b16433164590cc591144516c5903ccd21084,0x330cc330cc84210842110240d02409021c0701c07011445210330cc33])) n60_cfg n60_l7 n60_len7 rfl (by decide +kernel)
def n60_d8 : List (List Nat) := (n60_d8_0 ++ (n60_d8_1 ++ n60_d8_2))
theorem n60_l8 : LevelN true n60_T 8 n60_d8 := (LevelN_append n60_l8_0 (LevelN_append n60_l8_1 n60_l8_2))
def n60_x8 := toC16 n60_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len8 : 154 = n60_d8.length := by decide +kernel
def n60_d9 := [[CU,DT,EU,GK,HI,IF,JJ],[DT,EU,GA,GK,HI,IF,JJ],[BG,DT,EU,GK,HI,IF,JJ],[BX,DT,EU,GK,HI,IF,JJ],[DE,DT,EU,GK,HI,IF,JJ],[DT,EU,GK,GX,HI,IF,JJ],[AE,DT,EU,GK,HI,IF,JJ],[CD,DT,EU,GK,HI,IF,JJ],[DN,DT,EU,GK,HI,IF,JJ],[DT,EU,GK,HI,IF,IV,JJ],[K,DT,EU,GK,HI,IF,JJ],[CK,DT,EU,GK,HI,IF,JJ],[DR,DT,EU,GK,HI,IF,JJ],[DT,EU,GK,HI,IF,JJ,JL],[DT,EK,EU,GK,HI,IF,JJ],[DT,EU,GK,HD,HI,IF,JJ],[AF,DT,EU,GK,HI,IF,JJ],[BM,DT,EU,GK,HI,IF,JJ],[DT,ET,EU,GK,HI,IF,JJ],[DT,EU,GK,HI,IF,JB,JJ],[DT,GK,HI,IF,JB,JJ],[O,DT,EU,GK,HI,IF,JJ],[O,DT,GK,HI,IF,JJ],[BR,DT,EU,GK,HI,IF,JJ],[DT,EU,GB,GK,HI,IF,JJ],[DT,EU,GK,HI,ID,IF,JJ],[AJ,DT,EU,GK,HI,IF,JJ],[DT,EU,GD,GK,HI,IF,JJ],[DT,EU,GK,HI,IF,JH,JJ],[T,DT,EU,GK,HI,IF,JJ],[AL,DT,EU,GK,HI,IF,JJ],[DT,EU,GJ,GK,HI,IF,JJ],[DT,EU,GK,HI,IF,JJ,JM],[A,DT,EU,GK,HI,IF,JJ],[AP,DT,EU,GK,HI,IF,JJ],[DT,EU,GK,HI,IE,IF,JJ],[DT,EU,GK,HI,IE,IF],[DT,EU,GK,HI,IF,JJ,JN],[D,DT,EU,GK,HI,IF,JJ],[D,DT,EU,GK,HI,IF],[AD,DT,EU,GK,HI,IF,JJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l9 : LevelN true n60_T 9 n60_d9 :=
  levelStep_fast (nl := 154) (nx := n60_x8) (hintZip n60_h 4337 (hintWords 32 102 [0x17fffd6bdf760dfd6b3bce03ecf83fc8b20304f809b26c8721c8a2288a2288a2288a2289f27c98f93ebf93ebf93c0f93e0f93fbf93fbf9307f9307f93ff27fe4,0x10e03919c8d0300dc3c0feaf93eaf93eaf93eaf13eaf93eaf93eac13eaf9064c907f27c64f8c83f93e320fe4ffc8a2288a2288a2288a2289ff93e4f931f203eb,0x1c85ac681806e1e06322c83f93e320c8320c832288a2288a2288a2288a263e4f93e4fabe4fabe4f2be4fabe4fabe4fabe4fabe4c2be4ffc9ff901fce7e84672e,0x7d9f07f93240609f013fb26f04c1c87c11445114451144511445131f27c9f27f3f27f3f2781f27c1f27f7f27f7f260ff260ff27fe4ffc80fad7f4216b721c0,0xf638c8b20fe4f8c8320c8721c8b22c9f27c9f2589f3fc98ffc84213cbf93ebf93dff93fff93f6f93f6f93ff3e09f27c9f27fe407f39ffff9cefbb06ff9c9de7,0x3eaf03eafcbeafca59ce2409625294bff97d595030af815257d5857d5f5615f5494acab2a0280afaa5ffabeafcb1ffa94a53feb5fff65aff67dbf85acef3bcf6,0x962589f22c8b27c9f27ffffdbe4b13e421084fafe4fafe4f7fe4fffe4ffedfb7c98b7c9fc7c9f27fff27c9ff901fce7fffe732fc812fabfffe7eaffff9fabe0,0xea3a959565405015657fffffd5f3a94a57f3f57f3f5781f57c1f57edf57edf57fe7c2beafabeaffd5ffad7ffd96bfdbf6ffd6bb7edfb5ad6b7c8b27fe4ffc9f,0x9f07c9ef80040100401084213cbf93ebf93ff07c1f27c1f27c1f2601f27f1f27c9fffc9f27fe407f39ffed9cfec0b7f19c9de701ec7b1c6aca87f57c6a1a86a,0x1ff7fd5957d5f57d58503eaf815f57d5f57d4acab3ffabeaf83df02beafabeafa94a503cb5f9085ad08001085ad080011ffffff22c80f13c0220882208822c8b,0x421084ffbebf93fffafe4ffc1fffc9fffc9fffc98ffc9827c9f27c9ff93eaffff9fabfffe41fce7ffffc1fce7bfefd5f57fbd003bfce5f87fd5f57def001fd,0x33f57f3f57fe0fffeafffeafffeac7feafe3eafabfffabeaffd40fad7fffd6bef400efd6b7bc007f5ff7fc8b203e4f809d2748f23c8b22c9ef83e0f900401004,0x33f27b3f27f3f27f3f27f3f2633f27c9f27c9f27fe407b39f2119ca10002119ca100023fffffeaca81e5780afabeafabea56559f7c1f57c0afabeafabea5295f,0x15ffabeafafff5a96a5a96a5a96a5a94a523cb5f908fad7e423ff423eb5f908ffd1ffffff22c88f13c8220882208827d7f27febc9324c9324c932421084ffd7e,0x1445114451144c109f213e4f93e4f93ff5fc1f57d5e003eb5feffffd5f57fff5afff003f8ffd5f57fff5afff003fffffff57d5f57d5f52d40fabe057d5f57d5f,0xff1fc7f39e5239c63383ff07ff6ddb76ddb7f3fcf879c1f3ecf638c8320f04f8c9f19078260f826307fffe4fffe4f03e4f8304fef04fef04fe0ffc114451144,0x9fc13e4f93e4f91ff43fe8fbbeefbbeef8fe7f8fe7f8fe7c0fc7c0fe7c0fe791e4791e4771e47c7ce338ce3c1fe338ce33e3e7c1f07c60ffffd1f7fd0effddf,0x3ff3ffff383ff07ff6ddb7fb6edfdfcff3fce03ecf63b88e23b04fb89fc6f1bc10e43914451144511445114451084213eef93eef93cec13eef93f8de0f8260f8,0x1ff43fe8b3aceb3ace41f0779de771ec719c671e0ff19fe338f07c60f83e0ffffd1f7fd0eb59c7ffcf838fe33ffff3fd1f3e1ff3e1fe3e1df3e1df3ff07fe0ff,0x100ffd1bfefbb06d07f9de701f67c1fe4f9300c13d806c9b21c8727d1f27fff27f00fefe4fef04c1fe4c1f04fff045114451144511445114421084f93e4f93e4,0x3fffbbae03903b8fffc0fe3c0ffff8de300dc3c0fe3f83e3f83df1f87ffe01ec03e3fbbe3fbbe3f8fe3f8c17023e0f8fe3f8000001df0387f00fe0f8fe3f801e,0x3ffffbfeffffff7ffff7ffeffffffffdfffbdfffbffffffff7ffefffffffffeffffff7ffefffffffffff8ffffa3e3ffffff83e807fff463e043aeefffeef8fe3,0x3ff27fff27b00fff00c13fbc13fbc1307c1307c114451144511445114451304f93e4c13ffc23e4ffffff93f807f7827f7f260f8260ff27f04f93e4f93e4fffff,0x3fff0fe0f8fe0f8ffff7bfeffffeffffec7f1ec7f1ec7f1fffffef7ffeffffffe31fffbffffffffff1fc6318c7f1fc03e807d08dff7dd83683fcef380fb3e0ff,0x3ff39c633f81ff83fef210ebbbae03903b8de300dc3c0c60183d80787800dc370c63182e04000003be070fe01806307c1f1fc1f1ff00fbbe3fbbc3f8fe3c0fc3,0x318c3fff7fff6ddb76ddb723c8f23c8f8dfcfffe25effcffff8feffcffff8ffc6fff38ce338fe7f8ce338ce739cff3e0ff3e0fffffff7bffbb5b67948ff3ffff,0x25ffe31f97ff8c625ff631695a5695a58fca5695a5695b1f9625897ff897ffffe318fe31fc63189625fc6312b5a5694adfffffffffffc7e5f97f12b5a5694ad8,0x24791e47fe25897ce338ce3f9fe338ce339ce73ffffffdeffcad691e5239c633fe5f3fe5f3fa5f3fe5f3ff12ffcf83fcff3e0ff97cff97cffffffffe25ffe318,0x2c7b1fc8f9fe8f1fffffedf3fede3ffe719c671f8fe19c6719cff39fe7f1ffec1ffef9f0747fe843de8fdadf3e307f9ffffffe738c677ffefffed2b4ad2b4a47,0x240949f27fff2fcbe0f61f294a5f07c180625896000c03e00481f93e52002e0ffc1f97e5f0000004be0902527800003fc87f916fd916fbede420f83ffff3fb0f,0x6739ce705c1f0000005add3fc0738c67ffbfff9ffffffe7ffc1fb7cffb7cfff9f07f9fe7f9fe0f9fe0f9f12fff1fc4bffc7c1ff83ffffc1f97e5f97e5897e5f,0x108ef51db5bb6ffedd423bfffedfffedffffffb7edfb62dfb7f1fffedffffffb7fffb7fffb03ff07ff6edbb6f82dfefcf73fffff83e7b1ec719c671fcff19c67,0xfe19c6719ce739fe7f9fe7f9d1ffffc843de8fdadf3e307f9ffffffe738c67efd1df22ddb77ffffedfffedfb7edfb5ad6b7fbfef7fdf77bdfdadfedbffb23ff,0x3f7c7ff7fcbff96252ffd7f5fd7f5ad6b5e5795e5795e5795e5795bfe87f916ffede459f64611f3ff1879de7b1ec7fe11f7fcff7f8ffb7cffb78fff9c6719c7e,0x32bfe17e7fd7f7fd7fb7d7fb7d7ff9fe7fafe7fafebfafebfaf1f5feff5e17ebdfeb5feff961785fe5f5ae5f97e58fcb12c2ff8c4af2c4a5297fff5fd7fffd6b,0x3f6f23f6ffedfb62d8b7edf47edfffedfffedfffecffad7fbdbeb5fff67dbffc630bf9de779ec7b1c6b59c7f3fc6719c6739ce75fd6bfaf2bcaf2bcaf2bcaf2b,0x3f7fdfc847fe8fa3f7fdfe8fffffffffffa11f47d08f23ffffedf45bf647edfb7edfb5ad6b7ffffa3e8f2108b5bf6ffec8ffd08ffd1fb5bf6ffedf423fffa3c8,0x3fffffc8fffc8ff91ff23ff4791fbfefe423ff47d1fbfefe4791fbfefe423ff47d1fbe2fe47fffffffffffffff91e47fdf47fffffbe8fffffffd1f47d1f47fe8,0x1f003a0e81e0783ebfafebfad6b5af2bcaf2bcaf2bcaf2bcaffff7bfff7bfff7bfff7bfff7ffffffdfffffffffffffffffffffffffff7ffeffffeffffffffff,0x3e8fffebfffebfffebc7febffffffaffffa3ebfafebfafebfffebffc1f07d7ff23fdfafebff50b5f7a00770ffaf0bfbd0b5bde003faffbfe0fafebf83eb5801e,0x3ffffffffffffffffffffc8faffff23e8fafebfa11ffa3e8fafebfa11ffa3ffffffffafebffffe4790847d1f47d1ffafebfafcbcaf2bcaf2bcaf2bcaf2bffd7f,0x3e0e83e07800007ffe47fe0ff7e0ff7e0fbf00c3fe0f83e0f83e0f83e0f83e0ffffeffffeffffffffffffbffffffffffdfffbffffffffffffffffff7fff,0x1ff23e0f211dbf7a00750fbbde003faffbfe0f83c0f83fef801d0740f03c00b8100]) (hintWords 1024 51 [0x2510137100400c44014c40100524d935739cd4d133058161001810016059320d0330cc330dd31058160581805825058164c0160c4160c416058160601605816,0x31058400586209425060404fc400c4400c440100400581605c404f93d4f13b058160582505817058164e81614c160c416148160581705816059394e02515417,0x77100400dc771001a1001605816149461d0741cd45510160581605816058160586605816059430581614c160c416068160594205816059410d0330cc330dd40,0x16058161dc8b05866058160594d0581606c1614816059e60581652c3105816058162114a210771dc405248410040198661002c520401003110053058160dd47,0x155148525515354816258160584005866100841002c5444014c400c4400581610150100191005722d4f1d03115c311dc771dc93234315388d234770581623016,0x5257c37578401015d570370dc370dc40074400581605816058167d55b569592781605816058660581d058530583105852058165601605957558160581605852,0x16659416058165901605866198160581c05853058160c4160585205816058160596305816058405888410040198661016158033058160cc310bc4014c330b040,0x1605a095bd6e5b4370dc370dc37058400581605816058661008410016058531002f0c440100521002c100405b0401016b5a8401001c101695a0330cc3359ca5,0x84210842105509417094371f07c0dc370dc37100181001619816828330cd700cc332108b2105218816058660581805816058530583105852058160601609416,0x330d0330cc70149720c4200cc250941e0782c5c4310c421081331001610016058161f040100841f031100401008b100741d08b22c4010040210401d07421084,0x330d0330c5781dc771dd770c42209425091760bc230881610040058845d4771dc771dc250841f0942c5d03114c205cc210dcb10dc370dc771dc400584005852,0x14050701c014050100942505014054310bc310b0100404005840058525ed7a5e4372e4370dc37234374d0250842107c250b0311481e07c160dc40100370588b,0x18503c250940f03c34611830d18204181600310bc318661814e1b8682c5fd7e1480f03c0f03c155f57c851778360c5ea115cd7210016100162348d5013b4d531,0xf65d966557d0417c1f07c651938b22b8aa298a2271f07c8ba2d649916418f6398d8998c62d8a1ec7b1f1896218761965571ec539e1779527a1475102505415,0x100400f5f57c0c4316759c66c341c0700401004010040105f57c0c4314f1360501409425094100401003c310c42f0b014058401001603d9a1f00f03c0f66598,0x401dc160541568c8d234250540f0941414c2f0c4520b00f03c161004005810689a10c47c0c4318e8311f1a00c59f288a21f166575ed0c43177d535159e04010,0x3109c2709c2762da96a0a328c842116e59d5f568400584005852211a714831698311dc84210771dc2c694770a4280c59f62852690a0280841496d5644005877,0x73100730588b211b122c310c431631144508422d6f56c8b0c4840c42c6c02f09c260c4310c416100400588421084211af211ae211ad2102c6b1ab6a8280a5a6,0x336d8330b02c1dc770c42f14c770b02c0b02c0ac2b634770cc4005840058772124f0b02c0b0842102c0b02c14c2f0c42c0b21214a4e6cdb2460847b87310016,0x2f1002f058520cdbd0cdbc6d4330b02c0b02c0b1a06383315e550b02c0b1ba2102c0b02c0ac2c14c2c0c42c0a82c0b1b90b0160b040059b8210336dc840cc84,0x74100740588b0bc2f0bc2f0bc2f1dc771dc77491240c4310c4771dd2322c771dc8b0bc2f2102f0bc2d0bc2f0b82f1482c0be590bc2f0bdbe0c42f0bc2f0582f,0x7c0c48b1dc771dc20210211c02507c2507c1f07c701f0701dc771c04005840058842108421084080840b084210310c4212102508025079254947414c7410016,0x310bc230c4520c422094250902405831100400c4162107c2108b2108b210841f07c4997007c2c1f08422c310c484078840942107c2505840100160847c0b084,0x33214851f0330cc4005840058531d08b1d0521d0841d0330cc8b210310c4310c4331dc771dc7709024090240c4331dc7749c740cc330c4311dc770cc3308831,0x344f5380d1c021084040152107c1f0330cc2f14c311f07c0cc330b0522108b2105205014050140501405014658340502505010040250502505014050330cc33,0x4005815702579425f979bd6d9c57124b6c5af69da36843465d9560d820501470c3405014052150d20f0d17b0d1750d16858085709c17bd4f791e0555e952946,0xf210142108b0cc2f0c433210840cc2c0cc8409425054150540f03c84094161004005815210152101021084210310bc3122c2c210840542503c2503c0f10016,0x8422c84210842108405415055c97201571c8471865210847008422c842108b0cc3321084210840cc332108421084054150541505415054330cc330cc6519484,0x2f1f02c0502509410058401001622c5322c84148842108b21052055a266d986105322c8b14c5221084149695845322c8b14c5221084149414f9394c8147008b,0x842108404010041990d05715c140500f2107c0c431])) n60_cfg n60_l8 n60_len8 rfl (by decide +kernel)
def n60_x9 := toC16 n60_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len9 : 41 = n60_d9.length := by decide +kernel
def n60_d10 := [[DT,EU,GK,HI,IF,JJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l10 : LevelN true n60_T 10 n60_d10 :=
  levelStep_fast (nl := 41) (nx := n60_x9) (hintWords 512 56 [0xbcde29d76badd2f751a853eef4da652ee74aa4d204a25128968f46a2d128742b5502d167a0da67f3e3319a7b3c9dcea7338b04dabd5d9bd7e6b3499cca6330,0xac55ead55aa54ea57a]) n60_cfg n60_l9 n60_len9 rfl (by decide +kernel)
def n60_x10 := toC16 n60_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len10 : 1 = n60_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_L : LowN true n60_R n60_T 11 :=
  lowSearch n60_B n60_l10 (by decide +kernel)

def raw : Nat := 6150279823953112810
def wit : Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.not, [0]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [11, 10]⟩, ⟨.and, [12, 9]⟩, ⟨.or, [12, 0]⟩, ⟨.not, [13]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [16, 15]⟩, ⟨.and, [17, 14]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n60_T) (V := 13) (p0 := 6) (p1 := 14) (p2 := 62) (p3 := 63)
    (by decide +kernel) (by decide +kernel) n60_B n60_L h hlt
end PEqualNP.Outside.V_meta_127847__k13
theorem PEqualNP.Outside.V_meta_127847__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6150279823953112810 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6150279823953112810 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127847__k13.upper, PEqualNP.Outside.V_meta_127847__k13.lower⟩
