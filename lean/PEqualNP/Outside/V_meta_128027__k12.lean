import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128027__k12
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

def w0 : Nat := 0x444400004444

def w1 : Nat := 0x545400005454

def w2 : Nat := 0x550000005500

def w3 : Nat := 0x554400005544

def w4 : Nat := 0x555000005550

def w5 : Nat := 0xcc000000cc00

def w6 : Nat := 0xcc0c0000cc0c

def w7 : Nat := 0xcc880000cc88

def w8 : Nat := 0xccc00000ccc0

def w9 : Nat := 0xcccc0000cccc

def w10 : Nat := 0xcf000000cf00

def w11 : Nat := 0xcfc00000cfc0

def w12 : Nat := 0xeeaa0000eeaa

def w13 : Nat := 0xeeee0000eeee

def w14 : Nat := 0xfc0c0000fc0c

def w15 : Nat := 0xfcf00000fcf0

def w16 : Nat := 0xff000000ff00

def w17 : Nat := 0xff300000ff30

def w18 : Nat := 0xc444c000c444c

def w19 : Nat := 0x44004400440044

def w20 : Nat := 0x50445400504454

def w21 : Nat := 0xaa00ee00aa00ee

def w22 : Nat := 0xc044c400c044c4

def w23 : Nat := 0xcc008800cc0088

def w24 : Nat := 0xcc00cc00cc00cc

def w25 : Nat := 0xcc44cc00cc44cc

def w26 : Nat := 0xcc55cc00cc55cc

def w27 : Nat := 0xee00ee00ee00ee

def w28 : Nat := 0xee44ee00ee44ee

def w29 : Nat := 0xf000f000f000f0

def w30 : Nat := 0xf050f000f050f0

def w31 : Nat := 0xf055f000f055f0

def w32 : Nat := 0xf0c0f000f0c0f0

def w33 : Nat := 0xf0ccfc00f0ccfc

def w34 : Nat := 0xfc54fc00fc54fc

def w35 : Nat := 0x30c030c030c030c

def w36 : Nat := 0x404040404040404

def w37 : Nat := 0x444044404440444

def w38 : Nat := 0x4cc04cc04cc04cc

def w39 : Nat := 0xa0a0a0a0a0a0a0a

def w40 : Nat := 0xa0a0e0e0a0a0e0e

def w41 : Nat := 0xa0a0f0a0a0a0f0a

def w42 : Nat := 0xa0e0a0e0a0e0a0e

def w43 : Nat := 0xc0c000c0c0c000c

def w44 : Nat := 0xc0c08080c0c0808

def w45 : Nat := 0xc0c0c0c0c0c0c0c

def w46 : Nat := 0xc4c0c4c0c4c0c4c

def w47 : Nat := 0xccc0ccc0ccc0ccc

def w48 : Nat := 0xd0c0d0c0d0c0d0c

def w49 : Nat := 0xe0e0a0e0e0e0a0e

def w50 : Nat := 0xe0e0e0e0e0e0e0e

def w51 : Nat := 0xeee0eee0eee0eee

def w52 : Nat := 0xf000f000f000f00

def w53 : Nat := 0xf0c0f0c0f0c0f0c

def w54 : Nat := 0xfaa0faa0faa0faa

def w55 : Nat := 0x1010101010101010

def w56 : Nat := 0x1010501010105010

def w57 : Nat := 0x1010551010105510

def w58 : Nat := 0x1010ff101010ff10

def w59 : Nat := 0x10f010f010f010f0

def w60 : Nat := 0x10f050f010f050f0

def w61 : Nat := 0x1100110011001100

def w62 : Nat := 0x1100550011005500

def w63 : Nat := 0x2222222222222222

def w64 : Nat := 0x2222332222223322

def w65 : Nat := 0x2222aa222222aa22

def w66 : Nat := 0x2a2a2a2a2a2a2a2a

def w67 : Nat := 0x3000300030003000

def w68 : Nat := 0x3030303030303030

def w69 : Nat := 0x3030707030307070

def w70 : Nat := 0x3030f0303030f030

def w71 : Nat := 0x3030ff303030ff30

def w72 : Nat := 0x30c030c030c030c0

def w73 : Nat := 0x30f030f030f030f0

def w74 : Nat := 0x30f070f030f070f0

def w75 : Nat := 0x30f0fcf030f0fcf0

def w76 : Nat := 0x30f0fcfc30f0fcfc

def w77 : Nat := 0x30f0fff030f0fff0

def w78 : Nat := 0x30fc30fc30fc30fc

def w79 : Nat := 0x3232323232323232

def w80 : Nat := 0x3232ff323232ff32

def w81 : Nat := 0x32fa32fa32fa32fa

def w82 : Nat := 0x3300330033003300

def w83 : Nat := 0x3300770033007700

def w84 : Nat := 0x3300ff003300ff00

def w85 : Nat := 0x3322332233223322

def w86 : Nat := 0x3322ffaa3322ffaa

def w87 : Nat := 0x3330333033303330

def w88 : Nat := 0x3330777033307770

def w89 : Nat := 0x3330fff03330fff0

def w90 : Nat := 0x33aa33aa33aa33aa

def w91 : Nat := 0x33aaffaa33aaffaa

def w92 : Nat := 0x33cc33cc33cc33cc

def w93 : Nat := 0x33f033f033f033f0

def w94 : Nat := 0x33f077f033f077f0

def w95 : Nat := 0x33f0fff033f0fff0

def w96 : Nat := 0x3a3a3a3a3a3a3a3a

def w97 : Nat := 0x3c3c3c3c3c3c3c3c

def w98 : Nat := 0x3f003f003f003f00

def w99 : Nat := 0x3f0c3f0c3f0c3f0c

def w100 : Nat := 0x3f2a3f2a3f2a3f2a

def w101 : Nat := 0x4040404040404040

def w102 : Nat := 0x4044404440444044

def w103 : Nat := 0x40cc40cc40cc40cc

def w104 : Nat := 0x4400440044004400

def w105 : Nat := 0x4404440444044404

def w106 : Nat := 0x4440444044404440

def w107 : Nat := 0x4444004444440044

def w108 : Nat := 0x4444444444444444

def w109 : Nat := 0x4454445444544454

def w110 : Nat := 0x44cc44cc44cc44cc

def w111 : Nat := 0x44f444f444f444f4

def w112 : Nat := 0x4544454445444544

def w113 : Nat := 0x4c0c4c0c4c0c4c0c

def w114 : Nat := 0x4c4c4c4c4c4c4c4c

def w115 : Nat := 0x4f444f444f444f44

def w116 : Nat := 0x5000500050005000

def w117 : Nat := 0x5010501050105010

def w118 : Nat := 0x5050005050500050

def w119 : Nat := 0x5050101050501010

def w120 : Nat := 0x5050505050505050

def w121 : Nat := 0x50dc50dc50dc50dc

def w122 : Nat := 0x50f010f050f010f0

def w123 : Nat := 0x50f050f050f050f0

def w124 : Nat := 0x5444544454445444

def w125 : Nat := 0x5454005454540054

def w126 : Nat := 0x5454545454545454

def w127 : Nat := 0x5500000055000000

def w128 : Nat := 0x5500110055001100

def w129 : Nat := 0x5500550055005500

def w130 : Nat := 0x5544554455445544

def w131 : Nat := 0x5550111055501110

def w132 : Nat := 0x5550555055505550

def w133 : Nat := 0x5555000055550000

def w134 : Nat := 0x5555101055551010

def w135 : Nat := 0x5555105055551050

def w136 : Nat := 0x5c0c5c0c5c0c5c0c

def w137 : Nat := 0x5d0c5d0c5d0c5d0c

def w138 : Nat := 0x7350735073507350

def w139 : Nat := 0x7530753075307530

def w140 : Nat := 0x75f075f075f075f0

def w141 : Nat := 0x8888888888888888

def w142 : Nat := 0x8888cc888888cc88

def w143 : Nat := 0x888c888c888c888c

def w144 : Nat := 0x88c888c888c888c8

def w145 : Nat := 0x88cc88cc88cc88cc

def w146 : Nat := 0x8a8acf8a8a8acf8a

def w147 : Nat := 0x8c888c888c888c88

def w148 : Nat := 0x8c8c8c8c8c8c8c8c

def w149 : Nat := 0x8ccc8ccc8ccc8ccc

def w150 : Nat := 0xa0a0a0a0a0a0a0a0

def w151 : Nat := 0xa0a0e0e0a0a0e0e0

def w152 : Nat := 0xa0a0f0a0a0a0f0a0

def w153 : Nat := 0xa0e0a0e0a0e0a0e0

def w154 : Nat := 0xa0f0a0f0a0f0a0f0

def w155 : Nat := 0xa0f0ecfca0f0ecfc

def w156 : Nat := 0xa2a2a2a2a2a2a2a2

def w157 : Nat := 0xa8a8a8a8a8a8a8a8

def w158 : Nat := 0xa8a8fca8a8a8fca8

def w159 : Nat := 0xa8fca8fca8fca8fc

def w160 : Nat := 0xaa00aa00aa00aa00

def w161 : Nat := 0xaa00ee00aa00ee00

def w162 : Nat := 0xaa0aee0eaa0aee0e

def w163 : Nat := 0xaaa0eee0aaa0eee0

def w164 : Nat := 0xaaaaaaaaaaaaaaaa

def w165 : Nat := 0xaaaaeeaaaaaaeeaa

def w166 : Nat := 0xaaaaeeeeaaaaeeee

def w167 : Nat := 0xaaaaefaaaaaaefaa

def w168 : Nat := 0xaaaaffaaaaaaffaa

def w169 : Nat := 0xaaeeaaeeaaeeaaee

def w170 : Nat := 0xaaeeeeeeaaeeeeee

def w171 : Nat := 0xaafaaafaaafaaafa

def w172 : Nat := 0xaafaeefeaafaeefe

def w173 : Nat := 0xaeaeaaaeaeaeaaae

def w174 : Nat := 0xaeaeaeaeaeaeaeae

def w175 : Nat := 0xaeeeaeeeaeeeaeee

def w176 : Nat := 0xaf00af00af00af00

def w177 : Nat := 0xaf8caf8caf8caf8c

def w178 : Nat := 0xafaaafaaafaaafaa

def w179 : Nat := 0xb0b0b0b0b0b0b0b0

def w180 : Nat := 0xb0b0ffb0b0b0ffb0

def w181 : Nat := 0xb0f0b0f0b0f0b0f0

def w182 : Nat := 0xb4b4b4b4b4b4b4b4

def w183 : Nat := 0xbaaabaaabaaabaaa

def w184 : Nat := 0xbabababababababa

def w185 : Nat := 0xbabaffbababaffba

def w186 : Nat := 0xbafabafabafabafa

def w187 : Nat := 0xbb00bb00bb00bb00

def w188 : Nat := 0xbb44bb44bb44bb44

def w189 : Nat := 0xbbaabbaabbaabbaa

def w190 : Nat := 0xbbb0bbb0bbb0bbb0

def w191 : Nat := 0xbbbabbbabbbabbba

def w192 : Nat := 0xbfaabfaabfaabfaa

def w193 : Nat := 0xc000c000c000c000

def w194 : Nat := 0xc0c000c0c0c000c0

def w195 : Nat := 0xc0c08080c0c08080

def w196 : Nat := 0xc0c0c0c0c0c0c0c0

def w197 : Nat := 0xc0ccc0ccc0ccc0cc

def w198 : Nat := 0xc0f0c0f0c0f0c0f0

def w199 : Nat := 0xc500c500c500c500

def w200 : Nat := 0xc888c888c888c888

def w201 : Nat := 0xc8c8c8c8c8c8c8c8

def w202 : Nat := 0xc8fac8fac8fac8fa

def w203 : Nat := 0xcc000000cc000000

def w204 : Nat := 0xcc008800cc008800

def w205 : Nat := 0xcc00cc00cc00cc00

def w206 : Nat := 0xcc0c8808cc0c8808

def w207 : Nat := 0xcc0ccc0ccc0ccc0c

def w208 : Nat := 0xcc330000cc330000

def w209 : Nat := 0xcc88cc88cc88cc88

def w210 : Nat := 0xccc08880ccc08880

def w211 : Nat := 0xccc0ccc0ccc0ccc0

def w212 : Nat := 0xcccc0000cccc0000

def w213 : Nat := 0xcccc00c0cccc00c0

def w214 : Nat := 0xcccc00cccccc00cc

def w215 : Nat := 0xcccc8888cccc8888

def w216 : Nat := 0xcccc88cccccc88cc

def w217 : Nat := 0xcccccccccccccccc

def w218 : Nat := 0xcccf888acccf888a

def w219 : Nat := 0xccfc88a8ccfc88a8

def w220 : Nat := 0xccfc88f8ccfc88f8

def w221 : Nat := 0xccfcccfcccfcccfc

def w222 : Nat := 0xccff88aaccff88aa

def w223 : Nat := 0xcd00cd00cd00cd00

def w224 : Nat := 0xcf000000cf000000

def w225 : Nat := 0xcf008f00cf008f00

def w226 : Nat := 0xcf00cf00cf00cf00

def w227 : Nat := 0xcf0acf0acf0acf0a

def w228 : Nat := 0xcf0ccf0ccf0ccf0c

def w229 : Nat := 0xcf0f0000cf0f0000

def w230 : Nat := 0xcf0f8a0acf0f8a0a

def w231 : Nat := 0xcf8acf8acf8acf8a

def w232 : Nat := 0xcfc00000cfc00000

def w233 : Nat := 0xcfc0cfc0cfc0cfc0

def w234 : Nat := 0xcfcc8a88cfcc8a88

def w235 : Nat := 0xcfcccfcccfcccfcc

def w236 : Nat := 0xcfcf0000cfcf0000

def w237 : Nat := 0xcfcf8a8acfcf8a8a

def w238 : Nat := 0xcfff8aaacfff8aaa

def w239 : Nat := 0xd0c0d0c0d0c0d0c0

def w240 : Nat := 0xd0d0d0d0d0d0d0d0

def w241 : Nat := 0xd5c0d5c0d5c0d5c0

def w242 : Nat := 0xdc0cdc0cdc0cdc0c

def w243 : Nat := 0xdc50dc50dc50dc50

def w244 : Nat := 0xdcdc00dcdcdc00dc

def w245 : Nat := 0xdcdcdcdcdcdcdcdc

def w246 : Nat := 0xdd00dd00dd00dd00

def w247 : Nat := 0xddcc88ccddcc88cc

def w248 : Nat := 0xddccddccddccddcc

def w249 : Nat := 0xe0e0a0e0e0e0a0e0

def w250 : Nat := 0xe0e0e0e0e0e0e0e0

def w251 : Nat := 0xe0eee0eee0eee0ee

def w252 : Nat := 0xeaaaeaaaeaaaeaaa

def w253 : Nat := 0xeaeaaaeaeaeaaaea

def w254 : Nat := 0xeaeaeaeaeaeaeaea

def w255 : Nat := 0xeaeeeaeeeaeeeaee

def w256 : Nat := 0xeafaeafaeafaeafa

def w257 : Nat := 0xecececececececec

def w258 : Nat := 0xee00aa00ee00aa00

def w259 : Nat := 0xee00ee00ee00ee00

def w260 : Nat := 0xee0eee0eee0eee0e

def w261 : Nat := 0xeeaaaaaaeeaaaaaa

def w262 : Nat := 0xeeaaeeaaeeaaeeaa

def w263 : Nat := 0xeeaeeeaeeeaeeeae

def w264 : Nat := 0xeee0eee0eee0eee0

def w265 : Nat := 0xeeeaeeeaeeeaeeea

def w266 : Nat := 0xeeee00eeeeee00ee

def w267 : Nat := 0xeeeeaaaaeeeeaaaa

def w268 : Nat := 0xeeeeaaeaeeeeaaea

def w269 : Nat := 0xeeeeaaeeeeeeaaee

def w270 : Nat := 0xeeeeeeeeeeeeeeee

def w271 : Nat := 0xeeeeffeeeeeeffee

def w272 : Nat := 0xef00af00ef00af00

def w273 : Nat := 0xef00ef00ef00ef00

def w274 : Nat := 0xefaaaaaaefaaaaaa

def w275 : Nat := 0xefaaefaaefaaefaa

def w276 : Nat := 0xefafaaaaefafaaaa

def w277 : Nat := 0xefc0efc0efc0efc0

def w278 : Nat := 0xefe0efe0efe0efe0

def w279 : Nat := 0xefeaaaaaefeaaaaa

def w280 : Nat := 0xf000f000f000f000

def w281 : Nat := 0xf030f030f030f030

def w282 : Nat := 0xf0a0f0a0f0a0f0a0

def w283 : Nat := 0xf0c0f0c0f0c0f0c0

def w284 : Nat := 0xf0f0f0f0f0f0f0f0

def w285 : Nat := 0xf100f500f100f500

def w286 : Nat := 0xf2f2f2f2f2f2f2f2

def w287 : Nat := 0xf300f300f300f300

def w288 : Nat := 0xf300f700f300f700

def w289 : Nat := 0xf3a2f3a2f3a2f3a2

def w290 : Nat := 0xf3c0f3c0f3c0f3c0

def w291 : Nat := 0xf3f0f3f0f3f0f3f0

def w292 : Nat := 0xf444f444f444f444

def w293 : Nat := 0xf4f0f4f0f4f0f4f0

def w294 : Nat := 0xf4f4f4f4f4f4f4f4

def w295 : Nat := 0xf5f0f5f0f5f0f5f0

def w296 : Nat := 0xfa00fa00fa00fa00

def w297 : Nat := 0xfa32fa32fa32fa32

def w298 : Nat := 0xfaaafaaafaaafaaa

def w299 : Nat := 0xfabafabafabafaba

def w300 : Nat := 0xfac8fac8fac8fac8

def w301 : Nat := 0xfaeafaeafaeafaea

def w302 : Nat := 0xfaf0fef0faf0fef0

def w303 : Nat := 0xfafafafafafafafa

def w304 : Nat := 0xfafafefefafafefe

def w305 : Nat := 0xfafafffafafafffa

def w306 : Nat := 0xfafefafefafefafe

def w307 : Nat := 0xfbaafbaafbaafbaa

def w308 : Nat := 0xfc00fc00fc00fc00

def w309 : Nat := 0xfc0c0000fc0c0000

def w310 : Nat := 0xfc0cfc0cfc0cfc0c

def w311 : Nat := 0xfc30fc30fc30fc30

def w312 : Nat := 0xfca8fca8fca8fca8

def w313 : Nat := 0xfccca888fccca888

def w314 : Nat := 0xfcccfcccfcccfccc

def w315 : Nat := 0xfcf030f0fcf030f0

def w316 : Nat := 0xfcf0f8f0fcf0f8f0

def w317 : Nat := 0xfcf0fcf0fcf0fcf0

def w318 : Nat := 0xfcfc00fcfcfc00fc

def w319 : Nat := 0xfcfca8a8fcfca8a8

def w320 : Nat := 0xfcfcb8b8fcfcb8b8

def w321 : Nat := 0xfcfcf0fcfcfcf0fc

def w322 : Nat := 0xfcfcf8f8fcfcf8f8

def w323 : Nat := 0xfcfcfcfcfcfcfcfc

def w324 : Nat := 0xfeaafeaafeaafeaa

def w325 : Nat := 0xfef0faf0fef0faf0

def w326 : Nat := 0xfef0fef0fef0fef0

def w327 : Nat := 0xfefeaafefefeaafe

def w328 : Nat := 0xfefefafefefefafe

def w329 : Nat := 0xff000000ff000000

def w330 : Nat := 0xff001100ff001100

def w331 : Nat := 0xff003000ff003000

def w332 : Nat := 0xff003300ff003300

def w333 : Nat := 0xff00aa00ff00aa00

def w334 : Nat := 0xff00bb00ff00bb00

def w335 : Nat := 0xff00ff00ff00ff00

def w336 : Nat := 0xff0cff08ff0cff08

def w337 : Nat := 0xff0faa0aff0faa0a

def w338 : Nat := 0xff30ba30ff30ba30

def w339 : Nat := 0xff30ff30ff30ff30

def w340 : Nat := 0xff30ff70ff30ff70

def w341 : Nat := 0xff33aa22ff33aa22

def w342 : Nat := 0xff44ff44ff44ff44

def w343 : Nat := 0xff50ff50ff50ff50

def w344 : Nat := 0xffaa3322ffaa3322

def w345 : Nat := 0xffaa33aaffaa33aa

def w346 : Nat := 0xffaaaaaaffaaaaaa

def w347 : Nat := 0xffaabbaaffaabbaa

def w348 : Nat := 0xffaaffaaffaaffaa

def w349 : Nat := 0xffaaffeeffaaffee

def w350 : Nat := 0xffc0ffc0ffc0ffc0

def w351 : Nat := 0xffcc33ccffcc33cc

def w352 : Nat := 0xffccaa88ffccaa88

def w353 : Nat := 0xffcceeccffcceecc

def w354 : Nat := 0xffccff88ffccff88

def w355 : Nat := 0xffccffccffccffcc

def w356 : Nat := 0xfff03330fff03330

def w357 : Nat := 0xfff033f0fff033f0

def w358 : Nat := 0xfff0aaa0fff0aaa0

def w359 : Nat := 0xfff0f3f0fff0f3f0

def w360 : Nat := 0xfff0faf0fff0faf0

def w361 : Nat := 0xfff0fff0fff0fff0

def w362 : Nat := 0xfffabbbafffabbba

def w363 : Nat := 0xffff0000ffff0000

def w364 : Nat := 0xffff3030ffff3030

def w365 : Nat := 0xffff30f0ffff30f0

def w366 : Nat := 0xffff3300ffff3300

def w367 : Nat := 0xffff33ccffff33cc

def w368 : Nat := 0xffff88ccffff88cc

def w369 : Nat := 0xffffaaaaffffaaaa

def w370 : Nat := 0xffffaaeeffffaaee

def w371 : Nat := 0xffffaafaffffaafa

def w372 : Nat := 0xffffbabaffffbaba

def w373 : Nat := 0xffffbbaaffffbbaa

def w374 : Nat := 0xffffffff00000000

def n4_T : Nat := 0x2e2e2e2e2e2e2e2e
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := []
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by simp [n4_Z]
def n4_C : List (Nat × List (Nat × Nat × Nat)) := []
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t :=
  mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [2,4,8,32]
def n4_QM : List Nat := [1,16,64,0x80]
def n4_C16 := toC16 n4_t.cuts
def n4_K16 := toC16 (n4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 0 0 15 4 4 16 0x1111 0xffff n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_d2_0 : List (List Nat) := [[w164,w217,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l2_0 : LevelN true n4_T 2 n4_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n4_cfg (LevelN_nil true n4_T 1) rfl rfl (by decide +kernel)
def n4_d2 : List (List Nat) := n4_d2_0
theorem n4_l2 : LevelN true n4_T 2 n4_d2 := n4_l2_0
def n4_x2 := toC16 n4_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len2 : 1 = n4_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 3 :=
  lowSearch n4_B n4_l2 (by decide +kernel)

def n8_T : Nat := 0xb8b8b8b8b8b8b8b8
def n8_R : List Nat := [0,1,2]
def n8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := []
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by simp [n8_Z]
def n8_C : List (Nat × List (Nat × Nat × Nat)) := []
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[],[3,4,5,7],[0,1,2,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [8,16,32,0x80]
def n8_QM : List Nat := [1,2,4,64]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 0 0 15 4 4 16 0x1111 0xffff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_d2_0 : List (List Nat) := [[w164,w217,w284]]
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

def n9_T : Nat := 0x1818181818181818
def n9_R : List Nat := [0,1,2]
def n9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := []
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by simp [n9_Z]
def n9_C : List (Nat × List (Nat × Nat × Nat)) := []
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [8,16]
def n9_QM : List Nat := [1,2,4,32,64,0x80]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 0 0 63 2 6 64 65 0xfff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_d2_0 : List (List Nat) := [[w141,w270,w284],[w164,w217,w286],[w164,w179,w217],[w164,w257,w284],[w66,w217,w284],[w157,w217,w284],[w79,w164,w284],[w39,w120,w217]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l2_0 : LevelN true n9_T 2 n9_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n9_cfg (LevelN_nil true n9_T 1) rfl rfl (by decide +kernel)
def n9_d2 : List (List Nat) := n9_d2_0
theorem n9_l2 : LevelN true n9_T 2 n9_d2 := n9_l2_0
def n9_x2 := toC16 n9_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len2 : 8 = n9_d2.length := by decide +kernel
def n9_d3_0 : List (List Nat) := [[w141,w164,w217,w284],[w164,w217,w270,w284],[w63,w164,w217,w284],[w150,w164,w217,w284],[w164,w217,w284,w303],[w39,w164,w217,w284],[w68,w164,w217,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3_0 : LevelN true n9_T 3 n9_d3_0 :=
  levelStep_fast (nl := 8) (nx := n9_x2) (hintWords 16 16 [0xf76dc3a100]) n9_cfg n9_l2 n9_len2 rfl (by decide +kernel)
def n9_d3 : List (List Nat) := n9_d3_0
theorem n9_l3 : LevelN true n9_T 3 n9_d3 := n9_l3_0
def n9_x3 := toC16 n9_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len3 : 7 = n9_d3.length := by decide +kernel
def n9_d4_0 : List (List Nat) := [[w164,w217,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l4_0 : LevelN true n9_T 4 n9_d4_0 :=
  levelStep_fast (nl := 7) (nx := n9_x3) (hintWords 16 16 [0x6cbad5439210]) n9_cfg n9_l3 n9_len3 rfl (by decide +kernel)
def n9_d4 : List (List Nat) := n9_d4_0
theorem n9_l4 : LevelN true n9_T 4 n9_d4 := n9_l4_0
def n9_x4 := toC16 n9_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len4 : 1 = n9_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 5 :=
  lowSearch n9_B n9_l4 (by decide +kernel)

def n10_T : Nat := 0x18b818b818b818b8
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s0 : SliceProp true n10_R n10_T (0xff00,5,[0,1,2],false) :=
  mkSlice (w := 8) n10_B n9_B n9_L (by decide +kernel)
def n10_Z : List SliceD := [(0xff00,5,[0,1,2],false)]
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by
  simp only [n10_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n10_s0
def n10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[],[3,4,5,7,11,12],[0,1,2,6,8,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [8,16,32,0x80,0x800,0x1000]
def n10_QM : List Nat := [1,2,4,64,0x100,0x200,0x400,0x2000,0x4000,0x8000]
def n10_C16 := toC16 n10_t.cuts
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 13 13 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_d5_0 : List (List Nat) := [[w164,w217,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l5_0 : LevelN true n10_T 5 n10_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0xa900000087654321,0xcb]) n10_cfg (LevelN_nil true n10_T 4) rfl rfl (by decide +kernel)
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

def n14_T : Nat := 0xe2e2e2e2e2e2e2e2
def n14_R : List Nat := [0,1,2]
def n14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := []
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by simp [n14_Z]
def n14_C : List (Nat × List (Nat × Nat × Nat)) := []
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[],[1,5,6,7],[0,2,3,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [2,32,64,0x80]
def n14_QM : List Nat := [1,4,8,16]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 0 0 15 4 4 16 0x1111 0xffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_d2_0 : List (List Nat) := [[w164,w217,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l2_0 : LevelN true n14_T 2 n14_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n14_cfg (LevelN_nil true n14_T 1) rfl rfl (by decide +kernel)
def n14_d2 : List (List Nat) := n14_d2_0
theorem n14_l2 : LevelN true n14_T 2 n14_d2 := n14_l2_0
def n14_x2 := toC16 n14_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len2 : 1 = n14_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 3 :=
  lowSearch n14_B n14_l2 (by decide +kernel)

def n16_T : Nat := 0x23e223e223e223e2
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s0 : SliceProp true n16_R n16_T (0x5555,5,[1,2,3],false) :=
  mkSlice (w := 0) n16_B n9_B n9_L (by decide +kernel)
def n16_Z : List SliceD := [(0x5555,5,[1,2,3],false)]
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n16_s0
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[],[1,5,6,7,8,9,13],[0,2,3,4,10,11,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [2,32,64,0x80,0x100,0x200,0x2000]
def n16_QM : List Nat := [1,4,8,16,0x400,0x800,0x1000,0x4000,0x8000]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 13 13 511 7 9 512 0x40201008040201 0x7fffffffffffffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_d5_0 : List (List Nat) := [[w164,w217,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l5_0 : LevelN true n16_T 5 n16_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x2100000000000000,0xcba9876543]) n16_cfg (LevelN_nil true n16_T 4) rfl rfl (by decide +kernel)
def n16_d5 : List (List Nat) := n16_d5_0
theorem n16_l5 : LevelN true n16_T 5 n16_d5 := n16_l5_0
def n16_x5 := toC16 n16_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len5 : 1 = n16_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 6 :=
  lowSearch n16_B n16_l5 (by decide +kernel)

def n19_T : Nat := 0x5c5c5c5c5c5c5c5c
def n19_R : List Nat := [0,1,2]
def n19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := []
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by simp [n19_Z]
def n19_C : List (Nat × List (Nat × Nat × Nat)) := []
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[],[2,3,4,6],[0,1,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [4,8,16,64]
def n19_QM : List Nat := [1,2,32,0x80]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 0 0 15 4 4 16 0x1111 0xffff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_d2_0 : List (List Nat) := [[w164,w217,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l2_0 : LevelN true n19_T 2 n19_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n19_cfg (LevelN_nil true n19_T 1) rfl rfl (by decide +kernel)
def n19_d2 : List (List Nat) := n19_d2_0
theorem n19_l2 : LevelN true n19_T 2 n19_d2 := n19_l2_0
def n19_x2 := toC16 n19_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len2 : 1 = n19_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 3 :=
  lowSearch n19_B n19_l2 (by decide +kernel)

def n20_T : Nat := 0xc5c0c5c0c5c0c5c
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s0 : SliceProp true n20_R n20_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n20_B n4_B n4_L (by decide +kernel)
def n20_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n20_s0
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[],[2,3,4,6,10,11],[0,1,5,7,8,9,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [4,8,16,64,0x400,0x800]
def n20_QM : List Nat := [1,2,32,0x80,0x100,0x200,0x1000,0x2000,0x4000,0x8000]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_d3_0 : List (List Nat) := [[w164,w217,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l3_0 : LevelN true n20_T 3 n20_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n20_cfg (LevelN_nil true n20_T 2) rfl rfl (by decide +kernel)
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

def n27_T : Nat := 0x7272727272727272
def n27_R : List Nat := [0,1,2]
def n27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
def n27_Z : List SliceD := []
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by simp [n27_Z]
def n27_C : List (Nat × List (Nat × Nat × Nat)) := []
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[],[1,4,5,6],[0,2,3,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [2,16,32,64]
def n27_QM : List Nat := [1,4,8,0x80]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 0 0 15 4 4 16 0x1111 0xffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_d2_0 : List (List Nat) := [[w164,w217,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l2_0 : LevelN true n27_T 2 n27_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n27_cfg (LevelN_nil true n27_T 1) rfl rfl (by decide +kernel)
def n27_d2 : List (List Nat) := n27_d2_0
theorem n27_l2 : LevelN true n27_T 2 n27_d2 := n27_l2_0
def n27_x2 := toC16 n27_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len2 : 1 = n27_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 3 :=
  lowSearch n27_B n27_l2 (by decide +kernel)

def n28_T : Nat := 0x3272327232723272
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := []
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by simp [n28_Z]
def n28_C : List (Nat × List (Nat × Nat × Nat)) := []
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[1,4,5,6,9,12,13],[0,2,3,7,8,10,11,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [2,16,32,64,0x200,0x1000,0x2000]
def n28_QM : List Nat := [1,4,8,0x80,0x100,0x400,0x800,0x4000,0x8000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_d3_0 : List (List Nat) := [[w164,w217,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l3_0 : LevelN true n28_T 3 n28_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n28_cfg (LevelN_nil true n28_T 2) rfl rfl (by decide +kernel)
def n28_d3 : List (List Nat) := n28_d3_0
theorem n28_l3 : LevelN true n28_T 3 n28_d3 := n28_l3_0
def n28_x3 := toC16 n28_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len3 : 1 = n28_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 4 :=
  lowSearch n28_B n28_l3 (by decide +kernel)

def n30_T : Nat := 0x2626262626262626
def n30_R : List Nat := [0,1,2]
def n30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
def n30_Z : List SliceD := []
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by simp [n30_Z]
def n30_C : List (Nat × List (Nat × Nat × Nat)) := []
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[[]],[1,2,5],[0,3,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [2,4,32]
def n30_QM : List Nat := [1,8,16,64,0x80]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 0 0 31 3 5 32 0x421 0x7fff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_d1_0 : List (List Nat) := [[w148,w164],[w217,w254]]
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
def n30_d2_0 : List (List Nat) := [[w164,w217,w303],[w120,w164,w217],[w164,w196,w217],[w45,w164,w217]]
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
def n30_d3_0 : List (List Nat) := [[w164,w217,w284]]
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

def n31_T : Nat := 0x6e6e6e6e6e6e6e6e
def n31_R : List Nat := [0,1,2]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := []
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by simp [n31_Z]
def n31_C : List (Nat × List (Nat × Nat × Nat)) := []
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,4,8,32,64]
def n31_QM : List Nat := [1,16,0x80]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 0 0 7 5 3 8 0x1249 0x7fff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_d1_0 : List (List Nat) := [[w156,w217]]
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
def n31_d2_0 : List (List Nat) := [[w150,w164,w217],[w39,w164,w217]]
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
def n31_d3_0 : List (List Nat) := [[w164,w217,w284]]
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

def n32_T : Nat := 0x2e6e2e6e2e6e2e6e
def n32_R : List Nat := [0,1,2,3]
def n32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s0 : SliceProp true n32_R n32_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n32_B n30_B n30_L (by decide +kernel)
def n32_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n32_s0
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[],[1,2,3,5,6,9,10,11,13],[0,4,7,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [2,4,8,32,64,0x200,0x400,0x800,0x2000]
def n32_QM : List Nat := [1,16,0x80,0x100,0x1000,0x4000,0x8000]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_d4_0 : List (List Nat) := [[w164,w217,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l4_0 : LevelN true n32_T 4 n32_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4a3488]) n32_cfg (LevelN_nil true n32_T 3) rfl rfl (by decide +kernel)
def n32_d4 : List (List Nat) := n32_d4_0
theorem n32_l4 : LevelN true n32_T 4 n32_d4 := n32_l4_0
def n32_x4 := toC16 n32_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len4 : 1 = n32_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 5 :=
  lowSearch n32_B n32_l4 (by decide +kernel)

def n33_T : Nat := 0x9898989898989898
def n33_R : List Nat := [0,1,2]
def n33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
def n33_Z : List SliceD := []
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by simp [n33_Z]
def n33_C : List (Nat × List (Nat × Nat × Nat)) := []
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [8,16,0x80]
def n33_QM : List Nat := [1,2,4,32,64]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 0 0 31 3 5 32 0x421 0x7fff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_d1_0 : List (List Nat) := [[w79,w164]]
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
def n33_d2_0 : List (List Nat) := [[w164,w217,w303],[w68,w164,w217]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l2_0 : LevelN true n33_T 2 n33_d2_0 :=
  levelStep_fast (nl := 1) (nx := n33_x1) (hintWords 2 64 [0]) n33_cfg n33_l1 n33_len1 rfl (by decide +kernel)
def n33_d2 : List (List Nat) := n33_d2_0
theorem n33_l2 : LevelN true n33_T 2 n33_d2 := n33_l2_0
def n33_x2 := toC16 n33_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len2 : 2 = n33_d2.length := by decide +kernel
def n33_d3_0 : List (List Nat) := [[w164,w217,w284]]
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

def n34_T : Nat := 0xdc98dc98dc98dc98
def n34_R : List Nat := [0,1,2,3]
def n34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s0 : SliceProp true n34_R n34_T (0xf0f0,4,[0,1,3],true) :=
  mkSlice (w := 4) n34_B n30_B n30_L (by decide +kernel)
def n34_Z : List SliceD := [(0xf0f0,4,[0,1,3],true)]
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n34_s0
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[3,4,7,10,11,12,14,15],[0,1,2,5,6,8,9,13])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [8,16,0x80,0x400,0x800,0x1000,0x4000,0x8000]
def n34_QM : List Nat := [1,2,4,32,64,0x100,0x200,0x2000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 5 5 255 8 8 256 0x101010101010101 0xffffffffffffffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_d4_0 : List (List Nat) := [[w164,w217,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l4_0 : LevelN true n34_T 4 n34_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8c0440]) n34_cfg (LevelN_nil true n34_T 3) rfl rfl (by decide +kernel)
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

def n35_T : Nat := 0x67e267e267e267e2
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n35_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s1 : SliceProp true n35_R n35_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n35_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s2 : SliceProp true n35_R n35_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n35_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s3 : SliceProp true n35_R n35_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n35_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s4 : SliceProp true n35_R n35_T (0xff,3,[0,1,2],false) :=
  mkSlice (w := 0) n35_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s5 : SliceProp true n35_R n35_T (0xff00,4,[0,1,2],true) :=
  mkSlice (w := 8) n35_B n33_B n33_L (by decide +kernel)
def n35_Z : List SliceD := [(0x5555,3,[1,2,3],false),(0xcccc,3,[0,2,3],false),(0xf0f,3,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff,3,[0,1,2],false),(0xff00,4,[0,1,2],true)]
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
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[]),(5,[]),(2,[]),(4,[]),(3,[(0,0,2)]),(5,[(3,0,2)]),(3,[(0,1,2)]),(5,[(3,1,2)])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[[]],[1,5,6,7,8,9,10,13,14],[0,2,3,4,11,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [2,32,64,0x80,0x100,0x200,0x400,0x2000,0x4000]
def n35_QM : List Nat := [1,4,8,16,0x800,0x1000,0x8000]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 10 10 127 9 7 128 0x102040810204081 0x7fffffffffffffff n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_d3_0 : List (List Nat) := [[w141,w254,w284,w335],[w145,w270,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3_0 : LevelN true n35_T 3 n35_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n35_cfg (LevelN_nil true n35_T 2) rfl rfl (by decide +kernel)
def n35_d3 : List (List Nat) := n35_d3_0
theorem n35_l3 : LevelN true n35_T 3 n35_d3 := n35_l3_0
def n35_x3 := toC16 n35_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len3 : 2 = n35_d3.length := by decide +kernel
def n35_d4_0 : List (List Nat) := [[w108,w164,w217,w284,w335],[w141,w164,w196,w284,w335],[w68,w141,w164,w284,w335],[w160,w217,w270,w284,w335],[w129,w217,w270,w284,w335],[w164,w217,w240,w335],[w164,w217,w246,w284],[w63,w129,w217,w284,w335],[w63,w164,w196,w284,w335],[w114,w164,w217,w284,w335],[w148,w164,w217,w284,w335],[w164,w176,w217,w284]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l4_0 : LevelN true n35_T 4 n35_d4_0 :=
  levelStep_fast (nl := 2) (nx := n35_x3) (hintWords 16 16 [0x6446233ba2]) n35_cfg n35_l3 n35_len3 rfl (by decide +kernel)
def n35_d4_1 : List (List Nat) := [[w110,w164,w217,w284,w335],[w123,w164,w217,w335],[w145,w164,w217,w284,w335],[w164,w217,w254,w284,w335],[w164,w184,w217,w284,w335],[w164,w217,w226,w284],[w164,w217,w262,w284,w335],[w73,w164,w217,w335],[w164,w189,w217,w284,w335],[w164,w217,w284,w298,w335],[w47,w164,w217,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l4_1 : LevelN true n35_T 4 n35_d4_1 :=
  levelStep_fast (nl := 2) (nx := n35_x3) (hintWords 16 16 [0x48488122ab307463,89]) n35_cfg n35_l3 n35_len3 rfl (by decide +kernel)
def n35_d4 : List (List Nat) := (n35_d4_0 ++ n35_d4_1)
theorem n35_l4 : LevelN true n35_T 4 n35_d4 := (LevelN_append n35_l4_0 n35_l4_1)
def n35_x4 := toC16 n35_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len4 : 23 = n35_d4.length := by decide +kernel
def n35_d5_0 : List (List Nat) := [[w141,w164,w217,w284,w335],[w164,w217,w270,w284,w335],[w63,w164,w217,w284,w335],[w108,w164,w217,w284,w335],[w150,w164,w217,w284,w335],[w120,w164,w217,w284,w335],[w160,w164,w217,w284,w335],[w129,w164,w217,w284,w335],[w164,w196,w217,w284,w335],[w68,w164,w217,w284,w335],[w164,w205,w217,w284,w335],[w82,w164,w217,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l5_0 : LevelN true n35_T 5 n35_d5_0 :=
  levelStep_fast (nl := 23) (nx := n35_x4) (hintWords 32 12 [0x28c602084050000,0xa8200818b00020,0x8c6508844001cd,0x790021080008000,0x80008140318c00,0x20844000210ca20,0x80420802028c65,0x84228c6010260,0x18c841028109042,0x3884410840a9483,0x842002c008063,0x3180318c0d182e4,0x180821130109463,0xc8065194631822e,0x190411088292c80,0x74011022108a3,0xd942318c2110442,0x28380488421042c,0xe90a2108a418ca3,0x7c04202318c61,0x18c611848210463]) n35_cfg n35_l4 n35_len4 rfl (by decide +kernel)
def n35_d5_1 : List (List Nat) := [[w164,w217,w280,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l5_1 : LevelN true n35_T 5 n35_d5_1 :=
  levelStep_fast (nl := 23) (nx := n35_x4) (hintWords 64 10 [0x600441431007c0,0x83082082083084]) n35_cfg n35_l4 n35_len4 rfl (by decide +kernel)
def n35_d5 : List (List Nat) := (n35_d5_0 ++ n35_d5_1)
theorem n35_l5 : LevelN true n35_T 5 n35_d5 := (LevelN_append n35_l5_0 n35_l5_1)
def n35_x5 := toC16 n35_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len5 : 13 = n35_d5.length := by decide +kernel
def n35_d6_0 : List (List Nat) := [[w164,w217,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l6_0 : LevelN true n35_T 6 n35_d6_0 :=
  levelStep_fast (nl := 13) (nx := n35_x5) (hintWords 32 12 [0x88c707884e6b16a,0x10c56a8c7498852]) n35_cfg n35_l5 n35_len5 rfl (by decide +kernel)
def n35_d6 : List (List Nat) := n35_d6_0
theorem n35_l6 : LevelN true n35_T 6 n35_d6 := n35_l6_0
def n35_x6 := toC16 n35_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len6 : 1 = n35_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 7 :=
  lowSearch n35_B n35_l6 (by decide +kernel)

def n36_T : Nat := 0x23e267e223e267e2
def n36_R : List Nat := [0,1,2,3,4]
def n36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,0,8),(4,10,26)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s0 : SliceProp true n36_R n36_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n36_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s1 : SliceProp true n36_R n36_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n36_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s2 : SliceProp true n36_R n36_T (0xf0f0f0f,4,[0,1,3,4],false) :=
  mkSlice (w := 0) n36_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s3 : SliceProp true n36_R n36_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n36_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s4 : SliceProp true n36_R n36_T (0xff,3,[0,1,2],false) :=
  mkSlice (w := 0) n36_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s5 : SliceProp true n36_R n36_T (0xff00ff00,5,[0,1,2,4],true) :=
  mkSlice (w := 8) n36_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s6 : SliceProp true n36_R n36_T (0xffff,7,[0,1,2,3],false) :=
  mkSlice (w := 0) n36_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s7 : SliceProp true n36_R n36_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n36_B n16_B n16_L (by decide +kernel)
def n36_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff,3,[0,1,2],false),(0xff00ff00,5,[0,1,2,4],true),(0xffff,7,[0,1,2,3],false),(0xffff0000,6,[0,1,2,3],false)]
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n36_s0
  · exact n36_s1
  · exact n36_s2
  · exact n36_s3
  · exact n36_s4
  · exact n36_s5
  · exact n36_s6
  · exact n36_s7
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(6,[(0,0,1)]),(6,[(1,0,1)]),(6,[(2,0,1)]),(6,[(3,0,1)]),(6,[(0,0,2)]),(6,[(1,0,2)]),(6,[(2,0,2)]),(6,[(3,0,2)]),(6,[(0,0,3)]),(6,[(1,0,3)]),(6,[(2,0,3)]),(6,[(3,0,3)]),(6,[(0,1,2)]),(6,[(1,1,2)]),(6,[(2,1,2)]),(6,[(3,1,2)]),(6,[(0,1,3)]),(6,[(1,1,3)]),(6,[(2,1,3)]),(6,[(3,1,3)]),(6,[(0,2,3)]),(6,[(1,2,3)]),(6,[(2,2,3)]),(6,[(3,2,3)]),(0,[]),(6,[(1,0,1),(0,0,1)]),(6,[(2,1,3),(1,0,4)]),(7,[(1,0,1)]),(6,[(1,0,1),(3,0,1)]),(0,[(0,0,3)]),(6,[(3,0,1),(2,0,1)]),(6,[(3,0,1),(1,0,1)]),(1,[]),(0,[(0,0,2)]),(0,[(2,2,3),(2,0,4)]),(5,[]),(7,[(2,1,3),(1,0,4)]),(6,[(1,0,1),(0,0,3)]),(6,[(1,0,1),(3,0,3)]),(0,[(0,2,3)]),(6,[(3,0,3),(2,0,1)]),(0,[(2,0,2)]),(6,[(3,0,3),(1,0,1)]),(0,[(2,0,1)]),(1,[(1,0,3)]),(0,[(0,0,1)]),(0,[(0,0,3),(0,0,1)]),(6,[(0,1,3),(1,2,4)]),(6,[(0,1,3),(2,2,4)]),(0,[(0,2,3),(2,0,4)]),(6,[(2,1,3),(2,0,4)]),(7,[(2,0,1)]),(0,[(2,0,3)]),(6,[(0,0,1),(2,0,1)]),(6,[(1,0,1),(0,2,4)]),(6,[(1,0,1),(3,2,4)]),(3,[(0,1,3),(1,0,4)]),(4,[]),(6,[(1,0,1),(0,3,4)]),(6,[(1,0,1),(3,3,4)]),(6,[(0,0,3),(2,0,1)]),(6,[(0,0,3),(1,0,1)]),(3,[]),(7,[(0,1,2)]),(7,[(2,1,2)]),(7,[(0,1,3),(1,2,4)]),(7,[(0,1,3),(2,2,4)]),(7,[(0,1,3)]),(7,[(2,1,3)]),(6,[(0,0,3),(3,1,4)]),(6,[(2,0,3),(1,1,4)]),(5,[(2,1,3)]),(3,[(2,1,3)]),(6,[(0,1,2),(1,0,4)]),(6,[(0,1,2),(3,0,4)]),(6,[(0,0,2),(1,1,4)]),(6,[(0,0,2),(3,1,4)]),(6,[(1,0,1),(2,2,4)]),(2,[]),(6,[(3,1,2),(1,0,4)]),(6,[(3,0,2),(1,1,4)]),(0,[(3,0,1),(2,2,4)]),(7,[]),(0,[(3,0,1)]),(6,[(0,1,3),(1,0,4)]),(6,[(3,0,3),(0,1,4)]),(6,[(0,0,3),(1,1,4)]),(0,[(0,0,2),(2,1,4)]),(6,[(3,0,3),(3,1,4)]),(6,[(3,1,3),(1,0,4)]),(6,[(3,0,3),(1,1,4)]),(0,[(3,0,2)]),(7,[(0,2,3)]),(0,[(0,0,2),(1,1,4)]),(7,[(1,2,3)]),(7,[(2,2,3)]),(7,[(3,2,3)]),(0,[(2,2,3)]),(0,[(0,0,2),(3,3,4)]),(6,[(1,0,3),(2,1,4)]),(3,[(2,2,3)]),(6,[(1,0,2),(2,1,4)]),(7,[(0,1,2),(1,0,4)]),(0,[(0,0,1),(0,0,3)]),(6,[(3,0,2),(2,1,4)]),(6,[(3,0,1),(2,2,4)]),(6,[(3,0,1),(1,2,4)]),(7,[(3,0,1)]),(7,[(2,1,2),(1,0,4)]),(0,[(3,0,1),(0,0,3)]),(6,[(0,0,2),(0,1,4)]),(6,[(0,0,2),(2,1,4)]),(7,[(0,1,3),(1,0,4)]),(6,[(3,0,3),(2,1,4)]),(6,[(3,0,1),(2,3,4)]),(6,[(3,0,1),(1,3,4)]),(6,[(0,0,3),(0,1,4)]),(6,[(0,0,3),(2,1,4)]),(6,[(2,0,2),(2,1,4)]),(7,[(1,1,2)]),(6,[(0,0,1),(3,2,4)]),(0,[(1,0,1)]),(6,[(3,1,2),(1,3,4)]),(7,[(3,1,2),(1,3,4)]),(6,[(3,1,2),(2,3,4)]),(7,[(3,1,2),(2,3,4)]),(7,[(3,1,2)]),(6,[(2,0,3),(2,1,4)]),(7,[(1,1,3)]),(6,[(1,1,3),(0,2,4)]),(7,[(1,1,3),(0,2,4)]),(6,[(1,1,3),(3,2,4)]),(7,[(1,1,3),(3,2,4)]),(6,[(0,0,1),(3,3,4)]),(0,[(1,0,2)]),(7,[(3,1,3)]),(7,[(3,2,3),(1,0,4)]),(6,[(1,0,3),(0,1,4)]),(6,[(0,1,2),(3,0,2)]),(6,[(0,1,2),(1,0,2)]),(6,[(1,0,2),(2,1,2)]),(5,[(1,0,2)]),(0,[(1,0,2),(0,1,4)]),(6,[(1,0,2),(0,1,4)]),(6,[(0,0,1),(1,2,4)]),(0,[(1,1,2),(0,0,4)]),(6,[(1,0,2),(1,1,4)]),(6,[(2,0,1),(1,2,4)]),(6,[(2,0,1),(3,2,4)]),(3,[(0,1,2)]),(6,[(1,0,2),(3,1,4)]),(7,[(1,0,2)]),(0,[(3,0,1),(1,2,4)]),(3,[(2,1,2)]),(6,[(0,0,3),(1,2,4)]),(0,[(0,1,2)]),(6,[(1,0,2),(1,2,3)]),(6,[(1,0,2),(2,2,3)]),(6,[(2,2,3),(3,0,2)]),(0,[(2,1,2)]),(6,[(2,2,3),(1,0,2)]),(6,[(0,2,3),(1,0,4)]),(6,[(3,0,3),(0,2,4)]),(6,[(1,0,2),(0,3,4)]),(6,[(0,0,3),(3,2,4)]),(6,[(1,0,2),(2,3,4)]),(6,[(3,0,2),(2,1,2)]),(7,[(3,0,2)]),(6,[(1,1,2),(3,0,4)]),(6,[(2,0,1),(2,2,4)]),(6,[(2,1,2),(1,0,4)]),(6,[(0,0,1),(2,2,4)]),(6,[(3,0,3),(2,2,4)]),(6,[(3,0,2),(2,3,4)]),(5,[(3,0,2)]),(6,[(3,0,2),(1,2,3)]),(6,[(3,0,2),(1,3,4)]),(6,[(3,2,3),(1,0,4)]),(0,[(3,1,2)]),(6,[(0,0,2),(0,3,4)]),(6,[(0,0,3),(2,2,4)]),(0,[(1,0,2),(3,1,4)]),(6,[(3,0,2),(0,1,2)]),(6,[(2,1,2),(1,0,2)]),(6,[(2,1,2),(3,0,2)]),(6,[(1,2,3),(1,0,2)]),(0,[(1,1,2)]),(6,[(3,0,2),(2,2,3)]),(5,[(1,1,2),(3,0,4)]),(5,[(1,1,2)]),(7,[(1,0,3)]),(7,[(2,1,2),(2,3,4)]),(5,[(3,1,2)]),(6,[(0,1,3),(3,0,3)]),(6,[(0,1,3),(1,0,3)]),(6,[(1,0,3),(2,1,3)]),(6,[(1,0,3),(0,1,3)]),(5,[(0,1,3)]),(6,[(0,0,1),(1,3,4)]),(6,[(1,0,1),(1,3,4)]),(6,[(2,0,1),(1,3,4)]),(6,[(2,0,1),(3,3,4)]),(6,[(1,0,3),(3,1,4)]),(0,[(2,0,3),(2,2,4)]),(6,[(0,2,3),(3,0,3)]),(6,[(0,2,3),(1,0,3)]),(6,[(1,0,3),(2,2,3)]),(6,[(1,0,3),(0,2,4)]),(6,[(3,0,2),(3,3,4)]),(6,[(0,0,2),(1,3,4)]),(6,[(0,0,2),(3,3,4)]),(6,[(3,0,3),(2,1,3)]),(7,[(3,0,3)]),(6,[(1,1,3),(3,0,4)]),(6,[(2,0,1),(2,3,4)]),(6,[(0,0,1),(2,3,4)]),(0,[(2,0,2),(1,3,4)]),(6,[(3,0,3),(1,2,4)]),(0,[(1,1,2),(0,2,3)]),(6,[(3,0,3),(2,2,3)]),(6,[(2,2,3),(1,0,4)]),(6,[(0,0,2),(2,3,4)]),(6,[(3,0,3),(1,0,3)]),(6,[(1,0,3),(0,0,3)]),(5,[(3,0,3)]),(0,[(0,0,2),(0,3,4)]),(5,[(1,0,3)]),(3,[(1,0,3),(0,2,4)]),(6,[(3,0,3),(0,1,3)]),(6,[(2,1,3),(1,0,3)]),(6,[(2,1,3),(3,0,3)]),(6,[(2,0,2),(2,3,4)]),(6,[(3,0,3),(0,2,3)]),(6,[(2,2,3),(1,0,3)]),(6,[(2,2,3),(3,0,3)]),(6,[(0,1,2),(2,0,4)]),(3,[(1,0,3)]),(6,[(0,1,2),(0,0,1)]),(6,[(0,0,1),(3,1,2)]),(0,[(1,0,1),(0,3,4)]),(6,[(0,0,1),(0,1,2)]),(6,[(3,1,2),(0,0,1)]),(0,[(3,0,1),(2,3,4)]),(0,[(0,0,3),(3,0,1)]),(6,[(0,1,3),(2,0,4)]),(0,[(1,0,2),(0,3,4)]),(0,[(2,0,2),(2,3,4)]),(0,[(3,0,2),(2,3,4)]),(5,[(0,1,3),(1,0,4)]),(0,[(0,0,3),(2,2,4)]),(0,[(1,1,2),(3,0,4)]),(0,[(0,2,3),(1,1,2)]),(6,[(0,0,3),(3,2,3)]),(0,[(1,1,2),(0,3,4)]),(0,[(2,1,2),(2,3,4)]),(5,[(3,0,2),(1,0,3)]),(0,[(0,2,3),(3,1,2)]),(6,[(0,0,3),(1,2,3)]),(0,[(3,1,2),(0,2,3)]),(6,[(0,1,2),(1,1,2)]),(6,[(0,1,2),(3,1,2)]),(6,[(3,1,2),(0,1,2)]),(6,[(3,1,2),(2,1,2)]),(6,[(0,1,2),(0,3,4)]),(6,[(0,2,3),(2,1,4)]),(6,[(0,1,2),(2,3,4)]),(6,[(0,1,2),(3,2,3)]),(6,[(0,1,2),(1,3,4)]),(6,[(0,1,3),(3,2,4)]),(6,[(3,2,3),(2,1,4)]),(6,[(3,1,3),(0,2,4)]),(6,[(3,1,3),(2,2,4)]),(6,[(1,1,2),(2,1,2)]),(6,[(1,2,3),(0,1,4)]),(6,[(0,1,2),(3,3,4)]),(6,[(1,2,3),(2,1,4)]),(6,[(0,1,2),(0,2,3)]),(6,[(0,2,3),(2,1,2)]),(6,[(3,2,3),(0,1,2)]),(6,[(3,2,3),(2,1,2)]),(3,[(3,0,3)]),(6,[(2,2,3),(1,1,4)]),(6,[(2,2,3),(3,1,2)]),(6,[(1,1,2),(1,2,3)]),(6,[(1,1,2),(2,2,3)]),(6,[(2,2,3),(1,1,2)]),(6,[(1,1,2),(0,3,4)]),(6,[(0,2,3),(1,1,4)]),(6,[(3,1,3),(3,2,4)]),(6,[(2,1,2),(2,3,4)]),(6,[(3,1,3),(1,2,4)]),(6,[(2,1,2),(1,1,2)]),(6,[(2,1,2),(3,1,2)]),(6,[(2,2,3),(2,1,4)]),(6,[(0,2,3),(0,1,2)]),(6,[(2,1,2),(0,2,3)]),(6,[(2,1,2),(3,2,3)]),(6,[(3,1,2),(2,0,4)]),(6,[(3,1,2),(1,2,3)]),(6,[(3,2,3),(1,1,4)]),(0,[(3,0,1),(1,3,4)]),(6,[(2,0,2),(1,1,4)]),(6,[(1,2,3),(3,1,4)]),(6,[(1,2,3),(1,1,2)]),(6,[(1,2,3),(3,1,2)]),(6,[(3,1,2),(2,2,3)]),(6,[(0,1,3),(1,2,3)]),(6,[(0,1,3),(1,1,3)]),(6,[(0,1,3),(3,1,3)]),(6,[(3,1,3),(0,1,3)]),(6,[(3,1,3),(2,1,3)]),(6,[(0,1,3),(2,1,3)]),(6,[(2,1,3),(3,1,3)]),(6,[(1,1,3),(2,1,3)]),(6,[(1,1,3),(0,1,3)]),(6,[(1,2,3),(2,1,3)]),(6,[(1,2,3),(0,1,3)]),(6,[(0,1,3),(3,2,3)]),(6,[(3,2,3),(0,1,3)]),(6,[(3,2,3),(2,1,3)]),(6,[(3,1,2),(3,3,4)]),(6,[(2,1,3),(2,2,4)]),(6,[(2,1,3),(1,1,3)]),(6,[(2,1,3),(1,2,3)]),(6,[(2,1,3),(3,2,3)]),(6,[(3,1,3),(2,0,4)]),(0,[(3,0,2),(1,3,4)]),(6,[(2,1,3),(0,1,3)]),(6,[(0,2,3),(2,0,4)]),(6,[(1,0,2),(1,3,4)]),(6,[(1,2,3),(3,0,4)]),(3,[(0,1,3)]),(6,[(1,1,2),(1,3,4)]),(6,[(1,0,2),(3,3,4)]),(6,[(1,1,2),(3,3,4)]),(6,[(2,1,2),(1,3,4)]),(6,[(1,0,3),(3,2,4)]),(6,[(2,1,3),(1,2,4)]),(6,[(1,0,3),(0,2,3)]),(7,[(0,0,1)])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[[]],[1,5,6,7,8,9,10,13,14,17,21,22,23,24,25,29],[0,2,3,4,11,12,15,16,18,19,20,26,27,28,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [2,32,64,0x80,0x100,0x200,0x400,0x2000,0x4000,0x20000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x20000000]
def n36_QM : List Nat := [1,4,8,16,0x800,0x1000,0x8000,0x10000,0x40000,0x80000,0x100000,0x4000000,0x8000000,0x10000000,0x40000000,0x80000000]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 341 341 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_d3_0 : List (List Nat) := [[w247,w270,w284,w335],[w29,w79,w267,w335],[w29,w79,w84,w164],[w79,w269,w284,w335],[w73,w217,w261,w348],[w73,w91,w164,w217],[w73,w217,w276,w348],[w73,w217,w267,w348],[w73,w86,w164,w217],[w217,w239,w335,w346],[w73,w129,w166,w217],[w122,w129,w166,w217]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l3_0 : LevelN true n36_T 3 n36_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n36_cfg (LevelN_nil true n36_T 2) rfl rfl (by decide +kernel)
def n36_d3_1 : List (List Nat) := [[w164,w196,w215,w226],[w164,w196,w215,w225],[w178,w196,w215,w335],[w164,w215,w233,w335],[w164,w217,w233,w333],[w29,w217,w275,w369],[w73,w217,w275,w369],[w94,w164,w217,w284],[w215,w265,w284,w335],[w196,w217,w226,w274],[w217,w233,w267,w335],[w217,w233,w279,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l3_1 : LevelN true n36_T 3 n36_d3_1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n36_cfg (LevelN_nil true n36_T 2) rfl rfl (by decide +kernel)
def n36_d3_2 : List (List Nat) := [[w217,w267,w310,w335],[w84,w164,w217,w310],[w217,w269,w284,w287],[w10,w164,w217,w228],[w45,w217,w226,w274],[w217,w226,w269,w284],[w217,w269,w317,w335],[w73,w217,w261,w361],[w73,w95,w164,w217],[w73,w217,w269,w335],[w73,w164,w217,w351],[w5,w164,w217,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l3_2 : LevelN true n36_T 3 n36_d3_2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n36_cfg (LevelN_nil true n36_T 2) rfl rfl (by decide +kernel)
def n36_d3_3 : List (List Nat) := [[w73,w217,w267,w361],[w73,w89,w164,w217],[w73,w217,w268,w335],[w92,w217,w261,w284],[w53,w205,w217,w261],[w217,w269,w284,w285],[w217,w269,w272,w284],[w217,w269,w325,w335],[w60,w217,w269,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l3_3 : LevelN true n36_T 3 n36_d3_3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n36_cfg (LevelN_nil true n36_T 2) rfl rfl (by decide +kernel)
def n36_d3 : List (List Nat) := ((n36_d3_0 ++ n36_d3_1) ++ (n36_d3_2 ++ n36_d3_3))
theorem n36_l3 : LevelN true n36_T 3 n36_d3 := (LevelN_append (LevelN_append n36_l3_0 n36_l3_1) (LevelN_append n36_l3_2 n36_l3_3))
def n36_x3 := toC16 n36_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len3 : 45 = n36_d3.length := by decide +kernel
def n36_d4_0 : List (List Nat) := [[w2,w248,w270,w284,w335],[w127,w145,w270,w284,w335],[w145,w212,w270,w284,w335],[w129,w216,w270,w284,w335],[w129,w217,w269,w284,w335],[w73,w129,w217,w270,w363],[w59,w129,w217,w270,w363],[w129,w207,w270,w284,w363],[w129,w217,w266,w284,w335],[w45,w215,w270,w284,w335],[w217,w270,w317,w335,w369],[w73,w217,w270,w335,w369]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_0 : LevelN true n36_T 4 n36_d4_0 :=
  levelStep_fast (nl := 45) (nx := n36_x3) (hintWords 512 7 [0x62301788eab55]) n36_cfg n36_l3 n36_len3 rfl (by decide +kernel)
def n36_d4_1 : List (List Nat) := [[w204,w217,w270,w284,w335],[w217,w270,w284,w335,w341],[w24,w215,w270,w284,w335],[w83,w217,w270,w284,w335],[w217,w270,w326,w335,w369],[w59,w217,w270,w335,w369],[w217,w270,w284,w333,w361],[w217,w270,w284,w335,w358],[w207,w270,w284,w335,w369],[w217,w270,w284,w335,w337],[w217,w251,w284,w335,w369],[w52,w217,w270,w284,w333]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_1 : LevelN true n36_T 4 n36_d4_1 :=
  levelStep_fast (nl := 45) (nx := n36_x3) (hintWords 64 10 [0xeb98e3cf2]) n36_cfg n36_l3 n36_len3 rfl (by decide +kernel)
def n36_d4_2 : List (List Nat) := [[w25,w217,w270,w284,w335],[w28,w217,w270,w284,w335],[w217,w270,w284,w335,w347],[w9,w59,w164,w217,w335],[w164,w217,w278,w335,w363],[w58,w164,w217,w284,w335],[w13,w164,w217,w326,w335],[w13,w59,w164,w217,w335],[w27,w164,w217,w284,w330],[w164,w182,w217,w335,w363],[w164,w180,w217,w284,w335],[w0,w164,w217,w293,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_2 : LevelN true n36_T 4 n36_d4_2 :=
  levelStep_fast (nl := 45) (nx := n36_x3) (hintWords 64 10 [0x3a033]) n36_cfg n36_l3 n36_len3 rfl (by decide +kernel)
def n36_d4_3 : List (List Nat) := [[w0,w164,w181,w217,w335],[w164,w188,w217,w284,w363],[w104,w166,w217,w284,w335],[w9,w164,w181,w217,w335],[w169,w187,w217,w284,w363],[w19,w164,w217,w284,w334],[w166,w187,w217,w284,w335],[w108,w217,w269,w284,w335],[w107,w217,w269,w284,w335],[w107,w142,w164,w284,w335],[w164,w196,w199,w217,w363],[w164,w201,w214,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_3 : LevelN true n36_T 4 n36_d4_3 :=
  levelStep_fast (nl := 45) (nx := n36_x3) (hintWords 64 10 [37]) n36_cfg n36_l3 n36_len3 rfl (by decide +kernel)
def n36_d4_4 : List (List Nat) := [[w29,w79,w164,w212,w335],[w80,w164,w217,w284,w335],[w79,w164,w214,w284,w335],[w217,w269,w284,w303,w335],[w164,w211,w245,w335,w363],[w164,w217,w242,w335,w363],[w164,w217,w244,w284,w335],[w9,w149,w164,w284,w335],[w136,w164,w217,w335,w363],[w164,w217,w277,w335,w363],[w164,w176,w196,w217,w329],[w45,w164,w176,w217,w329]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_4 : LevelN true n36_T 4 n36_d4_4 :=
  levelStep_fast (nl := 45) (nx := n36_x3) (hintWords 512 7 [0x158ac0eaaf56]) n36_cfg n36_l3 n36_len3 rfl (by decide +kernel)
def n36_d4_5 : List (List Nat) := [[w169,w176,w217,w284,w363],[w120,w217,w284,w335,w347],[w120,w217,w269,w284,w335],[w73,w164,w203,w217,w348],[w5,w73,w164,w217,w348],[w73,w164,w217,w227,w363],[w73,w164,w217,w348,w365],[w73,w164,w217,w229,w348],[w73,w164,w212,w217,w348],[w9,w73,w164,w217,w348],[w164,w205,w217,w284,w345],[w164,w205,w217,w284,w344]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_5 : LevelN true n36_T 4 n36_d4_5 :=
  levelStep_fast (nl := 45) (nx := n36_x3) (hintWords 512 7 [0x15dae56eb559]) n36_cfg n36_l3 n36_len3 rfl (by decide +kernel)
def n36_d4_6 : List (List Nat) := [[w2,w164,w217,w239,w335],[w2,w48,w164,w217,w335],[w127,w164,w217,w239,w335],[w48,w127,w164,w217,w335],[w164,w217,w239,w329,w335],[w16,w164,w217,w239,w335],[w145,w166,w217,w284,w335],[w155,w164,w217,w284,w335],[w26,w129,w164,w217,w284],[w31,w129,w164,w217,w284],[w129,w164,w217,w310,w363],[w73,w140,w164,w217,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_6 : LevelN true n36_T 4 n36_d4_6 :=
  levelStep_fast (nl := 45) (nx := n36_x3) (hintWords 512 7 [0x7218ebd5e]) n36_cfg n36_l3 n36_len3 rfl (by decide +kernel)
def n36_d4_7 : List (List Nat) := [[w73,w129,w164,w217,w365],[w9,w73,w129,w164,w217],[w129,w166,w205,w217,w284],[w24,w128,w164,w217,w284],[w24,w129,w166,w217,w284],[w129,w161,w166,w217,w284],[w21,w129,w166,w217,w284],[w129,w166,w217,w280,w284],[w29,w129,w166,w217,w284],[w196,w215,w254,w284,w335],[w215,w217,w254,w284,w335],[w215,w254,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_7 : LevelN true n36_T 4 n36_d4_7 :=
  levelStep_fast (nl := 45) (nx := n36_x3) (hintWords 512 7 [0x681cb018ebf5f]) n36_cfg n36_l3 n36_len3 rfl (by decide +kernel)
def n36_d4_8 : List (List Nat) := [[w217,w254,w284,w333,w335],[w164,w196,w217,w226,w369],[w68,w164,w196,w215,w335],[w217,w252,w284,w335,w369],[w97,w164,w217,w335,w369],[w164,w196,w215,w322,w335],[w69,w164,w196,w215,w335],[w164,w196,w215,w280,w335],[w52,w164,w196,w215,w335],[w178,w196,w217,w335,w369],[w164,w217,w233,w335,w369],[w52,w164,w196,w217,w333]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_8 : LevelN true n36_T 4 n36_d4_8 :=
  levelStep_fast (nl := 45) (nx := n36_x3) (hintWords 512 7 [0x592c764b1d8ac361,0x2cb65]) n36_cfg n36_l3 n36_len3 rfl (by decide +kernel)
def n36_d4_9 : List (List Nat) := [[w164,w217,w310,w335,w369],[w34,w164,w217,w284,w335],[w174,w215,w217,w284,w335],[w174,w217,w284,w333,w335],[w45,w164,w217,w226,w369],[w164,w217,w238,w284,w335],[w164,w217,w237,w284,w339],[w68,w164,w215,w284,w339],[w164,w215,w217,w284,w339],[w164,w217,w226,w237,w284],[w68,w164,w215,w226,w284],[w217,w275,w284,w335,w369]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_9 : LevelN true n36_T 4 n36_d4_9 :=
  levelStep_fast (nl := 45) (nx := n36_x3) (hintWords 512 7 [0xb3002c27b]) n36_cfg n36_l3 n36_len3 rfl (by decide +kernel)
def n36_d4_10 : List (List Nat) := [[w164,w217,w226,w361,w369],[w29,w164,w217,w226,w369],[w217,w226,w275,w284,w369],[w164,w215,w217,w226,w284],[w73,w164,w217,w226,w369],[w68,w164,w284,w320,w335],[w68,w164,w215,w335,w361],[w29,w68,w164,w215,w335],[w68,w164,w217,w333,w361],[w164,w217,w284,w335,w338],[w217,w262,w317,w335,w369],[w73,w217,w262,w335,w369]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_10 : LevelN true n36_T 4 n36_d4_10 :=
  levelStep_fast (nl := 45) (nx := n36_x3) (hintWords 512 7 [0x592cf613e9f6cf66,0xc46165]) n36_cfg n36_l3 n36_len3 rfl (by decide +kernel)
def n36_d4_11 : List (List Nat) := [[w215,w217,w262,w284,w335],[w164,w215,w217,w317,w335],[w164,w217,w230,w284,w335],[w73,w164,w217,w361,w369],[w73,w164,w217,w230,w335],[w73,w164,w215,w217,w335],[w164,w204,w217,w284,w361],[w92,w164,w217,w284,w369],[w53,w164,w205,w217,w369],[w178,w205,w217,w284,w369],[w164,w215,w217,w283,w335],[w53,w164,w215,w217,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_11 : LevelN true n36_T 4 n36_d4_11 :=
  levelStep_fast (nl := 45) (nx := n36_x3) (hintWords 512 7 [0x21105681d0c46063,45]) n36_cfg n36_l3 n36_len3 rfl (by decide +kernel)
def n36_d4_12 : List (List Nat) := [[w169,w215,w217,w284,w335],[w52,w164,w217,w284,w341],[w24,w83,w164,w217,w284],[w24,w178,w217,w284,w369],[w164,w215,w217,w284,w336],[w164,w215,w217,w284,w288],[w164,w215,w217,w284,w340],[w164,w215,w217,w225,w284],[w164,w215,w217,w316,w335],[w74,w164,w215,w217,w335],[w29,w83,w164,w217,w284],[w164,w210,w217,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_12 : LevelN true n36_T 4 n36_d4_12 :=
  levelStep_fast (nl := 45) (nx := n36_x3) (hintWords 512 7 [0xe6c43a7c8e4721b,0x5a0743a]) n36_cfg n36_l3 n36_len3 rfl (by decide +kernel)
def n36_d4_13 : List (List Nat) := [[w88,w164,w217,w284,w335],[w164,w211,w215,w284,w335],[w87,w164,w215,w284,w335],[w164,w217,w220,w284,w335],[w164,w206,w217,w284,w335],[w178,w215,w217,w284,w335],[w164,w215,w235,w284,w335],[w164,w197,w215,w284,w335],[w164,w217,w284,w313,w335],[w175,w217,w284,w335,w369],[w217,w265,w284,w335,w369],[w164,w217,w218,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_13 : LevelN true n36_T 4 n36_d4_13 :=
  levelStep_fast (nl := 45) (nx := n36_x3) (hintWords 512 7 [0xb4d8c0169]) n36_cfg n36_l3 n36_len3 rfl (by decide +kernel)
def n36_d4_14 : List (List Nat) := [[w25,w164,w217,w284,w361],[w18,w164,w217,w284,w335],[w164,w217,w219,w284,w335],[w217,w263,w284,w335,w369],[w22,w164,w217,w284,w335],[w164,w217,w234,w284,w335],[w217,w255,w284,w335,w369],[w25,w52,w164,w217,w284],[w25,w170,w217,w284,w335],[w164,w196,w217,w226,w329],[w16,w164,w196,w217,w226],[w133,w164,w196,w217,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_14 : LevelN true n36_T 4 n36_d4_14 :=
  levelStep_fast (nl := 45) (nx := n36_x3) (hintWords 2 64 [0]) n36_cfg n36_l3 n36_len3 rfl (by decide +kernel)
def n36_d4_15 : List (List Nat) := [[w164,w217,w226,w233,w363],[w164,w196,w217,w224,w226],[w10,w164,w196,w217,w226],[w97,w133,w164,w217,w335],[w97,w164,w217,w329,w335],[w16,w97,w164,w217,w335],[w164,w205,w217,w233,w363],[w9,w164,w217,w233,w335],[w133,w164,w217,w233,w335],[w164,w212,w217,w233,w335],[w164,w217,w232,w233,w335],[w11,w164,w217,w233,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_15 : LevelN true n36_T 4 n36_d4_15 :=
  levelStep_fast (nl := 45) (nx := n36_x3) (hintWords 512 7 [0x5b2d76a]) n36_cfg n36_l3 n36_len3 rfl (by decide +kernel)
def n36_d4_16 : List (List Nat) := [[w196,w217,w269,w284,w335],[w126,w166,w217,w284,w335],[w125,w164,w217,w284,w335],[w126,w168,w217,w284,w335],[w9,w164,w217,w310,w335],[w133,w164,w217,w310,w335],[w164,w212,w217,w310,w335],[w164,w217,w309,w310,w335],[w14,w164,w217,w310,w335],[w158,w164,w217,w284,w335],[w217,w269,w284,w323,w335],[w164,w217,w284,w327,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_16 : LevelN true n36_T 4 n36_d4_16 :=
  levelStep_fast (nl := 45) (nx := n36_x3) (hintWords 512 7 [0x196dd6d]) n36_cfg n36_l3 n36_len3 rfl (by decide +kernel)
def n36_d4_17 : List (List Nat) := [[w169,w217,w284,w287,w363],[w164,w168,w217,w284,w287],[w164,w214,w217,w284,w287],[w45,w164,w217,w226,w329],[w16,w45,w164,w217,w226],[w164,w217,w226,w228,w363],[w45,w133,w164,w217,w226],[w45,w164,w217,w224,w226],[w10,w45,w164,w217,w226],[w45,w217,w269,w284,w335],[w134,w184,w217,w284,w335],[w166,w184,w217,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_17 : LevelN true n36_T 4 n36_d4_17 :=
  levelStep_fast (nl := 45) (nx := n36_x3) (hintWords 512 7 [0x5bdf370b8dc1836f]) n36_cfg n36_l3 n36_len3 rfl (by decide +kernel)
def n36_d4_18 : List (List Nat) := [[w164,w185,w217,w284,w335],[w164,w217,w284,w331,w339],[w134,w164,w217,w284,w339],[w164,w166,w217,w284,w339],[w164,w217,w226,w361,w364],[w71,w164,w217,w226,w284],[w134,w164,w217,w226,w284],[w29,w164,w217,w275,w363],[w169,w217,w226,w284,w363],[w9,w164,w217,w226,w361],[w9,w29,w164,w217,w226],[w164,w211,w217,w226,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_18 : LevelN true n36_T 4 n36_d4_18 :=
  levelStep_fast (nl := 45) (nx := n36_x3) (hintWords 512 7 [0x166]) n36_cfg n36_l3 n36_len3 rfl (by decide +kernel)
def n36_d4_19 : List (List Nat) := [[w164,w207,w217,w226,w363],[w164,w168,w217,w226,w284],[w164,w214,w217,w226,w284],[w73,w164,w217,w275,w363],[w164,w166,w217,w226,w284],[w9,w73,w164,w217,w226],[w164,w167,w217,w226,w284],[w164,w217,w233,w335,w364],[w164,w217,w233,w236,w335],[w57,w164,w217,w284,w335],[w146,w164,w217,w284,w335],[w68,w217,w269,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_19 : LevelN true n36_T 4 n36_d4_19 :=
  levelStep_fast (nl := 45) (nx := n36_x3) (hintWords 512 7 [0xb93e6cf72]) n36_cfg n36_l3 n36_len3 rfl (by decide +kernel)
def n36_d4_20 : List (List Nat) := [[w164,w165,w217,w317,w335],[w164,w214,w217,w317,w335],[w164,w217,w315,w317,w335],[w92,w164,w217,w317,w363],[w164,w166,w217,w317,w335],[w164,w168,w217,w317,w335],[w5,w73,w164,w217,w361],[w73,w164,w203,w217,w361],[w73,w75,w164,w217,w335],[w73,w164,w165,w217,w335],[w73,w164,w214,w217,w335],[w5,w73,w164,w217,w355]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_20 : LevelN true n36_T 4 n36_d4_20 :=
  levelStep_fast (nl := 45) (nx := n36_x3) (hintWords 512 7 [0xc6ec3a1d5d6e973,0x2f177]) n36_cfg n36_l3 n36_len3 rfl (by decide +kernel)
def n36_d4_21 : List (List Nat) := [[w164,w205,w217,w228,w363],[w73,w92,w164,w217,w363],[w9,w73,w164,w217,w361],[w73,w132,w164,w217,w363],[w73,w133,w164,w217,w361],[w73,w164,w212,w217,w361],[w73,w135,w164,w217,w335],[w73,w164,w213,w217,w335],[w73,w76,w164,w217,w335],[w73,w164,w166,w217,w335],[w73,w77,w164,w217,w335],[w73,w164,w168,w217,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_21 : LevelN true n36_T 4 n36_d4_21 :=
  levelStep_fast (nl := 45) (nx := n36_x3) (hintWords 512 7 [0xeabe31bddeaf378,58]) n36_cfg n36_l3 n36_len3 rfl (by decide +kernel)
def n36_d4_22 : List (List Nat) := [[w205,w217,w269,w284,w335],[w205,w214,w269,w284,w335],[w65,w205,w214,w284,w335],[w164,w205,w217,w284,w347],[w164,w205,w217,w284,w351],[w5,w92,w164,w217,w284],[w5,w53,w164,w205,w217],[w164,w205,w217,w284,w357],[w5,w93,w164,w217,w284],[w92,w164,w203,w217,w284],[w72,w92,w164,w217,w363],[w35,w92,w164,w217,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_22 : LevelN true n36_T 4 n36_d4_22 :=
  levelStep_fast (nl := 45) (nx := n36_x3) (hintWords 512 7 [0x5f2f0c6bb86eed73]) n36_cfg n36_l3 n36_len3 rfl (by decide +kernel)
def n36_d4_23 : List (List Nat) := [[w92,w164,w217,w284,w367],[w92,w164,w208,w217,w284],[w92,w133,w164,w217,w284],[w53,w133,w164,w205,w217],[w53,w164,w203,w205,w217],[w164,w205,w217,w284,w356],[w130,w166,w217,w284,w335],[w164,w166,w217,w283,w335],[w53,w164,w166,w217,w335],[w166,w169,w217,w284,w335],[w169,w217,w293,w335,w363],[w169,w181,w217,w335,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_23 : LevelN true n36_T 4 n36_d4_23 :=
  levelStep_fast (nl := 45) (nx := n36_x3) (hintWords 512 7 [0x917d]) n36_cfg n36_l3 n36_len3 rfl (by decide +kernel)
def n36_d4_24 : List (List Nat) := [[w169,w216,w217,w284,w335],[w169,w170,w217,w284,w335],[w24,w164,w217,w284,w347],[w166,w189,w217,w284,w335],[w82,w217,w269,w284,w335],[w82,w214,w269,w284,w335],[w65,w82,w214,w284,w335],[w164,w166,w217,w302,w335],[w122,w164,w166,w217,w335],[w132,w166,w217,w284,w335],[w163,w164,w217,w284,w335],[w131,w164,w217,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_24 : LevelN true n36_T 4 n36_d4_24 :=
  levelStep_fast (nl := 45) (nx := n36_x3) (hintWords 512 7 [0x580461b]) n36_cfg n36_l3 n36_len3 rfl (by decide +kernel)
def n36_d4_25 : List (List Nat) := [[w166,w171,w217,w284,w335],[w164,w172,w217,w284,w335],[w162,w164,w217,w284,w335],[w164,w217,w284,w335,w362],[w20,w164,w217,w284,w335],[w217,w269,w280,w284,w335],[w52,w217,w269,w284,w335],[w194,w217,w269,w284,w335],[w217,w269,w284,w321,w335],[w43,w217,w269,w284,w335],[w70,w217,w269,w284,w335],[w217,w249,w269,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_25 : LevelN true n36_T 4 n36_d4_25 :=
  levelStep_fast (nl := 45) (nx := n36_x3) (hintWords 256 8 [0xf91bf9f9]) n36_cfg n36_l3 n36_len3 rfl (by decide +kernel)
def n36_d4_26 : List (List Nat) := [[w217,w269,w284,w328,w335],[w49,w217,w269,w284,w335],[w56,w217,w269,w284,w335],[w217,w258,w269,w284,w335],[w62,w217,w269,w284,w335],[w214,w217,w253,w284,w335],[w173,w214,w217,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_26 : LevelN true n36_T 4 n36_d4_26 :=
  levelStep_fast (nl := 45) (nx := n36_x3) (hintWords 512 7 [0x602fef9bf3e6b01c,0x6c3781]) n36_cfg n36_l3 n36_len3 rfl (by decide +kernel)
def n36_d4 : List (List Nat) := ((((n36_d4_0 ++ (n36_d4_1 ++ n36_d4_2)) ++ (n36_d4_3 ++ (n36_d4_4 ++ n36_d4_5))) ++ ((n36_d4_6 ++ (n36_d4_7 ++ n36_d4_8)) ++ ((n36_d4_9 ++ n36_d4_10) ++ (n36_d4_11 ++ n36_d4_12)))) ++ (((n36_d4_13 ++ (n36_d4_14 ++ n36_d4_15)) ++ ((n36_d4_16 ++ n36_d4_17) ++ (n36_d4_18 ++ n36_d4_19))) ++ ((n36_d4_20 ++ (n36_d4_21 ++ n36_d4_22)) ++ ((n36_d4_23 ++ n36_d4_24) ++ (n36_d4_25 ++ n36_d4_26)))))
theorem n36_l4 : LevelN true n36_T 4 n36_d4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n36_l4_0 (LevelN_append n36_l4_1 n36_l4_2)) (LevelN_append n36_l4_3 (LevelN_append n36_l4_4 n36_l4_5))) (LevelN_append (LevelN_append n36_l4_6 (LevelN_append n36_l4_7 n36_l4_8)) (LevelN_append (LevelN_append n36_l4_9 n36_l4_10) (LevelN_append n36_l4_11 n36_l4_12)))) (LevelN_append (LevelN_append (LevelN_append n36_l4_13 (LevelN_append n36_l4_14 n36_l4_15)) (LevelN_append (LevelN_append n36_l4_16 n36_l4_17) (LevelN_append n36_l4_18 n36_l4_19))) (LevelN_append (LevelN_append n36_l4_20 (LevelN_append n36_l4_21 n36_l4_22)) (LevelN_append (LevelN_append n36_l4_23 n36_l4_24) (LevelN_append n36_l4_25 n36_l4_26)))))
def n36_x4 := toC16 n36_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len4 : 319 = n36_d4.length := by decide +kernel
def n36_d5_0 : List (List Nat) := [[w104,w217,w270,w284,w335,w363],[w187,w217,w270,w284,w335,w363],[w0,w108,w217,w270,w284,w335],[w16,w108,w217,w270,w284,w335],[w129,w248,w270,w284,w335,w363],[w129,w145,w270,w284,w335,w363],[w145,w217,w270,w284,w335,w363],[w169,w217,w270,w284,w335,w363],[w2,w129,w217,w270,w284,w335],[w129,w205,w217,w270,w284,w363],[w24,w129,w217,w270,w284,w363],[w9,w129,w217,w270,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_0 : LevelN true n36_T 5 n36_d5_0 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 512 7 [0x7008040f070381b,0x72ae1c1155aaa00,0x96aa28acd604a1b,0x36290e08ab42a]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_1 : List (List Nat) := [[w129,w217,w259,w270,w284,w363],[w27,w129,w217,w270,w284,w363],[w13,w129,w217,w270,w284,w335],[w129,w217,w270,w280,w284,w363],[w29,w129,w217,w270,w284,w363],[w16,w129,w217,w270,w284,w335],[w196,w217,w270,w284,w335,w369],[w45,w217,w270,w284,w335,w369],[w205,w217,w270,w284,w335,w369],[w24,w217,w270,w284,w335,w369],[w215,w217,w270,w284,w335],[w217,w250,w270,w284,w335,w369]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_1 : LevelN true n36_T 5 n36_d5_1 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 512 7 [0x6eba27ae094395b,0x57c540faf0b81a2c,0x588382208872c360,0xd46a340e8702763,0xb6bc2d0f0dac961,0x6f63]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_2 : List (List Nat) := [[w50,w217,w270,w284,w335,w369],[w217,w259,w270,w284,w335,w369],[w27,w217,w270,w284,w335,w369],[w217,w270,w280,w284,w335,w369],[w217,w270,w284,w335,w361,w369],[w29,w217,w270,w284,w335,w369],[w52,w217,w270,w284,w335,w369],[w217,w270,w284,w333,w335],[w164,w217,w270,w317,w335,w363],[w73,w164,w217,w270,w335,w363],[w164,w217,w270,w284,w332,w335],[w9,w164,w217,w250,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_2 : LevelN true n36_T 5 n36_d5_2 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 512 7 [0x70761c1359aca38,0x72d1670b0547826,0x5ac5a17b5072d22d,0xfadb61140f6d818,0xc2be270e5b2cf6e,0x11ade4318d82b442,0x1207447]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_3 : List (List Nat) := [[w9,w164,w217,w259,w284,w335],[w13,w164,w217,w250,w284,w335],[w52,w164,w217,w250,w335,w363],[w16,w164,w217,w250,w284,w335],[w13,w50,w164,w217,w284,w335],[w164,w217,w273,w284,w363],[w55,w164,w217,w335,w361,w363],[w16,w55,w164,w217,w284,w335],[w164,w217,w270,w326,w335,w363],[w59,w164,w217,w270,w335,w363],[w13,w164,w217,w259,w284,w335],[w59,w164,w217,w335,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_3 : LevelN true n36_T 5 n36_d5_3 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 512 7 [0x14ae370248e88c11,0x13c7421108844252,0x90a772b88e8743a,0xeacd5bb98eaca3a,0x13ee9731d0007774,0x160b0582c13c9e4f,0x1d0eae03a]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_4 : List (List Nat) := [[w164,w217,w259,w284,w361,w363],[w13,w27,w164,w217,w284,w335],[w164,w217,w270,w284,w330,w335],[w51,w164,w217,w284,w335,w363],[w132,w217,w270,w284,w335,w363],[w164,w217,w264,w284,w335,w363],[w171,w217,w270,w284,w335,w363],[w164,w207,w270,w284,w335,w363],[w164,w217,w260,w284,w335,w363],[w164,w217,w251,w284,w335,w363],[w164,w214,w217,w270,w284,w335],[w164,w217,w266,w270,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_4 : LevelN true n36_T 5 n36_d5_4 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 512 7 [0x2de25ba8ec044f,0xbc1c1fdd47402,0xb169ae0704853,0xec386311872d653]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_5 : List (List Nat) := [[w164,w217,w266,w284,w335],[w108,w217,w254,w284,w335,w363],[w101,w164,w217,w294,w335,w363],[w0,w101,w164,w217,w284,w335],[w9,w101,w164,w217,w284,w335],[w16,w101,w164,w217,w284,w335],[w0,w164,w217,w284,w294,w335],[w108,w174,w217,w284,w335,w363],[w36,w164,w179,w217,w335,w363],[w0,w36,w164,w217,w284,w335],[w0,w164,w179,w217,w284,w335],[w45,w164,w179,w217,w335,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_5 : LevelN true n36_T 5 n36_d5_5 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 512 7 [0x57446641186c381b,0x5d8ce00000002213,0x1b6ec6d001a8ce68,0xdc6b]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_6 : List (List Nat) := [[w9,w164,w179,w217,w284,w335],[w164,w179,w217,w335,w361,w363],[w16,w164,w179,w217,w284,w335],[w108,w217,w262,w284,w335,w363],[w108,w164,w217,w293,w335,w363],[w108,w164,w181,w217,w335,w363],[w104,w164,w217,w284,w342,w363],[w0,w104,w164,w217,w284,w335],[w164,w181,w217,w335,w363],[w9,w104,w164,w217,w284,w335],[w0,w164,w217,w284,w335,w342],[w108,w169,w217,w284,w335,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_6 : LevelN true n36_T 5 n36_d5_6 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 512 7 [0xe8e20029ddce00e,0x5ec0056bd5e47578,0x13cb058bcde0e23a,0xac3a1d5f0744f,0x6efa0039df0937b,37]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_7 : List (List Nat) := [[w19,w164,w187,w217,w284,w363],[w0,w19,w164,w217,w284,w335],[w0,w164,w187,w217,w284,w335],[w24,w164,w187,w217,w284,w363],[w9,w164,w187,w217,w284,w335],[w108,w166,w217,w284,w335],[w108,w164,w217,w284,w334,w335],[w108,w164,w217,w284,w339,w363],[w108,w164,w217,w226,w284,w363],[w108,w164,w217,w317,w335,w363],[w73,w108,w164,w217,w335,w363],[w108,w164,w217,w283,w335,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_7 : LevelN true n36_T 5 n36_d5_7 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 512 7 [0x5fc4b7e2b012f57d,0x84076095fefa74,0x706a20bfdec3435,0x1f4f87bbf0e80800,0x20d044318908607e]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_8 : List (List Nat) := [[w53,w108,w164,w217,w335,w363],[w108,w164,w217,w284,w332,w335],[w164,w217,w284,w292,w335,w363],[w37,w164,w217,w284,w335,w363],[w106,w164,w217,w284,w335,w363],[w164,w190,w217,w284,w335,w363],[w111,w164,w217,w284,w335,w363],[w105,w164,w217,w284,w335,w363],[w108,w164,w221,w284,w335,w363],[w108,w164,w207,w284,w335,w363],[w115,w164,w217,w284,w335,w363],[w102,w164,w217,w284,w335,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_8 : LevelN true n36_T 5 n36_d5_8 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 256 8 [0x5e530004008584,0x5300585300005353,0x530019]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_9 : List (List Nat) := [[w108,w178,w217,w284,w335,w363],[w107,w108,w164,w217,w284,w335],[w107,w164,w217,w284,w335],[w108,w164,w214,w217,w284,w335],[w96,w164,w196,w217,w335,w363],[w9,w164,w196,w217,w303,w335],[w164,w196,w217,w296,w335,w363],[w16,w164,w196,w217,w303,w335],[w164,w201,w205,w284,w335,w363],[w82,w164,w201,w284,w335,w363],[w9,w164,w201,w217,w284,w335],[w16,w164,w201,w217,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_9 : LevelN true n36_T 5 n36_d5_9 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 512 7 [0x6f0263c0159123f,0x158c8000022b041b,0x24120904923f0780,0x184]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_10 : List (List Nat) := [[w164,w217,w223,w284,w363],[w79,w164,w205,w284,w335,w363],[w29,w79,w164,w217,w335,w363],[w16,w79,w164,w217,w284,w335],[w73,w164,w217,w303,w335,w363],[w81,w164,w217,w284,w335,w363],[w164,w217,w283,w303,w335,w363],[w164,w217,w284,w300,w335,w363],[w169,w217,w284,w303,w335,w363],[w164,w217,w284,w297,w335,w363],[w164,w198,w217,w303,w335,w363],[w164,w202,w217,w284,w335,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_10 : LevelN true n36_T 5 n36_d5_10 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 512 7 [0x25842214b084a452,0x2592e3f120e8743a,0x2530e53c36147458,0xa65218a587424,0x13219198910496]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_11 : List (List Nat) := [[w164,w217,w284,w303,w332,w335],[w9,w29,w164,w217,w303,w335],[w9,w164,w217,w284,w296,w335],[w164,w207,w217,w303,w335,w363],[w38,w164,w217,w284,w335,w363],[w164,w214,w217,w284,w303,w335],[w164,w217,w245,w335,w361,w363],[w29,w164,w217,w245,w335,w363],[w16,w164,w217,w245,w284,w335],[w9,w148,w164,w217,w284,w335],[w16,w148,w164,w217,w284,w335],[w149,w164,w217,w284,w335,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_11 : LevelN true n36_T 5 n36_d5_11 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 512 7 [0x6270f84c40ccb09b,0x318aac594f145e]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_12 : List (List Nat) := [[w45,w116,w164,w217,w335,w363],[w9,w116,w164,w217,w284,w335],[w103,w164,w217,w284,w335,w363],[w164,w176,w196,w217,w335,w363],[w45,w164,w176,w217,w335,w363],[w24,w164,w176,w217,w284,w363],[w9,w164,w176,w217,w284,w335],[w9,w120,w164,w196,w217,w335],[w16,w120,w164,w196,w217,w335],[w9,w45,w120,w164,w217,w335],[w16,w45,w120,w164,w217,w335],[w164,w217,w243,w284,w335,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_12 : LevelN true n36_T 5 n36_d5_12 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 512 7 [0x2db1f8e19e30438d,0x8554b51d2bb2390,0x53000c15eaa]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_13 : List (List Nat) := [[w120,w164,w205,w217,w361,w363],[w164,w177,w217,w284,w335,w363],[w121,w164,w217,w284,w335,w363],[w120,w169,w217,w284,w335,w363],[w138,w164,w217,w284,w335,w363],[w120,w189,w217,w284,w335,w363],[w120,w164,w217,w284,w332,w335],[w9,w120,w164,w217,w335,w361],[w9,w29,w120,w164,w217,w335],[w120,w164,w211,w217,w335,w363],[w120,w164,w207,w217,w335,w363],[w120,w164,w214,w217,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_13 : LevelN true n36_T 5 n36_d5_13 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 512 7 [0x1207f911f8646684,0x327892f2d7243a]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_14 : List (List Nat) := [[w164,w193,w217,w284,w348,w363],[w100,w164,w217,w284,w335,w363],[w164,w196,w209,w284,w335,w363],[w85,w164,w196,w284,w335,w363],[w164,w196,w217,w280,w348,w363],[w126,w217,w284,w335,w348,w363],[w164,w217,w284,w308,w348,w363],[w164,w217,w284,w312,w335,w363],[w164,w217,w284,w287,w348,w363],[w164,w217,w284,w289,w335,w363],[w45,w164,w217,w280,w348,w363],[w45,w164,w217,w282,w335,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_14 : LevelN true n36_T 5 n36_d5_14 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 256 8 [0xc05300bd3f921958,0xbe]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_15 : List (List Nat) := [[w164,w217,w226,w284,w348,w363],[w164,w217,w231,w284,w335,w363],[w68,w164,w209,w284,w335,w363],[w164,w205,w217,w317,w348,w363],[w73,w164,w205,w217,w348,w363],[w73,w164,w217,w284,w348,w363],[w73,w164,w217,w348,w363],[w90,w164,w205,w217,w284,w363],[w5,w164,w205,w217,w284,w348],[w9,w164,w205,w217,w284,w348],[w7,w164,w209,w217,w284,w335],[w9,w164,w209,w217,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_15 : LevelN true n36_T 5 n36_d5_15 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 512 7 [0x304a6003e9f8fa58,0x2592c52cae50b024,0x160b0c12c6632f96,0x65736c660b073599,0x8a63003359c]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_16 : List (List Nat) := [[w164,w217,w284,w335,w344],[w9,w164,w217,w280,w284,w348],[w9,w164,w217,w282,w284,w335],[w47,w164,w217,w284,w348,w363],[w54,w164,w217,w280,w284,w363],[w46,w164,w217,w284,w335,w363],[w2,w164,w217,w248,w284,w335],[w129,w164,w217,w239,w335,w363],[w48,w129,w164,w217,w335,w363],[w164,w217,w239,w335,w363],[w16,w164,w217,w248,w284,w335],[w2,w145,w164,w217,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_16 : LevelN true n36_T 5 n36_d5_16 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 512 7 [0x919c2c96890cc,0x6745355390442800,0x23f3da0cee7cc59e,0x4dafa2d0884428f,0x52252db5ccba2]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_17 : List (List Nat) := [[w145,w169,w217,w284,w335,w363],[w145,w164,w217,w284,w335,w368],[w9,w145,w164,w217,w284,w335],[w16,w145,w164,w217,w284,w335],[w2,w164,w217,w284,w295,w335],[w2,w154,w164,w217,w284,w335],[w113,w164,w217,w284,w335,w363],[w154,w164,w217,w323,w335,w363],[w9,w154,w164,w217,w284,w335],[w16,w154,w164,w217,w284,w335],[w129,w168,w217,w284,w335],[w129,w164,w216,w217,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_17 : LevelN true n36_T 5 n36_d5_17 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 512 7 [0x15800006c8943625,0x36d5a1b6c04837a3,0x6931a5300161b462,0x380c40a6fb782c53,0x1c23a708e8c4df,0xe9c558ac8e8740c]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_18 : List (List Nat) := [[w2,w24,w129,w164,w217,w284],[w2,w29,w129,w164,w217,w284],[w164,w217,w241,w284,w335,w363],[w129,w217,w254,w284,w335,w363],[w129,w164,w196,w217,w280,w363],[w159,w164,w217,w284,w335,w363],[w29,w129,w164,w217,w323,w363],[w137,w164,w217,w284,w335,w363],[w129,w174,w217,w284,w335,w363],[w45,w129,w164,w217,w280,w363],[w139,w164,w217,w284,w335,w363],[w29,w68,w129,w164,w217,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_18 : LevelN true n36_T 5 n36_d5_18 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 512 7 [0x23c74e1d3189c3a5,0xa6671214c0019,0x69cda3f298016da7,0x3a2c14c007b]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_19 : List (List Nat) := [[w73,w129,w164,w217,w284,w363],[w73,w129,w164,w217,w363],[w9,w129,w164,w205,w217,w284],[w129,w164,w217,w281,w284,w363],[w9,w24,w129,w164,w217,w284],[w128,w164,w217,w284,w335],[w129,w166,w217,w284,w335],[w9,w129,w164,w217,w280,w284],[w9,w29,w129,w164,w217,w284],[w47,w129,w164,w217,w284,w363],[w129,w164,w207,w217,w284,w363],[w129,w164,w214,w217,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_19 : LevelN true n36_T 5 n36_d5_19 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 512 7 [0x161823ad48eb5096,0xe8b0582c568743a,0x6b133aa6beac75aa,0xe800002d0e86bad,0x68ef65329eb0743b,0x6c35babd7eb84c35,0x162b819d8ba361b1,0x1d5641800]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_20 : List (List Nat) := [[w196,w217,w254,w284,w335,w369],[w217,w254,w284,w335,w369],[w68,w164,w196,w217,w335,w369],[w164,w193,w217,w284,w335,w369],[w98,w164,w217,w284,w335,w369],[w164,w196,w217,w323,w335,w369],[w164,w196,w215,w217,w284,w335],[w164,w196,w215,w284,w335],[w164,w196,w217,w280,w335,w369],[w52,w164,w196,w217,w335,w369],[w164,w196,w217,w284,w333,w335],[w164,w215,w217,w284,w323,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_20 : LevelN true n36_T 5 n36_d5_20 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 512 7 [0x6d0cfb30180b64ec,0xcfb500000ce67,0x6e474310cee36fb6,0x6c85fb7340343db3,0x1a0d068770bc5fb4,0x6f377ba77edca653,0x7037bbfdf6f105bd,0xb41dc01d38c51b5,0x1de7f]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_21 : List (List Nat) := [[w29,w164,w217,w323,w335,w369],[w164,w217,w284,w308,w335,w369],[w164,w217,w284,w319,w335],[w164,w217,w284,w323,w333,w335],[w174,w217,w284,w335,w369],[w164,w217,w284,w287,w335,w369],[w45,w68,w164,w217,w335,w369],[w45,w164,w215,w217,w284,w335],[w45,w164,w217,w280,w335,w369],[w45,w164,w217,w284,w333,w335],[w67,w164,w217,w284,w335,w369],[w68,w164,w217,w284,w339,w369]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_21 : LevelN true n36_T 5 n36_d5_21 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 512 7 [0x1e02d298e861c1,0xe8740400bb5da00,0x30170874e4,0x71772c036f10dbc3,0x713835e07bc43dc3,0x1f0fbc6299f5c828,0x391c7]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_22 : List (List Nat) := [[w164,w217,w284,w339,w369],[w68,w164,w217,w226,w284,w369],[w164,w217,w226,w284,w335,w369],[w164,w217,w226,w284,w369],[w68,w164,w217,w237,w284,w335],[w164,w217,w237,w284,w335],[w68,w164,w215,w217,w284,w335],[w68,w164,w215,w284,w335],[w68,w164,w217,w335,w361,w369],[w29,w68,w164,w217,w335,w369],[w68,w164,w217,w284,w333,w335],[w205,w217,w262,w284,w335,w369]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_22 : LevelN true n36_T 5 n36_d5_22 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 512 7 [0x38cf9c93d9ed322d,0x73397ca3f6d8f67c,0xeb9dcd298e86219,0x1f4fa52e79485a7e,0xeba3cd3f7438bb6,0x3cc5af2e571ca07e,0x1e0743a020040000,0x3d1e9b737043a1c9,0x3cb97c878edcf1d2,0x757a7bfe6f53a66e,0xe9c63aeb7539c31,0x44e23aec75debd5]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_23 : List (List Nat) := [[w217,w262,w284,w335,w369],[w164,w205,w217,w317,w335,w369],[w164,w217,w317,w335,w369],[w73,w164,w205,w217,w335,w369],[w73,w164,w217,w284,w335,w369],[w73,w164,w217,w335,w369],[w82,w164,w205,w217,w284,w369],[w164,w204,w217,w284,w335],[w164,w205,w217,w284,w355,w369],[w164,w205,w215,w217,w284,w335],[w164,w205,w217,w284,w361,w369],[w52,w164,w205,w217,w284,w369]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_23 : LevelN true n36_T 5 n36_d5_23 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 512 7 [0x5538f640602,0xc4bdd7388e80071,0x76860302f57c843a,0x76060421d109da42,0x773b6533e90c7458,0x160b160ee90fa3dc,0x10c7443ef0c46258,0x58400e2001d40000,0xe874761d389c4e2,0x767c3e01d77db03a,0xebbdda2b1d4221e,0x3a3ef8bbfdc]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_24 : List (List Nat) := [[w164,w215,w217,w284,w335,w355],[w164,w217,w283,w284,w335,w369],[w164,w217,w283,w335,w369],[w53,w164,w217,w335,w369],[w164,w217,w284,w335,w352],[w169,w217,w284,w335,w369],[w164,w217,w281,w284,w335,w369],[w164,w217,w284,w335,w341],[w24,w82,w164,w217,w284,w369],[w24,w164,w215,w217,w284,w335],[w24,w52,w164,w217,w284,w369],[w164,w198,w217,w284,w335,w369]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_24 : LevelN true n36_T 5 n36_d5_24 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 512 7 [0x23c5be4f1a205a12,0x3b506e341f8d0482,0x38fc284422d85ab6,0x1ec2d42b8d0be4,0xc040c048100200,0x38c4be50006c3600,0xcdeef77bd88f625,0x799c6763a8cc0000,0x1d4e41ef2f801809,0x1e8f379ec613]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_25 : List (List Nat) := [[w82,w164,w217,w222,w284,w335],[w164,w217,w222,w284,w335],[w82,w164,w215,w217,w284,w335],[w164,w195,w215,w217,w284,w335],[w164,w215,w217,w284,w322,w335],[w44,w164,w215,w217,w284,w335],[w69,w164,w215,w217,w284,w335],[w164,w204,w215,w217,w284,w335],[w164,w215,w217,w284,w335,w354],[w23,w164,w215,w217,w284,w335],[w83,w164,w215,w217,w284,w335],[w83,w164,w217,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_25 : LevelN true n36_T 5 n36_d5_25 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 512 7 [0x100200003e05a5a,0x1bc3c010a205b075,0x7802ef29ee92241,0x7adde533cfabd240,0x388ea1e00eed59ec,0x5b0c71d7bbda45,0xe9f4d843110ea1e,0x590ea3a39158180a,0x1ef1d79c74fa]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_26 : List (List Nat) := [[w164,w215,w217,w280,w284,w335],[w164,w215,w217,w284,w335,w361],[w29,w164,w215,w217,w284,w335],[w52,w164,w215,w217,w284,w335],[w164,w217,w284,w314,w335,w369],[w47,w164,w217,w284,w335,w369],[w164,w211,w217,w284,w335,w369],[w87,w164,w217,w284,w335,w369],[w164,w217,w284,w333,w361],[w164,w217,w284,w335,w358],[w164,w217,w221,w284,w335,w369],[w164,w207,w217,w284,w335,w369]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_26 : LevelN true n36_T 5 n36_d5_26 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 1024 6 [0x7c1df059bc0e815,0x7d5f47cdf274df1,0x7dc1e7d9d47bc17,0x7e4826f43a061f8,0x248197ec197e853,0x14c7b7c8537c030,0x3f0fc59df33edfc,0x77dd5390fc3f0fc,0x5a0e4180e43f5fd,0x7c000000fe3f8fe,0x14dff0b40c025fe,0x14df50c56906600]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_27 : List (List Nat) := [[w164,w217,w284,w335,w337],[w178,w217,w284,w335,w369],[w164,w217,w235,w284,w335,w369],[w164,w197,w217,w284,w335,w369],[w52,w164,w217,w284,w333],[w164,w217,w284,w333,w335,w353],[w25,w164,w217,w284,w333,w335],[w25,w164,w217,w284,w335],[w164,w217,w284,w333,w335,w360],[w30,w164,w217,w284,w333,w335],[w9,w164,w217,w254,w284,w335],[w16,w164,w217,w254,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_27 : LevelN true n36_T 5 n36_d5_27 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 1024 6 [0x3fcff3fcff3fd6a,0x390e4805f500000,0xb42d03009,0x225f67a1e23b5be,0x2243a400ed3b4ed,0x211f70642d22489,0x7e01980c538087d,0x408e440501404e4,0x391c040d6c14c53,0xf8760e8e48103a,0xc80400a050e828,0xc96d1cc561d43a,0x811fd0e83a0c832,0xe85340853408e4,0x19c67]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_28 : List (List Nat) := [[w164,w184,w196,w217,w335,w363],[w164,w196,w217,w226,w335,w363],[w164,w196,w217,w226,w363],[w16,w68,w164,w196,w217,w335],[w164,w217,w252,w284,w335,w363],[w9,w164,w193,w217,w284,w335],[w164,w192,w217,w284,w335,w363],[w24,w98,w164,w217,w284,w363],[w9,w98,w164,w217,w284,w335],[w126,w164,w196,w217,w335,w363],[w97,w164,w196,w217,w335,w363],[w97,w164,w217,w335,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_28 : LevelN true n36_T 5 n36_d5_28 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 1024 6 [0x6da07818c13043f,0x84c18249625a08,0x6e2070020b82821,0x834210860c6e431,0x20e]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_29 : List (List Nat) := [[w164,w196,w217,w308,w335,w363],[w16,w164,w196,w217,w323,w335],[w52,w164,w196,w205,w217,w363],[w99,w164,w217,w284,w335,w363],[w169,w196,w217,w284,w335,w363],[w24,w52,w164,w196,w217,w363],[w164,w217,w284,w290,w335,w363],[w164,w166,w196,w217,w284,w335],[w164,w196,w217,w284,w332,w335],[w9,w164,w196,w217,w280,w335],[w9,w52,w164,w196,w217,w335],[w164,w196,w217,w298,w335,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_29 : LevelN true n36_T 5 n36_d5_29 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 1024 6 [0x2102183e0e2f8be,0x84082208c1]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_30 : List (List Nat) := [[w16,w164,w196,w217,w280,w335],[w164,w178,w196,w217,w335,w363],[w164,w196,w217,w233,w335,w363],[w164,w217,w233,w335,w363],[w16,w52,w164,w196,w217,w335],[w164,w168,w196,w217,w284,w335],[w164,w196,w214,w217,w284,w335],[w1,w126,w164,w217,w284,w335],[w9,w126,w164,w217,w284,w335],[w29,w126,w164,w217,w335,w363],[w16,w126,w164,w217,w284,w335],[w73,w164,w217,w323,w335,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_30 : LevelN true n36_T 5 n36_d5_30 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 1024 6 [0x845bf084c16f882,0x30609842123060f,0x90c1304c185213,0x8584e0111900215,0x10c318621714cbd]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_31 : List (List Nat) := [[w78,w164,w217,w284,w335,w363],[w169,w217,w284,w323,w335,w363],[w164,w217,w284,w311,w335,w363],[w164,w166,w217,w284,w323,w335],[w164,w217,w284,w323,w332,w335],[w9,w29,w164,w217,w323,w335],[w9,w164,w217,w284,w308,w335],[w164,w207,w217,w323,w335,w363],[w164,w217,w310,w335,w363],[w164,w217,w284,w324,w335,w363],[w164,w168,w217,w284,w323,w335],[w164,w214,w217,w284,w323,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_31 : LevelN true n36_T 5 n36_d5_31 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 1024 6 [0x6c96000531f431,0x14c001ec9a0c025,0x4690f1384c85835,0x43c118651b1203a,0x705a72f8310c03a,0x2fa1d8721986e1a,0x87a1818853000be,0x7f87e17]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_32 : List (List Nat) := [[w164,w217,w284,w318,w335],[w9,w164,w174,w217,w284,w335],[w16,w164,w174,w217,w284,w335],[w164,w217,w284,w307,w335,w363],[w24,w164,w217,w284,w287,w363],[w9,w164,w217,w284,w287,w335],[w16,w164,w217,w284,w287],[w45,w164,w184,w217,w335,w363],[w45,w164,w217,w226,w335,w363],[w45,w164,w217,w226,w363],[w16,w45,w68,w164,w217,w335],[w45,w73,w164,w217,w335,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_32 : LevelN true n36_T 5 n36_d5_32 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 1024 6 [0x441385e20,0x888c0302211b46d,0x3040000223300c0,0x849689624258c1,0x842189dc525a26,0x25a253060e8a628]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_33 : List (List Nat) := [[w45,w164,w217,w283,w335,w363],[w45,w169,w217,w284,w335,w363],[w45,w164,w217,w281,w335,w363],[w45,w164,w166,w217,w284,w335],[w45,w164,w217,w284,w332,w335],[w9,w45,w164,w217,w280,w335],[w164,w217,w280,w310,w335,w363],[w45,w164,w217,w298,w335,w363],[w16,w45,w164,w217,w280,w335],[w45,w164,w168,w217,w284,w335],[w45,w164,w214,w217,w284,w335],[w164,w184,w217,w284,w339,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_33 : LevelN true n36_T 5 n36_d5_33 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 1024 6 [0x90be864be88424,0x1f22a88cc6888e1,0x7b]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_34 : List (List Nat) := [[w164,w184,w217,w226,w284,w363],[w164,w184,w217,w284,w335,w364],[w164,w184,w217,w284,w335,w372],[w9,w164,w184,w217,w284,w335],[w164,w184,w217,w335,w361,w363],[w29,w164,w184,w217,w335,w363],[w16,w164,w184,w217,w284,w335],[w164,w183,w217,w284,w335,w363],[w164,w217,w226,w284,w339,w363],[w164,w217,w284,w335,w339,w364],[w16,w68,w164,w217,w284,w339],[w164,w217,w284,w339,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_34 : LevelN true n36_T 5 n36_d5_34 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 1024 6 [0x8ac001422b1f47e,0xe80424e2c1b800,0x1ecc10005314e2d,0x8b87e1f4c12587c,0x1f47c1ec7d0407c,0x1f07b1ec7b8bc7c]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_35 : List (List Nat) := [[w17,w68,w164,w217,w284,w339],[w9,w164,w217,w284,w339],[w164,w217,w226,w284,w335,w364],[w68,w164,w217,w226,w361,w363],[w16,w68,w164,w217,w226,w284],[w164,w217,w226,w284,w364],[w10,w68,w164,w217,w226,w284],[w164,w217,w275,w284,w335,w363],[w24,w164,w217,w226,w284,w363],[w9,w164,w217,w226,w284,w335],[w164,w217,w226,w361,w363],[w29,w164,w217,w226,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_35 : LevelN true n36_T 5 n36_d5_35 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 1024 6 [0x1ec7c8c07e1f07b,0x1f40010c481f07b,0x8c6091f43a13e31,0x1fa071ec7d8c83a,0x8c47d1f42108633,0x82c7c8c87d1f44f,0x8d63414c00149cc,0x447d1f89630452,0x8de360c43a1f921,0x8d83a25a380e9cd,0x258960e83a2584f,0x304c10e8c18e4c1,0x8dc3a0e9ce0ea34,0xe83a]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_36 : List (List Nat) := [[w16,w164,w217,w226,w284],[w164,w217,w226,w275,w284,w363],[w9,w164,w217,w226,w284],[w73,w164,w217,w226,w363],[w10,w164,w217,w226,w284],[w68,w134,w164,w217,w284,w335],[w68,w164,w217,w335,w361,w364],[w68,w164,w217,w284,w331,w335],[w68,w164,w205,w217,w361,w363],[w68,w169,w217,w284,w335,w363],[w68,w164,w166,w217,w284,w335],[w68,w164,w217,w284,w332,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_36 : LevelN true n36_T 5 n36_d5_36 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 1024 6 [0x7d8ec7e1fa3a,0x896071f87e1f400,0x1f87d8f1cf0e8c1,0xe87e1f47d1fa3d,0x8e4c18fa3608421,0xea3c13c4f25896,0xe83a8f83a0e9d1,0x1f47d8ec7e1fa3f,0xe83a8a60b1f87e,0x8ce2f4b62b00010,0xea2e0001090231,0x6c258d42483c9a,0x8f6304b8930d62c,0xe8484852f]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_37 : List (List Nat) := [[w9,w68,w164,w217,w335,w361],[w9,w29,w68,w164,w217,w335],[w68,w164,w217,w233,w335,w363],[w68,w164,w211,w217,w335,w363],[w68,w164,w207,w217,w335,w363],[w68,w71,w164,w217,w284,w335],[w71,w164,w217,w284,w335],[w68,w164,w168,w217,w284,w335],[w68,w164,w214,w217,w284,w335],[w164,w217,w262,w317,w335,w363],[w73,w164,w217,w262,w335,w363],[w5,w164,w217,w262,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_37 : LevelN true n36_T 5 n36_d5_37 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 1024 6 [0x8dc3147a108d930,0x8e03090640824c1,0x8b6321ec7d8e4be,0x1ec7b0001304642,0x1e23a386438b400,0x1083075e448ecc6,0x1c4430c4587603a,0xf5]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_38 : List (List Nat) := [[w9,w164,w217,w262,w284,w335],[w12,w164,w217,w262,w284,w335],[w16,w164,w217,w262,w284,w335],[w73,w164,w217,w317,w335,w363],[w5,w164,w217,w284,w317,w335],[w5,w164,w217,w317,w335],[w164,w205,w217,w317,w355,w363],[w9,w164,w205,w217,w317,w335],[w15,w164,w205,w217,w317,w335],[w9,w164,w217,w317,w335],[w16,w164,w217,w317,w335],[w5,w73,w164,w217,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_38 : LevelN true n36_T 5 n36_d5_38 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 1024 6 [0x1c4001c40322871,0x258301089602c3b,0x108429143110c31,0xe8420c6470c646,0xc43a0c03025a48,0x10a4910c3a0c030,0xe830124420c030,0x194429183010a4a,0xea4b1f8300c030]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_39 : List (List Nat) := [[w73,w164,w205,w217,w361,w363],[w73,w164,w205,w217,w335,w365],[w5,w73,w164,w217,w335],[w73,w164,w205,w217,w355,w363],[w9,w73,w164,w205,w217,w335],[w164,w186,w217,w284,w335,w363],[w9,w73,w164,w217,w284,w335],[w73,w164,w217,w361,w363],[w16,w73,w164,w217,w284,w335],[w73,w164,w186,w217,w335,w363],[w73,w164,w207,w217,w335,w363],[w73,w164,w217,w335,w365]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_39 : LevelN true n36_T 5 n36_d5_39 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 1024 6 [0xc0310c44292e4c,0x93c4310e4e0c24d,0xe9950ea4b0e843,0xc65094a510ea50,0x53160300e831,0x2584f94c7d4980e,0x955dc9509613c4f,0x1f4162589694e56,0x10c3a2583a3047d,0x13c4f10c318e431,0x95c436a5970c431,0x10c3a10e58]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_40 : List (List Nat) := [[w9,w73,w164,w217,w335],[w16,w73,w164,w217,w335],[w164,w189,w205,w217,w284,w363],[w164,w165,w205,w217,w284,w335],[w164,w205,w214,w217,w284,w335],[w164,w205,w214,w284,w335],[w164,w205,w217,w284,w332],[w5,w164,w205,w217,w284,w355],[w5,w164,w205,w217,w284,w361],[w130,w164,w205,w217,w284,w363],[w92,w164,w205,w217,w284,w363],[w92,w164,w217,w284,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_40 : LevelN true n36_T 5 n36_d5_40 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 1024 6 [0xc43110e5a10e59,0x6a99a8fa530e831,0x93c3110e5c10e5b,0xe8c10e8c10c431,0x443a0e8630e8c1,0x25d93a450e800,0xe8c60464f91811,0x4e0130e8c697e5e,0x4e0c64e43a0e83a,0x4dc480ea600e8c6,0x4d4484d4140e83a,0x31a6398a50984c6,0x94a4825a6592e64,0x9aa699a26798a66,0x84219ade0]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_41 : List (List Nat) := [[w53,w164,w205,w217,w363],[w164,w166,w205,w217,w284,w335],[w9,w164,w205,w217,w284,w361],[w9,w52,w164,w205,w217,w284],[w132,w164,w205,w217,w284,w363],[w93,w164,w205,w217,w284,w363],[w164,w178,w205,w217,w284,w363],[w164,w168,w205,w217,w284,w335],[w3,w130,w164,w217,w284,w335],[w9,w130,w164,w217,w284,w335],[w164,w166,w217,w284,w335,w355],[w9,w164,w217,w283,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_41 : LevelN true n36_T 5 n36_d5_41 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 1024 6 [0x268249b1e125a51,0x5ec350842198e6d,0x96a490e800045ab,0x994969507d94e6e,0x9724a000110e9e2,0xd66f1640438400,0x2719c05915e6f]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_42 : List (List Nat) := [[w9,w164,w217,w283,w335],[w9,w53,w164,w217,w335],[w164,w217,w284,w301,w335,w363],[w164,w217,w283,w301,w335,w363],[w164,w169,w217,w284,w335,w370],[w9,w164,w169,w217,w284,w335],[w104,w169,w217,w284,w335,w363],[w153,w169,w217,w284,w335,w363],[w169,w217,w284,w306,w335,w363],[w42,w169,w217,w284,w335,w363],[w117,w169,w217,w284,w335,w363],[w169,w217,w284,w335,w370]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_42 : LevelN true n36_T 5 n36_d5_42 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 1024 6 [0x120832088220e70,0x120852108421671,0x9c8003848f12021,0x5f6749cc5600825,0xa82406c250941b,0x3641c6442406c25,0x94e30967506c1b]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_43 : List (List Nat) := [[w9,w169,w217,w284,w335],[w164,w217,w284,w299,w335,w363],[w9,w164,w217,w281,w284,w335],[w24,w164,w189,w217,w284,w363],[w24,w164,w166,w217,w284,w335],[w24,w164,w217,w284,w332],[w9,w24,w52,w164,w217,w284],[w24,w164,w178,w217,w284,w363],[w164,w189,w217,w284,w335,w366],[w164,w189,w217,w284,w335,w373],[w9,w164,w189,w217,w284,w335],[w16,w164,w189,w217,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_43 : LevelN true n36_T 5 n36_d5_43 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 1024 6 [0x1202506c1b09676,0x6b463008359c87b,0x1213612048121ac,0x1683a7a1ac9dc81,0x10c89e0000e800,0x1580a]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_44 : List (List Nat) := [[w164,w217,w284,w291,w335,w366],[w164,w198,w217,w284,w335,w366],[w164,w217,w256,w284,w335,w363],[w9,w164,w198,w217,w284,w335],[w16,w164,w198,w217,w284,w335],[w82,w164,w166,w217,w284,w335],[w82,w164,w168,w217,w284,w335],[w82,w164,w214,w217,w284,w335],[w82,w164,w214,w284,w335],[w151,w164,w166,w217,w284,w335],[w164,w166,w217,w284,w304,w335],[w40,w164,w166,w217,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_44 : LevelN true n36_T 5 n36_d5_44 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 1024 6 [0x18c0a11cc80d678,0xe8811203a9e481,0x2a27b9e948]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_45 : List (List Nat) := [[w119,w164,w166,w217,w284,w335],[w161,w164,w166,w217,w284,w335],[w161,w164,w217,w284,w335],[w164,w166,w217,w284,w335,w349],[w21,w164,w166,w217,w284,w335],[w128,w164,w166,w217,w284,w335],[w164,w166,w217,w280,w284,w335],[w164,w166,w217,w284,w335,w361],[w29,w164,w166,w217,w284,w335],[w52,w164,w166,w217,w284,w335],[w164,w217,w284,w332,w335,w347],[w164,w217,w284,w335,w347]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_45 : LevelN true n36_T 5 n36_d5_45 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 1024 6 [0x6ba7d9f05309898,0xe813044561543a,0x3546318c590e83a,0x2fdaf0ec2614c59,0xa027f9f8356c03a,0x331b1a0e820d681,0x33192330cc5bc3a,0x6779803a1643a,0x561cc04]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_46 : List (List Nat) := [[w164,w217,w284,w332,w335,w359],[w32,w164,w217,w284,w332,w335],[w9,w164,w217,w284,w298,w335],[w9,w47,w164,w217,w284,w335],[w164,w217,w284,w335,w356],[w9,w132,w164,w217,w284,w335],[w9,w164,w211,w217,w284,w335],[w33,w164,w217,w284,w335],[w9,w164,w171,w217,w284,w335],[w9,w164,w207,w217,w284,w335],[w9,w164,w178,w217,w284,w335],[w9,w164,w197,w217,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_46 : LevelN true n36_T 5 n36_d5_46 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 1024 6 [0x1226ea0284,0x44a7ea005304414,0xa16820c000,0x49853a0a8105011,0x890c400]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_47 : List (List Nat) := [[w164,w200,w217,w284,w335,w363],[w16,w164,w217,w284,w298,w335],[w124,w164,w217,w284,w335,w363],[w16,w164,w217,w284,w314,w335],[w164,w175,w217,w284,w335,w363],[w16,w47,w164,w217,w284,w335],[w164,w168,w217,w280,w284,w335],[w164,w214,w217,w280,w284,w335],[w143,w164,w217,w284,w335,w363],[w4,w132,w164,w217,w284,w335],[w164,w217,w265,w284,w335,w363],[w8,w164,w211,w217,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_47 : LevelN true n36_T 5 n36_d5_47 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 1024 6 [0x7e88204d1f14c00,0x14c3f056860e922,0x249fb36d1900000,0x425300014c00]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_48 : List (List Nat) := [[w164,w191,w217,w284,w335,w363],[w144,w164,w217,w284,w335,w363],[w164,w171,w217,w284,w335,w371],[w109,w164,w217,w284,w335,w363],[w164,w217,w263,w284,w335,w363],[w6,w164,w207,w217,w284,w335],[w147,w164,w217,w284,w335,w363],[w16,w164,w178,w217,w284,w335],[w112,w164,w217,w284,w335,w363],[w16,w164,w217,w235,w284,w335],[w164,w217,w255,w284,w335,w363],[w16,w164,w197,w217,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_48 : LevelN true n36_T 5 n36_d5_48 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 1024 6 [0x530900014cfb,0x20014c00000e1,0x2bc8910cc600053,0x1f48404c7d14c00,0x80cc1]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_49 : List (List Nat) := [[w52,w164,w168,w217,w284,w335],[w52,w164,w214,w217,w284,w335],[w142,w164,w168,w217,w284,w335],[w142,w164,w217,w284,w335],[w164,w168,w217,w271,w284,w335],[w64,w164,w168,w217,w284,w335],[w107,w164,w168,w217,w284,w335],[w152,w164,w168,w217,w284,w335],[w164,w168,w217,w284,w305,w335],[w41,w164,w168,w217,w284,w335],[w118,w164,w168,w217,w284,w335],[w164,w214,w217,w269,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_49 : LevelN true n36_T 5 n36_d5_49 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 1024 6 [0x155823183aa1ce1,0x18c140446460856,0x1888a1906c07063,0x188a86081c0d0c5,0x18108c2326153]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5_50 : List (List Nat) := [[w164,w217,w269,w284,w335],[w214,w217,w269,w284,w335],[w217,w269,w284,w335],[w65,w214,w217,w284,w335],[w107,w164,w214,w217,w284,w335],[w164,w194,w214,w217,w284,w335],[w164,w214,w217,w284,w321,w335],[w43,w164,w214,w217,w284,w335],[w70,w164,w214,w217,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_50 : LevelN true n36_T 5 n36_d5_50 :=
  levelStep_fast (nl := 319) (nx := n36_x4) (hintWords 1024 6 [0x604646002307023,0x3e42364c2362023,0x30091587256423,0xa268808c330701c,0x6c1b3e41ba2e8a,0x8c1c0701c9ea5e,0x3e65d9122a87e15,0xa3e8ea368c9e41b,0x3e686a44f93e690,0x8c1b06c23a1cf9,0xcc630d02308c23,0x6055406e7b97c33,0xa4e891068808e92,0x31a8a04cc610023,0xa2d45]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5 : List (List Nat) := (((((n36_d5_0 ++ (n36_d5_1 ++ n36_d5_2)) ++ (n36_d5_3 ++ (n36_d5_4 ++ n36_d5_5))) ++ ((n36_d5_6 ++ (n36_d5_7 ++ n36_d5_8)) ++ (n36_d5_9 ++ (n36_d5_10 ++ n36_d5_11)))) ++ (((n36_d5_12 ++ (n36_d5_13 ++ n36_d5_14)) ++ (n36_d5_15 ++ (n36_d5_16 ++ n36_d5_17))) ++ ((n36_d5_18 ++ (n36_d5_19 ++ n36_d5_20)) ++ ((n36_d5_21 ++ n36_d5_22) ++ (n36_d5_23 ++ n36_d5_24))))) ++ ((((n36_d5_25 ++ (n36_d5_26 ++ n36_d5_27)) ++ (n36_d5_28 ++ (n36_d5_29 ++ n36_d5_30))) ++ ((n36_d5_31 ++ (n36_d5_32 ++ n36_d5_33)) ++ ((n36_d5_34 ++ n36_d5_35) ++ (n36_d5_36 ++ n36_d5_37)))) ++ (((n36_d5_38 ++ (n36_d5_39 ++ n36_d5_40)) ++ (n36_d5_41 ++ (n36_d5_42 ++ n36_d5_43))) ++ ((n36_d5_44 ++ (n36_d5_45 ++ n36_d5_46)) ++ ((n36_d5_47 ++ n36_d5_48) ++ (n36_d5_49 ++ n36_d5_50))))))
theorem n36_l5 : LevelN true n36_T 5 n36_d5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append n36_l5_0 (LevelN_append n36_l5_1 n36_l5_2)) (LevelN_append n36_l5_3 (LevelN_append n36_l5_4 n36_l5_5))) (LevelN_append (LevelN_append n36_l5_6 (LevelN_append n36_l5_7 n36_l5_8)) (LevelN_append n36_l5_9 (LevelN_append n36_l5_10 n36_l5_11)))) (LevelN_append (LevelN_append (LevelN_append n36_l5_12 (LevelN_append n36_l5_13 n36_l5_14)) (LevelN_append n36_l5_15 (LevelN_append n36_l5_16 n36_l5_17))) (LevelN_append (LevelN_append n36_l5_18 (LevelN_append n36_l5_19 n36_l5_20)) (LevelN_append (LevelN_append n36_l5_21 n36_l5_22) (LevelN_append n36_l5_23 n36_l5_24))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append n36_l5_25 (LevelN_append n36_l5_26 n36_l5_27)) (LevelN_append n36_l5_28 (LevelN_append n36_l5_29 n36_l5_30))) (LevelN_append (LevelN_append n36_l5_31 (LevelN_append n36_l5_32 n36_l5_33)) (LevelN_append (LevelN_append n36_l5_34 n36_l5_35) (LevelN_append n36_l5_36 n36_l5_37)))) (LevelN_append (LevelN_append (LevelN_append n36_l5_38 (LevelN_append n36_l5_39 n36_l5_40)) (LevelN_append n36_l5_41 (LevelN_append n36_l5_42 n36_l5_43))) (LevelN_append (LevelN_append n36_l5_44 (LevelN_append n36_l5_45 n36_l5_46)) (LevelN_append (LevelN_append n36_l5_47 n36_l5_48) (LevelN_append n36_l5_49 n36_l5_50))))))
def n36_x5 := toC16 n36_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len5 : 609 = n36_d5.length := by decide +kernel
def n36_d6_0 : List (List Nat) := [[w108,w217,w270,w284,w335,w363],[w129,w217,w270,w284,w335,w363],[w217,w270,w284,w335,w369],[w164,w196,w217,w270,w284,w335,w363],[w45,w164,w217,w270,w284,w335,w363],[w164,w205,w217,w270,w284,w335,w363],[w24,w164,w217,w270,w284,w335,w363],[w9,w164,w217,w270,w284,w335],[w164,w217,w250,w270,w284,w335,w363],[w164,w217,w250,w284,w335,w363],[w50,w164,w217,w270,w284,w335,w363],[w55,w164,w217,w284,w335,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_0 : LevelN true n36_T 6 n36_d6_0 :=
  levelStep_fast (nl := 609) (nx := n36_x5) (hintWords 512 7 [0x55aaa00010103419,0x643e1c0ed5c3a1d,0x556b020108804220,0x5704824aad6eb559,0x9eba2713898321b,0x580575faf064521c,0x592c62b125884961,0x59c32030cd985765,0xb6d42db48b6d02d,0x70381c01072d61c,0xb6dc2db68b6d81c,0x80000010085b6f,0x5cae37000008381c,0x5d0381c0e0703973,0xfc59670e070381c,0x847f68171001a21,0xaad35eaa864820f,0x4442240e00aed75,0x57c041c11066b844,0x86a4509884496a,0x780602010706a1c,0x846a351addc3803,0x5e06a03b00d44204,0x849048bc8849249,0x16f43710884716c,0xdc5c2e1712c0e4a,0xdc42212683c980d,0xe84824279384378,0xdef64f000dc6e00,0x5f470211fdb46f7c,0x846e2128884a021,0x5f87421120904821,0x9c4e299384200,0x849c2110938a800,0xc01389f7f]) n36_cfg n36_l5 n36_len5 rfl (by decide +kernel)
def n36_d6_1 : List (List Nat) := [[w164,w217,w259,w270,w284,w335,w363],[w164,w217,w259,w284,w335,w363],[w27,w164,w217,w270,w284,w335,w363],[w61,w164,w217,w284,w335,w363],[w13,w164,w217,w270,w284,w335],[w164,w217,w270,w280,w284,w335,w363],[w164,w217,w270,w284,w335,w361,w363],[w29,w164,w217,w270,w284,w335,w363],[w52,w164,w217,w270,w284,w335,w363],[w16,w164,w217,w270,w284,w335],[w101,w108,w164,w217,w284,w335,w363],[w101,w164,w217,w284,w335,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_1 : LevelN true n36_T 6 n36_d6_1 :=
  levelStep_fast (nl := 609) (nx := n36_x5) (hintWords 512 7 [0x60b023cb7586aa26,0x27063b108843802,0xec4422111581655,0xec42212304cae11,0xe87e3f1f8e89f79,0x3b2c887084f,0xeb0a00298ec743b,0x8383b13570743b,0x870c3c10892df62,0x13c7e3f1096c425a,0x164a659108007621,0x8442592e0000059,0x7004021d1644259,0x402010083835,0xd442351a8d70e1c,0x86f4351ad8c6a21,0x590438610e0c437d,0xfc9e21c40849f70,0x5fc7f71c4864ba15,0x58423f1fe284985,0x6304219c5870045f,0x594041cc68904224,0x847e600b93c7f72,0x90743fbddcf1c3f,0x70c41c31188c218,0x14c38530e14f1e1c,0x188c40201647201c,0xecc62ac012b062,0x90758032996f862,0x13f262cc91987424,0x13cd24f2513f284b,0x12c003a120909e6a,0x12f2a4b258b8004b,0x196]) n36_cfg n36_l5 n36_len5 rfl (by decide +kernel)
def n36_d6_2 : List (List Nat) := [[w108,w164,w217,w284,w294,w335,w363],[w36,w108,w164,w217,w284,w335,w363],[w108,w164,w179,w217,w284,w335,w363],[w164,w179,w217,w284,w335,w363],[w104,w108,w164,w217,w284,w335,w363],[w104,w164,w217,w284,w335,w363],[w108,w164,w217,w284,w335,w342,w363],[w19,w108,w164,w217,w284,w335,w363],[w108,w164,w187,w217,w284,w335,w363],[w164,w187,w217,w284,w335,w363],[w0,w108,w164,w217,w284,w335],[w108,w164,w196,w217,w284,w335,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_2 : LevelN true n36_T 6 n36_d6_2 :=
  levelStep_fast (nl := 609) (nx := n36_x5) (hintWords 512 7 [0x1b00997359a87f93,0x668cd991f8bb304b,0x10d99b356649e6b,0x150a8542701ca005,0x12c9e7008038de6a,0x1a89e001d090484f,0x6709e00001a8d453,0x1933e6a27e7b3a6a,0x554d804d168455a0,0xe8aa3ad215875a3,0xe87e3f1f8e89e72,0x56398eb4a4f,0x8aaa00299587456,0x68c7456d3158ac22,0x158d804d39d0e624,0x1935224021b045a8,0x6ace7a91d1d2adaa,0x558b20b2d024086c,0x48ea732e170b85c,0xe89e3f1f93cec14,0x1cce653398e80056,0x1cf5a73d60e80000,0x6b86a6c00010083a,0xd6afaf360783c6c,0x66f3597ca0d46a1c,0xd6ae35d5eab4fa4,0x13c7e6f331dc9635,0xce48800d]) n36_cfg n36_l5 n36_len5 rfl (by decide +kernel)
def n36_d6_3 : List (List Nat) := [[w108,w164,w217,w284,w323,w335,w363],[w45,w108,w164,w217,w284,w335,w363],[w68,w108,w164,w217,w284,w335,w363],[w108,w164,w205,w217,w284,w335,w363],[w108,w164,w217,w284,w335,w355,w363],[w24,w108,w164,w217,w284,w335,w363],[w82,w108,w164,w217,w284,w335,w363],[w9,w108,w164,w217,w284,w335],[w108,w164,w217,w280,w284,w335,w363],[w108,w164,w217,w284,w335,w361,w363],[w29,w108,w164,w217,w284,w335,w363],[w52,w108,w164,w217,w284,w335,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_3 : LevelN true n36_T 6 n36_d6_3 :=
  levelStep_fast (nl := 609) (nx := n36_x5) (hintWords 512 7 [0x1c0cc6c021e01c54,0x3f383f0ce609679,0x40086cd8ec0f441,0xe8487532200ac7f,0x1367b20ce808811,0x136bb440848b86c,0x675056431d8c86c,0x21c8a13d6090086c,0x10080444050086c,0xd4d800020000200,0x6d8d804020d409ae,0x1249395008d40421,0x846bad241234d9d,0x549fb8db93c6a35,0x6e87e3fdce787e5d,0x93762436010be16,0x13c7e04366fb7bbc,0x707803fdf8fcc017,0x1843019]) n36_cfg n36_l5 n36_len5 rfl (by decide +kernel)
def n36_d6_4 : List (List Nat) := [[w16,w108,w164,w217,w284,w335],[w164,w196,w217,w303,w335,w363],[w164,w201,w217,w284,w335,w363],[w79,w164,w217,w284,w335,w363],[w164,w205,w217,w284,w303,w335,w363],[w164,w217,w284,w303,w335,w355,w363],[w24,w164,w217,w284,w303,w335,w363],[w82,w164,w217,w284,w303,w335,w363],[w9,w164,w217,w284,w303,w335],[w29,w164,w217,w303,w335,w363],[w164,w217,w284,w296,w335,w363],[w16,w164,w217,w284,w303,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_4 : LevelN true n36_T 6 n36_d6_4 :=
  levelStep_fast (nl := 609) (nx := n36_x5) (hintWords 512 7 [0x708d8533614cd853,0x1009c436188c5c3,0x194cb96009880558,0x560c43a12090759f,0xb87e8b0c864c462,0x2391c54e2a347e8c,0x2307fc7e3230423f,0xb85c4b0192803c8,0x1e5220d330fd202e,0x240003a120907410,0x24395c91f8fc0090,0xf98904872d2090,0x15020931f8049c50,0x84420d10a552894,0x39a3a108904824,0x974b94d2e21,0xfc7e214b950a854,0x852e974b8879c3f,0x7447fd04bf3c7e97,0x7253006e90fc7e3a,0x7507fd34b2592dce,0x67aa98030fc483f,0x263ac3f1f8907e8e,0x87ae3f4d2693406,0x8794064c7607e3f,0x14d3053030186a35,0x1246a351af653098,0x12493cb24f189208,0x127b7da248d40e21,0x23bb88e0c8649248,0xfd3e9e472747e9c,0x2879e3f50a8140a0,0x239423f1f8fd1dda,0x271389c5182d4409,0x87ba211d0ff8ea4,0x5d369c4d857b6a4,0xfc7e8e1f8fd4a8e,0xe948005229000a6,0x14d3098ef260c462,0x188c40603260a698,0x730cbc832820ca62,0x238ca6203f40ca65,0x32890ca3a]) n36_cfg n36_l5 n36_len5 rfl (by decide +kernel)
def n36_d6_5 : List (List Nat) := [[w120,w164,w217,w245,w284,w335,w363],[w164,w217,w245,w284,w335,w363],[w120,w148,w164,w217,w284,w335,w363],[w148,w164,w217,w284,w335,w363],[w116,w164,w217,w284,w335,w363],[w120,w164,w217,w284,w335,w343,w363],[w120,w164,w176,w217,w284,w335,w363],[w164,w176,w217,w284,w335,w363],[w120,w164,w196,w217,w335,w363],[w45,w120,w164,w217,w335,w363],[w120,w164,w205,w217,w284,w335,w363],[w120,w164,w217,w284,w335,w355,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_5 : LevelN true n36_T 6 n36_d6_5 :=
  levelStep_fast (nl := 609) (nx := n36_x5) (hintWords 512 7 [0x214e19279a4424f,0x2a40693009e8f4a8,0x849e2110938a27a,0x3954aa3d084a221,0x8448241d1341e21,0x14ca221288000051,0x13ca3e128f83be00,0x199560127a9c324f,0x2b01e0e3792c9e03,0x1a4d2001d090483a,0x13c9e69160b05800,0x13d444ff19a7c469,0x2b89ead27f904221,0x13d469c0028d4600,0xe946af57f9947e5,0x2c432b057ab8484f,0x65604f27ac55008,0x2cd4c0b590255c4f,0x79c42211d2b966b3,0x2d56ab30c0595eb4,0x7a000ae57001464f,0x2bc9feb577a875e9,0x2b874ae572b95e4f,0x6442aa17065183f,0x67d04f27884424f,0x29c7eb7170b8324f,0xffdab7f62dd5eaf,0xfd5eb71f864327a,0xb3d3e510885703f,0x7c09fef5cfb972b9,0x209e3f1d090744f,0x13fe4241213fe2a8,0x2a0103f]) n36_cfg n36_l5 n36_len5 rfl (by decide +kernel)
def n36_d6_6 : List (List Nat) := [[w24,w120,w164,w217,w284,w335,w363],[w82,w120,w164,w217,w284,w335,w363],[w9,w120,w164,w217,w284,w335],[w120,w164,w217,w335,w361,w363],[w29,w120,w164,w217,w335,w363],[w16,w120,w164,w217,w284,w335],[w164,w196,w217,w284,w335,w348,w363],[w164,w217,w284,w323,w335,w348,w363],[w45,w164,w217,w284,w335,w348,w363],[w68,w164,w217,w284,w335,w348,w363],[w164,w205,w217,w284,w348,w363],[w164,w209,w217,w284,w335,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_6 : LevelN true n36_T 6 n36_d6_6 :=
  levelStep_fast (nl := 609) (nx := n36_x5) (hintWords 1024 6 [0x65f413c247cc24,0x7a824020a80fcaf,0x7d84f085f5084af,0x14c082a04f0fc19,0x20350d4a814ca8,0x65406125f72a008,0x798050d5e208421,0xd4490d5eb12048,0xfdf97e1ee7b035,0x2ccaf2bd7f77cba,0x7c4b02ec190643f,0x2f1f82c03f7e8af,0x2803f2c0af2c03f,0x2bc192bc192d419,0x2c03f7ecaf064a0,0x13de02843f2f0af,0x280a02bc4f2bcaf,0x2bc9f7e49f27ca0,0x188622a0532a053,0x20082a0a87f0a8,0x78d807859601865,0xe8240903a01462,0x7bded1886219462,0x904f091fd2bcaf,0x13e01801ff7f824,0x2fa02064400343f,0xfc240fe0409203,0x814241e00e2fc0a,0x822078183f0903f,0x86090904103c3f,0x82c0a2fe0a09024,0x64191fc1030421,0x3102430c22090c2,0x8420f83a0d831fd,0x30c21092113145c,0x42430c9625a12,0x88220885600c55,0xfc3f13c640908a,0x22814218c70444f,0x14c8a84c8a00000,0x228240920b7fc00,0x2422a14]) n36_cfg n36_l5 n36_len5 rfl (by decide +kernel)
def n36_d6_7 : List (List Nat) := [[w85,w164,w217,w284,w335,w363],[w9,w164,w217,w284,w335,w348],[w164,w217,w280,w284,w348,w363],[w164,w217,w282,w284,w335,w363],[w129,w164,w217,w248,w284,w335,w363],[w164,w217,w248,w284,w335,w363],[w129,w145,w164,w217,w284,w335,w363],[w145,w164,w217,w284,w335,w363],[w129,w164,w217,w284,w295,w335,w363],[w129,w154,w164,w217,w284,w335,w363],[w154,w164,w217,w284,w335,w363],[w2,w129,w164,w217,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_7 : LevelN true n36_T 6 n36_d6_7 :=
  levelStep_fast (nl := 609) (nx := n36_x5) (hintWords 1024 6 [0x320240045916803,0x1701413c3f0fc21,0x11084ca324c9,0xcb32c5332c21,0x170241705c17000,0x902408421800cb,0xd42432c2132c24,0x14c482fc0a02835,0x120bf14cbf14cbf,0x30480d4350d615,0x120488504884848,0x1204985c4885821,0x334190643502c49,0x806187f4ce27024,0x864cf0921633a07,0x14243383f0fcb3,0x2709c270a301ca2,0x13c218682113cd0,0x54d10921734208,0x340d00001834cd2,0xe8243402409000,0x915986c5b1c821,0x350198761c0e829,0x3200121c873540c,0x845916c8735803,0x845b084210e821,0xfc210fe1e13c21,0x48d735c870843f,0x16c4604c21,0x16c0014c5b0845b,0x880720e83a16e1f,0x30d5350190a424,0x6c1b884010e95a,0x13c560e8030a864,0x4c121d44f0fc3f,0x1c8531ca22000d8,0xa95b0a80000072,0x1c83a0e8720a82a,0x2b43f0ea241ca23,0x30dc0643a894da,0x898ad0e84f368d5,0x143a030d537019,0x842113c07344dd,0x5c162d0a313e27,0x2b4532b44f000de,0x280a028000000ad,0x13e292b44f8a0ad,0xc0322a2b43a,0x3562c3562b188d5,0x86c3a188e30a028,0x8983a8943a8803a,0x38c621895d18862,0x8b83a8b43a18862]) n36_cfg n36_l5 n36_len5 rfl (by decide +kernel)
def n36_d6_8 : List (List Nat) := [[w129,w164,w196,w217,w284,w335,w363],[w129,w164,w217,w284,w323,w335,w363],[w45,w129,w164,w217,w284,w335,w363],[w68,w129,w164,w217,w284,w335,w363],[w129,w164,w205,w217,w284,w363],[w24,w129,w164,w217,w284,w363],[w9,w129,w164,w217,w284,w335],[w129,w164,w217,w280,w284,w363],[w29,w129,w164,w217,w284,w363],[w16,w129,w164,w217,w284,w335],[w164,w196,w217,w284,w335,w369],[w164,w217,w284,w323,w335,w369]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_8 : LevelN true n36_T 6 n36_d6_8 :=
  levelStep_fast (nl := 609) (nx := n36_x5) (hintWords 1024 6 [0xfc4f13c3a8bc4f,0x903a066301000d,0xfc3f0ea280fe31,0x903a8cc7803a32,0xe83f8d03f3540c,0xfde50e82406635,0x8637086361040f,0xfc0c3543a0903a,0x30c248e07f0404f,0xe819084d708819,0x308962583a08421,0x578220643a0643a,0xe8d4090e508822,0xe8e58ea390e83a,0x901921c248ece5,0x90e5090190642a,0x84e6090d40923c,0x57e2d39c9a26821,0x14e3d39ce70a82a,0xe8d514cd514cd5,0xd4358fc353563e,0x28480e8d50300c,0x125e688c21085a6,0xd560024358a449,0x8f63b0d43512035,0x270193382490640,0xfc3f0e8190fce8,0x649c5903a3343a,0xe8e92709c0643a,0x92403a6368c642,0x9019064bb090dc,0x90dc090e909243,0x3ac3f0e83f0e8ea,0x280a0280a05962e,0x32413ae388cceb,0x3000024000300c,0x1880c8ac6235400,0x28240300c910d5,0x1943a8903a87c3a,0x18966024628a865,0x903a1886209062,0x91a450b8190903a,0xb9670b8190b819,0x3ced0340d0b82e,0x924e338e4804247,0x3b64a1005314c40,0x1024c1024b91ced,0xb44093e4e93440,0x387a0647a0647a,0x40ed3b4ed9280e,0x3b4ed03c78940ed,0x3b4ed38ced94a51,0x14c531e05394c78,0x7895078]) n36_cfg n36_l5 n36_len5 rfl (by decide +kernel)
def n36_d6_9 : List (List Nat) := [[w45,w164,w217,w284,w335,w369],[w68,w164,w217,w284,w335,w369],[w164,w205,w217,w284,w335,w369],[w164,w217,w284,w335,w355,w369],[w24,w164,w217,w284,w335,w369],[w82,w164,w217,w284,w335,w369],[w164,w215,w217,w284,w335],[w164,w217,w280,w284,w335,w369],[w164,w217,w284,w335,w361,w369],[w29,w164,w217,w284,w335,w369],[w52,w164,w217,w284,w335,w369],[w164,w217,w284,w333,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_9 : LevelN true n36_T 6 n36_d6_9 :=
  levelStep_fast (nl := 609) (nx := n36_x5) (hintWords 1024 6 [0xb02c9542c3b419,0x38ed034ed06419,0x14c41958ed38ced,0xb02c0b16810453,0x3b6573b4ed03c0f,0x1065a3b65910658,0x38ed0645415019,0x974e39725b03647,0x1fc7f9825f978e3,0x9887f9845314c53,0x3b647040101502d,0x1fe641fe633b657,0x647f99e669947f,0x6422066699a022,0x4422088225a422,0x3b66a9201338c11,0x9be6e9b66c3b66b,0x110539c0440e814,0x38ce39c44414c53,0xea749cc449ca6f,0x6487064870b444,0x38ce39c41204887,0x9d8819d4e3050e3,0x38ced38ced9dce3,0x38c8138ce304e78,0x14c53204539e481,0xaa7a0a8e306481,0x38c1138c190642a,0x1141238e7b3b4ed,0x114e314c5314c45,0x4c2a0a82a5aa7c,0x9f8e39f4e338c13,0x644538e7f38c45,0x96c1238c191705c,0x220119be803b4ed,0x2228114c5314c88,0x9bc140505c0b682,0xe888a0ce39f4e3,0x10000100488,0x7801000010781e,0x781e0781e5ac1e,0x781e0781e0781e,0xa100414c530781e,0xa2670a2287a1a85,0x9424c92e8ca2e8a,0x9fa759ca6498e58,0x5c290a3e8ea3683,0x2709c0649c0649c,0xa4a91920150549c,0x38c5da36599365b,0x14c53174183b417,0xe8ed38ce33b45d,0x64bb2ecbb5c45d,0x3b416058bb064bb,0x3b4eda4ce39ce65,0x3b4e33b45fa3a94,0x38ced05ced060ed,0x17ced17c5fa545f,0x17c5314c5f14e96,0xa5ce3064a028019,0x58ed054e3a60e3,0x38c5314c5318060,0x280a028172a6460,0x99a5105c17280a0,0x38ced3b4e31828f,0xa68b33b419180e3,0xa6ced064192ccb3,0x54ed058eda70ed,0x2cd731845314c61,0x9fe743b64e06018,0x38ced3b4ed18690,0xa0611869d1843a,0xa0280a0285d028,0x9024280a028,0xa0280240002428,0x96a5493c280a028,0xa829fa7a700ea67,0xe83a38ce30e83a,0xa54e30e83aa8aa1,0x305314e9d0e8e3]) n36_cfg n36_l5 n36_len5 rfl (by decide +kernel)
def n36_d6_10 : List (List Nat) := [[w164,w196,w217,w254,w284,w335,w363],[w164,w217,w254,w284,w335,w363],[w68,w164,w196,w217,w335,w363],[w164,w193,w217,w284,w335,w363],[w164,w196,w217,w284,w335,w350,w363],[w98,w164,w196,w217,w284,w335,w363],[w98,w164,w217,w284,w335,w363],[w164,w196,w217,w323,w335,w363],[w164,w196,w205,w217,w284,w335,w363],[w164,w196,w217,w284,w335,w355,w363],[w24,w164,w196,w217,w284,w335,w363],[w82,w164,w196,w217,w284,w335,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_10 : LevelN true n36_T 6 n36_d6_10 :=
  levelStep_fast (nl := 609) (nx := n36_x5) (hintWords 1024 6 [0x230ec9144f13c2e,0xb84f12d920b821,0x9184a0ba300b84f,0xc66008901284a,0x1380701837a8c4a,0x128000e8240903a,0x86a5a904a0004a,0x85040fc0003410,0x41421a9ea608421,0x304c141c3f41a47,0xaa419aa10608506,0x422480e9fd13c19,0x13c310c44f4244f,0x42000421080010a,0x3043a4209625aaa,0x42c4f13d0a0904f,0x13d0b0850c1000d,0x643aaac1913c4f,0x590f438140490d,0x428004204f44018,0xab03a42a490010a,0xe90a13c4fab50a,0x4443f4124aab83f,0x414be2fab00feaf,0x4103fac4214103f,0x44d12422b24103f,0x344f0fc3a0910d,0x343f13eb4acc40,0x4510e44c2ead440,0x900d1004f0fd08,0x1003f086b7adaac,13]) n36_cfg n36_l5 n36_len5 rfl (by decide +kernel)
def n36_d6_11 : List (List Nat) := [[w9,w164,w196,w217,w284,w335],[w164,w196,w217,w280,w335,w363],[w52,w164,w196,w217,w335,w363],[w16,w164,w196,w217,w284,w335],[w126,w164,w217,w284,w335,w363],[w164,w205,w217,w284,w323,w335,w363],[w24,w164,w217,w284,w323,w335,w363],[w9,w164,w217,w284,w323,w335],[w29,w164,w217,w323,w335,w363],[w164,w217,w284,w308,w335,w363],[w16,w164,w217,w284,w323,w335],[w164,w174,w217,w284,w335,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_11 : LevelN true n36_T 6 n36_d6_11 :=
  levelStep_fast (nl := 609) (nx := n36_x5) (hintWords 1024 6 [0xf0000d102b8,0xae440100400340d,0x7b1c665435a8c35,0x122aa0402103c49,0x844912421ab448,0x8c60113ebcaeeba,0x904f4583f4564d,0x902413c2109082,0x4542113c4f0844f,0xafabd4550b0feba,0xfc21b02bf0fc3f,0x4603f45e4e4543f,0xadab30904f0904f,0x102c2b0517aed17,0xb0c401005310053,0x65862a90620340d,0x42a803c657b5c8,0x196b20e8240903a,0x24c3fb06bdaa065,0x1ac080044e14404,0xe8240903a01466,0x2a6c42a400000a9,0x1e83f1e82100053,0xfeae2a47a1ea02,0xb1ca9b183fb14a9,0x2587803ac9b203f,0x1eaca1101125896,0x2680e1e2cb0fcbe,0x1e2cc114132689a,0x1e010124100380e,0x86c50d4490d6cd,0x3c490404912449,0x12049b3ece12449,0xb443f2fad02f849,0xb183f474be4703f,0xfd1b47a518ccbe,0xfd1e0fcbeb391e,0xe819b48192f91e,0xfeb147e520ea03,0x842143c1348011,0xc03f0c015b3d1f,0x2f83f0fd0d2f817,0x47d210fc3f,0x47c0014d1f0e91f,0x1e2d41e078b4c3a,0x14c7814c7814c78,0x1880e03ad519478,0x19465acac718865,0x1946503c6504065,0x19865090650e8be,0xb02c0fd980b03f,0x2acab954ab0b235,0x24c0512c0300869,0xe8240903a02038,0xb58ab000ab2ac00,0xb5cab]) n36_cfg n36_l5 n36_len5 rfl (by decide +kernel)
def n36_d6_12 : List (List Nat) := [[w164,w217,w284,w287,w335,w363],[w45,w68,w164,w217,w335,w363],[w45,w164,w205,w217,w284,w335,w363],[w45,w164,w217,w284,w335,w355,w363],[w24,w45,w164,w217,w284,w335,w363],[w45,w82,w164,w217,w284,w335,w363],[w9,w45,w164,w217,w284,w335],[w45,w164,w217,w280,w335,w363],[w16,w45,w164,w217,w284,w335],[w68,w164,w184,w217,w284,w335,w363],[w164,w184,w217,w284,w335,w363],[w67,w164,w217,w284,w335,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_12 : LevelN true n36_T 6 n36_d6_12 :=
  levelStep_fast (nl := 609) (nx := n36_x5) (hintWords 1024 6 [0xea050e819b6019,0x51090490848a56,0x48c15b6922b643a,0x4343f0fc3f48417,0x489220012248800,0xac0210fedb4883a,0x86dc0fcc14183f,0xb7421084214903f,0x4952595d25086de,0x45126436df49421,0x3ee00fc3a09108,0x3c3fb86b725841,0xb890d44d0945041,0x900f106e30fc2c,0x1043f086b426ad9,0xb90000340003c0f,0x104411040f03c41,0x12435126d60d6e5,0x124481240e1240d,0x8449125ee126da,0xfd270fc49b9849,0x796e80fc24b46e7,0x84214a2598da07,0xba5284a43fb9928,0x106ea1045310453,0xb5c6203c0fbac41,0x38650346518865,0x194650902419465,0x194657bc65b6c3a,0x8454196e9196df,0x142eebb6eca952a,0x150210844e0407f,0x24c011405413c54,0x12c070186a01097,0xbbc000e8240903a,0x1405014c50,0xbcaf1bc050b72a5,0x6421bd019bcc50,0x1f4214402148021,0x43c5343c210007d,0x850f96c000010f,0x43cc13042143c21,58]) n36_cfg n36_l5 n36_len5 rfl (by decide +kernel)
def n36_d6_13 : List (List Nat) := [[w68,w164,w217,w284,w335,w339,w363],[w68,w164,w217,w284,w339,w363],[w164,w217,w284,w339,w363],[w68,w164,w217,w226,w284,w335,w363],[w68,w164,w217,w226,w284,w363],[w164,w217,w226,w284,w335,w363],[w164,w217,w226,w284,w363],[w68,w164,w217,w284,w335,w364],[w68,w164,w205,w217,w284,w335,w363],[w24,w68,w164,w217,w284,w335,w363],[w9,w68,w164,w217,w284,w335],[w68,w164,w217,w335,w361,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_13 : LevelN true n36_T 6 n36_d6_13 :=
  levelStep_fast (nl := 609) (nx := n36_x5) (hintWords 1024 6 [0x1eef61f6f509021,0xbdc7b3052b304c1,0x26421bb0991fc10,0xbd47d13c212689a,0x1eef81ec211ec7d,0x847b9707b1ec7b,0x304211ec9a0849a,0x26421266f91ecc1,0x2644f2649a265b0,0x9747b1ec2426424,0x2689a13c7b1ec7b,0x1ec240909a0907b,0x907bbe87b1ec7b,0x1ec7b1ec9a0909a,0x907b1ec7b1ec7b,0x86f5086a61ec7b,0x1fc1013d2b1f6fb,0xbb452bf47d13efc,0xbd47b2589614821,0x847da9c4f0847b,0x1f47d1f47dbf87d,0x25821258211f65e,0xbfc7d13efc0847d,0x824520e819c0019,0x4b0111f65f0e852,0x843ab76a648413,0x30508c087d08701,0x84310c43a06016,0xe87d000001f50f,0x3049613c0014c7d,0x1f496c10c113f03,0xc147d0e87d1f47d,0x149b1148211487d,0x148961483a14b06,0x1f47d9807d1f44f,0x13c96c04210e87d,0x1f47db789625aa7,0x13c7dc1c7d1f47d,0x1f70813c96c0c96,0x1f47dc247d1f47d,0x86ee4b47d1f47d,0x8440084781252d,0xbec21086f8bd821,0xc287f00010042fe,0x40101242112421,0x92cb1ff0c13f0b,0x404f0fc111103a,0x30454c3ac9c347f,0x11701090101fc3f,0xc3c0e0840e30413,0xd7101fc100407f,0x840e12435086f0,0x122fa120210840d,0x844908707c0821,0xfd7fbc712c4449,0xc0cc1bf0c130530,0x99531c2ec00ff13,0x4ac3fc50c1c352b,0x4acc14ac3f4cb11,63]) n36_cfg n36_l5 n36_len5 rfl (by decide +kernel)
def n36_d6_14 : List (List Nat) := [[w29,w68,w164,w217,w335,w363],[w16,w68,w164,w217,w284,w335],[w164,w205,w217,w262,w284,w335,w363],[w164,w217,w262,w284,w335,w363],[w164,w205,w217,w284,w317,w335,w363],[w164,w205,w217,w317,w335,w363],[w164,w217,w317,w335,w363],[w73,w164,w205,w217,w284,w335,w363],[w73,w164,w205,w217,w335,w363],[w73,w164,w217,w284,w335,w363],[w73,w164,w217,w335,w363],[w82,w164,w205,w217,w284,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_14 : LevelN true n36_T 6 n36_d6_14 :=
  levelStep_fast (nl := 609) (nx := n36_x5) (hintWords 1024 6 [0x304c13043113cc1,0x3052b0ff15304c1,0x3051e0fc4fbc932,0x46c4fc10c113cc1,0xc491b46e668e0c1,0xc5f161fc533051b,0x1ff181fc531fc53,0x40101fc7fc647f,0x386518980bcc62,0x9024bdc3a036a8,0x196a8c143abf424,0xe822304c1196df,0x1571bc68f59a03a,0x88440442130f1c,0x883a0883a159a0,0x88a154559a455,0xfc4fc745500c64,0x1640b0283b13c3f,0x1571e1540000055,0xfc3ac7c5500053,0x25896c84300c720,0xc685e1101125933,0xc26a0ea0c0e85e,0xe831c80312f8be,0xe8300c0300c03a,0x2f8bec8c30c8830,0xc09625b240c03a,0x179751783a0c325,0x1783f1783f179b2,0x9ac300c03a178be,0xfc3f0fc300c030,0xc03a2f8be0c03f,0xfc30c98300c030,0xc0300c03f0fc3f,0xc0300c0300fc30,0xe9330c030c9c30,0xc43ac804f04444,0xc030c803aca728,0xc6c580c72a0eb29,0xc66c0ea0d0e858,0xc4310e83a304c1,0xc72b0c43a0c431,0xcb4310e8c13072c,0x644fcb8190e831,0x4204f4981003913,0x1f44f05c162590f,0xc4530c44f0007d,0x161d11600000031,0x13c319b6398384f,0x13f2f0c44fb82c8,0xe8963073030496,0xcc4310c4310c431,0xb20c11604fcc858,0x307303044fccc4f,0xc7340c431c203a,0x6cc585d8580c431,0x8e83a1620f30458,0xc4310c66e0c431,0xc4310e8c130431,0xc4310c7350c431,0x87370c7360c431,0x259340900004414,0x91369bd3508496,0x4d83a4d83a0e937,33]) n36_cfg n36_l5 n36_len5 rfl (by decide +kernel)
def n36_d6_15 : List (List Nat) := [[w5,w164,w205,w217,w284,w335],[w164,w205,w217,w284,w355,w363],[w9,w164,w205,w217,w284,w335],[w164,w205,w217,w284,w361,w363],[w52,w164,w205,w217,w284,w363],[w16,w164,w205,w217,w284,w335],[w130,w164,w217,w284,w335,w363],[w9,w164,w217,w284,w335,w355],[w164,w217,w283,w284,w335,w363],[w164,w217,w283,w335,w363],[w53,w164,w217,w335,w363],[w164,w169,w217,w284,w335,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_15 : LevelN true n36_T 6 n36_d6_15 :=
  levelStep_fast (nl := 609) (nx := n36_x5) (hintWords 1024 6 [0x110000441111338,0xe84411044ceb39,0x8443a18f1c18f3b,0xc843a0e8451203a,0xeb2bca03a0eb22,0xcf43a12048cf088,0x91349c73e0903a,0xd0024cff2cc8d3a,0x853409135cf13b,0x4d3410909625824,0x441104444d0824,0x44000440004c00,0xcec3a1104404411,0x8ee1269835c7435,0xc9849c92aa04c48,0x5021cd72fcb449,0xd13430844812021,0x4ce73d14967c496,0x25b29258964f024,0x25b3d4f496d1b30,0x4fb434cc2125b0d,0x25896d1c964cc96,0x8496258961f43a,0x4fe744cc9625896,0x2583a2589650024,0xd113f25ab30e93f,0x110441111348,0x110110001100014,0x188110473ace444,0x903a0903a18b1f,0x197271943a0e813,0x90140eb36cc43a,0x903a0903a09024,0x13c011645b010c8,0x190740304f0fc3f,0xd24d60000035809,0x90870840014cd6,0x35824cf8d621c87,0x4881d2c2435b4a,0x50480504820412,0x12021d283512035,0x1234c1201412048,0xd3848124481274d,0x13c19d3c1912013,0x20a7613c8f74c8f,0x844f43c0f4800d,0x50424d3082086e1,0x208000611343015,0x90240902400082,0x90822088220882,0xd408f6d08f0848f,0x908f0908f13c8f,0x2088220a7720882,0x20824086e10844f,0x208822088209024,0x90240902420b4d,0x208822088220882,0xfcb62082420882,0xfc3f0fc3f2d83f,0x210840fc3f0fc3f,0x6d4b6084b621084,0x21084090b6090b6,0xd04242108421278,0x210840902409084,0x210842134e21084,0x90642102421084,0x7542a6a02a5702a,0x902a0902a7d02a,0x6c1b9e81b0a81b,0x158030087206c1b,0x3200913c3f0fc4f,0x14c1bd44000303c,0xd481b0000006c1b,0x901b]) n36_cfg n36_l5 n36_len5 rfl (by decide +kernel)
def n36_d6_16 : List (List Nat) := [[w169,w217,w284,w335,w363],[w164,w217,w281,w284,w335,w363],[w24,w82,w164,w217,w284,w363],[w9,w24,w164,w217,w284,w335],[w24,w52,w164,w217,w284,w363],[w82,w164,w189,w217,w284,w335,w363],[w164,w189,w217,w284,w335,w363],[w82,w164,w217,w284,w291,w335,w363],[w82,w164,w198,w217,w284,w335,w363],[w164,w198,w217,w284,w335,w363],[w82,w164,w217,w284,w335,w366],[w9,w82,w164,w217,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_16 : LevelN true n36_T 6 n36_d6_16 :=
  levelStep_fast (nl := 609) (nx := n36_x5) (hintWords 1024 6 [0xd5754d4c2a57221,0x90240902ad5f56,0x6c1b06f5806c1b,0x9024c3ae2b2ab5,0x6c1b06c1b0901b,0x90240902406f59,0x6c1b06c1b06c1b,0xd681906c2406c1b,0x50a7b8f02413c19,0xb8c4f0410903908,0x901544c24d6d42,0x18269411ec7b,0x90242680050942,0xd0021090245089a,0x4dc244d82409024,0x2689a50c240875c,0x85394e67d4e421,0x114110001300013,0x4c131175d00011,0xd75e1204511445,0xd44812359d4848,0x124491201112035,0x1223d120121235b,0x935f1204808448,0x913f090240909a,0xd81400909a2689a,0x9fd442689a0849a,0x1735f5149aad945,0x2205ad873751821,0x1705c0842116414,0x45a1703a171f6,0xfc3f13c0432cc8,0x5602c0a1cc4f,0x5a1685316b62,0x16b6316b5ccdc00,0xd94964403f08764,0x443660842148d23,0x13dd713c19d9c19,0x3d414680d44280,0x428170590843c21,0x84210011044000,0xda5100e84fda110,0x2044851c21d8547,0x11021d9821d9421,0x843a2200005014,0x50140504808448,0x2236a0482104888,0xd8c350508805014,0x12421048480d421,0x1202104421da049,0x12021]) n36_cfg n36_l5 n36_len5 rfl (by decide +kernel)
def n36_d6_17 : List (List Nat) := [[w16,w82,w164,w217,w284,w335],[w164,w166,w217,w284,w335],[w164,w217,w284,w332,w335],[w9,w164,w217,w280,w284,w335],[w9,w164,w217,w284,w335,w361],[w9,w29,w164,w217,w284,w335],[w9,w52,w164,w217,w284,w335],[w164,w217,w280,w284,w298,w335,w363],[w164,w217,w284,w298,w335,w363],[w164,w217,w280,w284,w314,w335,w363],[w164,w217,w284,w314,w335,w363],[w47,w164,w217,w280,w284,w335,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_17 : LevelN true n36_T 6 n36_d6_17 :=
  levelStep_fast (nl := 609) (nx := n36_x5) (hintWords 1024 6 [0x220110001400014,0x220882236b00011,0x188140536ddb088,0xe812090620eb64,0xe8110eb6919465,0xd4240e82409024,0xd4020d43514c04,0xd4350d4356b835,0x8fc350d4350d435,0x20d40200002,0xdcf72dc770dbf6e,0xb32b88fb76dd774,0xdab5dd2f42c3ee4,0x5dcccdeb79de377,0x7dccc764cc6d8cc,0x8f83a3337cdeccc,0xb36b90e8cc120cc,0x504800014c42e5,0x12048cec3a05000,0xeb7edf43a0535e,0x14c530e8481203a,0x14c150545dddc11,0xd43a1745d14c5d,0xaaa40859e60d77f,0x122e6ae821e0021,0x120481241812417,0x17c160585fde049,0x14c5f14c4817c5f,0x127811245f14c5f,0x127820d4490d5f8,0x12449e0c48d0f11,0x60491244812421,0x1206014c4905c49,0xde46014c6014f84,0x180601801705c60,0x12035123850d448,0x124151238612021,0xb3a41121f976816,0x14c481244912312,0x6061de86114c61,0x127870d43a18418,0x127881242112435,0xd1049aec1512416,0x27048124491275f,0xfcce5248e0e84f,0xe89c13ca313c9c,0x8789ba2bc2889c,0x18d0dfca2085b8,0x28a42388e01cd1,0xa2288002980b,0x2f84f0844fe28a2,0x645d0551609109,0x8520a478b06421,0xe82143c210844f,0x208212082148021,0x2f8be0840f5040e,0x120484130491f,0x534802148000,0x13d1609120e3120,0x9a13c4f]) n36_cfg n36_l5 n36_len5 rfl (by decide +kernel)
def n36_d6_18 : List (List Nat) := [[w47,w164,w217,w284,w335,w363],[w16,w164,w217,w280,w284,w335],[w132,w164,w217,w284,w335,w363],[w164,w211,w217,w284,w335,w363],[w87,w164,w217,w284,w335,w363],[w164,w171,w217,w284,w335,w363],[w164,w217,w221,w284,w335,w363],[w164,w207,w217,w284,w335,w363],[w164,w178,w217,w284,w335,w363],[w164,w217,w235,w284,w335,w363],[w164,w197,w217,w284,w335,w363],[w16,w52,w164,w217,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_18 : LevelN true n36_T 6 n36_d6_18 :=
  levelStep_fast (nl := 609) (nx := n36_x5) (hintWords 1024 6 [0x4204f065b8e3419,0x490d5080f03913,0x1094240048813,0x13c4f4269290a18,0x2689ae01090e83a,0xe405d1778fe3909,0x1745d0001800015,0xe862e286205415,0xeb8ee303a0e824,0x5c240e824ba6bd,0x194240906506065,0xe4421085b95283f,0x2c40c014a636808,0x52c000014b024d1,0x2ed890005352f92,0x52cbb2ec242ec3f,0xfc3fe094b09345,0x6e419e4c190914b,0x44a937e83f24892,0xc0300fc0d4503f,0x44d0c04410c510d,0xe51120000044814,0xfc3f0fc0014d12,0x93834482409314,0x8795064244483f,0x485230414d0fc19,0x5047b1ec240500d,0x14d2f0840004421,0x3ecfb000004bd2f,0x90210fc3f4be94,0x912f0852f09024,0x13ca02818b090d1,0x8796374a028024,0x28c07018ad6f021,0xe5c000314e52809,0x374dd14cdd,0x6f421090dde14dd,0x46a97e601908419,0x90240844f09141,0x43c0f039100851a,0x11a0514f53411,0x534682146800,0x6f019e64190911a,0x90c247eddc6f98c,0xb410844c2449a98,0x44310c73303c0e,0x4981445150,0x13c0014d26e6926,0x498240904fc56d0,0x498242589609386,0xfdc12cc3f29824,0xa68b22cc3a2ccb3,0x700210879b2c8b2,0x28ae0215152805,0xb22c80028c0b,0xe1cb2d83470febe,0xe70b22bc3f0fc3f,0x4b29be741908419,0xfc3f0fc210fd21,0x852c084210e821,0x210840fd4d03421,0x84121f47d08410,0x4b0000012c43c13,0x3043f000534b021,0x70019e7c19e792c,0x5480d4343f43a9c,0x428130490804114,0xfc3f0010e43800,0xe810ee210e0e83a,0x187a10001500018,0x601818461e8861,0xe786518865e7062,0x546505865e8065,0x194650903a196c1,0x2409065]) n36_cfg n36_l5 n36_len5 rfl (by decide +kernel)
def n36_d6_19 : List (List Nat) := [[w164,w168,w217,w284,w335],[w164,w214,w217,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_19 : LevelN true n36_T 6 n36_d6_19 :=
  levelStep_fast (nl := 609) (nx := n36_x5) (hintWords 1024 6 [0x188621885303062,0x188621886218862,0xe8e2b1886202862,0xea1c3e9fa6e97a4,0x280002babeaba9,0xbaad3b080002862,0xe3f6b384e1d2318,0xeb7ac08fa1384e1,0x70fb1ec023ebfae,0x778237102363c23,0x91023318237f023,0xed3b3ec81114c53,0x4c133180004fb5,0xce719baed4b0c00,0xe436ddb01331b3a,0x3a2318c6]) n36_cfg n36_l5 n36_len5 rfl (by decide +kernel)
def n36_d6 : List (List Nat) := ((((n36_d6_0 ++ n36_d6_1) ++ (n36_d6_2 ++ (n36_d6_3 ++ n36_d6_4))) ++ ((n36_d6_5 ++ n36_d6_6) ++ (n36_d6_7 ++ (n36_d6_8 ++ n36_d6_9)))) ++ (((n36_d6_10 ++ n36_d6_11) ++ (n36_d6_12 ++ (n36_d6_13 ++ n36_d6_14))) ++ ((n36_d6_15 ++ n36_d6_16) ++ (n36_d6_17 ++ (n36_d6_18 ++ n36_d6_19)))))
theorem n36_l6 : LevelN true n36_T 6 n36_d6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n36_l6_0 n36_l6_1) (LevelN_append n36_l6_2 (LevelN_append n36_l6_3 n36_l6_4))) (LevelN_append (LevelN_append n36_l6_5 n36_l6_6) (LevelN_append n36_l6_7 (LevelN_append n36_l6_8 n36_l6_9)))) (LevelN_append (LevelN_append (LevelN_append n36_l6_10 n36_l6_11) (LevelN_append n36_l6_12 (LevelN_append n36_l6_13 n36_l6_14))) (LevelN_append (LevelN_append n36_l6_15 n36_l6_16) (LevelN_append n36_l6_17 (LevelN_append n36_l6_18 n36_l6_19)))))
def n36_x6 := toC16 n36_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len6 : 230 = n36_d6.length := by decide +kernel
def n36_d7_0 : List (List Nat) := [[w164,w217,w270,w284,w335,w363],[w108,w164,w217,w284,w335,w363],[w164,w217,w284,w303,w335,w363],[w120,w164,w217,w284,w335,w363],[w164,w217,w284,w335,w348,w363],[w129,w164,w217,w284,w335,w363],[w164,w217,w284,w335,w369],[w164,w196,w217,w284,w335,w363],[w164,w217,w284,w323,w335,w363],[w45,w164,w217,w284,w335,w363],[w68,w164,w217,w284,w335,w363],[w164,w205,w217,w284,w335,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_0 : LevelN true n36_T 7 n36_d7_0 :=
  levelStep_fast (nl := 230) (nx := n36_x6) (hintWords 1024 6 [0x64190641906419,0x64195540406555,0x64190641906419,0x8190080255819,0x64020080200957,0x85590855806403,0x8020855b0855a,0x5795d0095c00802,0x580210fd5f0fc21,0x91630902158961,0x80259021,0x14c025940200802,0x5a56859d6600002,0x8020080200802,0x554190096a00802,0x5b16b0041906402,0x5c16f0fd6e0fd6d,0x9174091735c971,0x10045d975,0x14c045dc0401004,0x554190641900004,0x64190641906419,0x10190641906419,0x5e0040100406404,0x5f97d5f17b5e979,0x60004010040117f,0x118460d8260404,0x10040100401004,0x64190640461404,0x64190641906419,0x643f020190fc19,0x64060181906419,0xfd860fc0601806,0xfd870fc3f0fc3f,0x625880fc3f0fc3f,0x18060198c62d8a,0x64070640663406,0xfd8e0fc3f0fc3f,0x63c3f0180601806,0xfc3f0903f0fc3f,0x18060180600006,0x18060180600006,0x13c060fc1901990,0x64d6013d926456c,0x6544f0141906594,0x661970904f09196,0x20080200800008,0x64190641900008,0x64190fc1906419,0x20190641906419,0x13c080200806408,0x66c4f6683f0fd99,0x20080219e6759c,0x6803f13c0867c08,0x20080203f6844f,0x688080200802008,0x64190641906408,0x64190641906419,0x30190901906419,0x280a0640a02824,0x91a6695a468c0a,0x902409024091a7,0x902409024091a8,0x6a80a0280a029a9,0x9024091ab0900a,0x903f091ac09024,0x280a0283f09024,0x280a0640b0640a,0x280a028240280a,0x900a0280a00000,0x90190000a14c0a,0xe9ae6b5720e80a,0x6c5950e9b06bd64,0x65b36c83f0e83f,0x300c02419,0x14c0c6d00c0300c,0x6556064190000c,0x64190641906419,0x64190901906419,0x300c0640c03019,0xe9b86ddb66d40c,0x303a6e824091b9,0xe80c6ec0c0300c,0x303a6f424091bc,0x300c0300c0300c,0x55c190640c6f80c,0x64190641906419,0x190641906419,0x709c1701bf00000,0x71c53719c5711c3,0x725c814c5314c53,0x14c5314c5372dca,0x14c5314c5373053,0x642e739cd0642e,0x5e02e5602e5b04f,0x6644f0b9860fc2e,0x340d6d42e68c2e,0xfc3f0340d035bf,0x7404f041cf13c0f,0x74dd20904f091d1,0x340d0340d0000d,0xfc3f7503f0000d,0x75dd6755cf13c3f,0x7640d0340d035d8,0xfc4f0fdda13c0d,0x340d0340d035db,0x1e80d7700d0340d,0x1e83f1e9791e821,0x1e83f0fc191e83f,0x1e9a41e9dd0fc19,0x380e7000e039b6,0xfc3f0fdd40fc0e,0x7783f0403f0fc3f,0x380e0382177c21,0xfc0f0fc0e7800e,0xfde10fc3f0fc3f,0x7883f0380e0380e,0xfc3f0903f0fc3f,0x380e000000380e,0xe14c0e0fc0e,0x39e30380e0380e,0xfc3f7903f0642c,0xfc0d0fc3f0642c,0x903f0fc3f0383f,0xf7943f0fc3f,0xf03c0f03c0f,0xfc2c5e82c5642c,0x6942c6683f0b03f,0x3dc103c0f6dc2c,0xfc3f0fc3f03c0f,0x7a5e879c3f7983f,0x7ac0f03c0f03dea,0xfc3f0fdec0fc0f,0x3c0f03c0f03c3f,0x1500f7b40f03c0f,0x15160085ef7b819,0x73c4f0383f0fc19,0x91f27c5f00840d,0x7d9f57d024085f3,0x41f804000041f7,0x100401004053,0x1517b1502115000,0x151a61504f1503f,0x401070810041b8,0xfc3f0fdcf13c10,0x85fa085f90fde6,0x41fb0401004010,0xfdfd13dfc0fc4f,0x40100401004010,0x6422041fe04010,0x5c83a06422801ff,0x624225f02256822,0x89a70902266c22,0x45c3044116e43a,0xe8130902404411,0xea030fe02805d0,0xea0781a058103f,0x441105208,0x14c118241104411,0x7e5e7779d500011,0xe8240902482824,0x82c110441104608,0xe824830240e811,0x4411044110460d,0x118381104411]) n36_cfg n36_l6 n36_len6 rfl (by decide +kernel)
def n36_d7_1 : List (List Nat) := [[w164,w217,w284,w335,w355,w363],[w24,w164,w217,w284,w335,w363],[w82,w164,w217,w284,w335,w363],[w9,w164,w217,w284,w335],[w164,w217,w280,w284,w335,w363],[w164,w217,w284,w335,w361,w363],[w29,w164,w217,w284,w335,w363],[w52,w164,w217,w284,w335,w363],[w16,w164,w217,w284,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_1 : LevelN true n36_T 7 n36_d7_1 :=
  levelStep_fast (nl := 230) (nx := n36_x6) (hintWords 1024 6 [0x628875f48708487,0x90870908767087,0x64870902406487,0x49c40481283c24,0x85e8085d604812,0x90240902482824,0x48120901409024,0x902404a1004812,0x848248442409024,0xfc24090240fc24,0x48120481284c24,0x48120482404c24,0x120481209012,0x48240481204800,0x90190a80004853,0xa8240921585024,0x44240901906424,0xfc240fc2409024,0x4c120902485824,0x4c5304c2404c00,0xa8000001304c13,0xa98b0a97e0a95b,0x902a090240a99d,0x4c137141304dba,0x91fa7a5df75c13,0x92170902409024,0x4e1804c1304c13,0x864240902409024,0x4c1304c1304c13,0x645c04c2404c13,0x645c5902186e1a,0x871f00841209024,0xea1e8743f0843f,0x87c140001404608,0x50140501414c14,0x5fc5c0845c00000,0x905c6785c6305c,0x51c6050140e85c,0x85ea085d805014,0x85c24090248203a,0x880140501405024,0x503a090240e814,0x50140501405014,0x888530d41488414,0x3514c53,0x14c5314c5314c53,0x5703588c5314c53,0x67c356343560035,0x781d96ec356a835,0x882188420b7edeb,0x5989c89e2689624,0x8a6280649c6049c,0xfc9c6544f0649c,0x271ab0909c13c9c,0x55c8054156f03a,0x8ae2a7404f05415,0x7684f7c04f8b62c,0x903a13dec0fc3f,0x5415054150e824,0xfc170902405624,0x5415000150603f,0xfc3f0001505415,0x543f0fc2409024,0x54150541505415,0x2ed672ec158b815,0xfcbb0fc3f2ed82,0x2ec242ec242eda0,0xfc192ec3f0fc19,0x58167241605a2f,0xfc3f0fc3f0fc16,0x90240920c091fc,0xfc3f0fe300fc24,0x581605a310fc3f,0x903f0fc1689416,0x603f0fc3f0fc3f,0xfc16058160583f,0x5816058160fc17,0x581605824,0x14c160fc1605816,0x8c824064a000016,0x9024064a009024,0x8d024090248cc24,0x583f0fc1509024,0x14c170901700017,0x5c1705c17,0xfca060ca05a0a0,0x90a06844f2818e,0x5c176f42428024,0xfc4f05c1705dca,0x90247f44f0fde1,0x5c1705c1709024,0xfc3f0902405e26,0x5c1705c240fc3f,0x901705c1705c17,0xfe350fc192cc17,0xfc3f0fc192cc3f,0xfe370fc3f0fe36,0x60150fc3f0583f,0x60180601806000,0x2cd842cd692cc00,0x2cc242cc3f2cc3f,0x601872c180603a,0xfc3f0fddb0fc18,0x864240920d0e83f,0x89c18060180603a,0xfc3f0fc3f0fc18,0x6018060180903f,0x62380601806018,0x1885314e3914c62,0x8e85314c5314c53,0x14c5314c53,0x189851896a18800,0x18824189a218990,0x839fe7b5e3771be,0x90248ba2109024,0x238]) n36_cfg n36_l6 n36_len6 rfl (by decide +kernel)
def n36_d7 : List (List Nat) := (n36_d7_0 ++ n36_d7_1)
theorem n36_l7 : LevelN true n36_T 7 n36_d7 := (LevelN_append n36_l7_0 n36_l7_1)
def n36_x7 := toC16 n36_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len7 : 21 = n36_d7.length := by decide +kernel
def n36_d8_0 : List (List Nat) := [[w164,w217,w284,w335,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l8_0 : LevelN true n36_T 8 n36_d8_0 :=
  levelStep_fast (nl := 21) (nx := n36_x7) (hintWords 512 7 [0x66ae19ab066aa19,0x15a0cd643358,0x57abb5c00000015b,0x163b1586c15f,0x59ecd65005900000,0x168,0x5a40000]) n36_cfg n36_l7 n36_len7 rfl (by decide +kernel)
def n36_d8 : List (List Nat) := n36_d8_0
theorem n36_l8 : LevelN true n36_T 8 n36_d8 := n36_l8_0
def n36_x8 := toC16 n36_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len8 : 1 = n36_d8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 9 :=
  lowSearch n36_B n36_l8 (by decide +kernel)

def n54_T : Nat := 0x80ff808585ff808
def n54_R : List Nat := [0,1,2,3,4,5]
def n54_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,4,12),(4,0,16),(5,20,52)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0xcccccccccccccccc,9,[0,2,3,4,5],false) :=
  mkSlice (w := 2) n54_B n36_B n36_L (by decide +kernel)
def n54_Z : List SliceD := [(0xcccccccccccccccc,9,[0,2,3,4,5],false)]
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n54_s0
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,4)]),(0,[]),(0,[(2,0,4)]),(0,[(3,0,4)]),(0,[(0,1,4)]),(0,[(2,1,4)]),(0,[(1,2,4)]),(0,[(2,2,4)]),(0,[(3,2,4)]),(0,[(0,3,4)]),(0,[(1,3,4)]),(0,[(2,3,4)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,0,4)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(1,1,4)]),(0,[(3,1,4)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(0,[(0,2,4)]),(0,[(3,3,4)])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[],[3,12,13,16,17,20,22,27,28,30,35,44,45,46,48,49],[0,1,2,4,6,7,9,10,21,23,24,25,26,29,31,52])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [8,0x1000,0x2000,0x10000,0x20000,0x100000,0x400000,0x8000000,0x10000000,0x40000000,0x800000000,0x100000000000,0x200000000000,0x400000000000,0x1000000000000,0x2000000000000]
def n54_QM : List Nat := [1,2,4,16,64,0x80,0x200,0x400,0x200000,0x800000,0x1000000,0x2000000,0x4000000,0x20000000,0x80000000,0x10000000000000]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 41 41 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_d9_0 : List (List Nat) := [[w164,w217,w284,w335,w363,w374]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l9_0 : LevelN true n54_T 9 n54_d9_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 64 10 [0x3ce34c041041041,0x185d65544d2450,0x410430c2080000,0x41041041041041,0x41041041041041,0x1207de75c6da641,0x9e69648e2145844,0x2892482071c6186,0x282cb2ca]) n54_cfg (LevelN_nil true n54_T 8) rfl rfl (by decide +kernel)
def n54_d9 : List (List Nat) := n54_d9_0
theorem n54_l9 : LevelN true n54_T 9 n54_d9 := n54_l9_0
def n54_x9 := toC16 n54_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len9 : 1 = n54_d9.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 10 :=
  lowSearch n54_B n54_l9 (by decide +kernel)


def raw : Nat := 17865788482029357047
def wit : Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [1, 0]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [12, 2]⟩, ⟨.or, [11, 9]⟩, ⟨.not, [14]⟩, ⟨.and, [13, 7]⟩, ⟨.or, [16, 15]⟩], 17⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 12 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 12 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n54_T) (V := 12) (p0 := 0) (p1 := 3) (p2 := 7) (p3 := 15)
    (by decide +kernel) (by decide +kernel) n54_B n54_L h hlt

end PEqualNP.Outside.V_meta_128027__k12

theorem PEqualNP.Outside.V_meta_128027__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17865788482029357047 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17865788482029357047 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128027__k12.upper, PEqualNP.Outside.V_meta_128027__k12.lower⟩
