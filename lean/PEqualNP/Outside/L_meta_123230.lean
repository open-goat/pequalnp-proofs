import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123230
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds
abbrev Row := Fin 64
abbrev Wire := Row → Bool
def bin (d a b : Nat) : Nat :=
  match d with
  | 0 => a &&& b
  | 1 => a ||| b
  | 2 => a ^^^ (a &&& b)
  | _ => b ^^^ (a &&& b)
def flipOp (d : Nat) : Nat :=
  match d with
  | 2 => 3
  | 3 => 2
  | _ => d
lemma bin_comm_flip (d : Nat) (hd : d < 4) (a b : Nat) : bin d a b = bin (flipOp d) b a := by
  interval_cases d <;> simp [bin, flipOp, Nat.and_comm, Nat.or_comm]
lemma flipOp_lt {d : Nat} (hd : d < 4) : flipOp d < 4 := by
  interval_cases d <;> decide
lemma testBit_bin (d a b r : Nat) :
    (bin d a b).testBit r =
      match d with
      | 0 => a.testBit r && b.testBit r
      | 1 => a.testBit r || b.testBit r
      | 2 => a.testBit r && !b.testBit r
      | _ => !a.testBit r && b.testBit r := by
  rcases d with _ | _ | _ | d <;>
    simp [bin, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] <;>
    cases a.testBit r <;> cases b.testBit r <;> rfl
lemma bin_lt (d a b : Nat) (ha : a < 2^64) (hb : b < 2^64) : bin d a b < 2^64 := by
  have h1 : ∀ x y : Nat, x < 2^64 → y < 2^64 → (x &&& y) < 2^64 := fun x y hx _ =>
    Nat.lt_of_le_of_lt Nat.and_le_left hx
  have h2 : ∀ x y : Nat, x < 2^64 → y < 2^64 → (x ||| y) < 2^64 := fun x y hx hy =>
    Nat.or_lt_two_pow hx hy
  have h3 : ∀ x y : Nat, x < 2^64 → y < 2^64 → (x ^^^ y) < 2^64 := fun x y hx hy =>
    Nat.xor_lt_two_pow hx hy
  rcases d with _ | _ | _ | d
  · exact h1 a b ha hb
  · exact h2 a b ha hb
  · exact h3 a (a &&& b) ha (h1 a b ha hb)
  · exact h3 b (a &&& b) hb (h1 a b ha hb)
def Live (T : Nat) : Nat → Finset Nat → Prop
  | 0, S => S = {T} ∧ T ≠ 0
  | k + 1, S => ∃ (U : Finset Nat) (a b d : Nat),
      d < 4 ∧ S = insert a (insert b U) ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live T k (insert (bin d a b) U)
lemma live_nonzero {T k S} (h : Live T k S) : ∀ a ∈ S, a ≠ 0 := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, hT⟩ := h; simpa using hT
  | succ k ih =>
    obtain ⟨U, a, b, d, _, rfl, ha, hb, _, _, tail⟩ := h
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hb
    exact ih tail x (Finset.mem_insert_of_mem hx)
lemma live_size {T k S} (h : Live T k S) : S.card ≤ k + 1 := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := h; simp
  | succ k ih =>
    obtain ⟨U, a, b, d, _, rfl, _, _, _, hf, tail⟩ := h
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    have ht := ih tail
    rw [Finset.card_insert_of_notMem hu] at ht
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    omega
lemma live_sep {T k S} (h : Live T k S) {r s : Nat} (hd : T.testBit r ≠ T.testBit s) :
    ∃ a ∈ S, a.testBit r ≠ a.testBit s := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := h; exact ⟨T, by simp, hd⟩
  | succ k ih =>
    obtain ⟨U, a, b, d, _, rfl, _, _, _, _, tail⟩ := h
    obtain ⟨v, hv, hvd⟩ := ih tail
    rcases Finset.mem_insert.mp hv with rfl | hv
    · by_cases ha : a.testBit r = a.testBit s
      · refine ⟨b, by simp, fun hb => hvd ?_⟩
        rw [testBit_bin, testBit_bin, ha, hb]
      · exact ⟨a, by simp, ha⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv), hvd⟩
abbrev SWire := Bool × Nat
def opIdx (s t : Bool) : Nat := if s then (if t then 1 else 3) else (if t then 2 else 0)
def reps (w : List SWire) : List Nat := w.map Prod.snd
def simple (w : List SWire) (z : Nat) : Prop := z = 0 ∨ z ∈ reps w
def priced (w : List SWire) (paid : Bool) (z : Nat) : Prop :=
  simple w z ∨ (paid = true ∧ ∃ d < 4, ∃ a ∈ reps w, ∃ b ∈ reps w, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ z = bin d a b)
lemma bin_eq_cases (d a b : Nat) (hd : d < 4) (h : a = 0 ∨ b = 0 ∨ a = b) :
    bin d a b = 0 ∨ bin d a b = a ∨ bin d a b = b := by
  rcases h with rfl | rfl | rfl <;> interval_cases d <;> simp [bin]
lemma opIdx_lt (s t : Bool) : opIdx s t < 4 := by cases s <;> cases t <;> decide
lemma made_priced (w : List SWire) (d : Nat) (a b : SWire) (hd : d < 4)
    (pa : simple w a.2) (pb : simple w b.2) : priced w true (bin d a.2 b.2) := by
  by_cases h : a.2 = 0 ∨ b.2 = 0 ∨ a.2 = b.2
  · rcases bin_eq_cases d a.2 b.2 hd h with e | e | e
    · exact Or.inl (Or.inl e)
    · rw [e]; exact Or.inl pa
    · rw [e]; exact Or.inl pb
  · push Not at h
    exact Or.inr ⟨rfl, d, hd, a.2, pa.resolve_left h.1, b.2, pb.resolve_left h.2.1, h.1, h.2.1, h.2.2, rfl⟩
lemma pull_live {T k S w z p} (h : Live T k S) (op : priced w p z)
    (sub : ∀ a ∈ S, a ∈ reps w ++ [z]) :
    ∃ l V, l ≤ k + p.toNat ∧ Live T l V ∧ ∀ a ∈ V, a ∈ reps w := by
  by_cases needed : z ∈ S
  · by_cases avail : z ∈ reps w
    · refine ⟨k, S, by omega, h, fun a ha => ?_⟩
      rcases (by simpa using sub a ha : a ∈ reps w ∨ a = z) with old | rfl
      · exact old
      · exact avail
    · rcases op with easy | ⟨rfl, d, hd, a, ha, b, hb, na, nb, ab, rfl⟩
      · rcases easy with rfl | hm
        · exact (live_nonzero h 0 needed rfl).elim
        · exact (avail hm).elim
      · let U := S.erase (bin d a b)
        have tail : Live T k (insert (bin d a b) U) := by
          simpa [U, Finset.insert_erase needed] using h
        have old (x : Nat) (hx : x ∈ U) : x ∈ reps w := by
          obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hx
          exact (by simpa using sub x mem : x ∈ reps w ∨ x = bin d a b).resolve_right ne
        have fresh : bin d a b ∉ insert a (insert b U) := by
          intro eq
          rcases Finset.mem_insert.mp eq with e | h'
          · exact avail (e.symm ▸ ha)
          rcases Finset.mem_insert.mp h' with e | u
          · exact avail (e.symm ▸ hb)
          · exact avail (old _ u)
        exact ⟨k + 1, insert a (insert b U), by simp,
          ⟨U, a, b, d, hd, rfl, na, nb, ab, fresh, tail⟩, by simpa using And.intro ha (And.intro hb old)⟩
  · exact ⟨k, S, by omega, h, fun a ha => (by simpa [show a ≠ z from fun e => needed (e ▸ ha)] using sub a ha)⟩
def invW (a : Wire) : Wire := fun r => !(a r)
def comb2 (isOr : Bool) (a b : Wire) : Wire :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb4 (d : Nat) (a b : Wire) : Wire :=
  match d with
  | 0 => comb2 false a b
  | 1 => comb2 true a b
  | 2 => comb2 false a (invW b)
  | _ => comb2 false (invW a) b
def Constant (a : Wire) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def wcost (a : Wire) : Nat := by classical exact if Constant a then 1 else 0
noncomputable def wmass (xs : List Wire) : Nat := (xs.map wcost).sum
def Avail (pool : List Wire) (v : Wire) : Prop := v ∈ pool ∨ Constant v ∨ invW v ∈ pool
def Supply (pool xs : List Wire) : Prop := ∀ a ∈ xs, Avail pool a
def Reach (roots : List Wire) : Nat → List Wire → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List Wire) (a b : Wire),
      Reach roots p bank ∧ Avail bank a ∧ Avail bank b ∧ c = comb2 op a b :: bank
def kept {α : Type} (save : Bool) (x : α) (xs : List α) : List α := if save then x :: xs else xs
def Run (goal : Wire) : Nat → List Wire → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire) (rest : List Wire),
      op < 4 ∧ (a :: b :: rest).Perm zs ∧ Run goal s (comb4 op a b :: kept ka a (kept kb b rest))
lemma invW_inv (a : Wire) : invW (invW a) = a := by funext r; simp [invW]
lemma invW_const {a : Wire} (h : Constant a) : Constant (invW a) := by
  obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
lemma wcost_inv (a : Wire) : wcost (invW a) = wcost a := by
  have h : Constant (invW a) ↔ Constant a := ⟨fun hc => invW_inv a ▸ invW_const hc, invW_const⟩
  by_cases hc : Constant a
  · simp [wcost, hc, h.mpr hc]
  · simp [wcost, hc, mt h.mp hc]
lemma avail_inv {bank : List Wire} {a : Wire} (h : Avail bank a) : Avail bank (invW a) := by
  rcases h with h | h | h
  · exact Or.inr (Or.inr (by rwa [invW_inv]))
  · exact Or.inr (Or.inl (invW_const h))
  · exact Or.inl h
lemma avail_cons {bank : List Wire} {v : Wire} (w : Wire) (h : Avail bank v) : Avail (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (List.mem_cons_of_mem _))
lemma from_const (op : Bool) {a b : Wire} {bank : List Wire} (h : Constant a ∨ Constant b)
    (ha : Avail bank a) (hb : Avail bank b) : Avail bank (comb2 op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> cases op <;> cases v
  · exact Or.inr (Or.inl ⟨false, funext fun _ => by simp [comb2]⟩)
  · simpa [comb2] using hb
  · simpa [comb2] using hb
  · exact Or.inr (Or.inl ⟨true, funext fun _ => by simp [comb2]⟩)
  · exact Or.inr (Or.inl ⟨false, funext fun _ => by simp [comb2]⟩)
  · simpa [comb2] using ha
  · simpa [comb2] using ha
  · exact Or.inr (Or.inl ⟨true, funext fun _ => by simp [comb2]⟩)
lemma both_const (op : Bool) {a b : Wire} (ha : Constant a) (hb : Constant b) :
    Constant (comb2 op a b) := by
  obtain ⟨v, rfl⟩ := ha; obtain ⟨w, rfl⟩ := hb; cases op <;> exact ⟨_, rfl⟩
lemma extend_comb (roots : List Wire) {p bank a b} (d : Nat) (hd : d < 4)
    (hp : Reach roots p bank) (ha : Avail bank a) (hb : Avail bank b) :
    ∃ q next, Reach roots q next ∧ Avail next (comb4 d a b) ∧
      (∀ v, Avail bank v → Avail next v) ∧ q + wcost a + wcost b ≤ p + 1 + wcost (comb4 d a b) := by
  have hprep : ∃ op x y, comb4 d a b = comb2 op x y ∧ Avail bank x ∧ Avail bank y ∧
      wcost x = wcost a ∧ wcost y = wcost b := by
    interval_cases d
    · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
    · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
    · exact ⟨false, a, invW b, rfl, ha, avail_inv hb, rfl, wcost_inv b⟩
    · exact ⟨false, invW a, b, rfl, avail_inv ha, hb, wcost_inv a, rfl⟩
  obtain ⟨op, x, y, eq, hx, hy, cx, cy⟩ := hprep
  rw [eq, ← cx, ← cy]
  classical
  by_cases c : Constant x ∨ Constant y
  · refine ⟨p, bank, hp, from_const op c hx hy, fun _ h => h, ?_⟩
    by_cases hcx : Constant x <;> by_cases hcy : Constant y
    · simp [wcost, hcx, hcy, both_const op hcx hcy]
    · simp [wcost, hcx, hcy]
    · simp [wcost, hcx, hcy]
    · exact (c.elim hcx hcy).elim
  · have hcx : ¬Constant x := fun h => c (Or.inl h)
    have hcy : ¬Constant y := fun h => c (Or.inr h)
    exact ⟨p + 1, _, ⟨op, bank, x, y, hp, hx, hy, rfl⟩, Or.inl (by simp),
      fun _ h => avail_cons _ h, by simp [wcost, hcx, hcy]⟩
lemma wmass_kept (a : Wire) (xs : List Wire) (k : Bool) : wmass xs ≤ wmass (kept k a xs) := by
  cases k <;> simp [kept, wmass]
lemma contraction {goal : Wire} (nc : ¬Constant goal) {s ws} (h : Run goal s ws)
    (roots : List Wire) {p bank} (hp : Reach roots p bank) (hs : Supply bank ws) :
    ∃ q next, Reach roots q next ∧ Avail next goal ∧ q + wmass ws ≤ p + s := by
  classical
  induction s generalizing ws p bank with
  | zero =>
    have hmem : goal ∈ ws := h.mem_iff.mp (by simp)
    have hlen : wmass ws = wcost goal := by
      have := (h.map wcost).sum_eq
      simpa [wmass] using this.symm
    exact ⟨p, bank, hp, hs goal hmem, by simp [hlen, wcost, nc]⟩
  | succ s ih =>
    obtain ⟨op, ka, kb, a, b, rest, hd, perm, tail⟩ := h
    have hsa : Avail bank a := hs a (perm.mem_iff.mp (by simp))
    have hsb : Avail bank b := hs b (perm.mem_iff.mp (by simp))
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp hsa hsb
    have ht : Supply T (comb4 op a b :: kept ka a (kept kb b rest)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hz
      · apply inc; apply hs; apply perm.mem_iff.mp
        cases ka <;> cases kb <;> simp [kept] at hv ⊢ <;> tauto
    obtain ⟨q, W, hW, hv, hl⟩ := ih tail hT ht
    have hm1 := wmass_kept a (kept kb b rest) ka
    have hm2 := wmass_kept b rest kb
    have hp_eq : wmass ws = wcost a + wcost b + wmass rest := by
      have := (perm.map wcost).sum_eq
      simpa [wmass, Nat.add_assoc] using this.symm
    have hcons : wmass (comb4 op a b :: kept ka a (kept kb b rest)) =
        wcost (comb4 op a b) + wmass (kept ka a (kept kb b rest)) := rfl
    rw [hcons] at hl
    exact ⟨q, W, hW, hv, by omega⟩
def restrictW (f : Row → Row) (a : Wire) : Wire := fun r => a (f r)
lemma restrict_run (f : Row → Row) {goal s ws} (h : Run goal s ws) :
    Run (restrictW f goal) s (ws.map (restrictW f)) := by
  induction s generalizing ws with
  | zero => exact h.map _
  | succ s ih =>
    obtain ⟨op, ka, kb, a, b, rest, hd, perm, tail⟩ := h
    have htail := ih tail
    have hk : ∀ (k : Bool) (x : Wire) (l : List Wire),
        (kept k x l).map (restrictW f) = kept k (restrictW f x) (l.map (restrictW f)) := by
      intro k x l; cases k <;> rfl
    have hc : restrictW f (comb4 op a b) = comb4 op (restrictW f a) (restrictW f b) := by
      funext r; rcases op with _ | _ | _ | op <;> rfl
    simp only [List.map_cons, hk, hc] at htail
    exact ⟨op, ka, kb, restrictW f a, restrictW f b, rest.map (restrictW f), hd,
      by simpa using perm.map (restrictW f), htail⟩
def obs (a : Nat) : Wire := fun r => a.testBit r.val
lemma obs_bin (d a b : Nat) : obs (bin d a b) = comb4 d (obs a) (obs b) := by
  funext r
  simp only [obs, testBit_bin, comb4, comb2, invW]
  rcases d with _ | _ | _ | d <;> rfl
lemma kept_nodup {α : Type} (c : Bool) (x : α) (l : List α) (hl : l.Nodup) (hx : x ∉ l) :
    (kept c x l).Nodup := by
  cases c <;> simp [kept, hl, hx]
lemma live_to_run {T k S} (h : Live T k S) (v : List Nat) (nd : v.Nodup) (eqv : v.toFinset = S) :
    Run (obs T) k (v.map obs) := by
  classical
  induction k generalizing S v with
  | zero =>
    obtain ⟨rfl, _⟩ := h
    have hp : [T].Perm v := List.perm_of_nodup_nodup_toFinset_eq (by simp) nd (by simp [eqv])
    exact hp.map obs
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, fresh, tail⟩ := h
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tl := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm : mid.Nodup := kept_nodup kb b rest hr br
    have am : a ∉ mid := by cases hkb : kb <;> simp [mid, kept, hkb, hab, ar]
    have ntl : tl.Nodup := kept_nodup ka a mid bm am
    have htl : tl.toFinset = U := by
      have kf (c : Bool) (x : Nat) (l : List Nat) : (kept c x l).toFinset = if c then insert x l.toFinset else l.toFinset := by
        cases c <;> simp [kept]
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kf, kf, er]
      ext j
      by_cases ha' : a ∈ U <;> by_cases hb' : b ∈ U <;> by_cases ja : j = a <;> by_cases jb : j = b <;>
        simp_all [ka, kb]
    have hf : bin d a b ∉ tl := fun hm =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (htl ▸ List.mem_toFinset.mpr hm)))
    have prog := ih tail (bin d a b :: tl) (List.nodup_cons.mpr ⟨hf, ntl⟩) (by simp [htl])
    have hk : ∀ (c : Bool) (x : Nat) (l : List Nat), (kept c x l).map obs = kept c (obs x) (l.map obs) := by
      intro c x l; cases c <;> rfl
    change Run (obs T) k ((bin d a b :: kept ka a (kept kb b rest)).map obs) at prog
    rw [List.map_cons, hk, hk, obs_bin] at prog
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab, ar, br, hr]) nd
      ext j
      by_cases ja : j = a <;> by_cases jb : j = b <;> simp_all
    exact ⟨d, ka, kb, obs a, obs b, rest.map obs, hd, by simpa using perm.map obs, prog⟩
def normPack (f : Wire) : Nat :=
  ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => f r != f 0))).cast List.length_ofFn).toNat
lemma testBit_normPack (f : Wire) (r : Nat) :
    (normPack f).testBit r = if h : r < 64 then (f ⟨r, h⟩ != f 0) else false := by
  change ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => f r != f 0))).cast List.length_ofFn).getLsbD r = _
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases h : r < 64 <;> simp [h]
lemma normPack_eq_of_obs {a : Nat} (ha : a < 2^64) (h0 : a.testBit 0 = false) :
    normPack (obs a) = a := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [testBit_normPack]
  by_cases hr : r < 64
  · simp [hr, obs, h0]
  · simp only [hr, dite_false]
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))).symm
lemma normPack_inv (f : Wire) : normPack (invW f) = normPack f := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [testBit_normPack, testBit_normPack]
  by_cases hr : r < 64
  · simp only [hr, dite_true, invW]
    cases f ⟨r, hr⟩ <;> cases f 0 <;> rfl
  · simp [hr]
lemma normPack_const {f : Wire} (h : Constant f) : normPack f = 0 := by
  obtain ⟨b, rfl⟩ := h
  apply Nat.eq_of_testBit_eq
  intro r
  rw [testBit_normPack]
  by_cases hr : r < 64 <;> simp [hr]
lemma normPack_comb2 (op : Bool) (a b : Wire) :
    ∃ d < 4, normPack (comb2 op a b) = bin d (normPack a) (normPack b) := by
  refine ⟨opIdx (if op then !(a 0) else a 0) (if op then !(b 0) else b 0), opIdx_lt _ _, ?_⟩
  apply Nat.eq_of_testBit_eq
  intro r
  rw [testBit_normPack, testBit_bin, testBit_normPack, testBit_normPack]
  by_cases hr : r < 64
  · simp only [hr, dite_true]
    cases op <;> cases ha0 : a 0 <;> cases hb0 : b 0 <;>
      cases har : a ⟨r, hr⟩ <;> cases hbr : b ⟨r, hr⟩ <;>
      simp [comb2, opIdx, ha0, hb0, har, hbr]
  · simp only [hr, dite_false]
    rcases opIdx _ _ with _ | _ | _ | d <;> rfl
lemma avail_normPack {bank : List Wire} {v : Wire} (h : Avail bank v) :
    normPack v = 0 ∨ normPack v ∈ bank.map normPack := by
  rcases h with hm | hc | hi
  · exact Or.inr (List.mem_map_of_mem hm)
  · exact Or.inl (normPack_const hc)
  · exact Or.inr (by rw [← normPack_inv v]; exact List.mem_map_of_mem hi)
lemma reach_to_live_sub {roots : List Wire} {p bank} (h : Reach roots p bank)
    {T k S} (run : Live T k S) (sub : ∀ a ∈ S, a ∈ bank.map normPack) :
    ∃ l V, l ≤ p + k ∧ Live T l V ∧ ∀ a ∈ V, a ∈ roots.map normPack := by
  induction p generalizing bank k S with
  | zero =>
    rcases h with rfl
    exact ⟨k, S, by omega, run, sub⟩
  | succ p ih =>
    obtain ⟨op, prev, a, b, hr, ha, hb, rfl⟩ := h
    obtain ⟨d, hd, eq⟩ := normPack_comb2 op a b
    let w := prev.map (fun f => (false, normPack f))
    have hreps : reps w = prev.map normPack := by simp [w, reps, List.map_map, Function.comp_def]
    have hp : priced w true (normPack (comb2 op a b)) := by
      rw [eq]
      exact made_priced w d (false, normPack a) (false, normPack b) hd
        (by simpa [simple, hreps] using avail_normPack ha)
        (by simpa [simple, hreps] using avail_normPack hb)
    have hsub' : ∀ x ∈ S, x ∈ reps w ++ [normPack (comb2 op a b)] := by
      intro x hx
      rcases List.mem_cons.mp (sub x hx) with rfl | hm
      · simp
      · simp [hreps, hm]
    obtain ⟨k', S', hk', run', sub'⟩ := pull_live run hp hsub'
    obtain ⟨l, V, hl, run'', sub''⟩ := ih hr run' (by simpa [hreps] using sub')
    simp only [Bool.toNat_true] at hk'
    exact ⟨l, V, by omega, run'', sub''⟩
def Lower (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, Reach (roots.map obs) p bank → Avail bank (obs T) → L ≤ p
def Impossible (T : Nat) (cap : Nat) (S : Finset Nat) : Prop :=
  ∀ k ≤ cap, ¬Live T k S
def Essential (T : Nat) (roots : List Nat) (a : Nat) : Prop :=
  ∃ r s : Row, T.testBit r.val ≠ T.testBit s.val ∧ ∀ v ∈ roots, v ≠ a → v.testBit r.val = v.testBit s.val
lemma raw_required {T k S} (h : Live T k S) (roots : List Nat) (a : Nat)
    (sub : ∀ v ∈ S, v ∈ roots) (he : Essential T roots a) : a ∈ S := by
  obtain ⟨r, s, hd, hiso⟩ := he
  obtain ⟨v, hv, hvd⟩ := live_sep h hd
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact (hvd (hiso v (sub v hv) veq)).elim
lemma lower_of_impossible {roots : List Nat} {T L : Nat}
    (hT0 : T ≠ 0) (hTlt : T < 2^64) (hTb0 : T.testBit 0 = false)
    (hR : ∀ a ∈ roots, a < 2^64 ∧ a.testBit 0 = false)
    (ess : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible T L roots.toFinset) : Lower roots T (L + 1) := by
  intro p bank hr ha
  have hnormT : normPack (obs T) = T := normPack_eq_of_obs hTlt hTb0
  have hnz : normPack (obs T) ≠ 0 := by rwa [hnormT]
  have hm : T ∈ bank.map normPack := by
    have h1 := (avail_normPack ha).resolve_left hnz
    rwa [hnormT] at h1
  obtain ⟨k, S, hk, run, sub⟩ := reach_to_live_sub hr (T := T) (k := 0) (S := {T}) ⟨rfl, hT0⟩ (by simpa using hm)
  have hmap : (roots.map obs).map normPack = roots := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id roots]
    apply List.map_congr_left
    intro a ha'
    exact normPack_eq_of_obs (hR a ha').1 (hR a ha').2
  rw [hmap] at sub
  have heq : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    exact ⟨fun ha' => raw_required run roots a sub (ess a ha'), sub a⟩
  by_contra! small
  exact noRun k (by omega) (heq.symm ▸ run)
lemma obs_not_const {T : Nat} (hT0 : T ≠ 0) (hTlt : T < 2^64) (hTb0 : T.testBit 0 = false) :
    ¬Constant (obs T) := by
  intro hc
  have h := normPack_const hc
  rw [normPack_eq_of_obs hTlt hTb0] at h
  exact hT0 h
def Slice (raw : List Nat) (T d : Nat) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Nat),
    (∀ r : Row, d.testBit (f r).val = true) ∧
    (∀ a ∈ raw, Avail (roots.map obs) (restrictW f (obs a))) ∧
    ¬Constant (restrictW f (obs T)) ∧
    ∀ p bank, Reach (roots.map obs) p bank → Avail bank (restrictW f (obs T)) → L ≤ p
def isConstM (d a : Nat) : Bool := (a &&& d == 0) || (a &&& d == d)
def availM (d : Nat) (pm : List Nat) (a : Nat) : Bool :=
  let m := a &&& d
  m == 0 || m == d || pm.contains m || pm.contains (d ^^^ m)
lemma masked_eq_obs {f : Row → Row} {d a b : Nat} (dom : ∀ r : Row, d.testBit (f r).val = true)
    (eq : (a &&& d) = (b &&& d)) : restrictW f (obs a) = restrictW f (obs b) := by
  funext r
  have h := congrArg (fun x => x.testBit (f r).val) eq
  simpa [restrictW, obs, Nat.testBit_and, dom r] using h
lemma masked_zero_obs {f : Row → Row} {d a : Nat} (dom : ∀ r : Row, d.testBit (f r).val = true)
    (eq : (a &&& d) = 0) : restrictW f (obs a) = fun _ => false := by
  funext r
  have h := congrArg (fun x => x.testBit (f r).val) eq
  simpa [restrictW, obs, Nat.testBit_and, dom r] using h
lemma masked_one_obs {f : Row → Row} {d a : Nat} (dom : ∀ r : Row, d.testBit (f r).val = true)
    (eq : (a &&& d) = d) : restrictW f (obs a) = fun _ => true := by
  funext r
  have h := congrArg (fun x => x.testBit (f r).val) eq
  simpa [restrictW, obs, Nat.testBit_and, dom r] using h
lemma masked_comp_obs {f : Row → Row} {d a b : Nat} (dom : ∀ r : Row, d.testBit (f r).val = true)
    (eq : (a &&& d) = (d ^^^ (b &&& d))) : restrictW f (obs a) = invW (restrictW f (obs b)) := by
  funext r
  have h := congrArg (fun x => x.testBit (f r).val) eq
  simp only [Nat.testBit_and, Nat.testBit_xor, dom r, Bool.and_true] at h
  simp only [restrictW, obs, invW, h]
  cases b.testBit (f r).val <;> rfl
def poolSupply (f : Row → Row) (bank : List Wire) (pool : List Nat) : Prop :=
  ∀ a ∈ pool, Avail bank (restrictW f (obs a))
lemma availM_sound {f : Row → Row} {d a : Nat} {bank : List Wire} {pool : List Nat}
    (dom : ∀ r : Row, d.testBit (f r).val = true)
    (hs : poolSupply f bank pool)
    (ok : availM d (pool.map (· &&& d)) a = true) :
    Avail bank (restrictW f (obs a)) := by
  simp only [availM, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq, List.mem_map] at ok
  rcases ok with ((h0 | h1) | ⟨v, hv, he⟩) | ⟨v, hv, he⟩
  · exact Or.inr (Or.inl ⟨false, masked_zero_obs dom h0⟩)
  · exact Or.inr (Or.inl ⟨true, masked_one_obs dom h1⟩)
  · exact (masked_eq_obs dom he.symm) ▸ hs v hv
  · have hinv := avail_inv (hs v hv)
    have hcomp : restrictW f (obs a) = invW (restrictW f (obs v)) := by
      have hx : (a &&& d) = d ^^^ (v &&& d) := by
        have := congrArg (d ^^^ ·) he
        simpa [Nat.xor_assoc, Nat.xor_comm, Nat.xor_self] using this.symm
      exact masked_comp_obs dom hx
    exact hcomp ▸ hinv
abbrev Choice := Nat × Nat × Nat
def choiceVal (c : Choice) : Nat := bin c.1 c.2.1 c.2.2
def choiceOK (d : Nat) (pm : List Nat) (c : Choice) : Bool :=
  decide (c.1 < 4) && availM d pm c.2.1 && availM d pm c.2.2
def makePool (d : Nat) (pool : List Nat) : List Choice → Option (List Nat)
  | [] => some pool
  | c :: cs => if choiceOK d (pool.map (· &&& d)) c then makePool d (choiceVal c :: pool) cs else none
lemma pay_choice {f : Row → Row} {d : Nat} {roots bank q} {pool : List Nat}
    (dom : ∀ r : Row, d.testBit (f r).val = true)
    (hp : Reach roots q bank) (hs : poolSupply f bank pool)
    (c : Choice) (valid : choiceOK d (pool.map (· &&& d)) c = true) :
    ∃ next, Reach roots (q + 1) next ∧ poolSupply f next (choiceVal c :: pool) := by
  simp only [choiceOK, Bool.and_eq_true, decide_eq_true_eq] at valid
  have ha := availM_sound dom hs valid.1.2
  have hb := availM_sound dom hs valid.2
  have hprep : ∃ op x y, comb4 c.1 (restrictW f (obs c.2.1)) (restrictW f (obs c.2.2)) = comb2 op x y ∧
      Avail bank x ∧ Avail bank y := by
    have hd := valid.1.1
    interval_cases c.1
    · exact ⟨false, _, _, rfl, ha, hb⟩
    · exact ⟨true, _, _, rfl, ha, hb⟩
    · exact ⟨false, _, _, rfl, ha, avail_inv hb⟩
    · exact ⟨false, _, _, rfl, avail_inv ha, hb⟩
  obtain ⟨op, x, y, eq, hx, hy⟩ := hprep
  refine ⟨comb2 op x y :: bank, ⟨op, bank, x, y, hp, hx, hy, rfl⟩, fun v hv => ?_⟩
  rcases List.mem_cons.mp hv with rfl | hv
  · have hcv : restrictW f (obs (choiceVal c)) = comb2 op x y := by
      rw [← eq]; funext r; simp only [choiceVal, restrictW, obs, testBit_bin, comb4, comb2, invW]
      rcases c.1 with _ | _ | _ | d' <;> rfl
    exact hcv ▸ Or.inl (by simp)
  · exact avail_cons _ (hs v hv)
lemma makePool_sound {d : Nat} {f : Row → Row} (dom : ∀ r : Row, d.testBit (f r).val = true)
    {roots bank q pool} (hp : Reach roots q bank) (hs : poolSupply f bank pool)
    (cs : List Choice) {res} (ok : makePool d pool cs = some res) :
    ∃ next, Reach roots (q + cs.length) next ∧ poolSupply f next res := by
  induction cs generalizing bank q pool with
  | nil => cases ok; exact ⟨bank, hp, hs⟩
  | cons c cs ih =>
    simp only [makePool] at ok
    split at ok
    next h =>
      obtain ⟨next, hr, sh⟩ := pay_choice dom hp hs c h
      obtain ⟨out, hr', sh'⟩ := ih hr sh ok
      exact ⟨out, by simpa [Nat.add_assoc, Nat.add_comm 1] using hr', sh'⟩
    next => contradiction
lemma count_constM {d : Nat} {f : Row → Row} (dom : ∀ r : Row, d.testBit (f r).val = true)
    (ws : List Nat) : ws.countP (isConstM d) ≤ wmass ((ws.map obs).map (restrictW f)) := by
  classical
  induction ws with
  | nil => simp [wmass]
  | cons a ws ih =>
    simp only [List.countP_cons, List.map_cons, wmass, List.sum_cons] at ih ⊢
    cases h : isConstM d a
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      exact ih.trans (Nat.le_add_left _ _)
    · have hc : Constant (restrictW f (obs a)) := by
        simp only [isConstM, Bool.or_eq_true, beq_iff_eq] at h
        rcases h with h0 | h1
        · exact ⟨false, masked_zero_obs dom h0⟩
        · exact ⟨true, masked_one_obs dom h1⟩
      simp only [ite_true, wcost, hc]
      omega
structure BoundPool where
  dom : Nat
  lb : Nat
  paid : Nat
  wires : List Nat
  pm : List Nat
def ValidPool (_raw : List Nat) (T : Nat) (c : BoundPool) : Prop :=
  c.pm = c.wires.map (· &&& c.dom) ∧
  ∃ (f : Row → Row) (roots : List Nat) (bank : List Wire),
    (∀ r : Row, c.dom.testBit (f r).val = true) ∧ ¬Constant (restrictW f (obs T)) ∧
    (∀ q ws, Reach (roots.map obs) q ws → Avail ws (restrictW f (obs T)) → c.lb ≤ q) ∧
    Reach (roots.map obs) c.paid bank ∧ poolSupply f bank c.wires
def materialize (raw : List Nat) (cs : List Choice) (d lb : Nat) : Option BoundPool :=
  (makePool d raw cs).map fun pool => ⟨d, lb, cs.length, pool, pool.map (· &&& d)⟩
lemma materialize_sound {raw T d L cs c} (sl : Slice raw T d L)
    (h : materialize raw cs d L = some c) : ValidPool raw T c := by
  unfold materialize at h
  cases he : makePool d raw cs with
  | none => simp [he] at h
  | some pool =>
    simp only [he, Option.map_some, Option.some.injEq] at h
    subst c
    obtain ⟨f, roots, dom, base, nc, lo⟩ := sl
    obtain ⟨bank, hr, hs⟩ := makePool_sound dom (show Reach (roots.map obs) 0 (roots.map obs) from rfl) base cs he
    exact ⟨rfl, f, roots, bank, dom, nc, lo, by simpa using hr, hs⟩
def scalarPoolCut (c : BoundPool) (k : Nat) (rest : List Nat) (op : Choice) : Bool :=
  let z := choiceVal op
  let extra := !(availM c.dom c.pm z)
  decide (k + c.paid + extra.toNat < c.lb + (z :: rest).countP (isConstM c.dom)) &&
    rest.all (availM c.dom c.pm) && (!extra || choiceOK c.dom c.pm op)
lemma scalarPoolCut_sound {raw T c} (valid : ValidPool raw T c) {k rest op}
    (nd : (choiceVal op :: rest).Nodup) (cut : scalarPoolCut c k rest op = true) :
    Impossible T k (choiceVal op :: rest).toFinset := by
  obtain ⟨hpm, f, roots, bank, dom, nc, lo, hp, hs⟩ := valid
  simp only [scalarPoolCut, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at cut
  intro t ht run
  have finish (n : Nat) (out : List Wire) (hr : Reach (roots.map obs) n out)
      (hsup : poolSupply f out (choiceVal op :: rest))
      (hle : n = c.paid + (!(availM c.dom c.pm (choiceVal op))).toNat) : False := by
    have hcov : Supply out (((choiceVal op :: rest).map obs).map (restrictW f)) := by
      intro v hv
      obtain ⟨_, hm, rfl⟩ := List.mem_map.mp hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
      exact hsup a ha
    obtain ⟨q, next, hq, hav, hbound⟩ :=
      contraction nc (restrict_run f (live_to_run run (choiceVal op :: rest) nd rfl)) (roots.map obs) hr hcov
    have hlo := lo q next hq hav
    have hcm := count_constM dom (choiceVal op :: rest)
    have hineq := cut.1.1
    omega
  cases hav : availM c.dom c.pm (choiceVal op) with
  | true =>
    apply finish c.paid bank hp _ (by simp [hav])
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact availM_sound dom hs (hpm ▸ hav)
    · exact availM_sound dom hs (hpm ▸ cut.1.2 a ha)
  | false =>
    have hok : choiceOK c.dom (c.wires.map (· &&& c.dom)) op = true := by
      have h2 := cut.2
      simp only [hav, Bool.not_false, Bool.not_true, Bool.false_eq_true, false_or] at h2
      exact hpm ▸ h2
    obtain ⟨out, hr, hc⟩ := pay_choice dom hp hs op hok
    apply finish (c.paid + 1) out hr _ (by simp [hav])
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hc (choiceVal op) (by simp)
    · have hpt : poolSupply f out c.wires := fun v hv => hc v (List.mem_cons_of_mem _ hv)
      exact availM_sound dom hpt (hpm ▸ cut.1.2 a ha)
def fixRow (z o : Nat) (r : Row) : Row :=
  ⟨((r.val &&& (63 ^^^ z)) ||| o) % 64, Nat.mod_lt _ (by decide)⟩
def renameW (f : Row → Row) (a : Nat) : Nat :=
  ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => a.testBit (f r).val))).cast List.length_ofFn).toNat
lemma testBit_renameW (f : Row → Row) (a : Nat) (r : Row) :
    (renameW f a).testBit r.val = a.testBit (f r).val := by
  change ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => a.testBit (f r).val))).cast List.length_ofFn).getLsbD r.val = _
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
lemma renameW_lt (f : Row → Row) (a : Nat) : renameW f a < 2^64 :=
  ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => a.testBit (f r).val))).cast List.length_ofFn).isLt
lemma obs_renameW (f : Row → Row) (a : Nat) : obs (renameW f a) = restrictW f (obs a) := by
  funext r; exact testBit_renameW f a r
lemma renameW_bin (f : Row → Row) (d a b : Nat) :
    renameW f (bin d a b) = bin d (renameW f a) (renameW f b) := by
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases hr : r < 64
  · rw [testBit_renameW f _ ⟨r, hr⟩, testBit_bin, testBit_bin, testBit_renameW f _ ⟨r, hr⟩, testBit_renameW f _ ⟨r, hr⟩]
  · have hlt (x : Nat) : (renameW f x).testBit r = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt f x) (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hlt, testBit_bin, hlt, hlt]
    rcases d with _ | _ | _ | d <;> rfl
lemma renameW_zero (f : Row → Row) : renameW f 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < 64
  · simpa using testBit_renameW f 0 ⟨r, hr⟩
  · rw [Nat.zero_testBit]
    exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt f 0) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 64 ≤ r)))
lemma renameW_inj (f : Row → Row) (onto : Function.Surjective f) {a b : Nat}
    (ha : a < 2^64) (hb : b < 2^64) (eq : renameW f a = renameW f b) : a = b := by
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < 64
  · obtain ⟨q, hq⟩ := onto ⟨r, hr⟩
    have h := congrArg (fun x => x.testBit q.val) eq
    rw [testBit_renameW, testBit_renameW, hq] at h
    exact h
  · have hge : 64 ≤ r := by omega
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0 < 2) hge)),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide : 0 < 2) hge))]
lemma live_renameW {T k S} (h : Live T k S) (hS : ∀ a ∈ S, a < 2^64) (f : Row → Row)
    (onto : Function.Surjective f) : Live (renameW f T) k (S.image (renameW f)) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hT⟩ := h
    have hTlt : T < 2^64 := hS T (by simp)
    refine ⟨by simp, fun hz => hT (renameW_inj f onto hTlt (by decide) (hz.trans (renameW_zero f).symm))⟩
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, fresh, tail⟩ := h
    have halt : a < 2^64 := hS a (by simp)
    have hblt : b < 2^64 := hS b (by simp)
    have hUlt : ∀ x ∈ U, x < 2^64 := fun x hx => hS x (by simp [hx])
    have hzlt : bin d a b < 2^64 := bin_lt d a b halt hblt
    have htail_lt : ∀ x ∈ insert (bin d a b) U, x < 2^64 := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx; exact hzlt; exact hUlt x hx
    have nr := ih tail htail_lt
    simp only [Finset.image_insert, renameW_bin] at nr ⊢
    refine ⟨U.image (renameW f), renameW f a, renameW f b, d, hd, rfl,
      fun hz => ha (renameW_inj f onto halt (by decide) (hz.trans (renameW_zero f).symm)),
      fun hz => hb (renameW_inj f onto hblt (by decide) (hz.trans (renameW_zero f).symm)),
      fun heq => hab (renameW_inj f onto halt hblt heq), ?_, nr⟩
    intro hm
    rw [← renameW_bin] at hm
    rcases Finset.mem_insert.mp hm with heq | hm
    · exact fresh (by rw [renameW_inj f onto hzlt halt heq]; simp)
    rcases Finset.mem_insert.mp hm with heq | hm
    · exact fresh (by rw [renameW_inj f onto hzlt hblt heq]; simp)
    obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hm
    exact fresh (by rw [renameW_inj f onto hzlt (hUlt x hx) heq.symm]; simp [hx])
lemma wmass_append (a b : List Wire) : wmass (a ++ b) = wmass a + wmass b := by simp [wmass]
lemma wmass_consts (xs : List Wire) (hc : ∀ x ∈ xs, Constant x) : wmass xs = xs.length := by
  classical
  induction xs with
  | nil => simp [wmass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [wmass, List.map_cons, List.sum_cons, List.length_cons, wcost, ha, ite_true]
    have := ih (fun x hx => hc x (by simp [hx]))
    simp only [wmass] at this
    omega
lemma lower_slice {roots other : List Nat} {T G : Nat}
    (hT0 : T ≠ 0) (hTlt : T < 2^64) (hTb0 : T.testBit 0 = false)
    (hR : ∀ a ∈ roots, a < 2^64 ∧ a.testBit 0 = false)
    (hG0 : G ≠ 0) (hGlt : G < 2^64) (hGb0 : G.testBit 0 = false)
    (f : Row → Row) (eq : renameW f T = G)
    (covered : ∀ a ∈ roots, Avail (other.map obs) (restrictW f (obs a)))
    (singles : Finset Nat) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (restrictW f (obs a)))
    (L : Nat) (prior : Lower other G L) : Lower roots T (L + singles.card) := by
  classical
  intro p bank hr ha
  have hnormT : normPack (obs T) = T := normPack_eq_of_obs hTlt hTb0
  have hm : T ∈ bank.map normPack := by
    have h1 := (avail_normPack ha).resolve_left (by rwa [hnormT])
    rwa [hnormT] at h1
  obtain ⟨k, S, hk, run, sub⟩ := reach_to_live_sub hr (T := T) (k := 0) (S := {T}) ⟨rfl, hT0⟩ (by simpa using hm)
  have hmap : (roots.map obs).map normPack = roots := by
    rw [List.map_map]; conv_rhs => rw [← List.map_id roots]
    exact List.map_congr_left fun a ha' => normPack_eq_of_obs (hR a ha').1 (hR a ha').2
  rw [hmap] at sub
  have subS : singles ⊆ S := fun a hs => raw_required run roots a sub (necessary a hs)
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front, List.nodup_append]
    refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun a ha b hb he => ?_⟩
    subst b; exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset = S := by ext a; simp [front, Finset.union_sdiff_of_subset subS]
  have gc : restrictW f (obs T) = obs G := (obs_renameW f T).symm.trans (congrArg obs eq)
  have hsup : Supply (other.map obs) ((front.map obs).map (restrictW f)) := by
    intro v hv
    obtain ⟨_, hm', rfl⟩ := List.mem_map.mp hv
    obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hm'
    exact covered a (sub a (fe ▸ List.mem_toFinset.mpr ha'))
  obtain ⟨q, next, hq, hav, hbound⟩ :=
    contraction (gc ▸ obs_not_const hG0 hGlt hGb0) (restrict_run f (live_to_run run front nd fe))
      (other.map obs) (show Reach (other.map obs) 0 (other.map obs) from rfl) hsup
  have hlo := prior q next hq (gc ▸ hav)
  have hmass : singles.card ≤ wmass ((front.map obs).map (restrictW f)) := by
    simp only [front, List.map_append, wmass_append]
    let xs := (singles.toList.map obs).map (restrictW f)
    have hc : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_, hm', rfl⟩ := List.mem_map.mp hv
      obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hm'
      exact constant a (Finset.mem_toList.mp ha')
    have hlen := wmass_consts xs hc
    simp only [xs, List.length_map, Finset.length_toList] at hlen
    change singles.card ≤ wmass xs + _
    rw [← hlen]
    exact Nat.le_add_right _ _
  have := hbound
  omega
def VAR (i : Nat) : Nat :=
  match i with
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | 5 => 0xffffffff00000000
  | _ => 0
def ALL64 : Nat := 0xffffffffffffffff
def swapRow (i j : Nat) (r : Row) : Row :=
  let bi := r.val.testBit i
  let bj := r.val.testBit j
  if bi == bj then r
  else ⟨(r.val ^^^ (1 <<< i) ^^^ (1 <<< j)) % 64, Nat.mod_lt _ (by decide)⟩
def swapWord (i j : Nat) (w : Nat) : Nat :=
  let a := VAR i
  let b := VAR j
  let m10 := a ^^^ (a &&& b)
  let m01 := b ^^^ (a &&& b)
  let msame := ALL64 ^^^ (m10 ||| m01)
  let d := (1 <<< j) - (1 <<< i)
  (w &&& msame) ||| ((w &&& m10) <<< d) ||| ((w &&& m01) >>> d)
def permRow (swaps : List (Nat × Nat)) (r : Row) : Row :=
  swaps.foldl (fun x p => swapRow p.1 p.2 x) r
def permWord (swaps : List (Nat × Nat)) (w : Nat) : Nat :=
  swaps.foldr (fun p x => swapWord p.1 p.2 x) w
lemma swapRow_invol_all : ∀ i : Fin 6, ∀ j : Fin 6, ∀ r : Row, swapRow i.val j.val (swapRow i.val j.val r) = r := by
  decide +kernel
lemma swapRow_invol (i j : Nat) (hi : i < 6) (hj : j < 6) (r : Row) :
    swapRow i j (swapRow i j r) = r := swapRow_invol_all ⟨i, hi⟩ ⟨j, hj⟩ r
lemma swapSpec_all : ∀ i : Fin 6, ∀ j : Fin 6, i.val < j.val → ∀ r : Row,
      let a := VAR i.val; let b := VAR j.val
      let m10 := a ^^^ (a &&& b); let m01 := b ^^^ (a &&& b); let msame := ALL64 ^^^ (m10 ||| m01)
      let d := (1 <<< j.val) - (1 <<< i.val)
      (msame.testBit r.val = true → (swapRow i.val j.val r).val = r.val ∧ (d ≤ r.val → m10.testBit (r.val - d) = false) ∧ m01.testBit (r.val + d) = false) ∧
      (msame.testBit r.val = false →
        (d ≤ r.val ∧ m10.testBit (r.val - d) = true ∧ (swapRow i.val j.val r).val = r.val - d ∧ m01.testBit (r.val + d) = false) ∨
        ((d ≤ r.val → m10.testBit (r.val - d) = false) ∧ m01.testBit (r.val + d) = true ∧ (swapRow i.val j.val r).val = r.val + d)) := by
  decide +kernel
lemma swapWord_testBit (i j : Nat) (hij : i < j) (hj : j < 6) (w : Nat) (hw : w < 2^64) (r : Row) :
    (swapWord i j w).testBit r.val = w.testBit (swapRow i j r).val := by
  have hi : i < 6 := by omega
  have hspec : ∀ r : Row,
      let a := VAR i; let b := VAR j
      let m10 := a ^^^ (a &&& b); let m01 := b ^^^ (a &&& b); let msame := ALL64 ^^^ (m10 ||| m01)
      let d := (1 <<< j) - (1 <<< i)
      (msame.testBit r.val = true → (swapRow i j r).val = r.val ∧ (d ≤ r.val → m10.testBit (r.val - d) = false) ∧ m01.testBit (r.val + d) = false) ∧
      (msame.testBit r.val = false →
        (d ≤ r.val ∧ m10.testBit (r.val - d) = true ∧ (swapRow i j r).val = r.val - d ∧ m01.testBit (r.val + d) = false) ∨
        ((d ≤ r.val → m10.testBit (r.val - d) = false) ∧ m01.testBit (r.val + d) = true ∧ (swapRow i j r).val = r.val + d)) := by
    exact fun r => swapSpec_all ⟨i, hi⟩ ⟨j, hj⟩ hij r
  have hr := hspec r
  simp only [swapWord, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.add_comm]
  cases hms : (ALL64 ^^^ (VAR i ^^^ (VAR i &&& VAR j) ||| (VAR j ^^^ (VAR i &&& VAR j)))).testBit r.val with
  | true =>
    obtain ⟨heq, h10, h01⟩ := hr.1 hms
    rw [heq]
    by_cases hd : (1 <<< j) - (1 <<< i) ≤ r.val
    · simp [hd, h10 hd, h01]
    · simp [hd, h01]
  | false =>
    rcases hr.2 hms with ⟨hd, h10, heq, h01⟩ | ⟨h10, h01, heq⟩
    · simp [hd, h10, heq, h01]
    · by_cases hd : (1 <<< j) - (1 <<< i) ≤ r.val
      · simp [hd, h10 hd, h01, heq]
      · simp [hd, h01, heq]
lemma swapWord_lt_aux : ∀ i : Fin 6, ∀ j : Fin 6, i.val < j.val →
    (ALL64 ^^^ (VAR i.val ^^^ (VAR i.val &&& VAR j.val) ||| (VAR j.val ^^^ (VAR i.val &&& VAR j.val)))) < 2^64 ∧
    ((VAR i.val ^^^ (VAR i.val &&& VAR j.val)) <<< ((1 <<< j.val) - (1 <<< i.val))) < 2^64 ∧
    ((VAR j.val ^^^ (VAR i.val &&& VAR j.val)) >>> ((1 <<< j.val) - (1 <<< i.val))) < 2^64 := by
  decide +kernel
lemma swapWord_lt (i j : Nat) (hij : i < j) (hj : j < 6) (w : Nat) : swapWord i j w < 2^64 := by
  have hi : i < 6 := by omega
  have hall := swapWord_lt_aux ⟨i, hi⟩ ⟨j, hj⟩ hij
  have h1 : (ALL64 ^^^ (VAR i ^^^ (VAR i &&& VAR j) ||| (VAR j ^^^ (VAR i &&& VAR j)))) < 2^64 := hall.1
  have h2 : ((VAR i ^^^ (VAR i &&& VAR j)) <<< ((1 <<< j) - (1 <<< i))) < 2^64 := hall.2.1
  have h3 : ((VAR j ^^^ (VAR i &&& VAR j)) >>> ((1 <<< j) - (1 <<< i))) < 2^64 := hall.2.2
  unfold swapWord
  have e1 : (w &&& (ALL64 ^^^ (VAR i ^^^ (VAR i &&& VAR j) ||| (VAR j ^^^ (VAR i &&& VAR j))))) < 2^64 :=
    Nat.lt_of_le_of_lt Nat.and_le_right h1
  have e2 : ((w &&& (VAR i ^^^ (VAR i &&& VAR j))) <<< ((1 <<< j) - (1 <<< i))) < 2^64 := by
    have hle : (w &&& (VAR i ^^^ (VAR i &&& VAR j))) ≤ (VAR i ^^^ (VAR i &&& VAR j)) := Nat.and_le_right
    calc ((w &&& (VAR i ^^^ (VAR i &&& VAR j))) <<< ((1 <<< j) - (1 <<< i)))
        = (w &&& (VAR i ^^^ (VAR i &&& VAR j))) * 2 ^ ((1 <<< j) - (1 <<< i)) := Nat.shiftLeft_eq _ _
      _ ≤ (VAR i ^^^ (VAR i &&& VAR j)) * 2 ^ ((1 <<< j) - (1 <<< i)) := Nat.mul_le_mul_right _ hle
      _ = ((VAR i ^^^ (VAR i &&& VAR j)) <<< ((1 <<< j) - (1 <<< i))) := (Nat.shiftLeft_eq _ _).symm
      _ < 2^64 := h2
  have e3 : ((w &&& (VAR j ^^^ (VAR i &&& VAR j))) >>> ((1 <<< j) - (1 <<< i))) < 2^64 := by
    have hle : (w &&& (VAR j ^^^ (VAR i &&& VAR j))) ≤ (VAR j ^^^ (VAR i &&& VAR j)) := Nat.and_le_right
    calc ((w &&& (VAR j ^^^ (VAR i &&& VAR j))) >>> ((1 <<< j) - (1 <<< i)))
        = (w &&& (VAR j ^^^ (VAR i &&& VAR j))) / 2 ^ ((1 <<< j) - (1 <<< i)) := Nat.shiftRight_eq_div_pow _ _
      _ ≤ (VAR j ^^^ (VAR i &&& VAR j)) / 2 ^ ((1 <<< j) - (1 <<< i)) := Nat.div_le_div_right hle
      _ = ((VAR j ^^^ (VAR i &&& VAR j)) >>> ((1 <<< j) - (1 <<< i))) := (Nat.shiftRight_eq_div_pow _ _).symm
      _ < 2^64 := h3
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow e1 e2) e3
lemma swapWord_eq_renameW (i j : Nat) (hij : i < j) (hj : j < 6) (w : Nat) (hw : w < 2^64) :
    swapWord i j w = renameW (swapRow i j) w := by
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < 64
  · rw [swapWord_testBit i j hij hj w hw ⟨r, hr⟩, ← testBit_renameW (swapRow i j) w ⟨r, hr⟩]
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (swapWord_lt i j hij hj w) (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ w) (Nat.pow_le_pow_right (by decide) (by omega)))]
def swapsValid (swaps : List (Nat × Nat)) : Bool :=
  swaps.all fun p => decide (p.1 < p.2) && decide (p.2 < 6)
lemma permWord_eq_renameW (swaps : List (Nat × Nat)) (hv : swapsValid swaps = true)
    (w : Nat) (hw : w < 2^64) : permWord swaps w = renameW (permRow swaps) w := by
  induction swaps generalizing w with
  | nil =>
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hr : r < 64
    · exact (testBit_renameW (permRow []) w ⟨r, hr⟩).symm
    · rw [show permWord [] w = w from rfl,
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ w) (Nat.pow_le_pow_right (by decide) (by omega)))]
  | cons p ps ih =>
    simp only [swapsValid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
    have ihw := ih hv.2 w hw
    have hlt : permWord ps w < 2^64 := ihw ▸ renameW_lt _ w
    change swapWord p.1 p.2 (permWord ps w) = renameW (permRow (p :: ps)) w
    rw [swapWord_eq_renameW p.1 p.2 hv.1.1 hv.1.2 _ hlt, ihw]
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hr : r < 64
    · rw [testBit_renameW _ _ ⟨r, hr⟩, testBit_renameW _ _ (swapRow p.1 p.2 ⟨r, hr⟩), testBit_renameW _ _ ⟨r, hr⟩]
      rfl
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ _) (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ _) (Nat.pow_le_pow_right (by decide) (by omega)))]
lemma permRow_surj (swaps : List (Nat × Nat)) (hv : swapsValid swaps = true) :
    Function.Surjective (permRow swaps) := by
  induction swaps with
  | nil => intro r; exact ⟨r, rfl⟩
  | cons p ps ih =>
    simp only [swapsValid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
    intro r
    obtain ⟨q, hq⟩ := ih hv.2 r
    refine ⟨swapRow p.1 p.2 q, ?_⟩
    change permRow ps (swapRow p.1 p.2 (swapRow p.1 p.2 q)) = r
    rw [swapRow_invol p.1 p.2 (by omega) hv.1.2, hq]
lemma permRow_rev_cancel (swaps : List (Nat × Nat)) (hv : swapsValid swaps = true) (r : Row) :
    permRow swaps.reverse (permRow swaps r) = r := by
  induction swaps generalizing r with
  | nil => rfl
  | cons p ps ih =>
    simp only [swapsValid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
    have h1 : permRow (p :: ps).reverse (permRow (p :: ps) r) =
        swapRow p.1 p.2 (permRow ps.reverse (permRow ps (swapRow p.1 p.2 r))) := by
      simp [permRow, List.reverse_cons, List.foldl_append]
    rw [h1, ih hv.2, swapRow_invol p.1 p.2 (by omega) hv.1.2]
lemma rotate_impossible {T n : Nat} {ws : List Nat} (hi : Impossible T n ws.toFinset)
    (swaps : List (Nat × Nat)) (hv : swapsValid swaps = true)
    (hT : T < 2^64) (hfix : permWord swaps T = T)
    (hw : ∀ a ∈ ws, a < 2^64) :
    Impossible T n (ws.map (permWord swaps)).toFinset := by
  intro k hk run
  have hr : ∀ a ∈ (ws.map (permWord swaps)).toFinset, a < 2^64 := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    rw [permWord_eq_renameW swaps hv x (hw x hx)]
    exact renameW_lt _ x
  have hvr : swapsValid swaps.reverse = true := by
    simp only [swapsValid, List.all_reverse]; exact hv
  have hinv_row2 : ∀ r : Row, permRow swaps (permRow swaps.reverse r) = r := by
    intro r; simpa using permRow_rev_cancel swaps.reverse hvr r
  have hinv_word : ∀ x : Nat, x < 2^64 → renameW (permRow swaps.reverse) (permWord swaps x) = x := by
    intro x hx
    rw [permWord_eq_renameW swaps hv x hx]
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hrr : r < 64
    · rw [testBit_renameW _ _ ⟨r, hrr⟩, testBit_renameW, hinv_row2]
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ _) (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))]
  have run' := live_renameW run hr (permRow swaps.reverse) (permRow_surj swaps.reverse hvr)
  have hT' : renameW (permRow swaps.reverse) T = T := by
    conv_lhs => rw [← hfix]
    exact hinv_word T hT
  have hS' : (ws.map (permWord swaps)).toFinset.image (renameW (permRow swaps.reverse)) = ws.toFinset := by
    ext a
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rwa [hinv_word x (hw x hx)]
    · intro ha
      exact ⟨permWord swaps a, ⟨a, ha, rfl⟩, hinv_word a (hw a ha)⟩
  rw [hT', hS'] at run'
  exact hi k hk run'
abbrev Decor := Nat × Nat × Nat
def dbin (d : Nat) (x y : Decor) : Decor := (bin d x.1 y.1, bin d x.2.1 y.2.1, bin d x.2.2 y.2.2)
def dsep (x : Decor) : Nat := x.2.1 ^^^ x.2.2
def projBits (rows : List Nat) (w : Nat) : Nat :=
  rows.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0
lemma testBit_projBits (rows : List Nat) (w i : Nat) :
    (projBits rows w).testBit i = match rows[i]? with | none => false | some r => w.testBit r := by
  induction rows generalizing i with
  | nil => simp [projBits]
  | cons r rs ih =>
    simp only [projBits, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Nat.not_le.mpr (by decide : 0 < 1)]
      cases w.testBit r <;> rfl
    | succ i =>
      simp only [List.getElem?_cons_succ, Nat.le_add_left, decide_true, Bool.true_and, Nat.add_sub_cancel]
      have h0 : (if w.testBit r then (1 : Nat) else 0).testBit (i + 1) = false := by
        cases w.testBit r
        · simp
        · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ i + 1)))
      rw [h0, Bool.or_false]
      exact ih i
lemma projBits_bin (rows : List Nat) (d a b : Nat) :
    projBits rows (bin d a b) = bin d (projBits rows a) (projBits rows b) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_projBits, testBit_bin, testBit_projBits, testBit_projBits]
  cases rows[i]? with
  | none => rcases d with _ | _ | _ | d <;> rfl
  | some r => exact testBit_bin d a b r
def faithful (pos neg : List Nat) (x : Decor) : Prop :=
  x.2.1 = projBits pos x.1 ∧ x.2.2 = projBits neg x.1
lemma faithful_bin {pos neg x y} (d : Nat) (hx : faithful pos neg x) (hy : faithful pos neg y) :
    faithful pos neg (dbin d x y) :=
  ⟨by rw [dbin, hx.1, hy.1, projBits_bin], by rw [dbin, hx.2, hy.2, projBits_bin]⟩
def goodPairs (T : Nat) (pos neg : List Nat) : Prop :=
  pos.length = neg.length ∧ ∀ i < pos.length,
    T.testBit (pos.getD i 0) = true ∧ T.testBit (neg.getD i 0) = false
def fullMask (n : Nat) : Nat := (1 <<< n) - 1
abbrev Cov := Nat × Nat × Nat
def addCov (z : Nat) (c : Cov) : Cov :=
  (z ||| c.1, (z ^^^ (z &&& c.1)) ||| (c.2.1 ^^^ (c.2.1 &&& z)),
   (z &&& c.2.1) ||| (c.2.2 ^^^ (c.2.2 &&& z)))
def coverage (v : List Decor) : Cov := v.foldr (fun a c => addCov (dsep a) c) (0, 0, 0)
def takeOne (c : Cov) (a : Nat) : Nat := c.1 ^^^ (c.1 &&& (c.2.1 &&& a))
def takeTwo (c : Cov) (a b : Nat) : Nat :=
  c.1 ^^^ (c.1 &&& ((c.2.1 &&& (a ||| b)) ||| (c.2.2 &&& (a &&& b))))
lemma cov_one (c : Cov) (a : Nat) : takeOne (addCov a c) a = c.1 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [takeOne, addCov, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit i <;> cases c.1.testBit i <;> cases c.2.1.testBit i <;> rfl
lemma cov_two (c : Cov) (a b : Nat) : takeTwo (addCov a (addCov b c)) a b = c.1 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [takeTwo, addCov, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.1.testBit i <;>
    cases c.2.1.testBit i <;> cases c.2.2.testBit i <;> rfl
lemma addCov_swap (c : Cov) (a b : Nat) : addCov a (addCov b c) = addCov b (addCov a c) := by
  apply Prod.ext
  · apply Nat.eq_of_testBit_eq; intro i
    simp only [addCov, Nat.testBit_or]; cases a.testBit i <;> cases b.testBit i <;> rfl
  · apply Prod.ext <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
      simp only [addCov, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor] <;>
      cases a.testBit i <;> cases b.testBit i <;> cases c.1.testBit i <;>
      cases c.2.1.testBit i <;> cases c.2.2.testBit i <;> rfl
lemma cov_perm {l r : List Decor} (h : l.Perm r) : coverage l = coverage r := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (addCov (dsep a)) ih
  | swap _ _ _ => exact addCov_swap _ _ _
  | trans _ _ h1 h2 => exact h1.trans h2
def delOne (ws : List Decor) (a : Decor) (k : Bool) : List Decor := if k then ws else ws.erase a
def delTwo (ws : List Decor) (a b : Decor) (ka kb : Bool) : List Decor := delOne (delOne ws a ka) b kb
def restCov (c : Cov) (a b : Nat) (ka kb : Bool) : Nat :=
  if ka then (if kb then c.1 else takeOne c b) else if kb then takeOne c a else takeTwo c a b
lemma cov_delOne {ws : List Decor} (a : Decor) (ha : a ∈ ws) (k : Bool) :
    (coverage (delOne ws a k)).1 = if k then (coverage ws).1 else takeOne (coverage ws) (dsep a) := by
  cases k
  · change (coverage (ws.erase a)).1 = _
    rw [cov_perm (List.perm_cons_erase ha)]
    exact (cov_one _ _).symm
  · rfl
lemma cov_delTwo {ws : List Decor} (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws) (ne : a ≠ b) (ka kb : Bool) :
    (coverage (delTwo ws a b ka kb)).1 = restCov (coverage ws) (dsep a) (dsep b) ka kb := by
  cases ka <;> cases kb
  · have hbm : b ∈ ws.erase a := (List.mem_erase_of_ne ne.symm).mpr hb
    have hp : ws.Perm (a :: b :: (ws.erase a).erase b) :=
      (List.perm_cons_erase ha).trans (List.Perm.cons _ (List.perm_cons_erase hbm))
    change (coverage ((ws.erase a).erase b)).1 = takeTwo (coverage ws) _ _
    rw [cov_perm hp]
    exact (cov_two _ _ _).symm
  · exact cov_delOne a ha false
  · exact cov_delOne b hb false
  · rfl
lemma cov_testBit (ws : List Decor) (i : Nat) :
    (coverage ws).1.testBit i = true ↔ ∃ x ∈ ws, (dsep x).testBit i = true := by
  induction ws with
  | nil => simp [coverage]
  | cons a ws ih =>
    change (dsep a ||| (coverage ws).1).testBit i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih]
    simp
lemma cov_required {T k pos neg} {ws : List Decor}
    (gp : goodPairs T pos neg) (hf : ∀ x ∈ ws, faithful pos neg x)
    (h : Live T k (ws.map Prod.fst).toFinset) :
    ((coverage ws).1 &&& fullMask pos.length) = fullMask pos.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and]
  have hfm : (fullMask pos.length).testBit i = decide (i < pos.length) := by
    simp [fullMask, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < pos.length
  · have ⟨hp, hn⟩ := gp.2 i hi
    have hsep : T.testBit (pos.getD i 0) ≠ T.testBit (neg.getD i 0) := by rw [hp, hn]; decide
    obtain ⟨v, hv, hvd⟩ := live_sep h hsep
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have hfx := hf x hx
    have hpi : pos[i]? = some (pos.getD i 0) := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    have hni : neg[i]? = some (neg.getD i 0) := by
      have hi' : i < neg.length := gp.1 ▸ hi
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    have hbit : (dsep x).testBit i = true := by
      simp only [dsep, Nat.testBit_xor, hfx.1, hfx.2, testBit_projBits, hpi, hni]
      have h12 : x.1.testBit (pos.getD i 0) ≠ x.1.testBit (neg.getD i 0) := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
        exact hvd
      cases h1 : x.1.testBit (pos.getD i 0) <;> cases h2 : x.1.testBit (neg.getD i 0)
      · exact absurd (h1.trans h2.symm) h12
      · rfl
      · rfl
      · exact absurd (h1.trans h2.symm) h12
    have hc := (cov_testBit ws i).mpr ⟨x, hx, hbit⟩
    simp [hfm, hi, hc]
  · simp [hfm, hi]
def insertNat (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: insertNat a bs
def sortNats : List Nat → List Nat
  | [] => []
  | a :: bs => insertNat a (sortNats bs)
lemma insertNat_perm (a : Nat) (l : List Nat) : (insertNat a l).Perm (a :: l) := by
  induction l with
  | nil => exact .refl _
  | cons b bs ih =>
    by_cases h : a ≤ b
    · simp [insertNat, h]
    · exact by simpa [insertNat, h] using (List.Perm.cons b ih).trans (.swap a b bs)
lemma sortNats_perm (l : List Nat) : (sortNats l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons a bs ih => exact (insertNat_perm a (sortNats bs)).trans (.cons a ih)
lemma sortNats_toFinset (l : List Nat) : (sortNats l).toFinset = l.toFinset := by
  ext x; simpa only [List.mem_toFinset] using (sortNats_perm l).mem_iff
def childTwo (ws : List Nat) (a b d : Nat) (ka kb : Bool) : List Nat :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
lemma erase_toFinset {l : List Nat} (nd : l.Nodup) (a : Nat) :
    (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp [nd.mem_erase_iff]
lemma keep_back (a b : Nat) (U : Finset Nat) (hab : a ≠ b) (ka kb : Bool) (hka : ka = decide (a ∈ U)) (hkb : kb = decide (b ∈ U)) :
    (if ka = true then insert a (if kb = true then insert b (((insert a (insert b U)).erase a).erase b) else ((insert a (insert b U)).erase a).erase b)
      else (if kb = true then insert b (((insert a (insert b U)).erase a).erase b) else ((insert a (insert b U)).erase a).erase b)) = U := by
  subst hka hkb
  ext j
  by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> by_cases hja : j = a <;> by_cases hjb : j = b <;>
    simp [ha, hb, hja, hjb, hab, hab.symm, Finset.mem_erase, Finset.mem_insert]
lemma enum_step {T cap : Nat} {ws : List Nat} (nd : ws.Nodup) (out : T ∉ ws)
    (stepOK : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d < 4, ∀ ka kb : Bool,
      a ≠ b → bin d a b ≠ 0 → bin d a b ∉ ws → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible T cap ws.toFinset := by
  classical
  intro k hk h
  cases k with
  | zero =>
    obtain ⟨hS, _⟩ := h
    exact out (List.mem_toFinset.mp (hS ▸ Finset.mem_singleton_self T))
  | succ k =>
    obtain ⟨U, a, b, d, hd, he, _, _, hab, hf, tail⟩ := h
    have am : a ∈ ws := List.mem_toFinset.mp (he ▸ Finset.mem_insert_self a _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
    have fresh : bin d a b ∉ ws := fun hm => hf (he ▸ List.mem_toFinset.mpr hm)
    have hnz : bin d a b ≠ 0 := live_nonzero tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b from rfl, erase_toFinset (nd.erase _) b, erase_toFinset nd a]
    have kf (c : Bool) (x : Nat) (l : List Nat) : (kept c x l).toFinset = if c then insert x l.toFinset else l.toFinset := by
      cases c <;> simp [kept]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kf, kf, er, he]
      exact keep_back a b U hab ka kb rfl rfl
    have rn : rest.Nodup := (nd.erase _).erase _
    have ar : a ∉ rest := fun h => nd.not_mem_erase (List.mem_of_mem_erase h)
    have br : b ∉ rest := (nd.erase a).not_mem_erase
    have nk := kept_nodup kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept, ar, hab]
    have ndc : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr hm))),
        kept_nodup ka a _ nk ax⟩
    have eqc : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; simp [ke]
    have sc := live_size tail
    have hlen : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [← List.toFinset_card_of_nodup ndc, eqc]; omega
    exact stepOK a am b bm d hd ka kb hab hnz fresh hlen k (by omega) (eqc.symm ▸ tail)
lemma delOne_sub (ws : List Decor) (a : Decor) (k : Bool) : (delOne ws a k).Sublist ws := by
  cases k; exact List.erase_sublist; exact List.Sublist.refl _
lemma delTwo_sub (ws : List Decor) (a b : Decor) (ka kb : Bool) : (delTwo ws a b ka kb).Sublist ws :=
  (delOne_sub _ _ _).trans (delOne_sub _ _ _)
lemma delTwo_len (ws : List Decor) (a b : Decor) (ka kb : Bool) (ha : a ∈ ws) (hb : b ∈ ws) (ne : a ≠ b) :
    (delTwo ws a b ka kb).length = ws.length - (if ka then 0 else 1) - (if kb then 0 else 1) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne ne.symm).mpr hb
  cases ka <;> cases kb <;> simp [delTwo, delOne, List.length_erase_of_mem ha, List.length_erase_of_mem hb, List.length_erase_of_mem hm]
lemma unique_fst {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a ∈ ws) (hb : b ∈ ws) (eq : a.1 = b.1) : a = b := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact (hn (eq ▸ List.mem_map_of_mem hb')).elim
    · exact (hn (eq.symm ▸ List.mem_map_of_mem ha')).elim
    · exact ih ht ha' hb'
lemma del_iff_aux (v x y z : Nat) (L : List Nat) (ka kb : Bool) (hva : v = x → v ∈ L) (hvb : v = y → v ∈ L) (hab : v = x → v = y → False) :
    (v = z ∨ v ∈ L ∧ (v ≠ x ∨ ka = true) ∧ (v ≠ y ∨ kb = true)) ↔
      (v = z ∨ v = x ∧ ka = true ∨ v = y ∧ kb = true ∨ v ≠ y ∧ v ≠ x ∧ v ∈ L) := by
  constructor
  · rintro (h | ⟨hq, h1, h2⟩)
    · exact Or.inl h
    · right
      by_cases hA : v = x
      · exact Or.inl ⟨hA, h1.resolve_left (not_not.mpr hA)⟩
      · by_cases hB : v = y
        · exact Or.inr (Or.inl ⟨hB, h2.resolve_left (not_not.mpr hB)⟩)
        · exact Or.inr (Or.inr ⟨hB, hA, hq⟩)
  · rintro (h | ⟨hA, hk⟩ | ⟨hB, hk⟩ | ⟨hB, hA, hq⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hva hA, Or.inr hk, Or.inl (fun hB => hab hA hB)⟩
    · exact Or.inr ⟨hvb hB, Or.inl (fun hA => hab hA hB), Or.inr hk⟩
    · exact Or.inr ⟨hq, Or.inl hA, Or.inl hB⟩
lemma delTwo_map_toFinset {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a ∈ ws) (hb : b ∈ ws) (ne : a.1 ≠ b.1) (d : Nat) (ka kb : Bool) :
    ((dbin d a b).1 :: (delTwo ws a b ka kb).map Prod.fst).toFinset =
      (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
  have wn : ws.Nodup := nd.of_map
  have dn : (delOne ws a ka).Nodup := wn.sublist (delOne_sub ws a ka)
  have m1 (l : List Decor) (hl : l.Nodup) (x y : Decor) (c : Bool) :
      y ∈ delOne l x c ↔ y ∈ l ∧ (y ≠ x ∨ c = true) := by
    cases c <;> simp [delOne, hl.mem_erase_iff, and_comm]
  have km (v : Nat) : v ∈ (delTwo ws a b ka kb).map Prod.fst ↔
      v ∈ ws.map Prod.fst ∧ (v ≠ a.1 ∨ ka = true) ∧ (v ≠ b.1 ∨ kb = true) := by
    simp only [delTwo, List.mem_map, m1 _ wn, m1 _ dn]
    constructor
    · rintro ⟨w, ⟨⟨hw, h1⟩, h2⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, h1.imp (fun h e => h (unique_fst nd hw ha e)) id,
        h2.imp (fun h e => h (unique_fst nd hw hb e)) id⟩
    · rintro ⟨⟨w, hw, rfl⟩, h1, h2⟩
      exact ⟨w, ⟨⟨hw, h1.imp (fun h e => h (congrArg Prod.fst e)) id⟩,
        h2.imp (fun h e => h (congrArg Prod.fst e)) id⟩, rfl⟩
  have av := List.mem_map_of_mem (f := Prod.fst) ha
  have bv := List.mem_map_of_mem (f := Prod.fst) hb
  have hkeep (c : Bool) (x : Nat) (l : List Nat) (v : Nat) : v ∈ kept c x l ↔ (v = x ∧ c = true) ∨ v ∈ l := by
    cases c <;> simp [kept]
  ext v
  simp only [childTwo, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, km, hkeep,
    (nd.erase _).mem_erase_iff, nd.mem_erase_iff, dbin]
  exact del_iff_aux v a.1 b.1 (bin d a.1 b.1) (ws.map Prod.fst) ka kb (fun h => by rw [h]; exact av) (fun h => by rw [h]; exact bv)
    (fun h1 h2 => ne (h1.symm.trans h2))
lemma childTwo_swap (v : List Nat) (nd : v.Nodup) (a b : Nat) (d : Nat) (hd : d < 4) (ka kb : Bool) :
    (childTwo v a b d ka kb).toFinset = (childTwo v b a (flipOp d) kb ka).toFinset := by
  have hkeep (c : Bool) (x : Nat) (l : List Nat) (y : Nat) : y ∈ kept c x l ↔ (y = x ∧ c = true) ∨ y ∈ l := by
    cases c <;> simp [kept]
  ext x
  simp only [childTwo, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, hkeep,
    (nd.erase _).mem_erase_iff, nd.mem_erase_iff, bin_comm_flip d hd a b]
  tauto
def varsOf (m : Nat) : List Nat :=
  (List.range 6).filterMap fun i => if m.testBit i then some (VAR i) else none
def subcube (z o : Nat) : Nat :=
  (List.range 64).foldr (fun r acc =>
    if (r &&& z == 0) && (r &&& o == o) then acc ||| (1 <<< r) else acc) 0
def fixWord (z o w : Nat) : Nat :=
  (List.range 64).foldr (fun r acc =>
    let fr := ((r &&& (63 ^^^ z)) ||| o) % 64
    if w.testBit fr then acc ||| (1 <<< r) else acc) 0
lemma testBit_foldr_bits (p : Nat → Bool) (l : List Nat) (r : Nat) :
    (l.foldr (fun i acc => if p i then acc ||| (1 <<< i) else acc) 0).testBit r =
      (decide (r ∈ l) && p r) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    by_cases hpa : p a = true
    · simp only [hpa, ite_true, Nat.testBit_or, ih, Nat.testBit_shiftLeft]
      by_cases hra : r = a
      · subst hra; simp [hpa]
      · have h1 : (decide (a ≤ r) && (1 : Nat).testBit (r - a)) = false := by
          by_cases hle : a ≤ r
          · have hpos : r - a ≠ 0 := by omega
            simp only [hle, decide_true, Bool.true_and]
            exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ r - a)))
          · simp [hle]
        simp [h1, hra]
    · have hpf : p a = false := Bool.eq_false_iff.mpr hpa
      simp only [hpf, Bool.false_eq_true, ite_false, ih]
      by_cases hra : r = a
      · subst hra; simp [hpf]
      · simp [hra]
lemma fixWord_eq_renameW (z o w : Nat) : fixWord z o w = renameW (fixRow z o) w := by
  apply Nat.eq_of_testBit_eq; intro r
  unfold fixWord
  rw [testBit_foldr_bits]
  by_cases hr : r < 64
  · rw [testBit_renameW (fixRow z o) w ⟨r, hr⟩]
    simp [hr, fixRow]
  · simp only [List.mem_range, hr, decide_false, Bool.false_and]
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ w) (Nat.pow_le_pow_right (by decide) (by omega)))).symm
lemma subcube_fixRow (z o : Nat) (hz : z < 64) (ho : o < 64) (hzo : (z &&& o) = 0) (r : Row) :
    (subcube z o).testBit (fixRow z o r).val = true := by
  unfold subcube
  rw [testBit_foldr_bits]
  have hmem : (fixRow z o r).val ∈ List.range 64 := List.mem_range.mpr (fixRow z o r).isLt
  simp only [hmem, decide_true, Bool.true_and, Bool.and_eq_true, beq_iff_eq]
  have h63 : ((r.val &&& (63 ^^^ z)) ||| o) < 64 := by
    have hr := r.isLt
    have hlt1 : (r.val &&& (63 ^^^ z)) < 64 := Nat.lt_of_le_of_lt Nat.and_le_left hr
    exact Nat.or_lt_two_pow (n := 6) hlt1 ho
  have hval : (fixRow z o r).val = ((r.val &&& (63 ^^^ z)) ||| o) := Nat.mod_eq_of_lt h63
  rw [hval]
  constructor
  · apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, Nat.zero_testBit]
    have hzi : (z.testBit i && o.testBit i) = false := by
      have := congrArg (fun x => x.testBit i) hzo; simpa [Nat.testBit_and] using this
    by_cases hi : i < 6
    · have h7 : (63 : Nat).testBit i = true := by interval_cases i <;> decide
      cases hzb : z.testBit i <;> cases hob : o.testBit i <;> simp_all [h7]
    · have hzf : z.testBit i = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ i)))
      simp [hzf]
  · apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases o.testBit i <;> simp
def checkEss1 (T : Nat) (roots : List Nat) (a r s : Nat) : Bool :=
  decide (r < 64) && decide (s < 64) && (T.testBit r != T.testBit s) &&
    roots.all fun v => v == a || (v.testBit r == v.testBit s)
lemma checkEss1_sound {T roots a r s} (h : checkEss1 T roots a r s = true) : Essential T roots a := by
  simp only [checkEss1, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  exact ⟨⟨r, h.1.1.1⟩, ⟨s, h.1.1.2⟩, h.1.2, fun v hv hne => (h.2 v hv).resolve_left hne⟩
def freeIn (other : List Nat) (w : Nat) : Bool := w == 0 || w == ALL64 || other.contains w
lemma freeIn_sound {other : List Nat} {f : Row → Row} {a : Nat} (ok : freeIn other (renameW f a) = true) :
    Avail (other.map obs) (restrictW f (obs a)) := by
  rw [← obs_renameW]
  simp only [freeIn, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at ok
  rcases ok with (h0 | h1) | hm
  · exact Or.inr (Or.inl ⟨false, by rw [h0]; funext r; simp [obs]⟩)
  · exact Or.inr (Or.inl ⟨true, by rw [h1]; funext r; simp only [obs, ALL64]; have := r.isLt; exact Nat.testBit_two_pow_sub_one 64 r.val |> fun e => by simpa [this] using e⟩)
  · exact Or.inl (List.mem_map_of_mem hm)
def checkProper (w : Nat) : Bool := w != 0 && decide (w < 2^64) && !w.testBit 0
lemma checkProper_sound {w : Nat} (h : checkProper w = true) : w ≠ 0 ∧ w < 2^64 ∧ w.testBit 0 = false := by
  simp only [checkProper, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact ⟨h.1.1, h.1.2, h.2⟩
def checkRoots (rs : List Nat) : Bool := rs.all fun a => decide (a < 2^64) && !a.testBit 0
lemma checkRoots_sound {rs : List Nat} (h : checkRoots rs = true) :
    ∀ a ∈ rs, a < 2^64 ∧ a.testBit 0 = false := by
  simp only [checkRoots, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact h
def carryOK (swaps : List (Nat × Nat)) (roots1 : List Nat) (T1 : Nat) (roots2 : List Nat) (T2 : Nat) : Bool :=
  swapsValid swaps && checkProper T1 && checkRoots roots1 && checkProper T2 &&
    (permWord swaps T1 == T2) && roots1.all (fun a => freeIn roots2 (permWord swaps a))
lemma carry_of {swaps roots1 T1 roots2 T2 L} (ok : carryOK swaps roots1 T1 roots2 T2 = true)
    (hL : Lower roots2 T2 L) : Lower roots1 T1 L := by
  simp only [carryOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨hsv, hT1⟩, hR1⟩, hT2⟩, heq⟩, hcov⟩ := ok
  have ⟨p1a, p1b, p1c⟩ := checkProper_sound hT1
  have ⟨p2a, p2b, p2c⟩ := checkProper_sound hT2
  have hR1' := checkRoots_sound hR1
  have heq' : renameW (permRow swaps) T1 = T2 := (permWord_eq_renameW swaps hsv T1 p1b).symm.trans heq
  have hcov' : ∀ a ∈ roots1, Avail (roots2.map obs) (restrictW (permRow swaps) (obs a)) := fun a ha =>
    freeIn_sound (permWord_eq_renameW swaps hsv a (hR1' a ha).1 ▸ hcov a ha)
  simpa using lower_slice p1a p1b p1c hR1' p2a p2b p2c (permRow swaps) heq' hcov' ∅ (by simp) (by simp) L hL
def liftCheck (z o : Nat) (roots : List Nat) (T : Nat) (other : List Nat) (G : Nat)
    (essPairs : List (Nat × Nat × Nat)) : Bool :=
  checkProper T && checkRoots roots && checkProper G &&
    decide (essPairs.map Prod.fst).Nodup &&
    (fixWord z o T == G) &&
    roots.all (fun a => freeIn other (fixWord z o a)) &&
    essPairs.all (fun e => checkEss1 T roots e.1 e.2.1 e.2.2 &&
      (fixWord z o e.1 == 0 || fixWord z o e.1 == ALL64))
lemma lift_of {z o roots T other G essPairs L} (ok : liftCheck z o roots T other G essPairs = true)
    (hL : Lower other G L) : Lower roots T (L + essPairs.length) := by
  simp only [liftCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨hT, hR⟩, hG⟩, hnd⟩, heq⟩, hcov⟩, hess⟩ := ok
  have ⟨p1a, p1b, p1c⟩ := checkProper_sound hT
  have ⟨p2a, p2b, p2c⟩ := checkProper_sound hG
  have hR' := checkRoots_sound hR
  have heq' : renameW (fixRow z o) T = G := (fixWord_eq_renameW z o T).symm.trans heq
  have hcov' : ∀ a ∈ roots, Avail (other.map obs) (restrictW (fixRow z o) (obs a)) := fun a ha =>
    freeIn_sound ((fixWord_eq_renameW z o a).symm ▸ hcov a ha)
  have hcard : (essPairs.map Prod.fst).toFinset.card = essPairs.length := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  rw [← hcard]
  apply lower_slice p1a p1b p1c hR' p2a p2b p2c (fixRow z o) heq' hcov' (essPairs.map Prod.fst).toFinset _ _ L hL
  · intro a ha
    obtain ⟨⟨v, r, s⟩, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact checkEss1_sound (hess (v, r, s) hm).1
  · intro a ha
    obtain ⟨⟨v, r, s⟩, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    have hc := (hess (v, r, s) hm).2
    simp only [Bool.or_eq_true, beq_iff_eq, fixWord_eq_renameW] at hc
    rw [← obs_renameW]
    rcases hc with h0 | h1
    · exact ⟨false, by rw [h0]; funext r'; simp [obs]⟩
    · exact ⟨true, by rw [h1]; funext r'; simp only [obs, ALL64]; have := r'.isLt; exact Nat.testBit_two_pow_sub_one 64 r'.val |> fun e => by simpa [this] using e⟩
def goodPairsCheck (T : Nat) (pos neg : List Nat) : Bool :=
  (pos.length == neg.length) &&
    (List.range pos.length).all fun i => T.testBit (pos.getD i 0) && !(T.testBit (neg.getD i 0))
lemma goodPairs_of {T pos neg} (ok : goodPairsCheck T pos neg = true) : goodPairs T pos neg := by
  simp only [goodPairsCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at ok
  exact ok
def autosCheck (T : Nat) (autos : List (List (Nat × Nat))) : Bool :=
  autos.all fun sw => swapsValid sw && (permWord sw T == T)
lemma autos_of {T autos} (ok : autosCheck T autos = true) :
    ∀ sw ∈ autos, swapsValid sw = true ∧ permWord sw T = T := by
  simp only [autosCheck, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  exact ok
def baseCheck (pos neg : List Nat) (base : List Decor) : Bool :=
  base.all fun x => (x.2.1 == projBits pos x.1) && (x.2.2 == projBits neg x.1) && decide (x.1 < 2^64)
lemma base_of {pos neg base} (ok : baseCheck pos neg base = true) :
    ∀ x ∈ base, faithful pos neg x ∧ x.1 < 2^64 := by
  simp only [baseCheck, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  intro x hx
  have h := ok x hx
  exact ⟨⟨h.1.1, h.1.2⟩, h.2⟩
def forestRootCheck (roots : List Nat) (T : Nat) (essPairs : List (Nat × Nat × Nat)) : Bool :=
  checkProper T && checkRoots roots &&
    roots.all fun a => essPairs.any fun e => (e.1 == a) && checkEss1 T roots e.1 e.2.1 e.2.2
lemma faithful_zero (pos neg : List Nat) : faithful pos neg (0, 0, 0) := by
  constructor
  · apply Nat.eq_of_testBit_eq; intro i; rw [testBit_projBits]; cases pos[i]? <;> simp
  · apply Nat.eq_of_testBit_eq; intro i; rw [testBit_projBits]; cases neg[i]? <;> simp
lemma forall_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := by
  intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact ha; exact hl x hx
abbrev PoolSpec := Nat × List (Nat × Nat × Nat)
abbrev NodeSpec := List Nat × List Nat × List Nat
lemma var_testBit (i : Fin 6) (r : Row) : (VAR i.val).testBit r.val = r.val.testBit i.val := by
  revert i r; decide +kernel
def sliceDirectCheck (z o zDead : Nat) (raw : List Nat) (T : Nat) (qRoots : List Nat) (qGoal : Nat) : Bool :=
  decide (z < 64) && decide (o < 64) && ((z &&& o) == 0) &&
    decide (zDead < 64) && (((z ||| zDead) &&& o) == 0) &&
    checkProper qGoal && checkRoots qRoots &&
    (fixWord (z ||| zDead) o T == qGoal) &&
    raw.all (fun a => freeIn qRoots (fixWord (z ||| zDead) o a))
lemma subcube_fixRow_sup (z o zDead : Nat) (hz : z < 64) (hd : zDead < 64) (ho : o < 64)
    (hzo : ((z ||| zDead) &&& o) = 0) (r : Row) :
    (subcube z o).testBit (fixRow (z ||| zDead) o r).val = true := by
  have hsub := subcube_fixRow (z ||| zDead) o (Nat.or_lt_two_pow (n := 6) hz hd) ho hzo r
  unfold subcube at hsub ⊢
  rw [testBit_foldr_bits] at hsub ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsub ⊢
  refine ⟨hsub.1, ?_, hsub.2.2⟩
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun x => x.testBit i) hsub.2.1
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at h1 ⊢
  cases hfa : (fixRow (z ||| zDead) o r).val.testBit i <;> cases hzb : z.testBit i <;> simp_all
lemma slice_direct {z o zDead raw T qRoots qGoal qL}
    (ok : sliceDirectCheck z o zDead raw T qRoots qGoal = true)
    (hPrior : Lower qRoots qGoal qL) :
    Slice raw T (subcube z o) qL := by
  simp only [sliceDirectCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hz, ho⟩, _hzo0⟩, hd⟩, hzo⟩, hGp⟩, hQR⟩, heq⟩, hcov⟩ := ok
  have ⟨g0, glt, gb0⟩ := checkProper_sound hGp
  refine ⟨fixRow (z ||| zDead) o, qRoots, subcube_fixRow_sup z o zDead hz hd ho hzo,
    fun a ha => freeIn_sound ((fixWord_eq_renameW (z ||| zDead) o a).symm ▸ hcov a ha),
    by rw [← obs_renameW, ← fixWord_eq_renameW, heq]; exact obs_not_const g0 glt gb0, ?_⟩
  rw [← obs_renameW, ← fixWord_eq_renameW, heq]
  exact hPrior
inductive BT (α : Type) where
  | empty : BT α
  | leaf : α → BT α
  | node : BT α → BT α → BT α
def btGet {α : Type} (d : α) : BT α → Nat → α
  | .empty, _ => d
  | .leaf x, _ => x
  | .node l r, i => if i &&& 1 == 0 then btGet d l (i >>> 1) else btGet d r (i >>> 1)
def btSet {α : Type} : Nat → BT α → Nat → α → BT α
  | 0, _, _, v => .leaf v
  | d + 1, .empty, i, v =>
    if i &&& 1 == 0 then .node (btSet d .empty (i >>> 1) v) .empty
    else .node .empty (btSet d .empty (i >>> 1) v)
  | d + 1, .leaf x, i, v =>
    if i &&& 1 == 0 then .node (btSet d (.leaf x) (i >>> 1) v) .empty
    else .node .empty (btSet d (.leaf x) (i >>> 1) v)
  | d + 1, .node l r, i, v =>
    if i &&& 1 == 0 then .node (btSet d l (i >>> 1) v) r
    else .node l (btSet d r (i >>> 1) v)
def btUpdate {α : Type} (d0 : α) : Nat → BT α → Nat → (α → α) → BT α
  | 0, .leaf x, _, f => .leaf (f x)
  | 0, _, _, f => .leaf (f d0)
  | d + 1, .empty, i, f =>
    if i &&& 1 == 0 then .node (btUpdate d0 d .empty (i >>> 1) f) .empty
    else .node .empty (btUpdate d0 d .empty (i >>> 1) f)
  | d + 1, .leaf x, i, f =>
    if i &&& 1 == 0 then .node (btUpdate d0 d (.leaf x) (i >>> 1) f) .empty
    else .node .empty (btUpdate d0 d (.leaf x) (i >>> 1) f)
  | d + 1, .node l r, i, f =>
    if i &&& 1 == 0 then .node (btUpdate d0 d l (i >>> 1) f) r
    else .node l (btUpdate d0 d r (i >>> 1) f)
def btAll {α : Type} (P : α → Prop) : BT α → Prop
  | .empty => True
  | .leaf x => P x
  | .node l r => btAll P l ∧ btAll P r
lemma btAll_get {α : Type} {P : α → Prop} {d : α} {t : BT α} (ht : btAll P t) (hd : P d) (i : Nat) :
    P (btGet d t i) := by
  induction t generalizing i with
  | empty => exact hd
  | leaf x => exact ht
  | node l r ihl ihr =>
    unfold btGet
    split
    · exact ihl ht.1 _
    · exact ihr ht.2 _
lemma btAll_set {α : Type} {P : α → Prop} {depth : Nat} {t : BT α} {i : Nat} {v : α}
    (ht : btAll P t) (hv : P v) : btAll P (btSet depth t i v) := by
  induction depth generalizing t i with
  | zero => exact hv
  | succ d ih =>
    cases t with
    | empty =>
      unfold btSet; split
      · exact ⟨ih trivial, trivial⟩
      · exact ⟨trivial, ih trivial⟩
    | leaf x =>
      unfold btSet; split
      · exact ⟨ih ht, trivial⟩
      · exact ⟨trivial, ih ht⟩
    | node l r =>
      unfold btSet; split
      · exact ⟨ih ht.1, ht.2⟩
      · exact ⟨ht.1, ih ht.2⟩
lemma btAll_update {α : Type} {P : α → Prop} {d0 : α} {depth : Nat} {t : BT α} {i : Nat} {f : α → α}
    (ht : btAll P t) (hd0 : P d0) (hf : ∀ x, P x → P (f x)) : btAll P (btUpdate d0 depth t i f) := by
  induction depth generalizing t i with
  | zero =>
    cases t with
    | leaf x => exact hf x ht
    | empty => exact hf d0 hd0
    | node _ _ => exact hf d0 hd0
  | succ d ih =>
    cases t with
    | empty =>
      unfold btUpdate; split
      · exact ⟨ih trivial, trivial⟩
      · exact ⟨trivial, ih trivial⟩
    | leaf x =>
      unfold btUpdate; split
      · exact ⟨ih ht, trivial⟩
      · exact ⟨trivial, ih ht⟩
    | node l r =>
      unfold btUpdate; split
      · exact ⟨ih ht.1, ht.2⟩
      · exact ⟨ht.1, ih ht.2⟩
def btOfList {α : Type} (depth : Nat) (l : List α) : BT α :=
  (l.foldl (fun p x => (p.1 + 1, btSet depth p.2 p.1 x)) (0, BT.empty)).2
lemma btAll_ofList {α : Type} {P : α → Prop} {depth : Nat} {l : List α}
    (h : ∀ x ∈ l, P x) : btAll P (btOfList depth l) := by
  unfold btOfList
  have hgo : ∀ (xs : List α) (acc : Nat × BT α),
      (∀ x ∈ xs, P x) → btAll P acc.2 →
      btAll P (xs.foldl (fun p x => (p.1 + 1, btSet depth p.2 p.1 x)) acc).2 := by
    intro xs
    induction xs with
    | nil => intro acc _ hacc; exact hacc
    | cons x xs ih =>
      intro acc hx hacc
      exact ih (acc.1 + 1, btSet depth acc.2 acc.1 x)
        (fun y hy => hx y (List.mem_cons_of_mem _ hy))
        (btAll_set hacc (hx x (List.mem_cons_self ..)))
  exact hgo l (0, BT.empty) h trivial
def fastBitMask (z o i : Nat) : Nat :=
  if z.testBit i then ALL64 ^^^ VAR i else if o.testBit i then VAR i else ALL64
def subcubeFast (z o : Nat) : Nat :=
  fastBitMask z o 0 &&& fastBitMask z o 1 &&& fastBitMask z o 2 &&&
  fastBitMask z o 3 &&& fastBitMask z o 4 &&& fastBitMask z o 5
lemma fastBitMask_testBit (z o i : Nat) (hi : i < 6) (r : Row) :
    (fastBitMask z o i).testBit r.val =
      (if z.testBit i then !(r.val.testBit i) else if o.testBit i then r.val.testBit i else true) := by
  have hall : ALL64.testBit r.val = true := by
    simp only [ALL64]; have hr := r.isLt; simpa [hr] using Nat.testBit_two_pow_sub_one 64 r.val
  have hvar : (VAR i).testBit r.val = r.val.testBit i := var_testBit ⟨i, hi⟩ r
  unfold fastBitMask
  split
  · simp [Nat.testBit_xor, hall, hvar]
  · split
    · exact hvar
    · exact hall
lemma subcubeFast_eq_subcube (z o : Nat) (hz : z < 64) (ho : o < 64) (hzo : (z &&& o) = 0) :
    subcubeFast z o = subcube z o := by
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < 64
  · have hsub : (subcube z o).testBit r = ((r &&& z == 0) && (r &&& o == o)) := by
      unfold subcube; rw [testBit_foldr_bits]; simp [hr]
    rw [hsub]
    unfold subcubeFast
    simp only [Nat.testBit_and,
      fastBitMask_testBit z o 0 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 1 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 2 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 3 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 4 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 5 (by decide) ⟨r, hr⟩]
    have hbit (i : Nat) (hi : i < 6) :
        ((r &&& z).testBit i = false ∧ (r &&& o).testBit i = o.testBit i) ↔
          (if z.testBit i then !r.testBit i else if o.testBit i then r.testBit i else true) = true := by
      have hzi : (z.testBit i && o.testBit i) = false := by
        have := congrArg (fun x => x.testBit i) hzo; simpa [Nat.testBit_and] using this
      simp only [Nat.testBit_and]
      cases hz' : z.testBit i <;> cases ho' : o.testBit i <;> cases hr' : r.testBit i <;> simp_all
    have heq_iff : (((r &&& z == 0) && (r &&& o == o)) = true) ↔
        ∀ i < 6, (r &&& z).testBit i = false ∧ (r &&& o).testBit i = o.testBit i := by
      simp only [Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨h1, h2⟩ i _; rw [h1, h2, Nat.zero_testBit]; exact ⟨rfl, rfl⟩
      · intro h
        constructor
        · apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.zero_testBit]
          by_cases hi : i < 6
          · exact (h i hi).1
          · have hzf : z.testBit i = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ i)))
            simp [Nat.testBit_and, hzf]
        · apply Nat.eq_of_testBit_eq; intro i
          by_cases hi : i < 6
          · exact (h i hi).2
          · have hof : o.testBit i = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ho (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ i)))
            simp [Nat.testBit_and, hof]
    apply Bool.eq_iff_iff.mpr
    rw [heq_iff]
    simp only [Bool.and_eq_true]
    constructor
    · intro h i hi
      have := hbit i hi
      interval_cases i <;> tauto
    · intro h
      refine ⟨⟨⟨⟨⟨(hbit 0 (by decide)).mp (h 0 (by decide)), (hbit 1 (by decide)).mp (h 1 (by decide))⟩,
        (hbit 2 (by decide)).mp (h 2 (by decide))⟩, (hbit 3 (by decide)).mp (h 3 (by decide))⟩,
        (hbit 4 (by decide)).mp (h 4 (by decide))⟩, (hbit 5 (by decide)).mp (h 5 (by decide))⟩
  · have hlt_f (i : Nat) : (fastBitMask z o i).testBit r = false := by
      have hle : 64 ≤ r := by omega
      have ha : ALL64 < 2^64 := by decide
      have hv : VAR i < 2^64 := by
        unfold VAR; rcases i with _ | _ | _ | _ | _ | _ | _
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · change (0 : Nat) < 2^64; decide
      have hlt_m : fastBitMask z o i < 2^64 := by
        unfold fastBitMask; split
        · exact Nat.xor_lt_two_pow ha hv
        · split; exact hv; exact ha
      exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt_m (Nat.pow_le_pow_right (by decide : 0 < 2) hle))
    have hsub : (subcube z o).testBit r = false := by
      unfold subcube; rw [testBit_foldr_bits]; simp [hr]
    rw [hsub]
    unfold subcubeFast
    simp only [Nat.testBit_and, hlt_f]
    rfl
lemma slice_fast_direct {z o zDead raw T qRoots qGoal qL}
    (ok : sliceDirectCheck z o zDead raw T qRoots qGoal = true)
    (hPrior : Lower qRoots qGoal qL) :
    Slice raw T (subcubeFast z o) qL := by
  have ok2 := ok
  simp only [sliceDirectCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok2
  rw [subcubeFast_eq_subcube z o ok2.1.1.1.1.1.1.1.1 ok2.1.1.1.1.1.1.1.2 ok2.1.1.1.1.1.1.2]
  exact slice_direct ok hPrior
def hashWs64 (ws : List Nat) : Nat :=
  (ws.foldl (fun h w => h + (w % 1000003) * 31) 0) &&& 63
def bucketContainsBT (bks : BT (List (List Nat))) (ws : List Nat) : Bool :=
  let s := sortNats ws
  (btGet [] bks (hashWs64 s)).contains s
def closeChildBT (pools : List BoundPool) (autos : List (List (Nat × Nat)))
    (prevBks : BT (List (List Nat))) (k : Nat) (rest : List Nat) (op : Choice) : Bool :=
  let ws := choiceVal op :: rest
  pools.any (fun c => scalarPoolCut c k rest op) ||
    autos.any (fun sw => bucketContainsBT prevBks (ws.map (permWord sw)))
lemma closeChildBT_sound {raw T pools autos prevBks k rest op}
    (hT : T < 2^64)
    (hPools : ∀ c ∈ pools, ValidPool raw T c)
    (hAutos : ∀ sw ∈ autos, swapsValid sw = true ∧ permWord sw T = T)
    (hPrev : btAll (fun b => ∀ xs ∈ b, Impossible T k xs.toFinset) prevBks)
    (nd : (choiceVal op :: rest).Nodup)
    (hlt : ∀ x ∈ choiceVal op :: rest, x < 2^64)
    (h : closeChildBT pools autos prevBks k rest op = true) :
    Impossible T k (choiceVal op :: rest).toFinset := by
  simp only [closeChildBT, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨c, hc, hcut⟩ | ⟨sw, hsw, hhit⟩
  · exact scalarPoolCut_sound (hPools c hc) nd hcut
  · unfold bucketContainsBT at hhit
    have hmem := List.contains_iff_mem.mp hhit
    have hb : ∀ xs ∈ btGet [] prevBks (hashWs64 (sortNats ((choiceVal op :: rest).map (permWord sw)))),
        Impossible T k xs.toFinset :=
      btAll_get hPrev (fun _ hx => (List.not_mem_nil hx).elim) _
    have himp := hb _ hmem
    rw [sortNats_toFinset] at himp
    have ⟨hsv, hfix⟩ := hAutos sw hsw
    have hvr : swapsValid sw.reverse = true := by simp only [swapsValid, List.all_reverse]; exact hsv
    have hinv_row_gen : ∀ (l : List (Nat × Nat)), swapsValid l = true →
        ∀ r : Row, permRow l.reverse (permRow l r) = r := by
      intro l hl
      induction l with
      | nil => intro r; rfl
      | cons p ps ih =>
        simp only [swapsValid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
        intro r
        have h1 : permRow (p :: ps).reverse (permRow (p :: ps) r) =
            swapRow p.1 p.2 (permRow ps.reverse (permRow ps (swapRow p.1 p.2 r))) := by
          simp [permRow, List.reverse_cons, List.foldl_append]
        rw [h1, ih hl.2, swapRow_invol p.1 p.2 (by omega) hl.1.2]
    have hinv_row2 : ∀ r : Row, permRow sw (permRow sw.reverse r) = r := by
      simpa using hinv_row_gen sw.reverse hvr
    have hinv_w : ∀ x : Nat, x < 2^64 → permWord sw.reverse (permWord sw x) = x := by
      intro x hx
      have h1 := permWord_eq_renameW sw hsv x hx
      have h2 := permWord_eq_renameW sw.reverse hvr (permWord sw x) (h1 ▸ renameW_lt _ x)
      rw [h2, h1]
      apply Nat.eq_of_testBit_eq; intro r
      by_cases hrr : r < 64
      · rw [testBit_renameW _ _ ⟨r, hrr⟩, testBit_renameW, hinv_row2]
      · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ _) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))),
            Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))]
    have hfixr : permWord sw.reverse T = T := by
      have := hinv_w T hT; rwa [hfix] at this
    have hmap_lt : ∀ a ∈ (choiceVal op :: rest).map (permWord sw), a < 2^64 := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      rw [permWord_eq_renameW sw hsv x (hlt x hx)]
      exact renameW_lt _ x
    have hrot := rotate_impossible himp sw.reverse hvr hT hfixr hmap_lt
    have hback : (((choiceVal op :: rest).map (permWord sw)).map (permWord sw.reverse)) = (choiceVal op :: rest) := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id (choiceVal op :: rest)]
      exact List.map_congr_left fun x hx => hinv_w x (hlt x hx)
    rwa [hback] at hrot
abbrev FastPool := BoundPool × List Nat × Nat
def prepPool (vals : List Nat) (c : BoundPool) : Option FastPool :=
  let miss := vals.filter (fun w => !availM c.dom c.pm w)
  if miss.length > 2 then none
  else some (c, miss, vals.countP (isConstM c.dom))
def fastPoolCut (fp : FastPool) (k : Nat) (a b d : Nat) (ka kb : Bool) : Bool :=
  let c := fp.1
  let miss := fp.2.1
  let totC := fp.2.2
  if !miss.all (fun m => (!ka && m == a) || (!kb && m == b)) then false
  else
    let dropA := if !ka && isConstM c.dom a then 1 else 0
    let dropB := if !kb && isConstM c.dom b then 1 else 0
    let z := bin d a b
    let cRest := totC - dropA - dropB + (if isConstM c.dom z then 1 else 0)
    let zIn := availM c.dom c.pm z
    let extra := if zIn then 0 else 1
    decide (k + c.paid + extra < c.lb + cRest) && (zIn || choiceOK c.dom c.pm (d, a, b))
lemma countP_erase {α : Type} [BEq α] [LawfulBEq α] (p : α → Bool) {l : List α} {x : α} (hx : x ∈ l) :
    (l.erase x).countP p + (if p x then 1 else 0) = l.countP p := by
  have hp := List.perm_cons_erase hx
  have h1 := List.Perm.countP_eq p hp
  simp only [List.countP_cons] at h1
  omega
lemma countP_delTwo_fst (p : Nat → Bool) {ws : List Decor} {a b : Decor}
    (nd : (ws.map Prod.fst).Nodup) (ha : a ∈ ws) (hb : b ∈ ws) (hab : a.1 ≠ b.1) (ka kb : Bool) :
    ((delTwo ws a b ka kb).map Prod.fst).countP p =
      (ws.map Prod.fst).countP p - (if !ka && p a.1 then 1 else 0) - (if !kb && p b.1 then 1 else 0) := by
  have hne : a ≠ b := fun e => hab (congrArg Prod.fst e)
  have hmap_erase : ∀ (l : List Decor) (x : Decor), (l.map Prod.fst).Nodup → x ∈ l →
      (l.erase x).map Prod.fst = (l.map Prod.fst).erase x.1 := by
    intro l x hnd hx
    induction l with
    | nil => simp at hx
    | cons y ys ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      by_cases hyx : y = x
      · subst hyx; simp
      · have hne1 : y.1 ≠ x.1 := by
          intro eq; apply hnd.1; rw [eq]
          exact List.mem_map_of_mem ((List.mem_cons.mp hx).resolve_left (Ne.symm hyx))
        have h1 : (y == x) = false := beq_false_of_ne hyx
        have h2 : (y.1 == x.1) = false := beq_false_of_ne hne1
        simp only [List.erase_cons, h1, h2, List.map_cons]
        exact congrArg (y.1 :: ·) (ih hnd.2 ((List.mem_cons.mp hx).resolve_left (Ne.symm hyx)))
  cases ka <;> cases kb
  · have hbm : b ∈ ws.erase a := (List.mem_erase_of_ne hne.symm).mpr hb
    have hnd1 : ((ws.erase a).map Prod.fst).Nodup := ((List.erase_sublist).map Prod.fst).nodup nd
    change (((ws.erase a).erase b).map Prod.fst).countP p = _
    rw [hmap_erase _ b hnd1 hbm, hmap_erase ws a nd ha]
    have ha1 : a.1 ∈ ws.map Prod.fst := List.mem_map_of_mem ha
    have hb1 : b.1 ∈ (ws.map Prod.fst).erase a.1 := (List.mem_erase_of_ne hab.symm).mpr (List.mem_map_of_mem hb)
    have c1 := countP_erase p ha1
    have c2 := countP_erase p hb1
    cases hpa : p a.1 <;> cases hpb : p b.1 <;> simp [hpa, hpb] at c1 c2 ⊢ <;> omega
  · change ((ws.erase a).map Prod.fst).countP p = _
    rw [hmap_erase ws a nd ha]
    have c1 := countP_erase p (List.mem_map_of_mem (f := Prod.fst) ha)
    cases hpa : p a.1 <;> simp [hpa] at c1 ⊢ <;> omega
  · change ((ws.erase b).map Prod.fst).countP p = _
    rw [hmap_erase ws b nd hb]
    have c1 := countP_erase p (List.mem_map_of_mem (f := Prod.fst) hb)
    cases hpb : p b.1 <;> simp [hpb] at c1 ⊢ <;> omega
  · simp [delTwo, delOne]
lemma fastPoolCut_sound {raw T ws a b d ka kb k c fp}
    (hP : ValidPool raw T c) (hprep : prepPool (ws.map Prod.fst) c = some fp)
    (nd : (ws.map Prod.fst).Nodup) (ha : a ∈ ws) (hb : b ∈ ws) (hab : a.1 ≠ b.1)
    (ndc : (bin d a.1 b.1 :: (delTwo ws a b ka kb).map Prod.fst).Nodup)
    (hcut : fastPoolCut fp k a.1 b.1 d ka kb = true) :
    Impossible T k (bin d a.1 b.1 :: (delTwo ws a b ka kb).map Prod.fst).toFinset := by
  unfold prepPool at hprep
  dsimp only at hprep
  split at hprep
  · simp at hprep
  · simp only [Option.some.injEq] at hprep
    subst hprep
    unfold fastPoolCut at hcut
    dsimp only at hcut
    split at hcut
    · simp at hcut
    · next hmiss =>
      simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, List.mem_filter, Bool.not_eq_true'] at hmiss
      have hsub := (delTwo_sub ws a b ka kb).map Prod.fst
      have h_all_avail : ((delTwo ws a b ka kb).map Prod.fst).all (availM c.dom c.pm) = true := by
        rw [List.all_eq_true]; intro w hw
        by_contra hna
        have hnf : availM c.dom c.pm w = false := Bool.eq_false_iff.mpr hna
        have hmem_ws : w ∈ ws.map Prod.fst := hsub.subset hw
        have hm := hmiss w ⟨hmem_ws, hnf⟩
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hm
        have hne_ab : a ≠ b := fun e => hab (congrArg Prod.fst e)
        have hnot_in : ∀ (x : Decor) (kx : Bool), kx = false → x ∈ ws → x.1 ∉ (delTwo ws a b ka kb).map Prod.fst → True := fun _ _ _ _ _ => trivial
        have hmem_del : ∀ u ∈ delTwo ws a b ka kb, u.1 = w → (ka = false → u ≠ a) ∧ (kb = false → u ≠ b) := by
          intro u hu _
          constructor
          · intro hka; subst hka
            have hsub1 : (delTwo ws a b false kb).Sublist (ws.erase a) := by
              cases kb <;> simp [delTwo, delOne, List.erase_sublist]
            have hu1 := hsub1.subset hu
            intro heq; subst heq
            have hnd_ws : ws.Nodup := List.Nodup.of_map Prod.fst nd
            exact List.Nodup.not_mem_erase hnd_ws hu1
          · intro hkb; subst hkb
            have hnd_ws : ws.Nodup := List.Nodup.of_map Prod.fst nd
            have hnd2 : (delOne ws a ka).Nodup := by cases ka; exact hnd_ws.erase a; exact hnd_ws
            have h2 := List.Nodup.not_mem_erase hnd2 (a := b)
            exact fun heq => h2 (heq ▸ hu)
        obtain ⟨u, hu, huw⟩ := List.mem_map.mp hw
        have ⟨hna', hnb'⟩ := hmem_del u hu huw
        rcases hm with ⟨hka, hwa⟩ | ⟨hkb, hwb⟩
        · have hu_eq : u = a := unique_fst nd ((delTwo_sub ws a b ka kb).subset hu) ha (huw.trans hwa)
          exact hna' hka hu_eq
        · have hu_eq : u = b := unique_fst nd ((delTwo_sub ws a b ka kb).subset hu) hb (huw.trans hwb)
          exact hnb' hkb hu_eq
      have hcnt := countP_delTwo_fst (isConstM c.dom) nd ha hb hab ka kb
      apply scalarPoolCut_sound (op := (d, a.1, b.1)) (rest := (delTwo ws a b ka kb).map Prod.fst) hP ndc
      unfold scalarPoolCut
      simp only [choiceVal, h_all_avail, Bool.true_and, Bool.and_true, List.countP_cons,
        Bool.and_eq_true, decide_eq_true_eq] at hcut ⊢
      rw [hcnt]
      rcases hcut with ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · cases hz : availM c.dom c.pm (bin d a.1 b.1) <;>
          cases hcz : isConstM c.dom (bin d a.1 b.1) <;>
          simp only [hz, hcz, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false,
            Bool.and_eq_true, Bool.false_eq_true, ite_true, ite_false] at h1 ⊢ <;> omega
      · cases hz : availM c.dom c.pm (bin d a.1 b.1) <;>
          simp only [hz, Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or] at h2 ⊢ <;>
          exact h2
def evalMoveBT (cap n fmask : Nat) (ws : List Decor) (cov : Cov)
    (fpools : List FastPool) (autos : List (List (Nat × Nat)))
    (prevBks : BT (List (List Nat)))
    (d : Nat) (a b z : Decor) (ka kb : Bool) : Bool :=
  let len := 1 + (n - (if ka then 0 else 1) - (if kb then 0 else 1))
  if len > cap then true else
    let rs := restCov cov (dsep a) (dsep b) ka kb
    if ((rs ||| dsep z) &&& fmask) != fmask then true else
    if z.1 == 0 || ws.any (fun v => v.1 == z.1) then true else
    if fpools.any (fun fp => fastPoolCut fp (cap - 1) a.1 b.1 d ka kb) then true else
      let rest := (delTwo ws a b ka kb).map Prod.fst
      closeChildBT [] autos prevBks (cap - 1) rest (d, a.1, b.1)
def testPairBT (cap n fmask : Nat) (ws : List Decor) (cov : Cov)
    (fpools : List FastPool) (autos : List (List (Nat × Nat)))
    (prevBks : BT (List (List Nat))) (a b : Decor) (d : Nat) : Bool :=
  let z := dbin d a b
  let go := evalMoveBT cap n fmask ws cov fpools autos prevBks d a b z
  go false false && go true false && go false true && go true true
def testAllBT (cap n fmask : Nat) (ws : List Decor) (cov : Cov)
    (fpools : List FastPool) (autos : List (List (Nat × Nat)))
    (prevBks : BT (List (List Nat))) : List Decor → Bool
  | [] => true
  | a :: bs =>
    bs.all (fun b => [0, 1, 2, 3].all (testPairBT cap n fmask ws cov fpools autos prevBks a b)) &&
      testAllBT cap n fmask ws cov fpools autos prevBks bs
lemma evalMoveBT_sound {raw T pos neg ws fpools autos prevBks cap a b d ka kb}
    (hT : T < 2^64) (gp : goodPairs T pos neg) (hf : ∀ w ∈ ws, faithful pos neg w)
    (nd : (ws.map Prod.fst).Nodup) (hlt : ∀ w ∈ ws, w.1 < 2^64)
    (ha : a ∈ ws) (hb : b ∈ ws) (ne : a ≠ b) (hcap : 0 < cap) (_hd : d < 4)
    (hPools : ∀ fp ∈ fpools, ValidPool raw T fp.1 ∧ prepPool (ws.map Prod.fst) fp.1 = some fp)
    (hAutos : ∀ sw ∈ autos, swapsValid sw = true ∧ permWord sw T = T)
    (hPrev : btAll (fun bk => ∀ xs ∈ bk, Impossible T (cap - 1) xs.toFinset) prevBks)
    (hnz : bin d a.1 b.1 ≠ 0) (hfr : bin d a.1 b.1 ∉ ws.map Prod.fst)
    (test : evalMoveBT cap ws.length (fullMask pos.length) ws (coverage ws) fpools autos prevBks d a b (dbin d a b) ka kb = true) :
    Impossible T (cap - 1) ((dbin d a b :: delTwo ws a b ka kb).map Prod.fst).toFinset := by
  let z := dbin d a b
  let rest := delTwo ws a b ka kb
  let child := (z :: rest).map Prod.fst
  have sub : rest.Sublist ws := delTwo_sub ws a b ka kb
  have ndc : child.Nodup := by
    simp only [child, List.map_cons, List.nodup_cons]
    exact ⟨fun hm => hfr ((sub.map Prod.fst).subset hm), (sub.map Prod.fst).nodup nd⟩
  have hltc : ∀ x ∈ child, x < 2^64 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact bin_lt d a.1 b.1 (hlt a ha) (hlt b hb)
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx; exact hlt w (sub.subset hw)
  have hnz_b : (z.1 == 0) = false := beq_false_of_ne hnz
  have hfr_b : (ws.any (fun v => v.1 == z.1)) = false := by
    rw [Bool.eq_false_iff]; intro h; obtain ⟨v, hv, heq⟩ := List.any_eq_true.mp h
    have hvz : v.1 = bin d a.1 b.1 := beq_iff_eq.mp heq
    exact hfr (hvz ▸ List.mem_map_of_mem hv)
  have hleq : 1 + (ws.length - (if ka then 0 else 1) - (if kb then 0 else 1)) = child.length := by
    have hdl := delTwo_len ws a b ka kb ha hb ne
    simp only [child, rest, List.length_map, List.length_cons]
    omega
  intro k hk h
  have hsz := live_size h
  change child.toFinset.card ≤ k + 1 at hsz
  rw [List.toFinset_card_of_nodup ndc] at hsz
  have hlen : child.length ≤ cap := by omega
  have hcov := cov_required gp (ws := z :: rest)
    (fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact faithful_bin d (hf a ha) (hf b hb); exact hf w (sub.subset hw)) h
  have hcov_eq : (coverage (z :: rest)).1 = restCov (coverage ws) (dsep a) (dsep b) ka kb ||| dsep z := by
    change dsep z ||| (coverage rest).1 = _
    rw [cov_delTwo a b ha hb ne ka kb, Nat.or_comm]
  rw [hcov_eq] at hcov
  have hcov_b : (((restCov (coverage ws) (dsep a) (dsep b) ka kb ||| dsep z) &&& fullMask pos.length) != fullMask pos.length) = false := by
    simp [hcov]
  unfold evalMoveBT at test
  dsimp only at test
  have hnotgt : ¬(child.length > cap) := by omega
  dsimp only [z] at hcov_b hnz_b hfr_b
  simp only [hleq, hnotgt, ↓reduceIte, hcov_b, hnz_b, hfr_b, Bool.false_or, Bool.false_eq_true] at test
  have hab1 : a.1 ≠ b.1 := fun eq => ne (unique_fst nd ha hb eq)
  by_cases hfp : fpools.any (fun fp => fastPoolCut fp (cap - 1) a.1 b.1 d ka kb) = true
  · obtain ⟨fp, hmem, hcut⟩ := List.any_eq_true.mp hfp
    have ⟨hv, hpr⟩ := hPools fp hmem
    exact fastPoolCut_sound hv hpr nd ha hb hab1 ndc hcut k hk h
  · have hfp_f : fpools.any (fun fp => fastPoolCut fp (cap - 1) a.1 b.1 d ka kb) = false := Bool.eq_false_iff.mpr hfp
    simp only [hfp_f, Bool.false_eq_true, ↓reduceIte] at test
    exact closeChildBT_sound (raw := raw) (op := (d, a.1, b.1)) (rest := rest.map Prod.fst) hT (fun _ hm => (List.not_mem_nil hm).elim) hAutos hPrev ndc hltc test k hk h
lemma testAllBT_pair {cap n fmask ws cov fpools autos prevBks l}
    (h : testAllBT cap n fmask ws cov fpools autos prevBks l = true)
    {a b : Decor} (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) :
    (∀ d < 4, testPairBT cap n fmask ws cov fpools autos prevBks a b d = true) ∨
    (∀ d < 4, testPairBT cap n fmask ws cov fpools autos prevBks b a d = true) := by
  induction l with
  | nil => simp at ha
  | cons w l ih =>
    simp only [testAllBT, Bool.and_eq_true, List.all_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha'
    · have bm := (List.mem_cons.mp hb).resolve_left ne.symm
      exact Or.inl fun d hd => h.1 b bm d (by interval_cases d <;> decide)
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact Or.inr fun d hd => h.1 a ha' d (by interval_cases d <;> decide)
      · exact ih h.2 ha' hb'
lemma nodeBT_sound {raw T pos neg ws fpools autos prevBks cap}
    (hT : T < 2^64) (gp : goodPairs T pos neg)
    (hf : ∀ w ∈ ws, faithful pos neg w) (nd : (ws.map Prod.fst).Nodup)
    (hlt : ∀ w ∈ ws, w.1 < 2^64) (out : T ∉ ws.map Prod.fst)
    (hPools : ∀ fp ∈ fpools, ValidPool raw T fp.1 ∧ prepPool (ws.map Prod.fst) fp.1 = some fp)
    (hAutos : ∀ sw ∈ autos, swapsValid sw = true ∧ permWord sw T = T)
    (hPrev : btAll (fun bk => ∀ xs ∈ bk, Impossible T (cap - 1) xs.toFinset) prevBks)
    (checks : cap = 0 ∨ testAllBT cap ws.length (fullMask pos.length) ws (coverage ws) fpools autos prevBks ws = true) :
    Impossible T cap (ws.map Prod.fst).toFinset := by
  rcases checks with rfl | hcheck
  · intro k hk h
    have hk0 : k = 0 := by omega
    subst hk0
    obtain ⟨hS, _⟩ := h
    exact out (List.mem_toFinset.mp (hS ▸ Finset.mem_singleton_self T))
  by_cases h0 : cap = 0
  · subst h0
    intro k hk h
    have hk0 : k = 0 := by omega
    subst hk0
    obtain ⟨hS, _⟩ := h
    exact out (List.mem_toFinset.mp (hS ▸ Finset.mem_singleton_self T))
  have hcap : 0 < cap := by omega
  apply enum_step nd out
  intro a ha b hb d hd ka kb ne hnz hfr _
  obtain ⟨a, haW, rfl⟩ := List.mem_map.mp ha
  obtain ⟨b, hbW, rfl⟩ := List.mem_map.mp hb
  have ab : a ≠ b := fun e => ne (congrArg Prod.fst e)
  have one (x y : Decor) (d' : Nat) (hd' : d' < 4) (hx : x ∈ ws) (hy : y ∈ ws) (nxy : x.1 ≠ y.1)
      (k1 k2 : Bool) (hnz' : bin d' x.1 y.1 ≠ 0) (hfr' : bin d' x.1 y.1 ∉ ws.map Prod.fst)
      (ht : testPairBT cap ws.length (fullMask pos.length) ws (coverage ws) fpools autos prevBks x y d' = true) :
      Impossible T (cap - 1) (childTwo (ws.map Prod.fst) x.1 y.1 d' k1 k2).toFinset := by
    rw [← delTwo_map_toFinset nd hx hy nxy d' k1 k2]
    have hem : evalMoveBT cap ws.length (fullMask pos.length) ws (coverage ws) fpools autos prevBks d' x y (dbin d' x y) k1 k2 = true := by
      simp only [testPairBT, Bool.and_eq_true] at ht
      cases k1 <;> cases k2 <;> first | exact ht.1.1.1 | exact ht.1.2 | exact ht.1.1.2 | exact ht.2
    exact evalMoveBT_sound hT gp hf nd hlt hx hy (fun e => nxy (congrArg Prod.fst e)) hcap hd' hPools hAutos hPrev hnz' hfr' hem
  rcases testAllBT_pair hcheck haW hbW ab with hh | hh
  · exact one a b d hd haW hbW ne ka kb hnz hfr (hh d hd)
  · rw [childTwo_swap _ nd _ _ d hd]
    have hfl := flipOp_lt hd
    exact one b a (flipOp d) hfl hbW haW ne.symm kb ka
      (bin_comm_flip d hd a.1 b.1 ▸ hnz) (bin_comm_flip d hd a.1 b.1 ▸ hfr) (hh _ hfl)
def buildWiresBT (depth : Nat) (base : List Decor) (steps : List (Nat × Nat × Nat)) : BT Decor :=
  let init := (base.length, btOfList depth base)
  (steps.foldl (fun p s =>
    let a := btGet (0, 0, 0) p.2 s.2.1
    let b := btGet (0, 0, 0) p.2 s.2.2
    (p.1 + 1, btSet depth p.2 p.1 (dbin s.1 a b))) init).2
lemma buildWiresBT_faithful {depth pos neg base steps}
    (hbase : ∀ x ∈ base, faithful pos neg x ∧ x.1 < 2^64) :
    btAll (fun x => faithful pos neg x ∧ x.1 < 2^64) (buildWiresBT depth base steps) := by
  have hdef : faithful pos neg (0, 0, 0) ∧ (0 : Nat) < 2^64 := ⟨faithful_zero pos neg, by decide⟩
  unfold buildWiresBT
  have h0 : btAll (fun x => faithful pos neg x ∧ x.1 < 2^64) (btOfList depth base) := btAll_ofList hbase
  have hgo : ∀ (ss : List (Nat × Nat × Nat)) (acc : Nat × BT Decor),
      btAll (fun x => faithful pos neg x ∧ x.1 < 2^64) acc.2 →
      btAll (fun x => faithful pos neg x ∧ x.1 < 2^64)
        (ss.foldl (fun p s => (p.1 + 1, btSet depth p.2 p.1 (dbin s.1 (btGet (0, 0, 0) p.2 s.2.1) (btGet (0, 0, 0) p.2 s.2.2)))) acc).2 := by
    intro ss
    induction ss with
    | nil => intro acc hacc; exact hacc
    | cons s ss ih =>
      intro acc hacc
      have ha := btAll_get hacc hdef s.2.1
      have hb := btAll_get hacc hdef s.2.2
      exact ih _ (btAll_set hacc ⟨faithful_bin s.1 ha.1 hb.1, bin_lt s.1 _ _ ha.2 hb.2⟩)
  exact hgo steps (base.length, btOfList depth base) h0
def buildPoolsBT (pdepth : Nat) (W : BT Decor) (raw : List Nat) (slices : BT (Option (Nat × Nat)))
    (pspecs : List PoolSpec) : BT (Option BoundPool) :=
  btOfList pdepth (pspecs.map fun (slIdx, chIdxs) =>
    match btGet none slices slIdx with
    | none => none
    | some (dom, lb) =>
      let cs := chIdxs.map fun (op, ia, ib) => (op, (btGet (0, 0, 0) W ia).1, (btGet (0, 0, 0) W ib).1)
      materialize raw cs dom lb)
lemma buildPoolsBT_sound {pdepth} {W : BT Decor} {raw T} {slices : BT (Option (Nat × Nat))} {pspecs : List PoolSpec}
    (hSlices : btAll (fun o => ∀ p, o = some p → Slice raw T p.1 p.2) slices) :
    btAll (fun o => ∀ c, o = some c → ValidPool raw T c) (buildPoolsBT pdepth W raw slices pspecs) := by
  apply btAll_ofList
  intro o ho c hc
  obtain ⟨⟨slIdx, chIdxs⟩, _, hmat⟩ := List.mem_map.mp ho
  dsimp only at hmat
  have hsl := btAll_get (d := none) hSlices (fun _ h => by simp at h) slIdx
  cases heq : btGet none slices slIdx with
  | none => rw [heq] at hmat; exact absurd (hmat.trans hc) (by simp)
  | some sl =>
    rw [heq] at hmat
    exact materialize_sound (hsl sl heq) (hmat.trans hc)
def checkNodeBT (W : BT Decor) (T fmask : Nat)
    (poolTable : BT (Option BoundPool)) (autosTable : BT (List (Nat × Nat)))
    (prevBks : BT (List (List Nat))) (k : Nat) (ns : NodeSpec) : Bool :=
  let ws := ns.1.map fun idx => btGet (0, 0, 0) W idx
  let vals := ws.map Prod.fst
  let fpools := ns.2.1.filterMap fun pIdx =>
    match btGet none poolTable pIdx with
    | none => none
    | some c => prepPool vals c
  let nodeAutos := ns.2.2.map fun aIdx => btGet [] autosTable aIdx
  decide vals.Nodup && !(vals.contains T) &&
    (k == 0 || testAllBT k ws.length fmask ws (coverage ws) fpools nodeAutos prevBks ws)
def checkNodesBT (W : BT Decor) (T fmask : Nat)
    (poolTable : BT (Option BoundPool)) (autosTable : BT (List (Nat × Nat)))
    (prevBks : BT (List (List Nat))) (k : Nat) (nodes : List NodeSpec) : Bool :=
  nodes.all (checkNodeBT W T fmask poolTable autosTable prevBks k)
lemma checkNodeBT_sound {W : BT Decor} {raw pos neg T poolTable autosTable prevBks k ns}
    (hT : T < 2^64) (gp : goodPairs T pos neg)
    (hW : btAll (fun x => faithful pos neg x ∧ x.1 < 2^64) W)
    (hPoolTable : btAll (fun o => ∀ c, o = some c → ValidPool raw T c) poolTable)
    (hAutos : btAll (fun sw => swapsValid sw = true ∧ permWord sw T = T) autosTable)
    (hPrev : btAll (fun bk => ∀ xs ∈ bk, Impossible T (k - 1) xs.toFinset) prevBks)
    (ok : checkNodeBT W T (fullMask pos.length) poolTable autosTable prevBks k ns = true) :
    Impossible T k ((ns.1.map fun idx => (btGet (0, 0, 0) W idx).1).toFinset) := by
  have hdef : faithful pos neg (0, 0, 0) ∧ (0 : Nat) < 2^64 := ⟨faithful_zero pos neg, by decide⟩
  have hget (idx : Nat) : faithful pos neg (btGet (0, 0, 0) W idx) ∧ (btGet (0, 0, 0) W idx).1 < 2^64 :=
    btAll_get hW hdef idx
  unfold checkNodeBT at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem, Bool.or_eq_true, beq_iff_eq] at ok
  let ws := ns.1.map fun idx => btGet (0, 0, 0) W idx
  have hmap : ws.map Prod.fst = ns.1.map fun idx => (btGet (0, 0, 0) W idx).1 := by simp [ws, List.map_map, Function.comp_def]
  rw [← hmap]
  apply nodeBT_sound hT gp
    (fun w hw => by obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hw; exact (hget idx).1)
    ok.1.1
    (fun w hw => by obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hw; exact (hget idx).2)
    (of_decide_eq_false ok.1.2)
    (fun fp hfp => by
      obtain ⟨pIdx, _, hmat⟩ := List.mem_filterMap.mp hfp
      cases heq : btGet none poolTable pIdx with
      | none => simp [heq] at hmat
      | some c =>
        simp only [heq] at hmat
        have hvc := btAll_get hPoolTable (fun _ h => by simp at h) pIdx c heq
        have hfp_eq : fp.1 = c := by
          unfold prepPool at hmat
          dsimp only at hmat
          split at hmat
          · simp at hmat
          · simp only [Option.some.injEq] at hmat; rw [← hmat]
        rw [hfp_eq]
        exact ⟨hvc, hmat⟩)
    (fun sw hsw => by
      obtain ⟨aIdx, _, rfl⟩ := List.mem_map.mp hsw
      exact btAll_get hAutos ⟨rfl, rfl⟩ aIdx)
    hPrev ok.2
def nodeValsBT (W : BT Decor) (ns : NodeSpec) : List Nat :=
  sortNats (ns.1.map fun idx => (btGet (0, 0, 0) W idx).1)
def buildBucketsBT (W : BT Decor) (nodes : List NodeSpec) : BT (List (List Nat)) :=
  nodes.foldl (fun acc ns =>
    let xs := nodeValsBT W ns
    btUpdate [] 6 acc (hashWs64 xs) (fun b => if b.contains xs then b else xs :: b)) BT.empty
lemma buildBucketsBT_sound {W : BT Decor} {raw pos neg T poolTable autosTable prevBks k}
    {nodes : List NodeSpec}
    (hT : T < 2^64) (gp : goodPairs T pos neg)
    (hW : btAll (fun x => faithful pos neg x ∧ x.1 < 2^64) W)
    (hPoolTable : btAll (fun o => ∀ c, o = some c → ValidPool raw T c) poolTable)
    (hAutos : btAll (fun sw => swapsValid sw = true ∧ permWord sw T = T) autosTable)
    (hPrev : btAll (fun bk => ∀ xs ∈ bk, Impossible T (k - 1) xs.toFinset) prevBks)
    (hNodes : checkNodesBT W T (fullMask pos.length) poolTable autosTable prevBks k nodes = true) :
    btAll (fun bk => ∀ xs ∈ bk, Impossible T k xs.toFinset) (buildBucketsBT W nodes) := by
  have hmem : ∀ ns ∈ nodes, Impossible T k (nodeValsBT W ns).toFinset := fun ns hns => by
    unfold nodeValsBT; rw [sortNats_toFinset]
    exact checkNodeBT_sound hT gp hW hPoolTable hAutos hPrev (List.all_eq_true.mp hNodes ns hns)
  clear hNodes
  unfold buildBucketsBT
  have hinit : btAll (fun bk => ∀ xs ∈ bk, Impossible T k xs.toFinset) (BT.empty : BT (List (List Nat))) := trivial
  generalize (BT.empty : BT (List (List Nat))) = acc at hinit ⊢
  induction nodes generalizing acc with
  | nil => exact hinit
  | cons ns rest ih =>
    apply ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
    apply btAll_update hinit (fun _ h => (List.not_mem_nil h).elim)
    intro b hb ys hys
    split at hys
    · exact hb ys hys
    · rcases List.mem_cons.mp hys with rfl | hys'
      · exact hmem ns (List.mem_cons_self ..)
      · exact hb ys hys'
lemma lower_of_forestBT {roots T cap} {topBks : BT (List (List Nat))} {essPairs : List (Nat × Nat × Nat)}
    (ok : forestRootCheck roots T essPairs = true)
    (hTop : btAll (fun bk => ∀ xs ∈ bk, Impossible T cap xs.toFinset) topBks)
    (hRoot : bucketContainsBT topBks roots = true) :
    Lower roots T (cap + 1) := by
  simp only [forestRootCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨hT, hR⟩, hess⟩ := ok
  have ⟨p1, p2, p3⟩ := checkProper_sound hT
  have hR' := checkRoots_sound hR
  have hEss' : ∀ a ∈ roots, Essential T roots a := fun a ha => by
    obtain ⟨⟨v, r, s⟩, _, rfl, he⟩ := hess a ha
    exact checkEss1_sound he
  have hImp : Impossible T cap (sortNats roots).toFinset := by
    unfold bucketContainsBT at hRoot
    exact btAll_get hTop (fun _ h => (List.not_mem_nil h).elim) _ _ (List.contains_iff_mem.mp hRoot)
  rw [sortNats_toFinset] at hImp
  exact lower_of_impossible p1 p2 p3 hR' hEss' hImp
lemma checkNodesBT_mem {W : BT Decor} {raw pos neg T poolTable autosTable prevBks k nodes}
    (hT : T < 2^64) (gp : goodPairs T pos neg)
    (hW : btAll (fun x => faithful pos neg x ∧ x.1 < 2^64) W)
    (hPoolTable : btAll (fun o => ∀ c, o = some c → ValidPool raw T c) poolTable)
    (hAutos : btAll (fun sw => swapsValid sw = true ∧ permWord sw T = T) autosTable)
    (hPrev : btAll (fun bk => ∀ xs ∈ bk, Impossible T (k - 1) xs.toFinset) prevBks)
    (hNodes : checkNodesBT W T (fullMask pos.length) poolTable autosTable prevBks k nodes = true) :
    ∀ ns ∈ nodes, Impossible T k (nodeValsBT W ns).toFinset := by
  intro ns hns
  unfold nodeValsBT; rw [sortNats_toFinset]
  exact checkNodeBT_sound hT gp hW hPoolTable hAutos hPrev (List.all_eq_true.mp hNodes ns hns)
lemma forall_append {α : Type} {P : α → Prop} {l1 l2 : List α}
    (h1 : ∀ x ∈ l1, P x) (h2 : ∀ x ∈ l2, P x) : ∀ x ∈ l1 ++ l2, P x := by
  intro x hx; rcases List.mem_append.mp hx with h | h; exact h1 x h; exact h2 x h
lemma buildBucketsBT_of_mem {W : BT Decor} {T k nodes}
    (hmem : ∀ ns ∈ nodes, Impossible T k (nodeValsBT W ns).toFinset) :
    btAll (fun bk => ∀ xs ∈ bk, Impossible T k xs.toFinset) (buildBucketsBT W nodes) := by
  unfold buildBucketsBT
  have hinit : btAll (fun bk => ∀ xs ∈ bk, Impossible T k xs.toFinset) (BT.empty : BT (List (List Nat))) := trivial
  generalize (BT.empty : BT (List (List Nat))) = acc at hinit ⊢
  induction nodes generalizing acc with
  | nil => exact hinit
  | cons ns rest ih =>
    apply ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
    apply btAll_update hinit (fun _ h => (List.not_mem_nil h).elim)
    intro b hb ys hys
    split at hys
    · exact hb ys hys
    · rcases List.mem_cons.mp hys with rfl | hys'
      · exact hmem ns (List.mem_cons_self ..)
      · exact hb ys hys'
def buildPoolsSubBT (pdepth : Nat) (W : BT Decor) (raw : List Nat) (slices : BT (Option (Nat × Nat)))
    (pspecs : BT (Option PoolSpec)) (used : List Nat) : BT (Option BoundPool) :=
  used.foldl (fun acc pIdx =>
    match btGet none pspecs pIdx with
    | none => acc
    | some (slIdx, chIdxs) =>
      match btGet none slices slIdx with
      | none => acc
      | some (dom, lb) =>
        let cs := chIdxs.map fun (op, ia, ib) => (op, (btGet (0, 0, 0) W ia).1, (btGet (0, 0, 0) W ib).1)
        btSet pdepth acc pIdx (materialize raw cs dom lb)) BT.empty
lemma buildPoolsSubBT_sound {pdepth} {W : BT Decor} {raw T} {slices : BT (Option (Nat × Nat))}
    {pspecs : BT (Option PoolSpec)} {used : List Nat}
    (hSlices : btAll (fun o => ∀ p, o = some p → Slice raw T p.1 p.2) slices) :
    btAll (fun o => ∀ c, o = some c → ValidPool raw T c) (buildPoolsSubBT pdepth W raw slices pspecs used) := by
  unfold buildPoolsSubBT
  have hinit : btAll (fun o => ∀ c, o = some c → ValidPool raw T c) (BT.empty : BT (Option BoundPool)) := trivial
  generalize (BT.empty : BT (Option BoundPool)) = acc at hinit ⊢
  induction used generalizing acc with
  | nil => exact hinit
  | cons pIdx rest ih =>
    apply ih
    dsimp only
    cases hps : btGet none pspecs pIdx with
    | none => simp only [hps]; exact hinit
    | some spec =>
      cases hsl : btGet none slices spec.1 with
      | none => simp only [hps, hsl]; exact hinit
      | some sl =>
        simp only [hps, hsl]
        apply btAll_set hinit
        intro c hc
        exact materialize_sound (btAll_get (d := none) hSlices (fun _ h => by simp at h) spec.1 sl hsl) hc

def swZero : SWire := (false, 0)
def swFlip (a : SWire) : SWire := (!a.1, a.2)
def swMeet (a b : SWire) : SWire := (a.1 && b.1, bin (opIdx a.1 b.1) a.2 b.2)
def swJoin (a b : SWire) : SWire := swFlip (swMeet (swFlip a) (swFlip b))
def swRead (j : Nat) (a : SWire) : Bool := a.1 != a.2.testBit j
lemma swRead_zero (j : Nat) : swRead j swZero = false := by simp [swRead, swZero]
lemma swRead_flip (j : Nat) (a : SWire) : swRead j (swFlip a) = !(swRead j a) := by
  cases a with | mk s v => cases s <;> cases h : v.testBit j <;> simp [swRead, swFlip, h]
lemma swRead_meet (j : Nat) (a b : SWire) : swRead j (swMeet a b) = (swRead j a && swRead j b) := by
  obtain ⟨s, u⟩ := a; obtain ⟨t, v⟩ := b
  cases s <;> cases t <;> cases hu : u.testBit j <;> cases hv : v.testBit j <;>
    simp [swRead, swMeet, opIdx, testBit_bin, hu, hv]
lemma swRead_join (j : Nat) (a b : SWire) : swRead j (swJoin a b) = (swRead j a || swRead j b) := by
  simp only [swJoin, swRead_flip, swRead_meet]
  cases swRead j a <;> cases swRead j b <;> rfl
def swGate (w : List SWire) (g : Gate) : SWire :=
  let arg := fun i => w.getD i swZero
  match g.op, g.inputs with
  | .not, xs => swFlip (arg (xs.headD w.length))
  | .and, [] => swFlip swZero
  | .or, [] => swZero
  | .and, [i] | .or, [i] => arg i
  | .and, i :: j :: _ => swMeet (arg i) (arg j)
  | .or, i :: j :: _ => swJoin (arg i) (arg j)
  | _, _ => swZero
def swExec (gs : List Gate) (w : List SWire) : List SWire :=
  gs.foldl (fun w g => w ++ [swGate w g]) w
def isBin (g : Gate) : Bool := match g.op with | .not => false | _ => true
lemma get_simple (w : List SWire) (i : Nat) : simple w (w.getD i swZero).2 := by
  simp only [List.getD_eq_getElem?_getD]
  cases eq : w[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (List.mem_map.mpr ⟨a, List.mem_of_getElem? eq, rfl⟩)
lemma swGate_priced (w : List SWire) (g : Gate) : priced w (isBin g) (swGate w g).2 := by
  obtain ⟨op, xs⟩ := g
  cases op with
  | and =>
    rcases xs with _ | ⟨i, _ | ⟨j, t⟩⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (get_simple w i)
    · exact made_priced w _ _ _ (opIdx_lt _ _) (get_simple w i) (get_simple w j)
  | or =>
    rcases xs with _ | ⟨i, _ | ⟨j, t⟩⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (get_simple w i)
    · exact made_priced w _ _ _ (opIdx_lt _ _) (get_simple w i) (get_simple w j)
  | not => exact Or.inl (get_simple w _)
  | _ => exact Or.inl (Or.inl rfl)
lemma bin_bit0 (d a b : Nat) (ha : a.testBit 0 = false) (hb : b.testBit 0 = false) :
    (bin d a b).testBit 0 = false := by
  rw [testBit_bin]; rcases d with _ | _ | _ | d <;> simp [ha, hb]
lemma swGate_lt (w : List SWire) (hw : ∀ u ∈ w, u.2 < 2^64 ∧ u.2.testBit 0 = false) (g : Gate) :
    (swGate w g).2 < 2^64 ∧ (swGate w g).2.testBit 0 = false := by
  have hz : (0 : Nat) < 2^64 ∧ (0 : Nat).testBit 0 = false := ⟨by decide, by decide⟩
  have hg (i : Nat) : (w.getD i swZero).2 < 2^64 ∧ (w.getD i swZero).2.testBit 0 = false := by
    simp only [List.getD_eq_getElem?_getD]
    cases eq : w[i]? with
    | none => exact hz
    | some a => exact hw a (List.mem_of_getElem? eq)
  obtain ⟨op, xs⟩ := g
  cases op with
  | and =>
    rcases xs with _ | ⟨i, _ | ⟨j, t⟩⟩
    · exact hz
    · exact hg i
    · exact ⟨bin_lt _ _ _ (hg i).1 (hg j).1, bin_bit0 _ _ _ (hg i).2 (hg j).2⟩
  | or =>
    rcases xs with _ | ⟨i, _ | ⟨j, t⟩⟩
    · exact hz
    · exact hg i
    · exact ⟨bin_lt _ _ _ (hg i).1 (hg j).1, bin_bit0 _ _ _ (hg i).2 (hg j).2⟩
  | not => exact hg (xs.headD w.length)
  | _ => exact hz
lemma swExec_lt (gs : List Gate) (w : List SWire)
    (hw : ∀ u ∈ w, u.2 < 2^64 ∧ u.2.testBit 0 = false) :
    ∀ u ∈ swExec gs w, u.2 < 2^64 ∧ u.2.testBit 0 = false := by
  induction gs generalizing w with
  | nil => exact hw
  | cons g gs ih =>
    apply ih
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hw u hu
    · rw [List.mem_singleton.mp hu]; exact swGate_lt w hw g
lemma swRead_get (j : Nat) (w : List SWire) (i : Nat) :
    (w.map (swRead j)).getD i false = swRead j (w.getD i swZero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp [swRead_zero]
lemma swGate_read (w : List SWire) (g : Gate)
    (legal : (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) (j : Nat) :
    swRead j (swGate w g) = g.op.eval (g.inputs.map fun i => (w.map (swRead j)).getD i false) := by
  simp_rw [swRead_get]
  obtain ⟨op, xs⟩ := g
  obtain ⟨hop, hlen⟩ := legal
  rcases hop with rfl | rfl | rfl <;>
    rcases xs with _ | ⟨i, _ | ⟨k, _ | ⟨h, rest⟩⟩⟩ <;>
    simp_all [swGate, GateOp.eval, swRead_flip, swRead_meet, swRead_join, swRead_zero]
lemma swExec_read (j : Nat) (gs : List Gate) (w : List SWire)
    (legal : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) :
    (swExec gs w).map (swRead j) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (swRead j)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (swExec gs (w ++ [swGate w g])).map (swRead j) = _
    rw [ih _ (fun v hv => legal v (List.mem_cons_of_mem _ hv))]
    simp [swGate_read w g (legal g List.mem_cons_self) j]
lemma extract_live {T} (hT : T ≠ 0) (gs : List Gate) (w : List SWire)
    (found : T ∈ reps (swExec gs w)) :
    ∃ k S, k ≤ gs.countP isBin ∧ Live T k S ∧ ∀ a ∈ S, a ∈ reps w := by
  induction gs generalizing w with
  | nil => exact ⟨0, {T}, by simp, ⟨rfl, hT⟩, by simpa [swExec] using found⟩
  | cons g gs ih =>
    obtain ⟨k, S, lim, h, sub⟩ := ih (w ++ [swGate w g]) found
    have sub' : ∀ a ∈ S, a ∈ reps w ++ [(swGate w g).2] := by simpa [reps] using sub
    obtain ⟨l, V, cost, hl, raw⟩ := pull_live h (swGate_priced w g) sub'
    refine ⟨l, V, ?_, hl, raw⟩
    rw [List.countP_cons]
    cases e : isBin g <;> simp [e] at cost ⊢ <;> omega
def evalInput (r : Row) : Fin 6 → Bool := fun i => r.val.testBit i.val
def packInput (x : Fin 6 → Bool) : Row :=
  ⟨(x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat + 8 * (x 3).toNat +
    16 * (x 4).toNat + 32 * (x 5).toNat, by
    have h0 := Bool.toNat_le (x 0); have h1 := Bool.toNat_le (x 1); have h2 := Bool.toNat_le (x 2)
    have h3 := Bool.toNat_le (x 3); have h4 := Bool.toNat_le (x 4); have h5 := Bool.toNat_le (x 5); omega⟩
lemma evalInput_packInput (x : Fin 6 → Bool) : evalInput (packInput x) = x := by
  funext i
  have h : ∀ (b0 b1 b2 b3 b4 b5 : Bool) (j : Fin 6),
      ((b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat +
        16 * b4.toNat + 32 * b5.toNat).testBit j.val) =
        ([b0, b1, b2, b3, b4, b5].getD j.val false) := by decide +kernel
  have hi := h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) i
  fin_cases i <;> simpa [evalInput, packInput] using hi
lemma sw_extract_full (T : Nat) (hT0 : T ≠ 0) (hTlt : T < 2^64) (hTb0 : T.testBit 0 = false)
    (gs : List Gate) (o : Nat)
    (legal : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (he : ∀ r : Row, Circuit.eval ⟨gs, o⟩ (List.ofFn (evalInput r)) = T.testBit r.val) :
    ∃ k S, k ≤ gs.countP isBin ∧ Live T k S ∧ ∀ a ∈ S, a ∈ varsOf 63 := by
  let seeds : List SWire := (varsOf 63).map (fun v => (false, v))
  have hseeds_lt : ∀ u ∈ seeds, u.2 < 2^64 ∧ u.2.testBit 0 = false := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    have hall : (varsOf 63).all (fun a => decide (a < 2^64) && !a.testBit 0) = true := by decide +kernel
    have h1 := List.all_eq_true.mp hall v hv
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
    exact h1
  let final := swExec gs seeds
  let out := final.getD o swZero
  have hfinal_lt : out.2 < 2^64 ∧ out.2.testBit 0 = false := by
    simp only [out, List.getD_eq_getElem?_getD]
    cases eq : final[o]? with
    | none => exact ⟨by decide, by decide⟩
    | some a => exact swExec_lt gs seeds hseeds_lt a (List.mem_of_getElem? eq)
  have hread_seeds (r : Row) : seeds.map (swRead r.val) = List.ofFn (evalInput r) := by
    apply List.ext_getElem
    · simp only [seeds, List.length_map, List.length_ofFn]; decide
    · intro i hi1 hi2
      have hi5 : i < 6 := by simpa using hi2
      have hv : (varsOf 63)[i]? = some (VAR i) := by
        interval_cases i <;> decide
      simp only [List.getElem_map, List.getElem_ofFn, seeds, evalInput, swRead, Bool.false_bne]
      have hget : (varsOf 63)[i]'(by simpa [seeds] using hi1) = VAR i := by
        have := List.getElem?_eq_some_iff.mp hv; exact this.2
      rw [hget]
      exact var_testBit ⟨i, hi5⟩ r
  have hev (r : Row) : swRead r.val out = T.testBit r.val := by
    have h1 := (swRead_get r.val final o).symm
    rw [show final = swExec gs seeds from rfl, swExec_read r.val gs seeds legal, hread_seeds r] at h1
    exact h1.trans (he r)
  have hout0 : out.1 = false := by
    have h0 := hev 0
    simp only [swRead, Fin.val_zero, hfinal_lt.2, hTb0, Bool.bne_false] at h0
    exact h0
  have hout2 : out.2 = T := by
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hr : r < 64
    · have h := hev ⟨r, hr⟩
      simpa [swRead, hout0] using h
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hfinal_lt.1 (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hTlt (Nat.pow_le_pow_right (by decide) (by omega)))]
  have hfound : T ∈ reps final := by
    rw [← hout2]
    exact (get_simple final o).resolve_left (hout2.symm ▸ hT0)
  obtain ⟨k, S, hk, hlive, hsub⟩ := extract_live hT0 gs seeds hfound
  refine ⟨k, S, hk, hlive, ?_⟩
  simpa [reps, seeds, List.map_map, Function.comp_def] using hsub
lemma replace_of_lower (T : Nat) (hT0 : T ≠ 0) (hTlt : T < 2^64) (hTb0 : T.testBit 0 = false)
    (L : Nat) (hLow : Lower (varsOf 63) T L)
    (wit : List Gate) (wo : Nat) (hwLen : wit.length ≤ L + 1)
    (hwMono : ∀ g ∈ wit, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2)
    (edgeFn : (Fin 6 → Bool) → Bool)
    (hEdgeT : ∀ r : Row, edgeFn (evalInput r) = T.testBit r.val)
    (hwEvalR : ∀ r : Row, Circuit.eval ⟨wit, wo⟩ (List.ofFn (evalInput r)) = T.testBit r.val)
    (gates : List Gate) (o : Nat)
    (legal : ∀ g ∈ gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (spec : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn x) = edgeFn x) :
    ∃ (gates' : List Gate) (o' : Nat),
      (∀ g ∈ gates', (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧
      gates'.length ≤ gates.length ∧
      ∀ x : Fin 6 → Bool, Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = edgeFn x := by
  have hwEval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wit, wo⟩ (List.ofFn x) = edgeFn x := by
    intro x
    have hx := evalInput_packInput x
    rw [← hx]
    exact (hwEvalR (packInput x)).trans (hEdgeT (packInput x)).symm
  by_cases hn : ∃ g ∈ gates, g.op = .not
  · have hlt : gates.countP isBin < gates.length := by
      apply Nat.lt_of_le_of_ne List.countP_le_length
      intro eq
      obtain ⟨g, hg, hop⟩ := hn
      have bad := List.countP_eq_length.mp eq g hg
      simp [isBin, hop] at bad
    obtain ⟨k, S, hk, hlive, hsub⟩ := sw_extract_full T hT0 hTlt hTb0 gates o legal (fun r => (spec (evalInput r)).trans (hEdgeT r))
    have hnd : S.toList.Nodup := Finset.nodup_toList S
    have hrun := live_to_run hlive S.toList hnd (by simp)
    have hsup : Supply ((varsOf 63).map obs) (S.toList.map obs) := fun v hv => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
      exact Or.inl (List.mem_map_of_mem (hsub a (Finset.mem_toList.mp ha)))
    obtain ⟨q, next, hq, hav, hbound⟩ :=
      contraction (obs_not_const hT0 hTlt hTb0) hrun ((varsOf 63).map obs)
        (show Reach ((varsOf 63).map obs) 0 ((varsOf 63).map obs) from rfl) hsup
    have hlo := hLow q next hq hav
    refine ⟨wit, wo, hwMono, by omega, hwEval⟩
  · refine ⟨gates, o, ?_, le_rfl, spec⟩
    intro g hg
    obtain ⟨hop, hlen⟩ := legal g hg
    refine ⟨?_, hlen⟩
    rcases hop with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hn ⟨g, hg, h⟩).elim

def d4aR : List Nat := varsOf 53
def d4aG : Nat := 0xfffffafafafa0000
def d4aPos : List Nat := [17,17,19,19,20,20,21,22,22,23,25,25,27,27,28,28,29,30,30,31,33,33,35,35,36,36,37,38,38,39,41,41,43,43,44,44,45,46,46,47,48,48,50,50,56,56,58,58]
def d4aNeg : List Nat := [16,1,18,3,16,4,5,18,6,7,24,9,26,11,24,12,13,26,14,15,32,1,34,3,32,4,5,34,6,7,40,9,42,11,40,12,13,42,14,15,32,16,34,18,40,24,42,26]
def d4aMask : Nat := fullMask 48
def d4aBase : List Decor := [(0xaaaaaaaaaaaaaaaa,0x93e4f93e4f,0x92a4a92a4a),(0xf0f0f0f0f0f0f0f0,0xfc3f0fc3f0,0xd8360d8360),(0xffff0000ffff0000,0xff00000fffff,0xaa0000025495),(0xffffffff00000000,0xfffffff00000,0x552549500000)]
def d4aSteps : List (Nat × Nat × Nat) := [(2,0,1),(1,0,1)]
def d4aW : BT Decor := buildWiresBT 3 d4aBase d4aSteps
def d4aAutoList : List (List (Nat × Nat)) := [[],[(4,5)],[(0,2)],[(0,2),(4,5)]]
def d4aAutos : BT (List (Nat × Nat)) := btOfList 3 d4aAutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma d4aPairs : goodPairs d4aG d4aPos d4aNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma d4aBaseOk : ∀ x ∈ d4aBase, faithful d4aPos d4aNeg x ∧ x.1 < 2^64 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma d4aWOk : btAll (fun x => faithful d4aPos d4aNeg x ∧ x.1 < 2^64) d4aW := buildWiresBT_faithful d4aBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma d4aAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw d4aG = d4aG) d4aAutos := btAll_ofList (autos_of (by decide +kernel))
def d4aSliceList : List (Option (Nat × Nat)) := []
def d4aSlices : BT (Option (Nat × Nat)) := btOfList 1 d4aSliceList
lemma d4aSlicesOk : btAll (fun o => ∀ p, o = some p → Slice d4aR d4aG p.1 p.2) d4aSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice d4aR d4aG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def d4aEmpty : BT (List (List Nat)) := BT.empty
lemma d4aEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible d4aG (2 - 1) xs.toFinset) d4aEmpty := trivial
def d4aB2_0Pools : BT (Option BoundPool) := BT.empty
lemma d4aB2_0PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool d4aR d4aG c) d4aB2_0Pools := trivial
def d4aB2_0 : List NodeSpec := [([5,2,3],[],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d4aB2_0Ok : checkNodesBT d4aW d4aG d4aMask d4aB2_0Pools d4aAutos d4aEmpty 2 d4aB2_0 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d4aB2_0Mem : ∀ ns ∈ d4aB2_0, Impossible d4aG 2 (nodeValsBT d4aW ns).toFinset := checkNodesBT_mem (by decide) d4aPairs d4aWOk d4aB2_0PoolsOk d4aAutosOk d4aEmptyOk d4aB2_0Ok
def d4aNodes2 : List NodeSpec := d4aB2_0
def d4aBucket2 : BT (List (List Nat)) := buildBucketsBT d4aW d4aNodes2
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d4aBucket2Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible d4aG 2 xs.toFinset) d4aBucket2 := buildBucketsBT_of_mem d4aB2_0Mem
def d4aB3_0Pools : BT (Option BoundPool) := BT.empty
lemma d4aB3_0PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool d4aR d4aG c) d4aB3_0Pools := trivial
def d4aB3_0 : List NodeSpec := [([5,2,3],[],[]),([0,5,2,3],[],[]),([4,1,2,3],[],[0])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d4aB3_0Ok : checkNodesBT d4aW d4aG d4aMask d4aB3_0Pools d4aAutos d4aBucket2 3 d4aB3_0 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d4aB3_0Mem : ∀ ns ∈ d4aB3_0, Impossible d4aG 3 (nodeValsBT d4aW ns).toFinset := checkNodesBT_mem (by decide) d4aPairs d4aWOk d4aB3_0PoolsOk d4aAutosOk d4aBucket2Ok d4aB3_0Ok
def d4aNodes3 : List NodeSpec := d4aB3_0
def d4aBucket3 : BT (List (List Nat)) := buildBucketsBT d4aW d4aNodes3
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d4aBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible d4aG 3 xs.toFinset) d4aBucket3 := buildBucketsBT_of_mem d4aB3_0Mem
def d4aB4_0Pools : BT (Option BoundPool) := BT.empty
lemma d4aB4_0PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool d4aR d4aG c) d4aB4_0Pools := trivial
def d4aB4_0 : List NodeSpec := [([0,1,2,3],[],[0,2])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d4aB4_0Ok : checkNodesBT d4aW d4aG d4aMask d4aB4_0Pools d4aAutos d4aBucket3 4 d4aB4_0 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d4aB4_0Mem : ∀ ns ∈ d4aB4_0, Impossible d4aG 4 (nodeValsBT d4aW ns).toFinset := checkNodesBT_mem (by decide) d4aPairs d4aWOk d4aB4_0PoolsOk d4aAutosOk d4aBucket3Ok d4aB4_0Ok
def d4aNodes4 : List NodeSpec := d4aB4_0
def d4aBucket4 : BT (List (List Nat)) := buildBucketsBT d4aW d4aNodes4
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d4aBucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible d4aG 4 xs.toFinset) d4aBucket4 := buildBucketsBT_of_mem d4aB4_0Mem
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma lb4a : Lower d4aR d4aG 5 := lower_of_forestBT (essPairs := [(0xaaaaaaaaaaaaaaaa,16,17),(0xf0f0f0f0f0f0f0f0,16,20),(0xffff0000ffff0000,1,17),(0xffffffff00000000,1,33)]) (by decide +kernel) d4aBucket4Ok (by decide +kernel)

def d4bR : List Nat := varsOf 60
def d4bG : Nat := 0xfff0f000f0f00000
def d4bPos : List Nat := [20,20,21,21,22,22,23,23,28,28,29,29,30,30,31,31,44,44,44,45,45,45,46,46,46,47,47,47,52,52,53,53,54,54,55,55,56,56,56,57,57,57,58,58,58,59,59,59]
def d4bNeg : List Nat := [16,4,17,5,18,6,19,7,24,12,25,13,26,14,27,15,40,36,12,41,37,13,42,38,14,43,39,15,48,36,49,37,50,38,51,39,48,40,24,49,41,25,50,42,26,51,43,27]
def d4bMask : Nat := fullMask 48
def d4bBase : List Decor := [(0xf0f0f0f0f0f0f0f0,0xfffffffff,0xaadb6aaaa),(0xff00ff00ff00ff00,0xfff00fffff00,0xdb600b6dff00),(0xffff0000ffff0000,0xfffff000ffff,0xb6d550005555),(0xffffffff00000000,0xffffffff0000,0x6dbff6db0000)]
def d4bSteps : List (Nat × Nat × Nat) := [(2,1,3),(0,1,3)]
def d4bW : BT Decor := buildWiresBT 3 d4bBase d4bSteps
def d4bAutoList : List (List (Nat × Nat)) := [[],[(3,5)],[(2,4)],[(2,4),(3,5)]]
def d4bAutos : BT (List (Nat × Nat)) := btOfList 3 d4bAutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma d4bPairs : goodPairs d4bG d4bPos d4bNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma d4bBaseOk : ∀ x ∈ d4bBase, faithful d4bPos d4bNeg x ∧ x.1 < 2^64 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma d4bWOk : btAll (fun x => faithful d4bPos d4bNeg x ∧ x.1 < 2^64) d4bW := buildWiresBT_faithful d4bBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma d4bAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw d4bG = d4bG) d4bAutos := btAll_ofList (autos_of (by decide +kernel))
def d4bSliceList : List (Option (Nat × Nat)) := []
def d4bSlices : BT (Option (Nat × Nat)) := btOfList 1 d4bSliceList
lemma d4bSlicesOk : btAll (fun o => ∀ p, o = some p → Slice d4bR d4bG p.1 p.2) d4bSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice d4bR d4bG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def d4bEmpty : BT (List (List Nat)) := BT.empty
lemma d4bEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible d4bG (2 - 1) xs.toFinset) d4bEmpty := trivial
def d4bB2_0Pools : BT (Option BoundPool) := BT.empty
lemma d4bB2_0PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool d4bR d4bG c) d4bB2_0Pools := trivial
def d4bB2_0 : List NodeSpec := [([0,5,2],[],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d4bB2_0Ok : checkNodesBT d4bW d4bG d4bMask d4bB2_0Pools d4bAutos d4bEmpty 2 d4bB2_0 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d4bB2_0Mem : ∀ ns ∈ d4bB2_0, Impossible d4bG 2 (nodeValsBT d4bW ns).toFinset := checkNodesBT_mem (by decide) d4bPairs d4bWOk d4bB2_0PoolsOk d4bAutosOk d4bEmptyOk d4bB2_0Ok
def d4bNodes2 : List NodeSpec := d4bB2_0
def d4bBucket2 : BT (List (List Nat)) := buildBucketsBT d4bW d4bNodes2
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d4bBucket2Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible d4bG 2 xs.toFinset) d4bBucket2 := buildBucketsBT_of_mem d4bB2_0Mem
def d4bB3_0Pools : BT (Option BoundPool) := BT.empty
lemma d4bB3_0PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool d4bR d4bG c) d4bB3_0Pools := trivial
def d4bB3_0 : List NodeSpec := [([0,5,2],[],[]),([0,5,1,2],[],[]),([4,0,1,2],[],[0])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d4bB3_0Ok : checkNodesBT d4bW d4bG d4bMask d4bB3_0Pools d4bAutos d4bBucket2 3 d4bB3_0 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d4bB3_0Mem : ∀ ns ∈ d4bB3_0, Impossible d4bG 3 (nodeValsBT d4bW ns).toFinset := checkNodesBT_mem (by decide) d4bPairs d4bWOk d4bB3_0PoolsOk d4bAutosOk d4bBucket2Ok d4bB3_0Ok
def d4bNodes3 : List NodeSpec := d4bB3_0
def d4bBucket3 : BT (List (List Nat)) := buildBucketsBT d4bW d4bNodes3
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d4bBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible d4bG 3 xs.toFinset) d4bBucket3 := buildBucketsBT_of_mem d4bB3_0Mem
def d4bB4_0Pools : BT (Option BoundPool) := BT.empty
lemma d4bB4_0PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool d4bR d4bG c) d4bB4_0Pools := trivial
def d4bB4_0 : List NodeSpec := [([0,1,2,3],[],[0,1])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d4bB4_0Ok : checkNodesBT d4bW d4bG d4bMask d4bB4_0Pools d4bAutos d4bBucket3 4 d4bB4_0 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d4bB4_0Mem : ∀ ns ∈ d4bB4_0, Impossible d4bG 4 (nodeValsBT d4bW ns).toFinset := checkNodesBT_mem (by decide) d4bPairs d4bWOk d4bB4_0PoolsOk d4bAutosOk d4bBucket3Ok d4bB4_0Ok
def d4bNodes4 : List NodeSpec := d4bB4_0
def d4bBucket4 : BT (List (List Nat)) := buildBucketsBT d4bW d4bNodes4
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d4bBucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible d4bG 4 xs.toFinset) d4bBucket4 := buildBucketsBT_of_mem d4bB4_0Mem
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma lb4b : Lower d4bR d4bG 5 := lower_of_forestBT (essPairs := [(0xf0f0f0f0f0f0f0f0,16,20),(0xff00ff00ff00ff00,36,44),(0xffff0000ffff0000,4,20),(0xffffffff00000000,12,44)]) (by decide +kernel) d4bBucket4Ok (by decide +kernel)

def d4cR : List Nat := varsOf 54
def d4cG : Nat := 0xccccc0c0c0c00000
def d4cPos : List Nat := [22,22,22,23,23,23,30,30,30,31,31,31,38,38,38,39,39,39,46,46,46,47,47,47,50,50,50,51,51,51,54,55,58,58,58,59,59,59,62,63]
def d4cNeg : List Nat := [20,18,6,21,19,7,28,26,14,29,27,15,36,34,6,37,35,7,44,42,14,45,43,15,48,34,18,49,35,19,52,53,56,42,26,57,43,27,60,61]
def d4cMask : Nat := fullMask 40
def d4cBase : List Decor := [(0xcccccccccccccccc,0xffffffffff,0x3636db6db6),(0xf0f0f0f0f0f0f0f0,0xc0c0ffffff,0xc0c0b6db6d),(0xffff0000ffff0000,0xffff000fff,0xeded0006db),(0xffffffff00000000,0xfffffff000,0xdbdb6db000)]
def d4cSteps : List (Nat × Nat × Nat) := [(2,0,3),(0,0,1),(0,0,2)]
def d4cW : BT Decor := buildWiresBT 3 d4cBase d4cSteps
def d4cAutoList : List (List (Nat × Nat)) := [[],[(4,5)],[(2,4)],[(2,4),(4,5)],[(2,4),(2,5)],[(2,5)]]
def d4cAutos : BT (List (Nat × Nat)) := btOfList 3 d4cAutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma d4cPairs : goodPairs d4cG d4cPos d4cNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma d4cBaseOk : ∀ x ∈ d4cBase, faithful d4cPos d4cNeg x ∧ x.1 < 2^64 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma d4cWOk : btAll (fun x => faithful d4cPos d4cNeg x ∧ x.1 < 2^64) d4cW := buildWiresBT_faithful d4cBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma d4cAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw d4cG = d4cG) d4cAutos := btAll_ofList (autos_of (by decide +kernel))
def d4cSliceList : List (Option (Nat × Nat)) := []
def d4cSlices : BT (Option (Nat × Nat)) := btOfList 1 d4cSliceList
lemma d4cSlicesOk : btAll (fun o => ∀ p, o = some p → Slice d4cR d4cG p.1 p.2) d4cSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice d4cR d4cG p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def d4cEmpty : BT (List (List Nat)) := BT.empty
lemma d4cEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible d4cG (2 - 1) xs.toFinset) d4cEmpty := trivial
def d4cB2_0Pools : BT (Option BoundPool) := BT.empty
lemma d4cB2_0PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool d4cR d4cG c) d4cB2_0Pools := trivial
def d4cB2_0 : List NodeSpec := [([5,6,3],[],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d4cB2_0Ok : checkNodesBT d4cW d4cG d4cMask d4cB2_0Pools d4cAutos d4cEmpty 2 d4cB2_0 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d4cB2_0Mem : ∀ ns ∈ d4cB2_0, Impossible d4cG 2 (nodeValsBT d4cW ns).toFinset := checkNodesBT_mem (by decide) d4cPairs d4cWOk d4cB2_0PoolsOk d4cAutosOk d4cEmptyOk d4cB2_0Ok
def d4cNodes2 : List NodeSpec := d4cB2_0
def d4cBucket2 : BT (List (List Nat)) := buildBucketsBT d4cW d4cNodes2
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d4cBucket2Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible d4cG 2 xs.toFinset) d4cBucket2 := buildBucketsBT_of_mem d4cB2_0Mem
def d4cB3_0Pools : BT (Option BoundPool) := BT.empty
lemma d4cB3_0PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool d4cR d4cG c) d4cB3_0Pools := trivial
def d4cB3_0 : List NodeSpec := [([5,0,2,3],[],[0,1]),([4,0,1,2],[],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d4cB3_0Ok : checkNodesBT d4cW d4cG d4cMask d4cB3_0Pools d4cAutos d4cBucket2 3 d4cB3_0 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d4cB3_0Mem : ∀ ns ∈ d4cB3_0, Impossible d4cG 3 (nodeValsBT d4cW ns).toFinset := checkNodesBT_mem (by decide) d4cPairs d4cWOk d4cB3_0PoolsOk d4cAutosOk d4cBucket2Ok d4cB3_0Ok
def d4cNodes3 : List NodeSpec := d4cB3_0
def d4cBucket3 : BT (List (List Nat)) := buildBucketsBT d4cW d4cNodes3
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d4cBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible d4cG 3 xs.toFinset) d4cBucket3 := buildBucketsBT_of_mem d4cB3_0Mem
def d4cB4_0Pools : BT (Option BoundPool) := BT.empty
lemma d4cB4_0PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool d4cR d4cG c) d4cB4_0Pools := trivial
def d4cB4_0 : List NodeSpec := [([0,1,2,3],[],[0,4,2,1,3])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d4cB4_0Ok : checkNodesBT d4cW d4cG d4cMask d4cB4_0Pools d4cAutos d4cBucket3 4 d4cB4_0 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d4cB4_0Mem : ∀ ns ∈ d4cB4_0, Impossible d4cG 4 (nodeValsBT d4cW ns).toFinset := checkNodesBT_mem (by decide) d4cPairs d4cWOk d4cB4_0PoolsOk d4cAutosOk d4cBucket3Ok d4cB4_0Ok
def d4cNodes4 : List NodeSpec := d4cB4_0
def d4cBucket4 : BT (List (List Nat)) := buildBucketsBT d4cW d4cNodes4
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d4cBucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible d4cG 4 xs.toFinset) d4cBucket4 := buildBucketsBT_of_mem d4cB4_0Mem
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma lb4c : Lower d4cR d4cG 5 := lower_of_forestBT (essPairs := [(0xcccccccccccccccc,20,22),(0xf0f0f0f0f0f0f0f0,18,22),(0xffff0000ffff0000,6,22),(0xffffffff00000000,6,38)]) (by decide +kernel) d4cBucket4Ok (by decide +kernel)

lemma lb4_0011 : Lower (varsOf 60) 0xfff0f000f0f00000 5 := lb4b
lemma lb4_0031 : Lower (varsOf 54) 0xccccc0c0c0c00000 5 := lb4c
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma lb4_0051 : Lower (varsOf 30) 0xccc0c000ccc0c000 5 := carry_of (swaps := [(2,4),(3,5)]) (by decide +kernel) lb4c
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma lb4_1120 : Lower (varsOf 57) 0xff00aa00aa000000 5 := carry_of (swaps := [(0,2),(1,3)]) (by decide +kernel) lb4c
lemma lb4_1131 : Lower (varsOf 53) 0xfffffafafafa0000 5 := lb4a
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma lb4_1140 : Lower (varsOf 45) 0xfaa0faa000000000 5 := carry_of (swaps := [(0,2),(1,3),(2,4),(3,5)]) (by decide +kernel) lb4c
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma lb4_1151 : Lower (varsOf 29) 0xfff0faa0fff0faa0 5 := carry_of (swaps := [(2,4),(3,5)]) (by decide +kernel) lb4a
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma lb4_2031 : Lower (varsOf 51) 0xeeee8888aaaa0000 5 := carry_of (swaps := [(0,2),(1,3)]) (by decide +kernel) lb4b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma lb4_2051 : Lower (varsOf 27) 0xee008800ee008800 5 := carry_of (swaps := [(0,2),(0,4),(1,3),(1,5)]) (by decide +kernel) lb4c
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma lb4_3140 : Lower (varsOf 39) 0xe8e8e8e800000000 5 := carry_of (swaps := [(0,4),(1,5)]) (by decide +kernel) lb4c
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma lb4_3151 : Lower (varsOf 23) 0xeeeee8e8eeeee8e8 5 := carry_of (swaps := [(0,4),(1,5)]) (by decide +kernel) lb4a
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma lb4_4051 : Lower (varsOf 15) 0xe8a0e8a0e8a0e8a0 5 := carry_of (swaps := [(0,4),(1,5)]) (by decide +kernel) lb4b

def d5_11R : List Nat := varsOf 61
def d5_11G : Nat := 0xfff0faa0faf00000
def d5_11Pos : List Nat := [20,20,21,21,22,22,23,23,25,25,25,27,27,27,28,28,29,30,30,31,37,37,37,39,39,39,41,41,41,43,43,43,44,44,44,45,46,46,46,47,52,52,53,54,54,55,56,56,56,57,58,58,58,59]
def d5_11Neg : List Nat := [16,4,17,5,18,6,19,7,24,17,9,26,19,11,24,12,13,26,14,15,36,33,5,38,35,7,40,33,9,42,35,11,40,36,12,13,42,38,14,15,48,36,49,50,38,51,48,40,24,49,50,42,26,51]
def d5_11Mask : Nat := fullMask 54
def d5_11Base : List Decor := [(0xaaaaaaaaaaaaaaaa,0x222488fff93fcc,0x222488db6936cc),(0xf0f0f0f0f0f0f0f0,0x3fff03ffc0ff,0x12ee02dd80aa),(0xff00ff00ff00ff00,0x3fc0fffc0fff00,0x1980ddb40fed00),(0xffff0000ffff0000,0x3fff00000fffff,0x376d0000025b55),(0xffffffff00000000,0x3ffffffff00000,0x2eff336db00000)]
def d5_11Steps : List (Nat × Nat × Nat) := [(3,1,2),(2,5,3),(1,0,3),(3,7,2),(3,7,4),(1,0,1),(3,3,10),(3,3,4),(0,12,2),(2,2,3),(3,0,2),(0,15,4),(1,1,3),(3,0,17),(3,0,4),(3,19,2),(1,14,0),(1,12,0),(3,1,4),(3,23,2),(1,14,1),(1,12,1),(3,5,4),(1,15,1),(1,19,1),(0,10,2),(0,10,4),(0,2,17),(1,1,7),(0,2,33),(0,2,4),(1,0,35),(1,1,35)]
def d5_11W : BT Decor := buildWiresBT 6 d5_11Base d5_11Steps
def d5_11AutoList : List (List (Nat × Nat)) := [[],[(2,4),(3,5)]]
def d5_11Autos : BT (List (Nat × Nat)) := btOfList 2 d5_11AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma d5_11Pairs : goodPairs d5_11G d5_11Pos d5_11Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma d5_11BaseOk : ∀ x ∈ d5_11Base, faithful d5_11Pos d5_11Neg x ∧ x.1 < 2^64 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma d5_11WOk : btAll (fun x => faithful d5_11Pos d5_11Neg x ∧ x.1 < 2^64) d5_11W := buildWiresBT_faithful d5_11BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma d5_11AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw d5_11G = d5_11G) d5_11Autos := btAll_ofList (autos_of (by decide +kernel))
def d5_11SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 1 2,5),some (subcubeFast 4 2,5),some (subcubeFast 0 10,5),some (subcubeFast 16 2,5),some (subcubeFast 0 34,5)]
def d5_11Slices : BT (Option (Nat × Nat)) := btOfList 3 d5_11SliceList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma d5_11Slice0 : Slice d5_11R d5_11G (subcubeFast 1 2) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 60) (qGoal := 0xfff0f000f0f00000) (by decide +kernel) lb4_0011
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma d5_11Slice1 : Slice d5_11R d5_11G (subcubeFast 4 2) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 57) (qGoal := 0xff00aa00aa000000) (by decide +kernel) lb4_1120
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma d5_11Slice2 : Slice d5_11R d5_11G (subcubeFast 0 10) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 53) (qGoal := 0xfffffafafafa0000) (by decide +kernel) lb4_1131
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma d5_11Slice3 : Slice d5_11R d5_11G (subcubeFast 16 2) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 45) (qGoal := 0xfaa0faa000000000) (by decide +kernel) lb4_1140
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma d5_11Slice4 : Slice d5_11R d5_11G (subcubeFast 0 34) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 29) (qGoal := 0xfff0faa0fff0faa0) (by decide +kernel) lb4_1151
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma d5_11SlicesOk : btAll (fun o => ∀ p, o = some p → Slice d5_11R d5_11G p.1 p.2) d5_11Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice d5_11R d5_11G p.1 p.2) (forall_cons (fun _ h => by cases h; exact d5_11Slice0) (forall_cons (fun _ h => by cases h; exact d5_11Slice1) (forall_cons (fun _ h => by cases h; exact d5_11Slice2) (forall_cons (fun _ h => by cases h; exact d5_11Slice3) (forall_cons (fun _ h => by cases h; exact d5_11Slice4) (fun _ h => (List.not_mem_nil h).elim))))))
def d5_11PoolSpecList : List (Option PoolSpec) := [some (0,[]),some (0,[(0,2,4)]),some (1,[]),some (1,[(3,0,2)]),some (1,[(2,2,3)]),some (1,[(0,2,4)]),some (2,[]),some (2,[(1,0,1)]),some (3,[]),some (3,[(0,2,4)]),some (4,[])]
def d5_11PoolSpecs : BT (Option PoolSpec) := btOfList 4 d5_11PoolSpecList
def d5_11Empty : BT (List (List Nat)) := BT.empty
lemma d5_11EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible d5_11G (4 - 1) xs.toFinset) d5_11Empty := trivial
def d5_11B4_0Pools : BT (Option BoundPool) := BT.empty
lemma d5_11B4_0PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool d5_11R d5_11G c) d5_11B4_0Pools := trivial
def d5_11B4_0 : List NodeSpec := [([0,1,34,3,4],[],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d5_11B4_0Ok : checkNodesBT d5_11W d5_11G d5_11Mask d5_11B4_0Pools d5_11Autos d5_11Empty 4 d5_11B4_0 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d5_11B4_0Mem : ∀ ns ∈ d5_11B4_0, Impossible d5_11G 4 (nodeValsBT d5_11W ns).toFinset := checkNodesBT_mem (by decide) d5_11Pairs d5_11WOk d5_11B4_0PoolsOk d5_11AutosOk d5_11EmptyOk d5_11B4_0Ok
def d5_11Nodes4 : List NodeSpec := d5_11B4_0
def d5_11Bucket4 : BT (List (List Nat)) := buildBucketsBT d5_11W d5_11Nodes4
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d5_11Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible d5_11G 4 xs.toFinset) d5_11Bucket4 := buildBucketsBT_of_mem d5_11B4_0Mem
def d5_11B5_0Pools : BT (Option BoundPool) := buildPoolsSubBT 4 d5_11W d5_11R d5_11Slices d5_11PoolSpecs [0,1,2,3,4,5,6,7,8,10]
def d5_11B5_0 : List NodeSpec := [([1,10,2,3,7,4],[2,8],[]),([15,1,2,3,7,4],[8,6],[]),([0,1,30,2,3,4],[2,7],[]),([9,0,1,2,3,4],[],[]),([0,1,2,3,33,4],[6,10],[0,1]),([11,0,1,2,3,4],[],[]),([0,1,31,2,3,4],[],[]),([8,0,1,2,3,4],[],[]),([0,1,28,2,3,4],[3],[]),([0,1,29,2,3,4],[],[]),([16,0,1,2,3,4],[],[]),([20,0,1,2,3,4],[],[]),([15,19,1,2,3,4],[6,10],[]),([12,19,0,1,2,3],[0,8],[]),([0,22,1,2,3,4],[],[]),([0,1,26,2,3,4],[],[]),([6,0,1,2,3,4],[],[]),([13,0,1,2,3,4],[],[]),([0,1,27,2,3,4],[],[]),([14,5,0,1,3,4],[2,8],[]),([12,0,1,35,2,3],[6,8],[]),([18,0,1,2,3,4],[],[]),([0,1,32,2,3,4],[],[]),([0,21,1,2,3,4],[],[]),([0,1,25,2,3,4],[4],[]),([0,24,1,2,3,4],[],[]),([0,1,2,36,3,4],[1],[]),([0,1,2,37,3,4],[5],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d5_11B5_0Ok : checkNodesBT d5_11W d5_11G d5_11Mask d5_11B5_0Pools d5_11Autos d5_11Bucket4 5 d5_11B5_0 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d5_11B5_0Mem : ∀ ns ∈ d5_11B5_0, Impossible d5_11G 5 (nodeValsBT d5_11W ns).toFinset := checkNodesBT_mem (by decide) d5_11Pairs d5_11WOk (buildPoolsSubBT_sound d5_11SlicesOk) d5_11AutosOk d5_11Bucket4Ok d5_11B5_0Ok
def d5_11Nodes5 : List NodeSpec := d5_11B5_0
def d5_11Bucket5 : BT (List (List Nat)) := buildBucketsBT d5_11W d5_11Nodes5
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d5_11Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible d5_11G 5 xs.toFinset) d5_11Bucket5 := buildBucketsBT_of_mem d5_11B5_0Mem
def d5_11B6_0Pools : BT (Option BoundPool) := buildPoolsSubBT 4 d5_11W d5_11R d5_11Slices d5_11PoolSpecs [0,1,2,3,4,5,6,7,8,9,10]
def d5_11B6_0 : List NodeSpec := [([0,1,10,2,3,4],[0,2,7,8,10],[0,1]),([15,0,1,2,3,4],[6,2,0,8,10,3],[0,1]),([12,0,1,2,3,4],[0,2,6,10,8],[0,1]),([0,1,2,3,17,4],[0,2,8,6,10],[0,1]),([14,0,1,2,3,4],[0,2,8,6,10,4],[0,1]),([0,1,35,2,3,4],[0,1,2,6,5,10,8,9],[0,1])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d5_11B6_0Ok : checkNodesBT d5_11W d5_11G d5_11Mask d5_11B6_0Pools d5_11Autos d5_11Bucket5 6 d5_11B6_0 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d5_11B6_0Mem : ∀ ns ∈ d5_11B6_0, Impossible d5_11G 6 (nodeValsBT d5_11W ns).toFinset := checkNodesBT_mem (by decide) d5_11Pairs d5_11WOk (buildPoolsSubBT_sound d5_11SlicesOk) d5_11AutosOk d5_11Bucket5Ok d5_11B6_0Ok
def d5_11Nodes6 : List NodeSpec := d5_11B6_0
def d5_11Bucket6 : BT (List (List Nat)) := buildBucketsBT d5_11W d5_11Nodes6
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d5_11Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible d5_11G 6 xs.toFinset) d5_11Bucket6 := buildBucketsBT_of_mem d5_11B6_0Mem
def d5_11B7_0Pools : BT (Option BoundPool) := buildPoolsSubBT 4 d5_11W d5_11R d5_11Slices d5_11PoolSpecs [0,2,6,8,10]
def d5_11B7_0 : List NodeSpec := [([0,1,2,3,4],[0,2,6,8,10],[0,1])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d5_11B7_0Ok : checkNodesBT d5_11W d5_11G d5_11Mask d5_11B7_0Pools d5_11Autos d5_11Bucket6 7 d5_11B7_0 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d5_11B7_0Mem : ∀ ns ∈ d5_11B7_0, Impossible d5_11G 7 (nodeValsBT d5_11W ns).toFinset := checkNodesBT_mem (by decide) d5_11Pairs d5_11WOk (buildPoolsSubBT_sound d5_11SlicesOk) d5_11AutosOk d5_11Bucket6Ok d5_11B7_0Ok
def d5_11Nodes7 : List NodeSpec := d5_11B7_0
def d5_11Bucket7 : BT (List (List Nat)) := buildBucketsBT d5_11W d5_11Nodes7
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d5_11Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible d5_11G 7 xs.toFinset) d5_11Bucket7 := buildBucketsBT_of_mem d5_11B7_0Mem
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma lb5_11 : Lower d5_11R d5_11G 8 := lower_of_forestBT (essPairs := [(0xaaaaaaaaaaaaaaaa,24,25),(0xf0f0f0f0f0f0f0f0,16,20),(0xff00ff00ff00ff00,17,25),(0xffff0000ffff0000,4,20),(0xffffffff00000000,5,37)]) (by decide +kernel) d5_11Bucket7Ok (by decide +kernel)

def d5_40R : List Nat := varsOf 47
def d5_40G : Nat := 0xe8a0e8a000000000
def d5_40Pos : List Nat := [37,37,37,39,39,39,43,43,43,43,45,45,45,46,46,46,46,47,53,53,53,55,55,55,59,59,59,59,61,61,61,62,62,62,62,63]
def d5_40Neg : List Nat := [36,33,5,38,35,7,42,41,35,11,44,41,13,44,42,38,14,15,52,49,21,54,51,23,58,57,51,27,60,57,29,60,58,54,30,31]
def d5_40Mask : Nat := fullMask 36
def d5_40Base : List Decor := [(0xaaaaaaaaaaaaaaaa,0x87ffe1fff,0x86eda1bb6),(0xcccccccccccccccc,0xf8fe3e3f8,0xf0de3c378),(0xf0f0f0f0f0f0f0f0,0xff0fffc3f,0xed0b7b42d),(0xff00ff00ff00ff00,0xfff03ffc0,0xdfb037ec0),(0xffffffff00000000,0xfffffffff,0x3b76ceddb)]
def d5_40Steps : List (Nat × Nat × Nat) := [(2,1,3),(3,3,4),(3,2,4),(0,1,3),(3,8,4),(0,0,4),(0,8,4),(3,6,1),(0,1,4),(0,2,4)]
def d5_40W : BT Decor := buildWiresBT 4 d5_40Base d5_40Steps
def d5_40AutoList : List (List (Nat × Nat)) := [[],[(1,3)],[(0,2)],[(0,2),(1,3)]]
def d5_40Autos : BT (List (Nat × Nat)) := btOfList 3 d5_40AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma d5_40Pairs : goodPairs d5_40G d5_40Pos d5_40Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma d5_40BaseOk : ∀ x ∈ d5_40Base, faithful d5_40Pos d5_40Neg x ∧ x.1 < 2^64 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma d5_40WOk : btAll (fun x => faithful d5_40Pos d5_40Neg x ∧ x.1 < 2^64) d5_40W := buildWiresBT_faithful d5_40BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma d5_40AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw d5_40G = d5_40G) d5_40Autos := btAll_ofList (autos_of (by decide +kernel))
def d5_40SliceList : List (Option (Nat × Nat)) := []
def d5_40Slices : BT (Option (Nat × Nat)) := btOfList 1 d5_40SliceList
lemma d5_40SlicesOk : btAll (fun o => ∀ p, o = some p → Slice d5_40R d5_40G p.1 p.2) d5_40Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice d5_40R d5_40G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def d5_40Empty : BT (List (List Nat)) := BT.empty
lemma d5_40EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible d5_40G (2 - 1) xs.toFinset) d5_40Empty := trivial
def d5_40B2_0Pools : BT (Option BoundPool) := BT.empty
lemma d5_40B2_0PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool d5_40R d5_40G c) d5_40B2_0Pools := trivial
def d5_40B2_0 : List NodeSpec := [([10,11,2],[],[]),([10,8,14],[],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d5_40B2_0Ok : checkNodesBT d5_40W d5_40G d5_40Mask d5_40B2_0Pools d5_40Autos d5_40Empty 2 d5_40B2_0 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d5_40B2_0Mem : ∀ ns ∈ d5_40B2_0, Impossible d5_40G 2 (nodeValsBT d5_40W ns).toFinset := checkNodesBT_mem (by decide) d5_40Pairs d5_40WOk d5_40B2_0PoolsOk d5_40AutosOk d5_40EmptyOk d5_40B2_0Ok
def d5_40Nodes2 : List NodeSpec := d5_40B2_0
def d5_40Bucket2 : BT (List (List Nat)) := buildBucketsBT d5_40W d5_40Nodes2
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d5_40Bucket2Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible d5_40G 2 xs.toFinset) d5_40Bucket2 := buildBucketsBT_of_mem d5_40B2_0Mem
def d5_40B3_0Pools : BT (Option BoundPool) := BT.empty
lemma d5_40B3_0PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool d5_40R d5_40G c) d5_40B3_0Pools := trivial
def d5_40B3_0 : List NodeSpec := [([10,8,2,4],[],[0]),([10,13,2,3],[],[0]),([10,1,14,3],[],[0]),([7,0,8,4],[],[]),([0,11,2,4],[],[0,2]),([9,0,2,4],[],[]),([0,8,2,4],[],[]),([0,12,2,4],[],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d5_40B3_0Ok : checkNodesBT d5_40W d5_40G d5_40Mask d5_40B3_0Pools d5_40Autos d5_40Bucket2 3 d5_40B3_0 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d5_40B3_0Mem : ∀ ns ∈ d5_40B3_0, Impossible d5_40G 3 (nodeValsBT d5_40W ns).toFinset := checkNodesBT_mem (by decide) d5_40Pairs d5_40WOk d5_40B3_0PoolsOk d5_40AutosOk d5_40Bucket2Ok d5_40B3_0Ok
def d5_40Nodes3 : List NodeSpec := d5_40B3_0
def d5_40Bucket3 : BT (List (List Nat)) := buildBucketsBT d5_40W d5_40Nodes3
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d5_40Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible d5_40G 3 xs.toFinset) d5_40Bucket3 := buildBucketsBT_of_mem d5_40B3_0Mem
def d5_40B4_0Pools : BT (Option BoundPool) := BT.empty
lemma d5_40B4_0PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool d5_40R d5_40G c) d5_40B4_0Pools := trivial
def d5_40B4_0 : List NodeSpec := [([10,1,2,3,4],[],[0,1]),([7,0,1,3,4],[],[0]),([0,8,2,4],[],[0,2]),([0,8,1,2,4],[],[]),([5,0,1,2,4],[],[0]),([0,13,2,3,4],[],[0,2]),([6,0,1,2,4],[],[0])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d5_40B4_0Ok : checkNodesBT d5_40W d5_40G d5_40Mask d5_40B4_0Pools d5_40Autos d5_40Bucket3 4 d5_40B4_0 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d5_40B4_0Mem : ∀ ns ∈ d5_40B4_0, Impossible d5_40G 4 (nodeValsBT d5_40W ns).toFinset := checkNodesBT_mem (by decide) d5_40Pairs d5_40WOk d5_40B4_0PoolsOk d5_40AutosOk d5_40Bucket3Ok d5_40B4_0Ok
def d5_40Nodes4 : List NodeSpec := d5_40B4_0
def d5_40Bucket4 : BT (List (List Nat)) := buildBucketsBT d5_40W d5_40Nodes4
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d5_40Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible d5_40G 4 xs.toFinset) d5_40Bucket4 := buildBucketsBT_of_mem d5_40B4_0Mem
def d5_40B5_0Pools : BT (Option BoundPool) := BT.empty
lemma d5_40B5_0PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool d5_40R d5_40G c) d5_40B5_0Pools := trivial
def d5_40B5_0 : List NodeSpec := [([0,1,2,3,4],[],[0,2,1])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d5_40B5_0Ok : checkNodesBT d5_40W d5_40G d5_40Mask d5_40B5_0Pools d5_40Autos d5_40Bucket4 5 d5_40B5_0 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d5_40B5_0Mem : ∀ ns ∈ d5_40B5_0, Impossible d5_40G 5 (nodeValsBT d5_40W ns).toFinset := checkNodesBT_mem (by decide) d5_40Pairs d5_40WOk d5_40B5_0PoolsOk d5_40AutosOk d5_40Bucket4Ok d5_40B5_0Ok
def d5_40Nodes5 : List NodeSpec := d5_40B5_0
def d5_40Bucket5 : BT (List (List Nat)) := buildBucketsBT d5_40W d5_40Nodes5
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d5_40Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible d5_40G 5 xs.toFinset) d5_40Bucket5 := buildBucketsBT_of_mem d5_40B5_0Mem
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma lb5_40 : Lower d5_40R d5_40G 6 := lower_of_forestBT (essPairs := [(0xaaaaaaaaaaaaaaaa,36,37),(0xcccccccccccccccc,41,43),(0xf0f0f0f0f0f0f0f0,33,37),(0xff00ff00ff00ff00,35,43),(0xffffffff00000000,5,37)]) (by decide +kernel) d5_40Bucket5Ok (by decide +kernel)

def d5_30R : List Nat := varsOf 55
def d5_30G : Nat := 0xe0e0a0a0e0e00000
def d5_30Pos : List Nat := [21,21,21,22,22,22,23,23,29,29,29,30,30,30,31,31,37,37,37,39,39,39,45,45,45,47,47,47,53,53,54,54,54,55,61,61,62,62,62,63]
def d5_30Neg : List Nat := [20,17,5,20,18,6,19,7,28,25,13,28,26,14,27,15,36,33,5,38,35,7,44,41,13,46,43,15,52,49,52,50,38,51,60,57,60,58,46,59]
def d5_30Mask : Nat := fullMask 40
def d5_30Base : List Decor := [(0xaaaaaaaaaaaaaaaa,0x8e3fffc7c7,0x8a2db6c6c6),(0xcccccccccccccccc,0xf3ce38f8f8,0xe38e38f0f0),(0xf0f0f0f0f0f0f0f0,0xffffffffff,0x555b6dadad),(0xffff0000ffff0000,0xfff000ffff,0xbef0005b5b),(0xffffffff00000000,0xffffff0000,0xfff6db0000)]
def d5_30Steps : List (Nat × Nat × Nat) := []
def d5_30W : BT Decor := buildWiresBT 3 d5_30Base d5_30Steps
def d5_30AutoList : List (List (Nat × Nat)) := [[],[(0,4),(1,5)]]
def d5_30Autos : BT (List (Nat × Nat)) := btOfList 2 d5_30AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma d5_30Pairs : goodPairs d5_30G d5_30Pos d5_30Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma d5_30BaseOk : ∀ x ∈ d5_30Base, faithful d5_30Pos d5_30Neg x ∧ x.1 < 2^64 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma d5_30WOk : btAll (fun x => faithful d5_30Pos d5_30Neg x ∧ x.1 < 2^64) d5_30W := buildWiresBT_faithful d5_30BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma d5_30AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw d5_30G = d5_30G) d5_30Autos := btAll_ofList (autos_of (by decide +kernel))
def d5_30SliceList : List (Option (Nat × Nat)) := []
def d5_30Slices : BT (Option (Nat × Nat)) := btOfList 1 d5_30SliceList
lemma d5_30SlicesOk : btAll (fun o => ∀ p, o = some p → Slice d5_30R d5_30G p.1 p.2) d5_30Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice d5_30R d5_30G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def d5_30Empty : BT (List (List Nat)) := BT.empty
lemma d5_30EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible d5_30G (4 - 1) xs.toFinset) d5_30Empty := trivial
def d5_30B4_0Pools : BT (Option BoundPool) := BT.empty
lemma d5_30B4_0PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool d5_30R d5_30G c) d5_30B4_0Pools := trivial
def d5_30B4_0 : List NodeSpec := [([0,1,2,3,4],[],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d5_30B4_0Ok : checkNodesBT d5_30W d5_30G d5_30Mask d5_30B4_0Pools d5_30Autos d5_30Empty 4 d5_30B4_0 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d5_30B4_0Mem : ∀ ns ∈ d5_30B4_0, Impossible d5_30G 4 (nodeValsBT d5_30W ns).toFinset := checkNodesBT_mem (by decide) d5_30Pairs d5_30WOk d5_30B4_0PoolsOk d5_30AutosOk d5_30EmptyOk d5_30B4_0Ok
def d5_30Nodes4 : List NodeSpec := d5_30B4_0
def d5_30Bucket4 : BT (List (List Nat)) := buildBucketsBT d5_30W d5_30Nodes4
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d5_30Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible d5_30G 4 xs.toFinset) d5_30Bucket4 := buildBucketsBT_of_mem d5_30B4_0Mem
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma lb5_30 : Lower d5_30R d5_30G 5 := lower_of_forestBT (essPairs := [(0xaaaaaaaaaaaaaaaa,20,21),(0xcccccccccccccccc,20,22),(0xf0f0f0f0f0f0f0f0,17,21),(0xffff0000ffff0000,5,21),(0xffffffff00000000,5,37)]) (by decide +kernel) d5_30Bucket4Ok (by decide +kernel)

def d5_01R : List Nat := varsOf 62
def d5_01G : Nat := 0xfff0fcf0fff00000
def d5_01Pos : List Nat := [20,20,21,21,22,22,23,23,24,24,25,25,26,26,27,27,28,29,30,31,36,36,37,37,38,38,39,39,42,42,42,43,43,43,44,44,45,45,46,47,52,53,54,55,56,56,57,57,58,59]
def d5_01Neg : List Nat := [16,4,17,5,18,6,19,7,16,8,17,9,18,10,19,11,12,13,14,15,32,4,33,5,34,6,35,7,40,34,10,41,35,11,40,12,41,13,14,15,48,49,50,51,48,40,49,41,50,51]
def d5_01Mask : Nat := fullMask 50
def d5_01Base : List Decor := [(0xcccccccccccccccc,0x30cc3ff0cf0f0,0x30cc36f0cf0f0),(0xf0f0f0f0f0f0f0f0,0xffc0fff00ff,0xe80aaf00aa),(0xff00ff00ff00ff00,0x3f0fff00fff00,0xa0fed00faa00),(0xffff0000ffff0000,0x3ff00000fffff,0x35f0000005555),(0xffffffff00000000,0x3fffffff00000,0x3ff15b5500000)]
def d5_01Steps : List (Nat × Nat × Nat) := []
def d5_01W : BT Decor := buildWiresBT 3 d5_01Base d5_01Steps
def d5_01AutoList : List (List (Nat × Nat)) := [[],[(2,4),(3,5)]]
def d5_01Autos : BT (List (Nat × Nat)) := btOfList 2 d5_01AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma d5_01Pairs : goodPairs d5_01G d5_01Pos d5_01Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma d5_01BaseOk : ∀ x ∈ d5_01Base, faithful d5_01Pos d5_01Neg x ∧ x.1 < 2^64 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma d5_01WOk : btAll (fun x => faithful d5_01Pos d5_01Neg x ∧ x.1 < 2^64) d5_01W := buildWiresBT_faithful d5_01BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma d5_01AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw d5_01G = d5_01G) d5_01Autos := btAll_ofList (autos_of (by decide +kernel))
def d5_01SliceList : List (Option (Nat × Nat)) := []
def d5_01Slices : BT (Option (Nat × Nat)) := btOfList 1 d5_01SliceList
lemma d5_01SlicesOk : btAll (fun o => ∀ p, o = some p → Slice d5_01R d5_01G p.1 p.2) d5_01Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice d5_01R d5_01G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
def d5_01Empty : BT (List (List Nat)) := BT.empty
lemma d5_01EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible d5_01G (4 - 1) xs.toFinset) d5_01Empty := trivial
def d5_01B4_0Pools : BT (Option BoundPool) := BT.empty
lemma d5_01B4_0PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool d5_01R d5_01G c) d5_01B4_0Pools := trivial
def d5_01B4_0 : List NodeSpec := [([0,1,2,3,4],[],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d5_01B4_0Ok : checkNodesBT d5_01W d5_01G d5_01Mask d5_01B4_0Pools d5_01Autos d5_01Empty 4 d5_01B4_0 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d5_01B4_0Mem : ∀ ns ∈ d5_01B4_0, Impossible d5_01G 4 (nodeValsBT d5_01W ns).toFinset := checkNodesBT_mem (by decide) d5_01Pairs d5_01WOk d5_01B4_0PoolsOk d5_01AutosOk d5_01EmptyOk d5_01B4_0Ok
def d5_01Nodes4 : List NodeSpec := d5_01B4_0
def d5_01Bucket4 : BT (List (List Nat)) := buildBucketsBT d5_01W d5_01Nodes4
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma d5_01Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible d5_01G 4 xs.toFinset) d5_01Bucket4 := buildBucketsBT_of_mem d5_01B4_0Mem
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma lb5_01 : Lower d5_01R d5_01G 5 := lower_of_forestBT (essPairs := [(0xcccccccccccccccc,40,42),(0xf0f0f0f0f0f0f0f0,16,20),(0xff00ff00ff00ff00,16,24),(0xffff0000ffff0000,4,20),(0xffffffff00000000,4,36)]) (by decide +kernel) d5_01Bucket4Ok (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma lb5_31 : Lower (varsOf 55) 0xeeeee8e8eaea0000 8 := carry_of (swaps := [(0,2),(1,3)]) (by decide +kernel) lb5_11
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma lb5_51 : Lower (varsOf 31) 0xeee0e8a0eee0e8a0 8 := carry_of (swaps := [(0,4),(1,5)]) (by decide +kernel) lb5_11
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma lb5_00 : Lower (varsOf 62) 0xccc0c000c0c00000 6 := carry_of (swaps := [(0,4),(1,5)]) (by decide +kernel) lb5_40
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma lb5_20 : Lower (varsOf 59) 0xee008800aa000000 6 := carry_of (swaps := [(2,4),(3,5)]) (by decide +kernel) lb5_40
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma lb5_10 : Lower (varsOf 61) 0xaaa0a0a0aaa00000 5 := carry_of (swaps := [(0,2),(1,3)]) (by decide +kernel) lb5_30
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma lb5_50 : Lower (varsOf 31) 0xeae00000eae00000 5 := carry_of (swaps := [(2,4),(3,5)]) (by decide +kernel) lb5_30
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma lb5_21 : Lower (varsOf 59) 0xeeeeeeaaeeee0000 5 := carry_of (swaps := [(0,2),(1,3)]) (by decide +kernel) lb5_01
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma lb5_41 : Lower (varsOf 47) 0xeee0eee0eae0eae0 5 := carry_of (swaps := [(0,4),(1,5)]) (by decide +kernel) lb5_01

def rtR : List Nat := varsOf 63
def rtG : Nat := 0xeee0e8a0eae00000
def rtPos : List Nat := [21,21,21,22,22,22,23,23,25,25,25,27,27,27,29,29,30,30,30,31,37,37,37,39,39,39,43,43,43,43,45,45,45,46,46,46,46,47,53,53,54,54,54,55,57,57,57,58,58,58,58,59,61,62]
def rtNeg : List Nat := [20,17,5,20,18,6,19,7,24,17,9,26,19,11,28,13,28,26,14,15,36,33,5,38,35,7,42,41,35,11,44,41,13,44,42,38,14,15,52,49,52,50,38,51,56,49,41,56,50,42,26,51,60,60]
def rtMask : Nat := fullMask 54
def rtBase : List Decor := [(0xaaaaaaaaaaaaaaaa,0x1878e1fff8ffc7,0x868a1bb68b6c6),(0xcccccccccccccccc,0x2f8f3e3f8f38f8,0xf0e3c378e38f0),(0xf0f0f0f0f0f0f0f0,0x300fffc3ffc0ff,0x30057b42ddc0ad),(0xff00ff00ff00ff00,0x3ff03ffc0fff00,0x36d037ec0fed00),(0xffff0000ffff0000,0x3fffc0000fffff,0x3dbbc000035b5b),(0xffffffff00000000,0x3ffffffff00000,0x3bffceddb00000)]
def rtSteps : List (Nat × Nat × Nat) := [(2,0,4),(3,5,6),(2,1,4),(3,5,8),(2,2,4),(3,5,10),(2,3,4),(3,5,12),(2,0,3),(3,5,14),(1,0,2),(0,4,16),(1,4,16),(3,17,18),(2,19,5),(2,0,2),(3,5,21),(3,2,3),(3,5,23),(3,2,4),(3,5,25),(0,2,4),(1,5,27),(3,28,18),(3,0,1),(3,5,30),(3,0,2),(3,5,32),(3,0,3),(3,5,34),(0,0,1),(3,5,36),(0,0,2),(3,5,38),(0,0,3),(3,5,40),(0,0,4),(3,5,42),(2,0,5),(1,2,4),(3,27,45),(1,46,0),(2,47,5),(0,1,2),(3,5,49),(2,1,5),(0,1,3),(1,0,52),(3,5,53),(1,0,1),(3,5,55),(0,2,3),(3,5,57),(3,5,27),(2,2,5),(3,5,16),(1,1,2),(3,5,62),(0,3,4),(3,5,64),(2,3,5),(1,0,3),(3,5,67),(1,2,3),(3,5,69),(2,4,5),(1,0,4),(3,5,72),(3,5,45),(3,5,18),(3,4,14),(2,2,3),(3,4,77),(1,3,4),(2,5,79),(2,30,45),(0,4,5),(2,1,82),(0,5,16),(2,83,84),(3,4,21),(0,5,45),(2,0,87),(0,8,23),(2,1,2),(3,4,90),(0,2,5),(2,8,92),(2,90,82),(2,1,87),(1,2,8),(3,92,96),(3,4,5),(0,98,23),(3,4,23),(2,12,92),(2,23,82),(1,2,12),(3,87,103),(3,87,3),(2,5,45),(1,1,4),(2,5,107),(2,12,49),(2,98,49),(3,4,30),(3,4,16),(2,1,38),(0,112,113),(2,8,38),(3,4,32),(3,4,34),(2,5,72),(3,38,16),(0,98,119),(2,119,4),(2,119,82),(2,98,38),(2,8,119),(3,4,36),(3,32,8),(3,4,38),(2,98,119),(3,4,40),(0,5,6),(2,0,82),(1,0,90),(2,132,4),(2,132,82),(3,32,12),(1,0,23),(3,4,136),(3,82,136),(3,32,98),(3,2,5),(1,0,140),(2,141,4),(3,4,49),(0,8,16),(2,5,8),(3,145,16),(0,98,52),(3,4,52),(3,82,52),(2,5,12),(2,1,150),(0,5,8),(1,71,152),(0,1,57),(1,154,0),(2,155,4),(1,0,49),(3,4,157),(3,82,157),(3,4,53),(3,82,53),(0,52,5),(1,162,157),(2,163,4),(0,1,5),(1,0,165),(2,166,4),(3,4,55),(3,4,57),(0,5,10),(2,2,82),(1,45,36),(3,4,172),(1,2,36),(3,82,174),(0,98,16),(1,0,92),(2,177,4),(2,16,82),(1,2,165),(3,4,180),(0,5,12),(2,3,82),(3,4,67),(1,1,3),(3,4,185),(3,4,69),(1,0,5),(3,4,188),(1,2,5),(3,4,190),(1,3,5),(3,4,192),(1,4,5),(3,82,194),(3,3,21),(2,4,69),(2,5,69),(0,3,5),(2,46,199),(3,3,32),(2,5,67),(3,42,72),(2,203,199),(2,119,64),(3,3,38),(0,4,14),(0,5,14),(2,0,199),(1,4,165),(0,3,210),(3,211,0),(2,0,64),(1,10,209),(2,132,64),(2,47,3),(3,64,141),(2,1,3),(3,199,1),(0,3,72),(2,1,220),(1,6,219),(3,64,165),(2,3,98),(2,1,224),(2,1,64),(0,5,64),(3,227,1),(1,10,219),(3,64,157),(3,64,166),(0,4,77),(2,2,199),(2,2,211),(3,220,2),(1,6,233),(2,2,64),(3,227,2),(1,30,2),(3,64,239),(3,0,5),(1,2,241),(3,64,242),(3,64,174),(3,3,16),(3,199,16),(2,3,8),(3,247,16),(3,64,177),(0,0,5),(1,2,250),(3,64,251),(3,224,16),(3,64,16),(3,227,16),(3,64,180),(3,3,4),(0,5,257),(2,4,199),(3,3,72),(3,3,45),(3,199,45),(3,3,5),(3,3,188),(3,199,192),(3,247,5),(3,64,79),(2,5,64),(3,2,30),(3,17,1),(3,269,4),(3,271,5),(2,3,16),(2,4,16),(3,84,4),(2,5,16),(0,19,5),(0,16,82),(3,278,5),(1,2,40),(0,4,280),(3,281,5),(1,42,57),(0,4,283),(3,284,5),(0,64,16),(3,286,5),(0,3,36),(1,288,2),(0,4,289),(3,290,5),(3,2,36),(0,46,36),(0,3,21),(2,3,27),(0,0,45),(0,295,296),(3,27,40),(0,4,21),(0,5,21),(2,0,92),(0,46,0),(3,241,46),(3,46,5),(2,0,304),(2,0,27),(1,21,148),(1,21,152),(3,27,16),(1,182,21),(3,30,46),(0,23,1),(0,46,52),(3,27,52),(0,4,90),(0,90,5),(2,1,92),(0,46,1),(3,46,165),(3,319,1),(2,1,27),(1,316,98),(2,1,57),(3,27,53),(0,1,45),(1,325,0),(2,326,27),(0,4,23),(0,5,23),(2,3,92),(0,72,57),(3,331,3),(3,152,2),(3,333,3),(0,46,199),(0,46,3),(3,304,3),(1,2,64),(3,27,338),(0,295,18),(3,27,199),(2,2,98),(3,342,3),(0,5,27),(3,344,3),(3,2,67),(1,0,199),(3,27,347),(0,5,25),(2,4,92),(3,2,72),(3,2,188),(3,2,194),(3,92,190),(3,27,72),(2,5,27),(0,356,18),(1,86,46),(3,57,69),(2,4,57),(2,5,57),(2,0,1),(0,3,362),(0,5,362),(2,0,165),(2,0,52),(2,0,162),(1,366,10),(2,0,49),(3,46,36),(3,370,0),(0,4,49),(3,372,0),(3,1,2),(2,2,165),(0,1,4),(2,2,376),(2,2,52),(3,162,16),(0,4,52),(3,380,16),(3,1,3),(3,165,3),(3,1,4),(3,1,5),(1,4,52),(3,376,386),(3,52,185),(3,162,185),(2,4,52),(3,52,5),(1,391,6),(3,380,5),(3,49,62),(2,1,140),(3,395,3),(2,3,49),(3,46,1),(3,398,3),(2,3,376),(1,23,400),(2,4,49),(2,5,49),(0,2,30),(0,3,30),(0,4,30),(0,5,30),(3,250,1),(3,100,0),(3,409,1),(0,45,36),(3,411,1),(2,1,42),(3,40,1),(3,341,0),(3,415,1),(3,38,165),(3,370,1),(1,30,321),(1,30,46),(0,3,32),(0,4,32),(0,5,32),(2,2,250),(0,203,2),(2,2,42),(2,2,40),(0,4,34),(0,5,34),(2,3,250),(2,3,42),(3,0,338),(3,0,69),(3,0,4),(0,5,434),(2,4,250),(1,16,82),(3,0,437),(3,0,45),(3,0,79),(3,0,190),(3,0,194),(2,5,42),(2,4,40),(2,5,40),(0,119,4),(3,119,82),(3,447,4),(2,3,38),(3,46,0),(3,450,3),(1,34,46),(2,4,38),(1,274,119),(2,5,38),(2,4,36),(2,5,36),(0,2,36),(3,434,52),(1,10,288),(0,4,36),(0,5,36),(2,1,241),(3,439,1),(1,100,36),(1,0,10),(0,466,1),(1,0,12),(0,468,1),(3,434,165),(1,0,98),(0,471,1),(2,1,434),(3,435,1),(1,10,462),(1,10,36),(1,10,463),(1,182,36),(2,1,34),(3,429,1),(1,10,479),(0,141,1),(2,1,32),(1,46,36),(0,484,1),(0,484,3),(3,46,40),(0,3,38),(0,4,38),(0,356,296),(3,490,0),(3,203,2),(0,5,38),(2,0,140),(2,2,241),(2,0,25),(1,148,38),(1,152,38),(2,2,434),(1,112,38),(2,0,23),(1,219,38),(2,2,34),(1,259,38),(3,293,0),(3,314,0),(3,21,132),(3,119,4),(3,302,47),(1,0,25),(3,21,510),(3,119,5),(1,276,38),(0,119,82),(3,514,5),(1,2,52),(3,434,516),(1,38,376),(0,0,518),(0,0,62),(3,434,180),(0,4,40),(3,203,3),(0,40,45),(0,5,40),(2,0,263),(2,3,241),(2,0,257),(1,91,40),(3,439,3),(1,106,40),(1,0,8),(0,532,3),(1,152,40),(0,466,3),(1,10,525),(1,10,40),(1,10,527),(3,434,199),(0,3,471),(2,3,434),(1,227,2),(0,0,542),(0,0,338),(1,162,338),(0,545,0),(0,0,69),(1,2,199),(3,434,548),(0,5,42),(2,0,98),(2,4,241),(2,0,12),(2,0,10),(2,0,8),(3,152,0),(3,148,0),(0,0,283),(3,106,0),(3,241,45),(3,91,0),(2,0,71),(2,0,51),(0,0,190),(0,0,192),(1,0,51),(1,0,60),(1,0,66),(1,0,71),(1,81,0),(1,100,0),(1,106,0),(3,434,210),(1,8,42),(1,144,0),(1,148,250),(1,148,0),(0,532,5),(1,152,0),(3,436,45),(1,4,92),(3,434,581),(1,10,42),(1,169,0),(0,466,5),(1,10,250),(1,170,0),(1,171,0),(0,468,5),(1,182,0),(2,5,434),(1,0,218),(1,219,0),(1,0,77),(1,233,0),(1,237,0),(2,4,34),(3,429,45),(2,5,34),(1,10,599),(0,30,46),(1,601,0),(0,602,3),(1,314,0),(0,604,5),(1,316,0),(2,30,92),(1,607,0),(0,203,57),(3,609,3),(0,141,3),(2,3,32),(1,46,250),(0,613,3),(1,357,0),(0,615,3),(0,47,3),(2,241,46),(3,618,3),(1,23,541),(1,25,40),(1,46,40),(1,3,27),(0,47,623),(1,329,0),(1,340,0),(1,341,0),(2,4,32),(2,5,32),(0,47,5),(3,417,4),(1,390,38),(1,391,38),(1,375,0),(1,377,0),(1,378,0),(2,3,30),(3,407,3),(1,10,637),(1,0,382),(1,383,0),(3,30,4),(3,30,45),(3,407,45),(2,5,30),(1,0,385),(1,10,645),(3,405,5),(2,30,46),(3,649,3),(3,46,52),(0,46,165),(3,652,1),(0,1,92),(2,1,25),(3,341,1),(3,23,1),(3,46,3),(2,0,658),(3,659,1),(3,34,46),(3,661,1),(3,293,1),(3,490,1),(3,21,1),(1,203,2),(0,666,1),(3,298,1),(0,52,16),(3,391,16),(3,390,16),(1,0,57),(0,1,672),(0,280,1),(0,376,16),(1,27,36),(0,1,676),(2,46,36),(3,678,1),(1,2,42),(0,680,1),(0,165,16),(1,92,36),(0,1,683),(0,251,1),(0,1,16),(3,276,1),(3,274,1),(2,4,165),(3,689,16),(2,34,27),(3,691,1),(3,273,1),(3,383,16),(3,378,16),(0,52,45),(1,6,162),(1,98,162),(1,30,162),(3,212,1),(2,1,14),(0,1,347),(0,1,338),(1,220,2),(0,704,1),(3,200,1),(0,1,548),(0,1,69),(1,64,16),(0,709,1),(0,5,376),(2,1,98),(2,1,12),(3,182,1),(3,112,1),(2,1,10),(3,170,1),(2,1,6),(3,130,1),(1,119,4),(0,720,1),(0,1,72),(3,118,1),(1,4,57),(0,1,724),(3,106,1),(3,100,1),(3,86,1),(0,3,16),(1,4,729),(0,1,730),(1,72,57),(0,1,732),(1,40,45),(0,734,1),(0,5,72),(1,2,736),(0,1,737),(0,1,437),(1,84,4),(0,740,1),(0,1,172),(2,98,16),(3,743,1),(1,4,199),(0,1,745),(0,1,79),(2,1,44),(0,1,188),(0,1,190),(0,1,194),(1,1,44),(1,1,6),(1,112,376),(0,754,5),(2,5,384),(1,1,14),(1,21,376),(1,302,1),(1,23,162),(2,3,374),(1,46,165),(0,762,3),(1,46,52),(1,32,376),(1,154,42),(1,40,49),(1,40,395),(0,4,157),(1,372,0),(1,649,0),(1,42,654),(1,42,49),(1,42,395),(1,0,654),(1,250,49),(1,395,0),(1,42,657),(1,250,657),(1,657,0),(1,49,599),(1,38,162),(1,1,38),(0,326,3),(0,3,166),(0,163,3),(0,3,55),(1,0,380),(0,45,53),(0,5,53),(1,0,162),(1,40,376),(1,40,712),(1,376,527),(1,40,325),(0,163,5),(0,4,55),(1,0,376),(1,712,0),(1,716,0),(1,1,42),(1,296,742),(1,296,1),(0,5,55),(1,1,250),(0,4,57),(3,46,199),(0,46,5),(3,808,3),(0,5,57),(2,3,140),(2,3,25),(0,2,67),(2,4,140),(2,2,12),(1,2,6),(3,10,816),(3,10,103),(2,2,8),(2,2,6),(0,2,72),(1,6,27),(2,2,66),(0,2,188),(0,2,194),(1,2,44),(1,2,71),(1,111,2),(1,125,2),(1,6,92),(1,148,2),(1,152,2),(2,5,25),(1,2,98),(1,213,2),(2,4,23),(1,2,257),(2,5,23),(3,318,3),(3,90,3),(2,4,90),(2,5,90),(3,314,5),(3,302,3),(2,3,21),(1,2,34),(2,4,21),(1,439,27),(1,2,434),(2,5,21),(0,666,5),(3,298,5),(1,444,2),(1,456,2),(1,36,57),(1,57,463),(1,463,27),(1,461,2),(1,462,2),(1,2,463),(1,479,92),(1,479,2),(1,36,838),(2,46,0),(3,864,3),(3,276,3),(1,0,658),(1,27,525),(1,27,40),(1,92,40),(1,527,2),(3,98,16),(3,276,4),(3,12,16),(1,296,27),(1,0,27),(1,342,0),(1,814,0),(3,8,16),(1,879,0),(0,16,386),(0,16,210),(1,42,92),(0,16,745),(3,274,5),(3,273,4),(3,691,5),(1,259,84),(3,273,5),(1,0,838),(1,599,2),(3,269,3),(3,269,5),(1,57,722),(1,27,162),(0,5,516),(1,2,376),(1,92,722),(1,2,722),(0,5,62),(1,376,729),(1,27,785),(1,376,16),(2,4,263),(2,3,10),(3,152,3),(3,143,3),(2,3,6),(3,125,3),(3,111,3),(1,4,686),(0,3,911),(1,707,4),(0,3,913),(0,199,45),(0,3,45),(3,106,3),(3,91,3),(3,86,3),(0,3,172),(1,0,87),(0,3,921),(0,3,732),(2,3,71),(2,3,60),(2,3,44),(0,3,188),(0,3,190),(0,3,194),(1,3,44),(1,3,60),(1,3,6),(2,5,257),(1,3,98),(1,3,21),(2,4,77),(1,3,25),(2,5,77),(1,3,140),(1,46,199),(1,3,434),(1,3,241),(1,38,64),(1,3,38),(0,944,18),(0,4,67),(1,0,64),(0,45,347),(0,45,67),(1,0,916),(0,5,950),(0,5,67),(1,3,250),(1,49,64),(1,742,3),(0,4,69),(0,338,5),(1,92,64),(1,224,2),(0,623,18),(0,5,69),(0,709,5),(1,3,16),(2,4,66),(2,4,44),(0,4,188),(0,4,190),(1,4,44),(1,4,60),(1,4,66),(1,4,14),(1,4,77),(1,4,263),(1,269,4),(3,112,5),(1,743,4),(1,21,82),(1,4,21),(1,4,90),(1,329,4),(1,4,23),(2,5,10),(1,4,140),(1,4,374),(3,148,5),(3,143,5),(1,4,30),(1,4,32),(1,427,4),(1,4,34),(2,5,6),(1,4,241),(3,125,5),(1,288,4),(1,462,4),(1,4,36),(1,38,82),(1,493,4),(1,4,38),(1,4,40),(3,66,72),(3,51,72),(1,0,82),(0,72,190),(1,4,250),(3,111,5),(1,4,49),(1,4,162),(1,2,82),(3,100,5),(3,91,5),(0,734,5),(0,5,437),(1,112,82),(0,28,18),(1,17,1013),(0,5,79),(1,3,82),(1,4,67),(1,4,69),(1,5,6),(1,5,10),(1,5,12),(1,257,5),(1,5,21),(1,5,25),(1,5,362),(1,5,32),(1,446,5),(1,5,38),(1,5,40),(1,5,42),(1,5,55),(1,5,57),(1,17,5),(1,5,16),(1,5,64),(1,5,72),(1,5,45),(1,5,79)]
def rtW : BT Decor := buildWiresBT 11 rtBase rtSteps
def rtAutoList : List (List (Nat × Nat)) := [[],[(2,4),(3,5)],[(0,2),(1,3)],[(0,2),(1,3),(2,4),(3,5)],[(0,2),(0,4),(1,3),(1,5)],[(0,4),(1,5)]]
def rtAutos : BT (List (Nat × Nat)) := btOfList 3 rtAutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma rtPairs : goodPairs rtG rtPos rtNeg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma rtBaseOk : ∀ x ∈ rtBase, faithful rtPos rtNeg x ∧ x.1 < 2^64 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma rtWOk : btAll (fun x => faithful rtPos rtNeg x ∧ x.1 < 2^64) rtW := buildWiresBT_faithful rtBaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma rtAutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw rtG = rtG) rtAutos := btAll_ofList (autos_of (by decide +kernel))
def rtSliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 2,8),some (subcubeFast 0 8,8),some (subcubeFast 0 32,8),some (subcubeFast 1 0,6),some (subcubeFast 4 0,6),some (subcubeFast 16 0,6),some (subcubeFast 2 0,5),some (subcubeFast 8 0,5),some (subcubeFast 32 0,5),some (subcubeFast 0 1,5),some (subcubeFast 0 4,5),some (subcubeFast 0 16,5),some (subcubeFast 1 2,5),some (subcubeFast 1 8,5),some (subcubeFast 1 32,5),some (subcubeFast 4 2,5),some (subcubeFast 0 10,5),some (subcubeFast 16 2,5),some (subcubeFast 0 34,5),some (subcubeFast 4 8,5),some (subcubeFast 4 32,5),some (subcubeFast 16 8,5),some (subcubeFast 0 40,5),some (subcubeFast 16 32,5)]
def rtSlices : BT (Option (Nat × Nat)) := btOfList 5 rtSliceList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma rtSlice0 : Slice rtR rtG (subcubeFast 0 2) 8 := slice_fast_direct (zDead := 0) (qRoots := varsOf 61) (qGoal := 0xfff0faa0faf00000) (by decide +kernel) lb5_11
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma rtSlice1 : Slice rtR rtG (subcubeFast 0 8) 8 := slice_fast_direct (zDead := 0) (qRoots := varsOf 55) (qGoal := 0xeeeee8e8eaea0000) (by decide +kernel) lb5_31
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma rtSlice2 : Slice rtR rtG (subcubeFast 0 32) 8 := slice_fast_direct (zDead := 0) (qRoots := varsOf 31) (qGoal := 0xeee0e8a0eee0e8a0) (by decide +kernel) lb5_51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma rtSlice3 : Slice rtR rtG (subcubeFast 1 0) 6 := slice_fast_direct (zDead := 0) (qRoots := varsOf 62) (qGoal := 0xccc0c000c0c00000) (by decide +kernel) lb5_00
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma rtSlice4 : Slice rtR rtG (subcubeFast 4 0) 6 := slice_fast_direct (zDead := 0) (qRoots := varsOf 59) (qGoal := 0xee008800aa000000) (by decide +kernel) lb5_20
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma rtSlice5 : Slice rtR rtG (subcubeFast 16 0) 6 := slice_fast_direct (zDead := 0) (qRoots := varsOf 47) (qGoal := 0xe8a0e8a000000000) (by decide +kernel) lb5_40
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma rtSlice6 : Slice rtR rtG (subcubeFast 2 0) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 61) (qGoal := 0xaaa0a0a0aaa00000) (by decide +kernel) lb5_10
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma rtSlice7 : Slice rtR rtG (subcubeFast 8 0) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 55) (qGoal := 0xe0e0a0a0e0e00000) (by decide +kernel) lb5_30
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma rtSlice8 : Slice rtR rtG (subcubeFast 32 0) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 31) (qGoal := 0xeae00000eae00000) (by decide +kernel) lb5_50
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma rtSlice9 : Slice rtR rtG (subcubeFast 0 1) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 62) (qGoal := 0xfff0fcf0fff00000) (by decide +kernel) lb5_01
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma rtSlice10 : Slice rtR rtG (subcubeFast 0 4) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 59) (qGoal := 0xeeeeeeaaeeee0000) (by decide +kernel) lb5_21
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma rtSlice11 : Slice rtR rtG (subcubeFast 0 16) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 47) (qGoal := 0xeee0eee0eae0eae0) (by decide +kernel) lb5_41
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma rtSlice12 : Slice rtR rtG (subcubeFast 1 2) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 60) (qGoal := 0xfff0f000f0f00000) (by decide +kernel) lb4_0011
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma rtSlice13 : Slice rtR rtG (subcubeFast 1 8) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 54) (qGoal := 0xccccc0c0c0c00000) (by decide +kernel) lb4_0031
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma rtSlice14 : Slice rtR rtG (subcubeFast 1 32) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 30) (qGoal := 0xccc0c000ccc0c000) (by decide +kernel) lb4_0051
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma rtSlice15 : Slice rtR rtG (subcubeFast 4 2) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 57) (qGoal := 0xff00aa00aa000000) (by decide +kernel) lb4_1120
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma rtSlice16 : Slice rtR rtG (subcubeFast 0 10) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 53) (qGoal := 0xfffffafafafa0000) (by decide +kernel) lb4_1131
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma rtSlice17 : Slice rtR rtG (subcubeFast 16 2) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 45) (qGoal := 0xfaa0faa000000000) (by decide +kernel) lb4_1140
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma rtSlice18 : Slice rtR rtG (subcubeFast 0 34) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 29) (qGoal := 0xfff0faa0fff0faa0) (by decide +kernel) lb4_1151
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma rtSlice19 : Slice rtR rtG (subcubeFast 4 8) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 51) (qGoal := 0xeeee8888aaaa0000) (by decide +kernel) lb4_2031
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma rtSlice20 : Slice rtR rtG (subcubeFast 4 32) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 27) (qGoal := 0xee008800ee008800) (by decide +kernel) lb4_2051
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma rtSlice21 : Slice rtR rtG (subcubeFast 16 8) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 39) (qGoal := 0xe8e8e8e800000000) (by decide +kernel) lb4_3140
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma rtSlice22 : Slice rtR rtG (subcubeFast 0 40) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 23) (qGoal := 0xeeeee8e8eeeee8e8) (by decide +kernel) lb4_3151
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma rtSlice23 : Slice rtR rtG (subcubeFast 16 32) 5 := slice_fast_direct (zDead := 0) (qRoots := varsOf 15) (qGoal := 0xe8a0e8a0e8a0e8a0) (by decide +kernel) lb4_4051
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma rtSlicesOk : btAll (fun o => ∀ p, o = some p → Slice rtR rtG p.1 p.2) rtSlices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice rtR rtG p.1 p.2) (forall_cons (fun _ h => by cases h; exact rtSlice0) (forall_cons (fun _ h => by cases h; exact rtSlice1) (forall_cons (fun _ h => by cases h; exact rtSlice2) (forall_cons (fun _ h => by cases h; exact rtSlice3) (forall_cons (fun _ h => by cases h; exact rtSlice4) (forall_cons (fun _ h => by cases h; exact rtSlice5) (forall_cons (fun _ h => by cases h; exact rtSlice6) (forall_cons (fun _ h => by cases h; exact rtSlice7) (forall_cons (fun _ h => by cases h; exact rtSlice8) (forall_cons (fun _ h => by cases h; exact rtSlice9) (forall_cons (fun _ h => by cases h; exact rtSlice10) (forall_cons (fun _ h => by cases h; exact rtSlice11) (forall_cons (fun _ h => by cases h; exact rtSlice12) (forall_cons (fun _ h => by cases h; exact rtSlice13) (forall_cons (fun _ h => by cases h; exact rtSlice14) (forall_cons (fun _ h => by cases h; exact rtSlice15) (forall_cons (fun _ h => by cases h; exact rtSlice16) (forall_cons (fun _ h => by cases h; exact rtSlice17) (forall_cons (fun _ h => by cases h; exact rtSlice18) (forall_cons (fun _ h => by cases h; exact rtSlice19) (forall_cons (fun _ h => by cases h; exact rtSlice20) (forall_cons (fun _ h => by cases h; exact rtSlice21) (forall_cons (fun _ h => by cases h; exact rtSlice22) (forall_cons (fun _ h => by cases h; exact rtSlice23) (fun _ h => (List.not_mem_nil h).elim)))))))))))))))))))))))))
def rtPoolSpecList : List (Option PoolSpec) := [some (0,[]),some (0,[(0,0,2)]),some (0,[(1,0,2)]),some (0,[(2,0,2)]),some (0,[(3,0,2)]),some (0,[(0,0,3)]),some (0,[(1,0,3)]),some (0,[(2,0,3)]),some (0,[(3,0,3)]),some (0,[(0,0,4)]),some (0,[(1,0,4)]),some (0,[(2,0,4)]),some (0,[(3,0,4)]),some (0,[(0,0,5)]),some (0,[(1,0,5)]),some (0,[(2,0,5)]),some (0,[(3,0,5)]),some (0,[(0,2,3)]),some (0,[(1,2,3)]),some (0,[(2,2,3)]),some (0,[(3,2,3)]),some (0,[(0,2,4)]),some (0,[(1,2,4)]),some (0,[(2,2,4)]),some (0,[(3,2,4)]),some (0,[(0,2,5)]),some (0,[(1,2,5)]),some (0,[(2,2,5)]),some (0,[(3,2,5)]),some (0,[(0,3,4)]),some (0,[(1,3,4)]),some (0,[(2,3,4)]),some (0,[(3,3,4)]),some (0,[(0,3,5)]),some (0,[(1,3,5)]),some (0,[(2,3,5)]),some (0,[(3,3,5)]),some (0,[(0,4,5)]),some (0,[(1,4,5)]),some (0,[(2,4,5)]),some (0,[(3,4,5)]),some (0,[(0,0,2),(0,3,38)]),some (0,[(0,0,2),(1,3,38)]),some (0,[(0,0,2),(2,3,38)]),some (0,[(0,0,2),(3,3,38)]),some (0,[(0,0,2),(0,4,38)]),some (0,[(0,0,2),(1,4,38)]),some (0,[(0,0,2),(2,4,38)]),some (0,[(0,0,2),(3,4,38)]),some (0,[(0,0,2),(0,5,38)]),some (0,[(0,0,2),(1,5,38)]),some (0,[(0,0,2),(2,5,38)]),some (0,[(0,0,2),(3,5,38)]),some (0,[(1,0,2),(3,0,16)]),some (0,[(1,0,2),(3,2,16)]),some (0,[(1,0,2),(0,3,16)]),some (0,[(1,0,2),(1,3,16)]),some (0,[(1,0,2),(2,3,16)]),some (0,[(1,0,2),(3,3,16)]),some (0,[(1,0,2),(0,4,16)]),some (0,[(1,0,2),(1,4,16)]),some (0,[(1,0,2),(2,4,16)]),some (0,[(1,0,2),(3,4,16)]),some (0,[(1,0,2),(0,5,16)]),some (0,[(1,0,2),(1,5,16)]),some (0,[(1,0,2),(2,5,16)]),some (0,[(1,0,2),(3,5,16)]),some (0,[(2,0,2),(0,3,21)]),some (0,[(2,0,2),(1,3,21)]),some (0,[(2,0,2),(2,3,21)]),some (0,[(2,0,2),(3,3,21)]),some (0,[(2,0,2),(0,4,21)]),some (0,[(2,0,2),(1,4,21)]),some (0,[(2,0,2),(2,4,21)]),some (0,[(2,0,2),(3,4,21)]),some (0,[(2,0,2),(0,5,21)]),some (0,[(2,0,2),(2,5,21)]),some (0,[(2,0,2),(3,5,21)]),some (0,[(3,0,2),(0,3,32)]),some (0,[(3,0,2),(2,3,32)]),some (0,[(3,0,2),(3,3,32)]),some (0,[(3,0,2),(0,4,32)]),some (0,[(3,0,2),(1,4,32)]),some (0,[(3,0,2),(2,4,32)]),some (0,[(3,0,2),(3,4,32)]),some (0,[(3,0,2),(0,5,32)]),some (0,[(3,0,2),(2,5,32)]),some (0,[(3,0,2),(3,5,32)]),some (0,[(0,0,3),(1,2,40)]),some (0,[(0,0,3),(2,2,40)]),some (0,[(0,0,3),(0,4,40)]),some (0,[(0,0,3),(1,4,40)]),some (0,[(0,0,3),(2,4,40)]),some (0,[(0,0,3),(3,4,40)]),some (0,[(0,0,3),(0,5,40)]),some (0,[(0,0,3),(1,5,40)]),some (0,[(0,0,3),(2,5,40)]),some (0,[(0,0,3),(3,5,40)]),some (0,[(1,0,3),(3,0,67)]),some (0,[(1,0,3),(0,2,67)]),some (0,[(1,0,3),(3,2,67)]),some (0,[(1,0,3),(0,4,67)]),some (0,[(1,0,3),(1,4,67)]),some (0,[(1,0,3),(3,4,67)]),some (0,[(1,0,3),(0,5,67)]),some (0,[(1,0,3),(2,5,67)]),some (0,[(1,0,3),(3,5,67)]),some (0,[(2,0,3),(0,4,14)]),some (0,[(2,0,3),(1,4,14)]),some (0,[(2,0,3),(3,4,14)]),some (0,[(2,0,3),(0,5,14)]),some (0,[(2,0,3),(3,5,14)]),some (0,[(3,0,3),(1,2,34)]),some (0,[(3,0,3),(2,2,34)]),some (0,[(3,0,3),(0,4,34)]),some (0,[(3,0,3),(1,4,34)]),some (0,[(3,0,3),(2,4,34)]),some (0,[(3,0,3),(3,4,34)]),some (0,[(3,0,3),(0,5,34)]),some (0,[(3,0,3),(2,5,34)]),some (0,[(3,0,3),(3,5,34)]),some (0,[(0,0,4),(2,0,42)]),some (0,[(0,0,4),(1,2,42)]),some (0,[(0,0,4),(2,2,42)]),some (0,[(0,0,4),(2,3,42)]),some (0,[(0,0,4),(2,4,42)]),some (0,[(0,0,4),(0,5,42)]),some (0,[(0,0,4),(1,5,42)]),some (0,[(0,0,4),(2,5,42)]),some (0,[(0,0,4),(3,5,42)]),some (0,[(1,0,4),(3,0,72)]),some (0,[(1,0,4),(0,2,72)]),some (0,[(1,0,4),(3,2,72)]),some (0,[(1,0,4),(0,3,72)]),some (0,[(1,0,4),(3,3,72)]),some (0,[(1,0,4),(3,4,72)]),some (0,[(1,0,4),(0,5,72)]),some (0,[(1,0,4),(1,5,72)]),some (0,[(1,0,4),(2,5,72)]),some (0,[(2,0,4),(1,2,6)]),some (0,[(2,0,4),(2,2,6)]),some (0,[(2,0,4),(1,3,6)]),some (0,[(2,0,4),(2,3,6)]),some (0,[(2,0,4),(0,5,6)]),some (0,[(2,0,4),(1,5,6)]),some (0,[(2,0,4),(2,5,6)]),some (0,[(2,0,4),(3,5,6)]),some (0,[(3,0,4),(1,2,434)]),some (0,[(3,0,4),(2,2,434)]),some (0,[(3,0,4),(1,3,434)]),some (0,[(3,0,4),(2,3,434)]),some (0,[(3,0,4),(0,5,434)]),some (0,[(3,0,4),(2,5,434)]),some (0,[(0,0,5),(1,2,250)]),some (0,[(0,0,5),(2,2,250)]),some (0,[(0,0,5),(1,3,250)]),some (0,[(0,0,5),(2,3,250)]),some (0,[(0,0,5),(1,4,250)]),some (0,[(0,0,5),(2,4,250)]),some (0,[(0,0,5),(2,5,250)]),some (0,[(1,0,5),(0,2,188)]),some (0,[(1,0,5),(3,2,188)]),some (0,[(1,0,5),(0,3,188)]),some (0,[(1,0,5),(3,3,188)]),some (0,[(1,0,5),(0,4,188)]),some (0,[(1,0,5),(3,4,188)]),some (0,[(2,0,5),(1,2,44)]),some (0,[(2,0,5),(1,3,44)]),some (0,[(2,0,5),(2,3,44)]),some (0,[(2,0,5),(1,4,44)]),some (0,[(3,0,5),(1,2,241)]),some (0,[(3,0,5),(2,2,241)]),some (0,[(3,0,5),(1,3,241)]),some (0,[(3,0,5),(2,3,241)]),some (0,[(3,0,5),(1,4,241)]),some (0,[(3,0,5),(2,4,241)]),some (0,[(0,2,3),(1,0,57)]),some (0,[(0,2,3),(0,4,57)]),some (0,[(0,2,3),(1,4,57)]),some (0,[(0,2,3),(2,4,57)]),some (0,[(0,2,3),(3,4,57)]),some (0,[(0,2,3),(0,5,57)]),some (0,[(0,2,3),(1,5,57)]),some (0,[(0,2,3),(2,5,57)]),some (0,[(0,2,3),(3,5,57)]),some (0,[(1,2,3),(0,0,69)]),some (0,[(1,2,3),(3,0,69)]),some (0,[(1,2,3),(3,2,69)]),some (0,[(1,2,3),(0,4,69)]),some (0,[(1,2,3),(1,4,69)]),some (0,[(1,2,3),(2,4,69)]),some (0,[(1,2,3),(3,4,69)]),some (0,[(1,2,3),(0,5,69)]),some (0,[(1,2,3),(2,5,69)]),some (0,[(1,2,3),(3,5,69)]),some (0,[(2,2,3),(1,0,77)]),some (0,[(2,2,3),(0,4,77)]),some (0,[(2,2,3),(1,4,77)]),some (0,[(2,2,3),(2,4,77)]),some (0,[(2,2,3),(3,4,77)]),some (0,[(2,2,3),(2,5,77)]),some (0,[(3,2,3),(1,0,23)]),some (0,[(3,2,3),(2,0,23)]),some (0,[(3,2,3),(0,4,23)]),some (0,[(3,2,3),(1,4,23)]),some (0,[(3,2,3),(2,4,23)]),some (0,[(3,2,3),(3,4,23)]),some (0,[(3,2,3),(0,5,23)]),some (0,[(3,2,3),(2,5,23)]),some (0,[(3,2,3),(3,5,23)]),some (0,[(0,2,4),(1,0,27)]),some (0,[(0,2,4),(2,0,27)]),some (0,[(0,2,4),(2,2,27)]),some (0,[(0,2,4),(1,3,27)]),some (0,[(0,2,4),(2,3,27)]),some (0,[(0,2,4),(0,5,27)]),some (0,[(0,2,4),(1,5,27)]),some (0,[(0,2,4),(2,5,27)]),some (0,[(1,2,4),(0,0,45)]),some (0,[(1,2,4),(3,0,45)]),some (0,[(1,2,4),(3,2,45)]),some (0,[(1,2,4),(0,3,45)]),some (0,[(1,2,4),(3,3,45)]),some (0,[(1,2,4),(3,4,45)]),some (0,[(1,2,4),(0,5,45)]),some (0,[(1,2,4),(1,5,45)]),some (0,[(1,2,4),(2,5,45)]),some (0,[(1,2,4),(3,5,45)]),some (0,[(2,2,4),(1,0,10)]),some (0,[(2,2,4),(2,0,10)]),some (0,[(2,2,4),(2,3,10)]),some (0,[(2,2,4),(0,5,10)]),some (0,[(2,2,4),(1,5,10)]),some (0,[(2,2,4),(2,5,10)]),some (0,[(2,2,4),(3,5,10)]),some (0,[(3,2,4),(1,0,25)]),some (0,[(3,2,4),(2,0,25)]),some (0,[(3,2,4),(1,3,25)]),some (0,[(3,2,4),(2,3,25)]),some (0,[(3,2,4),(0,5,25)]),some (0,[(3,2,4),(2,5,25)]),some (0,[(0,2,5),(1,0,92)]),some (0,[(0,2,5),(2,3,92)]),some (0,[(0,2,5),(1,4,92)]),some (0,[(0,2,5),(2,4,92)]),some (0,[(0,2,5),(2,5,92)]),some (0,[(1,2,5),(0,0,190)]),some (0,[(1,2,5),(3,0,190)]),some (0,[(1,2,5),(0,3,190)]),some (0,[(1,2,5),(0,4,190)]),some (0,[(1,2,5),(3,4,190)]),some (0,[(2,2,5),(1,0,60)]),some (0,[(2,2,5),(1,3,60)]),some (0,[(2,2,5),(2,3,60)]),some (0,[(2,2,5),(1,4,60)]),some (0,[(3,2,5),(1,0,140)]),some (0,[(3,2,5),(2,0,140)]),some (0,[(3,2,5),(1,3,140)]),some (0,[(3,2,5),(2,3,140)]),some (0,[(3,2,5),(1,4,140)]),some (0,[(3,2,5),(2,4,140)]),some (0,[(0,3,4),(1,0,64)]),some (0,[(0,3,4),(2,0,64)]),some (0,[(0,3,4),(1,2,64)]),some (0,[(0,3,4),(2,2,64)]),some (0,[(0,3,4),(2,3,64)]),some (0,[(0,3,4),(2,4,64)]),some (0,[(0,3,4),(0,5,64)]),some (0,[(0,3,4),(1,5,64)]),some (0,[(0,3,4),(2,5,64)]),some (0,[(0,3,4),(3,5,64)]),some (0,[(1,3,4),(3,0,79)]),some (0,[(1,3,4),(3,4,79)]),some (0,[(1,3,4),(0,5,79)]),some (0,[(1,3,4),(1,5,79)]),some (0,[(1,3,4),(2,5,79)]),some (0,[(2,3,4),(1,0,12)]),some (0,[(2,3,4),(2,0,12)]),some (0,[(2,3,4),(1,2,12)]),some (0,[(2,3,4),(2,2,12)]),some (0,[(2,3,4),(0,5,12)]),some (0,[(2,3,4),(1,5,12)]),some (0,[(2,3,4),(2,5,12)]),some (0,[(2,3,4),(3,5,12)]),some (0,[(3,3,4),(2,0,257)]),some (0,[(3,3,4),(1,2,257)]),some (0,[(3,3,4),(0,5,257)]),some (0,[(3,3,4),(2,5,257)]),some (0,[(0,3,5),(1,0,199)]),some (0,[(0,3,5),(2,0,199)]),some (0,[(0,3,5),(1,2,199)]),some (0,[(0,3,5),(2,2,199)]),some (0,[(0,3,5),(1,4,199)]),some (0,[(0,3,5),(2,4,199)]),some (0,[(1,3,5),(0,0,192)]),some (0,[(1,3,5),(3,4,192)]),some (0,[(2,3,5),(1,0,66)]),some (0,[(2,3,5),(2,2,66)]),some (0,[(2,3,5),(1,4,66)]),some (0,[(2,3,5),(2,4,66)]),some (0,[(3,3,5),(2,0,263)]),some (0,[(3,3,5),(1,4,263)]),some (0,[(3,3,5),(2,4,263)]),some (0,[(0,4,5),(1,0,82)]),some (0,[(0,4,5),(2,0,82)]),some (0,[(0,4,5),(1,2,82)]),some (0,[(0,4,5),(2,2,82)]),some (0,[(0,4,5),(1,3,82)]),some (0,[(0,4,5),(2,3,82)]),some (0,[(0,4,5),(2,4,82)]),some (0,[(0,4,5),(2,5,82)]),some (0,[(1,4,5),(3,0,194)]),some (0,[(1,4,5),(0,2,194)]),some (0,[(1,4,5),(0,3,194)]),some (0,[(1,4,5),(3,4,194)]),some (0,[(2,4,5),(1,0,71)]),some (0,[(2,4,5),(2,0,71)]),some (0,[(2,4,5),(2,3,71)]),some (0,[(3,4,5),(1,0,98)]),some (0,[(3,4,5),(2,0,98)]),some (0,[(3,4,5),(1,2,98)]),some (0,[(3,4,5),(2,2,98)]),some (0,[(3,4,5),(1,3,98)]),some (0,[(3,4,5),(2,3,98)]),some (1,[]),some (1,[(0,0,1)]),some (1,[(1,0,1)]),some (1,[(2,0,1)]),some (1,[(3,0,1)]),some (1,[(0,0,2)]),some (1,[(1,0,2)]),some (1,[(2,0,2)]),some (1,[(3,0,2)]),some (1,[(0,0,4)]),some (1,[(1,0,4)]),some (1,[(2,0,4)]),some (1,[(3,0,4)]),some (1,[(0,0,5)]),some (1,[(1,0,5)]),some (1,[(2,0,5)]),some (1,[(3,0,5)]),some (1,[(0,1,2)]),some (1,[(1,1,2)]),some (1,[(2,1,2)]),some (1,[(0,1,4)]),some (1,[(1,1,4)]),some (1,[(2,1,4)]),some (1,[(0,1,5)]),some (1,[(2,1,5)]),some (1,[(3,1,5)]),some (1,[(0,2,4)]),some (1,[(1,2,4)]),some (1,[(2,2,4)]),some (1,[(3,2,4)]),some (1,[(0,2,5)]),some (1,[(1,2,5)]),some (1,[(2,2,5)]),some (1,[(3,2,5)]),some (1,[(0,4,5)]),some (1,[(1,4,5)]),some (1,[(2,4,5)]),some (1,[(3,4,5)]),some (1,[(0,0,1),(0,2,36)]),some (1,[(0,0,1),(1,2,36)]),some (1,[(0,0,1),(1,4,36)]),some (1,[(0,0,1),(2,4,36)]),some (1,[(0,0,1),(3,4,36)]),some (1,[(0,0,1),(2,5,36)]),some (1,[(0,0,1),(3,5,36)]),some (1,[(1,0,1),(3,4,55)]),some (1,[(1,0,1),(0,5,55)]),some (1,[(1,0,1),(1,5,55)]),some (1,[(1,0,1),(3,5,55)]),some (1,[(2,0,1),(0,5,362)]),some (1,[(2,0,1),(1,5,362)]),some (1,[(3,0,1),(0,2,30)]),some (1,[(3,0,1),(3,2,30)]),some (1,[(3,0,1),(0,4,30)]),some (1,[(3,0,1),(3,4,30)]),some (1,[(3,0,1),(0,5,30)]),some (1,[(3,0,1),(2,5,30)]),some (1,[(3,0,1),(3,5,30)]),some (1,[(0,0,2),(1,1,38)]),some (1,[(0,0,2),(2,1,38)]),some (1,[(0,0,2),(2,2,38)]),some (1,[(0,0,2),(0,4,38)]),some (1,[(0,0,2),(1,4,38)]),some (1,[(0,0,2),(3,4,38)]),some (1,[(0,0,2),(0,5,38)]),some (1,[(0,0,2),(1,5,38)]),some (1,[(0,0,2),(2,5,38)]),some (1,[(0,0,2),(3,5,38)]),some (1,[(1,0,2),(0,1,16)]),some (1,[(1,0,2),(0,4,16)]),some (1,[(1,0,2),(1,4,16)]),some (1,[(1,0,2),(2,4,16)]),some (1,[(1,0,2),(3,4,16)]),some (1,[(1,0,2),(0,5,16)]),some (1,[(1,0,2),(1,5,16)]),some (1,[(1,0,2),(2,5,16)]),some (1,[(1,0,2),(3,5,16)]),some (1,[(2,0,2),(0,4,21)]),some (1,[(2,0,2),(1,4,21)]),some (1,[(2,0,2),(2,4,21)]),some (1,[(2,0,2),(3,4,21)]),some (1,[(2,0,2),(0,5,21)]),some (1,[(2,0,2),(1,5,21)]),some (1,[(2,0,2),(3,5,21)]),some (1,[(3,0,2),(0,4,32)]),some (1,[(3,0,2),(1,4,32)]),some (1,[(3,0,2),(2,4,32)]),some (1,[(3,0,2),(3,4,32)]),some (1,[(3,0,2),(0,5,32)]),some (1,[(3,0,2),(1,5,32)]),some (1,[(3,0,2),(2,5,32)]),some (1,[(3,0,2),(3,5,32)]),some (1,[(0,0,4),(2,0,42)]),some (1,[(0,0,4),(1,1,42)]),some (1,[(0,0,4),(2,1,42)]),some (1,[(0,0,4),(1,2,42)]),some (1,[(0,0,4),(0,5,42)]),some (1,[(0,0,4),(2,5,42)]),some (1,[(0,0,4),(3,5,42)]),some (1,[(1,0,4),(3,0,72)]),some (1,[(1,0,4),(0,2,72)]),some (1,[(1,0,4),(3,4,72)]),some (1,[(1,0,4),(0,5,72)]),some (1,[(1,0,4),(1,5,72)]),some (1,[(1,0,4),(2,5,72)]),some (1,[(2,0,4),(1,1,6)]),some (1,[(2,0,4),(2,1,6)]),some (1,[(2,0,4),(1,2,6)]),some (1,[(2,0,4),(2,2,6)]),some (1,[(2,0,4),(0,5,6)]),some (1,[(2,0,4),(1,5,6)]),some (1,[(2,0,4),(2,5,6)]),some (1,[(2,0,4),(3,5,6)]),some (1,[(3,0,4),(2,1,434)]),some (1,[(3,0,4),(1,2,434)]),some (1,[(3,0,4),(2,2,434)]),some (1,[(3,0,4),(0,5,434)]),some (1,[(3,0,4),(2,5,434)]),some (1,[(0,0,5),(1,1,250)]),some (1,[(0,0,5),(1,2,250)]),some (1,[(0,0,5),(2,2,250)]),some (1,[(0,0,5),(1,4,250)]),some (1,[(0,0,5),(2,4,250)]),some (1,[(1,0,5),(3,0,188)]),some (1,[(1,0,5),(0,1,188)]),some (1,[(1,0,5),(0,2,188)]),some (1,[(1,0,5),(3,4,188)]),some (1,[(1,0,5),(3,5,188)]),some (1,[(2,0,5),(1,1,44)]),some (1,[(2,0,5),(2,1,44)]),some (1,[(2,0,5),(1,2,44)]),some (1,[(2,0,5),(1,4,44)]),some (1,[(2,0,5),(2,4,44)]),some (1,[(3,0,5),(2,1,241)]),some (1,[(3,0,5),(1,2,241)]),some (1,[(3,0,5),(2,2,241)]),some (1,[(3,0,5),(1,4,241)]),some (1,[(3,0,5),(2,4,241)]),some (1,[(0,1,2),(1,0,49)]),some (1,[(0,1,2),(0,4,49)]),some (1,[(0,1,2),(1,4,49)]),some (1,[(0,1,2),(3,4,49)]),some (1,[(0,1,2),(3,5,49)]),some (1,[(1,1,2),(0,0,62)]),some (1,[(1,1,2),(0,5,62)]),some (1,[(1,1,2),(3,5,62)]),some (1,[(2,1,2),(1,0,90)]),some (1,[(2,1,2),(0,4,90)]),some (1,[(2,1,2),(1,4,90)]),some (1,[(2,1,2),(2,4,90)]),some (1,[(2,1,2),(3,4,90)]),some (1,[(2,1,2),(2,5,90)]),some (1,[(0,1,4),(1,0,376)]),some (1,[(0,1,4),(2,1,376)]),some (1,[(0,1,4),(1,2,376)]),some (1,[(0,1,4),(0,5,376)]),some (1,[(1,1,4),(3,4,107)]),some (1,[(1,1,4),(2,5,107)]),some (1,[(2,1,4),(1,0,8)]),some (1,[(2,1,4),(2,0,8)]),some (1,[(2,1,4),(1,2,8)]),some (1,[(2,1,4),(2,2,8)]),some (1,[(2,1,4),(0,5,8)]),some (1,[(2,1,4),(2,5,8)]),some (1,[(2,1,4),(3,5,8)]),some (1,[(3,1,4),(2,5,384)]),some (1,[(0,1,5),(1,0,165)]),some (1,[(0,1,5),(2,0,165)]),some (1,[(0,1,5),(2,1,165)]),some (1,[(0,1,5),(1,2,165)]),some (1,[(0,1,5),(2,2,165)]),some (1,[(0,1,5),(1,4,165)]),some (1,[(2,1,5),(1,0,51)]),some (1,[(2,1,5),(2,0,51)]),some (1,[(3,1,5),(1,0,385)]),some (1,[(0,2,4),(1,0,27)]),some (1,[(0,2,4),(2,0,27)]),some (1,[(0,2,4),(2,1,27)]),some (1,[(0,2,4),(2,2,27)]),some (1,[(0,2,4),(2,4,27)]),some (1,[(0,2,4),(0,5,27)]),some (1,[(0,2,4),(1,5,27)]),some (1,[(0,2,4),(2,5,27)]),some (1,[(0,2,4),(3,5,27)]),some (1,[(1,2,4),(0,0,45)]),some (1,[(1,2,4),(3,0,45)]),some (1,[(1,2,4),(0,1,45)]),some (1,[(1,2,4),(3,4,45)]),some (1,[(1,2,4),(0,5,45)]),some (1,[(1,2,4),(1,5,45)]),some (1,[(1,2,4),(2,5,45)]),some (1,[(1,2,4),(3,5,45)]),some (1,[(2,2,4),(1,0,10)]),some (1,[(2,2,4),(2,1,10)]),some (1,[(2,2,4),(0,5,10)]),some (1,[(2,2,4),(1,5,10)]),some (1,[(2,2,4),(2,5,10)]),some (1,[(2,2,4),(3,5,10)]),some (1,[(3,2,4),(1,0,25)]),some (1,[(3,2,4),(2,0,25)]),some (1,[(3,2,4),(2,1,25)]),some (1,[(3,2,4),(0,5,25)]),some (1,[(3,2,4),(1,5,25)]),some (1,[(3,2,4),(2,5,25)]),some (1,[(3,2,4),(3,5,25)]),some (1,[(0,2,5),(1,0,92)]),some (1,[(0,2,5),(2,0,92)]),some (1,[(0,2,5),(2,2,92)]),some (1,[(0,2,5),(1,4,92)]),some (1,[(0,2,5),(2,4,92)]),some (1,[(1,2,5),(0,0,190)]),some (1,[(1,2,5),(3,0,190)]),some (1,[(1,2,5),(0,1,190)]),some (1,[(1,2,5),(3,5,190)]),some (1,[(2,2,5),(1,0,60)]),some (1,[(2,2,5),(1,4,60)]),some (1,[(3,2,5),(1,0,140)]),some (1,[(3,2,5),(2,0,140)]),some (1,[(3,2,5),(2,1,140)]),some (1,[(3,2,5),(1,4,140)]),some (1,[(0,4,5),(1,0,82)]),some (1,[(0,4,5),(2,0,82)]),some (1,[(0,4,5),(2,1,82)]),some (1,[(0,4,5),(1,2,82)]),some (1,[(0,4,5),(2,2,82)]),some (1,[(0,4,5),(2,5,82)]),some (1,[(1,4,5),(3,0,194)]),some (1,[(1,4,5),(0,1,194)]),some (1,[(1,4,5),(0,2,194)]),some (1,[(1,4,5),(3,2,194)]),some (1,[(1,4,5),(3,4,194)]),some (1,[(2,4,5),(1,0,71)]),some (1,[(2,4,5),(2,0,71)]),some (1,[(2,4,5),(1,2,71)]),some (1,[(3,4,5),(1,0,98)]),some (1,[(3,4,5),(2,0,98)]),some (1,[(3,4,5),(2,1,98)]),some (1,[(3,4,5),(1,2,98)]),some (1,[(3,4,5),(2,2,98)]),some (2,[]),some (2,[(0,0,1)]),some (2,[(1,0,1)]),some (2,[(2,0,1)]),some (2,[(3,0,1)]),some (2,[(0,0,2)]),some (2,[(1,0,2)]),some (2,[(2,0,2)]),some (2,[(3,0,2)]),some (2,[(0,0,3)]),some (2,[(1,0,3)]),some (2,[(2,0,3)]),some (2,[(3,0,3)]),some (2,[(0,0,4)]),some (2,[(1,0,4)]),some (2,[(2,0,4)]),some (2,[(3,0,4)]),some (2,[(0,1,2)]),some (2,[(1,1,2)]),some (2,[(2,1,2)]),some (2,[(0,1,3)]),some (2,[(2,1,3)]),some (2,[(3,1,3)]),some (2,[(0,1,4)]),some (2,[(1,1,4)]),some (2,[(2,1,4)]),some (2,[(3,1,4)]),some (2,[(0,2,3)]),some (2,[(1,2,3)]),some (2,[(2,2,3)]),some (2,[(3,2,3)]),some (2,[(0,2,4)]),some (2,[(1,2,4)]),some (2,[(2,2,4)]),some (2,[(3,2,4)]),some (2,[(0,3,4)]),some (2,[(1,3,4)]),some (2,[(2,3,4)]),some (2,[(3,3,4)]),some (2,[(0,0,1),(0,2,36)]),some (2,[(0,0,1),(1,2,36)]),some (2,[(0,0,1),(3,2,36)]),some (2,[(0,0,1),(0,3,36)]),some (2,[(0,0,1),(0,4,36)]),some (2,[(0,0,1),(1,4,36)]),some (2,[(0,0,1),(2,4,36)]),some (2,[(0,0,1),(3,4,36)]),some (2,[(1,0,1),(0,3,55)]),some (2,[(1,0,1),(0,4,55)]),some (2,[(1,0,1),(3,4,55)]),some (2,[(2,0,1),(0,3,362)]),some (2,[(3,0,1),(0,3,30)]),some (2,[(3,0,1),(2,3,30)]),some (2,[(3,0,1),(1,4,30)]),some (2,[(3,0,1),(3,4,30)]),some (2,[(0,0,2),(1,1,38)]),some (2,[(0,0,2),(2,1,38)]),some (2,[(0,0,2),(2,2,38)]),some (2,[(0,0,2),(0,3,38)]),some (2,[(0,0,2),(1,3,38)]),some (2,[(0,0,2),(2,3,38)]),some (2,[(0,0,2),(0,4,38)]),some (2,[(0,0,2),(1,4,38)]),some (2,[(0,0,2),(2,4,38)]),some (2,[(0,0,2),(3,4,38)]),some (2,[(1,0,2),(0,1,16)]),some (2,[(1,0,2),(2,3,16)]),some (2,[(1,0,2),(0,4,16)]),some (2,[(1,0,2),(1,4,16)]),some (2,[(1,0,2),(2,4,16)]),some (2,[(1,0,2),(3,4,16)]),some (2,[(2,0,2),(0,3,21)]),some (2,[(2,0,2),(0,4,21)]),some (2,[(2,0,2),(1,4,21)]),some (2,[(2,0,2),(2,4,21)]),some (2,[(2,0,2),(3,4,21)]),some (2,[(3,0,2),(2,1,32)]),some (2,[(3,0,2),(2,3,32)]),some (2,[(3,0,2),(0,4,32)]),some (2,[(3,0,2),(1,4,32)]),some (2,[(3,0,2),(2,4,32)]),some (2,[(3,0,2),(3,4,32)]),some (2,[(0,0,3),(1,2,40)]),some (2,[(0,0,3),(2,2,40)]),some (2,[(0,0,3),(2,3,40)]),some (2,[(0,0,3),(0,4,40)]),some (2,[(0,0,3),(1,4,40)]),some (2,[(0,0,3),(2,4,40)]),some (2,[(0,0,3),(3,4,40)]),some (2,[(2,0,3),(1,1,14)]),some (2,[(2,0,3),(2,1,14)]),some (2,[(3,0,3),(2,1,34)]),some (2,[(3,0,3),(2,2,34)]),some (2,[(3,0,3),(1,4,34)]),some (2,[(3,0,3),(3,4,34)]),some (2,[(0,0,4),(2,0,42)]),some (2,[(0,0,4),(2,1,42)]),some (2,[(0,0,4),(1,2,42)]),some (2,[(1,0,4),(3,0,72)]),some (2,[(1,0,4),(0,1,72)]),some (2,[(1,0,4),(0,2,72)]),some (2,[(1,0,4),(3,2,72)]),some (2,[(1,0,4),(3,4,72)]),some (2,[(2,0,4),(2,1,6)]),some (2,[(2,0,4),(1,2,6)]),some (2,[(2,0,4),(2,2,6)]),some (2,[(2,0,4),(2,3,6)]),some (2,[(3,0,4),(2,1,434)]),some (2,[(3,0,4),(1,2,434)]),some (2,[(3,0,4),(2,2,434)]),some (2,[(3,0,4),(2,3,434)]),some (2,[(0,1,2),(1,0,49)]),some (2,[(0,1,2),(2,0,49)]),some (2,[(0,1,2),(2,3,49)]),some (2,[(0,1,2),(3,4,49)]),some (2,[(1,1,2),(0,0,62)]),some (2,[(2,1,2),(1,0,90)]),some (2,[(2,1,2),(0,4,90)]),some (2,[(2,1,2),(2,4,90)]),some (2,[(2,1,2),(3,4,90)]),some (2,[(3,1,2),(2,3,374)]),some (2,[(3,1,2),(1,4,374)]),some (2,[(0,1,3),(1,0,52)]),some (2,[(0,1,3),(2,0,52)]),some (2,[(0,1,3),(2,1,52)]),some (2,[(0,1,3),(1,2,52)]),some (2,[(0,1,3),(2,2,52)]),some (2,[(0,1,3),(0,4,52)]),some (2,[(0,1,3),(1,4,52)]),some (2,[(0,1,3),(2,4,52)]),some (2,[(0,1,3),(3,4,52)]),some (2,[(1,1,3),(3,4,185)]),some (2,[(2,1,3),(1,0,218)]),some (2,[(3,1,3),(1,0,382)]),some (2,[(0,1,4),(1,0,376)]),some (2,[(0,1,4),(2,1,376)]),some (2,[(0,1,4),(1,2,376)]),some (2,[(1,1,4),(3,4,107)]),some (2,[(2,1,4),(1,0,8)]),some (2,[(2,1,4),(2,0,8)]),some (2,[(2,1,4),(1,2,8)]),some (2,[(2,1,4),(2,2,8)]),some (2,[(2,1,4),(2,3,8)]),some (2,[(0,2,3),(0,4,57)]),some (2,[(0,2,3),(1,4,57)]),some (2,[(0,2,3),(3,4,57)]),some (2,[(1,2,3),(0,0,69)]),some (2,[(1,2,3),(0,1,69)]),some (2,[(3,2,3),(1,0,23)]),some (2,[(3,2,3),(2,0,23)]),some (2,[(3,2,3),(0,4,23)]),some (2,[(3,2,3),(1,4,23)]),some (2,[(3,2,3),(2,4,23)]),some (2,[(3,2,3),(3,4,23)]),some (2,[(0,2,4),(1,0,27)]),some (2,[(0,2,4),(2,0,27)]),some (2,[(0,2,4),(2,1,27)]),some (2,[(0,2,4),(1,3,27)]),some (2,[(0,2,4),(2,3,27)]),some (2,[(1,2,4),(0,0,45)]),some (2,[(1,2,4),(3,0,45)]),some (2,[(1,2,4),(0,1,45)]),some (2,[(1,2,4),(3,4,45)]),some (2,[(2,2,4),(1,0,10)]),some (2,[(2,2,4),(2,0,10)]),some (2,[(2,2,4),(2,1,10)]),some (2,[(2,2,4),(2,3,10)]),some (2,[(3,2,4),(1,0,25)]),some (2,[(3,2,4),(2,0,25)]),some (2,[(0,3,4),(2,0,64)]),some (2,[(0,3,4),(2,1,64)]),some (2,[(0,3,4),(1,2,64)]),some (2,[(0,3,4),(2,2,64)]),some (2,[(1,3,4),(0,1,79)]),some (2,[(2,3,4),(1,0,12)]),some (2,[(2,3,4),(2,0,12)]),some (2,[(2,3,4),(2,1,12)]),some (2,[(2,3,4),(1,2,12)]),some (2,[(2,3,4),(2,2,12)]),some (3,[]),some (3,[(0,1,2)]),some (3,[(2,1,2)]),some (3,[(0,1,3)]),some (3,[(2,1,3)]),some (3,[(0,1,4)]),some (3,[(2,1,4)]),some (3,[(0,1,5)]),some (3,[(2,1,5)]),some (3,[(0,3,5)]),some (3,[(2,3,5)]),some (3,[(3,3,5)]),some (4,[]),some (4,[(0,0,3)]),some (4,[(0,1,3)]),some (4,[(3,1,3)]),some (4,[(0,1,5)]),some (4,[(2,1,5)]),some (4,[(0,3,4)]),some (4,[(2,3,4)]),some (4,[(0,3,5)]),some (4,[(2,3,5)]),some (5,[]),some (5,[(0,0,5)]),some (5,[(3,0,5)]),some (5,[(0,1,3)]),some (5,[(2,1,3)]),some (5,[(3,1,3)]),some (5,[(0,1,5)]),some (5,[(3,1,5)]),some (5,[(0,2,5)]),some (5,[(3,2,5)]),some (5,[(0,3,5)]),some (5,[(3,3,5)]),some (6,[]),some (7,[]),some (8,[]),some (9,[]),some (10,[]),some (11,[]),some (12,[]),some (12,[(0,3,5)]),some (12,[(2,3,5)]),some (12,[(3,3,5)]),some (13,[]),some (13,[(0,1,2)]),some (13,[(0,1,4)]),some (13,[(2,1,4)]),some (13,[(2,1,5)]),some (14,[]),some (14,[(0,1,2)]),some (14,[(2,1,2)]),some (14,[(0,1,3)]),some (14,[(0,1,4)]),some (14,[(2,1,4)]),some (15,[]),some (15,[(0,3,4)]),some (15,[(2,3,4)]),some (15,[(0,3,5)]),some (16,[]),some (16,[(1,0,2)]),some (17,[]),some (17,[(3,2,5)]),some (17,[(0,3,5)]),some (18,[]),some (19,[]),some (19,[(0,1,5)]),some (19,[(2,1,5)]),some (20,[]),some (20,[(0,1,3)]),some (20,[(0,3,4)]),some (20,[(2,3,4)]),some (21,[]),some (21,[(0,1,5)]),some (22,[]),some (22,[(1,2,4)]),some (23,[]),some (23,[(0,1,3)])]
def rtPoolSpecs : BT (Option PoolSpec) := btOfList 10 rtPoolSpecList
def rtEmpty : BT (List (List Nat)) := BT.empty
lemma rtEmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible rtG (3 - 1) xs.toFinset) rtEmpty := trivial
def rtB3_0Pools : BT (Option BoundPool) := BT.empty
lemma rtB3_0PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool rtR rtG c) rtB3_0Pools := trivial
def rtB3_0 : List NodeSpec := [([509,1,3,5],[],[]),([19,783,944,5],[],[]),([296,742,623,28],[],[]),([296,1,960,28],[],[]),([509,1,3,1032],[],[]),([295,509,1,5],[],[]),([509,1,3,1029],[],[]),([509,515,1,3],[],[]),([509,617,1,5],[],[]),([48,509,1,3],[],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB3_0Ok : checkNodesBT rtW rtG rtMask rtB3_0Pools rtAutos rtEmpty 3 rtB3_0 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB3_0Mem : ∀ ns ∈ rtB3_0, Impossible rtG 3 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk rtB3_0PoolsOk rtAutosOk rtEmptyOk rtB3_0Ok
def rtNodes3 : List NodeSpec := rtB3_0
def rtBucket3 : BT (List (List Nat)) := buildBucketsBT rtW rtNodes3
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtBucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible rtG 3 xs.toFinset) rtBucket3 := buildBucketsBT_of_mem rtB3_0Mem
def rtB4_0Pools : BT (Option BoundPool) := BT.empty
lemma rtB4_0PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool rtR rtG c) rtB4_0Pools := trivial
def rtB4_0 : List NodeSpec := [([195,0,739,2,3],[],[]),([279,119,1,3,4],[],[]),([46,36,326,3,5],[],[]),([46,0,663,3,5],[],[]),([46,486,0,1,5],[],[]),([513,1,872,3,4],[],[]),([46,0,650,1,5],[],[]),([311,0,398,3,5],[],[]),([98,448,119,1,3],[],[]),([98,259,119,1,3],[],[]),([98,119,1,873,3],[],[]),([98,513,1,17,3],[],[]),([302,47,1,3,5],[],[0]),([46,0,617,1,5],[],[]),([121,508,1,3,5],[],[0]),([279,783,16,944,4],[],[]),([296,1,623,18,28],[],[4,0,1]),([0,742,623,45,28],[],[0]),([0,1,960,45,28],[],[0]),([86,439,1,623,28],[],[4])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB4_0Ok : checkNodesBT rtW rtG rtMask rtB4_0Pools rtAutos rtBucket3 4 rtB4_0 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB4_0Mem : ∀ ns ∈ rtB4_0, Impossible rtG 4 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk rtB4_0PoolsOk rtAutosOk rtBucket3Ok rtB4_0Ok
def rtB4_1Pools : BT (Option BoundPool) := BT.empty
lemma rtB4_1PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool rtR rtG c) rtB4_1Pools := trivial
def rtB4_1 : List NodeSpec := [([46,0,663,3,28],[],[]),([302,47,1,3,28],[],[2]),([46,0,617,1,28],[],[]),([46,0,624,1,5],[],[]),([121,508,1,944,5],[],[1]),([279,119,1,944,4],[],[]),([46,0,742,3,28],[],[]),([46,0,1,923,28],[],[]),([46,0,1,3,1015],[],[]),([358,296,1,3,28],[],[]),([38,742,17,944,5],[],[3]),([19,38,1,944,5],[],[0]),([38,1,17,945,5],[],[5]),([38,1,17,944,1013],[],[3]),([112,511,1,944,5],[],[]),([279,113,119,3,4],[],[]),([340,296,1,27,5],[],[]),([19,113,38,3,5],[],[]),([295,296,742,27,5],[],[]),([295,358,296,1,5],[],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB4_1Ok : checkNodesBT rtW rtG rtMask rtB4_1Pools rtAutos rtBucket3 4 rtB4_1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB4_1Mem : ∀ ns ∈ rtB4_1, Impossible rtG 4 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk rtB4_1PoolsOk rtAutosOk rtBucket3Ok rtB4_1Ok
def rtB4_2Pools : BT (Option BoundPool) := BT.empty
lemma rtB4_2PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool rtR rtG c) rtB4_2Pools := trivial
def rtB4_2 : List NodeSpec := [([295,296,1,27,1013],[],[]),([340,46,0,1,5],[],[]),([295,46,0,742,5],[],[]),([295,46,0,1,1013],[],[]),([112,113,511,3,5],[],[]),([295,46,0,663,5],[],[]),([302,295,47,1,5],[],[0]),([295,46,0,630,1],[],[]),([121,113,508,3,5],[],[3]),([302,47,759,3,5],[],[4]),([302,47,663,3,5],[],[4]),([46,0,664,3,5],[],[]),([509,1,3,5],[],[]),([302,509,1,3,5],[],[4]),([509,47,1,3,5],[],[0,1]),([302,617,47,1,5],[],[0]),([48,302,47,1,3],[],[0]),([46,509,1,3,5],[],[]),([509,0,1,3,5],[],[]),([302,602,1,3,5],[],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB4_2Ok : checkNodesBT rtW rtG rtMask rtB4_2Pools rtAutos rtBucket3 4 rtB4_2 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB4_2Mem : ∀ ns ∈ rtB4_2, Impossible rtG 4 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk rtB4_2PoolsOk rtAutosOk rtBucket3Ok rtB4_2Ok
def rtB4_3Pools : BT (Option BoundPool) := BT.empty
lemma rtB4_3PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool rtR rtG c) rtB4_3Pools := trivial
def rtB4_3 : List NodeSpec := [([46,0,617,630,1],[],[]),([48,46,0,617,1],[],[]),([48,216,46,0,1],[],[]),([46,0,619,1,5],[],[]),([121,509,1,3,5],[],[]),([450,509,1,3,5],[],[]),([450,1,771,3,5],[],[]),([46,0,603,1,5],[],[]),([204,523,1,2,5],[],[]),([46,40,626,1,5],[],[]),([46,0,616,1,5],[],[]),([336,0,622,1,5],[],[]),([336,0,1,764,5],[],[]),([336,0,1,940,5],[],[]),([46,0,660,3,5],[],[]),([46,0,614,1,5],[],[]),([46,40,1,53,5],[],[]),([46,40,1,347,5],[],[]),([46,0,662,3,5],[],[]),([46,0,1,763,5],[],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB4_3Ok : checkNodesBT rtW rtG rtMask rtB4_3Pools rtAutos rtBucket3 4 rtB4_3 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB4_3Mem : ∀ ns ∈ rtB4_3, Impossible rtG 4 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk rtB4_3PoolsOk rtAutosOk rtBucket3Ok rtB4_3Ok
def rtB4_4Pools : BT (Option BoundPool) := BT.empty
lemma rtB4_4PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool rtR rtG c) rtB4_4Pools := trivial
def rtB4_4 : List NodeSpec := [([46,0,1,785,5],[],[]),([46,0,706,3,5],[],[]),([46,0,699,3,5],[],[]),([38,509,1,3,5],[],[4,3,1,5]),([509,1,16,3,5],[],[]),([46,296,617,1,5],[],[]),([112,119,721,3,5],[],[]),([287,119,1,3,4],[],[]),([46,40,1,950,5],[],[]),([46,0,1,784,5],[],[]),([46,0,1,922,5],[],[]),([272,119,1,3,4],[],[]),([38,721,17,3,5],[],[]),([38,731,17,3,5],[],[]),([38,376,881,3,5],[],[]),([38,376,882,3,5],[],[]),([358,296,803,3,5],[],[]),([38,742,17,3,1035],[],[]),([19,38,1,3,1035],[],[]),([38,1,17,3,1016],[],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB4_4Ok : checkNodesBT rtW rtG rtMask rtB4_4Pools rtAutos rtBucket3 4 rtB4_4 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB4_4Mem : ∀ ns ∈ rtB4_4, Impossible rtG 4 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk rtB4_4PoolsOk rtAutosOk rtBucket3Ok rtB4_4Ok
def rtB4_5Pools : BT (Option BoundPool) := BT.empty
lemma rtB4_5PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool rtR rtG c) rtB4_5Pools := trivial
def rtB4_5 : List NodeSpec := [([277,38,1,17,3],[],[]),([279,454,1,17,3],[],[]),([279,38,742,17,3],[],[]),([19,279,38,1,3],[],[]),([340,358,296,1,5],[],[]),([29,358,296,1,3],[],[]),([277,19,38,1,3],[],[]),([20,19,38,1,3],[],[]),([327,296,1,3,5],[],[]),([38,741,17,3,5],[],[]),([547,1,2,951,4],[],[]),([265,0,742,2,4],[],[]),([0,1,884,338,5],[],[]),([267,0,1,2,962],[],[]),([267,0,710,2,5],[],[]),([6,509,1,3,5],[],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB4_5Ok : checkNodesBT rtW rtG rtMask rtB4_5Pools rtAutos rtBucket3 4 rtB4_5 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB4_5Mem : ∀ ns ∈ rtB4_5, Impossible rtG 4 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk rtB4_5PoolsOk rtAutosOk rtBucket3Ok rtB4_5Ok
def rtNodes4 : List NodeSpec := rtB4_0 ++ rtB4_1 ++ rtB4_2 ++ rtB4_3 ++ rtB4_4 ++ rtB4_5
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtMem4 : ∀ ns ∈ rtNodes4, Impossible rtG 4 (nodeValsBT rtW ns).toFinset := forall_append (forall_append (forall_append (forall_append (forall_append (rtB4_0Mem) rtB4_1Mem) rtB4_2Mem) rtB4_3Mem) rtB4_4Mem) rtB4_5Mem
def rtBucket4 : BT (List (List Nat)) := buildBucketsBT rtW rtNodes4
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtBucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible rtG 4 xs.toFinset) rtBucket4 := buildBucketsBT_of_mem rtMem4
def rtB5_0Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [418,489,742,780,786,791,797,807,810,814]
def rtB5_0 : List NodeSpec := [([98,119,1,3,82,4],[742,791],[]),([98,0,739,2,3,4],[],[]),([0,733,2,69,4,5],[],[]),([36,55,2,920,4,5],[],[4]),([291,0,1,289,3,4],[],[]),([295,0,1,2,995,5],[],[]),([46,288,0,1,3,5],[],[]),([83,119,1,3,4,5],[],[]),([8,359,30,0,4,5],[418,786,814],[]),([98,359,0,165,1,4],[489,797,814],[]),([279,38,1,16,3,4],[],[0]),([46,411,0,1,3,5],[],[4]),([179,119,1,3,4,5],[],[]),([36,296,325,27,3,5],[780,797],[]),([46,36,296,1,3,5],[780,797],[]),([112,119,1,3,82,5],[791],[]),([36,326,27,3,45,5],[797],[0]),([46,36,0,325,3,5],[780],[0]),([293,46,0,1,3,5],[],[0]),([46,484,0,1,3,5],[807,810],[0,1])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_0Ok : checkNodesBT rtW rtG rtMask rtB5_0Pools rtAutos rtBucket4 5 rtB5_0 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_0Mem : ∀ ns ∈ rtB5_0, Impossible rtG 5 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket4Ok rtB5_0Ok
def rtB5_1Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [659,782,786,791,818]
def rtB5_1 : List NodeSpec := [([122,119,1,3,4,5],[],[]),([46,370,0,1,3,5],[],[]),([272,0,686,2,3,4],[],[]),([98,0,738,2,3,4],[],[]),([152,119,1,3,4,5],[],[]),([153,98,30,0,2,3],[818],[]),([152,195,30,0,2,3],[659,791],[]),([40,52,799,2,4,5],[],[]),([46,0,637,1,3,5],[],[]),([0,52,793,2,4,5],[],[]),([98,113,0,631,2,3],[],[]),([98,259,113,0,2,3],[],[]),([98,259,449,0,1,2],[],[]),([176,119,1,3,4,5],[],[]),([46,0,643,1,3,5],[],[4]),([91,0,643,27,3,5],[],[4]),([120,119,1,3,4,5],[],[]),([46,420,0,1,3,5],[],[]),([128,119,1,3,4,5],[782,786],[3,5]),([311,46,0,1,3,5],[],[0])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_1Ok : checkNodesBT rtW rtG rtMask rtB5_1Pools rtAutos rtBucket4 5 rtB5_1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_1Mem : ∀ ns ∈ rtB5_1, Impossible rtG 5 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket4Ok rtB5_1Ok
def rtB5_2Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [287,418,659,779,782,786,791,801,803,814,818]
def rtB5_2 : List NodeSpec := [([98,119,512,1,3,4],[],[3,0]),([98,119,165,1,3,4],[782],[2]),([98,119,1,17,3,5],[791],[]),([112,98,119,1,3,5],[779,791],[]),([91,46,30,0,3,5],[],[4]),([98,259,38,1,16,3],[],[0]),([91,30,296,27,3,5],[],[4]),([98,38,1,873,16,3],[],[0]),([98,513,1,16,3,4],[],[0]),([98,259,0,1,2,729],[],[]),([6,233,23,434,1,5],[],[1]),([98,40,1,791,2,4],[],[]),([98,394,0,199,3,4],[287,801,803],[]),([8,354,30,0,3,4],[659,791,818],[]),([8,23,387,0,2,5],[803],[]),([148,267,30,0,2,5],[418,786],[]),([98,0,1,916,548,4],[],[]),([8,265,30,0,2,4],[418,786,814],[]),([98,547,162,1,2,4],[],[]),([98,389,0,52,2,4],[801],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_2Ok : checkNodesBT rtW rtG rtMask rtB5_2Pools rtAutos rtBucket4 5 rtB5_2 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_2Mem : ∀ ns ∈ rtB5_2, Impossible rtG 5 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket4Ok rtB5_2Ok
def rtB5_3Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [287,797,803,807,810]
def rtB5_3 : List NodeSpec := [([98,388,0,162,2,4],[287,803],[]),([302,46,0,1,3,5],[797],[0]),([46,0,47,1,3,5],[807,810],[0,1]),([121,119,1,3,4,5],[],[0]),([46,450,0,1,3,5],[],[4]),([46,296,0,1,3,5],[797],[4]),([112,119,1,3,4,5],[],[]),([296,0,1,623,45,28],[797],[4,0]),([0,1,623,45,18,28],[797,807,810],[0,1]),([86,0,1,623,45,28],[],[0]),([112,783,16,944,4,5],[],[3]),([302,46,0,1,3,28],[797],[0]),([46,0,47,1,3,28],[807,810],[0,1]),([121,119,1,944,4,5],[],[0]),([46,450,0,1,3,28],[],[4]),([46,296,0,1,3,28],[797],[4]),([46,0,1,3,18,28],[797,807,810],[0]),([86,46,0,1,3,28],[],[]),([112,119,1,944,4,5],[],[]),([279,38,1,16,944,4],[],[0])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_3Ok : checkNodesBT rtW rtG rtMask rtB5_3Pools rtAutos rtBucket4 5 rtB5_3 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_3Mem : ∀ ns ∈ rtB5_3, Impossible rtG 5 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket4Ok rtB5_3Ok
def rtB5_4Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [742,797,807,810]
def rtB5_4 : List NodeSpec := [([38,1,17,944,18,5],[],[3,0]),([358,0,1,3,45,28],[807],[0]),([38,742,16,944,4,5],[],[3,0]),([38,1,16,945,4,5],[],[5,3,0]),([38,1,16,944,4,1013],[],[3,0]),([86,439,1,27,3,28],[],[4,0]),([511,1,16,944,4,5],[742],[0]),([295,0,605,1,2,4],[],[]),([295,250,627,1,2,4],[],[]),([295,416,0,2,4,5],[],[]),([295,0,742,2,4,5],[],[]),([295,0,1,2,4,1013],[],[]),([295,250,1,166,2,4],[],[]),([279,113,0,2,3,4],[],[]),([279,113,38,16,3,4],[],[0]),([295,296,1,27,18,5],[],[0,4]),([295,46,296,0,1,5],[797],[4]),([340,0,1,27,45,5],[],[0]),([295,0,742,27,45,5],[],[0]),([295,46,0,1,18,5],[807,797,810],[0])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_4Ok : checkNodesBT rtW rtG rtMask rtB5_4Pools rtAutos rtBucket4 5 rtB5_4 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_4Mem : ∀ ns ∈ rtB5_4, Impossible rtG 5 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket4Ok rtB5_4Ok
def rtB5_5Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [742,754,779,797,807,810]
def rtB5_5 : List NodeSpec := [([295,358,0,1,45,5],[754],[0]),([295,0,1,27,45,1013],[],[0]),([295,0,1,817,45,5],[754],[4]),([86,295,439,1,27,5],[],[4]),([86,295,46,0,1,5],[],[]),([112,113,119,3,4,5],[],[]),([302,295,46,0,1,5],[797],[0]),([295,46,0,47,1,5],[807,810],[0]),([121,113,119,3,4,5],[],[0]),([295,46,450,0,1,5],[],[4]),([295,250,1,2,347,4],[],[]),([295,0,1,790,2,4],[],[]),([295,0,699,2,4,5],[],[]),([46,47,1,876,3,5],[754],[0]),([46,450,1,876,3,5],[],[4]),([46,0,1,817,3,5],[],[]),([450,1,876,3,45,5],[754],[4]),([46,296,1,876,3,5],[797],[]),([112,119,1,3,999,5],[742,779],[]),([46,0,1,875,3,5],[],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_5Ok : checkNodesBT rtW rtG rtMask rtB5_5Pools rtAutos rtBucket4 5 rtB5_5 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_5Mem : ∀ ns ∈ rtB5_5, Impossible rtG 5 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket4Ok rtB5_5Ok
def rtB5_6Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [742,754,780,797,807,810]
def rtB5_6 : List NodeSpec := [([38,515,1,16,3,4],[],[3]),([46,0,1,848,3,5],[],[]),([306,46,296,1,3,5],[780,754,797],[]),([112,119,453,1,3,5],[],[]),([46,358,0,1,3,5],[807,810],[0,1]),([306,46,47,1,3,5],[],[0]),([306,46,450,1,3,5],[754],[4]),([306,47,1,3,45,5],[754],[0]),([121,446,1,3,4,5],[742],[3,0]),([302,46,450,1,3,5],[754],[4,0]),([302,46,0,759,3,5],[],[0]),([46,0,663,3,5],[],[]),([302,46,0,663,3,5],[797],[0]),([46,0,663,1,3,5],[],[]),([297,46,0,1,3,5],[797],[1]),([46,0,1,844,3,5],[],[]),([302,47,1,3,5],[],[0,1]),([302,46,47,1,3,5],[],[0]),([302,0,47,1,3,5],[],[0]),([302,318,0,1,3,5],[797],[0])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_6Ok : checkNodesBT rtW rtG rtMask rtB5_6Pools rtAutos rtBucket4 5 rtB5_6 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_6Mem : ∀ ns ∈ rtB5_6, Impossible rtG 5 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket4Ok rtB5_6Ok
def rtB5_7Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [742,754,786,797,807]
def rtB5_7 : List NodeSpec := [([302,0,398,1,3,5],[797],[]),([121,119,1,3,720,5],[742],[3,0]),([450,0,47,1,3,5],[754],[0,4]),([46,485,0,1,3,5],[],[]),([46,0,617,1,5],[],[]),([46,0,617,47,1,5],[807],[0]),([46,0,617,1,3,5],[],[]),([48,46,0,47,1,3],[],[1,0]),([124,119,1,3,4,5],[786],[3,5]),([114,119,1,3,4,5],[],[]),([46,0,1,865,3,5],[],[]),([46,0,679,1,3,5],[],[]),([121,508,1,3,5],[],[0,3]),([121,119,508,1,3,5],[],[3]),([121,508,1,3,4,5],[],[3]),([318,450,0,1,3,5],[],[]),([450,0,398,1,3,5],[797],[0]),([46,418,0,1,3,5],[],[]),([46,487,0,1,3,5],[],[]),([46,451,0,1,3,5],[],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_7Ok : checkNodesBT rtW rtG rtMask rtB5_7Pools rtAutos rtBucket4 5 rtB5_7 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_7Mem : ∀ ns ∈ rtB5_7, Impossible rtG 5 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket4Ok rtB5_7Ok
def rtB5_8Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [797,807,810]
def rtB5_8 : List NodeSpec := [([46,0,602,1,3,5],[797,807,810],[0,1]),([46,505,0,1,3,5],[],[]),([318,46,0,398,3,5],[797],[]),([313,46,0,1,3,5],[],[]),([46,0,1,839,3,5],[],[]),([46,0,1,771,3,5],[797],[0]),([46,371,0,1,3,5],[],[0,4]),([46,0,651,1,3,5],[],[]),([46,399,0,1,3,5],[],[]),([46,0,398,52,3,5],[807],[3]),([46,0,626,1,3,5],[810],[0,1]),([46,491,0,1,3,5],[],[]),([46,0,653,1,3,5],[],[]),([336,46,0,1,658,5],[807],[]),([335,46,0,1,3,5],[],[]),([46,0,1,809,3,5],[],[]),([336,46,40,0,1,5],[],[0]),([336,46,0,52,1,5],[797],[0]),([336,46,0,1,199,5],[810],[0]),([46,0,1,867,3,5],[],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_8Ok : checkNodesBT rtW rtG rtMask rtB5_8Pools rtAutos rtBucket4 5 rtB5_8 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_8Mem : ∀ ns ∈ rtB5_8, Impossible rtG 5 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket4Ok rtB5_8Ok
def rtB5_9Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [742,782,791,797,810]
def rtB5_9 : List NodeSpec := [([305,46,0,1,3,5],[797],[1]),([320,46,0,1,3,5],[],[]),([46,0,1,807,3,5],[],[]),([337,46,0,1,3,5],[],[]),([46,0,622,1,3,5],[810],[0,1]),([205,119,1,3,4,5],[],[]),([268,119,1,3,4,5],[],[]),([8,119,376,3,4,5],[742,782],[]),([46,525,0,1,3,5],[],[]),([226,119,1,3,4,5],[],[]),([46,40,0,52,1,5],[797],[0]),([46,40,0,1,199,5],[810],[0]),([46,452,0,1,3,5],[],[]),([303,46,0,1,3,5],[797],[1]),([148,119,1,3,4,5],[],[]),([46,527,0,1,3,5],[],[]),([46,463,0,1,3,5],[],[]),([46,0,1,764,3,5],[797,810],[0,1]),([204,203,1,2,3,5],[791],[0]),([46,0,1,53,3,5],[797,810],[0,1])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_9Ok : checkNodesBT rtW rtG rtMask rtB5_9Pools rtAutos rtBucket4 5 rtB5_9 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_9Mem : ∀ ns ∈ rtB5_9, Impossible rtG 5 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket4Ok rtB5_9Ok
def rtB5_10Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [742,754,791,797,807,810]
def rtB5_10 : List NodeSpec := [([233,203,1,2,3,5],[791],[1]),([46,0,162,1,3,5],[],[]),([219,203,1,2,3,5],[],[]),([46,0,1,3,940,5],[810,807],[0,1]),([200,46,0,1,3,5],[797],[0]),([46,0,1,3,347,5],[810,807],[0,1]),([209,46,0,1,3,5],[797],[0]),([219,46,0,1,3,5],[],[]),([46,0,663,27,3,5],[],[1,0]),([302,47,1,27,3,5],[],[4,1,0]),([46,0,617,1,27,5],[],[1,0]),([121,38,508,1,3,5],[],[0,2]),([46,0,663,3,45,5],[],[]),([302,47,1,3,45,5],[],[4]),([46,296,47,1,3,5],[],[0,1]),([112,119,1,3,720,5],[742],[3,0,2]),([46,0,617,1,45,5],[],[0,4]),([121,508,1,16,3,5],[],[0]),([46,450,296,1,3,5],[754],[4]),([112,119,508,1,3,5],[],[0])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_10Ok : checkNodesBT rtW rtG rtMask rtB5_10Pools rtAutos rtBucket4 5 rtB5_10 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_10Mem : ∀ ns ∈ rtB5_10, Impossible rtG 5 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket4Ok rtB5_10Ok
def rtB5_11Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [754,779,780,782,791,797,807]
def rtB5_11 : List NodeSpec := [([46,0,398,325,3,5],[797],[]),([100,336,46,0,1,5],[754,807],[]),([46,0,1,658,916,5],[807],[]),([46,524,0,1,3,5],[797],[5]),([254,119,1,3,4,5],[],[]),([46,40,296,1,3,5],[780,807],[]),([112,119,376,1,3,5],[782],[]),([46,40,0,1,916,5],[780],[0]),([144,119,1,3,4,5],[],[]),([46,560,0,1,3,5],[],[]),([8,119,1,17,3,5],[],[]),([8,112,119,1,3,5],[779,782],[]),([46,296,0,803,3,5],[],[4]),([279,119,1,3,4],[],[]),([279,119,1,17,3,4],[791],[]),([279,119,1,3,4,5],[],[]),([270,119,1,3,4,5],[],[]),([279,119,1,16,3,4],[],[]),([46,0,742,3,5],[],[]),([46,0,742,1,3,5],[],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_11Ok : checkNodesBT rtW rtG rtMask rtB5_11Pools rtAutos rtBucket4 5 rtB5_11 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_11Mem : ∀ ns ∈ rtB5_11, Impossible rtG 5 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket4Ok rtB5_11Ok
def rtB5_12Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [754,780,797,807,810]
def rtB5_12 : List NodeSpec := [([46,0,1,923,5],[],[]),([46,0,1,923,3,5],[],[]),([46,0,728,1,3,5],[],[]),([46,0,1,919,3,5],[],[]),([46,530,0,1,3,5],[],[]),([46,464,0,1,3,5],[],[]),([46,0,696,1,3,5],[],[]),([246,119,1,3,4,5],[],[]),([46,0,52,325,3,5],[780,807],[]),([46,0,52,1,916,5],[780,797],[]),([46,0,1,326,3,5],[797,780,807,810],[0,1]),([235,203,1,2,3,5],[],[]),([221,203,1,2,3,5],[],[]),([46,0,570,1,3,5],[],[]),([46,561,0,1,3,5],[],[4]),([46,0,1,918,3,5],[],[]),([46,0,1,3,950,5],[780,810],[0,1]),([88,46,0,1,3,5],[],[]),([95,46,0,1,3,5],[],[]),([46,0,1,915,3,5],[754],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_12Ok : checkNodesBT rtW rtG rtMask rtB5_12Pools rtAutos rtBucket4 5 rtB5_12 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_12Mem : ∀ ns ∈ rtB5_12, Impossible rtG 5 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket4Ok rtB5_12Ok
def rtB5_13Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [779,780,782,797,802,810,817]
def rtB5_13 : List NodeSpec := [([105,46,0,1,3,5],[],[]),([46,0,1,916,199,5],[817,780,810],[]),([46,0,571,1,3,5],[],[]),([46,559,0,1,3,5],[797],[5]),([46,0,726,1,3,5],[],[]),([46,0,1,917,3,5],[],[]),([262,46,0,1,3,5],[],[]),([38,721,16,3,4,5],[],[3,0]),([38,1,17,3,720,5],[779],[3,0,2]),([112,38,508,1,3,5],[779],[0]),([279,119,38,1,3,4],[],[2,0]),([46,0,742,27,3,5],[],[1,0]),([46,0,1,27,923,5],[],[1,0]),([287,38,1,16,3,4],[],[0]),([38,376,16,3,911,5],[782],[3]),([38,1,17,3,911,5],[779],[2]),([38,731,16,3,4,5],[],[3,0]),([38,686,52,729,4,5],[802,779,782],[]),([38,686,376,17,3,5],[779,782],[]),([507,1,729,3,4,5],[],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_13Ok : checkNodesBT rtW rtG rtMask rtB5_13Pools rtAutos rtBucket4 5 rtB5_13 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_13Mem : ∀ ns ∈ rtB5_13, Impossible rtG 5 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket4Ok rtB5_13Ok
def rtB5_14Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [807]
def rtB5_14 : List NodeSpec := [([511,686,1,3,4,5],[],[]),([272,38,1,16,3,4],[],[0]),([336,0,1,818,45,5],[807],[]),([507,1,17,3,4,5],[],[]),([0,1,868,3,45,5],[],[]),([38,376,16,3,386,5],[],[3,0]),([38,1,881,3,4,5],[],[0,2]),([497,1,16,3,4,5],[],[]),([38,698,1,16,3,4],[],[3]),([0,1,895,3,45,5],[],[]),([38,376,16,3,210,5],[],[3,0]),([38,1,882,3,4,5],[],[0]),([38,746,16,3,4,5],[],[3]),([38,1,17,3,18,1035],[],[3,0,2]),([279,38,1,17,3,18],[],[0,2]),([358,296,1,3,5],[],[0,1,4]),([358,296,1,27,3,5],[],[0,1]),([38,742,17,3,5],[],[2,3,0,5]),([38,742,1,17,3,5],[],[]),([19,38,1,3,5],[],[0,2])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_14Ok : checkNodesBT rtW rtG rtMask rtB5_14Pools rtAutos rtBucket4 5 rtB5_14 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_14Mem : ∀ ns ∈ rtB5_14, Impossible rtG 5 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket4Ok rtB5_14Ok
def rtB5_15Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [779,791,797,810,817]
def rtB5_15 : List NodeSpec := [([19,38,1,17,3,5],[],[0]),([38,1,17,3,1013],[],[2,3,0,5]),([38,1,17,3,1013,5],[],[]),([358,296,0,1,3,5],[],[]),([38,742,17,3,4,5],[],[]),([19,38,1,3,4,5],[],[]),([38,1,17,3,4,1013],[],[]),([38,1,17,3,740,5],[779],[3,0,2]),([513,1,17,3,4,5],[791],[0]),([340,358,0,1,45,5],[],[0]),([29,358,0,1,3,45],[817,810],[0]),([112,19,38,1,3,5],[],[]),([112,511,1,3,5],[],[]),([112,38,511,1,3,5],[],[2,0]),([112,511,1,3,4,5],[],[]),([511,1,84,3,4,5],[],[]),([327,0,1,3,45,5],[797],[0]),([38,741,16,3,4,5],[],[3,0]),([46,0,663,2,3,5],[],[]),([302,47,1,2,3,5],[],[2])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_15Ok : checkNodesBT rtW rtG rtMask rtB5_15Pools rtAutos rtBucket4 5 rtB5_15 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_15Mem : ∀ ns ∈ rtB5_15, Impossible rtG 5 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket4Ok rtB5_15Ok
def rtB5_16Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [782,810]
def rtB5_16 : List NodeSpec := [([46,0,617,1,2,5],[],[]),([46,0,617,1,4,5],[],[]),([121,508,0,1,3,5],[],[0]),([279,119,0,1,3,4],[],[]),([0,742,2,3,4,1032],[],[]),([0,742,2,3,4,28],[],[]),([270,38,157,3,4,5],[],[]),([282,38,1,280,3,4],[],[]),([0,1,2,943,745,5],[],[]),([0,1,2,902,4,5],[],[]),([6,332,434,1,2,5],[],[1]),([112,340,0,1,2,5],[],[]),([112,357,0,1,2,3],[],[]),([105,0,1,2,3,1005],[],[]),([0,731,2,69,4,5],[],[5]),([0,1,2,69,87,745],[810],[]),([0,686,698,2,3,4],[],[]),([0,686,52,338,4,5],[782],[]),([0,52,2,901,4,5],[],[]),([296,1,2,922,4,5],[],[4])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_16Ok : checkNodesBT rtW rtG rtMask rtB5_16Pools rtAutos rtBucket4 5 rtB5_16 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_16Mem : ∀ ns ∈ rtB5_16, Impossible rtG 5 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket4Ok rtB5_16Ok
def rtB5_17Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [767,786,814]
def rtB5_17 : List NodeSpec := [([40,1,2,948,4,5],[],[4]),([0,52,2,185,4,1013],[],[3]),([0,747,16,338,4,5],[767],[]),([0,1,2,3,1004,581],[],[]),([0,1,16,338,745,5],[],[0]),([0,1,2,3,1001,581],[],[]),([0,1,2,3,1002,581],[],[]),([267,0,1,16,338,5],[814,786],[]),([40,1,280,949,4,5],[814],[]),([40,735,2,67,4,5],[],[5]),([40,1,2,67,4,1012],[],[5]),([112,0,1,755,2,3],[],[]),([40,1,789,2,4,5],[],[5,4]),([0,52,795,2,4,5],[],[]),([0,1,2,888,3,4],[],[]),([19,0,1,2,3,1035],[],[0]),([296,802,2,3,4,5],[],[4]),([296,803,2,923,4,5],[],[4]),([279,0,742,2,3,4],[],[]),([277,0,1,2,17,3],[],[0])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_17Ok : checkNodesBT rtW rtG rtMask rtB5_17Pools rtAutos rtBucket4 5 rtB5_17 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_17Mem : ∀ ns ∈ rtB5_17, Impossible rtG 5 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket4Ok rtB5_17Ok
def rtB5_18Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [742,754,764]
def rtB5_18 : List NodeSpec := [([279,0,742,2,17,3],[],[0]),([19,279,0,1,2,3],[],[0]),([277,19,0,1,2,3],[],[0]),([20,19,0,1,2,3],[],[0]),([0,742,2,3,4,1035],[],[]),([296,1,784,2,4,5],[],[4]),([0,742,2,3,4,1024],[],[]),([0,701,2,3,4,1013],[],[]),([51,385,0,2,923,4],[],[2]),([112,277,0,1,2,3],[],[]),([561,326,2,3,4,5],[],[]),([40,1,2,833,347,4],[],[]),([0,591,707,2,3,4],[],[]),([302,46,466,1,3,5],[],[0]),([121,119,1,3,978,5],[742],[0]),([46,466,510,1,3,5],[764,754],[]),([46,496,466,1,3,5],[],[]),([46,500,0,1,3,5],[],[]),([6,425,1,849,3,5],[764],[2]),([6,434,667,2,3,5],[],[2])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_18Ok : checkNodesBT rtW rtG rtMask rtB5_18Pools rtAutos rtBucket4 5 rtB5_18 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_18Mem : ∀ ns ∈ rtB5_18, Impossible rtG 5 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket4Ok rtB5_18Ok
def rtB5_19Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [754,764]
def rtB5_19 : List NodeSpec := [([302,46,496,1,3,5],[754],[0]),([121,119,628,1,3,5],[],[0]),([46,496,554,1,3,5],[754,764],[]),([121,21,628,1,3,5],[754],[0]),([40,655,53,2,4,5],[],[]),([541,0,1,2,896,4],[],[]),([40,52,800,2,4,5],[],[]),([40,716,53,2,4,5],[],[]),([541,0,707,2,4,5],[],[]),([6,203,610,1,2,5],[],[]),([6,425,1,666,3,5],[],[0]),([6,203,667,2,3,5],[],[]),([6,203,1,2,851,3],[],[]),([121,21,508,1,3,5],[],[1]),([6,434,610,1,2,5],[],[2]),([6,434,49,516,3,5],[],[2]),([6,434,49,180,3,5],[],[2]),([6,434,707,2,3,5],[],[2]),([6,434,1,760,2,5],[],[2]),([537,1,53,2,4,5],[],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_19Ok : checkNodesBT rtW rtG rtMask rtB5_19Pools rtAutos rtBucket4 5 rtB5_19 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_19Mem : ∀ ns ∈ rtB5_19, Impossible rtG 5 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket4Ok rtB5_19Ok
def rtB5_20Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [767,782,802,808,809,819]
def rtB5_20 : List NodeSpec := [([6,157,516,3,4,5],[802],[]),([268,0,49,180,3,4],[],[]),([0,52,157,338,4,5],[782,767],[]),([40,162,798,2,4,5],[],[]),([219,0,1,92,280,4],[],[]),([40,798,2,3,210,5],[],[]),([8,0,1,3,548,581],[],[]),([0,1,2,957,338,745],[],[]),([0,1,2,338,1008,5],[],[]),([230,0,52,2,4,5],[],[]),([0,162,1,2,958,4],[808],[]),([219,0,1,2,958,4],[809],[]),([0,1,2,958,386,5],[819],[]),([0,52,794,2,4,5],[],[]),([0,1,2,954,745,5],[],[]),([0,52,768,2,4,5],[],[]),([238,0,699,3,4,5],[],[]),([0,707,786,2,4,5],[],[]),([546,1,2,211,4,5],[],[]),([164,0,707,2,3,5],[],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_20Ok : checkNodesBT rtW rtG rtMask rtB5_20Pools rtAutos rtBucket4 5 rtB5_20 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_20Mem : ∀ ns ∈ rtB5_20, Impossible rtG 5 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket4Ok rtB5_20Ok
def rtB5_21Pools : BT (Option BoundPool) := BT.empty
lemma rtB5_21PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool rtR rtG c) rtB5_21Pools := trivial
def rtB5_21 : List NodeSpec := [([0,707,796,2,3,4],[],[]),([0,707,2,914,4,5],[],[]),([0,700,2,211,4,5],[],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_21Ok : checkNodesBT rtW rtG rtMask rtB5_21Pools rtAutos rtBucket4 5 rtB5_21 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB5_21Mem : ∀ ns ∈ rtB5_21, Impossible rtG 5 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk rtB5_21PoolsOk rtAutosOk rtBucket4Ok rtB5_21Ok
def rtNodes5 : List NodeSpec := rtB5_0 ++ rtB5_1 ++ rtB5_2 ++ rtB5_3 ++ rtB5_4 ++ rtB5_5 ++ rtB5_6 ++ rtB5_7 ++ rtB5_8 ++ rtB5_9 ++ rtB5_10 ++ rtB5_11 ++ rtB5_12 ++ rtB5_13 ++ rtB5_14 ++ rtB5_15 ++ rtB5_16 ++ rtB5_17 ++ rtB5_18 ++ rtB5_19 ++ rtB5_20 ++ rtB5_21
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtMem5 : ∀ ns ∈ rtNodes5, Impossible rtG 5 (nodeValsBT rtW ns).toFinset := forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (rtB5_0Mem) rtB5_1Mem) rtB5_2Mem) rtB5_3Mem) rtB5_4Mem) rtB5_5Mem) rtB5_6Mem) rtB5_7Mem) rtB5_8Mem) rtB5_9Mem) rtB5_10Mem) rtB5_11Mem) rtB5_12Mem) rtB5_13Mem) rtB5_14Mem) rtB5_15Mem) rtB5_16Mem) rtB5_17Mem) rtB5_18Mem) rtB5_19Mem) rtB5_20Mem) rtB5_21Mem
def rtBucket5 : BT (List (List Nat)) := buildBucketsBT rtW rtNodes5
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtBucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible rtG 5 xs.toFinset) rtBucket5 := buildBucketsBT_of_mem rtMem5
def rtB6_0Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [1,324,563,619,625,742,786,791,810]
def rtB6_0 : List NodeSpec := [([98,113,0,2,3,82,4],[1,619],[]),([98,0,1,2,3,4,997],[625],[]),([98,38,1,16,3,82,4],[742,791],[0]),([98,0,1,2,3,4,437],[563],[0,2]),([98,0,1,2,3,4,977],[],[]),([6,23,434,1,57,2,5],[742,786],[1]),([173,30,0,2,3,4,5],[],[]),([0,1,2,3,1003,45,194],[791],[]),([285,0,1,2,672,3,4],[],[]),([0,742,2,3,4,5],[],[]),([0,733,2,3,4,5],[],[0,1]),([173,0,1,2,64,3,5],[324],[]),([244,0,1,2,3,4,5],[],[]),([175,0,1,2,3,4,5],[],[]),([0,1,2,3,1003,1009,194],[791,810],[]),([131,438,1,2,3,4,5],[],[]),([36,0,1,2,920,4,5],[],[4,0]),([131,439,1,2,3,4,5],[],[]),([131,466,1,2,3,4,5],[],[]),([131,588,1,2,3,4,5],[],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_0Ok : checkNodesBT rtW rtG rtMask rtB6_0Pools rtAutos rtBucket5 6 rtB6_0 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_0Mem : ∀ ns ∈ rtB6_0, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_0Ok
def rtB6_1Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [88,158,176,547,548,764,777,779,780,803]
def rtB6_1 : List NodeSpec := [([543,0,1,3,542,4,5],[803,547,777,780],[5]),([156,1,155,2,3,4,5],[779],[]),([38,0,1,3,542,4,5],[803,547,777],[3]),([6,1,155,2,3,4,5],[],[]),([0,1,766,2,3,4,5],[176],[]),([295,462,0,1,2,4,5],[764],[0]),([288,0,1,27,3,45,5],[],[0]),([255,0,1,2,3,4,5],[548],[]),([112,0,711,1,2,3,5],[779],[]),([460,0,1,2,3,4,5],[88],[]),([6,434,154,1,2,3,5],[],[2]),([475,0,1,2,3,4,5],[158],[]),([83,449,0,1,2,4,5],[],[]),([83,38,1,16,3,4,5],[],[0]),([83,112,0,1,2,3,5],[],[]),([83,0,1,2,84,3,4],[],[]),([6,323,434,1,2,3,5],[],[1]),([36,0,1,2,923,4,5],[779],[]),([6,466,1,2,3,82,5],[],[]),([138,0,1,2,3,4,5],[],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_1Ok : checkNodesBT rtW rtG rtMask rtB6_1Pools rtAutos rtBucket5 6 rtB6_1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_1Mem : ∀ ns ∈ rtB6_1, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_1Ok
def rtB6_2Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,22,219,287,418,563,776,779,780,781,786,791,797,803,807,810,814]
def rtB6_2 : List NodeSpec := [([465,0,1,2,3,4,5],[],[]),([36,571,1,2,3,4,5],[0],[]),([478,0,1,2,3,4,5],[],[]),([0,1,2,863,3,4,5],[],[]),([8,30,0,57,69,4,5],[418,786,814],[0]),([98,36,55,2,199,3,4],[287,786,803],[2]),([411,0,1,27,3,45,5],[],[4,0]),([179,38,1,16,3,4,5],[],[0]),([36,296,1,27,3,45,5],[780,797],[0]),([112,38,1,16,3,82,5],[791],[0]),([36,0,325,27,3,45,5],[780],[0]),([46,36,0,1,3,5],[797,807,810],[0,4,1,5]),([46,36,0,1,3,45,5],[780,797],[0,4]),([279,0,1,2,16,3,4],[],[0]),([36,296,325,2,3,4,5],[22,780],[0]),([112,0,1,2,3,1014,5],[781],[]),([112,0,1,2,84,3,82],[563,779],[]),([36,326,2,3,4,5],[219,779],[]),([36,326,2,3,4,45,5],[22],[0]),([0,1,2,894,3,4,5],[776],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_2Ok : checkNodesBT rtW rtG rtMask rtB6_2Pools rtAutos rtBucket5 6 rtB6_2 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_2Mem : ∀ ns ∈ rtB6_2, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_2Ok
def rtB6_3Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [106,324,563,789,800]
def rtB6_3 : List NodeSpec := [([6,532,1,57,2,3,5],[789],[]),([159,0,1,2,3,4,5],[],[]),([158,0,1,2,3,82,5],[563],[]),([36,0,1,92,3,548,4],[800],[]),([134,0,1,2,3,4,5],[],[]),([0,1,2,856,3,4,5],[],[]),([161,0,1,2,3,4,5],[106],[]),([137,0,376,1,2,3,5],[],[]),([240,0,1,2,3,4,5],[],[]),([40,572,1,2,3,4,5],[324],[]),([0,744,2,3,4,5],[],[]),([559,0,1,2,3,4,87],[],[5]),([100,410,0,2,3,4,5],[],[4]),([0,686,2,893,3,4,5],[],[]),([0,686,2,892,3,4,5],[],[]),([0,693,1,846,3,4,5],[],[]),([531,0,1,2,3,4,5],[],[]),([105,98,0,1,2,3,4],[],[]),([98,0,1,2,3,4,921],[],[2]),([95,98,0,1,2,3,4],[],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_3Ok : checkNodesBT rtW rtG rtMask rtB6_3Pools rtAutos rtBucket5 6 rtB6_3 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_3Mem : ∀ ns ∈ rtB6_3, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_3Ok
def rtB6_4Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,188,659,776,791,818]
def rtB6_4 : List NodeSpec := [([0,579,1,2,3,210,5],[776],[]),([98,0,625,1,2,3,4],[],[]),([152,334,0,1,2,4,5],[],[]),([98,0,638,1,2,3,4],[],[]),([0,637,648,1,2,4,5],[],[]),([498,0,1,2,3,4,5],[0],[]),([152,449,0,1,2,4,5],[],[]),([152,38,1,16,3,4,5],[],[0]),([0,644,1,2,3,4,5],[],[]),([308,0,1,2,3,4,5],[],[]),([6,312,434,1,2,3,5],[],[1]),([310,0,1,2,3,4,5],[],[]),([534,0,1,2,3,4,5],[],[]),([71,152,98,30,0,2,3],[659,791,818],[0]),([6,1,780,2,3,4,5],[],[]),([40,1,799,2,3,4,5],[],[0]),([0,52,1,2,959,4,5],[0,188],[2]),([0,1,778,2,3,4,5],[0],[]),([295,0,645,1,2,4,5],[],[]),([38,712,1,16,3,4,5],[],[3])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_4Ok : checkNodesBT rtW rtG rtMask rtB6_4Pools rtAutos rtBucket5 6 rtB6_4 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_4Mem : ∀ ns ∈ rtB6_4, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_4Ok
def rtB6_5Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [383,619,683,782,791,803,808,809,810,818]
def rtB6_5 : List NodeSpec := [([112,0,712,1,2,3,5],[],[]),([253,0,1,2,3,4,5],[],[]),([0,639,1,2,3,4,5],[],[]),([541,0,1,2,838,4,5],[],[]),([6,434,657,1,2,3,5],[],[2]),([0,647,1,2,3,4,5],[],[]),([541,0,657,1,2,4,5],[],[]),([0,1,779,2,3,4,5],[],[1]),([40,0,52,712,2,4,5],[],[0]),([98,0,637,1,2,199,4],[818],[]),([148,23,30,0,2,4,5],[],[]),([71,98,90,30,0,2,3],[619,791,810],[1]),([98,23,0,162,1,2,4],[808],[]),([71,98,23,0,52,1,2],[683,803,810],[1]),([98,23,0,1,2,347,4],[],[]),([98,219,23,0,1,2,4],[809],[]),([98,417,113,0,2,3,4],[782],[0]),([98,113,0,2,199,3,4],[383],[0]),([98,113,0,165,2,3,4],[782],[2]),([176,38,1,16,3,4,5],[],[0])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_5Ok : checkNodesBT rtW rtG rtMask rtB6_5Pools rtAutos rtBucket5 6 rtB6_5 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_5Mem : ∀ ns ∈ rtB6_5, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_5Ok
def rtB6_6Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [2,9,42,218,219,779,782,786,791,803,806,807,814,818]
def rtB6_6 : List NodeSpec := [([38,1,872,16,3,4,5],[],[3,0]),([98,119,1,3,4,5],[782,786,791],[0,3,2,5]),([98,119,1,16,3,4,5],[779,791],[0,3]),([98,38,165,1,16,3,4],[782],[0,2]),([98,38,1,17,16,3,5],[779,791],[0,3]),([112,98,38,1,16,3,5],[779,791],[0]),([91,30,0,27,3,45,5],[],[4,0]),([98,0,165,1,2,944,4],[42,814],[]),([98,259,38,0,1,2,3],[803,814],[0]),([91,0,643,2,3,4,5],[219],[0]),([8,30,439,2,3,4,5],[9],[]),([98,0,686,165,2,3,4],[818,2],[2]),([98,259,0,1,2,16,3],[814],[0]),([112,98,0,165,1,2,3],[806],[]),([91,30,296,2,3,4,5],[219],[0]),([91,30,439,2,3,4,5],[218],[]),([98,0,687,1,2,3,4],[],[]),([98,0,1,2,873,16,3],[],[0]),([98,0,612,1,2,199,4],[807],[]),([6,23,434,52,1,2,5],[782],[1,5])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_6Ok : checkNodesBT rtW rtG rtMask rtB6_6Pools rtAutos rtBucket5 6 rtB6_6 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_6Mem : ∀ ns ∈ rtB6_6, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_6Ok
def rtB6_7Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [489,610,623,659,721,782,789,791,794,807,810,814,816,818]
def rtB6_7 : List NodeSpec := [([6,23,378,0,1,4,5],[],[5]),([6,23,0,52,376,2,5],[],[]),([6,23,532,1,2,3,5],[789],[]),([6,233,23,0,1,4,5],[],[0]),([98,397,0,1,2,199,4],[807],[]),([8,30,0,2,3,581,5],[782],[]),([98,0,165,157,2,3,4],[782,818,810],[]),([98,40,1,53,2,4,5],[794],[]),([98,40,0,162,1,2,4],[610],[0]),([98,40,165,1,2,67,4],[489,782,814],[2]),([98,40,141,1,2,3,4],[],[]),([8,30,0,92,3,4,190],[659,791,818],[0]),([98,40,1,2,347,4],[816,791],[]),([98,219,40,0,1,2,4],[],[]),([98,0,606,1,2,3,4],[],[]),([98,480,0,1,2,3,4],[],[]),([148,23,0,55,2,4,5],[814],[]),([44,23,429,241,1,2,4],[623,791,810],[5,4]),([8,23,0,1,2,990,5],[],[]),([44,12,23,241,1,2,4],[721,810,818],[2])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_7Ok : checkNodesBT rtW rtG rtMask rtB6_7Pools rtAutos rtBucket5 6 rtB6_7 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_7Mem : ∀ ns ∈ rtB6_7, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_7Ok
def rtB6_8Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [9,137,146,214,225,234,418,683,749,751,759,762,764,782,783,803,810]
def rtB6_8 : List NodeSpec := [([44,23,241,52,1,2,4],[683,782,810],[3]),([98,0,722,165,2,3,4],[137],[2]),([98,0,1,3,548,4,45],[762,764],[0]),([8,112,30,0,2,3,5],[9],[]),([98,0,325,165,2,3,4],[225],[]),([98,0,718,165,2,3,4],[146],[]),([8,30,0,2,3,988,5],[9],[]),([98,0,716,165,2,3,4],[234],[]),([6,98,1,166,2,3,4],[749,764],[]),([98,482,0,1,2,3,4],[],[]),([98,0,611,1,2,3,4],[],[]),([98,396,0,1,2,3,4],[],[]),([98,0,1,777,2,3,4],[803],[]),([98,527,0,52,1,2,4],[],[]),([51,23,0,599,1,2,4],[],[]),([98,0,1,2,860,3,4],[803],[]),([151,23,0,1,2,4,5],[],[]),([8,184,30,0,2,3,5],[9],[]),([8,30,0,2,3,952,4],[418,751,783],[]),([63,12,23,0,1,2,4],[214,759,803],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_8Ok : checkNodesBT rtW rtG rtMask rtB6_8Pools rtAutos rtBucket5 6 rtB6_8 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_8Mem : ∀ ns ∈ rtB6_8, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_8Ok
def rtB6_9Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [9,43,214,418,610,659,750,751,759,766,772,773,774,778,782,783,786,790,791,797,803,814,818,819]
def rtB6_9 : List NodeSpec := [([8,30,0,2,927,4,5],[659,751,783],[]),([63,23,34,0,1,2,4],[43,782,759],[]),([8,189,30,0,2,3,5],[9],[]),([8,30,0,2,3,992,5],[9],[]),([8,30,433,2,3,4,5],[418,786,814],[]),([8,187,30,0,2,3,5],[418,786,782],[]),([8,30,0,2,3,961,4],[418,786,814],[]),([56,12,23,0,1,2,4],[214,797,803],[]),([8,30,0,2,931,4,5],[418,786,814],[]),([8,30,0,2,925,4,5],[659,791,818],[]),([8,30,0,2,199,4,192],[418,786,814],[0]),([51,12,23,385,0,2,4],[214,797,803],[2]),([8,30,0,2,3,973,5],[782],[]),([8,30,442,2,3,4,5],[659,9,766],[]),([8,30,0,825,3,4,5],[659,791,772],[]),([8,353,30,0,3,4,5],[659,791,773],[]),([8,30,0,2,929,4,5],[659,791,774],[]),([56,23,34,0,1,2,4],[43,750,790],[]),([98,0,1,791,2,3,4],[778,610],[0]),([98,0,162,1,2,69,4],[819],[0])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_9Ok : checkNodesBT rtW rtG rtMask rtB6_9Pools rtAutos rtBucket5 6 rtB6_9 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_9Mem : ∀ ns ∈ rtB6_9, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_9Ok
def rtB6_10Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [185,253,274,287,369,612,710,754,764,767,779,780,782,784,790,791,797,800,801,803,807,810,814]
def rtB6_10 : List NodeSpec := [([44,23,0,162,1,2,4],[],[]),([98,0,162,52,2,185,4],[287,801,803],[0]),([160,23,0,1,2,4,5],[],[]),([98,0,707,2,3,4],[800,710],[]),([98,0,707,1,2,3,4],[],[]),([98,0,701,165,2,3,4],[782,814],[]),([181,30,0,2,3,4,5],[],[]),([98,0,702,1,2,3,4],[],[]),([98,219,0,1,2,224,4],[],[]),([98,0,593,1,2,3,4],[790,764],[]),([98,0,641,1,2,3,4],[784],[]),([98,547,165,1,2,3,4],[185,814],[0]),([168,23,0,1,2,199,5],[253,612,797],[]),([98,0,708,165,2,3,4],[801,814],[]),([168,98,0,1,2,199,3],[803,369],[]),([98,0,747,165,2,3,4],[274,767],[]),([46,0,1,3,5],[797,807,810],[0,4]),([46,0,1,3,45,5],[754,780,797,807,810],[0,4]),([38,1,17,16,3,4,5],[791,779],[3,0]),([112,38,1,16,3,4,5],[779],[0])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_10Ok : checkNodesBT rtW rtG rtMask rtB6_10Pools rtAutos rtBucket5 6 rtB6_10 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_10Mem : ∀ ns ∈ rtB6_10, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_10Ok
def rtB6_11Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [214,350,721,764,777,782,786,791,797,807,810]
def rtB6_11 : List NodeSpec := [([0,1,623,45,28],[797,807,810],[0,4]),([46,0,1,3,28],[797,807,810],[0,4]),([46,0,1,3,45,28],[807,810,797],[0,4]),([38,1,17,16,944,4,5],[791],[3,0]),([38,1,16,944,4,18,5],[782,786,791],[3,0]),([112,38,1,16,944,4,5],[],[0,3]),([86,0,1,27,3,45,28],[],[4,0]),([295,0,668,1,2,4,5],[],[]),([295,0,1,2,852,4,5],[],[]),([295,0,1,2,887,4,5],[],[]),([295,0,692,1,2,4,5],[],[]),([295,0,604,1,2,4,5],[777,721],[0]),([295,506,0,1,2,4,5],[807],[4]),([295,0,1,2,843,4,5],[],[]),([295,0,627,1,2,4,5],[777,807],[0]),([295,415,0,1,2,4,5],[214],[0]),([295,0,656,1,2,4,5],[],[]),([341,295,250,0,1,2,4],[807],[0]),([6,356,0,1,2,3,72],[764],[]),([295,0,1,2,4,18,5],[777,350,214,721],[0])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_11Ok : checkNodesBT rtW rtG rtMask rtB6_11Pools rtAutos rtBucket5 6 rtB6_11 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_11Mem : ∀ ns ∈ rtB6_11, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_11Ok
def rtB6_12Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [43,214,659,764,777,797,807,810]
def rtB6_12 : List NodeSpec := [([112,295,0,1,2,4,5],[],[]),([295,0,1,2,4,978,5],[],[]),([86,295,0,1,2,4,5],[],[]),([6,295,0,1,2,72,5],[764],[]),([112,356,0,1,2,3,4],[],[]),([295,0,1,2,816,4,5],[],[]),([268,113,0,2,3,4,5],[],[]),([8,449,0,376,2,4,5],[43],[]),([295,250,0,165,1,2,4],[214],[0]),([295,463,0,1,2,4,5],[],[]),([295,0,1,166,2,4,5],[777,807,214],[0]),([233,413,0,2,3,4,5],[659],[1]),([295,296,0,1,2,4,5],[214],[4]),([112,113,0,2,3,4,5],[],[]),([295,296,0,1,27,45,5],[797],[4,0]),([295,0,1,27,45,18,5],[807,797,810],[0]),([86,295,0,1,27,45,5],[],[0]),([112,113,38,16,3,4,5],[],[0,3]),([295,46,0,1,5],[807,797,810],[0,4]),([295,46,0,1,45,5],[807,797,810],[0,4])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_12Ok : checkNodesBT rtW rtG rtMask rtB6_12Pools rtAutos rtBucket5 6 rtB6_12 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_12Mem : ∀ ns ∈ rtB6_12, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_12Ok
def rtB6_13Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [210,214,350,576,721,742,745,754,779,780,791,797,807,810]
def rtB6_13 : List NodeSpec := [([268,449,0,1,2,4,5],[],[]),([226,449,0,1,2,4,5],[],[]),([295,0,599,1,2,4,5],[],[]),([295,479,0,1,2,4,5],[],[]),([295,250,0,1,2,199,4],[807],[0]),([295,0,1,53,2,4,5],[745,214,721],[0]),([233,443,0,1,2,3,4],[576],[1]),([219,443,0,1,2,3,4],[],[]),([295,0,1,2,347,4,5],[721,350],[0]),([209,295,0,1,2,4,5],[214],[0]),([219,295,0,1,2,4,5],[],[]),([233,0,1,680,3,4,5],[],[]),([296,1,2,876,3,4,5],[210],[]),([0,1,2,875,3,4,5],[],[]),([306,0,1,876,3,45,5],[754],[]),([46,0,1,876,3,5],[780,797,807,810],[0,4]),([46,0,1,876,3,45,5],[780],[0,4]),([38,1,17,16,3,999,5],[742,791,779],[3]),([112,38,1,16,3,999,5],[742,779],[0]),([38,1,875,16,3,4,5],[],[3])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_13Ok : checkNodesBT rtW rtG rtMask rtB6_13Pools rtAutos rtBucket5 6 rtB6_13 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_13Mem : ∀ ns ∈ rtB6_13, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_13Ok
def rtB6_14Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [742,754,779,780,782,786,791,797,807,810]
def rtB6_14 : List NodeSpec := [([121,38,1,16,3,4,5],[],[0]),([500,0,1,2,3,4,5],[],[]),([112,453,0,1,2,3,5],[],[]),([302,0,1,27,3,45,5],[797],[4,0]),([38,500,1,16,3,4,5],[],[3]),([306,296,1,27,3,45,5],[754,780,797],[0]),([112,453,38,1,16,3,5],[742,779],[0]),([306,46,0,1,3,5],[780,754,797,807,810],[0,4]),([306,46,0,1,3,45,5],[780],[0,4]),([302,46,0,1,3,5],[797,807,810],[4,0,1]),([46,0,47,1,3,5],[797,807,810],[0,4,1,5]),([121,119,1,3,4,5],[782,786,791],[0,3,2,5]),([46,450,0,1,3,5],[797,807,810],[0,4,1]),([318,46,0,1,3,5],[797,807,810],[0,4,1]),([46,0,398,1,3,5],[797,807,810],[0,4,1]),([336,46,0,1,3,5],[807,797,810],[0,4,1]),([46,0,1,658,3,5],[807,797,810],[0,1,4]),([46,40,0,1,3,5],[807,797,810],[0,5,4]),([8,119,1,3,4,5],[782,786,791],[0,3,5]),([46,0,52,1,3,5],[797,807,810],[0,3,4])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_14Ok : checkNodesBT rtW rtG rtMask rtB6_14Pools rtAutos rtBucket5 6 rtB6_14 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_14Mem : ∀ ns ∈ rtB6_14, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_14Ok
def rtB6_15Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [742,754,779,780,782,786,791,797,807,810]
def rtB6_15 : List NodeSpec := [([46,0,1,199,3,5],[807,810,797],[0,1,4]),([302,46,0,1,27,3,5],[797],[0,1]),([46,0,47,1,27,3,5],[754,780,807,810],[0,1]),([121,119,38,1,3,4,5],[],[3,0,2]),([46,450,0,1,27,3,5],[754,780],[4,0,1]),([302,46,0,1,3,45,5],[797],[0]),([46,0,47,1,3,45,5],[807,780,810],[0,4,1]),([121,119,1,16,3,4,5],[],[3,0]),([46,450,0,1,3,45,5],[754,780],[4,0]),([318,46,0,1,3,45,5],[797],[]),([46,0,398,1,3,45,5],[797],[0]),([336,46,0,1,3,45,5],[807],[0]),([46,0,1,658,3,45,5],[807],[0]),([46,40,0,1,3,45,5],[780,807],[0,5,4]),([8,119,1,16,3,4,5],[779,782],[0,5]),([46,296,0,1,3,5],[754,780,797,807,810],[0,4,1,5]),([46,296,0,1,3,45,5],[797,780],[4]),([46,0,1,3,18,5],[780,797,807,810],[0,4,1]),([86,46,0,1,3,5],[780,797,807,810],[0,1]),([112,119,1,3,4,5],[742,782,786,779,791],[0,3,2,5])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_15Ok : checkNodesBT rtW rtG rtMask rtB6_15Pools rtAutos rtBucket5 6 rtB6_15 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_15Mem : ∀ ns ∈ rtB6_15, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_15Ok
def rtB6_16Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [742,754,779,780,782,786,791,797,802,807,810,817]
def rtB6_16 : List NodeSpec := [([112,119,1,16,3,4,5],[779],[3]),([46,0,52,1,3,45,5],[780,797,807],[0,5]),([46,0,325,1,3,5],[797,780,807,810],[0,2,4,1,3]),([46,0,325,1,3,45,5],[797,780],[]),([91,46,0,1,3,5],[780,797,807,810],[0,1]),([46,0,1,916,3,5],[807,797,780,810],[0,1,4]),([46,0,1,916,3,45,5],[807,780],[]),([100,46,0,1,3,5],[780,807,797,810],[0,1]),([46,0,1,199,3,45,5],[817,780,807,810],[0,1]),([38,1,16,3,4,720,5],[779,782,786],[3,0,2]),([450,0,1,27,3,45,5],[780,754],[0,4]),([46,296,0,1,27,3,5],[754,797],[4,0,1]),([46,0,1,27,3,18,5],[797,807,810],[0,1]),([86,46,0,1,27,3,5],[],[0,1]),([112,119,38,1,3,4,5],[742],[3,0,2]),([38,669,1,16,3,4,5],[802],[3]),([105,0,1,27,3,45,5],[],[0]),([38,675,1,16,3,4,5],[791],[3,2]),([38,1,16,3,4,911,5],[779,782,786],[3,0,2]),([144,38,1,16,3,4,5],[],[0])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_16Ok : checkNodesBT rtW rtG rtMask rtB6_16Pools rtAutos rtBucket5 6 rtB6_16 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_16Mem : ∀ ns ∈ rtB6_16, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_16Ok
def rtB6_17Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [742,754,779,780,782,786,791,802,817]
def rtB6_17 : List NodeSpec := [([88,0,1,27,3,45,5],[],[0]),([38,682,1,16,3,4,5],[],[3]),([95,0,1,27,3,45,5],[],[0]),([38,686,52,16,3,4,5],[802,779,786],[3,0]),([38,686,376,16,3,4,5],[779],[3,0]),([38,686,165,16,3,4,5],[779,791],[3]),([38,686,1,729,3,4,5],[782,786],[0]),([100,0,1,27,3,87,5],[780],[4]),([38,686,1,17,3,4,5],[782],[0]),([86,0,1,27,916,3,5],[780],[4]),([38,1,16,3,4,974,5],[779],[3]),([38,1,16,886,3,4,5],[791],[3,2]),([38,1,16,889,3,4,5],[],[3]),([507,1,16,3,4,5],[782,779],[3,0]),([38,693,1,16,3,4,5],[],[3]),([100,296,0,1,27,3,5],[780],[4]),([262,0,1,27,3,45,5],[754,817],[0]),([38,380,1,16,3,4,5],[742],[3]),([38,1,16,3,4,386,5],[786,779,782],[3,0,2]),([148,38,1,16,3,4,5],[742],[0])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_17Ok : checkNodesBT rtW rtG rtMask rtB6_17Pools rtAutos rtBucket5 6 rtB6_17 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_17Mem : ∀ ns ∈ rtB6_17, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_17Ok
def rtB6_18Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [742,779,782,786,791,797,802]
def rtB6_18 : List NodeSpec := [([209,0,1,27,3,45,5],[797],[4,0]),([38,162,1,16,3,4,5],[742],[3]),([219,0,1,27,3,45,5],[],[0]),([38,52,376,16,3,4,5],[802,786],[3,0]),([8,38,376,16,3,4,5],[742,782],[0]),([254,38,1,16,3,4,5],[],[0]),([226,38,1,16,3,4,5],[],[0]),([268,38,1,16,3,4,5],[],[0]),([38,376,165,16,3,4,5],[791],[3,0]),([38,376,1,17,16,3,5],[779,782],[3,0]),([112,38,376,1,16,3,5],[782],[0]),([38,1,874,16,3,4,5],[],[3]),([38,713,1,16,3,4,5],[],[3]),([463,0,1,27,3,45,5],[],[0]),([8,38,1,17,16,3,5],[779],[0]),([8,112,38,1,16,3,5],[779,782],[0]),([246,38,1,16,3,4,5],[],[0]),([219,38,1,16,3,4,5],[],[1]),([38,1,16,3,4,210,5],[791,779,786],[3,0,2]),([233,42,1,2,3,72,5],[791],[0,1])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_18Ok : checkNodesBT rtW rtG rtMask rtB6_18Pools rtAutos rtBucket5 6 rtB6_18 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_18Mem : ∀ ns ∈ rtB6_18, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_18Ok
def rtB6_19Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [742,754,779,780,782,791,797,807,810]
def rtB6_19 : List NodeSpec := [([38,165,1,84,16,3,4],[779,782],[3]),([270,38,1,16,3,4,5],[],[0]),([112,38,1,17,3,4,5],[742,779],[]),([38,1,17,16,3,4,1035],[],[3,0]),([279,38,1,16,3,4],[],[2,0]),([279,38,1,17,16,3,4],[791],[0]),([279,38,1,16,3,4,5],[],[0]),([38,1,17,3,18,5],[779],[2,3,0,5]),([38,1,17,3,4,18,5],[],[3,0,2]),([38,1,17,84,3,4,5],[791],[0,3]),([91,296,0,1,27,3,5],[780,797],[4,0]),([358,0,1,3,45,5],[754,780],[0,1]),([358,0,1,27,3,45,5],[807,810],[0,1]),([38,742,16,3,4,5],[779],[2,3,0,5]),([38,742,1,16,3,4,5],[],[3,0]),([38,1,16,3,4,1013],[779],[2,3,0,5]),([38,1,16,3,4,1013,5],[],[3,0]),([38,715,1,16,3,4,5],[],[3]),([464,0,1,27,3,45,5],[],[0]),([86,439,1,27,3,5],[780],[4,1,0])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_19Ok : checkNodesBT rtW rtG rtMask rtB6_19Pools rtAutos rtBucket5 6 rtB6_19 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_19Mem : ∀ ns ∈ rtB6_19, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_19Ok
def rtB6_20Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [742,754,764,779,780,781,782,786,791,797,803,807,810,814,818]
def rtB6_20 : List NodeSpec := [([86,439,0,1,27,3,5],[],[4]),([38,1,16,885,3,4,5],[],[3]),([511,1,16,3,4,5],[742,779],[3,0,2]),([38,511,1,16,3,4,5],[742],[2,3,0,5]),([38,688,1,16,3,4,5],[],[3]),([86,0,325,1,27,3,5],[780],[4]),([221,42,1,2,3,72,5],[],[0]),([38,1,16,3,4,740,5],[742,782,791,786,779],[3,0,2]),([235,42,1,2,3,72,5],[],[0]),([38,1,16,3,4,976,5],[779],[3]),([38,1,873,16,3,4,5],[],[3,0]),([513,1,16,3,4,5],[742,779,791],[0]),([38,687,1,16,3,4,5],[],[3]),([302,46,0,1,2,3,5],[797,764],[0]),([46,0,47,1,2,3,5],[754,780,807,810],[0,1]),([121,119,0,1,3,4,5],[742,754],[0]),([46,450,0,1,2,3,5],[754,780],[4]),([46,0,1,16,3,5],[764,780,754,797,807,810],[0]),([6,46,0,1,3,5],[754,780,764,781,797,803,807,814,810,818],[0]),([46,296,0,1,2,3,5],[797,764,780],[4])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_20Ok : checkNodesBT rtW rtG rtMask rtB6_20Pools rtAutos rtBucket5 6 rtB6_20 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_20Mem : ∀ ns ∈ rtB6_20, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_20Ok
def rtB6_21Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,60,127,324,506,563,721,742,743,754,760,766,776,777,778,779,780,792,803,810,814,818]
def rtB6_21 : List NodeSpec := [([112,119,0,1,3,4,5],[742,754,779],[]),([279,38,0,1,16,3,4],[],[0]),([46,0,1,2,3,72,5],[754,780],[]),([6,46,0,1,2,3,5],[754,780],[]),([0,1,2,3,72,45,1032],[742,810],[]),([38,0,1,17,3,45,5],[814,779],[]),([6,439,1,27,2,3,5],[780],[]),([279,38,0,1,2,3,4],[803,814],[0,2]),([358,0,1,2,3,4,5],[777,324,778,563,780],[]),([38,0,742,2,3,4,5],[60,776,779],[1,5]),([38,0,1,2,3,4,1013],[779],[5,3]),([511,0,1,2,3,4,5],[779],[]),([339,0,1,3,338,5],[760,803,780,818],[]),([38,1,769,157,3,4,5],[743,792,779],[0,2]),([158,38,1,157,3,4,5],[779],[]),([8,241,574,1,2,3,5],[766],[]),([8,0,1,2,883,3,5],[],[]),([0,1,772,2,3,4,5],[0,127],[2]),([348,0,1,2,3,4,5],[721,506],[]),([181,42,0,1,2,3,5],[779],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_21Ok : checkNodesBT rtW rtG rtMask rtB6_21Pools rtAutos rtBucket5 6 rtB6_21 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_21Mem : ∀ ns ∈ rtB6_21, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_21Ok
def rtB6_22Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,42,213,214,287,369,489,551,563,612,770,776,778,780,782,783,786,801,807,808,815]
def rtB6_22 : List NodeSpec := [([38,0,376,2,3,386,5],[801],[5,0]),([497,0,1,2,3,4,5],[0,42],[0]),([38,0,698,1,2,3,4],[287,489],[3,5,0]),([0,632,1,2,3,4,5],[],[]),([0,1,782,2,3,4,5],[783,808],[3]),([0,633,1,2,3,4,5],[],[]),([0,52,1,2,943,4,5],[42,807],[]),([115,0,518,2,3,4,5],[0,782],[]),([8,0,518,2,3,4,5],[0],[]),([0,52,1,2,869,4,5],[213],[5]),([38,0,376,2,3,210,5],[770,815],[2,5,0]),([0,1,774,2,3,4,5],[0],[]),([0,1,2,857,3,4,5],[],[]),([502,0,1,2,3,4,5],[0],[]),([324,0,1,2,3,4,5],[214,778,563],[]),([167,0,1,27,2,3,5],[780,612],[]),([160,0,1,27,2,3,5],[780,369],[]),([38,0,746,2,3,4,5],[776,551],[3,5,0]),([504,0,1,2,3,4,5],[],[]),([6,434,1,821,2,3,5],[786],[2,0])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_22Ok : checkNodesBT rtW rtG rtMask rtB6_22Pools rtAutos rtBucket5 6 rtB6_22 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_22Mem : ∀ ns ∈ rtB6_22, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_22Ok
def rtB6_23Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [424,764,779,780]
def rtB6_23 : List NodeSpec := [([6,351,434,1,2,3,5],[],[1]),([6,332,0,1,2,72,5],[424],[1,0]),([296,466,1,2,3,4,5],[],[]),([112,0,628,1,2,3,5],[],[]),([6,332,0,1,2,4,5],[],[0]),([112,402,0,1,2,3,5],[],[]),([40,0,742,2,3,4,5],[779],[]),([40,0,1,2,3,4,1013],[779],[]),([0,686,1,846,3,4,5],[],[]),([112,0,722,1,2,3,5],[],[]),([112,351,0,1,3,5],[],[]),([112,0,325,1,2,3,5],[],[]),([112,0,1,2,3,736,5],[],[]),([6,499,1,16,3,4,5],[764],[]),([112,0,591,1,2,3,5],[],[]),([0,686,1,849,3,4,5],[],[]),([112,541,0,1,2,3,5],[],[]),([112,473,0,1,2,3,5],[],[]),([112,358,0,1,2,3,5],[780],[0]),([6,439,376,1,2,3,5],[],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_23Ok : checkNodesBT rtW rtG rtMask rtB6_23Pools rtAutos rtBucket5 6 rtB6_23 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_23Mem : ∀ ns ∈ rtB6_23, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_23Ok
def rtB6_24Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,509,577,743,756,776,777,778,779,781,802]
def rtB6_24 : List NodeSpec := [([112,350,0,1,2,3,5],[],[]),([8,0,326,2,3,4,5],[0],[]),([0,686,1,242,3,4,5],[],[]),([105,250,0,1,2,3,4],[],[0]),([40,1,2,950,4,5],[509,779],[]),([0,731,2,3,4,5],[781],[0,1]),([0,686,1,2,912,4,5],[],[]),([95,250,0,1,2,3,4],[],[]),([0,1,2,3,736,210],[781],[2,4]),([0,686,516,3,4,5],[802,756],[]),([209,0,1,2,916,4,5],[],[4]),([219,0,1,2,916,4,5],[],[]),([40,0,1,2,199,4,87],[],[5,4]),([268,0,1,2,729,4,5],[],[]),([0,1,2,3,736,581],[781,778],[2]),([226,0,1,2,729,4,5],[],[]),([219,0,1,2,729,4,5],[],[]),([233,0,1,2,3,4,736],[577],[1]),([0,686,1,3,338,4,5],[743,777],[0]),([0,1,2,898,3,4,5],[776,778],[3])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_24Ok : checkNodesBT rtW rtG rtMask rtB6_24Pools rtAutos rtBucket5 6 rtB6_24 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_24Mem : ∀ ns ∈ rtB6_24, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_24Ok
def rtB6_25Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,2,351,569,742,754,779,780,781,803,817]
def rtB6_25 : List NodeSpec := [([287,0,1,2,16,3,4],[],[0]),([40,1,2,950,4,45,5],[351],[4]),([296,1,2,3,950,4,5],[780],[4,1]),([0,731,2,16,3,4,5],[781],[0,3]),([88,439,1,2,3,4,5],[],[]),([0,686,52,2,729,4,5],[779,2,780],[0]),([40,296,1,2,916,4,5],[351,780],[4]),([112,0,686,376,2,3,5],[0,779],[]),([0,686,165,2,84,3,4],[569,2],[]),([279,0,686,1,2,3,4],[],[]),([0,686,1,2,923,4,5],[],[]),([0,686,1,2,3,4,1013],[],[]),([272,0,1,2,16,3,4],[803],[0]),([100,412,0,2,3,4,5],[],[]),([0,1,2,69,45,745,5],[754,817],[]),([0,695,1,16,3,4,5],[742,754],[]),([381,0,1,2,3,4,5],[],[]),([112,0,380,1,2,3,5],[],[]),([40,1,2,347,4,45,5],[779],[4,0]),([0,1,2,881,3,4,5],[],[0,3,5])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_25Ok : checkNodesBT rtW rtG rtMask rtB6_25Pools rtAutos rtBucket5 6 rtB6_25 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_25Mem : ∀ ns ∈ rtB6_25, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_25Ok
def rtB6_26Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,287,489,742,745,750,759,764,767,777,781,802,803,814]
def rtB6_26 : List NodeSpec := [([0,598,1,2,3,4,5],[],[]),([0,698,1,2,16,3,4],[287,489],[0,2]),([0,671,1,2,3,4,5],[],[]),([379,0,1,2,3,4,5],[],[]),([0,670,1,2,3,4,5],[],[]),([0,52,1,16,338,4,5],[745,777,767],[0]),([254,0,52,1,2,4,5],[0],[]),([112,0,52,376,2,3,5],[781],[]),([0,52,1,2,3,4,1013],[],[0]),([112,268,0,1,2,3,5],[],[]),([0,1,2,3,1005,45,188],[742],[4,2]),([8,798,2,16,3,4,5],[803],[]),([0,52,1,280,4,45,5],[745,802,767],[5]),([51,0,1,2,3,1005,45],[750,759],[2]),([51,0,1,2,3,72,581],[750,759],[0]),([40,1,280,67,4,45,5],[742,814],[5,0]),([0,580,1,2,3,45,5],[764],[]),([0,710,2,3,4,5],[],[]),([0,735,2,3,4,5],[],[]),([40,0,735,2,3,4,5],[],[0])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_26Ok : checkNodesBT rtW rtG rtMask rtB6_26Pools rtAutos rtBucket5 6 rtB6_26 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_26Mem : ∀ ns ∈ rtB6_26, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_26Ok
def rtB6_27Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,324,563,776,777,779,781]
def rtB6_27 : List NodeSpec := [([40,0,1,2,3,4,1012],[],[0]),([254,0,1,2,199,4,5],[563],[]),([112,226,0,1,2,3,5],[],[]),([112,0,1,754,2,3,5],[781],[0]),([112,0,376,165,2,3,5],[781],[]),([40,1,53,2,4,45,5],[779],[5,0,4]),([40,0,52,325,2,4,5],[],[0]),([0,1,795,2,3,4,5],[776,777],[0]),([529,0,1,2,3,4,5],[],[]),([40,570,1,2,3,4,5],[324],[]),([248,0,1,2,3,4,5],[],[]),([112,0,713,1,2,3,5],[],[]),([146,0,1,2,3,4,5],[],[]),([112,0,1,2,3,150,5],[],[]),([0,1,789,2,3,4,5],[0],[0,4]),([0,707,2,3,4,72,5],[],[1]),([0,690,1,2,3,4,5],[],[]),([233,0,1,2,220,4,5],[],[1]),([0,694,1,2,3,4,5],[],[]),([219,0,1,2,84,3,4],[],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_27Ok : checkNodesBT rtW rtG rtMask rtB6_27Pools rtAutos rtBucket5 6 rtB6_27 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_27Mem : ∀ ns ∈ rtB6_27, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_27Ok
def rtB6_28Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [60,185,188,563,630,776,778,779,780,781,803,814]
def rtB6_28 : List NodeSpec := [([0,52,1,2,704,4,5],[185,188],[]),([296,803,2,3,4,18,5],[],[4,0,1]),([279,0,1,2,3,4,18],[778,630,803,814],[0,2]),([112,279,0,1,2,3,4],[],[]),([279,0,1,2,17,3,18],[],[0,2]),([19,0,1,2,3,5],[779,780],[0]),([19,0,1,2,17,3,5],[],[0]),([296,742,2,3,4,5],[780,781],[0,4]),([296,742,1,2,3,4,5],[],[4]),([296,1,2,923,4,5],[780,781],[0,4]),([296,1,2,923,3,4,5],[],[4]),([19,0,1,2,3,4,5],[778,563],[0]),([296,0,742,2,3,4,5],[60,776],[4]),([296,0,1,2,923,4,5],[],[4]),([296,1,326,2,3,4,5],[776,780],[0,1,4]),([112,0,742,2,3,5],[],[]),([112,0,742,1,2,3,5],[],[]),([112,0,1,2,3,1013],[],[]),([112,0,1,2,3,1013,5],[],[]),([44,0,742,2,3,4,5],[60,776,779],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_28Ok : checkNodesBT rtW rtG rtMask rtB6_28Pools rtAutos rtBucket5 6 rtB6_28 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_28Mem : ∀ ns ∈ rtB6_28, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_28Ok
def rtB6_29Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [776,778,779,781]
def rtB6_29 : List NodeSpec := [([0,742,2,3,955,4,5],[776],[]),([85,0,1,2,3,4,1013],[778],[]),([71,0,742,2,3,4,5],[781],[]),([44,0,1,2,923,4,5],[779],[4,1]),([0,742,2,3,4,5,192],[],[4]),([51,0,1,2,923,4,5],[],[0]),([0,742,2,923,4,5],[],[]),([0,742,1,2,923,4,5],[],[]),([75,0,742,2,3,4],[],[]),([75,0,742,2,3,4,5],[],[]),([75,0,742,1,2,3,4],[],[]),([73,0,742,2,3,4,5],[],[]),([0,325,1,2,923,4,5],[],[]),([61,0,742,2,3,4,5],[],[]),([73,0,1,2,923,4,5],[],[]),([112,19,0,1,2,3,5],[],[0]),([112,0,1,2,885,3,5],[],[]),([112,0,688,1,2,3,5],[],[]),([112,275,0,1,2,3,5],[],[]),([0,705,2,3,4,5],[],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_29Ok : checkNodesBT rtW rtG rtMask rtB6_29Pools rtAutos rtBucket5 6 rtB6_29 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_29Mem : ∀ ns ∈ rtB6_29, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_29Ok
def rtB6_30Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [22,579,754,762,764,779,780,818]
def rtB6_30 : List NodeSpec := [([91,0,326,2,3,4,5],[22],[0]),([158,0,325,1,2,3,5],[],[]),([0,705,2,220,3,4,5],[],[]),([561,0,325,2,3,4,5],[22],[0]),([0,687,1,2,84,3,4],[],[]),([0,705,2,3,4,72,5],[780],[1,2]),([40,0,1,2,833,199,4],[818],[0]),([0,591,1,2,180,3,4],[579],[2]),([219,0,1,2,833,3,4],[],[]),([527,0,1,2,833,3,4],[],[]),([463,0,1,2,833,3,4],[],[]),([219,0,591,1,2,3,4],[],[]),([0,591,1,2,3,548,4],[762],[0]),([511,0,1,849,3,4,5],[764,779],[]),([473,0,1,2,3,988,5],[],[]),([6,466,376,1,2,3,5],[],[]),([6,25,466,1,2,3,5],[754],[]),([6,466,1,2,64,3,5],[],[]),([40,510,52,1,2,4,5],[],[]),([40,510,1,2,199,4,5],[],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_30Ok : checkNodesBT rtW rtG rtMask rtB6_30Pools rtAutos rtBucket5 6 rtB6_30 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_30Mem : ∀ ns ∈ rtB6_30, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_30Ok
def rtB6_31Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [336,742,754,764,779,780,781,782,791,797,803,807,810,814,818]
def rtB6_31 : List NodeSpec := [([233,0,1,849,3,4,5],[],[]),([237,0,1,816,3,4,5],[],[]),([496,466,1,2,3,4,5],[],[]),([213,466,1,2,3,4,5],[],[]),([6,499,1,2,849,3,5],[764],[]),([46,0,466,1,3,5],[764,754,810,797,807],[0,4]),([6,203,1,2,849,3,5],[742],[2,4,0]),([6,434,1,816,849,3,5],[742,764],[2]),([6,434,499,1,816,3,5],[742,764],[2]),([6,434,1,2,666,3,5],[782,791],[2,0,5]),([6,434,500,1,2,3,5],[],[2]),([46,0,466,1,3,4,5],[781,764],[]),([46,496,0,1,3,5],[754,764,803,814,818],[0,4]),([6,203,499,1,2,3,5],[742],[2,1]),([6,434,492,1,2,3,5],[],[2]),([6,434,499,1,820,3,5],[742,764],[2]),([46,496,0,1,2,3,5],[754,780],[]),([40,0,655,52,2,4,5],[803],[0]),([541,0,1,2,516,4,5],[779,336],[2,0]),([219,0,1,2,850,3,4],[],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_31Ok : checkNodesBT rtW rtG rtMask rtB6_31Pools rtAutos rtBucket5 6 rtB6_31 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_31Mem : ∀ ns ∈ rtB6_31, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_31Ok
def rtB6_32Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [23,336,742,754,764,779,782,786,791,797]
def rtB6_32 : List NodeSpec := [([40,1,800,2,3,4,5],[],[0]),([40,0,52,716,2,4,5],[23,797],[0]),([219,541,0,1,2,4,5],[],[]),([541,0,1,2,548,4,5],[779,336],[0,4]),([473,0,1,2,3,992,5],[779],[]),([473,0,1,2,3,581,5],[],[]),([6,425,203,1,2,3,5],[742,764,786],[2,4,0]),([6,203,1,2,666,3,5],[782,791],[4,0]),([121,21,119,1,3,4,5],[742,754],[0,2]),([6,203,492,1,2,3,5],[],[2,1]),([6,425,434,1,2,3,5],[764,742,786],[2,5,0]),([121,21,32,1,3,4,5],[754,742],[0,2]),([6,90,434,49,2,3,5],[742,782],[1]),([6,330,434,1,2,3,5],[],[1]),([6,434,654,1,2,3,5],[],[2]),([6,317,434,1,2,3,5],[],[1]),([6,434,49,52,2,3,5],[786],[2,0]),([6,434,49,165,2,3,5],[791],[2,0]),([6,434,1,811,2,3,5],[],[2]),([6,316,434,1,2,3,5],[],[1])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_32Ok : checkNodesBT rtW rtG rtMask rtB6_32Pools rtAutos rtBucket5 6 rtB6_32 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_32Mem : ∀ ns ∈ rtB6_32, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_32Ok
def rtB6_33Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,462,563,756,778,782,786,791,801]
def rtB6_33 : List NodeSpec := [([6,434,395,1,2,3,5],[],[2]),([6,434,1,2,516,3,5],[786,791],[2,0,5]),([6,233,434,1,2,3,5],[791],[0]),([6,434,162,1,2,3,5],[],[2]),([6,219,434,1,2,3,5],[],[0]),([6,434,1,2,180,3,5],[791,782],[2,0,5]),([6,375,434,1,2,3,5],[786],[2,0]),([6,383,434,1,2,3,5],[],[2]),([8,0,758,2,3,4,5],[],[]),([537,0,52,1,2,4,5],[0],[0]),([537,0,1,2,199,4,5],[563],[]),([0,582,1,2,3,581,5],[778],[]),([6,90,157,2,3,4,5],[],[]),([6,52,157,2,3,4,5],[462],[0]),([6,165,157,2,3,4,5],[782],[]),([536,0,1,2,3,4,5],[],[]),([6,1,775,2,3,4,5],[],[]),([6,0,49,516,3,4,5],[756,801],[2,0]),([6,0,49,180,3,4,5],[],[0]),([481,0,1,2,3,4,5],[],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_33Ok : checkNodesBT rtW rtG rtMask rtB6_33Pools rtAutos rtBucket5 6 rtB6_33 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_33Mem : ∀ ns ∈ rtB6_33, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_33Ok
def rtB6_34Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [192,324,468,776,778,780,782,789,796,800]
def rtB6_34 : List NodeSpec := [([307,0,1,2,3,4,5],[],[]),([6,606,1,2,3,4,5],[],[]),([0,600,1,2,3,4,5],[],[]),([549,0,1,2,3,4,5],[],[]),([6,0,1,2,896,3,4],[192,780,800,468],[5]),([368,0,1,2,3,4,5],[],[]),([0,697,1,2,3,4,5],[778],[]),([6,1,791,2,3,4,5],[778],[]),([6,0,162,376,2,3,5],[],[]),([392,0,1,2,3,4,5],[],[]),([6,391,0,376,2,3,5],[],[]),([6,376,165,166,2,3,5],[],[]),([6,383,0,376,2,3,5],[],[]),([6,0,376,165,92,2,3],[782],[]),([40,1,765,2,3,4,5],[324],[]),([6,532,1,92,2,3,5],[796],[]),([6,140,532,1,2,3,5],[796],[]),([6,532,1,2,199,3,5],[789],[]),([8,0,1,2,830,3,5],[],[]),([0,573,1,2,3,210,5],[776,778,796],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_34Ok : checkNodesBT rtW rtG rtMask rtB6_34Pools rtAutos rtBucket5 6 rtB6_34 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_34Mem : ∀ ns ∈ rtB6_34, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_34Ok
def rtB6_35Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,324,536,598,749,758,764,777,783,784,797,807,818]
def rtB6_35 : List NodeSpec := [([6,1,785,166,2,4,5],[783],[]),([54,21,1,53,2,3,4],[784],[]),([521,0,1,2,3,4,5],[],[]),([6,0,1,92,180,3,4],[797],[4,5]),([214,0,1,2,3,4,5],[],[]),([6,0,1,760,2,4,5],[],[0]),([229,0,1,2,3,4,5],[0],[]),([6,0,1,92,3,548,4],[807],[4,5]),([538,0,1,2,3,4,5],[324],[]),([477,0,1,2,3,4,5],[0],[]),([6,432,1,2,3,4,5],[764],[]),([222,0,1,2,3,4,5],[0],[]),([517,0,1,2,3,4,5],[],[]),([6,0,707,2,3,4,5],[536],[5,0]),([236,0,1,2,3,4,5],[],[]),([268,0,1,2,242,3,4],[],[]),([268,463,0,1,2,3,4],[],[]),([268,0,49,165,2,3,4],[818],[0]),([268,0,1,166,2,3,4],[749,777],[]),([268,0,1,2,180,3,4],[758,598],[0])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_35Ok : checkNodesBT rtW rtG rtMask rtB6_35Pools rtAutos rtBucket5 6 rtB6_35 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_35Mem : ∀ ns ∈ rtB6_35, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_35Ok
def rtB6_36Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [59,263,324,326,327,377,532,697,743,750,751,762,764,774,777,782,783,800,803,807,809,814,817,818]
def rtB6_36 : List NodeSpec := [([268,0,141,1,2,3,4],[],[]),([268,0,395,1,2,3,4],[],[]),([0,1,157,3,338,4,5],[743,777,764],[0]),([40,52,798,2,4,5],[377,814,782,326,327,807],[2,0,3]),([40,165,798,2,3,4,5],[],[0]),([40,1,798,2,199,4,5],[697],[0]),([0,532,1,2,3,581,5],[],[]),([8,0,1,2,199,3,581],[762,532],[0]),([51,12,0,1,2,3,1005],[750],[]),([0,1,2,338,745,5],[817,774],[0,4,2,1]),([0,162,1,2,280,4,5],[783],[5,4]),([219,0,1,2,3,4,581],[800,809],[]),([0,674,52,2,280,4,5],[782],[5]),([40,0,1,2,199,4,581],[818,751,807],[5]),([219,0,1,2,280,4,5],[783],[0]),([0,52,703,2,338,4,5],[263,803],[]),([282,0,1,2,280,3,4],[814],[0]),([270,0,157,2,3,4,5],[59],[0]),([158,0,1,2,64,3,5],[324],[]),([230,0,1,2,3,4,5],[],[0])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_36Ok : checkNodesBT rtW rtG rtMask rtB6_36Pools rtAutos rtBucket5 6 rtB6_36 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_36Mem : ∀ ns ∈ rtB6_36, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_36Ok
def rtB6_37Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,758,767,777,782,783,798,802,807,808,809,819]
def rtB6_37 : List NodeSpec := [([158,402,0,1,2,3,5],[],[]),([213,596,1,2,3,4,5],[],[]),([178,350,0,1,2,3,5],[],[]),([237,0,1,835,3,4,5],[],[]),([252,0,1,2,3,4,5],[],[]),([178,0,376,1,2,3,5],[0],[]),([279,0,1,2,177,3,4],[],[]),([249,0,1,2,3,4,5],[],[]),([40,608,1,2,3,4,5],[],[]),([0,52,767,2,4,5],[802,782,807,767],[3]),([0,52,1,2,958,4,5],[798,819],[0]),([40,0,49,162,2,4,5],[783],[3]),([219,0,1,92,2,64,4],[809],[0]),([40,0,49,180,3,4,5],[758,808],[3]),([104,0,1,103,3,4,5],[777],[]),([40,132,1,2,199,4,5],[],[]),([217,0,1,2,3,4,5],[],[]),([0,576,1,2,3,4,5],[],[]),([40,606,1,2,3,4,5],[],[]),([0,1,781,2,3,4,5],[],[1])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_37Ok : checkNodesBT rtW rtG rtMask rtB6_37Pools rtAutos rtBucket5 6 rtB6_37 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_37Mem : ∀ ns ∈ rtB6_37, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_37Ok
def rtB6_38Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [30,32,163,324,379,770,777,779,782,783,794,797,800,808,815]
def rtB6_38 : List NodeSpec := [([40,0,1,2,842,199,4],[],[4]),([8,250,1,2,3,347,4],[783],[]),([40,0,376,2,3,210,5],[770,815],[2,0]),([8,0,1,92,3,548,4],[800],[0]),([40,1,791,2,4,5],[379,779,777,794],[5,0]),([40,0,162,376,2,4,5],[],[0]),([219,40,0,1,92,2,4],[],[0]),([0,52,792,2,4,5],[782,30,32],[]),([0,52,1,2,870,4,5],[],[5]),([40,141,52,1,2,4,5],[],[]),([40,0,395,52,2,4,5],[],[0]),([40,0,1,92,180,3,4],[797,808],[5]),([243,0,1,2,3,4,5],[],[]),([142,0,376,1,2,3,5],[],[]),([0,1,2,861,3,4,5],[],[]),([8,40,1,2,347,4,5],[783],[]),([256,0,1,2,3,4,5],[],[]),([181,0,1,2,64,3,5],[324],[]),([40,165,1,791,2,4,5],[783],[]),([231,0,1,2,3,4,5],[163],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_38Ok : checkNodesBT rtW rtG rtMask rtB6_38Pools rtAutos rtBucket5 6 rtB6_38 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_38Mem : ∀ ns ∈ rtB6_38, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_38Ok
def rtB6_39Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [185,290,313,536,710,776,777,778,780,781,797]
def rtB6_39 : List NodeSpec := [([215,0,1,2,3,4,5],[],[]),([97,0,1,96,3,4,5],[],[]),([0,1,768,2,3,4,5],[],[0]),([474,0,1,2,3,992,5],[],[]),([0,1,103,3,983,5],[780,781],[]),([503,0,693,1,3,4,5],[],[]),([0,687,1,242,3,4,5],[],[]),([494,1,2,866,3,4,5],[],[]),([480,527,0,1,2,4,5],[],[]),([0,52,1,2,871,4,5],[185],[]),([238,0,1,3,347,4,5],[777,778],[]),([209,238,0,1,3,4,5],[797],[0]),([219,238,0,1,3,4,5],[],[]),([0,707,163,2,3,4,5],[776,290,780,536,710],[0,3]),([234,0,1,2,211,4,5],[777],[]),([0,707,2,3,4,913,5],[776,536],[0]),([212,0,1,2,211,4,5],[313,777],[0]),([233,0,1,3,4,980,5],[777],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_39Ok : checkNodesBT rtW rtG rtMask rtB6_39Pools rtAutos rtBucket5 6 rtB6_39 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB6_39Mem : ∀ ns ∈ rtB6_39, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket5Ok rtB6_39Ok
def rtNodes6 : List NodeSpec := rtB6_0 ++ rtB6_1 ++ rtB6_2 ++ rtB6_3 ++ rtB6_4 ++ rtB6_5 ++ rtB6_6 ++ rtB6_7 ++ rtB6_8 ++ rtB6_9 ++ rtB6_10 ++ rtB6_11 ++ rtB6_12 ++ rtB6_13 ++ rtB6_14 ++ rtB6_15 ++ rtB6_16 ++ rtB6_17 ++ rtB6_18 ++ rtB6_19 ++ rtB6_20 ++ rtB6_21 ++ rtB6_22 ++ rtB6_23 ++ rtB6_24 ++ rtB6_25 ++ rtB6_26 ++ rtB6_27 ++ rtB6_28 ++ rtB6_29 ++ rtB6_30 ++ rtB6_31 ++ rtB6_32 ++ rtB6_33 ++ rtB6_34 ++ rtB6_35 ++ rtB6_36 ++ rtB6_37 ++ rtB6_38 ++ rtB6_39
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtMem6 : ∀ ns ∈ rtNodes6, Impossible rtG 6 (nodeValsBT rtW ns).toFinset := forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (rtB6_0Mem) rtB6_1Mem) rtB6_2Mem) rtB6_3Mem) rtB6_4Mem) rtB6_5Mem) rtB6_6Mem) rtB6_7Mem) rtB6_8Mem) rtB6_9Mem) rtB6_10Mem) rtB6_11Mem) rtB6_12Mem) rtB6_13Mem) rtB6_14Mem) rtB6_15Mem) rtB6_16Mem) rtB6_17Mem) rtB6_18Mem) rtB6_19Mem) rtB6_20Mem) rtB6_21Mem) rtB6_22Mem) rtB6_23Mem) rtB6_24Mem) rtB6_25Mem) rtB6_26Mem) rtB6_27Mem) rtB6_28Mem) rtB6_29Mem) rtB6_30Mem) rtB6_31Mem) rtB6_32Mem) rtB6_33Mem) rtB6_34Mem) rtB6_35Mem) rtB6_36Mem) rtB6_37Mem) rtB6_38Mem) rtB6_39Mem
def rtBucket6 : BT (List (List Nat)) := buildBucketsBT rtW rtNodes6
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtBucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible rtG 6 xs.toFinset) rtBucket6 := buildBucketsBT_of_mem rtMem6
def rtB7_0Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,1,2,6,9,11,21,22,23,27,30,57,59,60,62,74,78,80,84,122,139,176,178,199,204,206,214,219,224,228,239,249,305,310,324,335,392,509,510,512,525,547,549,563,568,569,682,716,721,742,754,764,776,777,778,779,780,781,786,797,803,807,810,814,818]
def rtB7_0 : List NodeSpec := [([98,38,0,1,2,3,82,4],[1,568,310,549,764],[0,2]),([98,0,1,2,16,3,82,4],[778,818,2,569,781],[0]),([6,23,0,1,57,2,4,5],[754,11,335],[1,0]),([98,0,1,2,3,4,1003],[818,803,814],[0,3]),([295,0,1,2,4,5],[777,807,214,764,721],[]),([345,0,1,2,4,5],[777,807,797,764,721],[]),([0,1,2,858,3,4,5],[742,122,780,786,764,778,563],[]),([0,1,2,174,3,4,72,5],[742,797,780],[4]),([6,0,1,2,3,4,1009,5],[780,810,764],[]),([0,673,1,2,3,4,5],[0,176,78,776,2,80,6,57,781,764,563,778,392,797],[]),([0,673,1,2,672,3,4,5],[176,776],[]),([102,0,1,2,3,4,5],[742,779,776,0,777,525,204,563,512,547,716,814],[]),([558,0,1,2,3,4,724,5],[178,509,781],[5]),([0,1,2,3,4,172,5],[60,219,780,777,324,62,778,563],[4,0,2,3]),([173,0,1,2,3,4,5],[11,228,84,9,62,139,74,21,777,324,780,778,563,781],[0]),([173,0,1,2,174,3,4,5],[59,780],[]),([0,725,1,2,3,4,5],[742,779,776,178,22,199,30,206,563,778,510,797],[]),([0,725,1,2,3,4,724,5],[0,178,776],[]),([94,0,1,2,3,4,5],[742,779,776,239,324,777,23,249,27,224,305,682,803],[]),([40,0,1,2,3,4,1009,5],[780,810,742,547,777],[5])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_0Ok : checkNodesBT rtW rtG rtMask rtB7_0Pools rtAutos rtBucket6 7 rtB7_0 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_0Mem : ∀ ns ∈ rtB7_0, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_0Ok
def rtB7_1Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,1,5,9,11,48,60,62,74,78,84,147,153,157,176,178,219,228,303,324,325,411,462,516,548,564,576,579,603,605,607,627,633,638,642,644,726,735,742,754,764,776,777,778,779,780,781,786,791,797,801,803,810,818]
def rtB7_1 : List NodeSpec := [([8,0,1,2,672,3,4,5],[779,786,776,803,176,781],[]),([0,52,1,2,3,4,1003,5],[779,791,303,776,801,777],[]),([36,0,1,2,3,4,724,5],[742,781,178,776],[4]),([98,0,1,2,174,3,4,5],[778,780,818,603],[]),([0,1,2,174,3,4,996,5],[797,780,803,781],[4]),([131,0,1,2,3,4,1009,5],[780,810,742],[0]),([36,0,1,2,3,4,172,5],[219,60,776,325,564],[4,0,1]),([173,36,0,1,2,3,4,5],[11,228,84,9,781,62],[0,5]),([0,584,1,2,3,4,5],[411,754,779,797,516,781,810,9],[]),([0,588,1,2,3,4,5],[644,754,776,0,777,324,576,60,62,579,726],[]),([131,0,1,2,3,4,45,5],[627,60,74,642,742,764],[0]),([6,171,0,1,2,3,4,5],[48,633,74,644,754,764],[2]),([36,0,1,2,854,3,4,5],[780,1,219,147,776],[4]),([131,171,0,1,2,3,4,5],[627,633,638,644,754,742],[2,0]),([0,1,2,3,995,5],[157,742,786,781,607],[4,3]),([0,1,155,2,3,4,5],[176,78,754,462,779,810,764,781],[3,0]),([238,0,1,3,4,5],[754,797,548,764,735],[]),([0,1,2,859,3,4,5],[153,742,780,786,603,764,781],[]),([288,0,1,27,2,3,4,5],[742,754,325,777,605],[2,5,1,0]),([288,0,1,2,3,4,45,5],[780,754,742,776,5,777,325],[5,4,0])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_1Ok : checkNodesBT rtW rtG rtMask rtB7_1Pools rtAutos rtBucket6 7 rtB7_1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_1Mem : ∀ ns ∈ rtB7_1, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_1Ok
def rtB7_2Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,1,9,11,30,34,60,62,84,147,176,183,206,219,228,267,282,299,308,320,324,325,486,546,563,564,588,633,659,693,742,754,764,776,777,778,779,780,781,786,797,803,810]
def rtB7_2 : List NodeSpec := [([6,0,154,1,2,3,4,5],[742,754],[2,0]),([6,0,1,810,2,3,4,5],[742,754,781,764],[2,5]),([149,0,1,2,3,4,5],[742,779,776,780,754,267,30,299,34,282,308,546,777,693,803],[]),([83,30,0,2,3,4,5],[659,764,742,776,803,778],[]),([83,38,0,1,2,3,4,5],[742,803,776,546],[0]),([83,0,1,2,16,3,4,5],[776,779,803,588],[0]),([6,323,0,1,2,3,4,5],[742,797,776],[0]),([6,361,0,1,2,3,4,5],[742,810,778],[5]),([83,40,0,1,2,3,4,5],[742,803,776,546],[]),([8,361,0,1,2,3,4,5],[776,803,183],[]),([83,0,1,57,2,3,4,5],[754,803,776,546],[]),([83,23,0,1,2,3,4,5],[776,803,777,324,546],[]),([36,0,1,2,3,4,18,5],[219,60,776,325,564],[0,1]),([112,36,0,1,2,3,4,5],[11,228,84,9,781,62],[5]),([36,0,1,2,849,3,4,5],[780,1,219,147,776],[4]),([6,10,0,1,2,3,82,5],[633],[2,0]),([0,1,2,855,3,4,5],[176,786,797,764,781,778,563],[]),([36,0,1,2,834,3,4,5],[742,780,320],[4]),([100,36,0,1,2,3,4,5],[742,777,0,776,206],[0]),([152,0,1,57,2,3,4,5],[754,776,486],[2])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_2Ok : checkNodesBT rtW rtG rtMask rtB7_2Pools rtAutos rtBucket6 7 rtB7_2 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_2Mem : ∀ ns ∈ rtB7_2, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_2Ok
def rtB7_3Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,2,3,11,17,22,59,60,61,62,81,84,126,131,208,210,214,215,218,219,287,304,324,325,418,563,630,631,633,638,644,667,721,726,742,764,776,777,778,779,780,781,786,789,797,803,807,810,814,816]
def rtB7_3 : List NodeSpec := [([36,0,1,2,838,3,4,5],[742,778,208],[0]),([8,30,0,57,2,3,4,5],[418,786,803,776,814],[0]),([98,36,0,1,2,199,3,4],[287,325,816,778,803],[0]),([0,1,2,676,3,4,5],[210,81,131,2,84,3,777,324,59,11,61,778,563],[4]),([36,0,1,2,676,3,4,5],[210,81],[4]),([36,0,1,2,876,3,4,5],[210,81],[]),([295,36,0,1,2,4,5],[777,807,214,797,764,803,721],[4,0,5]),([295,36,0,1,2,3,4,5],[742,807,777,214],[]),([36,0,1,27,3,45,5],[797,807,780,810],[4,0,1,5]),([8,42,0,1,57,2,3,5],[17,789],[]),([411,0,1,2,3,4,45,5],[219],[4,0]),([179,0,1,2,3,4,5],[304,726,644,126,776,667,638,215,777,324,60,62,633],[]),([179,0,1,2,3,82,4,5],[631,633,778],[]),([179,0,1,2,16,3,4,5],[630],[0]),([36,296,1,2,3,4,45,5],[22,780,219,218],[0]),([112,0,1,2,3,82,5],[631,781,779,780],[0,2]),([112,0,1,2,3,82,4,5],[631,778,633,781],[]),([112,0,1,2,16,3,82,5],[630,779,633],[0]),([36,0,325,2,3,4,5],[22,776,780,781,779],[0,4,5]),([36,0,325,2,3,4,45,5],[780,0],[0,4])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_3Ok : checkNodesBT rtW rtG rtMask rtB7_3Pools rtAutos rtBucket6 7 rtB7_3 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_3Mem : ∀ ns ∈ rtB7_3, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_3Ok
def rtB7_4Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,2,3,9,17,40,60,62,81,84,138,143,148,191,192,221,226,228,231,238,240,241,258,263,269,278,290,318,319,324,325,351,563,644,666,726,728,742,754,764,776,777,778,779,780,781,782,786,788,789,791,800,803,807,814,818]
def rtB7_4 : List NodeSpec := [([36,0,1,2,916,3,4,5],[742,777,351,221],[2]),([36,0,1,2,833,3,4,5],[742,818,778,240],[]),([476,0,1,2,3,4,5],[0,228,84,148,2,3,81,777,324,9,60,62,778,563],[4]),([36,476,0,1,2,3,4,5],[84,228],[4]),([36,0,466,1,2,3,4,5],[84,228],[]),([36,0,1,812,2,3,4,5],[742,814,777,238],[]),([6,434,1,57,2,3,5],[786,814,782,791],[2,0,5]),([6,0,376,1,57,2,3,5],[788],[]),([6,8,0,1,57,2,3,5],[17,789],[0]),([0,1,2,683,3,4,5],[241,791,777,324,764,781],[]),([268,36,0,1,2,3,4,5],[742,818,778,269],[]),([36,0,1,2,3,338,4,5],[780,807,742,263,776,803],[4]),([36,0,1,92,2,199,3,4],[800,192,325],[0]),([36,0,1,2,103,3,4,5],[780,807,742,278,191],[4,2]),([36,0,1,811,2,3,4,5],[742,777,258],[2]),([36,0,1,2,3,548,4,5],[780,807,742,290,776,192],[4,0]),([0,587,1,2,3,4,5],[644,754,779,781,726,776,0,777,324,9],[]),([98,0,719,1,2,3,4,5],[138,143,40,776,778,666],[]),([98,0,587,1,2,3,4,5],[778,318,319,563,726],[]),([98,0,717,1,2,3,4,5],[226,231,40,776,778,728],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_4Ok : checkNodesBT rtW rtG rtMask rtB7_4Pools rtAutos rtBucket6 7 rtB7_4 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_4Mem : ∀ ns ∈ rtB7_4, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_4Ok
def rtB7_5Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,1,5,9,11,12,14,48,57,62,92,95,132,137,138,140,151,201,204,206,219,221,226,278,318,324,353,394,409,427,428,440,508,509,512,515,543,558,561,563,596,711,742,754,764,773,776,777,778,779,780,781,782,801,803,807,810,814,818]
def rtB7_5 : List NodeSpec := [([98,0,1,2,3,4,982],[596,778,754,810,773],[]),([472,0,1,2,3,4,5],[0,318,138,776,780,754,324,777,137,12,14,151],[]),([137,0,1,2,3,4,5],[11,509,394,9,776,48,353,140,409,779,778,563,781,807],[0]),([540,0,1,2,3,4,5],[5,558,428,776,754,780,777,427,92,95,440],[]),([40,0,1,2,834,3,4,5],[742,780,561],[5,4]),([8,0,136,1,2,3,4,5],[776,779,803,781,201],[]),([0,471,52,1,2,3,4,5],[776,779,801,777,318],[]),([98,0,136,1,2,3,4,5],[778,779,818,711],[]),([0,571,1,2,3,4,5],[394,777,779,780,781,776,0,1,9,778,563],[0,1]),([100,0,571,1,2,3,4,5],[777,508],[]),([81,0,1,2,3,4,5],[776,219,132,324,777,62,563,778],[0,4,5]),([100,409,0,1,2,3,4,5],[509,742,777,206],[1,0]),([89,0,1,2,3,4,5],[742,779,776,278,221,204,563,778,206],[]),([0,726,1,2,3,4,5],[742,779,776,226,324,777],[]),([100,0,727,1,2,3,4,5],[0,776,206],[4]),([100,0,1,2,916,4,5],[777,814,807],[1,4]),([99,0,1,2,3,4,5],[742,779,776,0,777,561,543,512],[]),([0,693,1,2,3,4,5],[0,57,201,776,781,764,563,778],[]),([100,0,1,2,3,4,1010,5],[515,777],[5,4]),([100,30,0,1,2,3,4,5],[776,782,779,206],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_5Ok : checkNodesBT rtW rtG rtMask rtB7_5Pools rtAutos rtBucket6 7 rtB7_5 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_5Mem : ∀ ns ∈ rtB7_5, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_5Ok
def rtB7_6Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,5,7,9,12,37,38,40,120,138,143,206,226,231,280,282,292,296,318,319,320,321,322,323,324,379,428,486,558,563,577,615,659,662,701,716,723,724,737,742,754,764,770,776,777,778,779,780,781,782,784,791,797,803,806,807,814,818]
def rtB7_6 : List NodeSpec := [([100,250,0,1,2,3,4,5],[742,777,563,778,781,814,716],[1]),([100,241,0,1,2,3,4,5],[777,791,778,779,716],[]),([100,0,165,1,2,3,4,5],[776,806,778,206],[]),([98,0,572,1,2,3,4,5],[778,318,319,563,723],[]),([98,0,726,1,2,3,4,5],[231,226,40,776,778,724],[]),([98,0,1,2,3,4,736],[818,577,778],[2]),([98,0,723,1,2,3,4,5],[143,138,40,776,778,662],[]),([343,0,1,2,4,5],[777,807,797,818],[]),([0,1,2,877,3,4,5],[779,797,818,777,324],[]),([8,0,642,2,3,5],[776,782,12,803,814,818],[]),([0,579,1,2,3,4,5],[138,776,779,781,701,754,780,777,324,9],[]),([152,0,579,1,2,3,4,5],[776,319],[0]),([152,556,0,1,2,3,4,5],[318,742,776],[]),([0,590,1,2,3,4,5],[428,777,779,781,737,776,0,754,780,9,558],[1]),([152,0,1,2,832,3,4,5],[776,321],[]),([152,0,1,333,2,3,4,5],[320,754,776,486],[0]),([147,0,1,2,3,4,5],[742,779,776,780,754,323,292,282,280,486,777],[]),([0,638,1,2,3,4,5],[5,296,7,120,379,777,784,780,754,781,764,615],[0]),([152,0,1,2,906,3,4,5],[322,776],[3]),([152,30,0,2,3,4,5],[659,776,742,38,37,40,770],[4,5])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_6Ok : checkNodesBT rtW rtG rtMask rtB7_6Pools rtAutos rtBucket6 7 rtB7_6 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_6Mem : ∀ ns ∈ rtB7_6, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_6Ok
def rtB7_7Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,20,29,35,40,57,201,208,267,275,280,283,318,319,323,328,341,343,354,357,486,560,563,629,659,701,737,739,742,754,764,776,777,778,779,780,781,782,786,791,803,806,807,818]
def rtB7_7 : List NodeSpec := [([152,38,0,1,2,3,4,5],[742,776,40,486],[0]),([152,0,1,2,16,3,4,5],[776,779,803,781],[5,0]),([6,312,0,1,2,3,4,5],[742,776,20,343,777],[1,0]),([6,329,0,1,2,3,4,5],[742,777,357],[1,5]),([152,40,0,1,2,3,4,5],[742,776,40,486],[0]),([152,34,0,1,2,3,4,5],[776,786,777,486],[]),([152,23,0,1,2,3,4,5],[776,807,777,486],[]),([98,0,579,1,2,3,4,5],[778,318,319,563,701],[]),([98,0,590,1,2,3,4,5],[778,318,319,563,737],[]),([98,0,714,1,2,3,4,5],[275,280,40,776,560,778,739],[5]),([152,98,30,0,2,3,4,5],[0,659,791,806,803,818],[0]),([0,1,780,2,3,4,5],[57,201,776,807,779,764,781,778,563],[0,1,3]),([0,1,2,890,3,4,5],[807,629,776,0,779,764,781],[]),([225,0,1,2,3,4,5],[742,779,776,780,754,0,323,283,29,35,267],[]),([38,0,712,1,2,3,4,5],[742,776,40,560],[1,5,0]),([0,637,1,2,3,4,45,5],[782,780,754,777,328],[4,5]),([6,0,657,1,2,3,4,5],[742,776,341],[2,5,0]),([6,0,1,2,838,3,4,5],[742,778,354],[2,5]),([40,0,712,1,2,3,4,5],[742,776,560],[1,0]),([8,0,1,2,838,3,4,5],[776,803,208,781],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_7Ok : checkNodesBT rtW rtG rtMask rtB7_7Pools rtAutos rtBucket6 7 rtB7_7 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_7Mem : ∀ ns ∈ rtB7_7, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_7Ok
def rtB7_8Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [1,2,20,22,40,138,143,162,218,219,318,319,320,321,324,328,361,383,418,563,568,593,615,619,627,628,630,631,633,638,644,659,663,667,722,726,742,749,754,764,774,776,777,778,779,782,783,786,789,791,801,803,806,807,810,814,816,818]
def rtB7_8 : List NodeSpec := [([0,637,1,2,199,4,5],[324,779,783,162,563,774,615,328],[5,4,0]),([98,0,637,1,2,3,4,5],[777,818,778,615],[0]),([8,23,30,0,2,3,4,5],[776,803,418,786,814],[0,1]),([98,23,0,52,1,2,4,5],[807,777,801,40,810],[3,0]),([8,98,30,0,2,3,4,5],[40,659,791,803,782,776],[]),([98,23,0,1,2,199,4],[807,818,786,593,791,361,816],[0,4]),([123,0,1,2,3,4,5],[638,318,138,722,776,644,320,663,777,324,778,627],[]),([98,113,0,2,3,4,5],[776,782,791,754,810,383],[2,3,0]),([98,113,0,1,2,3,4,5],[776,782,778,563,619],[0]),([98,455,0,1,2,3,4],[742,764,754,568,778,791],[]),([98,38,1,16,3,4,5],[742,791,782,779,786],[0,2,3]),([8,23,42,0,1,2,3,5],[20,789],[]),([98,38,0,165,1,2,3,4],[749,1,806,778,810],[0,2]),([176,0,1,2,3,4,5],[143,726,644,319,776,667,638,321,777,324,778,631,633],[]),([176,0,1,2,16,3,4,5],[630,633,778],[0]),([0,643,1,2,3,4,45,5],[219,218],[4,0]),([8,30,0,2,3,4,45,5],[764,803,22,776,782],[0]),([98,0,686,1,2,3,4,5],[776,818,778,2,628],[0]),([98,0,165,1,2,16,3,4],[2,778,818,806],[0,2]),([98,0,1,2,17,16,3,5],[779,633,630],[0,3])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_8Ok : checkNodesBT rtW rtG rtMask rtB7_8Pools rtAutos rtBucket6 7 rtB7_8 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_8Mem : ∀ ns ∈ rtB7_8, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_8Ok
def rtB7_9Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [5,11,20,22,23,24,40,143,217,226,259,319,320,324,334,563,569,571,578,580,627,630,631,633,639,640,642,644,668,676,723,742,754,764,776,777,778,779,780,781,782,786,788,789,791,794,797,801,803,806,807,810,814,816,818,819]
def rtB7_9 : List NodeSpec := [([112,98,0,1,2,3,5],[563,633,779,781,780],[0,2,5,3]),([112,98,0,1,2,16,3,5],[569,630,779,633],[0,3]),([91,30,0,2,3,4,5],[742,776,24,23,22],[4,5]),([91,30,0,2,3,4,45,5],[803,797,776],[4,0]),([139,0,1,2,3,4,5],[143,723,631,319,776,627,320,668,777,324,778,644,642],[]),([98,0,612,1,2,3,4,5],[777,807,778,563,640],[0]),([98,0,629,1,2,3,4],[779,754,764,778,571,810],[1]),([98,483,0,1,2,3,4,5],[776,797,778,563,639],[]),([6,23,434,1,2,3,5],[742,786,814,782,791],[1,0,5]),([6,23,0,52,1,2,4,5],[807,777,801,11],[3,0]),([6,23,0,376,1,2,3,5],[788],[0]),([6,8,23,0,1,2,3,5],[20,789],[0]),([6,12,23,0,1,2,4,5],[324,334,807,777,764,814],[]),([6,23,0,1,2,199,4,5],[807,777,816,786,578],[5,0]),([110,0,1,2,3,4,5],[742,779,226,320,777,324,778,259],[]),([98,397,0,1,2,3,4,5],[777,807,778,563,676],[0]),([98,0,1,157,2,3,4,5],[782,779,778,818,810,781],[5,0]),([98,403,0,1,2,3,4],[217,764,754,776,580,810,778],[]),([98,40,0,52,1,2,4,5],[819,5,40,794],[0]),([98,40,0,165,1,2,3,4],[5,806,778,814],[2,0])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_9Ok : checkNodesBT rtW rtG rtMask rtB7_9Pools rtAutos rtBucket6 7 rtB7_9 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_9Mem : ∀ ns ∈ rtB7_9, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_9Ok
def rtB7_10Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [22,40,43,137,138,143,146,165,169,214,225,226,231,234,250,253,254,324,344,345,346,350,352,396,404,431,563,576,579,588,654,659,662,666,679,724,726,728,742,749,754,764,767,776,777,778,779,780,781,782,786,791,797,801,803,805,806,807,814,816,818]
def rtB7_10 : List NodeSpec := [([8,30,0,92,2,3,4,5],[659,791,803,776,818],[4,0]),([98,40,0,1,2,199,4],[818,791,807,324,816],[2,4,0]),([98,0,132,1,2,3,4,5],[778,779,818,40,679],[1]),([148,23,0,1,2,4,5],[214,777,344,754,345,346,767,814],[1,3,0]),([148,8,23,0,1,2,4,5],[324,214,814,797,801,803],[5]),([98,479,0,1,2,3,4,5],[776,818,778,654],[]),([8,23,34,0,1,2,4,5],[777,786,43,782,797],[0,5]),([8,12,23,0,1,2,4,5],[346,803,814],[]),([8,23,0,1,2,199,4,5],[805,777,816,253,588,797],[5]),([8,30,0,2,3,4,72,5],[742,764,782],[]),([98,0,722,1,2,3,4,5],[143,137,138,169,776,778,563,662],[0]),([98,0,165,1,2,3,4,72],[782,803,778,806],[2,0]),([112,23,0,1,2,3,4,5],[404,350,352,431,777,780,396],[2]),([8,30,0,2,16,3,4,5],[742,776,803,782],[0]),([98,0,325,1,2,3,4,5],[231,225,226,254,776,778,563,724],[0]),([98,0,165,1,2,3,4,45],[22,797,764,778,806,803],[0]),([98,0,718,1,2,3,4,5],[138,146,143,165,776,778,563,666],[0]),([98,0,466,1,2,3,4,5],[781,579,576,778,726],[5]),([98,0,716,1,2,3,4,5],[226,234,231,250,776,778,563,728],[0]),([6,98,0,165,1,2,3,4],[143,146,806,778,749,803,818],[0])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_10Ok : checkNodesBT rtW rtG rtMask rtB7_10Pools rtAutos rtBucket6 7 rtB7_10 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_10Mem : ∀ ns ∈ rtB7_10, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_10Ok
def rtB7_11Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [31,40,43,128,214,418,433,436,564,569,572,575,579,619,659,721,742,750,751,752,764,776,777,778,782,786,791,797,803,804,810,814,816,818]
def rtB7_11 : List NodeSpec := [([6,98,140,0,1,2,3,4],[810,778,764,818],[3]),([6,98,0,1,2,199,3,4],[433,436,816,778,751,814],[2]),([98,552,0,1,2,3],[579,764,778,791,803,818,814],[]),([98,0,141,1,2,3,4],[810,818,569],[0,4]),([98,527,0,1,2,3,4],[814,752,572,791,575],[2,0,1]),([98,463,0,1,2,3,4],[803,750,564,778,791],[0,4]),([8,30,0,2,3,67,4,5],[418,742,776,803,782],[0,2]),([8,98,140,0,1,2,3,4],[803,804,797,818],[]),([8,30,0,2,3,4,5,188],[659,742,776,803,782],[0,3]),([8,98,241,0,1,2,3,4],[791,778,128,782,764,818],[5]),([8,30,0,2,3,69,4,5],[418,786,776,803,782,814],[2,0]),([71,90,30,0,2,3,4,5],[797,776,619,791,810],[0]),([8,30,0,2,3,4,5,190],[659,791,776,803,818,782],[0]),([44,12,23,0,1,2,4,5],[814,777,721,810,818],[2,0]),([8,30,0,2,3,4,79,5],[418,786,803,31,776,782],[]),([8,30,0,2,199,3,4,5],[418,786,776,803,814],[5,0]),([8,30,0,2,3,4,5,192],[418,786,776,803,814],[0]),([51,12,23,0,1,2,4,5],[814,777,214,797,803],[0]),([51,23,34,0,1,2,4,5],[786,777,43,782,797],[4,0,5]),([8,30,0,2,3,4,5,194],[659,791,803,40,776,782],[0,3])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_11Ok : checkNodesBT rtW rtG rtMask rtB7_11Pools rtAutos rtBucket6 7 rtB7_11 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_11Mem : ∀ ns ∈ rtB7_11, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_11Ok
def rtB7_12Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [6,9,15,18,30,39,40,84,228,287,346,361,505,516,563,582,583,584,585,598,685,717,720,721,726,742,754,758,764,777,778,779,781,782,783,786,791,797,800,801,803,805,806,807,810,814,815,816,818]
def rtB7_12 : List NodeSpec := [([98,0,1,53,2,3,4,5],[778,779,818,40,685],[0]),([98,0,162,1,2,3,4],[778,783,287,800,583,584,585,764,815,805],[0,2,1,4]),([98,0,162,52,1,2,3,4],[287,801,563,816,806,803],[0]),([8,98,0,1,2,199,3,4],[803,361,805,346,814],[]),([98,0,1,166,2,3,4],[782,778,806,818],[2,0,1]),([98,0,165,1,2,3,67,4],[6,778,818,806,814],[0]),([44,23,0,52,1,2,4,5],[801,777,15,810],[1,0]),([98,0,1,2,180,3,4],[758,806,818,810,582],[2,5]),([98,219,0,1,2,3,4],[803,783,800,816,583,805],[0,2]),([98,259,0,1,2,3],[598,764,778,818,803,814],[0,1,4]),([98,0,165,1,2,3,69,4],[18,778,818,806,814],[0,4,2]),([71,23,0,52,1,2,4,5],[801,777,39,810],[0]),([98,0,165,1,2,3,4,79],[30,764,778,806,803],[0]),([38,1,16,3,4,5],[742,782,786,779,791],[3,0]),([6,434,1,2,3,5],[742,764,782,786,791],[2]),([0,466,1,2,3,4,5],[84,754,779,781,726,228,516,9],[]),([0,1,2,623,4,28],[797,505,764,720],[0]),([295,0,1,2,4,28],[807,797,764,721],[]),([0,1,2,876,3,4,28],[797,764,717,807],[]),([38,1,16,944,4,5],[742,782,786,791],[3,0])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_12Ok : checkNodesBT rtW rtG rtMask rtB7_12Pools rtAutos rtBucket6 7 rtB7_12 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_12Mem : ∀ ns ∈ rtB7_12, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_12Ok
def rtB7_13Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,10,12,18,24,30,46,48,74,131,177,205,207,214,218,279,290,292,324,350,383,501,504,506,518,562,563,594,619,623,715,721,742,748,754,764,776,777,778,779,782,786,797,803,807,808,810,814,818]
def rtB7_13 : List NodeSpec := [([298,295,0,1,2,4,5],[777,807,214,814,721],[0]),([115,113,0,2,3,4,5],[776,782,797,383,619],[3]),([314,295,0,1,2,4,5],[214,777,797,803,721,807],[0,4]),([341,295,0,1,2,4,5],[721,777,214,807,814],[0]),([295,0,1,2,16,4,5],[777,350,754,797,764,810],[1,0]),([6,356,0,1,2,3,4],[778,594,764,803,754,814],[1,0]),([295,0,1,2,4,72,5],[777,350,764,803,754,818],[0,1]),([6,295,0,1,2,4,5],[777,350,764,803,754,818],[0]),([295,250,0,1,2,4,5],[777,807,721,214,810,764,818],[0,4,5]),([8,449,0,1,2,4,5],[777,786,782,754,797,623],[0,5]),([295,0,165,1,2,4,5],[777,807,214,808,721,797,764,803],[0,2,5,4]),([295,0,1,2,4,45,5],[807,797,764,810],[0,4]),([295,0,1,2,876,4,5],[807,797,764,810],[]),([306,295,0,1,2,4,5],[777,350,754,797,764,810,807],[]),([295,356,0,1,2,4],[807,810,797,764],[]),([295,0,1,27,45,5],[807,797,810],[0,4]),([115,0,1,2,3,4,5],[74,12,10,218,776,24,131,324,777,48,563,778,46,748],[]),([314,0,1,2,3,4,5],[742,779,776,18,279,177,30,205,563,778,214,777,501],[]),([341,0,1,2,3,4,5],[742,779,776,0,518,290,207,562,777,292,715,504,506,778,721],[]),([295,40,0,1,2,4,5],[777,754,807,214,814,721],[5])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_13Ok : checkNodesBT rtW rtG rtMask rtB7_13Pools rtAutos rtBucket6 7 rtB7_13 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_13Mem : ∀ ns ∈ rtB7_13, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_13Ok
def rtB7_14Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,2,4,10,18,43,46,61,74,81,84,122,135,205,210,214,218,324,350,353,383,408,499,563,619,717,721,742,743,745,751,754,764,776,777,778,779,781,782,786,791,797,801,803,806,807,810,814]
def rtB7_14 : List NodeSpec := [([8,113,0,2,3,4,5],[776,742,782,797,383,619],[3]),([295,250,0,1,2,3,4,5],[742,807,777,778,563,721],[0]),([8,449,0,1,2,3,4,5],[776,786,777,43],[]),([295,0,52,1,2,4,5],[745,214,754,777,18,205,797,803,721],[0,3,4]),([295,0,165,1,2,3,4,5],[776,806,777,350,214],[]),([295,0,1,2,199,4,5],[751,324,721,754,353,350,777,214,807,814],[0]),([419,0,2,3,4,5],[742,754,776,782,764,786],[]),([6,0,1,2,876,3,4,5],[764,135],[]),([40,0,1,2,876,3,4,5],[408,499,777],[]),([0,677,1,2,3,4,5],[0,210,81,776,2,84,324,777,10,61,563,778],[]),([0,677,1,2,876,3,4,5],[210,776],[]),([0,52,1,2,876,3,4,5],[779,210,776,801,777],[3]),([0,1,2,876,3,4,45,5],[754,764,779,74],[0]),([0,681,1,2,3,4,5],[218,2,74,4,743,776,122,324,777,61,563,778],[]),([0,681,1,2,680,3,4,5],[0,122,776],[]),([0,52,1,2,3,4,999,5],[776,781,801,46,777],[]),([306,0,1,2,876,3,4,5],[754],[0]),([38,1,16,3,4,999,5],[742,782,779,786,791],[3,0]),([0,620,1,2,4,5],[777,779,408,797,764,810],[]),([0,1,2,876,3,4,5],[210,754,764,499,717],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_14Ok : checkNodesBT rtW rtG rtMask rtB7_14Pools rtAutos rtBucket6 7 rtB7_14 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_14Mem : ∀ ns ∈ rtB7_14, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_14Ok
def rtB7_15Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [51,60,81,210,211,214,324,501,625,742,754,764,776,777,778,779,780,782,786,791,797,802,807,810]
def rtB7_15 : List NodeSpec := [([306,0,1,2,3,4,45,5],[754,764,742,60],[4]),([306,0,1,27,3,45,5],[754,797,807,780,810],[0,4]),([401,0,1,2,4,5],[777,807,214,764,810],[]),([0,1,2,3,998,5],[742,754,782,786,625],[]),([0,1,770,2,3,4,5],[210,81,754,807,764,810],[]),([373,1,2,3,4,5],[211,742,754,764,786],[]),([321,40,0,1,2,3,4,5],[742,797,776,777,324,501],[]),([8,455,0,1,2,3,4,5],[776,791,778,51],[]),([321,0,1,2,199,3,4,5],[776,797,501],[]),([46,0,1,3,5],[797,807,810],[0,4,1,5]),([46,0,1,27,3,5],[797,807,810],[0,4,1]),([46,0,1,3,45,5],[797,807,810,780],[0,4,1,5]),([46,0,1,27,3,45,5],[797,807,810],[0,4,1]),([38,686,1,16,3,4,5],[742,782,779,786,791],[3,0,5]),([100,0,1,27,3,45,5],[780,797,807,810],[4,5,0]),([38,52,1,16,3,4,5],[742,802,782,786,779,791],[3,0,2]),([38,376,1,16,3,4,5],[742,782,779,786,791],[3,0,2]),([8,38,1,16,3,4,5],[742,782,779,786,791],[0,2,5]),([38,165,1,16,3,4,5],[742,782,791,779,786],[3,0,2,4]),([38,1,17,16,3,4,5],[742,782,786,779,791],[2,3,0,5])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_15Ok : checkNodesBT rtW rtG rtMask rtB7_15Pools rtAutos rtBucket6 7 rtB7_15 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_15Mem : ∀ ns ∈ rtB7_15, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_15Ok
def rtB7_16Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,1,45,48,59,60,62,220,324,329,393,394,396,404,563,568,638,742,743,754,764,776,777,778,779,780,781,782,786,791,797,803,807,810,814,818]
def rtB7_16 : List NodeSpec := [([38,1,16,3,4,18,5],[779,782,786,791],[2,3,0,5]),([112,38,1,16,3,4,5],[742,782,786,779,791],[0,2,3]),([86,0,1,27,3,45,5],[780,797,807,810],[4,5,0,1]),([38,1,84,16,3,4,5],[791,782,786,779],[3,0,1,2,4]),([91,0,1,27,3,45,5],[780,797,807,810],[4,5,0]),([46,0,1,2,3,5],[797,764,807,810],[0,4,1]),([46,0,1,2,3,45,5],[754,764,780,797,807,810],[0,4]),([38,1,16,3,4,72,5],[742,779,782,786,791],[3]),([6,0,1,27,3,45,5],[764,781,797,803,807,814,810,818],[0]),([38,0,1,17,16,3,4,5],[742,754,779,791],[3,0]),([112,38,0,1,16,3,4,5],[742,754,779],[0]),([46,0,1,2,3,4,5],[742,779,776,0,754,764,777,324,778,563,797,807,810],[1,0]),([46,0,1,2,3,4,45,5],[220,754,764],[]),([38,0,1,16,3,4,45,5],[742,779],[3,1,0]),([6,0,1,27,2,3,45,5],[754,780],[0]),([38,0,1,2,17,3,4,5],[59,45,48,764,393,754,742,568],[3,0,5,2]),([38,0,1,2,3,4,18,5],[60,394,779,1,329,568],[3,5,0,2]),([112,38,0,1,2,3,4,5],[48,781,45,754,742,62,396],[0,2,5,3]),([86,0,1,27,2,3,4,5],[404,638,780],[4,0,1]),([38,1,157,3,4,5],[743,754,782,807,810,779],[3,0])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_16Ok : checkNodesBT rtW rtG rtMask rtB7_16Pools rtAutos rtBucket6 7 rtB7_16 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_16Mem : ∀ ns ∈ rtB7_16, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_16Ok
def rtB7_17Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [1,2,3,4,21,25,28,29,30,31,33,45,54,60,62,71,73,74,84,121,135,211,218,228,235,324,329,339,344,345,346,347,348,408,425,499,522,563,574,583,584,633,665,742,743,748,754,764,766,776,777,778,779,780,781,782,783,789,796,800,801,803,805,807,808,818]
def rtB7_17 : List NodeSpec := [([8,241,42,1,2,3,5],[782,766,796],[0]),([8,42,0,1,92,2,3,5],[25,748,796],[0]),([8,140,42,0,1,2,3,5],[28,796],[]),([8,42,0,1,2,199,3,5],[33,783,789],[]),([309,0,1,2,3,4,5],[211,228,84,45,776,2,3,777,324,71,60,62,73,778,563,754,807],[]),([309,0,1,2,16,3,4,5],[54,21,754,780],[]),([6,0,1,27,2,3,72,5],[764,425,665],[0]),([112,42,0,1,2,3,4,5],[228,121,62,779,633,781],[2]),([0,583,1,2,3,4,5],[218,228,74,84,764,818,776,777,324],[]),([6,0,1,822,2,3,4,5],[764,135,781],[]),([38,0,510,1,2,3,4,5],[780,235,522,779],[3,5]),([38,0,380,1,2,3,4,5],[742,764,29,776,344,777],[1,0]),([38,0,1,2,3,4,386,5],[30,345,742,781,329,754,1],[3,5,0,4,1,2]),([148,38,0,1,2,3,4,5],[742,776,31,346,777],[0]),([209,0,1,27,2,3,4,5],[21,742,754,339,574],[4,0,1]),([38,0,162,1,2,3,4,5],[742,776,33,347,777,778,583,783,808],[0]),([219,0,1,27,2,3,4,5],[754,776,348,584,800,805],[4,0,1]),([38,0,52,376,2,3,4,5],[801,776,782,329],[2,5,0]),([0,1,773,2,3,4,5],[218,2,74,4,743,803,782,777,324,778,563],[5,1,2,3]),([40,0,1,2,869,3,4,5],[408,499,777],[4])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_17Ok : checkNodesBT rtW rtG rtMask rtB7_17Pools rtAutos rtBucket6 7 rtB7_17 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_17Mem : ∀ ns ∈ rtB7_17, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_17Ok
def rtB7_18Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [1,5,31,33,38,48,60,74,131,132,269,291,329,335,344,346,348,361,387,394,409,425,457,477,495,509,564,568,572,576,592,742,754,764,770,776,777,778,779,780,781,782,783,786,791,803,806,815,818]
def rtB7_18 : List NodeSpec := [([8,38,0,376,2,3,4,5],[803,776,1,477],[0]),([226,38,0,1,2,3,4,5],[742,803,776,346],[0]),([268,38,0,1,2,3,4,5],[742,818,778,269,361],[0]),([38,0,376,165,2,3,4,5],[770,806,776,815,782,568],[3,5,0]),([38,0,713,1,2,3,4,5],[742,776,31,344],[1,5,0]),([463,0,1,27,2,3,4,5],[754,776,457,564],[0,1]),([219,38,0,1,2,3,4,5],[742,776,33,348,783],[0,1]),([38,0,1,2,3,4,210,5],[38,495,781,803,742,568,754,329],[3,5,0,2]),([233,42,0,1,2,3,4,5],[742,754,576,291,592],[1,0]),([6,434,1,2,3,72,5],[742,764,782,779,786,791],[2,0]),([6,0,1,821,2,3,72,5],[131,425,779],[1,0]),([6,351,0,1,2,3,72,5],[132,779],[1,0]),([0,466,1,2,3,4,45,5],[781,779,764,754],[0]),([496,0,1,2,3,4,45,5],[780,1,754,742,764],[4]),([6,25,0,1,2,3,72,5],[764],[]),([6,0,1,821,2,3,4,5],[48,764,74,754,335,742,781],[2,0]),([6,351,0,1,2,3,4,5],[74,764,48,780,742,781],[3,0]),([0,1,2,177,3,4,45,5],[791,779,754],[]),([213,0,1,2,3,4,45,5],[387,60,74,409,742,764],[4]),([40,0,1,2,3,4,18,5],[509,394,5,777,572],[0])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_18Ok : checkNodesBT rtW rtG rtMask rtB7_18Pools rtAutos rtBucket6 7 rtB7_18 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_18Mem : ∀ ns ∈ rtB7_18, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_18Ok
def rtB7_19Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [10,12,21,24,29,32,39,53,60,61,62,72,74,81,90,91,93,122,132,133,135,157,210,219,228,334,394,395,396,408,411,516,631,632,641,726,742,754,764,776,777,778,779,780,781,782,786,791,797,803,810,818]
def rtB7_19 : List NodeSpec := [([112,40,0,1,2,3,4,5],[93,516,411,90,781,396],[2]),([8,0,722,2,3,4,5],[803,10,776,781],[]),([8,351,0,1,2,3,4,5],[74,21,72,24,781,132],[]),([8,0,1,2,220,3,4,5],[93,32,91,29,777,334,133],[]),([8,0,1,2,3,4,736,5],[791,39,157,778,818],[3]),([71,0,1,2,3,72,45,5],[791,810],[]),([0,686,1,2,3,4,72,5],[779,782,210,61,776,797],[1]),([296,1,2,16,3,4,5],[742,53,780,782,786,781,791],[5]),([112,0,1,2,3,72,5],[135,779,742,781,780],[0,2]),([0,686,1,2,3,4,45,5],[782,60,61,776,797],[4]),([0,1,2,3,4,18,5],[219,779,60,132,394,62,631],[0,2,3]),([0,325,1,2,16,3,4,5],[797,122,60,61,74,776,803],[0]),([0,583,1,2,3,4,45,5],[781,12,764],[]),([6,434,1,2,16,3,5],[742,779,782,786,791],[2]),([6,434,0,1,2,3,45,5],[779,742],[2,5]),([0,591,1,2,16,3,4,5],[791,726,632,631,641,764,778],[0]),([0,1,2,3,978,45,5],[742,780,754,781],[4]),([496,1,2,16,3,4,5],[742,53,780,791,786,764],[2]),([541,0,1,2,16,3,4,5],[516,395,394,408,786,777,764],[0]),([473,0,1,2,16,3,4,5],[228,61,60,81,782,764],[0])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_19Ok : checkNodesBT rtW rtG rtMask rtB7_19Pools rtAutos rtBucket6 7 rtB7_19 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_19Mem : ∀ ns ∈ rtB7_19, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_19Ok
def rtB7_20Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,5,7,9,11,12,19,21,22,29,32,39,48,55,57,60,61,62,74,82,84,88,126,139,143,176,178,180,184,219,221,224,228,243,297,324,351,387,392,394,402,404,409,512,518,525,547,563,576,595,631,633,638,644,716,726,742,747,754,764,776,777,778,779,780,781,782,797,803,810,814,818]
def rtB7_20 : List NodeSpec := [([6,439,1,2,3,4,5],[781,780,742,779],[4,5,0]),([6,439,0,1,2,3,4,5],[742,779],[2]),([6,0,376,1,2,3,45,5],[797,747],[0]),([6,0,325,1,2,3,4,5],[48,60,74,82,776,22,803,781],[]),([6,0,1,2,916,3,4,5],[387,394,404,409,777,351,814],[]),([6,0,1,2,3,4,87,5],[810,631,638,778,818],[5]),([0,1,157,2,3,4,45,5],[754,782,779,764,781],[]),([237,0,1,2,3,4,72,5],[387,60,84,402,764,754],[1]),([112,250,0,1,2,3,4,5],[143,726,644,126,576,781,633],[2,5]),([8,439,0,1,2,3,4,5],[84,9,82,12,781,776,219],[0]),([8,0,325,2,3,4,5],[776,803,781],[0]),([8,0,1,2,916,3,4,5],[180,32,178,29,777,351,221],[]),([8,0,1,2,3,4,87,5],[810,39,243,778,224,781],[5]),([0,669,1,2,3,4,5],[5,176,776,7,55,88,19,57,781,764,563,778,392,777],[]),([105,0,1,2,3,4,5],[742,779,776,0,184,525,547,297,777,518,512,716],[0]),([105,0,1,2,3,4,87,5],[324,778,512],[]),([0,1,2,899,3,4,5],[60,219,780,777,324,62,778,563],[4,2,0,3]),([0,686,1,2,3,4,911,5],[776,61,392],[0]),([144,0,1,2,3,4,5],[11,228,84,9,776,139,21,324,777,60,563,778,62],[]),([88,0,1,2,3,4,87,5],[631,778,595],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_20Ok : checkNodesBT rtW rtG rtMask rtB7_20Pools rtAutos rtBucket6 7 rtB7_20 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_20Mem : ∀ ns ∈ rtB7_20, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_20Ok
def rtB7_21Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,2,4,13,15,22,25,27,37,55,58,59,60,63,65,66,74,85,153,224,227,231,239,241,324,330,351,392,509,512,515,563,569,595,628,682,742,754,764,767,770,776,777,778,779,780,781,782,797,803,807,810,816]
def rtB7_21 : List NodeSpec := [([0,682,1,2,3,4,5],[13,241,15,85,63,776,153,27,324,777,781,764,65],[]),([95,0,1,2,3,4,5],[742,779,776,239,25,324,777,231,37,224,682],[0]),([95,0,1,2,3,4,87,5],[0,778,224],[]),([0,686,52,2,3,4,5],[2,4,779,776,782,324,767,780,392],[4,0,3,1,5]),([40,0,1,2,916,4,5],[351,777,780,781,807,779],[5,3,2,0,1]),([0,686,165,2,3,4,5],[2,4,779,782,563,628,770,776,780,797],[2,4,0]),([40,0,1,2,3,4,87,5],[810,742,778,512,777],[5,3,0]),([8,0,1,2,729,3,4,5],[776,803,330,777,55],[]),([0,686,1,2,199,3,4,5],[776,816,777,2,392],[]),([0,669,1,2,16,3,4,5],[754,742,58],[0]),([105,0,1,2,3,4,45,5],[515,512,777],[0]),([524,0,1,2,3,4,45,5],[22,764,754,509],[5,4]),([0,1,2,16,3,4,911,5],[779,781,2,330],[0,3,2]),([144,0,1,2,16,3,4,5],[59],[0]),([88,0,1,2,3,4,45,5],[563,60,74,595,742],[0]),([0,682,1,2,16,3,4,5],[66],[0]),([95,0,1,2,3,4,45,5],[227,224,776],[0]),([0,686,52,2,16,3,4,5],[779,0,330,780,782,392],[0]),([40,0,1,2,916,4,45,5],[780,324,807],[0,4]),([0,686,165,2,16,3,4,5],[569,0,779,782,628],[0])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_21Ok : checkNodesBT rtW rtG rtMask rtB7_21Pools rtAutos rtBucket6 7 rtB7_21 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_21Mem : ∀ ns ∈ rtB7_21, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_21Ok
def rtB7_22Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [2,22,55,56,57,58,59,61,62,63,66,189,206,218,219,221,222,225,226,330,337,351,392,394,508,509,512,515,569,572,595,628,722,724,742,754,764,776,777,778,779,780,781,798,803]
def rtB7_22 : List NodeSpec := [([0,686,1,2,729,3,4,5],[55,58,330,777,776],[0]),([100,0,1,2,3,4,87,5],[515,778,595],[5,0]),([296,0,1,2,916,3,4,5],[221,508,509,777,742],[4,0]),([0,686,1,2,3,4,18,5],[61,776,392,628],[4,1,0]),([112,0,686,1,2,3,4,5],[62,59,776,781],[5,0]),([86,0,1,2,916,3,4,5],[394,777,351],[4,0]),([0,686,1,2,84,3,4,5],[63,66,569,778,776],[0]),([91,0,1,2,916,3,4,5],[222,777,351,798],[]),([0,571,1,2,3,4,45,5],[779,780,218],[4]),([559,0,1,2,3,4,45,5],[22,218,595,219,780,722],[5,4,0]),([0,726,1,2,3,4,45,5],[22,226,225,776,724],[4,5]),([0,693,1,2,16,3,4,5],[2,57,56,776,392],[0,2]),([100,296,0,1,2,3,4,5],[509,742,780,206],[0]),([100,439,0,1,2,3,4,5],[508,780],[]),([100,0,325,1,2,3,4,5],[189,776,22],[]),([0,1,2,3,72,210,5],[803,742,781,776,778],[2,4,1,0]),([233,0,1,3,4,45,5],[754,764,777,778],[5]),([262,0,1,2,3,4,45,5],[754,764,512],[0]),([525,0,1,2,3,4,45,5],[780,754,781,764,742,777,337,778,572],[4]),([0,1,2,16,3,4,386,5],[330,779,781,2],[0,3,5])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_22Ok : checkNodesBT rtW rtG rtMask rtB7_22Pools rtAutos rtBucket6 7 rtB7_22 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_22Mem : ∀ ns ∈ rtB7_22, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_22Ok
def rtB7_23Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [2,5,22,33,60,62,63,90,132,157,177,219,262,324,339,347,348,361,393,394,396,404,411,431,474,509,516,563,569,572,574,583,584,595,735,742,751,754,764,776,777,778,779,780,781,797,801,803,807,814,816,818]
def rtB7_23 : List NodeSpec := [([148,0,1,2,16,3,4,5],[779,742,780,754,776,803,781],[3,0]),([209,0,1,2,3,4,45,5],[22,742,780,339,574],[4,0,1]),([0,162,1,2,16,3,4,5],[779,742,780,754,776,33,777,347,778,583],[0]),([219,0,1,2,3,4,45,5],[776,780,348,584],[4,0,1]),([40,0,1,2,199,4,45,5],[595,751,777,816],[5,0,4]),([0,52,1,2,3,4,18,5],[776,779,801,60,777,583],[0]),([112,0,52,1,2,3,4,5],[776,801,777,781,62],[0,2]),([0,52,1,2,84,3,4,5],[776,801,778,569,63],[]),([91,0,1,2,199,3,4,5],[776,816,777,778,474],[]),([268,0,1,2,16,3,4,5],[778,779,818,361],[0]),([0,1,2,3,1005,45,5],[781,742,157,754,818,778],[0,5,1,4,2]),([40,0,1,280,3,4,45,5],[754,742,814,777],[4,0]),([237,0,1,16,3,4,5],[742,754,797,777,764,735],[3]),([237,0,1,16,64,3,4,5],[780,764,777,807],[]),([8,0,376,2,16,3,4,5],[2,776,803,781],[0]),([0,1,2,903,3,4,5],[219,779,60,132,777,324,62,778,563],[0,2,3]),([40,0,1,2,3,4,734,5],[509,394,5,777,572],[0]),([254,0,1,2,3,4,5],[262,516,411,90,776,431,404,177,396,60,778,563],[0]),([254,0,1,2,64,3,4,5],[394,777,396],[]),([254,0,1,2,16,3,4,5],[754,742,393],[0])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_23Ok : checkNodesBT rtW rtG rtMask rtB7_23Pools rtAutos rtBucket6 7 rtB7_23 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_23Mem : ∀ ns ∈ rtB7_23, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_23Ok
def rtB7_24Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,2,9,11,22,59,60,62,63,324,346,348,351,356,397,474,508,509,510,569,577,584,592,595,723,742,745,754,776,777,778,779,780,781,782,786,801,803]
def rtB7_24 : List NodeSpec := [([226,0,1,2,16,3,4,5],[776,779,803,346],[0]),([40,296,1,2,3,4,45,5],[351,780,509,508],[4,0]),([112,0,376,1,2,3,5],[11,9,60,781,779,780,62],[0,2]),([112,0,376,1,2,3,4,5],[60,776,62,781],[]),([112,0,376,1,2,16,3,5],[2,59,779,62],[0]),([40,0,52,1,2,4,45,5],[22,745,777,801],[0,5,4]),([40,0,325,1,2,3,4,5],[742,776,22,510,777],[0]),([91,40,0,1,2,3,4,5],[742,776,324,777,22,474],[0]),([560,0,1,2,3,4,45,5],[723],[4]),([527,0,1,2,3,4,45,5],[777,780,786],[5,4]),([463,0,1,2,3,4,45,5],[776,780,782],[5,4,0]),([8,0,1,2,17,16,3,5],[779,62],[0]),([8,112,0,1,2,3,5],[0,62,779,781,780,9],[2,0]),([8,112,0,1,2,16,3,5],[2,779,59],[0]),([8,0,1,2,84,3,4,5],[776,803,569,778,63],[]),([91,34,0,1,2,3,4,5],[776,786,777,779,474],[]),([0,1,53,2,3,4,45,5],[22,779,780,595],[0,3,4]),([233,0,1,2,3,4,72,5],[577,754,779,356,592],[3,0,1]),([246,0,1,2,16,3,4,5],[397],[0]),([219,0,1,2,16,3,4,5],[776,779,348,584],[2,0])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_24Ok : checkNodesBT rtW rtG rtMask rtB7_24Pools rtAutos rtBucket6 7 rtB7_24 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_24Mem : ∀ ns ∈ rtB7_24, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_24Ok
def rtB7_25Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,2,9,11,21,22,59,60,62,74,84,139,218,219,228,324,351,396,508,510,563,569,630,633,722,742,764,776,777,778,779,780,781,803,806,814,818]
def rtB7_25 : List NodeSpec := [([112,0,165,1,2,3,4,5],[776,806,778,781,62],[0]),([0,52,325,2,3,4,5],[776,510,780,781,0,803],[3,2,0,5,1]),([0,52,325,2,3,4,45,5],[351,780,0,510],[4]),([279,0,1,2,3,4],[778,818,803,814],[0,1,4]),([296,0,1,2,3,4,45,5],[22,219,780],[4]),([296,0,803,2,3,4,45,5],[219,742],[4,0]),([279,0,1,2,16,3,4],[778,630,818,803,814],[0,2,1,4,3,5]),([279,0,1,2,17,16,3,4],[569,764],[0]),([279,0,1,2,16,3,4,5],[633,630,778],[0]),([270,0,1,2,16,3,4,5],[62,59,776],[0]),([112,0,1,2,3,4,5],[11,228,84,9,62,139,74,21,396,779,633,780],[]),([112,0,1,2,17,3,4,5],[2,779,633],[0]),([112,0,1,2,16,3,4,5],[59,779],[0]),([296,1,2,3,4,18,5],[780,781],[0,4,1]),([296,0,1,2,3,4,18,5],[60,218,508,722],[4,0,1]),([296,0,325,1,2,3,4,5],[218,219,776,742],[0,4]),([91,296,0,1,2,3,4,5],[219,742,780,776],[0]),([112,0,1,2,3,18,5],[0,62,60,779,780],[2,0]),([0,742,2,3,4,5],[776,779,60,780,781],[0,1,4,5,2,3]),([0,742,1,2,3,4,5],[0,60,219,776,324,777,563,778],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_25Ok : checkNodesBT rtW rtG rtMask rtB7_25Pools rtAutos rtBucket6 7 rtB7_25 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_25Mem : ∀ ns ∈ rtB7_25, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_25Ok
def rtB7_26Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,2,4,5,9,12,22,41,60,61,62,74,84,89,218,219,324,394,395,411,438,508,509,510,563,630,631,633,664,724,742,754,776,777,778,779,780,781,806,816]
def rtB7_26 : List NodeSpec := [([0,742,2,3,4,18,5],[779,0,60,780,781],[4,1,0,2,3]),([0,742,1,2,3,4,18,5],[0,60,776],[4,1,0]),([75,0,1,2,3,4,18],[631,779,806,664,816,633],[3,0,2]),([0,742,2,16,3,4,5],[779,780,776,60,781],[0,2,1,3]),([0,742,1,2,16,3,4,5],[2,60,61,776],[0,3]),([0,325,1,2,3,4,18,5],[74,776,22,510,724],[1,0]),([0,742,2,3,4,45,5],[780,779,776,60,781],[0,4,3,5,2]),([0,742,1,2,3,4,45,5],[22,60,74,776],[0,4]),([112,0,466,1,2,3,4,5],[781,9,779],[]),([530,0,1,2,3,4,5],[5,509,394,776,41,395,438,89,777,411,563,778],[]),([112,0,715,1,2,3,4,5],[0,776,62,779,781],[]),([464,0,1,2,3,4,5],[0,219,60,776,61,4,324,777,84,12,563,778],[]),([112,0,1,2,3,4,975,5],[563,778,633,779,781],[]),([530,0,1,2,3,4,45,5],[780,754,508,509,777],[4]),([464,0,1,2,3,4,45,5],[218,219,776],[0]),([86,439,1,2,3,4,5],[780,781],[4,5,0]),([86,439,0,1,2,3,4,5],[],[4,0]),([112,0,1,2,84,3,4,5],[633,630,778,781],[0]),([91,439,0,1,2,3,4,5],[218,780,776],[0]),([0,728,1,2,3,4,45,5],[742,22,74,60,776],[4])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_26Ok : checkNodesBT rtW rtG rtMask rtB7_26Pools rtAutos rtBucket6 7 rtB7_26 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_26Mem : ∀ ns ∈ rtB7_26, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_26Ok
def rtB7_27Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,1,2,5,7,9,22,60,61,62,64,65,74,84,93,114,132,133,218,219,222,255,261,324,334,351,352,387,394,396,404,411,510,563,595,628,724,742,754,764,776,777,778,779,780,781,797,798,803,814]
def rtB7_27 : List NodeSpec := [([0,688,1,2,16,3,4,5],[2,61,60,776,764],[0]),([86,0,325,1,2,3,4,5],[60,776,22],[0]),([0,1,326,2,3,4,5],[779,60,132,777,324,62,778,563],[0,1,2,3]),([0,325,1,326,2,3,4,5],[776,74,22,510,724],[0,1,2,3]),([235,0,1,2,220,3,4,5],[394,777,334],[]),([91,0,325,2,3,4,5],[776,0,803,797],[0,4,5]),([221,0,1,2,3,4,5],[7,114,261,5,776,780,754,133,93,563,778],[]),([221,0,1,2,220,3,4,5],[0,777,133],[]),([0,1,326,2,3,4,45,5],[779,780,60,22,351,781,595],[0,2,3,4]),([235,0,1,2,3,4,72,5],[324,60,84,334,754],[0,1]),([221,0,1,2,3,4,72,5],[779,334,776,133],[0]),([0,570,1,2,3,4,5],[60,776,779,780,781,1,777,324,9,778,563],[0,1]),([91,0,570,1,2,3,4,5],[776,218],[]),([91,561,0,1,2,3,4,5],[219,742,776],[0]),([0,687,1,2,3,4,5],[0,65,255,776,324,777,781,764,628],[0]),([91,0,1,2,918,3,4,5],[222,776,798],[4]),([0,570,1,2,3,4,45,5],[779,780,218],[4]),([561,0,1,2,3,4,45,5],[218,219,780],[4,0]),([0,687,1,2,16,3,4,5],[2,65,64,776,628],[0]),([6,0,1,2,905,3,4,5],[404,411,387,396,352,777,814],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_27Ok : checkNodesBT rtW rtG rtMask rtB7_27Pools rtAutos rtBucket6 7 rtB7_27 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_27Mem : ∀ ns ∈ rtB7_27, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_27Ok
def rtB7_28Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,2,3,9,11,12,13,15,29,32,38,60,79,81,82,84,93,94,135,138,151,152,158,204,206,228,230,277,278,289,292,318,324,329,332,337,339,352,387,394,395,411,428,432,440,441,446,509,516,522,527,558,563,579,742,748,754,758,761,762,764,770,774,776,777,778,779,780,781,791,801,803,814,818]
def rtB7_28 : List NodeSpec := [([8,0,1,2,905,3,4,5],[206,32,204,29,777,352,230],[]),([8,0,718,2,3,4,5],[11,776,742,803],[]),([470,0,1,2,3,4,5],[13,318,138,15,776,780,754,324,777,38,158,151,152],[]),([135,0,1,2,3,4,5],[93,509,394,277,776,387,278,432,777,411,563,778,761],[]),([539,0,1,2,3,4,5],[94,558,428,289,776,754,780,777,292,446,440,441],[]),([40,0,1,2,833,3,4,5],[742,818,778,527],[0]),([8,0,612,1,2,3,4,5],[776,803,777,332,79],[]),([0,591,52,1,2,3,4,5],[776,801,778,579,152],[]),([0,591,165,1,2,3,4],[13,15,779,152,778,758,38,764,770],[5,0,2]),([8,0,665,2,3,4,5],[742,764,780,776,3,748],[5]),([0,591,1,2,199,3,4],[337,339,779,791,762,441,778,764,774],[0,1]),([6,0,510,1,2,3,4,5],[764,135],[]),([40,0,466,1,2,3,4,5],[411,516],[]),([6,466,1,2,3,4,5],[781,754,742,779],[3,5,0]),([6,0,466,1,2,3,4,5],[779],[1]),([40,510,1,2,3,4,5],[395,814,780,779,329,332],[0]),([40,0,510,1,2,3,4,5],[395,522,779],[]),([8,0,1,2,3,988,5],[779,781,82,754,9],[0]),([467,0,1,2,3,4,5],[0,228,84,776,2,81,324,777,60,12,563,778],[]),([467,0,466,1,2,3,4,5],[0,228,776],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_28Ok : checkNodesBT rtW rtG rtMask rtB7_28Pools rtAutos rtBucket6 7 rtB7_28 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_28Mem : ∀ ns ∈ rtB7_28, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_28Ok
def rtB7_29Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [5,9,11,12,13,21,24,41,48,60,62,67,74,82,84,88,90,139,140,153,158,219,228,324,329,394,408,409,411,438,439,509,516,563,631,641,644,726,742,754,755,764,776,777,778,779,780,781,782,786,791,801,803,806,807,810,814,816,818]
def rtB7_29 : List NodeSpec := [([535,0,1,2,3,4,5],[5,516,411,776,439,88,67,408,777,394,563,778,755],[]),([535,0,466,1,2,3,4,5],[324,516,777],[]),([0,585,1,2,3,4,5],[13,726,644,778,776,153,641,324,777,631,158],[]),([0,585,466,1,2,3,4,5],[726,754,779],[]),([126,0,1,2,3,4,5],[11,219,60,9,776,24,140,324,777,84,563,778,82],[]),([0,466,52,1,2,3,4,5],[779,776,801,777,228],[3]),([40,0,1,2,849,3,4,5],[780,41,509,329,438,777],[5,4]),([8,0,466,1,2,3,4,5],[62,12,60,9,781,776,228],[]),([0,466,165,1,2,3,4,5],[776,779,806,778,228],[1]),([6,0,1,2,849,3,4,5],[780,48,781,764],[4]),([40,0,1,2,3,4,988,5],[781,90,509,409,777],[5]),([8,0,1,2,816,3,4,5],[62,24,60,21,139,781],[]),([0,466,1,2,199,3,4,5],[777,779,816,778,516],[1]),([496,0,510,1,2,3,4,5],[764],[2]),([6,434,1,2,816,3,5],[742,764,782,791,786],[2,5,0]),([6,434,0,1,2,849,3,5],[764,779,742],[4]),([6,499,0,1,2,3,4,5],[48,74,754,781,742,764],[0,2]),([6,434,499,1,2,3,5],[764,742,814,803,818],[2,0]),([6,434,499,0,1,2,3,5],[764,742,779],[2]),([0,575,1,2,3,4,5],[84,754,228,779,807,781,810,9],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_29Ok : checkNodesBT rtW rtG rtMask rtB7_29Pools rtAutos rtBucket6 7 rtB7_29 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_29Mem : ∀ ns ∈ rtB7_29, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_29Ok
def rtB7_30Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [5,7,23,24,29,30,32,37,39,48,62,69,74,76,84,86,92,114,115,117,135,138,142,150,174,226,233,259,276,324,335,336,437,517,524,563,571,627,633,638,644,670,673,742,754,764,776,777,778,779,780,781,782,786,791,797,803,804,806,807,810,814,818]
def rtB7_30 : List NodeSpec := [([459,0,1,2,3,4,5],[5,276,117,7,776,780,754,114,30,92,563,778,150,437,777],[]),([6,0,716,1,2,3,4,5],[74,84,48,62,23,776,803,781],[]),([8,0,716,2,3,4,5],[803,776,797,781],[]),([8,0,1,2,908,3,4,5],[117,32,115,29,777,335,142,781],[]),([40,0,655,1,2,3,4,5],[742,803,776,524],[0]),([8,0,629,1,2,3,4,5],[776,803,778,571,86],[]),([541,0,52,1,2,4,5],[5,7,150,764,777,814,779],[4,0,3,2]),([541,0,165,1,2,3,4,5],[776,806,777,336,150],[]),([40,0,716,1,2,3,4,5],[742,797,776,517],[0]),([8,0,1,2,850,3,4,5],[776,791,778,76,781,764],[]),([541,0,1,2,199,4,5],[324,814,777,779,786,673],[0,4]),([6,0,1,2,3,4,982,5],[754,638,644,627,633,818],[3]),([8,0,1,2,3,4,982,5],[804,226,259,233],[]),([8,0,1,2,3,4,991,5],[742,138,39,174,37,782,781],[5]),([473,0,1,92,2,3,4,5],[754,803,776,670],[0]),([8,0,1,2,845,3,4,5],[776,786,777,69],[]),([473,0,1,2,199,3,4,5],[776,803,437],[]),([6,355,0,1,2,3,4,5],[24,764,135,781],[]),([6,10,25,0,1,3,5],[754,781,764,797,803,807,814,810,818],[0]),([6,10,25,0,1,2,3,5],[780,754],[0])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_30Ok : checkNodesBT rtW rtG rtMask rtB7_30Pools rtAutos rtBucket6 7 rtB7_30 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_30Mem : ∀ ns ∈ rtB7_30, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_30Ok
def rtB7_31Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [11,17,25,28,67,84,88,90,228,324,335,341,394,396,408,411,439,462,516,563,578,742,754,755,756,758,764,776,777,778,779,781,782,786,791,803,807,810]
def rtB7_31 : List NodeSpec := [([6,203,1,2,3,5],[742,764,782,786,791],[2,4,0,1]),([6,434,203,1,2,3,5],[742,782,786,791,764],[5,0,1]),([6,434,49,1,2,3,5],[782,803,786,791],[2,0,5]),([6,90,434,1,2,3,5],[742,782,803,786,791],[1,0,5]),([6,434,52,1,2,3,5],[782,803,786,791],[2,0,5]),([6,434,165,1,2,3,5],[782,803,791,786],[2,0,5]),([6,203,1,2,3,4,5],[742,764,782,786,791,781],[2,4]),([537,0,1,2,3,4,5],[324,228,84,776,439,88,67,408,516,90,394,396,778,563,755],[4,0]),([40,537,0,1,2,3,4,5],[411,516],[4]),([6,1,157,2,3,4,5],[776,782,754,462,779,764],[5,0]),([6,49,1,157,2,3,4,5],[754,742,782],[0]),([6,90,0,49,2,3,4,5],[754,11],[1,0]),([6,397,0,1,2,3,4,5],[742,807,777],[5]),([6,0,654,1,2,3,4,5],[742,754],[2,0]),([6,403,0,1,2,3,4,5],[742,810,778],[5]),([6,0,49,52,2,3,4,5],[756,341,335],[2,0]),([6,0,49,165,2,3,4,5],[758,782,578],[2,0]),([6,0,1,2,840,3,4,5],[17,742,777],[4,2,5]),([6,316,0,1,2,3,4,5],[742,776,28],[1,0]),([6,0,1,2,842,3,4,5],[25,742,778],[4,2,5])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_31Ok : checkNodesBT rtW rtG rtMask rtB7_31Pools rtAutos rtBucket6 7 rtB7_31 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_31Mem : ∀ ns ∈ rtB7_31, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_31Ok
def rtB7_32Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,10,11,18,25,28,33,36,48,62,74,84,335,342,347,349,578,583,742,747,748,754,764,767,770,776,777,778,779,780,781,782,788,789,791,795,796,797,801,803,806,814,818]
def rtB7_32 : List NodeSpec := [([6,0,1,2,516,3,4,5],[18,780,797,742,342,335,764,781,578],[5,0]),([6,378,0,1,2,3,4,5],[742,754,11],[2,5,0]),([6,0,162,1,2,3,4,5],[742,776,33,347,777,778,583],[0]),([6,391,0,1,2,3,4,5],[742,778,36,349],[0,5]),([6,0,52,376,2,3,5],[767,801,782,10,788,781,814],[0]),([6,8,0,376,2,3,5],[0,764,10,781,803,782],[]),([6,0,376,1,2,897,3,5],[764],[]),([6,377,0,376,1,2,3,5],[764],[]),([6,0,376,165,2,3,5],[770,782,10,806,795,781,818],[0]),([6,0,376,1,92,2,3,5],[747,795],[3,0]),([6,140,0,376,1,2,3,5],[795],[]),([6,0,376,1,2,199,3,5],[11,788],[0]),([6,0,1,2,897,3,4,5],[780,797,764],[]),([6,377,0,1,2,3,4,5],[48,62,74,84,754,11,764],[2]),([6,10,0,376,1,2,3,5],[62,747],[2,0]),([6,532,1,2,3,5],[782,803,789,796],[0]),([6,8,0,1,92,2,3,5],[25,748,796],[0]),([6,8,140,0,1,2,3,5],[28,796],[0]),([6,8,0,1,2,199,3,5],[33,789],[0]),([6,1,166,2,3,4,5],[776,782,779,778,764,791],[5,0,1])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_32Ok : checkNodesBT rtW rtG rtMask rtB7_32Pools rtAutos rtBucket6 7 rtB7_32 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_32Mem : ∀ ns ∈ rtB7_32, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_32Ok
def rtB7_33Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [11,25,26,34,35,38,48,74,75,84,126,153,204,206,228,267,269,278,302,323,324,335,348,354,355,395,396,411,522,563,578,631,633,641,672,726,742,749,751,754,758,761,762,764,776,777,778,779,780,781,782,783,784,797,807,810]
def rtB7_33 : List NodeSpec := [([6,165,1,166,2,3,4,5],[776,778,742,782],[0]),([6,0,1,2,180,3,4,5],[26,742,780,578,764,781,11],[5,0]),([6,375,0,1,2,3,4,5],[742,754,335],[2,0]),([6,383,0,1,2,3,4,5],[742,777,35,784],[2,4,0]),([6,0,165,1,92,2,3,4],[25,749,758,11],[4,5,0]),([0,586,1,2,3,4,5],[563,228,84,776,672,153,75,641,777,324,126,631,633,726,810],[5,2]),([40,0,621,1,2,3,4,5],[395,522],[]),([6,317,0,1,2,3,4,5],[742,797,776],[0]),([6,330,0,1,2,3,4,5],[742,807,777],[0]),([6,140,0,1,92,2,3,4],[780,754,11,578],[5]),([6,0,1,92,2,199,3,4],[751,762,354,335],[4,5,0]),([6,0,395,1,2,3,4,5],[742,776],[2,0]),([6,0,1,811,2,3,4,5],[742,777],[2,0]),([6,0,1,2,3,338,4,5],[780,807,742,764],[0]),([6,237,0,1,2,3,4,5],[48,396,74,411,754,764],[0]),([6,219,0,1,2,3,4,5],[742,776,348,783],[0,1]),([6,0,1,2,3,548,4,5],[355,742,780,11,764,781,335],[5,0]),([6,233,0,1,2,3,4,5],[742,754,578],[0]),([109,0,1,2,3,4,5],[742,779,206,278,777,204,563,778,761],[]),([223,0,1,2,3,4,5],[742,779,776,780,754,34,323,38,302,267,269],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_33Ok : checkNodesBT rtW rtG rtMask rtB7_33Pools rtAutos rtBucket6 7 rtB7_33 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_33Mem : ∀ ns ∈ rtB7_33, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_33Ok
def rtB7_34Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,2,4,5,9,11,13,18,19,21,22,24,38,39,57,59,62,70,74,84,88,139,185,190,206,224,228,231,242,243,263,269,278,281,312,324,351,354,377,418,508,509,512,518,521,532,552,563,659,697,742,743,745,748,749,754,755,758,761,764,767,770,776,777,778,779,780,781,782,797,802,803,807,814,818,819]
def rtB7_34 : List NodeSpec := [([101,0,1,2,3,4,5],[742,779,776,0,521,777,278,552,518,281,512,761],[]),([8,414,0,2,3,4,5],[418,764,742,776,777,5,748],[5]),([268,0,49,1,2,3,4,5],[754,818,778,269],[0]),([8,330,0,1,2,3,4,5],[776,803,777,354,242],[]),([268,0,165,1,2,3,4],[749,0,269,764,778,758,38,777,770],[0,4]),([8,408,0,2,3,4,5],[659,764,742,776,13,778,748],[4]),([40,1,798,2,3,4,5],[776,377,814,782,697,755],[2,0]),([8,0,1,2,3,581,5],[781,243,754,532,778,748,797],[0,2]),([8,0,798,2,3,4,5],[803,814,818,782],[0,1]),([0,52,1,2,280,4,5],[782,802,807,767],[5,0,3,2,4]),([0,52,1,2,338,4,5],[263,745,351,777,18,19,803,807,819],[4,0,5,2]),([0,674,1,2,3,4,5],[185,2,70,4,88,776,743,57,781,764,563,778],[]),([0,674,1,2,280,3,4,5],[782,776],[0]),([544,0,1,2,3,338,4,5],[263,764,807,509,780,508],[5,4]),([158,0,1,2,3,4,5],[11,228,84,9,62,139,74,21,777,324,779,778,563,781],[3,0]),([158,0,1,157,2,3,4,5],[782,754,59,779,62],[0]),([0,703,1,2,3,4,5],[742,779,776,263,18,206,22,190,563,778],[]),([0,703,1,2,3,338,4,5],[263,764,780,803],[0]),([93,0,1,2,3,4,5],[742,779,776,24,312,324,777,231,39,224,243],[]),([40,0,1,2,3,4,581,5],[754,781,818,742,532,807,777],[5,0])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_34Ok : checkNodesBT rtW rtG rtMask rtB7_34Pools rtAutos rtBucket6 7 rtB7_34 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_34Mem : ∀ ns ∈ rtB7_34, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_34Ok
def rtB7_35Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,2,4,9,11,14,21,22,23,60,62,65,74,77,85,87,90,139,153,219,241,246,324,333,336,387,396,404,409,411,464,478,509,516,563,594,630,633,644,726,742,743,754,764,776,777,778,779,780,781,782,786,791,797,801,803,807,818]
def rtB7_35 : List NodeSpec := [([8,0,1,2,280,3,4,5],[780,807,776,803,782,781],[]),([0,52,1,2,3,4,1005,5],[782,781,818,776,801,777],[1,5]),([0,1,157,2,3,4,1007,5],[754,782,779,803,781],[]),([213,0,1,2,3,338,4,5],[780,807,742,764],[4]),([158,0,49,1,2,3,4,5],[23,139,74,21,781,62],[0]),([0,596,1,2,3,4,5],[411,754,776,0,516,333,60,62,336,778,563],[]),([40,0,1,2,3,4,989,5],[781,90,509,409,333,777],[5]),([237,0,1,2,3,947,4,5],[779,786,754],[1]),([213,237,0,1,2,3,4,5],[387,396,404,411,754,742],[0]),([0,684,1,2,3,4,5],[0,241,85,776,2,87,324,777,781,764,14,65],[]),([0,684,1,2,177,3,4,5],[0,241,776],[]),([0,52,1,2,177,3,4,5],[779,791,776,801,241,777],[]),([40,0,1,2,897,3,4,5],[780,797,742,478,777],[5,4]),([8,0,1,2,177,3,4,5],[776,779,803,241,781],[]),([0,685,1,2,3,4,5],[246,2,77,4,153,776,743,324,777,781,764,65],[]),([0,685,1,2,251,3,4,5],[0,153,776],[]),([519,0,1,2,897,3,4,5],[22,219,780],[4]),([178,0,1,2,3,4,5],[11,726,644,9,776,139,74,594,777,324,779,633,781],[0]),([178,0,1,2,177,3,4,5],[630,779],[]),([40,0,1,2,3,4,1007,5],[742,781,464,777],[5])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_35Ok : checkNodesBT rtW rtG rtMask rtB7_35Pools rtAutos rtBucket6 7 rtB7_35 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_35Mem : ∀ ns ∈ rtB7_35, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_35Ok
def rtB7_36Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,2,4,9,12,23,25,31,41,60,62,70,84,85,96,104,153,156,162,185,215,228,231,241,324,326,329,337,341,346,347,349,376,438,462,470,472,475,509,536,563,572,594,633,638,667,674,693,702,733,742,744,745,748,751,754,755,758,764,776,777,778,779,780,781,782,783,786,791,794,801,803,805,807,808,810,814]
def rtB7_36 : List NodeSpec := [([8,0,1,2,251,3,4,5],[776,780,803,153],[]),([178,0,1,92,2,3,4,5],[231,667,638,215,594,781,633],[0]),([0,635,1,2,3,4,5],[84,754,228,777,324,9,60,62,12,778,563,807,810],[]),([40,0,1,2,853,3,4,5],[780,41,509,329,438,777],[5]),([0,1,775,2,3,4,5],[241,85,754,779,807,674,764,781],[0]),([226,250,0,1,2,3,4,5],[742,803,776,733],[1]),([8,445,0,1,2,3,4,5],[776,791,778,781,764,96],[]),([226,0,1,92,2,3,4,5],[754,803,776,733],[]),([8,430,0,1,2,3,4,5],[776,786,777,156],[]),([0,1,767,2,3,4,5],[185,2,70,4,782,755,462,807,764,781,778,563],[0,3,5]),([40,0,49,52,2,4,5],[341,782,807,0,803,801,814],[0,3]),([40,0,49,165,2,3,4,5],[758,782,808,536,572],[3,0]),([40,132,1,2,3,4,5],[376,776,780,779,744,782,470],[3,0]),([8,250,532,1,2,3,4,5],[776,702,748,782],[]),([40,0,1,2,3,4,979,5],[23,742,781,472],[5]),([148,250,0,1,2,3,4,5],[742,776,31,693],[0,1]),([40,0,1,2,842,3,4,5],[25,742,778,475],[5,2,0]),([8,250,0,1,2,199,3,4],[751,337,104,346,783],[1,0]),([40,1,53,2,4,5],[745,326,782,801,794],[5,4,0,2,3]),([40,0,162,1,2,4,5],[347,162,777,805,779,783,349,794],[0,4])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_36Ok : checkNodesBT rtW rtG rtMask rtB7_36Pools rtAutos rtBucket6 7 rtB7_36 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_36Mem : ∀ ns ∈ rtB7_36, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_36Ok
def rtB7_37Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,2,4,5,21,24,25,26,29,32,38,77,115,117,139,142,153,162,192,246,324,329,332,344,346,354,399,457,484,493,495,536,540,542,543,551,553,563,564,572,586,588,704,742,743,745,751,762,764,776,777,778,779,780,781,782,783,785,791,794,797,800,801,803,805,806,807,809,810,814,816]
def rtB7_37 : List NodeSpec := [([219,0,1,92,2,3,4],[778,800,563,783,809],[0,3]),([40,0,52,376,2,4,5],[344,0,782,814,801,807],[0,3,4]),([40,0,52,1,92,2,4,5],[25,745,794],[0,4]),([8,0,1,92,2,199,3,4],[762,354,800,192,346],[4,0]),([0,1,776,2,3,4,5],[246,2,77,4,743,153,810,777,324,764,781],[2,1]),([40,0,376,1,2,199,4,5],[162,586,751,572,783],[0,3,2]),([40,0,1,2,96,3,4,5],[24,780,797,742,484],[5,4]),([463,0,1,2,64,3,4,5],[764,776,564,457],[1,0]),([8,40,0,1,2,199,4,5],[805,162,588,783],[0]),([40,0,1,2,180,3,4,5],[26,780,797,742,493,536,777,5],[5,0]),([40,0,162,165,1,2,4,5],[162,806,324,816,785,783],[0]),([40,0,1,2,3,4,210,5],[38,781,803,742,495,551,777],[5,0]),([40,0,1,2,3,4,983,5],[810,742,543,553],[3,5]),([40,141,1,2,3,4,5],[399,780,779,778,329,332,540,791],[3,0]),([8,0,1,92,96,3,4,5],[776,704,797,781],[]),([40,0,395,1,2,3,4,5],[742,776,542],[0]),([40,1,2,347,4,5],[751,783,791,816],[2,1,3,0,4]),([219,40,0,1,2,4,5],[783,777,324,805,816],[0,4]),([8,0,1,2,829,3,4,5],[776,24,21,139],[]),([8,0,1,2,909,3,4,5],[117,32,115,29,776,142],[])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_37Ok : checkNodesBT rtW rtG rtMask rtB7_37Pools rtAutos rtBucket6 7 rtB7_37 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_37Mem : ∀ ns ∈ rtB7_37, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_37Ok
def rtB7_38Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,5,6,7,9,11,12,13,15,21,24,29,30,32,33,37,38,39,48,60,82,84,91,92,93,102,112,114,115,117,131,132,133,136,138,140,143,145,150,152,157,158,174,186,204,206,219,226,228,230,233,255,259,276,318,324,359,428,437,441,482,558,563,569,570,597,631,641,642,701,717,723,737,742,754,764,776,777,778,779,780,781,789,796,797,803,804,806,810,816]
def rtB7_38 : List NodeSpec := [([8,0,1,2,3,4,993,5],[742,138,39,174,37,776,145],[5]),([8,0,1,2,3,992,5],[781,779,174,778,796],[2]),([133,0,1,2,3,4,5],[11,219,60,9,82,48,24,140,777,324,779,778,563,797],[]),([533,0,1,2,3,4,5],[5,276,117,7,150,754,780,777,30,92,563,778,482],[]),([0,578,1,2,3,4,5],[13,318,15,138,701,778,152,780,754,324,777,38,158],[]),([8,0,1,2,846,3,4,5],[776,780,803,186,112],[4]),([0,532,1,2,199,3,4,5],[777,779,816,33,778,482],[0,1]),([8,0,1,2,828,3,4,5],[776,24,21,132],[]),([8,0,1,2,910,3,4,5],[93,32,91,29,776,133],[]),([8,0,1,2,3,4,1006,5],[143,39,157,37,776,136],[3]),([0,1,2,878,3,4,5],[641,764,776,0,131,569,84,570,777,324,717],[]),([8,0,1,2,907,3,4,5],[206,32,204,29,776,230],[]),([8,0,575,1,2,3,4,5],[776,12,9,781,228],[]),([8,0,1,2,3,4,986,5],[804,226,259,776,233],[]),([8,0,1,2,3,990,5],[779,781,115,777,789],[0]),([469,0,1,2,3,4,5],[0,276,117,776,780,754,6,114,102,12,563,778,437],[1]),([142,0,1,2,3,4,5],[11,723,631,9,776,48,597,140,777,324,779,642,781,810],[0]),([0,589,1,2,3,4,5],[13,558,15,428,737,778,776,780,754,441,359,158],[1]),([8,0,141,1,2,3,4,5],[776,779,803,781,255],[]),([0,468,165,1,2,3,4,5],[776,779,806,778,276],[1])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_38Ok : checkNodesBT rtW rtG rtMask rtB7_38Pools rtAutos rtBucket6 7 rtB7_38 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_38Mem : ∀ ns ∈ rtB7_38, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_38Ok
def rtB7_39Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,5,7,9,10,11,12,21,24,27,29,32,34,36,37,38,39,59,61,65,77,117,118,119,170,173,178,180,210,217,219,221,224,231,243,246,255,269,276,277,278,280,281,282,286,288,302,323,324,330,332,405,443,457,482,487,563,654,693,742,754,764,767,776,777,778,779,780,781,783,794,797,803,810,814,818,819]
def rtB7_39 : List NodeSpec := [([8,0,1,2,242,3,4,5],[776,780,803,170],[]),([8,0,570,1,2,3,4,5],[776,12,9,781,219],[]),([8,0,1,2,918,3,4,5],[180,32,178,29,776,221],[]),([8,0,1,2,3,4,1011,5],[231,39,243,37,776,224],[5,4]),([322,0,1,2,3,4],[778,818,217,797,814],[]),([0,1,2,880,3,4,5],[210,754,777,324,59,10,11,61,778,563],[]),([0,577,1,2,3,4,5],[117,776,779,482,781,754,780,9,778,563],[1]),([148,0,577,1,2,3,4,5],[776,277],[]),([148,557,0,1,2,3,4,5],[276,742,776],[]),([480,0,1,2,3,4,5],[0,118,288,776,780,754,781,764,783,457,654],[1,0]),([148,0,1,2,3,4,985,5],[281,776],[3,5]),([148,140,0,1,2,3,4,5],[776,810,778,780,693],[]),([8,0,577,1,2,3,4,5],[776,12,9,781,276],[]),([8,0,1,2,831,3,4,5],[776,24,21,278],[]),([8,0,1,2,3,4,985,5],[819,487,776,282],[5]),([266,0,1,2,3,4,5],[742,779,269,754,780,280,34,36,323,286,38,302,777,803],[4]),([0,1,777,2,3,4,5],[65,255,776,810,779,777,324,764,781],[2,0]),([0,1,2,891,3,4,5],[246,330,77,332,776,405,778,443,764,780,781,27],[]),([8,0,599,1,2,3,4,5],[776,803,119],[]),([527,0,52,1,2,4,5],[5,7,173,777,767,779,794],[0,2,3])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_39Ok : checkNodesBT rtW rtG rtMask rtB7_39Pools rtAutos rtBucket6 7 rtB7_39 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_39Mem : ∀ ns ∈ rtB7_39, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_39Ok
def rtB7_40Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [9,11,12,21,24,29,30,32,33,36,37,57,65,88,91,103,104,109,117,138,141,144,146,162,165,173,174,175,176,192,258,267,275,276,280,282,283,288,290,298,318,320,323,324,369,536,546,563,612,710,735,742,754,764,776,777,778,779,780,781,782,786,791,796,797,802,803,807,808,814,815]
def rtB7_40 : List NodeSpec := [([8,527,0,1,2,3,4,5],[776,803,173],[]),([8,0,579,1,2,3,4,5],[776,12,9,781,318],[]),([8,0,1,2,832,3,4,5],[776,24,21,320],[]),([8,0,1,2,906,3,4,5],[815,283,298,29,776,323],[]),([0,1,2,860,3,4,5],[65,791,777,324,764,780,781],[0]),([151,0,1,2,3,4,5],[742,779,776,780,754,36,267,275,37,282,546,814],[0]),([0,1,2,862,3,4,5],[57,786,764,780,781,778,563],[]),([8,0,1,811,2,3,4,5],[776,803,258],[]),([8,241,0,1,2,3,992,5],[778,779,175,782,796],[]),([8,241,552,0,1,2,3,5],[778,779,174,782,796],[]),([8,0,1,2,3,347,4,5],[776,779,803,288,162,781,104],[0]),([8,0,1,2,3,548,4,5],[776,780,803,290,192],[0]),([0,52,1,289,3,4,5],[88,802,776,777],[]),([0,52,1,155,2,3,4,5],[776,779,802,777,176],[]),([238,0,1,199,3,4,5],[754,807,777,778,735,797,814],[0]),([0,52,1,2,3,4,994,5],[776,30,32,91,777],[]),([228,0,1,2,199,3,4,5],[280,33,267,776,546],[]),([167,0,1,2,3,4,5],[11,318,138,9,165,754,780,777,324,779,144,146,37,781,612],[0]),([160,0,1,2,3,4,5],[11,276,117,9,103,754,780,141,109,29,779,778,563,369,781],[0]),([0,707,2,3,4,5],[776,808,780,536,710],[0,3,1,5])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_40Ok : checkNodesBT rtW rtG rtMask rtB7_40Pools rtAutos rtBucket6 7 rtB7_40 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_40Mem : ∀ ns ∈ rtB7_40, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_40Ok
def rtB7_41Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,5,6,7,8,13,14,15,18,21,23,26,30,32,33,34,35,36,37,56,58,66,80,87,94,96,104,105,118,119,120,162,173,193,195,209,226,232,234,250,251,261,269,276,280,287,288,289,290,292,318,320,323,324,337,339,347,415,448,457,489,490,496,538,558,563,583,685,695,710,742,754,764,776,777,778,779,780,781,783,800,816,818]
def rtB7_41 : List NodeSpec := [([0,707,1,2,3,4,5],[742,779,776,290,18,209,781,764,26,193,800,710],[0]),([0,595,1,2,3,4,5],[415,754,776,0,538,764,779,781,337,66],[]),([0,636,1,2,3,4,5],[80,754,195,5,56,58,8,764,779,781,778,563],[]),([0,579,165,1,2,3,4,5],[776,778,14,15,318],[0,4]),([0,590,1,2,199,3,4,5],[777,778,288,289,324,339,558],[]),([0,638,165,1,2,3,4,5],[94,34,35,96,776,173],[]),([393,0,52,1,2,3,4,5],[280,34,36,323,776,269],[]),([0,52,1,788,2,3,4,5],[776,777,6,7,261],[]),([181,0,1,2,3,4,5],[742,779,250,23,320,226,21,777,324,780,232,234,37,781],[0]),([0,702,1,2,3,4,5],[0,288,118,776,783,780,754,6,120,781,764,14,105,448,816],[1,0]),([0,577,52,1,2,3,4,5],[776,777,6,7,276],[]),([480,0,1,2,199,3,4,5],[94,33,118,776,457],[]),([0,698,1,2,3,4],[778,818,287,489],[0,1,4]),([0,634,1,2,3,4,5],[87,754,251,777,324,764,779,781,13,66],[]),([0,1,791,2,3,4,5],[288,118,776,779,490,685,754,780,162,764,781,104],[1,0]),([0,162,1,791,2,3,4,5],[776,777,778,289,347,583],[]),([367,0,162,1,2,3,4,5],[288,776,777,347,778,583],[]),([0,52,1,791,2,3,4,5],[776,777,6,7,288,104],[1]),([0,52,1,2,3,4,1008,5],[776,30,32,292,777],[]),([0,593,1,2,3,4,5],[288,776,779,754,780,173,764,781,119,496,695],[1,0])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_41Ok : checkNodesBT rtW rtG rtMask rtB7_41Pools rtAutos rtBucket6 7 rtB7_41 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_41Mem : ∀ ns ∈ rtB7_41, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_41Ok
def rtB7_42Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [7,13,106,120,296,696,754,764,777,779,780,781]
def rtB7_42 : List NodeSpec := [([0,641,1,2,3,4,5],[120,777,779,296,754,780,7,764,781,13,106,696],[0])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_42Ok : checkNodesBT rtW rtG rtMask rtB7_42Pools rtAutos rtBucket6 7 rtB7_42 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB7_42Mem : ∀ ns ∈ rtB7_42, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket6Ok rtB7_42Ok
def rtNodes7 : List NodeSpec := rtB7_0 ++ rtB7_1 ++ rtB7_2 ++ rtB7_3 ++ rtB7_4 ++ rtB7_5 ++ rtB7_6 ++ rtB7_7 ++ rtB7_8 ++ rtB7_9 ++ rtB7_10 ++ rtB7_11 ++ rtB7_12 ++ rtB7_13 ++ rtB7_14 ++ rtB7_15 ++ rtB7_16 ++ rtB7_17 ++ rtB7_18 ++ rtB7_19 ++ rtB7_20 ++ rtB7_21 ++ rtB7_22 ++ rtB7_23 ++ rtB7_24 ++ rtB7_25 ++ rtB7_26 ++ rtB7_27 ++ rtB7_28 ++ rtB7_29 ++ rtB7_30 ++ rtB7_31 ++ rtB7_32 ++ rtB7_33 ++ rtB7_34 ++ rtB7_35 ++ rtB7_36 ++ rtB7_37 ++ rtB7_38 ++ rtB7_39 ++ rtB7_40 ++ rtB7_41 ++ rtB7_42
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtMem7 : ∀ ns ∈ rtNodes7, Impossible rtG 7 (nodeValsBT rtW ns).toFinset := forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (rtB7_0Mem) rtB7_1Mem) rtB7_2Mem) rtB7_3Mem) rtB7_4Mem) rtB7_5Mem) rtB7_6Mem) rtB7_7Mem) rtB7_8Mem) rtB7_9Mem) rtB7_10Mem) rtB7_11Mem) rtB7_12Mem) rtB7_13Mem) rtB7_14Mem) rtB7_15Mem) rtB7_16Mem) rtB7_17Mem) rtB7_18Mem) rtB7_19Mem) rtB7_20Mem) rtB7_21Mem) rtB7_22Mem) rtB7_23Mem) rtB7_24Mem) rtB7_25Mem) rtB7_26Mem) rtB7_27Mem) rtB7_28Mem) rtB7_29Mem) rtB7_30Mem) rtB7_31Mem) rtB7_32Mem) rtB7_33Mem) rtB7_34Mem) rtB7_35Mem) rtB7_36Mem) rtB7_37Mem) rtB7_38Mem) rtB7_39Mem) rtB7_40Mem) rtB7_41Mem) rtB7_42Mem
def rtBucket7 : BT (List (List Nat)) := buildBucketsBT rtW rtNodes7
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtBucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible rtG 7 xs.toFinset) rtBucket7 := buildBucketsBT_of_mem rtMem7
def rtB8_0Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,1,2,4,5,8,10,11,17,21,22,25,33,37,40,324,325,330,334,346,350,351,354,358,361,363,546,563,564,569,577,578,588,590,594,595,603,742,754,764,776,777,778,780,781,782,786,791,797,803,807,810,814,816,818]
def rtB8_0 : List NodeSpec := [([98,0,1,2,3,82,4],[778,818,0,563,803,814],[0,1,4,2]),([458,0,1,2,3,4,5],[742,1,4,324,786,764,563,791,754],[3,5,1]),([0,1,2,174,3,4,5],[2,742,797,363,786,603,791,780,764],[4,0,5,2,3]),([36,0,1,2,174,3,4,5],[2,742,797,363,786,603,791,803],[4,0,5]),([125,0,1,2,3,4,5],[742,11,754,324,786,10,563,791,803,781],[2]),([131,0,1,2,3,4,5],[742,0,782,754,324,786,10,563,578,764],[2,0]),([131,0,1,2,3,82,4,5],[764,791,37,803,810,358,814,577],[5,0]),([288,0,1,2,3,4,5],[742,5,754,8,764,563,791,325],[1,2,5,0,3]),([83,0,1,2,3,4,5],[742,776,803,754,324,40,546,588],[2,0,1,4]),([36,0,1,2,16,3,4,5],[2,742,754,4,797,330,786,569,791,803],[1,5,0]),([6,0,1,2,3,82,4,5],[764,791,37,803,810,358,814,577],[5,0]),([36,0,1,57,2,3,4,5],[17,786,797,814,590,803,564],[0,2,5,3]),([98,36,0,1,2,3,4,5],[742,778,818,791,40,797,325,803,810,361,781],[4,0,1,2,5,3]),([36,0,1,27,2,3,4,5],[21,742,754,797,350,764,803,594,325,564],[4,0,1,5,3,2]),([36,0,1,2,3,4,45,5],[22,754,780,351,764,781,742,595,797,803,325,564],[4,0,1,5]),([6,0,1,57,2,3,4,5],[786,17,754,334,590,814,11,781,578],[4,2,0]),([36,0,1,92,2,3,4,5],[25,791,797,354,818,325,803],[0,4,1,3]),([8,0,1,57,2,3,4,5],[786,814,754,776,803,797,346,590,782,781,588],[2,1,0,4]),([36,0,1,2,199,3,4,5],[33,786,807,816,777,814,564,797,803],[4,5,0,3,1,2]),([130,0,1,2,3,4,5],[742,0,782,754,324,786,577,578,818,781],[2])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB8_0Ok : checkNodesBT rtW rtG rtMask rtB8_0Pools rtAutos rtBucket7 8 rtB8_0 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB8_0Mem : ∀ ns ∈ rtB8_0, Impossible rtG 8 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket7Ok rtB8_0Ok
def rtB8_1Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,1,2,4,5,7,11,20,38,40,206,318,324,328,329,330,334,346,351,352,353,361,486,558,563,569,576,577,578,583,587,588,593,615,716,742,754,764,776,777,778,779,780,781,782,786,791,797,801,803,806,807,810,814,818,819]
def rtB8_1 : List NodeSpec := [([130,98,0,1,2,3,4,5],[577,778,576,40,810,361,818,578],[0,2]),([0,471,1,2,3,4,5],[577,818,791,318,779,754,324,558],[0,1,2]),([100,0,1,2,3,4,5],[742,777,0,206,814,351,807,563,716,780,781],[0,2,1,5]),([100,23,0,1,2,3,4,5],[353,777,786,20,352,593,807,351],[1,3]),([501,0,1,2,3,4,5],[742,0,782,324,4,329,764,563,791,807],[3,5,4]),([152,0,1,2,3,4,5],[742,776,818,754,324,486,806,803,40,781,588],[0,2,1,5,4]),([152,98,0,1,2,3,4,5],[0,40,778,791,810,361,587,803,818,588],[0,2]),([0,637,1,2,3,4,5],[5,7,328,782,754,764,563,615],[2,3,5,4,0]),([98,23,0,1,2,3,4,5],[778,777,807,818,786,20,780,361,593,814,791,40,810,781],[0,1,4,3,2,5]),([98,38,0,1,2,3,4,5],[742,778,818,791,1,754,810,329,40,361,781],[0,2,4,1]),([98,0,1,2,16,3,4,5],[742,779,2,754,780,778,818,330,569,791,810,40,361,781],[0,3,2,5]),([6,23,0,1,2,3,4,5],[742,777,807,786,20,780,334,593,11,764,781,578,814],[3,0]),([98,40,0,1,2,3,4,5],[742,778,818,791,5,807,361,814,40,810,781],[2,0,1,4,3]),([8,23,0,1,2,3,4,5],[776,777,803,807,786,814,780,346,20,593,782,797,781,588],[0,1,2,3,5]),([98,0,1,2,3,4,72,5],[742,818,577,781,40,810,361],[5,0,1,3,2]),([6,98,0,1,2,3,4,5],[578,577,781,576,40,810,361,818,791],[0,2]),([8,30,0,2,3,4,5],[776,803,782],[2,5,4,0,1,3]),([98,0,52,1,2,3,4,5],[782,778,776,801,818,40,819,797,361,583,803,791,810,781],[0,4,3,2,1,5]),([8,98,0,1,2,3,4,5],[40,38,563,781,803,818],[0]),([98,0,165,1,2,3,4],[782,778,818,0,797,563,806,40],[0,5,2,1,4])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB8_1Ok : checkNodesBT rtW rtG rtMask rtB8_1Pools rtAutos rtBucket7 8 rtB8_1 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB8_1Mem : ∀ ns ∈ rtB8_1, Impossible rtG 8 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket7Ok rtB8_1Ok
def rtB8_2Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,2,3,9,10,11,12,24,42,46,210,214,324,329,330,332,334,335,353,386,499,501,563,568,569,571,577,578,622,625,717,719,721,742,754,764,776,777,779,781,782,786,789,791,796,797,803,807,810,814,818]
def rtB8_2 : List NodeSpec := [([6,42,1,2,3,4,5],[0,11,9,742,764,791,782,786],[1,0]),([6,0,1,2,3,4,5],[742,0,11,754,324,335,10,563,578,764,781],[2,0]),([38,0,1,2,944,4,5],[742,42,782,332,329,814,622,791,754],[3,5,0]),([295,0,1,2,4,5],[807,214,764,814,721,797,803,810,818],[0,4,1,5]),([295,0,1,27,2,4,5],[807,324,797,764,810],[0]),([295,0,1,2,3,4,5],[742,777,807,0,353,563,214,764,814,721],[4,0,5]),([489,0,1,2,3,4,5],[742,0,782,754,324,786,764,563,791],[0,2,3]),([0,1,2,876,3,4,5],[210,779,754,499,764,717,797,803,2,3,807,810,10,11,814,818],[0,1,4,2,3,5]),([38,0,1,2,3,4,999,5],[742,46,782,754,386,786,764,625,791],[5,3,0]),([127,0,1,2,3,4,5],[742,0,782,754,324,786,563,791],[3,5]),([306,0,1,2,3,4,5],[742,0,782,2,754,324,786,10,764,563,791],[0]),([306,0,1,27,2,3,4,5],[754,797,807,764,810,786,791],[0,1]),([493,0,1,2,3,4,5],[742,0,782,571,324,786,764,568,754],[3,5,0]),([321,0,1,2,3,4,5],[742,776,797,324,24,563,501,764,803,719],[4,0,1,5]),([38,1,16,3,4,5],[742,782,786,791],[2,3,0,5]),([38,0,1,16,3,4,5],[742,782,754,786,791,779],[3,0,5]),([38,0,1,2,16,3,4,5],[742,2,782,754,330,786,569,791],[3,5,2,0]),([38,40,1,2,3,4,5],[329,742,332,807,782,791],[2]),([8,42,0,1,2,3,5],[12,782,764,803,789,796],[0]),([38,0,1,2,3,4,72,5],[742,10,782,779,334,786,781,764,577,791,754],[3,5,0,2,1])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB8_2Ok : checkNodesBT rtW rtG rtMask rtB8_2Pools rtAutos rtBucket7 8 rtB8_2 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB8_2Mem : ∀ ns ∈ rtB8_2, Impossible rtG 8 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket7Ok rtB8_2Ok
def rtB8_3Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,2,4,5,10,11,22,23,206,329,330,332,334,335,336,344,346,347,351,392,568,569,572,577,578,583,586,588,595,628,716,742,754,764,776,779,780,781,782,786,791,797,801,802,803,806,807,810,814,818]
def rtB8_3 : List NodeSpec := [([6,0,1,27,2,3,4,5],[764,803,754,814,818,742,781,335,578],[2,0,4]),([38,0,52,1,2,3,4,5],[782,801,776,4,329,803,583,797,568,807],[3,5,0,2]),([38,0,376,1,2,3,4,5],[782,764,0,4,344,586,797,329,568],[1,3,5,0,4,2]),([8,38,0,1,2,3,4,5],[742,776,803,782,754,797,329,568,346,781,588],[0,2,5,4]),([38,0,165,1,2,3,4,5],[782,806,776,4,347,803,568,797,329,810],[3,5,0,4,2]),([6,0,1,2,3,72,5],[742,0,10,782,786,779,791],[1,0]),([6,0,1,2,3,4,72,5],[764,742,10,782,334,786,577,791,781],[2,4,0]),([40,0,1,2,16,3,4,5],[330,742,2,782,754,332,807,569,791,814],[3,5,0]),([8,0,1,2,3,4,72,5],[742,803,10,781,797,346,11,588],[0]),([0,1,2,16,3,4,72,5],[779,10,2,742,754,780,334,764,781,577,330,569],[4,0,2,1,3]),([6,0,1,2,16,3,4,5],[742,2,782,780,754,330,786,779,569,791,764,781],[5,4,0]),([6,0,1,2,3,4,45,5],[764,781,22,780,754,351,742,595,11,335,578],[5,1,4,0]),([40,0,1,2,3,4,72,5],[334,742,10,782,764,336,814,577,791,807],[2,5,4,0,1]),([8,0,1,2,3,4,45,5],[781,803,23,22,782,346,588],[0]),([0,686,1,2,3,4,5],[0,2,4,776,782,797,392,628,764],[4,0,5,3,1,2]),([0,686,1,2,16,3,4,5],[2,754,779,782,797,330,569,780,392,628],[0,5,3]),([100,0,1,2,3,4,45,5],[780,22,814,351,807,595,206,716],[0,1,5]),([0,52,1,2,16,3,4,5],[742,779,802,2,782,797,330,780,776,801,569,807,803,583],[4,3,0,1,5,2]),([40,0,1,2,3,4,45,5],[351,22,754,780,764,781,742,595,807,5,814,572],[0,5,1,4]),([8,0,1,2,16,3,4,5],[742,779,2,754,780,776,803,330,569,782,797,346,781,588],[0,5,3])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB8_3Ok : checkNodesBT rtW rtG rtMask rtB8_3Pools rtAutos rtBucket7 8 rtB8_3 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB8_3Mem : ∀ ns ∈ rtB8_3, Impossible rtG 8 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket7Ok rtB8_3Ok
def rtB8_4Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,1,2,3,4,9,10,11,12,13,22,60,62,74,139,140,152,218,228,324,329,330,334,335,351,394,396,404,431,432,441,474,508,510,516,563,568,569,577,579,583,595,631,633,638,667,668,682,722,724,726,742,754,764,776,778,779,780,781,782,786,791,797,801,803,807,810,814,818]
def rtB8_4 : List NodeSpec := [([0,52,1,2,3,4,72,5],[742,779,10,782,803,334,781,776,801,577,814,797,583],[4,1,2,5,3,0]),([296,0,1,2,3,4,5],[742,0,782,4,324,786,12,563,791],[4,2,3,0,1]),([296,0,1,2,3,4,45,5],[780,22,754,351,764,781,595,742,218,508,722],[0,4,1,5,2,3]),([0,1,2,3,4,18,5],[60,779,780,394,781,631,0,324,563],[0,1,4,2,3,5]),([0,1,2,16,3,4,18,5],[779,780,60,2,394,781,764,631,330,569],[0,4,1,2,3]),([112,0,1,2,3,4,5],[11,781,754,9,62,742,324,396,563,633],[0,3,2,5,1,4]),([112,0,1,2,16,3,4,5],[742,779,2,754,780,764,330,569,62,396,781,633],[0,3,2,5,1,4]),([86,0,1,2,3,4,5],[742,0,782,324,786,563,791,780,781],[2,3,0]),([86,0,1,2,3,4,45,5],[780,22,351,781,595,742,74,404,638],[0,1,4,5]),([0,325,1,2,3,4,5],[742,776,22,797,510,803,724],[0,2,4,1,5,3]),([0,325,1,2,3,4,45,5],[22,780,351,754,595,781,797,803,510,724],[0,2,4,5,3,1]),([91,0,1,2,3,4,5],[742,776,22,803,324,474,797,563,682,780,781],[0,4,1,5]),([91,0,1,2,3,4,45,5],[780,22,803,351,797,595,474,682],[0,4,5,1]),([38,0,1,2,3,4,5],[742,0,1,4,324,329,764,563,568,754],[3,5,0]),([0,591,1,2,3,4,5],[13,579,577,778,791,152,441,818,754],[5,0,4,1,2,3]),([0,466,1,2,3,4,5],[754,228,779,516,726,2,3,9,12,797,807,810],[0,1,4,5,3,2]),([6,0,1,2,816,3,4,5],[742,139,782,754,431,786,667,791,781,764],[4,2,0,5]),([496,0,1,2,3,4,5],[742,0,782,4,324,786,10,764,563,791],[2,0]),([6,0,1,820,2,3,4,5],[742,140,782,432,786,668,791,764,781],[2,4,5]),([129,0,1,2,3,4,5],[742,0,782,754,335,334,563,791,814,781],[2])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB8_4Ok : checkNodesBT rtW rtG rtMask rtB8_4Pools rtAutos rtBucket7 8 rtB8_4 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB8_4Mem : ∀ ns ∈ rtB8_4, Impossible rtG 8 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket7Ok rtB8_4Ok
def rtB8_5Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,2,5,9,10,11,12,23,25,28,29,31,150,324,330,333,334,335,336,341,343,344,346,347,352,354,357,437,563,569,577,578,579,580,582,583,586,588,596,598,600,670,673,742,754,764,776,777,778,779,780,781,782,786,788,789,791,795,796,797,801,803,806,807,810,814,818]
def rtB8_5 : List NodeSpec := [([541,0,1,2,3,4,5],[5,336,334,777,150,814,754,563,786,673],[0,1,4,5,2,3]),([0,1,2,16,3,4,5],[2,742,754,330,779,780,764,569],[0,3]),([473,0,1,2,3,4,5],[0,12,10,776,764,754,803,324,563,782,437,670],[1,0,4,5,2,3]),([6,25,0,1,2,3,4,5],[764,803,754,780,814,818,742,781],[1,0]),([6,434,1,2,3,5],[742,782,786,791,764,803,814,818],[2,0,5]),([6,434,0,1,2,3,5],[742,782,764,786,791],[2,5,0,4]),([6,434,0,1,2,3,4,5],[742,764,12,782,336,786,579,791],[2,5,0,4]),([6,0,49,1,2,3,4,5],[782,754,341,10,580,803,335,781,578],[2,5,0]),([6,90,0,1,2,3,4,5],[742,776,797,782,780,343,10,582,335,764,781,578,803],[3,1,0]),([6,0,52,1,2,3,4,5],[782,801,776,797,335,10,583,803,781,578,814],[5,2,0]),([6,0,376,1,2,3,5],[764,782,10,788,814,795,818],[0]),([6,0,376,1,2,3,4,5],[764,10,782,797,344,814,586,818],[3,0]),([6,8,0,1,2,3,5],[11,782,803,781,789,796],[0]),([6,8,0,1,2,3,4,5],[11,10,781,9,797,346,588,803,782],[0]),([6,0,165,1,2,3,4,5],[782,806,776,797,347,10,578,803,335,781,818],[5,2,0]),([6,10,0,1,2,3,4,5],[742,754,781,764,23,352,596,11,335,578],[0,2]),([6,0,1,92,2,3,4,5],[791,25,754,354,577,818,11,335,781],[4,2,5,0]),([6,140,0,1,2,3,4,5],[742,778,810,791,28,780,357,577,11,335,764,781,818],[3,0,5]),([6,0,1,2,64,3,4,5],[764,786,29,803,807,334,598,818],[5,0,2]),([6,12,0,1,2,3,4,5],[335,334,781,333,31,807,600,814],[2,0])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB8_5Ok : checkNodesBT rtW rtG rtMask rtB8_5Pools rtAutos rtBucket7 8 rtB8_5 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB8_5Mem : ∀ ns ∈ rtB8_5, Impossible rtG 8 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket7Ok rtB8_5Ok
def rtB8_6Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,2,4,5,6,10,11,18,22,29,31,33,88,91,241,269,324,330,334,335,337,340,341,344,346,347,351,352,354,361,462,529,563,569,572,578,580,586,588,598,645,649,674,733,742,754,764,776,777,778,779,781,782,786,791,794,797,801,803,806,807,810,814,816,818]
def rtB8_6 : List NodeSpec := [([6,0,1,2,199,3,4,5],[786,33,807,816,777,334,578,814,11,781,818],[5,2,0]),([268,0,1,2,3,4,5],[742,778,818,0,754,361,269],[4,0,1,5,3]),([0,1,157,2,3,4,5],[2,4,754,782,462,779,764,563,674,807,810],[0,4,1,5,2,3]),([40,0,1,2,280,3,4,5],[330,742,88,782,807,645,791,814],[4,2,5,0]),([237,0,1,2,3,4,5],[742,754,0,797,18,352,22,563,810,764],[0]),([237,0,1,2,64,3,4,5],[786,807,29,803,351,598,818],[5,0]),([8,0,376,2,3,4,5],[776,803,0,814,818],[0,1,4]),([0,1,2,177,3,4,5],[791,241,779,754,569,797,529,807,764],[0,5,3,2]),([40,0,1,2,3,4,1000,5],[334,742,91,782,814,649,791,807],[2,5,4,0,3]),([213,0,1,2,3,4,5],[742,0,782,754,6,335,10,563,791,764],[2,0]),([213,0,1,2,64,3,4,5],[764,786,29,803,807,334,598,818],[5,0,2]),([525,0,1,2,3,4,5],[742,0,782,754,337,764,340,572],[2,3,4,0]),([226,0,1,2,3,4,5],[742,776,803,754,31,563,346,733],[4,1,0,5,3]),([40,0,49,1,2,3,4,5],[341,742,754,782,807,803,580,814,572],[0,2,5,3]),([8,250,0,1,2,3,4,5],[742,776,803,782,818,810,337,588,797,346,781],[2,1,0]),([40,0,52,1,2,4,5],[324,5,782,803,801,777,794],[0,4,3,2]),([40,0,376,1,2,3,4,5],[344,742,764,782,814,797,586,807,572],[1,3,5,0,4,2]),([8,40,0,1,2,3,4,5],[742,776,803,782,814,807,346,572,797,781,588],[2,0,5,4]),([40,0,165,1,2,3,4,5],[347,742,776,806,782,797,803,572,807,814],[5,1,3,4,0]),([8,0,1,92,2,3,4,5],[791,818,754,776,803,797,354,588,782,346,781],[4,2,0])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB8_6Ok : checkNodesBT rtW rtG rtMask rtB8_6Pools rtAutos rtBucket7 8 rtB8_6 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB8_6Mem : ∀ ns ∈ rtB8_6, Impossible rtG 8 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket7Ok rtB8_6Ok
def rtB8_7Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,1,3,4,5,6,7,8,9,10,11,14,16,22,23,24,28,30,31,33,38,40,173,276,324,328,329,333,334,335,338,340,346,351,352,353,357,457,482,563,564,568,572,583,588,600,685,693,701,737,742,751,754,764,776,777,778,779,780,781,782,783,786,791,796,797,801,803,804,805,807,810,814,816,818]
def rtB8_7 : List NodeSpec := [([40,0,1,2,199,4,5],[324,751,783,791,563,818,816,777],[5,4,0,2,1,3]),([125,8,0,1,2,3,4,5],[10,776,9,797,346,588,803,11],[0]),([0,532,1,2,3,4,5],[10,803,782,779,754,324,563,482,701],[0,1,5,2,4,3]),([100,12,0,1,2,3,4,5],[352,777,786,31,353,600,814,781,351],[2]),([503,0,1,2,3,4,5],[1,329,3,754,797,764,563,810,786],[5,3,1]),([129,12,0,1,2,3,4,5],[334,777,333,31,807,600,814,781,335],[2]),([0,468,1,2,3,4,5],[334,814,786,276,779,754,563,737],[1,5,0,2,4,3]),([91,8,0,1,2,3,4,5],[23,776,782,24,346,588,803,781,22],[0]),([494,0,1,2,3,4,5],[742,0,782,563,4,324,786,764,568,810],[5,3]),([148,0,1,2,3,4,5],[742,776,814,754,803,801,563,693,31,346,781],[0,2,3,1,4]),([148,8,0,1,2,3,4,5],[30,346,776,782,814,797,588,803,781,31],[0]),([527,0,1,2,3,4,5],[5,340,338,572,791,754,764,173],[5,2,1,0,3,4]),([152,8,0,1,2,3,4,5],[38,588,776,782,818,797,346,803,781,40],[0]),([463,0,1,2,3,4,5],[0,16,14,564,791,754,324,764,457],[0,4,1,2,3]),([8,140,0,1,2,3,4,5],[776,778,803,810,791,818,804,780,357,28,782,346,781,797,588],[1,3,2,0]),([8,241,0,1,2,3,4,5],[776,778,791,803,779,818,810,340,16,797,346,796,781,782,588],[2,5,1,0,3,4]),([8,12,0,1,2,3,4,5],[31,30,324,781,803,814],[2,0]),([8,0,1,2,199,3,4,5],[786,814,807,776,777,803,816,346,805,33,588,782,797,781],[0,2,5,4,3]),([288,0,52,1,2,3,4,5],[776,7,8,328,797,803,583,801,5,777],[0,2,5]),([0,1,53,2,3,4,5],[6,8,801,782,779,754,764,563,685],[4,1,0,3,2])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB8_7Ok : checkNodesBT rtW rtG rtMask rtB8_7Pools rtAutos rtBucket7 8 rtB8_7 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB8_7Mem : ∀ ns ∈ rtB8_7, Impossible rtG 8 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket7Ok rtB8_7Ok
def rtB8_8Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,6,14,18,26,28,29,30,31,33,35,37,38,40,324,337,339,340,344,347,348,356,493,563,574,575,583,586,592,742,754,764,776,777,778,780,782,797,801,803,806,807,810,814,816]
def rtB8_8 : List NodeSpec := [([233,0,1,2,3,4,5],[742,754,0,797,18,563,764,324,356,592],[0,5,1]),([152,0,165,1,2,3,4,5],[776,782,37,586,797,347,38,806,778,40],[0,2,5]),([525,0,1,2,199,3,4,5],[777,339,33,807,340,575,814,816,337,778],[4,5]),([0,1,2,180,3,4,5],[26,797,780,742,806,493,810,563,28,764],[5,0,4,1,2]),([148,0,52,1,2,3,4,5],[776,782,29,344,797,30,583,801,777,31],[0,2,3]),([209,0,1,2,3,4,5],[742,0,782,754,6,339,764,14,574],[4,2,3,0]),([0,162,1,2,3,4,5],[742,776,33,347,583,816,754,806,764,801],[0,4,1,5,2,3]),([0,162,52,1,2,3,4,5],[776,782,801,777,583,348,797,35,803,33],[0,1,2,4]),([219,0,1,2,3,4,5],[742,776,816,33,754,764],[0,2,3,1,4,5])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB8_8Ok : checkNodesBT rtW rtG rtMask rtB8_8Pools rtAutos rtBucket7 8 rtB8_8 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB8_8Mem : ∀ ns ∈ rtB8_8, Impossible rtG 8 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket7Ok rtB8_8Ok
def rtNodes8 : List NodeSpec := rtB8_0 ++ rtB8_1 ++ rtB8_2 ++ rtB8_3 ++ rtB8_4 ++ rtB8_5 ++ rtB8_6 ++ rtB8_7 ++ rtB8_8
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtMem8 : ∀ ns ∈ rtNodes8, Impossible rtG 8 (nodeValsBT rtW ns).toFinset := forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (forall_append (rtB8_0Mem) rtB8_1Mem) rtB8_2Mem) rtB8_3Mem) rtB8_4Mem) rtB8_5Mem) rtB8_6Mem) rtB8_7Mem) rtB8_8Mem
def rtBucket8 : BT (List (List Nat)) := buildBucketsBT rtW rtNodes8
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtBucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible rtG 8 xs.toFinset) rtBucket8 := buildBucketsBT_of_mem rtMem8
def rtB9_0Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,1,2,5,11,40,324,325,329,330,335,346,361,563,564,568,569,572,578,583,588,742,754,782,786,791,797,801,803,807,810,818]
def rtB9_0 : List NodeSpec := [([36,0,1,2,3,4,5],[0,742,324,325,786,563,564,791],[4,0,1,5,2,3]),([98,0,1,2,3,4,5],[818,0,40,324,361,563],[0,4,1,3,2,5]),([38,0,1,2,3,4,5],[742,0,1,782,754,324,329,786,563,568,791,797,807,810],[1,0,2,3,4,5]),([0,1,2,16,3,4,5],[2,330,569],[0,4,2,1,5,3]),([6,0,1,2,3,4,5],[742,0,11,782,324,335,786,563,578,791],[0,1,5,2,4]),([40,0,1,2,3,4,5],[324,742,0,5,782,563,572,791],[0,5,2,1,4,3]),([8,0,1,2,3,4,5],[803,0,324,346,563,588],[0,2,3,4,5,1]),([0,52,1,2,3,4,5],[801,0,324,583],[0,3,4,1,5,2])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB9_0Ok : checkNodesBT rtW rtG rtMask rtB9_0Pools rtAutos rtBucket8 9 rtB9_0 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB9_0Mem : ∀ ns ∈ rtB9_0, Impossible rtG 9 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket8Ok rtB9_0Ok
def rtNodes9 : List NodeSpec := rtB9_0
def rtBucket9 : BT (List (List Nat)) := buildBucketsBT rtW rtNodes9
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtBucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible rtG 9 xs.toFinset) rtBucket9 := buildBucketsBT_of_mem rtB9_0Mem
def rtB10_0Pools : BT (Option BoundPool) := buildPoolsSubBT 10 rtW rtR rtSlices rtPoolSpecs [0,324,563]
def rtB10_0 : List NodeSpec := [([0,1,2,3,4,5],[0,324,563],[0,4,1,5,2,3])]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB10_0Ok : checkNodesBT rtW rtG rtMask rtB10_0Pools rtAutos rtBucket9 10 rtB10_0 = true := by decide +kernel
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtB10_0Mem : ∀ ns ∈ rtB10_0, Impossible rtG 10 (nodeValsBT rtW ns).toFinset := checkNodesBT_mem (by decide) rtPairs rtWOk (buildPoolsSubBT_sound rtSlicesOk) rtAutosOk rtBucket9Ok rtB10_0Ok
def rtNodes10 : List NodeSpec := rtB10_0
def rtBucket10 : BT (List (List Nat)) := buildBucketsBT rtW rtNodes10
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rtBucket10Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible rtG 10 xs.toFinset) rtBucket10 := buildBucketsBT_of_mem rtB10_0Mem
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
lemma rootNBound : Lower rtR rtG 11 := lower_of_forestBT (essPairs := [(0xaaaaaaaaaaaaaaaa,20,21),(0xcccccccccccccccc,20,22),(0xf0f0f0f0f0f0f0f0,17,21),(0xff00ff00ff00ff00,17,25),(0xffff0000ffff0000,5,21),(0xffffffff00000000,5,37)]) (by decide +kernel) rtBucket10Ok (by decide +kernel)

def onWit : List Gate := [⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [1, 3]⟩, ⟨GateOp.and, [0, 2]⟩, ⟨GateOp.or, [8, 7]⟩, ⟨GateOp.and, [2, 1]⟩, ⟨GateOp.and, [9, 5]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.and, [13, 4]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.and, [16, 6]⟩]
theorem onWitBasis : ∀ g ∈ onWit, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [onWit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
def targetFn (x : Fin 6 → Bool) : Bool := Nat.testBit (4007717024 * 2 ^ 32 + 3940548608) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
theorem hEdgeT : ∀ r : Row, targetFn (evalInput r) = (0xeee0e8a0eae00000 : Nat).testBit r.val := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem onWitEvalR : ∀ r : Row, Circuit.eval ⟨onWit, 17⟩ (List.ofFn (evalInput r)) = (0xeee0e8a0eae00000 : Nat).testBit r.val := by decide +kernel
theorem onFinal : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717024 * 2 ^ 32 + 3940548608) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 3940548608) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  rintro s ⟨C, hfan, hsize, heval⟩
  have hlegal : ∀ g ∈ C.gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2 := by
    intro g hg; obtain ⟨ho, hl⟩ := hfan g hg; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ho; exact ⟨ho, hl⟩
  have hwlen : onWit.length ≤ 11 + 1 := by decide
  obtain ⟨gs, out, hgMono, hlen, hev⟩ := replace_of_lower 0xeee0e8a0eae00000 (by decide) (by decide) (by decide) 11 rootNBound onWit 17 hwlen onWitBasis targetFn hEdgeT onWitEvalR C.gates C.output hlegal heval
  refine ⟨⟨gs, out⟩, ?_, by change gs.length ≤ s; exact le_trans hlen hsize, hev⟩
  intro g hg; obtain ⟨ho, hl⟩ := hgMono g hg; refine ⟨?_, hl⟩; rcases ho with h | h <;> simp [h]

end PEqualNP.Outside.L_meta_123230

theorem PEqualNP.Outside.L_meta_123230 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717024 * 2 ^ 32 + 3940548608) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 3940548608) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  exact PEqualNP.Outside.L_meta_123230.onFinal
