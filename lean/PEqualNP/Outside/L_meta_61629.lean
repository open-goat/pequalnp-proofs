import PEqualNP.Defs
import Mathlib.Data.BitVec
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

namespace PEqualNP.Outside.L_meta_61629

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def bigNat_0 : Nat := 2^66-1
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def bigNat_1 : Nat := 2^66

section Live

variable {α : Type} [DecidableEq α]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev W := BitVec 132
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def ops (x y : W) : List W := [x &&& y, x ||| y]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def sep (x : W) : BitVec 66 := x.setWidth 66 &&& ~~~((x >>> 66).setWidth 66)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def cuts (ws : List W) : BitVec 66 := ws.foldr (fun w v => sep w ||| v) 0
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def target : W := (0 : BitVec 66) ++ (-1 : BitVec 66)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def differs (i : Fin 66) (w : W) : Prop :=
  w.getLsbD i.val = true ∧ w.getLsbD (66 + i.val) = false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ops_differs (i : Fin 66) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl
  · simp only [BitVec.getLsbD_and, Bool.and_eq_true, Bool.and_eq_false_iff] at hd
    obtain ⟨⟨ha, hb⟩, hf⟩ := hd
    rcases hf with hf | hf
    · exact .inl ⟨ha, hf⟩
    · exact .inr ⟨hb, hf⟩
  · simp only [BitVec.getLsbD_or, Bool.or_eq_true, Bool.or_eq_false_iff] at hd
    obtain ⟨ht, hfa, hfb⟩ := hd
    rcases ht with ht | ht
    · exact .inl ⟨ht, hfa⟩
    · exact .inr ⟨ht, hfb⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem sep_spec (a : W) (i : Fin 66) : (sep a).getLsbD i.val = true ↔ differs i a := by
  have hi : i.val < 66 := i.isLt
  simp [sep, differs, hi, Nat.add_comm]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem cuts_spec (ws : List W) (i : Fin 66) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih, sep_spec]
    simp

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem cuts_full {g : W} (hg : g = target) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by subst hg; unfold differs; decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 66)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = BitVec.allOnes 132 ∨ z ∈ av

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (Finset.mem_insert_of_mem h))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem or_all (x : W) : x ||| BitVec.allOnes 132 = BitVec.allOnes 132 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_or, BitVec.getElem_allOnes, Bool.or_true]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem all_or (x : W) : BitVec.allOnes 132 ||| x = BitVec.allOnes 132 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_or, BitVec.getElem_allOnes, Bool.true_or]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  rcases hx with rfl | rfl | ha
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]
    exact .inl (.inl rfl)
  · rw [BitVec.allOnes_and]
    exact .inl hy
  rcases hy with rfl | rfl | hb
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]
    exact .inl (.inl rfl)
  · rw [BitVec.and_allOnes]
    exact .inl (.inr (.inr ha))
  by_cases h : x = y
  · subst h
    rw [BitVec.and_self]
    exact .inl (.inr (.inr ha))
  · exact .inr ⟨x, ha, y, hb, h, x &&& y, by simp [basicOps, ops],
      .inr (.inr (Finset.mem_insert_self _ _))⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  rcases hx with rfl | rfl | ha
  · rw [show (0 : W) ||| y = y from BitVec.zero_or]
    exact .inl hy
  · rw [all_or]
    exact .inl (.inr (.inl rfl))
  rcases hy with rfl | rfl | hb
  · rw [show x ||| (0 : W) = x from BitVec.or_zero]
    exact .inl (.inr (.inr ha))
  · rw [or_all]
    exact .inl (.inr (.inl rfl))
  by_cases h : x = y
  · subst h
    rw [BitVec.or_self]
    exact .inl (.inr (.inr ha))
  · exact .inr ⟨x, ha, y, hb, h, x ||| y, by simp [basicOps, ops],
      .inr (.inr (Finset.mem_insert_self _ _))⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def bit (k : Fin 132) (z : W) : Bool := z[k.val]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem read_bit (w : List W) (i : ℕ) (k : Fin 132) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem bit_zero (k : Fin 132) : (0 : W)[k.val] = false := by
  change (0#132)[k.val] = false
  simp

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem bit_ones (k : Fin 132) : (BitVec.allOnes 132)[k.val] = true := by
  rw [BitVec.getElem_allOnes]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def action (w : List W) (g : Gate) : W := match g.op with
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (BitVec.allOnes 132)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 132) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl | rfl <;>
    simp only [step, List.map_cons, List.map_nil, read_bit, List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons, List.foldr_nil, List.all_cons, List.all_nil,
      List.any_cons, List.any_nil, List.map_cons, List.map_nil, id_eq, Bool.and_true,
      Bool.or_false, bit, BitVec.getElem_and, BitVec.getElem_or, bit_zero k, bit_ones k]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) : reachable av (action w g) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl | rfl <;> simp only [action, List.map_nil, List.map_cons,
    List.foldr_nil, List.foldr_cons,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& BitVec.allOnes 132 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inl (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k target) :
    build basicOps target gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = target := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i, hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero | ones | mem
    · exact False.elim ((by decide : target ≠ 0) zero)
    · exact False.elim ((by decide : target ≠ BitVec.allOnes 132) ones)
    · exact mem
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false =
        bit k target := by
      intro k
      simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    change build basicOps target (gs.length + 1) av
    rcases gate_reach w av hw g (hg g (by simp)) with existing | ⟨a, ha, b, hb, ne, new, op, rep⟩
    · exact Or.inl (cont av hw existing)
    · exact Or.inr ⟨a, ha, b, hb, ne, new, op,
        cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def inputs : List W := [40240310247682505979073617004068864,1287689927925840191330355744130203648,19938424690464622317373250231697670143,319014795047433957077972021299277463552,5104236720758943313321339018016181977088,361592937513054404775378252460340543487,681979797332481923428185138700688031744,45365108468903491007872918930335989760,1451860009140191865400852469605642272768,2903720018280383730801704939211284545536]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def cellU : List Nat := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def cellV : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 1, 2, 3, 4, 0, 2, 3, 4, 0, 1, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 1, 2, 3, 4, 0, 2, 3, 4, 0, 1, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 1, 2, 3, 4, 0, 2, 3, 4, 0, 1, 3, 4]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def uOf (k : Fin 132) : Fin 5 := Fin.ofNat 5 (cellU.getD k.val 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def vOf (k : Fin 132) : Fin 5 := Fin.ofNat 5 (cellV.getD k.val 0)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def graph (u v : Fin 5) : Bool := (4260864 : Nat).testBit (5 * u.val + v.val)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem sample_inputs : ∀ k : Fin 132, inputs.map (bit k) = PEqualNP.Represents.oneEach (uOf k) (vOf k) := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem sample_target : ∀ k : Fin 132, graph (uOf k) (vOf k) = bit k target := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem no_rep (s : ℕ) (impossible : build basicOps target s inputs.toFinset → False) :
    ¬ PEqualNP.Represents.RepSizeAtMost graph s := by
  rintro ⟨C, hmono, hsize, hrep⟩
  have hg : ∀ g ∈ C.gates, legal g := by
    intro g hgm
    obtain ⟨hop, hlen⟩ := hmono g hgm
    exact ⟨by simpa using hop, hlen⟩
  have he : ∀ k : Fin 132,
      (C.gates.foldl step (inputs.map (bit k))).getD C.output false = bit k target := by
    intro k
    have h := hrep (uOf k) (vOf k)
    rw [← sample_inputs k, sample_target k] at h
    exact h
  have run := compile C.gates C.output hg inputs inputs.toFinset
    (fun u hu => .inr (.inr (List.mem_toFinset.mpr hu))) he
  have lift : ∀ {a b : ℕ}, a ≤ b → build basicOps target a inputs.toFinset →
      build basicOps target b inputs.toFinset := by
    intro a b h hr
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact impossible (lift hsize run)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def smallStocks : List (List W) := inputs.sublists.filter (fun ws => ws.length ≤ 5)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem smallStocks_no : smallStocks.all (fun ws => decide (cuts ws ≠ -1)) = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem no_build : ¬ build basicOps target 4 inputs.toFinset := by
  intro hb
  classical
  obtain ⟨s,hs,hl⟩ := compress hb
  let ws := inputs.filter (· ∈ s)
  have heq : ws.toFinset = s := by
    ext w
    simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : inputs.Nodup := by decide +kernel
  have hnd2 : ws.Nodup := hnd.filter _
  have hl2 : live basicOps target 4 ws.toFinset := heq.symm ▸ hl
  have hsz := live_card hl2
  rw [List.toFinset_card_of_nodup hnd2] at hsz
  have hcut := cuts_full rfl hl2
  have hm : ws ∈ smallStocks := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_sublists.mpr List.filter_sublist, by simpa using hsz⟩
  have hne : cuts ws ≠ -1 := of_decide_eq_true (List.all_eq_true.mp smallStocks_no ws hm)
  exact hne hcut

end PEqualNP.Outside.L_meta_61629

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_61629 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 4 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 4260864 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hm, _, hs, hr⟩
  exact PEqualNP.Outside.L_meta_61629.no_rep 4 PEqualNP.Outside.L_meta_61629.no_build ⟨C,hm,hs,hr⟩
