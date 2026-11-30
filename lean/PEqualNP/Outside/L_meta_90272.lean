import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_90272_aux

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

theorem build_mono_k {ops : α → α → Finset α} {goal : α} {k₁ k₂ : ℕ} {av : Finset α}
    (hle : k₁ ≤ k₂) (h : build ops goal k₁ av) : build ops goal k₂ av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem build_mono_av {ops : α → α → Finset α} {goal : α} {k : ℕ} {av₁ av₂ : Finset α}
    (hsub : av₁ ⊆ av₂) (h : build ops goal k av₁) : build ops goal k av₂ := by
  induction k generalizing av₁ av₂ with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · exact Or.inl (ih hsub skip)
    · exact Or.inr ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih (Finset.insert_subset_insert z hsub) tail⟩

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

set_option maxRecDepth 100000 in
theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero => exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := fun u hu =>
          (Finset.mem_insert.mp (ht (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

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

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧ ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

def keepChoices {α : Type} (a b : α) (r : List α) : List (List α) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {α : Type} [DecidableEq α] {ws r : List α} {a b : α} {needed : Finset α}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by ext v; simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩; ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩; ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

end Live

section Lists

def subsLe {α : Type} : ℕ → List α → List (List α)
  | _, [] => [[]]
  | 0, _ :: _ => [[]]
  | k + 1, a :: l => subsLe (k + 1) l ++ (subsLe k l).map (a :: ·)

theorem subsLe_complete {α : Type} {l ws : List α} (h : ws.Sublist l) :
    ∀ {k : ℕ}, ws.length ≤ k → ws ∈ subsLe k l := by
  induction h with
  | slnil => intro k _; cases k <;> simp [subsLe]
  | cons a h ih =>
    intro k hk
    cases k with
    | zero =>
      have : _ = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hk)
      subst this; simp [subsLe]
    | succ k => exact List.mem_append_left _ (ih hk)
  | cons_cons a h ih =>
    intro k hk
    cases k with
    | zero => simp at hk
    | succ k =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hk
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih hk, rfl⟩)

theorem countP_disj {α : Type} (p q : α → Bool) (hpq : ∀ z, p z = true → q z = true → False) :
    ∀ l : List α, l.countP p + l.countP q ≤ l.length := by
  intro l
  induction l with
  | nil => simp
  | cons z l ih =>
    simp only [List.countP_cons, List.length_cons]
    have := hpq z
    cases hp : p z <;> cases hq : q z <;> simp_all <;> omega

theorem countP_mem_ge {α : Type} [DecidableEq α] (L l : List α) (hL : L.Nodup) (hsub : ∀ t ∈ L, t ∈ l) :
    L.length ≤ l.countP (fun z => decide (z ∈ L)) := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hL]
  refine le_trans (Finset.card_le_card ?_) (List.toFinset_card_le _)
  intro t ht
  have ht' := List.mem_toFinset.mp ht
  exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hsub t ht', by simpa using ht'⟩)

end Lists

abbrev W := BitVec 32

def mops (a b : W) : List W := [a &&& b, a ||| b]
abbrev bops (a b : W) : Finset W := ((mops a b).filter (fun z => z != 0 && z != ~~~0)).toFinset

theorem bops_swap (a b : W) : bops a b = bops b a := by
  ext z
  simp only [bops, mops, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]

theorem mops_sep (p q : ℕ) (a b z : W) (hz : z ∈ bops a b)
    (hd : z.getLsbD p = false ∧ z.getLsbD q = true) :
    (a.getLsbD p = false ∧ a.getLsbD q = true) ∨ (b.getLsbD p = false ∧ b.getLsbD q = true) := by
  simp only [bops, mops, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz.1 with rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, Bool.and_eq_false_iff, Bool.and_eq_true,
      Bool.or_eq_false_iff, Bool.or_eq_true] at hd <;>
    cases ha : a.getLsbD p <;> cases hb : b.getLsbD p <;> cases ha' : a.getLsbD q <;>
    cases hb' : b.getLsbD q <;> simp_all

def goal : W := 0xfefee8e8
def zerosG : List ℕ := [0, 1, 2, 4, 8, 9, 10, 12, 16, 24]

theorem zerosG_zero : ∀ p ∈ zerosG, goal.getLsbD p = false := by decide

def sepMask (p : ℕ) (ws : List W) : W := ws.foldr (fun w s => (if w.getLsbD p then 0 else w) ||| s) 0

theorem sepMask_bit (p q : ℕ) (ws : List W) :
    (sepMask p ws).getLsbD q = true ↔ ∃ w ∈ ws, w.getLsbD p = false ∧ w.getLsbD q = true := by
  induction ws with
  | nil => simp [sepMask]
  | cons w ws ih =>
    change ((if w.getLsbD p then 0 else w) ||| sepMask p ws).getLsbD q = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    cases h : w.getLsbD p <;> simp [h]

def coverB (ws : List W) : Bool := zerosG.all (fun p => (sepMask p ws &&& goal) == goal)

theorem cover_of_live {k : ℕ} {ws : List W} (h : live bops goal k ws.toFinset) : coverB ws = true := by
  apply List.all_eq_true.mpr; intro p hp
  apply beq_iff_eq.mpr; apply BitVec.eq_of_getLsbD_eq; intro q hq
  rw [BitVec.getLsbD_and]
  cases hg : goal.getLsbD q with
  | false => simp
  | true =>
    obtain ⟨w, hw, hdw⟩ := live_separates (fun u : W => u.getLsbD p = false ∧ u.getLsbD q = true)
      ⟨zerosG_zero p hp, hg⟩ (mops_sep p q) h
    rw [(sepMask_bit p q ws).mpr ⟨w, List.mem_toFinset.mp hw, hdw⟩]; rfl

def deadB : ℕ → List W → Bool
  | 0, ws => !ws.contains goal
  | k + 1, ws => !ws.contains goal && (!coverB ws || decide (k + 2 < ws.length) ||
      (pairs ws).all (fun (a, b, r) => (mops a b).all (fun z =>
        z == 0 || z == ~~~0 || ws.contains z || (keepChoices a b r).all (fun kept => deadB k (z :: kept)))))

theorem deadB_sound : ∀ (k : ℕ) (ws : List W), ws.Nodup → deadB k ws = true →
    ¬ live bops goal k ws.toFinset := by
  intro k
  induction k with
  | zero =>
    intro ws _ hd hl
    change ws.toFinset = {goal} at hl
    have : goal ∈ ws := List.mem_toFinset.mp (hl ▸ Finset.mem_singleton_self goal)
    simp [deadB, this] at hd
  | succ k ih =>
    intro ws hnd hd hl
    simp only [deadB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, Bool.or_eq_true, decide_eq_true_eq] at hd
    obtain ⟨hng, hd⟩ := hd
    have hcov : coverB ws = true := cover_of_live hl
    have hcard := live_card hl
    rw [List.toFinset_card_of_nodup hnd] at hcard
    rcases hd with (hc | hc) | hall
    · rw [hcov] at hc; exact Bool.noConfusion hc
    · omega
    rcases first_live hl with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs_eq, tail⟩
    · exact hng (List.mem_toFinset.mp (done.symm ▸ Finset.mem_singleton_self _))
    obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    have check_pair {a b : W} (hpair : (a, b, r) ∈ pairs ws)
        (perm : ws.Perm (a :: b :: r))
        (hset : ws.toFinset = insert a (insert b needed))
        (hop : z ∈ bops a b) : False := by
      obtain ⟨kept, hkept, hnk, hfin⟩ := recover_kept perm hnd hset
      have hznew : z ∉ kept := by
        intro hu; apply hout; rw [hset]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
      have hndc : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
      have htail : live bops goal k (z :: kept).toFinset := by simpa [hfin] using tail
      have hstep := List.all_eq_true.mp hall (a, b, r) hpair
      simp only [bops, List.mem_toFinset, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hop
      have hw := List.all_eq_true.mp hstep z hop.1
      have hzw : z ∉ ws := fun hm => hout (List.mem_toFinset.mpr hm)
      simp only [Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq,
        hop.2.1, hop.2.2, hzw, false_or, List.all_eq_true] at hw
      exact ih (z :: kept) hndc (hw kept hkept) htail
    rcases hm with direct | swap
    · exact check_pair direct hp hs_eq hz
    · exact check_pair swap (hp.trans (.swap _ _ _)) (by rw [hs_eq, Finset.insert_comm]) (bops_swap a b ▸ hz)

def A0list : List W := [0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000,
  0x88888888, 0xeeeeeeee, 0xff000000, 0xffffff00, 0xf0f0f000, 0xfffffff0, 0xf0000000, 0xfff0f000,
  0xeeeeeee0, 0xfffffffe, 0x88808000, 0xfff8f888, 0x80000000, 0xf8808000, 0xeee8e880, 0xfffefee8,
  0xe8808000, 0xfee8e880]

theorem A0_nodup : A0list.Nodup := by decide

def others : List W := [0xaaaaaaaa, 0xcccccccc, 0xff00ff00,
  0x88888888, 0xeeeeeeee, 0xff000000, 0xffffff00, 0xf0f0f000, 0xfffffff0, 0xf0000000, 0xfff0f000,
  0xeeeeeee0, 0xfffffffe, 0x88808000, 0xfff8f888, 0x80000000, 0xf8808000, 0xeee8e880, 0xfffefee8,
  0xe8808000, 0xfee8e880]
def x2 : W := 0xf0f0f0f0
def x4 : W := 0xffff0000

theorem A0_f1 : A0list.all (fun w => !(!w.getLsbD 9 && w.getLsbD 5) || w == x2) = true := by decide +kernel
theorem A0_f2 : A0list.all (fun w => !(!w.getLsbD 9 && w.getLsbD 17) || w == x4) = true := by decide +kernel
theorem A0_f3 : A0list.all (fun w => w == x2 || w == x4 || others.contains w) = true := by decide +kernel
theorem A0_facts : (∀ w ∈ A0list, w.getLsbD 9 = false ∧ w.getLsbD 5 = true → w = x2) ∧
    (∀ w ∈ A0list, w.getLsbD 9 = false ∧ w.getLsbD 17 = true → w = x4) ∧
    (∀ w ∈ A0list, w = x2 ∨ w = x4 ∨ w ∈ others) ∧ others.Nodup ∧ x2 ∉ others ∧ x4 ∉ others ∧ x2 ≠ x4 ∧
    goal.getLsbD 9 = false ∧ goal.getLsbD 5 = true ∧ goal.getLsbD 17 = true := by
  refine ⟨fun w hw hd => ?_, fun w hw hd => ?_, fun w hw => ?_, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩
  · have h := List.all_eq_true.mp A0_f1 w hw
    simp only [hd.1, hd.2, Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_or, beq_iff_eq] at h
    exact h
  · have h := List.all_eq_true.mp A0_f2 w hw
    simp only [hd.1, hd.2, Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_or, beq_iff_eq] at h
    exact h
  · have h := List.all_eq_true.mp A0_f3 w hw
    simpa only [Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq, or_assoc] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_dead : (subsLe 3 others).all (fun r => deadB 4 (x2 :: x4 :: r)) = true := by decide +kernel

theorem no_build : ¬ build bops goal 4 A0list.toFinset := by
  intro hb
  obtain ⟨s, hs, hl⟩ := compress hb
  obtain ⟨f1, f2, f3, hond, h2o, h4o, h24, g9, g5, g17⟩ := A0_facts
  have hx2 : x2 ∈ s := by
    obtain ⟨w, hw, hd⟩ := live_separates (fun u : W => u.getLsbD 9 = false ∧ u.getLsbD 5 = true)
      ⟨g9, g5⟩ (mops_sep 9 5) hl
    exact (f1 w (List.mem_toFinset.mp (hs hw)) hd) ▸ hw
  have hx4 : x4 ∈ s := by
    obtain ⟨w, hw, hd⟩ := live_separates (fun u : W => u.getLsbD 9 = false ∧ u.getLsbD 17 = true)
      ⟨g9, g17⟩ (mops_sep 9 17) hl
    exact (f2 w (List.mem_toFinset.mp (hs hw)) hd) ▸ hw
  let r := others.filter (fun w => decide (w ∈ s))
  let ws := x2 :: x4 :: r
  have heq : ws.toFinset = s := by
    ext w
    simp only [ws, r, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · rintro (rfl | rfl | ⟨_, h⟩)
      · exact hx2
      · exact hx4
      · exact h
    · intro hw
      rcases f3 w (List.mem_toFinset.mp (hs hw)) with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨h, hw⟩)
  have hnd : ws.Nodup := by
    simp only [ws, List.nodup_cons, List.mem_cons, not_or]
    refine ⟨⟨h24, fun h => h2o (List.mem_of_mem_filter h)⟩, fun h => h4o (List.mem_of_mem_filter h),
      hond.filter _⟩
  rw [← heq] at hl
  have hlen : r.length ≤ 3 := by
    have := live_card hl
    rw [List.toFinset_card_of_nodup hnd] at this
    simp only [ws, List.length_cons] at this
    omega
  have hmem : r ∈ subsLe 3 others := subsLe_complete List.filter_sublist hlen
  exact deadB_sound 4 ws hnd (List.all_eq_true.mp all_dead r hmem) hl

open PEqualNP.CircuitLowerBounds

def holds (av : Finset W) (z : W) : Prop := z = 0 ∨ z = ~~~0 ∨ z ∈ av

theorem holds_mono {av av' : Finset W} {z : W} (hs : av ⊆ av') (h : holds av z) : holds av' z := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (hs h))

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bops a b

theorem op_reach {av : Finset W} {a b z : W} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b)
    (hz : z ∈ mops a b) : reachable av z := by
  by_cases h0 : z = 0
  · exact .inl (.inl h0)
  by_cases h1 : z = ~~~0
  · exact .inl (.inr (.inl h1))
  refine .inr ⟨a, ha, b, hb, hab, ?_⟩
  simp only [bops, List.mem_toFinset, List.mem_filter, Bool.and_eq_true, bne_iff_ne]
  exact ⟨hz, h0, h1⟩

theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have oldx := hx
  rcases hx with rfl | rfl | ha
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl (.inl rfl)
  · change reachable av (BitVec.allOnes 32 &&& y); rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl | rfl | hb
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl (.inl rfl)
  · change reachable av (x &&& BitVec.allOnes 32); rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : x = y
  · subst h; rw [BitVec.and_self]; exact .inl oldx
  exact op_reach ha hb h (by simp [mops])

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  have oldx := hx
  rcases hx with rfl | rfl | ha
  · rw [show (0 : W) ||| y = y from BitVec.zero_or]; exact .inl hy
  · change reachable av (BitVec.allOnes 32 ||| y); rw [BitVec.allOnes_or]; exact .inl (.inr (.inl rfl))
  rcases hy with rfl | rfl | hb
  · rw [show x ||| (0 : W) = x from BitVec.or_zero]; exact .inl oldx
  · change reachable av (x ||| BitVec.allOnes 32); rw [BitVec.or_allOnes]; exact .inl (.inr (.inl rfl))
  by_cases h : x = y
  · subst h; rw [BitVec.or_self]; exact .inl oldx
  exact op_reach ha hb h (by simp [mops])

def bitW (k : Fin 32) (z : W) : Bool := z[k.val]
def stepB (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem read_bit (w : List W) (i : ℕ) (k : Fin 32) :
    (w.map (bitW k)).getD i false = bitW k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (Nat.le_of_not_gt h), bitW]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 32) :
    stepB (w.map (bitW k)) g = (w ++ [action w g]).map (bitW k) := by
  obtain ⟨op, args⟩ := g; obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or at hop; change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by simp
  all_goals rcases hop with rfl | rfl <;>
    simp only [stepB, List.map_cons, List.map_nil, read_bit, List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons, List.foldr_nil,
      List.all_cons, List.all_nil, List.any_cons, List.any_nil, List.map_cons, List.map_nil, id_eq,
      Bool.and_true, Bool.or_false, bitW, BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not,
      bit0, Bool.not_false]

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]; exact .inl rfl

theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) : reachable av (action w g) := by
  obtain ⟨op, args⟩ := g; obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or at hop; change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl | rfl <;> simp only [
    action, List.map_nil, List.map_cons, List.foldr_nil, List.foldr_cons,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inl (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

def wv (gs : List Gate) (w : List W) : List W := gs.foldl (fun w g => w ++ [action w g]) w

def gv : List Gate → List W → List W
  | [], _ => []
  | g :: gs, w => action w g :: gv gs (w ++ [action w g])

theorem wv_eq : ∀ (gs : List Gate) (w : List W), wv gs w = w ++ gv gs w
  | [], w => by simp [wv, gv]
  | g :: gs, w => by
    change wv gs (w ++ [action w g]) = _
    rw [wv_eq gs, gv]; simp

theorem gv_length : ∀ (gs : List Gate) (w : List W), (gv gs w).length = gs.length
  | [], _ => rfl
  | g :: gs, w => by simp [gv, gv_length gs]

theorem sim (k : Fin 32) : ∀ (gs : List Gate) (w : List W), (∀ g ∈ gs, legal g) →
    gs.foldl stepB (w.map (bitW k)) = (wv gs w).map (bitW k)
  | [], _, _ => rfl
  | g :: gs, w, hg => by
    change gs.foldl stepB (stepB (w.map (bitW k)) g) = (wv gs (w ++ [action w g])).map (bitW k)
    rw [action_spec w g (hg g (by simp)), sim k gs _ (fun t ht => hg t (by simp [ht]))]

theorem compile (A0 : Finset W) (t : W) (ht0 : t ≠ 0) (ht1 : t ≠ ~~~0) :
    ∀ (gs : List Gate) (w : List W) (av : Finset W), (∀ g ∈ gs, legal g) → A0 ⊆ av →
      (∀ u ∈ w, holds av u) → t ∈ wv gs w →
      build bops t ((gv gs w).countP (fun z => decide (z ∉ A0))) av
  | [], w, av, _, _, hw, ht => by
    rcases hw t ht with h | h | h
    · exact (ht0 h).elim
    · exact (ht1 h).elim
    · exact h
  | g :: gs, w, av, hg, hA, hw, ht => by
    have hz := gate_reach w av hw g (hg g (by simp))
    have hg' : ∀ g ∈ gs, legal g := fun t ht => hg t (by simp [ht])
    simp only [gv, List.countP_cons]
    by_cases hold : holds av (action w g)
    · have := compile A0 t ht0 ht1 gs (w ++ [action w g]) av hg' hA
        (by intro u hu; rcases List.mem_append.mp hu with hu | hu
            · exact hw u hu
            · exact (List.mem_singleton.mp hu) ▸ hold) ht
      exact build_mono_k (by omega) this
    · rcases hz with h | ⟨a, ha, b, hb, hab, hop⟩
      · exact (hold h).elim
      have hnot : action w g ∉ A0 := fun hm => hold (.inr (.inr (hA hm)))
      have := compile A0 t ht0 ht1 gs (w ++ [action w g]) (insert (action w g) av) hg'
        (hA.trans (Finset.subset_insert _ _))
        (by intro u hu; rcases List.mem_append.mp hu with hu | hu
            · exact holds_mono (Finset.subset_insert _ _) (hw u hu)
            · exact (List.mem_singleton.mp hu) ▸ (.inr (.inr (Finset.mem_insert_self _ _)))) ht
      simp only [hnot, decide_true, ite_true]
      exact Or.inr ⟨a, ha, b, hb, hab, action w g, hop, this⟩

def rows5 : List W := [0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000]

def Tv : List W := [0x88888888, 0xeeeeeeee, 0xff000000, 0xffffff00, 0xf0f0f000, 0xfffffff0, 0xf0000000,
  0xfff0f000, 0xeeeeeee0, 0xfffffffe, 0x88808000, 0xfff8f888, 0x80000000, 0xf8808000, 0xeee8e880,
  0xfffefee8, 0xe8808000, 0xfee8e880, 0xfefee8e8]

def T18 : List W := Tv.take 18

theorem sample_ok : ∀ k : Fin 32, ∀ j : Fin 19,
    Nat.testBit ([2290649224, 4008636142, 4278190080, 4294967040, 4042321920, 4294967280, 4026531840, 4293980160, 4008636128, 4294967294, 2290122752, 4294506632, 2147483648, 4169170944, 4008241280, 4294901480, 3900735488, 4276676736, 4278118632].getD (j : ℕ) 0)
      (Finset.sum Finset.univ (fun i : Fin 5 => if (rows5.getD i.val 0)[k.val] = true then 2 ^ (i : ℕ) else 0))
    = (Tv.getD j 0)[k.val] := by decide +kernel

theorem facts1 : A0list = rows5 ++ T18 := by decide
theorem facts2 : Tv.getD 18 0 = goal := by decide
theorem facts3 : T18.Nodup := by decide
theorem facts4 : T18.length = 18 := by decide
theorem facts5b : T18.all (fun t => !rows5.contains t) = true := by decide +kernel
theorem facts5 : ∀ t ∈ T18, t ∉ rows5 := by
  intro t ht hr
  have h := List.all_eq_true.mp facts5b t ht
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
  exact h hr
theorem facts6 : ∀ j : Fin 19, Tv.getD j 0 ≠ 0 := by decide
theorem facts7 : goal ≠ 0 ∧ goal ≠ ~~~0 := by decide
theorem facts8 : ∀ j : Fin 18, Tv.getD j 0 = T18.getD j 0 := by decide
theorem facts : A0list = rows5 ++ T18 ∧ Tv.getD 18 0 = goal ∧ T18.Nodup ∧ T18.length = 18 ∧
    (∀ t ∈ T18, t ∉ rows5) ∧ (∀ j : Fin 19, Tv.getD j 0 ≠ 0) ∧ goal ≠ 0 ∧ goal ≠ ~~~0 ∧
    (∀ j : Fin 18, Tv.getD j 0 = T18.getD j 0) :=
  ⟨facts1, facts2, facts3, facts4, facts5, facts6, facts7.1, facts7.2, facts8⟩

theorem getD_mem {l : List W} {i : ℕ} (h : l.getD i 0 ≠ 0) : l.getD i 0 ∈ l := by
  by_cases hi : i < l.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · exact (h (List.getD_eq_default _ _ (Nat.le_of_not_gt hi))).elim

end PEqualNP.Outside.L_meta_90272_aux

open PEqualNP.Outside.L_meta_90272_aux in
theorem PEqualNP.Outside.L_meta_90272 : (∀ f : Fin 19 → (Fin 5 → Bool) → Bool, (∀ (j : Fin 19) (x : Fin 5 → Bool), f j x = Nat.testBit ([2290649224, 4008636142, 4278190080, 4294967040, 4042321920, 4294967280, 4026531840, 4293980160, 4008636128, 4294967294, 2290122752, 4294506632, 2147483648, 4169170944, 4008241280, 4294901480, 3900735488, 4276676736, 4278118632].getD (j : ℕ) 0) (Finset.sum Finset.univ (fun i : Fin 5 => if x i = true then 2 ^ (i : ℕ) else 0))) → ¬ ∃ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin 19 → ℕ), gates.length ≤ 22 ∧ (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ (∀ (j : Fin 19) (x : Fin 5 → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out j⟩ (List.ofFn x) = f j x)) := by
  intro f hf ⟨gates, out, hlen, hleg, hev⟩
  obtain ⟨hA0, hgoal, hnd18, hlen18, hnotin, hnz, hg0, hg1, hT18⟩ := facts
  have hleg' : ∀ g ∈ gates, legal g := hleg
  have hwire : ∀ j : Fin 19, (wv gates rows5).getD (out j) 0 = Tv.getD j 0 := by
    intro j
    apply BitVec.eq_of_getElem_eq; intro i hi
    let k : Fin 32 := ⟨i, hi⟩
    let x (m : Fin 5) : Bool := bitW k (rows5.getD m.val 0)
    have same : List.ofFn x = rows5.map (bitW k) := by
      apply List.ext_getElem
      · simp [rows5]
      · intro m hm hj
        have hlt : m < rows5.length := by simpa using hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    have h1 := hev j x
    rw [hf j x] at h1
    have h2 := sample_ok k j
    change PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out j⟩ (List.ofFn x) = _ at h1
    unfold PEqualNP.CircuitLowerBounds.Circuit.eval PEqualNP.CircuitLowerBounds.Circuit.wires at h1
    rw [same] at h1
    change (gates.foldl stepB (rows5.map (bitW k))).getD (out j) false = _ at h1
    rw [sim k gates rows5 hleg', read_bit] at h1
    exact h1.trans h2
  have hmemT : ∀ t ∈ T18, t ∈ gv gates rows5 := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    have hj18 : j < 18 := hlen18 ▸ hj
    have h1 := hwire ⟨j, by omega⟩
    have h2 := hT18 ⟨j, hj18⟩
    simp only [Fin.val_mk] at h1 h2
    have he : (wv gates rows5).getD (out ⟨j, by omega⟩) 0 = T18[j] :=
      h1.trans (h2.trans (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl))
    have hz : (wv gates rows5).getD (out ⟨j, by omega⟩) 0 ≠ 0 := by rw [hwire]; exact hnz _
    have hm := getD_mem hz
    rw [he, wv_eq] at hm
    rcases List.mem_append.mp hm with h | h
    · exact (hnotin _ (List.getElem_mem hj) h).elim
    · exact h
  have hgoal_mem : goal ∈ wv gates rows5 := by
    have := getD_mem (l := wv gates rows5) (i := out 18) (by rw [hwire]; exact hnz _)
    have hg' : Tv.getD ((18 : Fin 19) : ℕ) 0 = goal := hgoal
    rwa [hwire, hg'] at this
  have hrun := compile A0list.toFinset goal hg0 hg1 gates rows5 A0list.toFinset hleg' (subset_refl _)
    (fun u hu => .inr (.inr (List.mem_toFinset.mpr (hA0 ▸ List.mem_append_left _ hu)))) hgoal_mem
  have hcnt := countP_disj (fun z => decide (z ∉ A0list.toFinset)) (fun z => decide (z ∈ T18))
    (by
      intro z h1 h2
      simp only [decide_eq_true_eq] at h1 h2
      exact h1 (List.mem_toFinset.mpr (hA0 ▸ List.mem_append_right _ h2))) (gv gates rows5)
  have hge := countP_mem_ge T18 (gv gates rows5) hnd18 hmemT
  rw [gv_length] at hcnt
  exact no_build (build_mono_k (by omega) hrun)
