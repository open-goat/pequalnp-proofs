import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93664_aux
namespace CoreSigned


section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

set_option maxRecDepth 100000 in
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

set_option maxRecDepth 100000 in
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

set_option maxRecDepth 100000 in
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

set_option maxRecDepth 100000 in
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

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

set_option maxRecDepth 100000 in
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

set_option maxRecDepth 100000 in
theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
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

def F (x : Fin 6 → Bool) : Bool := (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 3) || (x 1 && x 5) || (x 2 && x 3) || (x 2 && x 4)

end CoreSigned

namespace SignedProjection
variable {α β : Type} [DecidableEq α] [DecidableEq β] [Zero β]

def avail (pin : α → β) (S : Finset α) := (S.image pin).erase 0
def lost (pin : α → β) (S : Finset α) := (S.filter fun x => pin x = 0).card

theorem avail_mem (pin : α → β) {S : Finset α} {x : β} :
    x ∈ avail pin S ↔ x ≠ 0 ∧ ∃ a ∈ S, pin a = x := by simp [avail]

theorem avail_mono (pin : α → β) {S T : Finset α} (h : S ⊆ T) : avail pin S ⊆ avail pin T := by
  intro y hy
  obtain ⟨hn,x,hx,rfl⟩ := (avail_mem pin).mp hy
  exact (avail_mem pin).mpr ⟨hn,x,h hx,rfl⟩

theorem avail_cases (pin : α → β) {S : Finset α} {c : α} {x : β} (h : x ∈ avail pin (insert c S)) :
    x = pin c ∨ x ∈ avail pin S := by
  obtain ⟨hn,y,hy,rfl⟩ := (avail_mem pin).mp h
  rcases Finset.mem_insert.mp hy with rfl|hy
  · exact Or.inl rfl
  · exact Or.inr ((avail_mem pin).mpr ⟨hn,y,hy,rfl⟩)

theorem lost_insert (pin : α → β) (c : α) (S : Finset α) :
    lost pin (insert c S) = lost pin S + (if pin c = 0 ∧ c ∉ S then 1 else 0) := by
  by_cases mem : c ∈ S
  · rw [Finset.insert_eq_of_mem mem,ite_eq_right (fun q => q.2 mem),Nat.add_zero]
  · by_cases h : pin c = 0
    · rw [ite_eq_left ⟨h,mem⟩]
      unfold lost
      rw [Finset.filter_insert,ite_eq_left h,Finset.card_insert_of_notMem]
      exact fun q => mem (Finset.mem_filter.mp q).1
    · rw [ite_eq_right (fun q => h q.1),Nat.add_zero]
      unfold lost
      rw [Finset.filter_insert,ite_eq_right h]

theorem projected (pin : α → β) (ops : α → α → Finset α) (ops2 : β → β → Finset β) (goal : α)
    (hgoal : pin goal ≠ 0)
    (maps : ∀ {a b c}, c ∈ ops a b → pin c ∈ ops2 (pin a) (pin b))
    (idA : ∀ {a b c}, c ∈ ops2 a b → a = 0 → c = 0 ∨ c = b)
    (idB : ∀ {a b c}, c ∈ ops2 a b → b = 0 → c = 0 ∨ c = a)
    (idS : ∀ {a b c}, c ∈ ops2 a b → a = b → c = 0 ∨ c = b)
    {k : Nat} {S : Finset α} (h : CoreSigned.live ops goal k S) :
    ∃ j, j + lost pin S ≤ k ∧ ∃ T ⊆ avail pin S, CoreSigned.live ops2 (pin goal) j T := by
  induction k generalizing S with
  | zero =>
    change S = {goal} at h
    subst S
    exact ⟨0,by simp [lost,hgoal],{(pin goal)},by simp [avail,hgoal],rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a,_,b,_,ne,c,op,fresh,U,rfl,tail⟩
    · obtain ⟨j,hj,ws,sub,hws⟩ := ih skip
      exact ⟨j,by omega,ws,sub,hws⟩
    let prev := insert a (insert b U)
    have cnew : c ∉ U := fun h => fresh (by simp [h])
    have repr := maps op
    obtain ⟨j,limit,T,sub,path⟩ := ih tail
    have both (ha : pin a = 0) (hb : pin b = 0) : pin c = 0 := by
      exact (idA repr ha).elim id (fun e => e.trans hb)
    have skipcost : lost pin prev ≤ lost pin (insert c U) + 1 := by
      simp only [prev,lost_insert]
      split_ifs <;> grind
    have liftU : avail pin U ⊆ avail pin prev := avail_mono pin (by intro u hu; simp [prev,hu])
    by_cases useful : pin c ∈ T ∧ pin c ∉ avail pin prev
    · have nz := ((avail_mem pin).mp (sub useful.1)).1
      have df (v : α) (hv : v ∈ prev) : pin c ≠ pin v := by
        intro e
        exact useful.2 ((avail_mem pin).mpr ⟨nz,v,hv,e.symm⟩)
      have da := df a (by simp [prev])
      have db := df b (by simp [prev])
      have ha : pin a ≠ 0 := fun e => (idA repr e).elim nz db
      have hb : pin b ≠ 0 := fun e => (idB repr e).elim nz da
      have distinct : pin a ≠ pin b := fun e => (idS repr e).elim nz db
      have vcost : lost pin prev ≤ lost pin (insert c U) := by
        simp only [prev,lost_insert]
        split_ifs <;> grind
      let V := T.erase (pin c)
      have old (v : β) (hv : v ∈ V) : v ∈ avail pin U :=
        (avail_cases pin (sub (Finset.mem_erase.mp hv).2)).resolve_left (Finset.mem_erase.mp hv).1
      let B := insert (pin a) (insert (pin b) V)
      refine ⟨j+1,by change j+1+lost pin prev ≤ k+1; omega,B,?_,Or.inr ?_⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl|hv
        · exact (avail_mem pin).mpr ⟨ha,a,by simp,rfl⟩
        rcases Finset.mem_insert.mp hv with rfl|hv
        · exact (avail_mem pin).mpr ⟨hb,b,by simp,rfl⟩
        exact liftU (old _ hv)
      · refine ⟨pin a,by simp [B],pin b,by simp [B],distinct,pin c,?_,?_,V,rfl,?_⟩
        · exact repr
        · simp [B,V,da,db]
        · rwa [show insert (pin c) V = T from Finset.insert_erase useful.1]
    · refine ⟨j,by change j+lost pin prev ≤ k+1; omega,T,?_,path⟩
      intro v hv
      rcases avail_cases pin (sub hv) with rfl|old
      · by_contra miss
        exact useful ⟨hv,miss⟩
      · exact liftU old


end SignedProjection

namespace SignedProjection
variable {n : Nat}

def signedOps (a b : BitVec n) := [a &&& b, a ||| b, a &&& ~~~b, b &&& ~~~a].toFinset

theorem zero_left {a b c : BitVec n} (h : c ∈ signedOps a b) (eq : a = 0) : c = 0 ∨ c = b := by
  subst a
  simpa [signedOps,or_comm] using h

theorem zero_right {a b c : BitVec n} (h : c ∈ signedOps a b) (eq : b = 0) : c = 0 ∨ c = a := by
  subst b
  simpa [signedOps,or_comm] using h

theorem equal_inputs {a b c : BitVec n} (h : c ∈ signedOps a b) (eq : a = b) : c = 0 ∨ c = b := by
  subst a
  simpa [signedOps,or_comm] using h

def signedPin (mask : BitVec n) (base : Fin n) (x : BitVec n) : BitVec n :=
  (if x[base.val] then ~~~x else x) &&& mask

theorem masked_ops (m : BitVec n) {a b c : BitVec n} (h : c ∈ signedOps a b) :
    c &&& m ∈ signedOps (a &&& m) (b &&& m) := by
  simp only [signedOps,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at *
  rcases h with rfl|rfl|rfl|rfl
  · left; ext i h; simp [Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]
  · right;left; ext i h; simp only [BitVec.getElem_or,BitVec.getElem_and]; cases a[i] <;> cases b[i] <;> simp
  · right;right;left; ext i h
    simp only [BitVec.getElem_and,BitVec.getElem_not]
    cases a[i] <;> cases b[i] <;> cases m[i] <;> decide
  · right;right;right; ext i h
    simp only [BitVec.getElem_and,BitVec.getElem_not]
    cases a[i] <;> cases b[i] <;> cases m[i] <;> decide

def polarity (b : Bool) (x : BitVec n) := if b then ~~~x else x

theorem polarity_ops (i : Fin n) {a b c : BitVec n} (h : c ∈ signedOps a b) :
    polarity (c[i.val]) c ∈ signedOps (polarity (a[i.val]) a) (polarity (b[i.val]) b) := by
  simp only [signedOps,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at *
  rcases h with rfl|rfl|rfl|rfl <;>
    simp only [BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not] <;>
    cases a[i.val] <;> cases b[i.val] <;>
    simp [polarity,BitVec.not_and,BitVec.not_or,BitVec.and_comm,BitVec.or_comm]

theorem signedPin_ops (m : BitVec n) (i : Fin n) {a b c : BitVec n} (h : c ∈ signedOps a b) :
    signedPin m i c ∈ signedOps (signedPin m i a) (signedPin m i b) :=
  masked_ops m (polarity_ops i h)

theorem live_build {α : Type} [DecidableEq α] {ops : α → α → Finset α} {goal : α}
    {k : Nat} {S V : Finset α} (h : CoreSigned.live ops goal k S) (sub : S ⊆ V) :
    CoreSigned.build ops goal k V := by
  induction k generalizing S V with
  | zero => change S = {goal} at h; subst S; exact sub (Finset.mem_singleton_self _)
  | succ k ih =>
    rcases h with skip|⟨a,ha,b,hb,ne,c,opc,_,rest,eq,tail⟩
    · exact Or.inl (ih skip sub)
    · refine Or.inr ⟨a,sub ha,b,sub hb,ne,c,opc,ih tail ?_⟩
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl|hr
      · simp
      · exact Finset.mem_insert_of_mem (sub (eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr)))

end SignedProjection

namespace SignedProjection
variable {α : Type} [DecidableEq α]

def generated (ops : α → α → Finset α) (stock : Finset α) : List (α × α × α) → Finset α → Prop
  | [], result => stock = result
  | (a,b,w) :: rest, result =>
    a ∈ stock ∧ b ∈ stock ∧ a ≠ b ∧ w ∈ ops a b ∧ generated ops (insert w stock) rest result

theorem extend_generated {ops : α → α → Finset α} {goal : α} {stock result : Finset α}
    {recipe : List (α × α × α)} {k : ℕ}
    (h : generated ops stock recipe result) (tail : CoreSigned.build ops goal k result) :
    CoreSigned.build ops goal (k + recipe.length) stock := by
  induction recipe generalizing stock with
  | nil => change stock = result at h; simpa [h] using tail
  | cons step rest ih =>
    obtain ⟨a,b,w⟩ := step
    rcases h with ⟨ha,hb,hn,ho,hrest⟩
    change CoreSigned.build ops goal (k+rest.length+1) stock
    exact Or.inr ⟨a,ha,b,hb,hn,w,ho,ih hrest⟩

theorem pad_build {ops : α → α → Finset α} {goal : α} {S : Finset α} {a b : Nat}
    (le : a ≤ b) (ha : CoreSigned.build ops goal a S) : CoreSigned.build ops goal b S := by
  induction le with
  | refl => exact ha
  | step _ ih => exact Or.inl ih

end SignedProjection

namespace SignedProjection
variable {n : Nat}

theorem exclude_cut (m : BitVec n) (i : Fin n) (goal : BitVec n) (k cap : ℕ)
    (S A U : Finset (BitVec n)) (recipes : List (BitVec n × BitVec n × BitVec n))
    (nonzero : signedPin m i goal ≠ 0)
    (bound : ¬ CoreSigned.build signedOps (signedPin m i goal) cap A)
    (regen : generated signedOps A recipes U) (sub : avail (signedPin m i) S ⊆ U)
    (budget : recipes.length + k ≤ cap + lost (signedPin m i) S) :
    ¬ CoreSigned.live signedOps goal k S := by
  intro h
  obtain ⟨j, hj, T, ht, path⟩ := projected (signedPin m i) signedOps signedOps goal nonzero
    (signedPin_ops m i) zero_left zero_right equal_inputs h
  have localRun := live_build path (ht.trans sub)
  exact bound (pad_build (by omega) (extend_generated regen localRun))

end SignedProjection

namespace SignedProjection
open CoreSigned (live build first_live live_card pairs pick_two live_separates)

abbrev Word := BitVec 64
def signedList (a b : Word) := [a &&& b, a ||| b, a &&& ~~~b, b &&& ~~~a]
theorem ops_swap (a b : Word) : signedOps a b = signedOps b a := by
  ext z
  simp only [signedOps, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto
def keepChoices (a b : Word) (r : List Word) : List (List Word) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List Word} {a b : Word} {needed : Finset Word}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : Word} {ws : List Word} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def insertW (v : Word) : List Word → List Word
  | [] => [v]
  | x :: xs => if v ≤ x then v :: x :: xs else x :: insertW v xs

def ordered (ws : List Word) := ws.foldr insertW []

theorem insertW_perm (v : Word) (ws : List Word) : (insertW v ws).Perm (v :: ws) := by
  induction ws with
  | nil => exact .refl _
  | cons x xs ih =>
    simp only [insertW]
    split
    · exact .refl _
    · exact (ih.cons x).trans (.swap _ _ _)

theorem ordered_perm (ws : List Word) : (ordered ws).Perm ws := by
  induction ws with
  | nil => exact .refl _
  | cons x xs ih => exact (insertW_perm x (ordered xs)).trans (ih.cons x)

theorem perm_set {u v : List Word} (p : u.Perm v) : u.toFinset = v.toFinset := by
  ext a
  simpa only [List.mem_toFinset] using (p.mem_iff : a ∈ u ↔ a ∈ v)


def children (k : Nat) (ws : List Word) : List (List Word) :=
  (pairs ws).flatMap fun (a,b,r) => (signedList a b).flatMap fun z =>
    if z ∈ ws then [] else
      (keepChoices a b r).filterMap fun kept =>
        if kept.length ≤ k then some (ordered (z :: kept)) else none

theorem zero_prune {goal : Word} (nz : goal ≠ 0) {k : Nat} {S : Finset Word}
    (h : live signedOps goal k S) : ∃ j ≤ k, ∃ T ⊆ S.erase 0, live signedOps goal j T := by
  obtain ⟨j,le,T,sub,path⟩ := projected id signedOps signedOps goal nz (fun q => q)
    zero_left zero_right equal_inputs h
  refine ⟨j,by omega,T,?_,path⟩
  simpa [avail] using sub

theorem step_no (goal : Word) (n : Nat) (ws : List Word) (hn : ws.Nodup)
    (done_ : ws ≠ [goal])
    (children_ : ∀ qs ∈ children n ws, ¬ live signedOps goal n qs.toFinset)
    : ¬ live signedOps goal (n+1) ws.toFinset := by
  intro h
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · exact done_ (singleton_list hn done)
  obtain ⟨r,hm,hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
  have go {a b : Word} (hp : ws.Perm (a :: b :: r)) (hmem : (a,b,r) ∈ pairs ws)
      (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ signedOps a b) : False := by
    obtain ⟨kept,hkeep,hnk,hfin⟩ := recover_kept hp hn hset
    have hznew : z ∉ kept := by
      intro hu
      apply hout
      rw [hset]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ List.mem_toFinset.mpr hu))
    have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
    have hraw : live signedOps goal n (z :: kept).toFinset := by simpa [hfin] using tail
    have hc := live_card hraw
    rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
    have hzws : z ∉ ws := by simpa using hout
    have hp' := ordered_perm (z :: kept)
    have mem : ordered (z :: kept) ∈ children n ws := by
      apply List.mem_flatMap.mpr
      refine ⟨(a,b,r),hmem,List.mem_flatMap.mpr ⟨z,List.mem_toFinset.mp hop,?_⟩⟩
      simpa only [hzws,ite_false] using
        (List.mem_filterMap.mpr ⟨kept,hkeep,by simp [show kept.length ≤ n by omega]⟩ :
          ordered (z::kept) ∈ ((keepChoices a b r).filterMap fun kept =>
            if kept.length ≤ n then some (ordered (z :: kept)) else none))
    exact children_ _ mem ((perm_set hp').symm ▸ hraw)
  rcases hm with direct|swap
  · exact go hp direct hs hz
  · exact go (hp.trans (.swap _ _ _)) swap (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)
end SignedProjection

namespace SignedProjection
abbrev V64 := BitVec 64

def bitAt (w : V64) (n : Nat) := w.getLsbD n
def mismatch (g : V64) (ws : List V64) (p q : Nat) :=
  (bitAt g p != bitAt g q) && ws.all (fun w => bitAt w p == bitAt w q)

theorem mismatch_sound {g : V64} {ws : List V64} {p q : Nat} (pp : p < 64) (qq : q < 64)
    (cert : mismatch g ws p q = true) (k : ℕ) : ¬ CoreSigned.live signedOps g k ws.toFinset := by
  intro h
  have parts := Bool.and_eq_true_iff.mp cert
  let D : V64 → Prop := fun w => bitAt w p ≠ bitAt w q
  have dg : D g := by simpa [D] using parts.1
  have hop (a b : V64) (z : V64) (hz : z ∈ signedOps a b) (dz : D z) : D a ∨ D b := by
    by_contra! fail
    apply dz
    obtain ⟨ea,eb⟩ := fail
    simp only [D, not_not] at ea eb
    change bitAt a p = bitAt a q at ea
    change bitAt b p = bitAt b q at eb
    simp only [signedOps, List.mem_toFinset,List.mem_cons, List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl <;>
      simpa only [bitAt, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
        pp,qq,decide_true, Bool.true_and, show a.getLsbD p = a.getLsbD q from ea,
        show b.getLsbD p = b.getLsbD q from eb]
  obtain ⟨x,hx,dx⟩ := CoreSigned.live_separates D dg hop h
  exact dx (beq_iff_eq.mp (List.all_eq_true.mp parts.2 x (List.mem_toFinset.mp hx)))

end SignedProjection

namespace SignedProjection
abbrev View := Word × Fin 64 × Word × List Word × Nat × (Nat → Nat)
abbrev Node := Nat × Nat × List Word × (Nat → Nat)
def vm (v : View) := v.1
def va (v : View) := v.2.1
def vg (v : View) := v.2.2.1
def vs (v : View) := v.2.2.2.1
def vk (v : View) := v.2.2.2.2.1
def vh (v : View) := v.2.2.2.2.2
def nv (a : Node) := a.1
def nk (a : Node) := a.2.1
def ns (a : Node) := a.2.2.1
def nh (a : Node) := a.2.2.2

def recipeRun : Nat → Nat → List Word → Option (List (Word × Word × Word) × List Word)
  | 0, code, ws => if code = 1 then some ([],ws) else none
  | fuel+1, code, ws => if code = 1 then some ([],ws) else
    let i := code % 16
    let j := (code / 16) % 16
    let o := (code / 256) % 4
    match ws[i]?, ws[j]? with
    | some a, some b => if a = b then none else
      let w := (signedList a b).getD o 0
      match recipeRun fuel (code / 1024) (ws++[w]) with
      | some (rs,ws') => some ((a,b,w)::rs,ws')
      | none => none
    | _,_ => none

theorem recipeRun_sound (fuel code : Nat) (ws : List Word) {rs out}
    (h : recipeRun fuel code ws = some (rs,out)) :
    generated signedOps ws.toFinset rs out.toFinset := by
  induction fuel generalizing code ws rs out with
  | zero =>
    simp only [recipeRun] at h
    split at h
    · cases h; rfl
    · contradiction
  | succ k ih =>
    simp only [recipeRun] at h
    split at h
    · cases h; rfl
    split at h <;> try contradiction
    rename_i a b ha hb
    split at h <;> try contradiction
    rename_i ne
    split at h <;> try contradiction
    rename_i tail end_ ht
    cases h
    set r := (code / 256) % 4
    let w := (signedList a b).getD r 0
    change a ∈ ws.toFinset ∧ b ∈ ws.toFinset ∧ a ≠ b ∧ w ∈ signedOps a b ∧ _
    refine ⟨List.mem_toFinset.mpr (List.mem_of_getElem? ha),
      List.mem_toFinset.mpr (List.mem_of_getElem? hb),ne,?_,?_⟩
    · have hr : r < 4 := Nat.mod_lt _ (by decide)
      change w ∈ (signedList a b).toFinset
      simp only [List.mem_toFinset]
      have hr' : r < (signedList a b).length := by simpa [signedList] using hr
      simpa [w, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr'] using
        (List.getElem_mem (l := signedList a b) (i := r) hr')
    · have eq : (ws++[w]).toFinset = insert w ws.toFinset := by
        ext x
        simp [or_comm]
      rw [← eq]
      exact ih _ _ ht

def ViewOK (v : View) := ¬ CoreSigned.build signedOps (vg v) (vk v) (vs v).toFinset

def cutOK (v : View) (g : Word) (k : Nat) (ws : List Word) (recipe : Nat) : Bool :=
  let p := signedPin (vm v) (va v)
  if p g != vg v || p g == 0 then false else
    match recipeRun 12 recipe (vs v) with
    | none => false
    | some (rs,out) =>
      decide (avail p ws.toFinset ⊆ out.toFinset) &&
      decide (rs.length+k ≤ vk v + lost p ws.toFinset)

theorem cutOK_sound {v : View} {g : Word} {k : Nat} {ws : List Word} {recipe : Nat}
    (hv : ViewOK v) (hc : cutOK v g k ws recipe = true) :
    ¬ CoreSigned.live signedOps g k ws.toFinset := by
  simp only [cutOK] at hc
  split at hc <;> try contradiction
  rename_i ok
  split at hc <;> try contradiction
  rename_i rs out hr
  have parts := Bool.and_eq_true_iff.mp hc
  have good : signedPin (vm v) (va v) g = vg v ∧ signedPin (vm v) (va v) g ≠ 0 := by
    simpa using ok
  apply exclude_cut (vm v) (va v) g k (vk v) ws.toFinset (vs v).toFinset out.toFinset rs good.2
    (good.1 ▸ hv) (recipeRun_sound _ _ _ hr) (of_decide_eq_true parts.1)
    (of_decide_eq_true parts.2)

end SignedProjection
namespace SignedProjection

def quickCut (v : View) (g : Word) (k : Nat) (ws : List Word) (receipt : Nat) : Bool :=
  let p := signedPin (vm v) (va v)
  if p g != vg v || p g == 0 then false else
    match recipeRun 12 receipt (vs v) with
    | none => false
    | some (rs,out) =>
      decide ws.Nodup &&
      ws.all (fun w => p w == 0 || out.contains (p w)) &&
      decide (rs.length+k ≤ vk v + ws.countP (fun w => p w = 0))

theorem quickCut_sound {v : View} {g : Word} {k : Nat} {ws : List Word} {receipt : Nat}
    (hv : ViewOK v) (ok : quickCut v g k ws receipt = true) :
    ¬ CoreSigned.live signedOps g k ws.toFinset := by
  simp only [quickCut] at ok
  split at ok <;> try contradiction
  rename_i good
  split at ok <;> try contradiction
  rename_i rs out hr
  have parts := Bool.and_eq_true_iff.mp ok
  have pp := Bool.and_eq_true_iff.mp parts.1
  have nd := of_decide_eq_true pp.1
  have gg : signedPin (vm v) (va v) g = vg v ∧ signedPin (vm v) (va v) g ≠ 0 := by
    simpa using good
  apply exclude_cut (vm v) (va v) g k (vk v) ws.toFinset (vs v).toFinset out.toFinset rs gg.2
    (gg.1 ▸ hv) (recipeRun_sound _ _ _ hr)
  · intro x hx
    obtain ⟨ne,w,hw,rfl⟩ := (avail_mem _).mp hx
    have has := List.all_eq_true.mp pp.2 w (List.mem_toFinset.mp hw)
    simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at has
    exact List.mem_toFinset.mpr (has.resolve_left ne)
  · unfold lost
    rw [List.Nodup.card_eq_countP nd]
    exact of_decide_eq_true parts.2

end SignedProjection

namespace SignedProjection.QFast
abbrev Table (α : Type) := Nat × (Nat → Option α)
def get {α : Type} (t : Table α) (i : Nat) : Option α := if i < t.1 then t.2 i else none

def checkHint (views : Table View) (nodes : Table Node) (vID : Nat) (g : Word)
    (k : Nat) (ws : List Word) (hint : Nat) : Bool :=
  let val := hint/4
  match hint % 4 with
  | 0 => mismatch g ws (val % 64) ((val/64)%64)
  | 1 => match (get nodes val) with
    | some a => (nv a == vID) && (nk a == k) && (ns a == ws)
    | none => false
  | 2 =>
    let j := val % 1024
    if j < vID then
      match (get views j) with
      | some v => quickCut v g k ws (val/1024)
      | none => false
    else false
  | _ => (k == 0 && ws.toFinset != {g}) || decide (k+1 < ws.toFinset.card)

theorem checkHint_sound {views : Table View} {nodes : Table Node} {vID : Nat} {g : Word}
    {k : Nat} {ws : List Word} {h : Nat}
    (known : ∀ i < vID, ∀ v, (get views i) = some v → ViewOK v)
    (closed : ∀ (i : Nat) (a : Node), (get nodes i) = some a → nv a = vID → nk a = k →
      ¬ CoreSigned.live signedOps g k (ns a).toFinset)
    (ok : checkHint views nodes vID g k ws h = true) : ¬ CoreSigned.live signedOps g k ws.toFinset := by
  simp only [checkHint] at ok
  split at ok
  · exact mismatch_sound (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ok k
  · split at ok <;> try contradiction
    rename_i a ha
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    exact ok.2 ▸ closed _ a ha ok.1.1 ok.1.2
  · split at ok <;> try contradiction
    rename_i lt
    split at ok <;> try contradiction
    rename_i v hv
    exact quickCut_sound (known _ lt _ hv) ok
  · simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at ok
    intro h
    rcases ok with ⟨rfl,ne⟩|wide
    · exact ne h
    · exact (Nat.not_lt_of_ge (CoreSigned.live_card h)) wide

def scanFrom {α : Type} (f : Nat → α → Bool) : Nat → List α → Bool
  | _, [] => true
  | i, x::xs => f i x && scanFrom f (i+1) xs

theorem scanFrom_sound {α : Type} (f : Nat → α → Bool) {i : Nat} {xs : List α}
    (ok : scanFrom f i xs = true) {x : α} (hx : x ∈ xs) : ∃ j, f j x = true := by
  induction xs generalizing i with
  | nil => simp at hx
  | cons a xs ih =>
    have parts := Bool.and_eq_true_iff.mp ok
    rcases List.mem_cons.mp hx with rfl|hm
    · exact ⟨_,parts.1⟩
    · exact ih parts.2 hm

def evalNode (views : Table View) (nodes : Table Node) (a : Node) : Bool :=
  match (get views (nv a)) with
  | none => false
  | some v => decide (ns a).Nodup && (ns a != [vg v]) &&
    match nk a with
    | 0 => true
    | k+1 => scanFrom (fun i ws => checkHint views nodes (nv a) (vg v) k ws (nh a i)) 0
               (children k (ns a))

def evalRoot (views : Table View) (nodes : Table Node) (i : Nat) (v : View) : Bool :=
  scanFrom (fun q ws => checkHint views nodes i (vg v) (vk v) ws (vh v q)) 0 (vs v).sublists

theorem view_from_earlier (views : Table View) (nodes : Table Node) (vID : Nat) (v : View)
    (hv : (get views vID) = some v)
    (earlier : ∀ i < vID, ∀ w, (get views i) = some w → ViewOK w)
    (hroots : evalRoot views nodes vID v = true)
    (hnodes : ∀ (i : Nat) (a : Node), (get nodes i) = some a → evalNode views nodes a = true) :
    ViewOK v := by
  have closed (k : Nat) : ∀ (i : Nat) (a : Node), (get nodes i) = some a → nv a = vID → nk a = k →
      ¬ CoreSigned.live signedOps (vg v) k (ns a).toFinset := by
    induction k with
    | zero =>
      intro i a found owner fuel h
      have ok := hnodes i a found
      simp only [evalNode,owner,hv,fuel,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at ok
      exact ok.2 (singleton_list ok.1 h)
    | succ k ih =>
      intro i a found owner fuel
      have ok := hnodes i a found
      simp only [evalNode,owner,hv,fuel,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at ok
      apply step_no _ _ _ ok.1.1 ok.1.2
      intro ws hm
      obtain ⟨j,good⟩ := scanFrom_sound _ ok.2 hm
      exact checkHint_sound earlier ih good
  intro build_
  classical
  obtain ⟨S, sub, path⟩ := CoreSigned.compress build_
  let ws := (vs v).filter (· ∈ S)
  have eq : ws.toFinset = S := by
    ext w
    simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (sub hw)
  obtain ⟨q,hq⟩ := scanFrom_sound _ hroots (show ws ∈ (vs v).sublists from
    List.mem_sublists.mpr (List.filter_sublist ..))
  exact checkHint_sound earlier (closed _) hq (eq.symm ▸ path)

theorem whole_sound (views : Table View) (nodes : Table Node)
    (allRoots : ∀ (i : Nat) (v : View), (get views i) = some v → evalRoot views nodes i v = true)
    (allNodes : ∀ (i : Nat) (a : Node), (get nodes i) = some a → evalNode views nodes a = true)
    (i : Nat) (v : View) (hv : (get views i) = some v) : ViewOK v := by
  induction i using Nat.strong_induction_on generalizing v with
  | ind i ih => exact view_from_earlier views nodes i v hv ih (allRoots i v hv) allNodes

def checkRootAt (views : Table View) (nodes : Table Node) (i : Nat) : Bool :=
  match (get views i) with
  | some v => evalRoot views nodes i v
  | none => true

def checkNodeAt (views : Table View) (nodes : Table Node) (i : Nat) : Bool :=
  match (get nodes i) with
  | some a => evalNode views nodes a
  | none => true

def passBlock (check : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => passBlock check start n && check (start+n)

theorem block_at (check : Nat → Bool) {s n i} (ok : passBlock check s n = true)
    (lo : s ≤ i) (hi : i < s+n) : check i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have parts := Bool.and_eq_true_iff.mp ok
    by_cases lt : i < s+n
    · exact ih parts.1 lt
    · have eq : i = s+n := by omega
      exact eq ▸ parts.2

theorem merge_blocks {c : Nat → Bool} {s a b : Nat} (x : passBlock c s a = true)
    (y : passBlock c (s+a) b = true) : passBlock c s (a+b) = true := by
  induction b with
  | zero => simpa using x
  | succ b ih =>
    have parts := Bool.and_eq_true_iff.mp y
    change passBlock c s (a+b) && c (s+(a+b)) = true
    exact Bool.and_eq_true_iff.mpr ⟨ih parts.1,by simpa [Nat.add_assoc] using parts.2⟩

theorem certified_view (views : Table View) (nodes : Table Node)
    (roots : passBlock (checkRootAt views nodes) 0 views.1 = true)
    (states : passBlock (checkNodeAt views nodes) 0 nodes.1 = true)
    {i : Nat} {v : View} (hv : (get views i) = some v) : ViewOK v := by
  apply whole_sound views nodes _ _ i v hv
  · intro j w hw
    have hj : j < views.1 := by by_contra! lo; simp [get, Nat.not_lt_of_ge lo] at hw
    have ok := block_at _ roots (i := j) (Nat.zero_le _) (by omega)
    simpa [checkRootAt,hw] using ok
  · intro j a ha
    have hj : j < nodes.1 := by by_contra! lo; simp [get, Nat.not_lt_of_ge lo] at ha
    have ok := block_at _ states (i := j) (Nat.zero_le _) (by omega)
    simpa [checkNodeAt,ha] using ok

end SignedProjection.QFast
namespace SignedProjection.QFast

def rowAt (m : Array Nat) (k : Fin 64) := Fin.ofNat 64 (m[k.val]?.getD 0)
def rowWord (m : Array Nat) (w : Word) : Word :=
  (BitVec.ofBoolListLE (List.ofFn (fun k : Fin 64 => w[(rowAt m k).val]))).cast List.length_ofFn

theorem rowWord_bit (m : Array Nat) (w : Word) (j : Nat) (hj : j < 64) :
    (rowWord m w)[j] = w[(rowAt m ⟨j,hj⟩).val] := by
  rw [← BitVec.getLsbD_eq_getElem hj]
  simp only [rowWord, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj, dite_true, Option.getD_some]

theorem rowWord_and (m : Array Nat) (x y : Word) : rowWord m (x &&& y) = rowWord m x &&& rowWord m y :=
  BitVec.eq_of_getElem_eq fun j hj => by simp only [rowWord_bit,BitVec.getElem_and]
theorem rowWord_or (m : Array Nat) (x y : Word) : rowWord m (x ||| y) = rowWord m x ||| rowWord m y :=
  BitVec.eq_of_getElem_eq fun j hj => by simp only [rowWord_bit,BitVec.getElem_or]
theorem rowWord_not (m : Array Nat) (x : Word) : rowWord m (~~~x) = ~~~rowWord m x :=
  BitVec.eq_of_getElem_eq fun j hj => by simp only [rowWord_bit,BitVec.getElem_not]

def viewMap (m : Array Nat) (v : View) (w : Word) := signedPin (vm v) (va v) (rowWord m w)
theorem viewMap_ops (m : Array Nat) (v : View) {a b c : Word} (hc : c ∈ signedOps a b) :
    viewMap m v c ∈ signedOps (viewMap m v a) (viewMap m v b) := by
  apply signedPin_ops
  simp only [signedOps,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hc ⊢
  rcases hc with rfl|rfl|rfl|rfl
  · exact Or.inl (rowWord_and ..)
  · exact Or.inr (Or.inl (rowWord_or ..))
  · exact Or.inr (Or.inr (Or.inl (by rw [rowWord_and,rowWord_not])))
  · exact Or.inr (Or.inr (Or.inr (by rw [rowWord_and,rowWord_not])))

def viewAliasOK (m : Array Nat) (src dst : View) : Bool :=
  (vg dst != 0) && (viewMap m dst (vg src) == vg dst) && decide (vk src ≤ vk dst) &&
  (vs src).all fun w => viewMap m dst w == 0 || (vs dst).contains (viewMap m dst w)

theorem viewAlias_sound {m : Array Nat} {src dst : View} (yes : ViewOK dst)
    (valid : viewAliasOK m src dst = true) : ViewOK src := by
  simp only [viewAliasOK,Bool.and_eq_true, bne_iff_ne,beq_iff_eq,decide_eq_true_eq] at valid
  obtain ⟨⟨⟨nz,go⟩,le⟩,all⟩ := valid
  intro run
  obtain ⟨S,sub,path⟩ := CoreSigned.compress run
  have ng := fun h : viewMap m dst (vg src) = 0 => nz (go.symm.trans h)
  obtain ⟨j,hj,T,ts,tail⟩ := projected (viewMap m dst) signedOps signedOps _ ng
    (viewMap_ops m dst) zero_left zero_right equal_inputs path
  have supply : T ⊆ (vs dst).toFinset := by
    intro y hy
    obtain ⟨pn,w,hw,rfl⟩ := (avail_mem _).mp (ts hy)
    have h := List.all_eq_true.mp all w (List.mem_toFinset.mp (sub hw))
    simp only [Bool.or_eq_true,beq_iff_eq] at h
    exact List.mem_toFinset.mpr (List.contains_iff_mem.mp (h.resolve_left pn))
  rw [go] at tail
  exact yes (pad_build (by omega) (live_build tail supply))

abbrev AliasTable := Nat → Option (Nat × Array Nat)
def symCheckRoot (aliases : AliasTable) (views : Table View) (nodes : Table Node) (i : Nat) : Bool :=
  match get views i with
  | none => true
  | some v => match aliases i with
    | none => evalRoot views nodes i v
    | some (j,m) => decide (j < i) &&
      match get views j with
      | none => false
      | some w => viewAliasOK m v w

theorem symCertified (aliases : AliasTable) (views : Table View) (nodes : Table Node)
    (roots : passBlock (symCheckRoot aliases views nodes) 0 views.1 = true)
    (states : passBlock (checkNodeAt views nodes) 0 nodes.1 = true)
    {i : Nat} {v : View} (hv : get views i = some v) : ViewOK v := by
  have allNodes (j : Nat) (a : Node) (ha : get nodes j = some a) : evalNode views nodes a = true := by
    have hj : j < nodes.1 := by by_contra! lo; simp [get, Nat.not_lt_of_ge lo] at ha
    have ok := block_at _ states (i := j) (Nat.zero_le _) (by omega)
    simpa [checkNodeAt,ha] using ok
  induction i using Nat.strong_induction_on generalizing v with
  | ind i ih =>
    have hi : i < views.1 := by by_contra! lo; simp [get, Nat.not_lt_of_ge lo] at hv
    have ok := block_at _ roots (i := i) (Nat.zero_le _) (by omega)
    simp only [symCheckRoot,hv] at ok
    cases he : aliases i with
    | none =>
      exact view_from_earlier views nodes i v hv ih (by simpa only [he] using ok) allNodes
    | some x =>
      rcases x with ⟨j,m⟩
      simp only [he,Bool.and_eq_true,decide_eq_true_eq] at ok
      cases hh : get views j with
      | none => simp [hh] at ok
      | some w => exact viewAlias_sound (ih j ok.1 hh) (by simpa only [hh] using ok.2)

end SignedProjection.QFast


namespace LowerSymSix
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or,[1,5]⟩, ⟨.and,[6,3]⟩, ⟨.or,[4,2]⟩, ⟨.or,[5,3]⟩, ⟨.and,[8,9]⟩, ⟨.and,[10,0]⟩, ⟨.and,[10,1]⟩, ⟨.or,[12,0]⟩, ⟨.or,[7,11]⟩, ⟨.or,[14,2]⟩, ⟨.and,[13,15]⟩],16⟩

theorem size : witness.size = 11 := rfl

theorem monotone : Monotone2 witness := by
  simp [Monotone2,witness]

set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) =
    Nat.testBit (4008372960 * 2 ^ 32 + 4003522720) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel

end LowerSymSix

namespace Direct64
open PEqualNP.CircuitLowerBounds SignedProjection
abbrev W := BitVec 64
abbrev basicOps (a b : W) := signedOps a b
abbrev goal : W := ~~~0xeeeaeae0eea0e8a0
open CoreSigned (build)
def tableB (x : Fin 6 → Bool) :=
  Nat.testBit (4008372960 * 2 ^ 32 + 4003522720) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

set_option maxRecDepth 100000 in
theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

set_option maxRecDepth 100000 in
theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

set_option maxRecDepth 100000 in
theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 100000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 64 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 64)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a,ha,.inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a,ha,.inr rfl⟩))
  have add (w : W) (hw : w ∈ basicOps a b) (z : W) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a,ha,b,hb,h,w,hw,.inr (.inr ⟨w,Finset.mem_insert_self ..,hz⟩)⟩
  rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb]
  · exact add _ (by simp [basicOps,SignedProjection.signedOps] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,SignedProjection.signedOps] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,SignedProjection.signedOps] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps,SignedProjection.signedOps] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

set_option maxRecDepth 100000 in
theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def bit (k : Fin 64) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

set_option maxRecDepth 100000 in
private theorem read_bit (w : List W) (i : ℕ) (k : Fin 64) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 100000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 64) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#64)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      bit0,Bool.not_false]

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
def binaryCost (gs : List Gate) := (gs.filter isBinary).length

set_option maxRecDepth 100000 in
theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 100000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) :
    if isBinary g then reachable av (action w g) else holds av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl|rfl|rfl <;> simp only [isBinary,Bool.false_eq_true,ite_false,ite_true,
    action,List.head?_nil,List.head?_cons,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inr (.inl rfl)
    | exact .inl (available_read hw _)
    | exact holds_not (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 100000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k (~~~goal)) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = ~~~goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim ((by decide : ~~~goal ≠ 0) zero)
    · exact False.elim ((by decide : ~~~goal ≠ ~~~0) ones)
    · exact ⟨t, .inr eq.symm, ht⟩
    · exact ⟨t, .inl (by simpa only [BitVec.not_not] using congrArg (fun w : W => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k (~~~goal) := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg,Bool.false_eq_true,ite_false] at stepClass
      simpa [binaryCost,neg] using cont av hw stepClass
    · simp only [neg,ite_true] at stepClass
      have len : binaryCost (g::gs) = binaryCost gs+1 := by simp [binaryCost,neg]
      rw [len]
      rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
      · obtain ⟨t,ht,run⟩ := cont av hw existing
        exact ⟨t,ht,Or.inl run⟩
      · obtain ⟨t,ht,run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t,ht,Or.inr ⟨a,ha,b,hb,ne,new,op,run⟩⟩


def cols : List W := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]

theorem sample64 : ∀ k : Fin 64, tableB (fun i => (cols.getD i.val 0)[k.val]) = (~~~goal)[k.val] := by
  decide +kernel

theorem zero_open (k : ℕ) {t : W} (av : Finset W) (hz : ∀ u ∈ av, u.getLsbD 0 = false)
    (h : build basicOps t k av) : t.getLsbD 0 = false := by
  induction k generalizing av with
  | zero => exact hz t h
  | succ k ih =>
    rcases h with skip | ⟨a,ha,b,hb,_,z,hop,tail⟩
    · exact ih av hz skip
    · apply ih (insert z av) _ tail
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl|hu
      · simp only [basicOps,signedOps,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hop
        rcases hop with rfl|rfl|rfl|rfl <;> simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,hz a ha,hz b hb,Bool.false_and,Bool.or_self]
      · exact hz u hu

theorem low (reject : ¬ build basicOps (0xeeeaeae0eea0e8a0 : W) 9 cols.toFinset)
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = tableB x) : 9 < binaryCost gs := by
  by_contra! low
  have width : cols.length = 6 := rfl
  have init : ∀ u ∈ cols, holds cols.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 64) :
      (gs.foldl step (cols.map (bit k))).getD o false = bit k (~~~goal) := by
    let x (i : Fin 6) : Bool := bit k (cols.getD i.val 0)
    have same : List.ofFn x = cols.map (bit k) := by
      apply List.ext_getElem
      · simp [width]
      · intro i hi hj
        have hlt : i < cols.length := by simpa using hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (cols.map (bit k)) = bit k (~~~goal)
    rw [← same, he]
    exact sample64 k
  obtain ⟨t, ht, run⟩ := compile gs o hg cols cols.toFinset init evaluate

  have h0 : ∀ u ∈ cols.toFinset, u.getLsbD 0 = false := by
    intro u hu
    simp only [cols,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  rcases ht with rfl|rfl
  · have odd : goal.getLsbD 0 ≠ false := by decide +kernel
    exact odd (zero_open _ _ h0 run)
  · apply reject
    apply pad_build low
    exact run
end Direct64

namespace LowerSymSix
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem finish
    (reject : ¬ CoreSigned.build SignedProjection.signedOps (0xeeeaeae0eea0e8a0 : BitVec 64) 9 Direct64.cols.toFinset) :
∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008372960 * 2 ^ 32 + 4003522720) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008372960 * 2 ^ 32 + 4003522720) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  rintro s ⟨C, hg, hs, he⟩
  by_cases neg : ∃ g ∈ C.gates, g.op = .not
  · obtain ⟨g, hm, op⟩ := neg
    have lo := Direct64.low reject C.gates C.output hg he
    have proper : Direct64.binaryCost C.gates < C.gates.length := by
      apply List.length_filter_lt_length_iff_exists.mpr
      exact ⟨g, hm, by simp [Direct64.isBinary, op]⟩
    have cap : C.gates.length ≤ s := hs
    exact ⟨witness, monotone, by rw [size]; omega, correct⟩
  · refine ⟨C, ?_, hs, he⟩
    intro g hm
    obtain ⟨hop, hin⟩ := hg g hm
    refine ⟨?_, hin⟩
    rcases hop with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (neg ⟨g, hm, h⟩).elim

end LowerSymSix



namespace SignedProjection

def ew0 : Word := 0x4444
def ew1 : Word := 0x6060
def ew2 : Word := 0x6600
def ew3 : Word := 0x6644
def ew4 : Word := 0x6660
def ew5 : Word := 0x8888
def ew6 : Word := 0xaa00
def ew7 : Word := 0xaaaa
def ew8 : Word := 0xc0c0
def ew9 : Word := 0xc8c8
def ew10 : Word := 0xcc00
def ew11 : Word := 0xcc88
def ew12 : Word := 0xccc0
def ew13 : Word := 0xccc8
def ew14 : Word := 0xcccc
def ew15 : Word := 0xf000
def ew16 : Word := 0xf0f0
def ew17 : Word := 0xfafa
def ew18 : Word := 0xff00
def ew19 : Word := 0x3200c8
def ew20 : Word := 0xaaaa00
def ew21 : Word := 0xcccc00
def ew22 : Word := 0xf0f000
def ew23 : Word := 0xff0000
def ew24 : Word := 0x4400440
def ew25 : Word := 0x6000600
def ew26 : Word := 0x6600000
def ew27 : Word := 0xa0a0a0a
def ew28 : Word := 0xaa00aa0
def ew29 : Word := 0xc0c0c0c
def ew30 : Word := 0xcc00000
def ew31 : Word := 0xcc00cc0
def ew32 : Word := 0xf000f00
def ew33 : Word := 0xf0f0000
def ew34 : Word := 0xff00000
def ew35 : Word := 0x12001200
def ew36 : Word := 0x12480000
def ew37 : Word := 0x22228888
def ew38 : Word := 0x22880000
def ew39 : Word := 0x22882288
def ew40 : Word := 0x28280000
def ew41 : Word := 0x30300000
def ew42 : Word := 0x3030c0c0
def ew43 : Word := 0x30c00000
def ew44 : Word := 0x32c80000
def ew45 : Word := 0x3300cc00
def ew46 : Word := 0x33330000
def ew47 : Word := 0x3c000000
def ew48 : Word := 0x44444444
def ew49 : Word := 0x44448888
def ew50 : Word := 0x5050a0a0
def ew51 : Word := 0x5500aa00
def ew52 : Word := 0x55550000
def ew53 : Word := 0x60606060
def ew54 : Word := 0x66006600
def ew55 : Word := 0x66660000
def ew56 : Word := 0x80800808
def ew57 : Word := 0x80804040
def ew58 : Word := 0x82820000
def ew59 : Word := 0x82828282
def ew60 : Word := 0x88004400
def ew61 : Word := 0x88228822
def ew62 : Word := 0x88880000
def ew63 : Word := 0x88884444
def ew64 : Word := 0x88888888
def ew65 : Word := 0xa0a00a0a
def ew66 : Word := 0xa0a05050
def ew67 : Word := 0xaa005500
def ew68 : Word := 0xaa00aa00
def ew69 : Word := 0xaaaa0000
def ew70 : Word := 0xaaaaaaaa
def ew71 : Word := 0xc0000c00
def ew72 : Word := 0xc030c030
def ew73 : Word := 0xc0c00000
def ew74 : Word := 0xc0c00c0c
def ew75 : Word := 0xc0c0c0c0
def ew76 : Word := 0xc3000000
def ew77 : Word := 0xc300c300
def ew78 : Word := 0xc3c0c3c0
def ew79 : Word := 0xc3c30000
def ew80 : Word := 0xcc00cc00
def ew81 : Word := 0xcc330000
def ew82 : Word := 0xcccc0000
def ew83 : Word := 0xcccccccc
def ew84 : Word := 0xf0000f00
def ew85 : Word := 0xf000f000
def ew86 : Word := 0xf0f00000
def ew87 : Word := 0xf0f0f0f0
def ew88 : Word := 0xfafa0000
def ew89 : Word := 0xff000000
def ew90 : Word := 0xff00ff00
def ew91 : Word := 0xffff0000
def ew92 : Word := 0x4400000044
def ew93 : Word := 0x6000000060
def ew94 : Word := 0x6600000000
def ew95 : Word := 0x6600000044
def ew96 : Word := 0x6600000060
def ew97 : Word := 0xaa0000aa00
def ew98 : Word := 0xc000c00000
def ew99 : Word := 0xcc0000cc00
def ew100 : Word := 0xf00000f000
def ew101 : Word := 0xf000f00000
def ew102 : Word := 0xff00000000
def ew103 : Word := 0x30000000300
def ew104 : Word := 0x40400000404
def ew105 : Word := 0x40400004444
def ew106 : Word := 0x44000000440
def ew107 : Word := 0x44004400000
def ew108 : Word := 0x44004400440
def ew109 : Word := 0x44400000444
def ew110 : Word := 0x50000000500
def ew111 : Word := 0x50005000000
def ew112 : Word := 0x55000000000
def ew113 : Word := 0x60000000600
def ew114 : Word := 0x60000006600
def ew115 : Word := 0x60006000600
def ew116 : Word := 0x60600000000
def ew117 : Word := 0x66000000000
def ew118 : Word := 0x66000000600
def ew119 : Word := 0x66600000000
def ew120 : Word := 0xa0000000a00
def ew121 : Word := 0xa0a00000a0a
def ew122 : Word := 0xa0a0000a0a0
def ew123 : Word := 0xa0aa0a00000
def ew124 : Word := 0xaa000000aa0
def ew125 : Word := 0xaa00aa00000
def ew126 : Word := 0xc0000000c00
def ew127 : Word := 0xc000c000000
def ew128 : Word := 0xc0c0000c0c0
def ew129 : Word := 0xc0cc0c00000
def ew130 : Word := 0xcc000000000
def ew131 : Word := 0xcc000000cc0
def ew132 : Word := 0xcc00cc00000
def ew133 : Word := 0xee00ee00000
def ew134 : Word := 0xf0000000f00
def ew135 : Word := 0xf000000f000
def ew136 : Word := 0xf000f000000
def ew137 : Word := 0xf00f0000000
def ew138 : Word := 0xf0f00000000
def ew139 : Word := 0xf0f00000a0a
def ew140 : Word := 0xfa00fa00000
def ew141 : Word := 0xff000000000
def ew142 : Word := 0xff00aa00000
def ew143 : Word := 0x120000001200
def ew144 : Word := 0x124800000000
def ew145 : Word := 0x124800001200
def ew146 : Word := 0x202000002020
def ew147 : Word := 0x220000002200
def ew148 : Word := 0x220000006600
def ew149 : Word := 0x222000002220
def ew150 : Word := 0x222200000000
def ew151 : Word := 0x222200002020
def ew152 : Word := 0x222200008888
def ew153 : Word := 0x222288880000
def ew154 : Word := 0x222288882222
def ew155 : Word := 0x226600000000
def ew156 : Word := 0x228800000000
def ew157 : Word := 0x228800002288
def ew158 : Word := 0x30300000c0c0
def ew159 : Word := 0x3030c0c00000
def ew160 : Word := 0x30c000000000
def ew161 : Word := 0x30c0000030c0
def ew162 : Word := 0x330000000000
def ew163 : Word := 0x330000003300
def ew164 : Word := 0x33000000cc00
def ew165 : Word := 0x3300cc000000
def ew166 : Word := 0x333300000000
def ew167 : Word := 0x33cc00000000
def ew168 : Word := 0x404000004040
def ew169 : Word := 0x404040400000
def ew170 : Word := 0x440000004400
def ew171 : Word := 0x440000004444
def ew172 : Word := 0x440044000000
def ew173 : Word := 0x444000004440
def ew174 : Word := 0x444400000000
def ew175 : Word := 0x444400000044
def ew176 : Word := 0x444400004040
def ew177 : Word := 0x444400004444
def ew178 : Word := 0x444400006644
def ew179 : Word := 0x444400008888
def ew180 : Word := 0x444444440000
def ew181 : Word := 0x444488880000
def ew182 : Word := 0x446600004444
def ew183 : Word := 0x460000004600
def ew184 : Word := 0x464600000000
def ew185 : Word := 0x484800004848
def ew186 : Word := 0x505000005050
def ew187 : Word := 0x50500000a0a0
def ew188 : Word := 0x505050500000
def ew189 : Word := 0x5050a0a00000
def ew190 : Word := 0x55000000aa00
def ew191 : Word := 0x550055000000
def ew192 : Word := 0x5500aa000000
def ew193 : Word := 0x555500000000
def ew194 : Word := 0x555500005050
def ew195 : Word := 0x5a0000005a00
def ew196 : Word := 0x5a5a00000000
def ew197 : Word := 0x600000006000
def ew198 : Word := 0x606000000000
def ew199 : Word := 0x606000006060
def ew200 : Word := 0x606060600000
def ew201 : Word := 0x620000006200
def ew202 : Word := 0x626200000000
def ew203 : Word := 0x644400006444
def ew204 : Word := 0x646400004444
def ew205 : Word := 0x646400006464
def ew206 : Word := 0x660000000000
def ew207 : Word := 0x660000004400
def ew208 : Word := 0x660000006000
def ew209 : Word := 0x660000006600
def ew210 : Word := 0x660066000000
def ew211 : Word := 0x660400006604
def ew212 : Word := 0x662000006620
def ew213 : Word := 0x664400000000
def ew214 : Word := 0x664400006600
def ew215 : Word := 0x664400006644
def ew216 : Word := 0x666000000000
def ew217 : Word := 0x666000006600
def ew218 : Word := 0x666000006660
def ew219 : Word := 0x666600000000
def ew220 : Word := 0x666600000404
def ew221 : Word := 0x666600002020
def ew222 : Word := 0x666600004400
def ew223 : Word := 0x666600004444
def ew224 : Word := 0x666600006000
def ew225 : Word := 0x666600006060
def ew226 : Word := 0x666600006600
def ew227 : Word := 0x828200008282
def ew228 : Word := 0x828282820000
def ew229 : Word := 0x880000000088
def ew230 : Word := 0x882200000000
def ew231 : Word := 0x882200008822
def ew232 : Word := 0x882288220000
def ew233 : Word := 0x884400008844
def ew234 : Word := 0x888800002222
def ew235 : Word := 0x888800004444
def ew236 : Word := 0x888800008888
def ew237 : Word := 0x888822220000
def ew238 : Word := 0x888844440000
def ew239 : Word := 0x888888880000
def ew240 : Word := 0x8c8c00008c8c
def ew241 : Word := 0xa0500000a050
def ew242 : Word := 0xa0a000000a0a
def ew243 : Word := 0xa0a000005050
def ew244 : Word := 0xa0a00000a0a0
def ew245 : Word := 0xa0a050500000
def ew246 : Word := 0xa0aa0000a0aa
def ew247 : Word := 0xaa00000000aa
def ew248 : Word := 0xaa0000005500
def ew249 : Word := 0xaa000000aa00
def ew250 : Word := 0xaa0000aa0000
def ew251 : Word := 0xaa0055000000
def ew252 : Word := 0xaa5500000000
def ew253 : Word := 0xaaaa00000000
def ew254 : Word := 0xaaaa00000a0a
def ew255 : Word := 0xaaaa0000a0a0
def ew256 : Word := 0xaaaa0000aaaa
def ew257 : Word := 0xaaaa0000fafa
def ew258 : Word := 0xaaaaaaaa0000
def ew259 : Word := 0xb0b00000b0b0
def ew260 : Word := 0xc000000000c0
def ew261 : Word := 0xc03000000000
def ew262 : Word := 0xc0300000c030
def ew263 : Word := 0xc030c0300000
def ew264 : Word := 0xc0c000000c0c
def ew265 : Word := 0xc0c000003030
def ew266 : Word := 0xc0c00000c0c0
def ew267 : Word := 0xc0c030300000
def ew268 : Word := 0xc0c0c0c00000
def ew269 : Word := 0xc3000000c300
def ew270 : Word := 0xc300c3000000
def ew271 : Word := 0xc3c300000000
def ew272 : Word := 0xc8c80000c8c8
def ew273 : Word := 0xcc0000000000
def ew274 : Word := 0xcc00000000cc
def ew275 : Word := 0xcc0000003300
def ew276 : Word := 0xcc000000cc00
def ew277 : Word := 0xcc0000cc0000
def ew278 : Word := 0xcc0033000000
def ew279 : Word := 0xcc00cc000000
def ew280 : Word := 0xcc3300000000
def ew281 : Word := 0xcc880000cc88
def ew282 : Word := 0xccc00000ccc0
def ew283 : Word := 0xcccc00000000
def ew284 : Word := 0xcccc0000cc00
def ew285 : Word := 0xcccc0000cccc
def ew286 : Word := 0xcccccccc0000
def ew287 : Word := 0xeaea0000eaea
def ew288 : Word := 0xf000000000f0
def ew289 : Word := 0xf00000000f00
def ew290 : Word := 0xf0000000f000
def ew291 : Word := 0xf00000f00000
def ew292 : Word := 0xf0f000000000
def ew293 : Word := 0xf0f000005050
def ew294 : Word := 0xf0f00000a0a0
def ew295 : Word := 0xf0f00000f0f0
def ew296 : Word := 0xf0f00000fafa
def ew297 : Word := 0xf0f0f0f00000
def ew298 : Word := 0xf5000000f500
def ew299 : Word := 0xfaf00000faf0
def ew300 : Word := 0xfafa0000fafa
def ew301 : Word := 0xfafafafa0000
def ew302 : Word := 0xff0000000000
def ew303 : Word := 0xff000000ff00
def ew304 : Word := 0xff00ff000000
def ew305 : Word := 0xffaaffaa0000
def ew306 : Word := 0xffff00000000
def ew307 : Word := 0xffff0000a0a0
def ew308 : Word := 0xffff0000aaaa
def ew309 : Word := 0xffff0000cc00
def ew310 : Word := 0xffff0000f0f0
def ew311 : Word := 0xffffaaaa0000
def ew312 : Word := 0x2000800020008
def ew313 : Word := 0x8000808000800
def ew314 : Word := 0x8008000080080
def ew315 : Word := 0xa0a00000a0a00
def ew316 : Word := 0xc0000000c0000
def ew317 : Word := 0xc00000c000000
def ew318 : Word := 0xc000c00000000
def ew319 : Word := 0xc00c000000000
def ew320 : Word := 0x10004000100040
def ew321 : Word := 0x12004800000000
def ew322 : Word := 0x13004c00000000
def ew323 : Word := 0x22002200220022
def ew324 : Word := 0x22002288008800
def ew325 : Word := 0x22008800000000
def ew326 : Word := 0x22008800220088
def ew327 : Word := 0x220088003200c8
def ew328 : Word := 0x22008822008800
def ew329 : Word := 0x2200c8002200c8
def ew330 : Word := 0x22220000888800
def ew331 : Word := 0x22880000228800
def ew332 : Word := 0x300030c000c000
def ew333 : Word := 0x3000c000000000
def ew334 : Word := 0x3000c0003000c0
def ew335 : Word := 0x3000c03000c000
def ew336 : Word := 0x30300000c0c000
def ew337 : Word := 0x30c0000030c000
def ew338 : Word := 0x3200c800000000
def ew339 : Word := 0x3200c8003200c8
def ew340 : Word := 0x33000000000000
def ew341 : Word := 0x33000000330000
def ew342 : Word := 0x33000000cc0000
def ew343 : Word := 0x33000033000000
def ew344 : Word := 0x330000cc000000
def ew345 : Word := 0x33003300000000
def ew346 : Word := 0x33008800330088
def ew347 : Word := 0x3300c0003300c0
def ew348 : Word := 0x3300cc00000000
def ew349 : Word := 0x33330000000000
def ew350 : Word := 0x33cc0000000000
def ew351 : Word := 0x40004000400040
def ew352 : Word := 0x40044000400440
def ew353 : Word := 0x44000000440000
def ew354 : Word := 0x44004400440044
def ew355 : Word := 0x44008800440088
def ew356 : Word := 0x44440000444400
def ew357 : Word := 0x44440000888800
def ew358 : Word := 0x44880000448800
def ew359 : Word := 0x48000000480000
def ew360 : Word := 0x48000012480000
def ew361 : Word := 0x48004800000000
def ew362 : Word := 0x48004800480000
def ew363 : Word := 0x48124800000000
def ew364 : Word := 0x5000a0005000a0
def ew365 : Word := 0x50500000505000
def ew366 : Word := 0x50500000a0a000
def ew367 : Word := 0x50a0000050a000
def ew368 : Word := 0x55000000550000
def ew369 : Word := 0x55000000aa0000
def ew370 : Word := 0x5500aa00000000
def ew371 : Word := 0x55550000000000
def ew372 : Word := 0x55aa0000000000
def ew373 : Word := 0x60000000600000
def ew374 : Word := 0x60006000000000
def ew375 : Word := 0x60006000600060
def ew376 : Word := 0x60066000000000
def ew377 : Word := 0x60600000606000
def ew378 : Word := 0x66000000000000
def ew379 : Word := 0x66000000660000
def ew380 : Word := 0x66006600000000
def ew381 : Word := 0x66660000000000
def ew382 : Word := 0x80004000800040
def ew383 : Word := 0x82000000820000
def ew384 : Word := 0x82008200820082
def ew385 : Word := 0x82820000828200
def ew386 : Word := 0x88000000000088
def ew387 : Word := 0x88000000880000
def ew388 : Word := 0x88002200000000
def ew389 : Word := 0x88002200880022
def ew390 : Word := 0x88002288002200
def ew391 : Word := 0x88004400000000
def ew392 : Word := 0x88008800880088
def ew393 : Word := 0x88008822002200
def ew394 : Word := 0x88008888008800
def ew395 : Word := 0x88220000882200
def ew396 : Word := 0x88880000888800
def ew397 : Word := 0xa000a00a000a00
def ew398 : Word := 0xa00a0000a00a00
def ew399 : Word := 0xa0a000000a0a00
def ew400 : Word := 0xa0a00000a0a000
def ew401 : Word := 0xaa00000000aa00
def ew402 : Word := 0xaa000000aa0000
def ew403 : Word := 0xaa00aa00aa00aa
def ew404 : Word := 0xaa00aaaa00aa00
def ew405 : Word := 0xaaaa0000aaaa00
def ew406 : Word := 0xc00000000000c0
def ew407 : Word := 0xc0000000c00000
def ew408 : Word := 0xc0003000000000
def ew409 : Word := 0xc0003000c00030
def ew410 : Word := 0xc00030c0003000
def ew411 : Word := 0xc000c000c000c0
def ew412 : Word := 0xc000c00c000c00
def ew413 : Word := 0xc000c030003000
def ew414 : Word := 0xc000c0c000c000
def ew415 : Word := 0xc00c0000c00c00
def ew416 : Word := 0xc0300000c03000
def ew417 : Word := 0xc0c000000c0c00
def ew418 : Word := 0xc0c00000c0c000
def ew419 : Word := 0xc3000000000000
def ew420 : Word := 0xc3000000c30000
def ew421 : Word := 0xc300c300000000
def ew422 : Word := 0xc300c300c000c0
def ew423 : Word := 0xc3c30000000000
def ew424 : Word := 0xc80000000000c8
def ew425 : Word := 0xc8000000c80000
def ew426 : Word := 0xc800c800c800c8
def ew427 : Word := 0xcc000000000000
def ew428 : Word := 0xcc000000000088
def ew429 : Word := 0xcc0000000000c0
def ew430 : Word := 0xcc0000000000c8
def ew431 : Word := 0xcc00000000cc00
def ew432 : Word := 0xcc000000880000
def ew433 : Word := 0xcc000000cc0000
def ew434 : Word := 0xcc000033000000
def ew435 : Word := 0xcc0000cc000000
def ew436 : Word := 0xcc003300000000
def ew437 : Word := 0xcc00cc00000000
def ew438 : Word := 0xcc00cc00c000c0
def ew439 : Word := 0xcc00cc00cc00cc
def ew440 : Word := 0xcc00cccc00cc00
def ew441 : Word := 0xcc330000000000
def ew442 : Word := 0xcccc0000000000
def ew443 : Word := 0xcccc0000cccc00
def ew444 : Word := 0xf000000000f000
def ew445 : Word := 0xf00000000f0000
def ew446 : Word := 0xf0000000f00000
def ew447 : Word := 0xf000000f000000
def ew448 : Word := 0xf000f000000000
def ew449 : Word := 0xf000f000f000f0
def ew450 : Word := 0xf000f0f000f000
def ew451 : Word := 0xf00f0000000000
def ew452 : Word := 0xf0f00000000000
def ew453 : Word := 0xf0f00000f0f000
def ew454 : Word := 0xfafa0000fafa00
def ew455 : Word := 0xff000000000000
def ew456 : Word := 0xff000000ff0000
def ew457 : Word := 0xff0000ff000000
def ew458 : Word := 0xff00ff00000000
def ew459 : Word := 0xffff0000000000
def ew460 : Word := 0x200020002000200
def ew461 : Word := 0x202000002020000
def ew462 : Word := 0x202020200000000
def ew463 : Word := 0x202020202020202
def ew464 : Word := 0x202020280808080
def ew465 : Word := 0x202080802020808
def ew466 : Word := 0x202080820208080
def ew467 : Word := 0x202808002028080
def ew468 : Word := 0x208000002080000
def ew469 : Word := 0x208020800000000
def ew470 : Word := 0x208020802000200
def ew471 : Word := 0x208020802080000
def ew472 : Word := 0x208020802080208
def ew473 : Word := 0x208208002082080
def ew474 : Word := 0x220022002200220
def ew475 : Word := 0x260026000000000
def ew476 : Word := 0x280028002800280
def ew477 : Word := 0x300030003000300
def ew478 : Word := 0x3000300c000c000
def ew479 : Word := 0x3000c003000c000
def ew480 : Word := 0x300300003003000
def ew481 : Word := 0x300c0000300c000
def ew482 : Word := 0x3020c0803020c08
def ew483 : Word := 0x303000003030000
def ew484 : Word := 0x303000030300000
def ew485 : Word := 0x3030000c0c00000
def ew486 : Word := 0x303030300000000
def ew487 : Word := 0x303030303000300
def ew488 : Word := 0x303080803030808
def ew489 : Word := 0x3030c0003030c00
def ew490 : Word := 0x3030c0c00000000
def ew491 : Word := 0x3030c0c03000c00
def ew492 : Word := 0x303c0c000000000
def ew493 : Word := 0x30c000000000000
def ew494 : Word := 0x30c000002080000
def ew495 : Word := 0x30c0000030c0000
def ew496 : Word := 0x30c030c00000000
def ew497 : Word := 0x30c030c03000300
def ew498 : Word := 0x30c30c000000000
def ew499 : Word := 0x3c0000003c00000
def ew500 : Word := 0x3c003c000000000
def ew501 : Word := 0x400040004000400
def ew502 : Word := 0x400040004400440
def ew503 : Word := 0x400040008000800
def ew504 : Word := 0x404040400000000
def ew505 : Word := 0x404040404040404
def ew506 : Word := 0x404040440404040
def ew507 : Word := 0x404404004044040
def ew508 : Word := 0x440000004400000
def ew509 : Word := 0x440044000000000
def ew510 : Word := 0x440044000400040
def ew511 : Word := 0x440044004400440
def ew512 : Word := 0x440044008800880
def ew513 : Word := 0x440088004400880
def ew514 : Word := 0x50000000a000000
def ew515 : Word := 0x500050000000000
def ew516 : Word := 0x500050005000500
def ew517 : Word := 0x50005000a000a00
def ew518 : Word := 0x5000a0005000a00
def ew519 : Word := 0x5050a0a00000000
def ew520 : Word := 0x550000005500000
def ew521 : Word := 0x55000000aa00000
def ew522 : Word := 0x550055000000000
def ew523 : Word := 0x5500aa000000000
def ew524 : Word := 0x600000006000000
def ew525 : Word := 0x600000006600000
def ew526 : Word := 0x600060000000000
def ew527 : Word := 0x600060006000600
def ew528 : Word := 0x600060060006000
def ew529 : Word := 0x600600006006000
def ew530 : Word := 0x606000000000000
def ew531 : Word := 0x606000006060000
def ew532 : Word := 0x606000060600000
def ew533 : Word := 0x606060600000000
def ew534 : Word := 0x606606000000000
def ew535 : Word := 0x620000006200000
def ew536 : Word := 0x640044006400440
def ew537 : Word := 0x660000000000000
def ew538 : Word := 0x660000006000000
def ew539 : Word := 0x660000006600000
def ew540 : Word := 0x660004006600040
def ew541 : Word := 0x660006006600000
def ew542 : Word := 0x660060006000600
def ew543 : Word := 0x660060006600600
def ew544 : Word := 0x660066000000000
def ew545 : Word := 0x660066004000400
def ew546 : Word := 0x660066006000000
def ew547 : Word := 0x660066006000600
def ew548 : Word := 0x660066006600000
def ew549 : Word := 0x800020008000200
def ew550 : Word := 0x800080002000200
def ew551 : Word := 0x800080004000400
def ew552 : Word := 0x802080208020802
def ew553 : Word := 0x802080280208020
def ew554 : Word := 0x808000000000808
def ew555 : Word := 0x808000004040000
def ew556 : Word := 0x808000008080000
def ew557 : Word := 0x808020200000000
def ew558 : Word := 0x808020208080202
def ew559 : Word := 0x808020280802020
def ew560 : Word := 0x808080800000000
def ew561 : Word := 0x808080802020202
def ew562 : Word := 0x808080808080808
def ew563 : Word := 0x808080880808080
def ew564 : Word := 0x808808008088080
def ew565 : Word := 0x840084008400840
def ew566 : Word := 0x880022008800220
def ew567 : Word := 0x880088002200220
def ew568 : Word := 0x880088008800880
def ew569 : Word := 0x8c008c008c008c0
def ew570 : Word := 0xa00000000000a00
def ew571 : Word := 0xa000a000a000a00
def ew572 : Word := 0xa0a00000a0a0000
def ew573 : Word := 0xa0a0a0a00000000
def ew574 : Word := 0xa0a0a0a0a0a0a0a
def ew575 : Word := 0xa5000000a500000
def ew576 : Word := 0xa500a5000000000
def ew577 : Word := 0xaa000a00aa000a0
def ew578 : Word := 0xaa00aa00aa00aa0
def ew579 : Word := 0xaa00fa00aa00fa0
def ew580 : Word := 0xc00000000000c00
def ew581 : Word := 0xc00000003000000
def ew582 : Word := 0xc00030000000000
def ew583 : Word := 0xc0003000c000300
def ew584 : Word := 0xc000300c0003000
def ew585 : Word := 0xc000c0000000000
def ew586 : Word := 0xc000c0003000300
def ew587 : Word := 0xc000c000c000c00
def ew588 : Word := 0xc000c00c000c000
def ew589 : Word := 0xc00c0000c00c000
def ew590 : Word := 0xc020c020c020c02
def ew591 : Word := 0xc0300000c030000
def ew592 : Word := 0xc030000c0300000
def ew593 : Word := 0xc030c0300000000
def ew594 : Word := 0xc08000000000c08
def ew595 : Word := 0xc080c080c080c08
def ew596 : Word := 0xc0c000000000000
def ew597 : Word := 0xc0c000000000808
def ew598 : Word := 0xc0c000000000c00
def ew599 : Word := 0xc0c000000000c08
def ew600 : Word := 0xc0c000003030000
def ew601 : Word := 0xc0c00000c0c0000
def ew602 : Word := 0xc0c0000c0c00000
def ew603 : Word := 0xc0c030300000000
def ew604 : Word := 0xc0c0c0c00000000
def ew605 : Word := 0xc0c0c0c0c0c0c0c
def ew606 : Word := 0xc0cc0c000000000
def ew607 : Word := 0xcc0000003300000
def ew608 : Word := 0xcc000000cc00000
def ew609 : Word := 0xcc000c00cc000c0
def ew610 : Word := 0xcc0033000000000
def ew611 : Word := 0xcc008c00cc008c0
def ew612 : Word := 0xcc00cc000000000
def ew613 : Word := 0xcc00cc00cc00cc0
def ew614 : Word := 0xcc00fc00cc00fc0
def ew615 : Word := 0xd000d000d000d00
def ew616 : Word := 0xea00ea00ea00ea0
def ew617 : Word := 0xee00ce00ee00ce0
def ew618 : Word := 0xf00000000000000
def ew619 : Word := 0xf0000000f000000
def ew620 : Word := 0xf000f0000000000
def ew621 : Word := 0xf000f000f000f00
def ew622 : Word := 0xf0f000000000000
def ew623 : Word := 0xf0f00000a0a0000
def ew624 : Word := 0xf0f00000f0f0000
def ew625 : Word := 0xf0f0f0f00000000
def ew626 : Word := 0xff000000ff00000
def ew627 : Word := 0xff00ff000000000
def ew628 : Word := 0xff00ff005000500
def ew629 : Word := 0xff00ff00c000c00
def ew630 : Word := 0xff00ff00d000d00
def ew631 : Word := 0x1010404010104040
def ew632 : Word := 0x1010404020208080
def ew633 : Word := 0x1020408010204080
def ew634 : Word := 0x1040000010400000
def ew635 : Word := 0x1040000030c00000
def ew636 : Word := 0x1040104010401040
def ew637 : Word := 0x1040104020802080
def ew638 : Word := 0x1040208010402080
def ew639 : Word := 0x1048104010481040
def ew640 : Word := 0x1100110022002200
def ew641 : Word := 0x1100220011002200
def ew642 : Word := 0x1100440011004400
def ew643 : Word := 0x1100440022008800
def ew644 : Word := 0x1110444011104440
def ew645 : Word := 0x1111000022220000
def ew646 : Word := 0x1111000055550000
def ew647 : Word := 0x1111222200000000
def ew648 : Word := 0x1111404011114040
def ew649 : Word := 0x1111440011114400
def ew650 : Word := 0x1111444400000000
def ew651 : Word := 0x1111444411004400
def ew652 : Word := 0x1122000011220000
def ew653 : Word := 0x1122448800000000
def ew654 : Word := 0x1144000000000000
def ew655 : Word := 0x1144000011440000
def ew656 : Word := 0x1144000022880000
def ew657 : Word := 0x1144114400000000
def ew658 : Word := 0x1144228800000000
def ew659 : Word := 0x1200000012000000
def ew660 : Word := 0x1200120000000000
def ew661 : Word := 0x1200120012000000
def ew662 : Word := 0x1200120012001200
def ew663 : Word := 0x1200480012004800
def ew664 : Word := 0x1212000012120000
def ew665 : Word := 0x1212484800000000
def ew666 : Word := 0x1212484812004800
def ew667 : Word := 0x1248000000000000
def ew668 : Word := 0x1248000012000000
def ew669 : Word := 0x1248000012480000
def ew670 : Word := 0x1248120012480000
def ew671 : Word := 0x1248120012481200
def ew672 : Word := 0x1248124800000000
def ew673 : Word := 0x1248124812000000
def ew674 : Word := 0x1248124812001200
def ew675 : Word := 0x1248124812480000
def ew676 : Word := 0x13134c4c13004c00
def ew677 : Word := 0x134c000000000000
def ew678 : Word := 0x2002800820028008
def ew679 : Word := 0x2020202020202020
def ew680 : Word := 0x2020202040404040
def ew681 : Word := 0x2020404020204040
def ew682 : Word := 0x2020808010104040
def ew683 : Word := 0x2020808020208080
def ew684 : Word := 0x2040204020402040
def ew685 : Word := 0x2080000020800000
def ew686 : Word := 0x2080020820800208
def ew687 : Word := 0x2080104020801040
def ew688 : Word := 0x2080208002080208
def ew689 : Word := 0x2080208020802080
def ew690 : Word := 0x2200110022001100
def ew691 : Word := 0x2200220022002200
def ew692 : Word := 0x2200220022882288
def ew693 : Word := 0x2200220044004400
def ew694 : Word := 0x2200440022004400
def ew695 : Word := 0x2200880000220088
def ew696 : Word := 0x2200880011004400
def ew697 : Word := 0x2202880822028808
def ew698 : Word := 0x2220888022208880
def ew699 : Word := 0x2222000000008888
def ew700 : Word := 0x2222000011110000
def ew701 : Word := 0x2222000022220000
def ew702 : Word := 0x2222000044440000
def ew703 : Word := 0x2222080822220808
def ew704 : Word := 0x2222222200000000
def ew705 : Word := 0x2222222288888888
def ew706 : Word := 0x2222444400000000
def ew707 : Word := 0x2222808022228080
def ew708 : Word := 0x2222880022228800
def ew709 : Word := 0x2222888800000000
def ew710 : Word := 0x2222888822008800
def ew711 : Word := 0x2222888822228888
def ew712 : Word := 0x222288883232c8c8
def ew713 : Word := 0x2222c8c82222c8c8
def ew714 : Word := 0x223288c8223288c8
def ew715 : Word := 0x2244000022440000
def ew716 : Word := 0x2244224400000000
def ew717 : Word := 0x2288000000000000
def ew718 : Word := 0x2288000000002288
def ew719 : Word := 0x2288000022880000
def ew720 : Word := 0x2288114400000000
def ew721 : Word := 0x2288228800000000
def ew722 : Word := 0x2288228822002200
def ew723 : Word := 0x2288228822882288
def ew724 : Word := 0x2828000028280000
def ew725 : Word := 0x3000030030000300
def ew726 : Word := 0x3000300003000300
def ew727 : Word := 0x3000c000003000c0
def ew728 : Word := 0x3000c0003000c000
def ew729 : Word := 0x3003000030030000
def ew730 : Word := 0x3003c00c00000000
def ew731 : Word := 0x3010c0403010c040
def ew732 : Word := 0x3020c0803020c080
def ew733 : Word := 0x303000000000c0c0
def ew734 : Word := 0x3030000030300000
def ew735 : Word := 0x30303030c0c0c0c0
def ew736 : Word := 0x3030404030304040
def ew737 : Word := 0x3030808030308080
def ew738 : Word := 0x3030c0003030c000
def ew739 : Word := 0x3030c0c000000000
def ew740 : Word := 0x3030c0c020208080
def ew741 : Word := 0x3030c0c03000c000
def ew742 : Word := 0x3030c0c03030c0c0
def ew743 : Word := 0x3030c8c83030c8c8
def ew744 : Word := 0x3032c0c83032c0c8
def ew745 : Word := 0x30c0000000000000
def ew746 : Word := 0x30c00000000030c0
def ew747 : Word := 0x30c00000030c0000
def ew748 : Word := 0x30c0000020800000
def ew749 : Word := 0x30c0000030c00000
def ew750 : Word := 0x30c0030c00000000
def ew751 : Word := 0x30c030c000000000
def ew752 : Word := 0x30c030c030c030c0
def ew753 : Word := 0x30cc30cc30c030c0
def ew754 : Word := 0x3232c8c83200c800
def ew755 : Word := 0x3232c8c83232c8c8
def ew756 : Word := 0x32c8000000000000
def ew757 : Word := 0x32c8000030c00000
def ew758 : Word := 0x32c8000032c80000
def ew759 : Word := 0x3300000000003300
def ew760 : Word := 0x330000000000cc00
def ew761 : Word := 0x3300000000330000
def ew762 : Word := 0x3300000033000000
def ew763 : Word := 0x3300000033c00000
def ew764 : Word := 0x3300330000000000
def ew765 : Word := 0x3300330033003300
def ew766 : Word := 0x3300330033883388
def ew767 : Word := 0x33003300cc00cc00
def ew768 : Word := 0x3300cc0000000000
def ew769 : Word := 0x3300cc003300cc00
def ew770 : Word := 0x3300cc883300cc88
def ew771 : Word := 0x3300ccc03300ccc0
def ew772 : Word := 0x3302cc083302cc08
def ew773 : Word := 0x330c000033000000
def ew774 : Word := 0x330c330c33003300
def ew775 : Word := 0x3310cc403310cc40
def ew776 : Word := 0x3320cc803320cc80
def ew777 : Word := 0x3322cc883322cc88
def ew778 : Word := 0x3330cc803330cc80
def ew779 : Word := 0x3330ccc03320cc80
def ew780 : Word := 0x3330ccc03330ccc0
def ew781 : Word := 0x3333000000000000
def ew782 : Word := 0x3333000033000000
def ew783 : Word := 0x3333000033330000
def ew784 : Word := 0x33330000cccc0000
def ew785 : Word := 0x3333008833330088
def ew786 : Word := 0x333300c0333300c0
def ew787 : Word := 0x3333080833330808
def ew788 : Word := 0x3333333300000000
def ew789 : Word := 0x3333404033334040
def ew790 : Word := 0x3333444433004400
def ew791 : Word := 0x3333808033338080
def ew792 : Word := 0x3333888833338888
def ew793 : Word := 0x3333c0c03300c000
def ew794 : Word := 0x3333c0c03333c0c0
def ew795 : Word := 0x3333cc003333cc00
def ew796 : Word := 0x3333cccc00000000
def ew797 : Word := 0x3333cccc22228888
def ew798 : Word := 0x3333cccc3300cc00
def ew799 : Word := 0x3333cccc3320cc80
def ew800 : Word := 0x3344334400000000
def ew801 : Word := 0x3380000033800000
def ew802 : Word := 0x3388000033000000
def ew803 : Word := 0x3388338833003300
def ew804 : Word := 0x33c033c000000000
def ew805 : Word := 0x33c033c033c033c0
def ew806 : Word := 0x33cc000000000000
def ew807 : Word := 0x33cc000020800000
def ew808 : Word := 0x33cc000022880000
def ew809 : Word := 0x33cc000030c00000
def ew810 : Word := 0x33cc000033cc0000
def ew811 : Word := 0x33cc33cc00000000
def ew812 : Word := 0x33cc33cc30c030c0
def ew813 : Word := 0x33cc33cc33003300
def ew814 : Word := 0x3c0000003c000000
def ew815 : Word := 0x3c3c000000000000
def ew816 : Word := 0x4010401080208020
def ew817 : Word := 0x4040000000004040
def ew818 : Word := 0x4040040440400404
def ew819 : Word := 0x4040080840400808
def ew820 : Word := 0x4040101040401010
def ew821 : Word := 0x4040101080802020
def ew822 : Word := 0x4040202040402020
def ew823 : Word := 0x4040404040404040
def ew824 : Word := 0x4040808040408080
def ew825 : Word := 0x4100820041008200
def ew826 : Word := 0x4141000041410000
def ew827 : Word := 0x4141828200000000
def ew828 : Word := 0x4400000000004400
def ew829 : Word := 0x4400110088002200
def ew830 : Word := 0x4400220044002200
def ew831 : Word := 0x4400440000440044
def ew832 : Word := 0x4400440044004400
def ew833 : Word := 0x4400440088008800
def ew834 : Word := 0x4411000088220000
def ew835 : Word := 0x4411441100000000
def ew836 : Word := 0x4440000000004440
def ew837 : Word := 0x4440444044404440
def ew838 : Word := 0x4444000000000000
def ew839 : Word := 0x4444000000004040
def ew840 : Word := 0x4444000000004400
def ew841 : Word := 0x4444000000004440
def ew842 : Word := 0x4444000000004444
def ew843 : Word := 0x4444000044440000
def ew844 : Word := 0x4444000088880000
def ew845 : Word := 0x44440000cccc0000
def ew846 : Word := 0x4444111100000000
def ew847 : Word := 0x4444222200000000
def ew848 : Word := 0x4444333300000000
def ew849 : Word := 0x4444444400000000
def ew850 : Word := 0x4444444444444444
def ew851 : Word := 0x4444888800000000
def ew852 : Word := 0x4444888844008800
def ew853 : Word := 0x4444888844448888
def ew854 : Word := 0x4444aaaa44448888
def ew855 : Word := 0x4800120048001200
def ew856 : Word := 0x4848000048480000
def ew857 : Word := 0x4848121200000000
def ew858 : Word := 0x50000a0050000a00
def ew859 : Word := 0x5050000000005050
def ew860 : Word := 0x5050000050500000
def ew861 : Word := 0x50500a0a00000000
def ew862 : Word := 0x5050a0a000000000
def ew863 : Word := 0x5050a0a00000a0a0
def ew864 : Word := 0x5050a0a05050a0a0
def ew865 : Word := 0x5500000000005500
def ew866 : Word := 0x5500550055005500
def ew867 : Word := 0x5500aa0000000000
def ew868 : Word := 0x5500aa0044008800
def ew869 : Word := 0x5500aa005500aa00
def ew870 : Word := 0x5550aaa05050a0a0
def ew871 : Word := 0x5550aaa05500aa00
def ew872 : Word := 0x5555000000000000
def ew873 : Word := 0x5555000055550000
def ew874 : Word := 0x5555888855558888
def ew875 : Word := 0x5555a0a05555a0a0
def ew876 : Word := 0x5555aaaa00000000
def ew877 : Word := 0x5555aaaa44448888
def ew878 : Word := 0x5555aaaa5050a0a0
def ew879 : Word := 0x5555aaaa5500aa00
def ew880 : Word := 0x5555aaaa55550000
def ew881 : Word := 0x6000060060000600
def ew882 : Word := 0x6000600000600060
def ew883 : Word := 0x6060000000006060
def ew884 : Word := 0x6060000060600000
def ew885 : Word := 0x6060060600000000
def ew886 : Word := 0x6060606000000000
def ew887 : Word := 0x6060606060606060
def ew888 : Word := 0x6600000000006600
def ew889 : Word := 0x6600000000660000
def ew890 : Word := 0x6600000066000000
def ew891 : Word := 0x6600660000000000
def ew892 : Word := 0x6600660066006600
def ew893 : Word := 0x6622662266006600
def ew894 : Word := 0x6644664466446644
def ew895 : Word := 0x6666000000000000
def ew896 : Word := 0x6666000066660000
def ew897 : Word := 0x6666606066666060
def ew898 : Word := 0x6666666600000000
def ew899 : Word := 0x8008200280082002
def ew900 : Word := 0x8020401080204010
def ew901 : Word := 0x8020802008020802
def ew902 : Word := 0x8020802040104010
def ew903 : Word := 0x8040201080402010
def ew904 : Word := 0x8040804080408040
def ew905 : Word := 0x8080020280800202
def ew906 : Word := 0x8080080880800808
def ew907 : Word := 0x8080202040401010
def ew908 : Word := 0x8080202080802020
def ew909 : Word := 0x8080404080804040
def ew910 : Word := 0x8080808040404040
def ew911 : Word := 0x8080808080808080
def ew912 : Word := 0x8200008282000082
def ew913 : Word := 0x8200410082004100
def ew914 : Word := 0x8200820041004100
def ew915 : Word := 0x8200820082008200
def ew916 : Word := 0x8241000082410000
def ew917 : Word := 0x8241824100000000
def ew918 : Word := 0x8282000000008282
def ew919 : Word := 0x8282000041410000
def ew920 : Word := 0x8282000082820000
def ew921 : Word := 0x8282414100000000
def ew922 : Word := 0x8282828200000000
def ew923 : Word := 0x8282828282008200
def ew924 : Word := 0x8282828282828282
def ew925 : Word := 0x8800220044001100
def ew926 : Word := 0x8800220088002200
def ew927 : Word := 0x8800440088004400
def ew928 : Word := 0x8800880000220022
def ew929 : Word := 0x8800880000880088
def ew930 : Word := 0x8800880044004400
def ew931 : Word := 0x8800880088008800
def ew932 : Word := 0x8822000000008822
def ew933 : Word := 0x8822000044110000
def ew934 : Word := 0x8822000088220000
def ew935 : Word := 0x8822441100000000
def ew936 : Word := 0x8822882200000000
def ew937 : Word := 0x8822882288228822
def ew938 : Word := 0x8844000088440000
def ew939 : Word := 0x8844221100000000
def ew940 : Word := 0x8844884488448844
def ew941 : Word := 0x8888000000002222
def ew942 : Word := 0x8888000000008888
def ew943 : Word := 0x8888000022220000
def ew944 : Word := 0x8888000044440000
def ew945 : Word := 0x8888000088880000
def ew946 : Word := 0x8888222200000000
def ew947 : Word := 0x8888222288882222
def ew948 : Word := 0x8888444400000000
def ew949 : Word := 0x8888888800000000
def ew950 : Word := 0x8888888822222222
def ew951 : Word := 0x8888888888888888
def ew952 : Word := 0xa050a050a050a050
def ew953 : Word := 0xa0a00a0aa0a00a0a
def ew954 : Word := 0xa0a0a0a0a0a0a0a0
def ew955 : Word := 0xaa00aa00aa00aa00
def ew956 : Word := 0xaa550000aa550000
def ew957 : Word := 0xaa55aa5500000000
def ew958 : Word := 0xaaaa00000000aaaa
def ew959 : Word := 0xaaaa0000aaaa0000
def ew960 : Word := 0xaaaaaaaa00000000
def ew961 : Word := 0xaaaaaaaaaaaaaaaa
def ew962 : Word := 0xc00000c0c00000c0
def ew963 : Word := 0xc0000300c0000300
def ew964 : Word := 0xc0000c00c0000c00
def ew965 : Word := 0xc0003000c0003000
def ew966 : Word := 0xc000c00000300030
def ew967 : Word := 0xc000c00000c000c0
def ew968 : Word := 0xc000c0000c000c00
def ew969 : Word := 0xc00c0000c00c0000
def ew970 : Word := 0xc00c300300000000
def ew971 : Word := 0xc03000000000c030
def ew972 : Word := 0xc03000000c030000
def ew973 : Word := 0xc030c03000000000
def ew974 : Word := 0xc030c030c030c030
def ew975 : Word := 0xc080cc88c080cc88
def ew976 : Word := 0xc0c0000000003030
def ew977 : Word := 0xc0c000000000c0c0
def ew978 : Word := 0xc0c0000030300000
def ew979 : Word := 0xc0c00000c0c00000
def ew980 : Word := 0xc0c0030300000000
def ew981 : Word := 0xc0c00c0c00000000
def ew982 : Word := 0xc0c00c0cc0c00c0c
def ew983 : Word := 0xc0c0303000000000
def ew984 : Word := 0xc0c03030c0c03030
def ew985 : Word := 0xc0c0c0c000000000
def ew986 : Word := 0xc0c0c0c030303030
def ew987 : Word := 0xc0c0c0c0c0c0c0c0
def ew988 : Word := 0xc0c8c0c8c0c8c0c8
def ew989 : Word := 0xc30000000000c300
def ew990 : Word := 0xc3000000c3000000
def ew991 : Word := 0xc30000c300000000
def ew992 : Word := 0xc300c300c300c300
def ew993 : Word := 0xc300c300c382c382
def ew994 : Word := 0xc3c0c3c0c3c0c3c0
def ew995 : Word := 0xc3c3000000000000
def ew996 : Word := 0xc3c30000c3c30000
def ew997 : Word := 0xc3c3c0c0c3c3c0c0
def ew998 : Word := 0xc3c3c3c300000000
def ew999 : Word := 0xc3c3c3c300820082
def ew1000 : Word := 0xc3c3c3c3c0c0c0c0
def ew1001 : Word := 0xc3c3c3c3c300c300
def ew1002 : Word := 0xc800c800c8c8c8c8
def ew1003 : Word := 0xc830c830c830c830
def ew1004 : Word := 0xc8c800000000c8c8
def ew1005 : Word := 0xc8c8c8c800000000
def ew1006 : Word := 0xc8c8c8c8c8c8c8c8
def ew1007 : Word := 0xcc00000000003300
def ew1008 : Word := 0xcc0000000000cc00
def ew1009 : Word := 0xcc00000000330000
def ew1010 : Word := 0xcc00000000cc0000
def ew1011 : Word := 0xcc00000033000000
def ew1012 : Word := 0xcc000000cc000000
def ew1013 : Word := 0xcc00330000000000
def ew1014 : Word := 0xcc003300cc003300
def ew1015 : Word := 0xcc00cc0000000000
def ew1016 : Word := 0xcc00cc0033003300
def ew1017 : Word := 0xcc00cc00cc00cc00
def ew1018 : Word := 0xcc08cc08cc08cc08
def ew1019 : Word := 0xcc22cc22cc22cc22
def ew1020 : Word := 0xcc33000000000000
def ew1021 : Word := 0xcc330000cc330000
def ew1022 : Word := 0xcc33cc3300000000
def ew1023 : Word := 0xcc8800000000cc88
def ew1024 : Word := 0xcc880000cc880000
def ew1025 : Word := 0xcc88cc88cc88cc88
def ew1026 : Word := 0xccc000000000ccc0
def ew1027 : Word := 0xccc03330ccc03330
def ew1028 : Word := 0xccc0ccc0ccc0ccc0
def ew1029 : Word := 0xccc800000000ccc8
def ew1030 : Word := 0xccc8ccc8ccc8ccc8
def ew1031 : Word := 0xcccc000000000000
def ew1032 : Word := 0xcccc000000008888
def ew1033 : Word := 0xcccc00000000c0c0
def ew1034 : Word := 0xcccc00000000c8c8
def ew1035 : Word := 0xcccc00000000cc00
def ew1036 : Word := 0xcccc00000000cc88
def ew1037 : Word := 0xcccc00000000ccc0
def ew1038 : Word := 0xcccc00000000cccc
def ew1039 : Word := 0xcccc000033330000
def ew1040 : Word := 0xcccc0000cccc0000
def ew1041 : Word := 0xcccc333300000000
def ew1042 : Word := 0xccccc0c0ccccc0c0
def ew1043 : Word := 0xcccccccc00000000
def ew1044 : Word := 0xcccccccccc00cc00
def ew1045 : Word := 0xcccccccccccccccc
def ew1046 : Word := 0xf0000f00f0000f00
def ew1047 : Word := 0xf000f000f000f000
def ew1048 : Word := 0xf0f000000000f0f0
def ew1049 : Word := 0xf0f00000f0f00000
def ew1050 : Word := 0xf0f00f0f00000000
def ew1051 : Word := 0xf0f0f0f000000000
def ew1052 : Word := 0xf0f0f0f0f0f0f0f0
def ew1053 : Word := 0xfafa0000fafa0000
def ew1054 : Word := 0xff0000000000ff00
def ew1055 : Word := 0xff000000ff000000
def ew1056 : Word := 0xff00ff0000000000
def ew1057 : Word := 0xff00ff00ff00ff00
def ew1058 : Word := 0xffaaffaaffaaffaa
def ew1059 : Word := 0xffff000000000000
def ew1060 : Word := 0xffff0000aaaa0000
def ew1061 : Word := 0xffff0000f0f00000
def ew1062 : Word := 0xffff0000ffff0000
def ew1063 : Word := 0xffffffff00000000

def labelsBlock0 : Array Nat := #[0x1,0x3,0x5,0x9,0xd,0x11,0x15,0x19,0x1d,0x21,0x25,0x29,0x2d,0x31,0x35,0x39]
def labelsBlock1 : Array Nat := #[0x3d,0x41,0x45,0x49,0x4d,0x51,0x55,0x59,0x5d,0x61,0x65,0x69,0x6d,0x71,0x75,0x79]
def labelsBlock2 : Array Nat := #[0x7d,0x81,0x85,0x89,0x8d,0x91,0x95,0x99,0x9d,0xa1,0xa5,0xa9,0xad,0xb1,0xb5,0xb9]
def labelsBlock3 : Array Nat := #[0xbd,0xc1,0xc5,0xc9,0xcd,0xd1,0xd5,0xd9,0xdd,0xe1,0xe5,0xe9,0xed,0xf1,0xf5,0xf9]
def labelsBlock4 : Array Nat := #[0xfd,0x101,0x105,0x109,0x10d,0x111,0x115,0x119,0x11d,0x121,0x125,0x129,0x12d,0x131,0x135,0x139]
def labelsBlock5 : Array Nat := #[0x13d,0x141,0x145,0x149,0x14d,0x151,0x155,0x159,0x15d,0x161,0x165,0x169,0x16d,0x171,0x175,0x179]
def labelsBlock6 : Array Nat := #[0x17d,0x181,0x185,0x189,0x18d,0x191,0x195,0x199,0x19d,0x1a1,0x1a5,0x1a9,0x1ad,0x1b1,0x1b5,0x1b9]
def labelsBlock7 : Array Nat := #[0x1bd,0x1c1,0x1c5,0x1c9,0x1cd,0x1d1,0x1d5,0x1d9,0x1dd,0x1e1,0x1e5,0x1e9,0x1ed,0x1f1,0x1f5,0x1f9]
def labelsBlock8 : Array Nat := #[0x1fd,0x201,0x205,0x209,0x20d,0x211,0x215,0x219,0x21d,0x221,0x225,0x229,0x22d,0x231,0x235,0x239]
def labelsBlock9 : Array Nat := #[0x23d,0x241,0x245,0x249,0x24d,0x251,0x255,0x259,0x25d,0x261,0x265,0x269,0x26d,0x271,0x275,0x279]
def labelsBlock10 : Array Nat := #[0x27d,0x281,0x285,0x289,0x28d,0x291,0x295,0x299,0x29d,0x2a1,0x2a5,0x2a9,0x2ad,0x2b1,0x2b5,0x2b9]
def labelsBlock11 : Array Nat := #[0x2bd,0x2c1,0x2c5,0x2c9,0x2cd,0x2d1,0x2d5,0x2d9,0x2dd,0x2e1,0x2e5,0x2e9,0x2ed,0x2f1,0x2f5,0x2f9]
def labelsBlock12 : Array Nat := #[0x2fd,0x301,0x305,0x309,0x30d,0x311,0x315,0x319,0x31d,0x321,0x325,0x329,0x32d,0x331,0x335,0x339]
def labelsBlock13 : Array Nat := #[0x33d,0x341,0x345,0x349,0x34d,0x351,0x355,0x359,0x35d,0x361,0x365,0x369,0x36d,0x371,0x375,0x379]
def labelsBlock14 : Array Nat := #[0x37d,0x381,0x385,0x389,0x38d,0x391,0x395,0x399,0x39d,0x3a1,0x3a5,0x3a9,0x3ad,0x3b1,0x3b5,0x3b9]
def labelsBlock15 : Array Nat := #[0x3bd,0x3c1,0x3c5,0x3c9,0x3cd,0x3d1,0x3d5,0x3d9,0x3dd,0x3e1,0x3e5,0x3e9,0x3ed,0x3f1,0x3f5,0x3f9]
def labelsBlock16 : Array Nat := #[0x3fd,0x401,0x405,0x409,0x40d,0x411,0x415,0x419,0x41d,0x421,0x425,0x429,0x42d,0x431,0x435,0x439]
def labelsBlock17 : Array Nat := #[0x43d,0x441,0x445,0x449,0x44d,0x451,0x455,0x459,0x45d,0x461,0x465,0x469,0x46d,0x471,0x475,0x479]
def labelsBlock18 : Array Nat := #[0x47d,0x481,0x485,0x489,0x48d,0x491,0x495,0x499,0x49d,0x4a1,0x4a5,0x4a9,0x4ad,0x4b1,0x4b5,0x4b9]
def labelsBlock19 : Array Nat := #[0x4bd,0x4c1,0x4c5,0x4c9,0x4cd,0x4d1,0x4d5,0x4d9,0x4dd,0x4e1,0x4e5,0x4e9,0x4ed,0x4f1,0x4f5,0x4f9]
def labelsBlock20 : Array Nat := #[0x4fd,0x500,0x501,0x504,0x505,0x508,0x509,0x50c,0x50d,0x510,0x511,0x515,0x519,0x51d,0x521,0x525]
def labelsBlock21 : Array Nat := #[0x529,0x52d,0x531,0x535,0x539,0x53d,0x541,0x545,0x549,0x54d,0x551,0x555,0x559,0x55d,0x561,0x565]
def labelsBlock22 : Array Nat := #[0x569,0x56d,0x571,0x575,0x579,0x57d,0x581,0x585,0x589,0x58d,0x591,0x595,0x599,0x59d,0x5a1,0x5a5]
def labelsBlock23 : Array Nat := #[0x5a9,0x5ad,0x5b1,0x5b5,0x5b9,0x5bd,0x5c1,0x5c5,0x5c9,0x5cd,0x5d1,0x5d5,0x5d9,0x5dd,0x5e1,0x5e5]
def labelsBlock24 : Array Nat := #[0x5e9,0x5ed,0x5f1,0x5f5,0x5f9,0x5fd,0x600,0x601,0x605,0x609,0x60d,0x611,0x614,0x615,0x619,0x61d]
def labelsBlock25 : Array Nat := #[0x621,0x625,0x629,0x62d,0x631,0x635,0x639,0x63d,0x641,0x645,0x649,0x64d,0x651,0x655,0x659,0x65d]
def labelsBlock26 : Array Nat := #[0x661,0x665,0x669,0x66d,0x671,0x675,0x679,0x67d,0x681,0x685,0x689,0x68d,0x691,0x695,0x699,0x69d]
def labelsBlock27 : Array Nat := #[0x6a1,0x6a5,0x6a9,0x6ad,0x6b1,0x6b5,0x6b9,0x6bd,0x6c1,0x6c5,0x6c9,0x6cd,0x6d1,0x6d5,0x6d9,0x6dd]
def labelsBlock28 : Array Nat := #[0x6e1,0x6e5,0x6e9,0x6ed,0x6f1,0x6f5,0x6f9,0x6fd,0x700,0x701,0x704,0x705,0x708,0x709,0x70c,0x70d]
def labelsBlock29 : Array Nat := #[0x710,0x711,0x715,0x718,0x719,0x71d,0x721,0x725,0x729,0x72d,0x731,0x735,0x739,0x73d,0x741,0x745]
def labelsBlock30 : Array Nat := #[0x749,0x74d,0x751,0x755,0x759,0x75d,0x761,0x765,0x769,0x76d,0x771,0x775,0x779,0x77d,0x781,0x785]
def labelsBlock31 : Array Nat := #[0x789,0x78d,0x791,0x795,0x799,0x79d,0x7a1,0x7a5,0x7a9,0x7ad,0x7b1,0x7b5,0x7b9,0x7bd,0x7c1,0x7c5]
def labelsBlock32 : Array Nat := #[0x7c9,0x7cd,0x7d1,0x7d5,0x7d9,0x7dd,0x7e1,0x7e5,0x7e9,0x7ed,0x7f1,0x7f5,0x7f9,0x7fd,0x801,0x805]
def labelsBlock33 : Array Nat := #[0x809,0x80d,0x811,0x814,0x815,0x819,0x81c,0x81d,0x821,0x825,0x829,0x82d,0x831,0x835,0x839,0x83d]
def labelsBlock34 : Array Nat := #[0x841,0x845,0x849,0x84d,0x851,0x855,0x859,0x85d,0x861,0x865,0x869,0x86d,0x871,0x875,0x879,0x87d]
def labelsBlock35 : Array Nat := #[0x881,0x885,0x889,0x88d,0x891,0x895,0x899,0x89d,0x8a1,0x8a5,0x8a9,0x8ad,0x8b1,0x8b5,0x8b9,0x8bd]
def labelsBlock36 : Array Nat := #[0x8c1,0x8c5,0x8c9,0x8cd,0x8d1,0x8d5,0x8d9,0x8dd,0x8e1,0x8e5,0x8e9,0x8ed,0x8f1,0x8f5,0x8f9,0x8fd]
def labelsBlock37 : Array Nat := #[0x900,0x901,0x905,0x909,0x90d,0x911,0x914,0x915,0x919,0x91c,0x91d,0x921,0x925,0x929,0x92d,0x931]
def labelsBlock38 : Array Nat := #[0x935,0x939,0x93d,0x941,0x945,0x949,0x94d,0x951,0x955,0x959,0x95d,0x961,0x965,0x969,0x96d,0x971]
def labelsBlock39 : Array Nat := #[0x975,0x979,0x97d,0x981,0x985,0x989,0x98d,0x991,0x995,0x999,0x99d,0x9a1,0x9a5,0x9a9,0x9ad,0x9b1]
def labelsBlock40 : Array Nat := #[0x9b5,0x9b9,0x9bd,0x9c1,0x9c5,0x9c9,0x9cd,0x9d1,0x9d5,0x9d9,0x9dd,0x9e1,0x9e5,0x9e9,0x9ed,0x9f1]
def labelsBlock41 : Array Nat := #[0x9f5,0x9f9,0x9fd,0xa00,0xa01,0xa05,0xa09,0xa0d,0xa11,0xa14,0xa15,0xa19,0xa1c,0xa1d,0xa21,0xa25]
def labelsBlock42 : Array Nat := #[0xa29,0xa2d,0xa31,0xa35,0xa39,0xa3d,0xa41,0xa45,0xa49,0xa4d,0xa51,0xa55,0xa59,0xa5d,0xa61,0xa65]
def labelsBlock43 : Array Nat := #[0xa69,0xa6d,0xb00,0xb04,0xb08,0xb0c,0xb10,0xb18,0xb20,0xb24,0xb28,0xc14,0xc1c,0xd00,0xd04,0xd08]
def labelsBlock44 : Array Nat := #[0xd0c,0xd10,0xd18,0xd20,0xd24,0xd28,0xd30,0xe00,0xe08,0xe0c,0xe10,0xe18,0xe20,0xe24,0xe28,0xe30]
def labelsBlock45 : Array Nat := #[0xf00,0xf04,0xf0c,0xf18,0xf20,0xf24,0x1002,0x1006,0x100a,0x100e,0x1012,0x1014,0x1016,0x101a,0x101c,0x101e]
def labelsBlock46 : Array Nat := #[0x1022,0x1026,0x102a,0x102c,0x102e,0x1032,0x1036,0x1038,0x103a,0x103e,0x1042,0x1046,0x104a,0x104e,0x1052,0x1056]
def labelsBlock47 : Array Nat := #[0x105a,0x105e,0x1062,0x1066,0x106a,0x106e,0x1072,0x1076,0x107a,0x107e,0x1082,0x108a,0x108e,0x1092,0x1096,0x109a]
def labelsBlock48 : Array Nat := #[0x109e,0x10a2,0x10a6,0x10aa,0x10ae,0x10b2,0x10b6,0x10ba,0x10be,0x10c2,0x10c6,0x10ca,0x10ce,0x10d2,0x10d6,0x10da]
def labelsBlock49 : Array Nat := #[0x10de,0x10e2,0x10e6,0x10ea,0x10ee,0x10f2,0x10f6,0x10fa,0x10fe,0x1102,0x1106,0x110a,0x110e,0x1112,0x1114,0x1116]
def labelsBlock50 : Array Nat := #[0x111a,0x111c,0x111e,0x1122,0x1126,0x112a,0x112c,0x112e,0x1132,0x1134,0x1136,0x113a,0x113e,0x1142,0x1146,0x114a]
def labelsBlock51 : Array Nat := #[0x114e,0x1152,0x1156,0x115a,0x115e,0x1162,0x1166,0x116a,0x116e,0x1172,0x117a,0x117e,0x1182,0x1186,0x118a,0x118e]
def labelsBlock52 : Array Nat := #[0x1192,0x1196,0x119a,0x119e,0x11a2,0x11a6,0x11aa,0x11ae,0x11b2,0x11b6,0x11ba,0x11be,0x11c2,0x11c6,0x11ca,0x11ce]
def labelsBlock53 : Array Nat := #[0x11d2,0x11d6,0x11da,0x11de,0x11e2,0x11e6,0x11ea,0x11ee,0x11f2,0x11f6,0x11fa,0x11fe,0x1202,0x1206,0x120a,0x120e]
def labelsBlock54 : Array Nat := #[0x1212,0x1216,0x121a,0x121c,0x121e,0x1222,0x1226,0x122a,0x122c,0x122e,0x1232,0x1236,0x1238,0x123a,0x123e,0x1242]
def labelsBlock55 : Array Nat := #[0x1246,0x124a,0x124e,0x1252,0x1256,0x125a,0x125e,0x1262,0x1266,0x126a,0x126e,0x1272,0x1276,0x127a,0x127e,0x1282]
def labelsBlock56 : Array Nat := #[0x1286,0x128a,0x128e,0x1292,0x1296,0x129a,0x129e,0x12a2,0x12a6,0x12aa,0x12ae,0x12b2,0x12b6,0x12ba,0x12be,0x12c2]
def labelsBlock57 : Array Nat := #[0x12c6,0x12ca,0x12ce,0x12d2,0x12d6,0x12da,0x12de,0x12e2,0x12e6,0x12ea,0x12ee,0x12f2,0x12f6,0x12fa,0x12fe,0x1302]
def labelsBlock58 : Array Nat := #[0x1306,0x130a,0x130e,0x1312,0x1314,0x1316,0x131a,0x131c,0x131e,0x1322,0x1326,0x132a,0x132c,0x132e,0x1332,0x1336]
def labelsBlock59 : Array Nat := #[0x133a,0x133e,0x1342,0x1346,0x134a,0x134e,0x1352,0x1356,0x1414,0x141c,0x1434,0x1438,0x1500,0x1504,0x150c,0x1510]
def labelsBlock60 : Array Nat := #[0x1518,0x1524,0x1528,0x1530,0x1540,0x1544,0x1548,0x154c,0x1550,0x1600,0x1614,0x161c,0x162c,0x1638,0x1654,0x1700]
def labelsBlock61 : Array Nat := #[0x1704,0x170c,0x1710,0x1718,0x1724,0x1728,0x1744,0x174c,0x1750,0x1758,0x1814,0x181c,0x182c,0x1838,0x1854,0x185c]
def labelsBlock62 : Array Nat := #[0x1900,0x1904,0x190c,0x1918,0x1920,0x1924,0x1928,0x1930,0x1940,0x1944,0x1948,0x194c,0x1950,0x1958,0x1960,0x1a00]
def labelsBlock63 : Array Nat := #[0x1a08,0x1a0c,0x1a18,0x1a20,0x1a24,0x1a28,0x1a30,0x1a40,0x1a44,0x1a48,0x1a4c,0x1a50,0x1a58,0x1a60,0x1b00,0x1b04]
def labelsBlock64 : Array Nat := #[0x1b0c,0x1b24,0x1b44,0x1b4c,0x1c14,0x1c1c,0x1c2c,0x1c34,0x1c38,0x1c54,0x1c5c,0x1c64,0x1c68,0x1d00,0x1d0c,0x1d18]
def labelsBlock65 : Array Nat := #[0x1d44,0x1d50,0x1d58,0x1d60,0x1d70,0x1e00,0x1e0c,0x1e10,0x1e18,0x1e20,0x1e24,0x1e30,0x1e48,0x1e50,0x1e58,0x1e60]
def labelsBlock66 : Array Nat := #[0x1e70,0x2014,0x2038,0x2054,0x2114,0x211c,0x212c,0x2134,0x2154,0x2164,0x2214,0x221c,0x222c,0x2238,0x2268,0x2314]
def labelsBlock67 : Array Nat := #[0x231c,0x232c,0x2338,0x2364,0x2414,0x241c,0x2438,0x2454,0x245c,0x2468,0x2500,0x2504,0x2508,0x250c,0x2510,0x2518]
def labelsBlock68 : Array Nat := #[0x2524,0x2544,0x2550,0x2558,0x2584,0x2590,0x2600,0x2608,0x2610,0x2618,0x2620,0x2624,0x2628,0x2630,0x2640,0x2648]
def labelsBlock69 : Array Nat := #[0x264c,0x2650,0x2658,0x2670,0x2680,0x2684,0x2688,0x268c,0x2690,0x2700,0x2704,0x270c,0x2718,0x2728,0x2744,0x2758]
def labelsBlock70 : Array Nat := #[0x2784,0x2788,0x278c,0x2834,0x2838,0x283c,0x2854,0x2864,0x2868,0x2898,0x2900,0x2904,0x2908,0x290c,0x2918,0x2920]
def labelsBlock71 : Array Nat := #[0x2924,0x2928,0x2930,0x2944,0x2960,0x2970,0x2980,0x2984,0x2988,0x298c,0x29a0,0x2a1c,0x2a2c,0x2a38,0x2a64,0x2a68]
def labelsBlock72 : Array Nat := #[0x2a6c,0x2a94,0x2a98,0x2a9c,0x2aa4,0x2b00,0x2b04,0x2b0c,0x2b18,0x2b24,0x2b28,0x2b44,0x2b4c,0x2b84,0x2b88,0x2b8c]
def labelsBlock73 : Array Nat := #[0x2ba8,0x2c1c,0x2c34,0x2c38,0x2c64,0x2c98,0x2ca4,0x2d18,0x2d20,0x2d30,0x2db0,0x2e00,0x2e10,0x2e20,0x2e28,0x2e70]
def labelsBlock74 : Array Nat := #[0x2e88,0x2ea0,0x2ea8,0x2eb0,0x3094,0x3098,0x3100,0x3104,0x310c,0x3124,0x3128,0x3140,0x3144,0x3148,0x314c,0x3160]
def labelsBlock75 : Array Nat := #[0x3180,0x3184,0x3188,0x318c,0x31a8,0x31c0,0x321c,0x322c,0x3238,0x323c,0x325c,0x3264,0x3268,0x3298,0x32c4,0x3300]
def labelsBlock76 : Array Nat := #[0x3304,0x330c,0x3318,0x3328,0x3344,0x3348,0x334c,0x3358,0x3370,0x3384,0x3388,0x338c,0x33c8,0x3414,0x341c,0x3438]
def labelsBlock77 : Array Nat := #[0x3454,0x3494,0x3498,0x349c,0x34a4,0x3500,0x3518,0x3550,0x3558,0x35c0,0x35d0,0x3600,0x3608,0x360c,0x3610,0x3618]
def labelsBlock78 : Array Nat := #[0x3628,0x3648,0x364c,0x3650,0x3658,0x3660,0x3670,0x3684,0x3688,0x368c,0x3690,0x36b0,0x36c0,0x36c8,0x36d0,0x3728]
def labelsBlock79 : Array Nat := #[0x382c,0x3838,0x3864,0x3868,0x38a4,0x38c4,0x38d8,0x3900,0x3920,0x39c8,0x3a00,0x3a08,0x3a0c,0x3a24,0x3a28,0x3a48]
def labelsBlock80 : Array Nat := #[0x3a58,0x3aa8,0x3ac8,0x3ae0,0x3c38,0x3c5c,0x3c74,0x3cb8,0x3cd8,0x3ce4,0x3df0,0x4100e2,0x41012e,0x410142,0x4101c2,0x4200aa]
def labelsBlock81 : Array Nat := #[0x4200e2,0x4200fe,0x42012e,0x420136,0x420142,0x420156,0x42017a,0x420196,0x420296,0x4202da,0x4202fa,0x4202fe,0x42031a,0x420326,0x42032e,0x420332]
def labelsBlock82 : Array Nat := #[0x420336,0x42033a,0x42033e,0x420342,0x420346,0x421136,0x421142,0x421156,0x421196,0x4212da,0x4300fe,0x430102,0x43017a,0x4301de,0x430296,0x4302be]
def labelsBlock83 : Array Nat := #[0x4302c6,0x43030a,0x43030e,0x430312,0x430316,0x430352,0x431126,0x43117a,0x432116,0x43211a,0x43217a,0x432212,0x432296,0x4322c6,0x4322ca,0x510096]
def labelsBlock84 : Array Nat := #[0x51009a,0x51009e,0x5100ba,0x5100e2,0x5101c6,0x5101ea,0x5101fe,0x510212,0x51021a,0x52008e,0x520096,0x5200b2,0x5200e2,0x520142,0x52016e,0x52017a]
def labelsBlock85 : Array Nat := #[0x520196,0x520232,0x5202da,0x5202fa,0x5202fe,0x52031a,0x520326,0x52032e,0x520332,0x520336,0x52033a,0x52033e,0x520342,0x520346,0x5210aa,0x5210b2]
def labelsBlock86 : Array Nat := #[0x5210ba,0x52110e,0x521112,0x52117a,0x5211aa,0x52121a,0x521252,0x5212da,0x530096,0x53009a,0x5300e6,0x530192,0x530212,0x53021a,0x5302be,0x5302c6]
def labelsBlock87 : Array Nat := #[0x53030a,0x53030e,0x530312,0x530316,0x530352,0x5310a6,0x5310b6,0x5310ba,0x5310e2,0x5310ea,0x53117a,0x53118a,0x5311a2,0x5311b6,0x531212,0x53121a]
def labelsBlock88 : Array Nat := #[0x531232,0x531252,0x531256,0x531296,0x5312c6,0x5320ae,0x5320b2,0x5320e2,0x532142,0x532172,0x53217a,0x53221a,0x532252,0x5322be,0x5322c6,0x5322de]
def labelsBlock89 : Array Nat := #[0x6100a2,0x6100ba,0x6100e2,0x6100fe,0x610142,0x610156,0x610196,0x610252,0x610296,0x6102da,0x6200a2,0x6200b2,0x6200e2,0x620112,0x62012e,0x62017a]
def labelsBlock90 : Array Nat := #[0x620232,0x620252,0x6202da,0x6202fa,0x6202fe,0x62031a,0x620326,0x62032e,0x620332,0x620336,0x62033a,0x62033e,0x620342,0x620346,0x6210e2,0x621136]
def labelsBlock91 : Array Nat := #[0x621142,0x62117a,0x621196,0x6211c2,0x6211e2,0x621246,0x62124e,0x621296,0x6212d2,0x6212da,0x6300a2,0x6300ea,0x6300fe,0x63017a,0x63018a,0x6301de]
def labelsBlock92 : Array Nat := #[0x630232,0x630252,0x630296,0x63030a,0x63030e,0x630312,0x630316,0x630352,0x631192,0x6312be,0x632192,0x632196,0x632212,0x63226e,0x632296,0x6322be]
def labelsBlock93 : Array Nat := #[0x7100e2,0x71010a,0x710142,0x710156,0x710196,0x7101c2,0x7102da,0x72009a,0x7200e2,0x72012e,0x720156,0x72017a,0x720196,0x7201ea,0x7202da,0x7202fa]
def labelsBlock94 : Array Nat := #[0x7202fe,0x72031a,0x720326,0x72032e,0x720332,0x720336,0x72033a,0x72033e,0x720342,0x720346,0x7210aa,0x7210e2,0x721136,0x721142,0x721156,0x72117a]
def labelsBlock95 : Array Nat := #[0x721196,0x721212,0x721296,0x7212da,0x73009a,0x7300e6,0x7300f6,0x73017a,0x7301c6,0x7301ea,0x730212,0x73030a,0x73030e,0x730312,0x730316,0x730352]
def labelsBlock96 : Array Nat := #[0x7310a6,0x7310b6,0x7310ba,0x7310e2,0x73117a,0x7311c6,0x731212,0x731296,0x7320ae,0x7320b2,0x7320e2,0x73211a,0x73217a,0x7322c6,0x7322ca,0x1042211c2]
def labelsBlock97 : Array Nat := #[0x108632196,0x1500210e2,0x1504200e2,0x15043217a,0x1508100e2,0x150c101c2,0x150c2012e,0x150c20136,0x150c21142,0x150c21156,0x150e212da,0x150f20156,0x1c8232196,0x1c8731296,0x1d0931232,0x1d09312c6]
def labelsBlock98 : Array Nat := #[0x1d0d100e2,0x1d0d200e2,0x1d0d202da,0x62150c101c2]

def labelsGet (i : Nat) : Nat :=
  if i < 784 then
    if i < 384 then
      if i < 192 then
        if i < 96 then
          if i < 48 then
            if i < 16 then
              labelsBlock0.getD (i-0) 3
            else
              if i < 32 then
                labelsBlock1.getD (i-16) 3
              else
                labelsBlock2.getD (i-32) 3
          else
            if i < 64 then
              labelsBlock3.getD (i-48) 3
            else
              if i < 80 then
                labelsBlock4.getD (i-64) 3
              else
                labelsBlock5.getD (i-80) 3
        else
          if i < 144 then
            if i < 112 then
              labelsBlock6.getD (i-96) 3
            else
              if i < 128 then
                labelsBlock7.getD (i-112) 3
              else
                labelsBlock8.getD (i-128) 3
          else
            if i < 160 then
              labelsBlock9.getD (i-144) 3
            else
              if i < 176 then
                labelsBlock10.getD (i-160) 3
              else
                labelsBlock11.getD (i-176) 3
      else
        if i < 288 then
          if i < 240 then
            if i < 208 then
              labelsBlock12.getD (i-192) 3
            else
              if i < 224 then
                labelsBlock13.getD (i-208) 3
              else
                labelsBlock14.getD (i-224) 3
          else
            if i < 256 then
              labelsBlock15.getD (i-240) 3
            else
              if i < 272 then
                labelsBlock16.getD (i-256) 3
              else
                labelsBlock17.getD (i-272) 3
        else
          if i < 336 then
            if i < 304 then
              labelsBlock18.getD (i-288) 3
            else
              if i < 320 then
                labelsBlock19.getD (i-304) 3
              else
                labelsBlock20.getD (i-320) 3
          else
            if i < 352 then
              labelsBlock21.getD (i-336) 3
            else
              if i < 368 then
                labelsBlock22.getD (i-352) 3
              else
                labelsBlock23.getD (i-368) 3
    else
      if i < 576 then
        if i < 480 then
          if i < 432 then
            if i < 400 then
              labelsBlock24.getD (i-384) 3
            else
              if i < 416 then
                labelsBlock25.getD (i-400) 3
              else
                labelsBlock26.getD (i-416) 3
          else
            if i < 448 then
              labelsBlock27.getD (i-432) 3
            else
              if i < 464 then
                labelsBlock28.getD (i-448) 3
              else
                labelsBlock29.getD (i-464) 3
        else
          if i < 528 then
            if i < 496 then
              labelsBlock30.getD (i-480) 3
            else
              if i < 512 then
                labelsBlock31.getD (i-496) 3
              else
                labelsBlock32.getD (i-512) 3
          else
            if i < 544 then
              labelsBlock33.getD (i-528) 3
            else
              if i < 560 then
                labelsBlock34.getD (i-544) 3
              else
                labelsBlock35.getD (i-560) 3
      else
        if i < 672 then
          if i < 624 then
            if i < 592 then
              labelsBlock36.getD (i-576) 3
            else
              if i < 608 then
                labelsBlock37.getD (i-592) 3
              else
                labelsBlock38.getD (i-608) 3
          else
            if i < 640 then
              labelsBlock39.getD (i-624) 3
            else
              if i < 656 then
                labelsBlock40.getD (i-640) 3
              else
                labelsBlock41.getD (i-656) 3
        else
          if i < 720 then
            if i < 688 then
              labelsBlock42.getD (i-672) 3
            else
              if i < 704 then
                labelsBlock43.getD (i-688) 3
              else
                labelsBlock44.getD (i-704) 3
          else
            if i < 752 then
              if i < 736 then
                labelsBlock45.getD (i-720) 3
              else
                labelsBlock46.getD (i-736) 3
            else
              if i < 768 then
                labelsBlock47.getD (i-752) 3
              else
                labelsBlock48.getD (i-768) 3
  else
    if i < 1184 then
      if i < 976 then
        if i < 880 then
          if i < 832 then
            if i < 800 then
              labelsBlock49.getD (i-784) 3
            else
              if i < 816 then
                labelsBlock50.getD (i-800) 3
              else
                labelsBlock51.getD (i-816) 3
          else
            if i < 848 then
              labelsBlock52.getD (i-832) 3
            else
              if i < 864 then
                labelsBlock53.getD (i-848) 3
              else
                labelsBlock54.getD (i-864) 3
        else
          if i < 928 then
            if i < 896 then
              labelsBlock55.getD (i-880) 3
            else
              if i < 912 then
                labelsBlock56.getD (i-896) 3
              else
                labelsBlock57.getD (i-912) 3
          else
            if i < 944 then
              labelsBlock58.getD (i-928) 3
            else
              if i < 960 then
                labelsBlock59.getD (i-944) 3
              else
                labelsBlock60.getD (i-960) 3
      else
        if i < 1072 then
          if i < 1024 then
            if i < 992 then
              labelsBlock61.getD (i-976) 3
            else
              if i < 1008 then
                labelsBlock62.getD (i-992) 3
              else
                labelsBlock63.getD (i-1008) 3
          else
            if i < 1040 then
              labelsBlock64.getD (i-1024) 3
            else
              if i < 1056 then
                labelsBlock65.getD (i-1040) 3
              else
                labelsBlock66.getD (i-1056) 3
        else
          if i < 1120 then
            if i < 1088 then
              labelsBlock67.getD (i-1072) 3
            else
              if i < 1104 then
                labelsBlock68.getD (i-1088) 3
              else
                labelsBlock69.getD (i-1104) 3
          else
            if i < 1152 then
              if i < 1136 then
                labelsBlock70.getD (i-1120) 3
              else
                labelsBlock71.getD (i-1136) 3
            else
              if i < 1168 then
                labelsBlock72.getD (i-1152) 3
              else
                labelsBlock73.getD (i-1168) 3
    else
      if i < 1376 then
        if i < 1280 then
          if i < 1232 then
            if i < 1200 then
              labelsBlock74.getD (i-1184) 3
            else
              if i < 1216 then
                labelsBlock75.getD (i-1200) 3
              else
                labelsBlock76.getD (i-1216) 3
          else
            if i < 1248 then
              labelsBlock77.getD (i-1232) 3
            else
              if i < 1264 then
                labelsBlock78.getD (i-1248) 3
              else
                labelsBlock79.getD (i-1264) 3
        else
          if i < 1328 then
            if i < 1296 then
              labelsBlock80.getD (i-1280) 3
            else
              if i < 1312 then
                labelsBlock81.getD (i-1296) 3
              else
                labelsBlock82.getD (i-1312) 3
          else
            if i < 1344 then
              labelsBlock83.getD (i-1328) 3
            else
              if i < 1360 then
                labelsBlock84.getD (i-1344) 3
              else
                labelsBlock85.getD (i-1360) 3
      else
        if i < 1472 then
          if i < 1424 then
            if i < 1392 then
              labelsBlock86.getD (i-1376) 3
            else
              if i < 1408 then
                labelsBlock87.getD (i-1392) 3
              else
                labelsBlock88.getD (i-1408) 3
          else
            if i < 1440 then
              labelsBlock89.getD (i-1424) 3
            else
              if i < 1456 then
                labelsBlock90.getD (i-1440) 3
              else
                labelsBlock91.getD (i-1456) 3
        else
          if i < 1520 then
            if i < 1488 then
              labelsBlock92.getD (i-1472) 3
            else
              if i < 1504 then
                labelsBlock93.getD (i-1488) 3
              else
                labelsBlock94.getD (i-1504) 3
          else
            if i < 1552 then
              if i < 1536 then
                labelsBlock95.getD (i-1520) 3
              else
                labelsBlock96.getD (i-1536) 3
            else
              if i < 1568 then
                labelsBlock97.getD (i-1552) 3
              else
                labelsBlock98.getD (i-1568) 3

def decodeHints (enc i : Nat) := labelsGet ((enc >>> (i * 11)) % 2048)
def localHints (stride dict enc i : Nat) : Nat :=
  let q := (enc >>> (stride*i)) % (2^stride)
  labelsGet ((dict >>> (11*q)) % 2048)

def viewsBlock0 : Array View := #[
  ⟨0x202020202020202,⟨1,by decide⟩,0x202020002000000,[ew460,ew461,ew462],3,decodeHints 0xfa5f2be08e11aa533e0⟩,
  ⟨0xcc000000cc0000,⟨18,by decide⟩,0xc8000000800000,[ew387,ew407,ew427],3,decodeHints 0x0⟩,
  ⟨0xcccc,⟨2,by decide⟩,0xc880,[ew5,ew8,ew10],3,decodeHints 0x0⟩,
  ⟨0xff00,⟨8,by decide⟩,0xe800,[ew6,ew10,ew15],3,decodeHints 0x0⟩,
  ⟨0x440044004400440,⟨6,by decide⟩,0x440004004000000,[ew501,ew508,ew509],2,decodeHints 0x4ff1fabef88d11a233ef⟩,
  ⟨0x4444000000004444,⟨2,by decide⟩,0x4440000000004000,[ew817,ew828,ew838],3,decodeHints 0x0⟩,
  ⟨0x444444440000,⟨18,by decide⟩,0x404044000000,[ew169,ew172,ew174],2,decodeHints 0x0⟩,
  ⟨0x208020802080208,⟨3,by decide⟩,0x208020002000000,[ew460,ew468,ew469],3,decodeHints 0x0⟩,
  ⟨0x808020208080202,⟨1,by decide⟩,0x808020008000000,[ew549,ew556,ew557],3,decodeHints 0x0⟩,
  ⟨0x808080804040404,⟨2,by decide⟩,0x808080004000000,[ew551,ew555,ew560],3,decodeHints 0x0⟩,
  ⟨0xc000c0c000c00,⟨10,by decide⟩,0x800000c000800,[ew313,ew317,ew318],3,decodeHints 0x0⟩,
  ⟨0xc0c000000000c0c,⟨2,by decide⟩,0xc08000000000800,[ew554,ew580,ew596],3,decodeHints 0x0⟩,
  ⟨0x88004400880044,⟨2,by decide⟩,0x88004000800000,[ew382,ew387,ew391],3,decodeHints 0x0⟩,
  ⟨0xc00c0000c00c0,⟨6,by decide⟩,0x800c000000080,[ew314,ew316,ew319],3,decodeHints 0x0⟩,
  ⟨0xcc0000000000cc,⟨2,by decide⟩,0xc8000000000080,[ew386,ew406,ew427],3,decodeHints 0x0⟩,
  ⟨0xcc00000000cc,⟨2,by decide⟩,0xc80000000080,[ew229,ew260,ew273],3,decodeHints 0x0⟩
]
def viewsBlock1 : Array View := #[
  ⟨0x88884444,⟨2,by decide⟩,0x88804000,[ew57,ew60,ew62],3,decodeHints 0x0⟩,
  ⟨0xc0c00c0c,⟨2,by decide⟩,0xc0800800,[ew56,ew71,ew73],3,decodeHints 0x0⟩,
  ⟨0x50005000a000a00,⟨9,by decide⟩,0x40000000a000800,[ew503,ew514,ew515],3,decodeHints 0x0⟩,
  ⟨0xc000c0003000300,⟨8,by decide⟩,0xc00080002000000,[ew550,ew581,ew585],3,decodeHints 0x0⟩,
  ⟨0xf00000000000f00,⟨8,by decide⟩,0xe00000000000800,[ew570,ew580,ew618],3,decodeHints 0x0⟩,
  ⟨0x606060600000000,⟨33,by decide⟩,0x602020000000000,[ew504,ew526,ew530],3,decodeHints 0x0⟩,
  ⟨0xc0c030300000000,⟨32,by decide⟩,0xc08020000000000,[ew557,ew582,ew596],3,decodeHints 0x0⟩,
  ⟨0x66000000660000,⟨17,by decide⟩,0x62000000200000,[ew353,ew373,ew378],3,decodeHints 0x0⟩,
  ⟨0xc3000000c30000,⟨16,by decide⟩,0xc2000000800000,[ew383,ew407,ew419],3,decodeHints 0x0⟩,
  ⟨0xcc003300000000,⟨32,by decide⟩,0xc8002000000000,[ew388,ew408,ew427],3,decodeHints 0x0⟩,
  ⟨0x3300cc00000000,⟨34,by decide⟩,0x2200c000000000,[ew325,ew333,ew340],2,decodeHints 0x0⟩,
  ⟨0xcc3300000000,⟨32,by decide⟩,0xc82000000000,[ew230,ew261,ew273],3,decodeHints 0x0⟩,
  ⟨0x33cc00000000,⟨34,by decide⟩,0x22c000000000,[ew156,ew160,ew162],2,decodeHints 0x0⟩,
  ⟨0xc3c30000,⟨16,by decide⟩,0xc2800000,[ew58,ew73,ew76],3,decodeHints 0x0⟩,
  ⟨0x3c3c0000,⟨18,by decide⟩,0x2c200000,[ew40,ew41,ew47],2,decodeHints 0x0⟩,
  ⟨0x4444444444444444,⟨2,by decide⟩,0x4440404044004000,[ew823,ew832,ew843,ew849],3,localHints 3 0x893119fabef5b8b3965ac7 0x688aa0f88fa0⟩
]
def viewsBlock2 : Array View := #[
  ⟨0x550055005500550,⟨4,by decide⟩,0x440004004000000,[ew511,ew516,ew520,ew522],3,decodeHints 0x5b4ff5fe3fb7eafcdf93ef89311a24c46893119f93ef⟩,
  ⟨0x5555000000005555,⟨0,by decide⟩,0x4440000000004000,[ew842,ew859,ew865,ew872],4,decodeHints 0x5b8b3d672cc596b29642c79bf37a6e4db9f73e9642c7⟩,
  ⟨0x555555550000,⟨16,by decide⟩,0x404044000000,[ew180,ew188,ew191,ew193],3,decodeHints 0x0⟩,
  ⟨0x2222222222222222,⟨1,by decide⟩,0x2222222022202020,[ew679,ew691,ew701,ew704],4,decodeHints 0x0⟩,
  ⟨0xa0a0a0a0a0a0a0a,⟨1,by decide⟩,0xa0a0a000a000800,[ew562,ew571,ew572,ew573],4,decodeHints 0x5acae55aab27caae5f02b28e0ae6352b294d299f02b2⟩,
  ⟨0x8282828282828282,⟨1,by decide⟩,0x8282828082808080,[ew911,ew915,ew920,ew922],4,decodeHints 0x0⟩,
  ⟨0x2288228822882288,⟨3,by decide⟩,0x2288228022802080,[ew689,ew691,ew719,ew721],4,decodeHints 0x0⟩,
  ⟨0x8888222288882222,⟨1,by decide⟩,0x8888222088802020,[ew908,ew926,ew945,ew946],4,decodeHints 0x0⟩,
  ⟨0x303030303030303,⟨0,by decide⟩,0x202020002000000,[ew463,ew477,ew483,ew486],4,decodeHints 0x0⟩,
  ⟨0xc0c0c0c0c0c0c0c,⟨2,by decide⟩,0xc0808000c000800,[ew562,ew587,ew601,ew604],4,decodeHints 0x0⟩,
  ⟨0xcc00cc00cc00cc,⟨2,by decide⟩,0xc800c000800080,[ew392,ew411,ew433,ew437],4,decodeHints 0x0⟩,
  ⟨0xcccc0000cccc,⟨2,by decide⟩,0xc8c00000c880,[ew236,ew266,ew276,ew283],4,decodeHints 0x0⟩,
  ⟨0xcccc0000cccc0000,⟨18,by decide⟩,0xccc80000cc800000,[ew945,ew979,ew1012,ew1031],4,decodeHints 0x0⟩,
  ⟨0xcccccccc,⟨2,by decide⟩,0xcc80c880,[ew64,ew75,ew80,ew82],4,decodeHints 0x0⟩,
  ⟨0xcccccccc00000000,⟨34,by decide⟩,0xccc8c8c000000000,[ew949,ew985,ew1015,ew1031],4,decodeHints 0x0⟩,
  ⟨0x8888444488884444,⟨2,by decide⟩,0x8888404088804000,[ew909,ew927,ew945,ew948],4,decodeHints 0x5d4b3965ac77a6f3dff2c789311965ac797ef3dff2c7⟩
]
def viewsBlock3 : Array View := #[
  ⟨0x8888888844444444,⟨2,by decide⟩,0x8888888044004000,[ew910,ew930,ew944,ew949],4,decodeHints 0x0⟩,
  ⟨0xcc00cc00cc00cc0,⟨6,by decide⟩,0xcc008c00c800880,[ew568,ew587,ew608,ew612],3,decodeHints 0x0⟩,
  ⟨0xc0c00c0cc0c00c0c,⟨2,by decide⟩,0xc0c00800c0800800,[ew906,ew964,ew979,ew981],4,decodeHints 0x0⟩,
  ⟨0xc0cc0c00c0cc0c0,⟨6,by decide⟩,0xc08c0c00c00c080,[ew564,ew589,ew601,ew606],4,decodeHints 0x0⟩,
  ⟨0xc0c0c0cc0c0c0c0,⟨6,by decide⟩,0xc080800c080c080,[ew563,ew588,ew602,ew604],4,decodeHints 0x0⟩,
  ⟨0xcccc0000cccc00,⟨10,by decide⟩,0xc8c8000080c800,[ew396,ew418,ew433,ew442],4,decodeHints 0x0⟩,
  ⟨0xcc00cc0000cc00cc,⟨2,by decide⟩,0xcc00c80000800080,[ew929,ew967,ew1010,ew1015],4,decodeHints 0x0⟩,
  ⟨0xcc00cccc00cc00,⟨10,by decide⟩,0xc800c0cc00c800,[ew394,ew414,ew435,ew437],4,decodeHints 0x0⟩,
  ⟨0xcccc00000000cccc,⟨2,by decide⟩,0xccc800000000c880,[ew942,ew977,ew1008,ew1031],6,decodeHints 0x5a74ce71c856aac9639c89832fe6d9c89f4ac9639c8⟩,
  ⟨0xcccccccc0000,⟨18,by decide⟩,0xc8c0cc800000,[ew239,ew268,ew279,ew283],4,localHints 3 0x114a233ef7b2f5de782e 0xd1921ce9921⟩,
  ⟨0xf000f000f000f00,⟨8,by decide⟩,0xe000a000e000800,[ew571,ew587,ew619,ew620],4,decodeHints 0x0⟩,
  ⟨0xf0f00000f0f0000,⟨16,by decide⟩,0xe0a00000e000000,[ew572,ew601,ew619,ew622],3,decodeHints 0x0⟩,
  ⟨0xf0f0f0f,⟨0,by decide⟩,0xe000800,[ew27,ew29,ew32,ew33],4,decodeHints 0x0⟩,
  ⟨0x606060606060606,⟨1,by decide⟩,0x602020006000000,[ew505,ew527,ew531,ew533],4,decodeHints 0x0⟩,
  ⟨0xc030c030c030c03,⟨0,by decide⟩,0xc0208000c000800,[ew552,ew587,ew591,ew593],4,decodeHints 0x0⟩,
  ⟨0x30c030c030c030c,⟨2,by decide⟩,0x208020002000000,[ew472,ew477,ew495,ew496],4,decodeHints 0x0⟩
]
def viewsBlock4 : Array View := #[
  ⟨0xc0c03030c0c0303,⟨0,by decide⟩,0xc0802000c000000,[ew558,ew583,ew601,ew603],4,decodeHints 0x0⟩,
  ⟨0xc0c0c0c03030303,⟨0,by decide⟩,0xc08080002000000,[ew561,ew586,ew600,ew604],6,decodeHints 0x0⟩,
  ⟨0xff000000ff0000,⟨16,by decide⟩,0xea000000a00000,[ew402,ew433,ew446,ew455],4,decodeHints 0x0⟩,
  ⟨0x66006600660066,⟨1,by decide⟩,0x62006000200020,[ew354,ew375,ew379,ew380],4,decodeHints 0x0⟩,
  ⟨0xc300c300c300c3,⟨0,by decide⟩,0xc200c000800080,[ew384,ew411,ew420,ew421],4,decodeHints 0x0⟩,
  ⟨0xcc003300cc0033,⟨0,by decide⟩,0xc8002000800020,[ew389,ew409,ew433,ew436],4,decodeHints 0x0⟩,
  ⟨0x3300cc003300cc,⟨2,by decide⟩,0x2200c000200080,[ew326,ew334,ew341,ew348],4,decodeHints 0x0⟩,
  ⟨0xff000000ff00,⟨8,by decide⟩,0xea000000e800,[ew249,ew276,ew290,ew302],4,decodeHints 0x0⟩,
  ⟨0xff00ff00,⟨8,by decide⟩,0xee00e800,[ew68,ew80,ew85,ew89],4,decodeHints 0x0⟩,
  ⟨0xffff,⟨0,by decide⟩,0xe8a0,[ew7,ew14,ew16,ew18],4,decodeHints 0x0⟩,
  ⟨0xffff00000000,⟨32,by decide⟩,0xeae000000000,[ew253,ew283,ew292,ew302],3,decodeHints 0x0⟩,
  ⟨0x666600006666,⟨1,by decide⟩,0x626000006020,[ew177,ew199,ew209,ew219],5,localHints 3 0x235449596630a086e 0x89689889b49⟩,
  ⟨0x5a5a00005a5a,⟨1,by decide⟩,0x4a4000004800,[ew185,ew186,ew195,ew196],4,decodeHints 0x0⟩,
  ⟨0xaa550000aa55,⟨0,by decide⟩,0xaa400000a800,[ew233,ew241,ew249,ew252],5,decodeHints 0x0⟩,
  ⟨0xaaaa00005555,⟨0,by decide⟩,0xaaa000004000,[ew235,ew243,ew248,ew253],4,decodeHints 0x0⟩,
  ⟨0x55550000aaaa,⟨1,by decide⟩,0x40400000a8a0,[ew179,ew187,ew190,ew193],4,decodeHints 0x0⟩
]
def viewsBlock5 : Array View := #[
  ⟨0xc3c30000c3c3,⟨0,by decide⟩,0xc2c00000c080,[ew227,ew266,ew269,ew271],5,decodeHints 0x0⟩,
  ⟨0xcc330000cc33,⟨0,by decide⟩,0xc8200000c820,[ew231,ew262,ew276,ew280],3,localHints 3 0xbd563ab3564524a1941 0xc888e8c888e8⟩,
  ⟨0x33cc000033cc,⟨2,by decide⟩,0x22c000002080,[ew157,ew161,ew163,ew167],4,decodeHints 0x0⟩,
  ⟨0xcccc00003333,⟨0,by decide⟩,0xc8c000002020,[ew234,ew265,ew275,ew283],4,decodeHints 0x0⟩,
  ⟨0x33330000cccc,⟨2,by decide⟩,0x22200000c880,[ew152,ew158,ew164,ew166],4,decodeHints 0x0⟩,
  ⟨0xff000000ff0,⟨4,by decide⟩,0xae0000008a0,[ew124,ew131,ew134,ew141],5,decodeHints 0x0⟩,
  ⟨0xf0f000000f0f,⟨0,by decide⟩,0xe0e000000800,[ew242,ew264,ew289,ew292],4,decodeHints 0x0⟩,
  ⟨0xf0f0000f0f0,⟨4,by decide⟩,0xa000000e0a0,[ew122,ew128,ew135,ew138],4,decodeHints 0x0⟩,
  ⟨0xff00000000ff,⟨0,by decide⟩,0xea00000000a0,[ew247,ew274,ew288,ew302],4,decodeHints 0x0⟩,
  ⟨0xff0000ff00,⟨8,by decide⟩,0xe00000e800,[ew97,ew99,ew100,ew102],4,decodeHints 0x0⟩,
  ⟨0xffff0000,⟨16,by decide⟩,0xeea00000,[ew69,ew82,ew86,ew89],3,decodeHints 0x0⟩,
  ⟨0x6666000066660000,⟨17,by decide⟩,0x6662000066200000,[ew843,ew884,ew890,ew895],4,decodeHints 0x0⟩,
  ⟨0xc3c30000c3c30000,⟨16,by decide⟩,0xc2c20000c2800000,[ew920,ew979,ew990,ew995],4,decodeHints 0x0⟩,
  ⟨0x3c3c00003c3c0000,⟨18,by decide⟩,0x2c2800002c200000,[ew724,ew734,ew814,ew815],3,localHints 3 0x131a5fbef790f1dde2f8 0xd1921d51921⟩,
  ⟨0x33cc000033cc0000,⟨18,by decide⟩,0x22c8000022800000,[ew719,ew749,ew762,ew806],5,decodeHints 0x114f65ebbcf7d6f81ebbcf98d2fe6dbcf7d6f826dbcf⟩,
  ⟨0xcccc000033330000,⟨16,by decide⟩,0xccc8000022200000,[ew943,ew978,ew1011,ew1031],4,decodeHints 0x0⟩
]
def viewsBlock6 : Array View := #[
  ⟨0x66666666,⟨1,by decide⟩,0x66206020,[ew48,ew53,ew54,ew55],3,decodeHints 0x0⟩,
  ⟨0xaaaa5555,⟨0,by decide⟩,0xaaa04000,[ew63,ew66,ew67,ew69],4,decodeHints 0x0⟩,
  ⟨0xc3c3c3c3,⟨0,by decide⟩,0xc280c080,[ew59,ew75,ew77,ew79],4,decodeHints 0x0⟩,
  ⟨0xcc33cc33,⟨0,by decide⟩,0xcc20c820,[ew61,ew72,ew80,ew81],4,decodeHints 0x0⟩,
  ⟨0x3333cccc,⟨2,by decide⟩,0x2220c880,[ew37,ew42,ew45,ew46],4,decodeHints 0x0⟩,
  ⟨0xff00ff0,⟨4,by decide⟩,0xea008a0,[ew28,ew31,ew32,ew34],5,decodeHints 0x0⟩,
  ⟨0xf0f00f0f,⟨0,by decide⟩,0xe0a00800,[ew65,ew74,ew84,ew86],4,decodeHints 0x0⟩,
  ⟨0xffff00,⟨8,by decide⟩,0xa0e800,[ew20,ew21,ew22,ew23],4,decodeHints 0x0⟩,
  ⟨0x6666666600000000,⟨33,by decide⟩,0x6662626000000000,[ew849,ew886,ew891,ew895],4,decodeHints 0x0⟩,
  ⟨0x33cc33cc00000000,⟨34,by decide⟩,0x22c822c000000000,[ew721,ew751,ew764,ew806],3,decodeHints 0x0⟩,
  ⟨0xcccc333300000000,⟨32,by decide⟩,0xccc8222000000000,[ew946,ew983,ew1013,ew1031],4,decodeHints 0x0⟩,
  ⟨0x3333cccc00000000,⟨34,by decide⟩,0x2222c8c000000000,[ew709,ew739,ew768,ew781],3,decodeHints 0x0⟩,
  ⟨0x2244224422442244,⟨2,by decide⟩,0x2240224022002000,[ew684,ew691,ew715,ew716],4,decodeHints 0x0⟩,
  ⟨0x2222444422224444,⟨2,by decide⟩,0x2222404022204000,[ew681,ew694,ew701,ew706],4,decodeHints 0x0⟩,
  ⟨0x4444222244442222,⟨1,by decide⟩,0x4440222044002020,[ew822,ew830,ew843,ew847],4,decodeHints 0x0⟩,
  ⟨0x2222222244444444,⟨2,by decide⟩,0x2222222044004000,[ew680,ew693,ew702,ew704],4,decodeHints 0x0⟩
]
def viewsBlock7 : Array View := #[
  ⟨0x660066006600660,⟨5,by decide⟩,0x40000400640,[ew511,ew527,ew539,ew544],5,localHints 3 0x4497ca940c30bf 0x51651851851⟩,
  ⟨0x6060060660600606,⟨1,by decide⟩,0x6060020060200000,[ew818,ew881,ew884,ew885],5,decodeHints 0x0⟩,
  ⟨0x606606006066060,⟨5,by decide⟩,0x4000000060040,[ew507,ew529,ew531,ew534],4,decodeHints 0x0⟩,
  ⟨0x606060660606060,⟨5,by decide⟩,0x4040600400040,[ew506,ew528,ew532,ew533],4,decodeHints 0x0⟩,
  ⟨0x66660000666600,⟨9,by decide⟩,0x62620000206000,[ew356,ew377,ew379,ew381],4,decodeHints 0x0⟩,
  ⟨0x6600660000660066,⟨1,by decide⟩,0x6600620000200020,[ew831,ew882,ew889,ew891],4,decodeHints 0x0⟩,
  ⟨0x6666000000006666,⟨1,by decide⟩,0x6662000000006020,[ew842,ew883,ew888,ew895],4,decodeHints 0x0⟩,
  ⟨0x666666660000,⟨17,by decide⟩,0x626066200000,[ew180,ew200,ew210,ew219],4,decodeHints 0x0⟩,
  ⟨0xa500a500a500a50,⟨4,by decide⟩,0xa400a400a000800,[ew565,ew571,ew575,ew576],4,decodeHints 0x0⟩,
  ⟨0x50500a0a50500a0a,⟨1,by decide⟩,0x40400a0040000800,[ew819,ew858,ew860,ew861],4,decodeHints 0x0⟩,
  ⟨0x1248124812481248,⟨3,by decide⟩,0x248024002000000,[ew636,ew662,ew669,ew672],5,decodeHints 0x1af02df5beb7caf95f03e089311a3544697f119f03e0⟩,
  ⟨0x4848121248481212,⟨1,by decide⟩,0x4848020048000000,[ew820,ew855,ew856,ew857],4,decodeHints 0x0⟩,
  ⟨0x1212484812124848,⟨3,by decide⟩,0x202484002004800,[ew631,ew663,ew664,ew665],4,localHints 3 0x94d1262340b811019590da 0x109689d49f49⟩,
  ⟨0x55aa000055aa00,⟨9,by decide⟩,0x40aa000000a800,[ew358,ew367,ew368,ew372],5,decodeHints 0x0⟩,
  ⟨0x8241824182418241,⟨0,by decide⟩,0x8240824082008000,[ew904,ew915,ew916,ew917],4,decodeHints 0x0⟩,
  ⟨0x8844221188442211,⟨0,by decide⟩,0x8840220088002000,[ew903,ew926,ew938,ew939],5,decodeHints 0x0⟩
]
def viewsBlock8 : Array View := #[
  ⟨0x1122448811224488,⟨3,by decide⟩,0x22408000204080,[ew633,ew642,ew652,ew653],3,decodeHints 0x0⟩,
  ⟨0x5555aaaa0000,⟨17,by decide⟩,0x4040aaa00000,[ew181,ew189,ew192,ew193],3,decodeHints 0x0⟩,
  ⟨0x8282414182824141,⟨0,by decide⟩,0x8282404082804000,[ew909,ew913,ew920,ew921],4,decodeHints 0x0⟩,
  ⟨0x8822441188224411,⟨0,by decide⟩,0x8822400088204000,[ew900,ew927,ew934,ew935],4,decodeHints 0x0⟩,
  ⟨0x2288114422881144,⟨2,by decide⟩,0x2288004022800000,[ew687,ew690,ew719,ew720],5,decodeHints 0x0⟩,
  ⟨0xaaaa55550000,⟨16,by decide⟩,0xaaa044000000,[ew238,ew245,ew251,ew253],3,decodeHints 0x0⟩,
  ⟨0x4141828241418282,⟨1,by decide⟩,0x4040828040008080,[ew824,ew825,ew826,ew827],5,decodeHints 0x0⟩,
  ⟨0x1144228811442288,⟨3,by decide⟩,0x40228000002080,[ew638,ew641,ew655,ew658],4,decodeHints 0x0⟩,
  ⟨0x5500aa005500aa0,⟨5,by decide⟩,0x110000001500200,[ew513,ew518,ew520,ew523],4,decodeHints 0x0⟩,
  ⟨0x8282828241414141,⟨0,by decide⟩,0x8282828040004000,[ew910,ew914,ew919,ew922],4,decodeHints 0x0⟩,
  ⟨0x8822882244114411,⟨0,by decide⟩,0x8822882044004000,[ew902,ew930,ew933,ew936],4,decodeHints 0x0⟩,
  ⟨0x8888222244441111,⟨0,by decide⟩,0x8888222044000000,[ew907,ew925,ew944,ew946],4,decodeHints 0x0⟩,
  ⟨0x2222888811114444,⟨2,by decide⟩,0x2222888000004000,[ew682,ew696,ew700,ew709],5,decodeHints 0x0⟩,
  ⟨0x4411441188228822,⟨1,by decide⟩,0x4400400088208820,[ew816,ew833,ew834,ew835],4,decodeHints 0x0⟩,
  ⟨0x1144114422882288,⟨3,by decide⟩,0x40004022802080,[ew637,ew640,ew656,ew657],3,decodeHints 0x0⟩,
  ⟨0x4444111188882222,⟨1,by decide⟩,0x4440000088802020,[ew821,ew829,ew844,ew846],3,decodeHints 0x0⟩
]
def viewsBlock9 : Array View := #[
  ⟨0x1111444422228888,⟨3,by decide⟩,0x404022208880,[ew632,ew643,ew645,ew650],3,decodeHints 0x0⟩,
  ⟨0x55005500aa00aa0,⟨5,by decide⟩,0x110051000000200,[ew512,ew517,ew521,ew522],4,decodeHints 0x0⟩,
  ⟨0x55550000aaaa00,⟨9,by decide⟩,0x40400000a0a800,[ew357,ew366,ew369,ew371],4,decodeHints 0x0⟩,
  ⟨0x3c003c003c003c0,⟨6,by decide⟩,0x2c002c002800080,[ew476,ew477,ew499,ew500],4,decodeHints 0x0⟩,
  ⟨0xc0c00303c0c00303,⟨0,by decide⟩,0xc0c00200c0800000,[ew905,ew963,ew979,ew980],5,decodeHints 0x0⟩,
  ⟨0x303c0c00303c0c0,⟨6,by decide⟩,0x202c0c00200c080,[ew467,ew481,ew483,ew492],4,decodeHints 0x0⟩,
  ⟨0x3030303c0c0c0c0,⟨6,by decide⟩,0x2020200c080c080,[ew464,ew478,ew485,ew486],4,decodeHints 0x0⟩,
  ⟨0xc30000c3c30000c3,⟨0,by decide⟩,0xc20000c0c2000080,[ew912,ew962,ew990,ew991],4,decodeHints 0x0⟩,
  ⟨0xc3c30000c3c300,⟨8,by decide⟩,0xc2c2000080c000,[ew385,ew418,ew420,ew423],4,decodeHints 0x0⟩,
  ⟨0xc3c300000000c3c3,⟨0,by decide⟩,0xc2c200000000c080,[ew918,ew977,ew989,ew995],4,decodeHints 0x0⟩,
  ⟨0xc3c3c3c30000,⟨16,by decide⟩,0xc2c0c2800000,[ew228,ew268,ew270,ew271],4,decodeHints 0x0⟩,
  ⟨0x33cc000033cc00,⟨10,by decide⟩,0x22c8000020c800,[ew331,ew337,ew341,ew350],4,decodeHints 0x0⟩,
  ⟨0xcc00cc0000330033,⟨0,by decide⟩,0xcc00c80000200020,[ew928,ew966,ew1009,ew1015],4,decodeHints 0x0⟩,
  ⟨0x330033cc00cc00,⟨10,by decide⟩,0x220020cc00c800,[ew324,ew332,ew344,ew345],4,decodeHints 0x0⟩,
  ⟨0xc030c0300c030c03,⟨0,by decide⟩,0xc020c0200c000800,[ew901,ew968,ew972,ew973],4,decodeHints 0x0⟩,
  ⟨0xc030c03c030c030,⟨4,by decide⟩,0xc020800c020c020,[ew553,ew588,ew592,ew593],4,decodeHints 0x0⟩
]
def viewsBlock10 : Array View := #[
  ⟨0xcc3300000000cc33,⟨0,by decide⟩,0xcc2200000000c820,[ew932,ew971,ew1008,ew1020],4,decodeHints 0x0⟩,
  ⟨0xcc33cc330000,⟨16,by decide⟩,0xc820cc200000,[ew232,ew263,ew279,ew280],4,decodeHints 0x0⟩,
  ⟨0xcc330000cc3300,⟨8,by decide⟩,0xc8220000802000,[ew395,ew416,ew433,ew441],4,decodeHints 0x0⟩,
  ⟨0xcc00cc33003300,⟨8,by decide⟩,0xc800c022002000,[ew393,ew413,ew434,ew437],3,decodeHints 0x0⟩,
  ⟨0x30c0030c30c0030c,⟨2,by decide⟩,0x20c0020020800000,[ew686,ew725,ew749,ew750],4,decodeHints 0x0⟩,
  ⟨0x30c30c0030c30c0,⟨6,by decide⟩,0x20820c002002080,[ew473,ew480,ew495,ew498],5,decodeHints 0x0⟩,
  ⟨0x30c030c0030c030c,⟨2,by decide⟩,0x20c020c002000000,[ew688,ew726,ew747,ew751],3,decodeHints 0x0⟩,
  ⟨0x33cc0000000033cc,⟨2,by decide⟩,0x22c8000000002080,[ew718,ew746,ew759,ew806],4,decodeHints 0x0⟩,
  ⟨0xcccc000000003333,⟨0,by decide⟩,0xccc8000000002020,[ew941,ew976,ew1007,ew1031],4,decodeHints 0x0⟩,
  ⟨0x3333cccc0000,⟨18,by decide⟩,0x2220cc800000,[ew153,ew159,ew165,ew166],3,decodeHints 0x0⟩,
  ⟨0xc00c3003c00c3003,⟨0,by decide⟩,0xc0082000c0002000,[ew899,ew965,ew969,ew970],4,decodeHints 0x0⟩,
  ⟨0xcc003300cc00330,⟨4,by decide⟩,0xcc002200c800020,[ew566,ew583,ew608,ew610],4,decodeHints 0x0⟩,
  ⟨0xc0c0303c0c03030,⟨4,by decide⟩,0xc080200c0802020,[ew559,ew584,ew602,ew603],4,decodeHints 0x0⟩,
  ⟨0xcc0033cc003300,⟨8,by decide⟩,0xc80020cc002000,[ew390,ew410,ew435,ew436],4,decodeHints 0x0⟩,
  ⟨0xcccc33330000,⟨16,by decide⟩,0xc8c022200000,[ew237,ew267,ew278,ew283],3,decodeHints 0x0⟩,
  ⟨0x333300000000cccc,⟨2,by decide⟩,0x222200000000c880,[ew699,ew733,ew760,ew781],5,decodeHints 0x0⟩
]
def viewsBlock11 : Array View := #[
  ⟨0x3003c00c3003c00c,⟨2,by decide⟩,0x2002c0002000c000,[ew678,ew728,ew729,ew730],3,decodeHints 0x0⟩,
  ⟨0x3030c0c3030c0c0,⟨6,by decide⟩,0x20208002020c080,[ew466,ew479,ew484,ew490],5,decodeHints 0x0⟩,
  ⟨0x3300cc00003300cc,⟨2,by decide⟩,0x2200c80000200080,[ew695,ew727,ew761,ew768],4,decodeHints 0x0⟩,
  ⟨0x3300cc3300cc00,⟨10,by decide⟩,0x2200c02200c800,[ew328,ew335,ew343,ew348],3,decodeHints 0x0⟩,
  ⟨0xcc00cc003300330,⟨4,by decide⟩,0xcc008c002200020,[ew567,ew586,ew607,ew612],4,decodeHints 0x0⟩,
  ⟨0x33330000cccc00,⟨10,by decide⟩,0x2222000080c800,[ew330,ew336,ew342,ew349],5,decodeHints 0x0⟩,
  ⟨0xf00f0000f00f00,⟨8,by decide⟩,0xe00a0000a00800,[ew398,ew415,ew446,ew451],5,decodeHints 0x0⟩,
  ⟨0xf000f00f000f00,⟨8,by decide⟩,0xe000e00e000800,[ew397,ew412,ew447,ew448],4,decodeHints 0x0⟩,
  ⟨0xff00ff00000,⟨20,by decide⟩,0xae00ea00000,[ew125,ew132,ew136,ew141],4,localHints 3 0x114a233fd7f8fbdde0e7 0x61651c69651⟩,
  ⟨0xf0ff0f00000,⟨20,by decide⟩,0xa00e0a00000,[ew123,ew129,ew137,ew138],4,decodeHints 0x0⟩,
  ⟨0xf0f000000f0f00,⟨8,by decide⟩,0xe0e00000000800,[ew399,ew417,ew445,ew452],4,decodeHints 0x0⟩,
  ⟨0xff0000ff0000,⟨16,by decide⟩,0xea0000a00000,[ew250,ew277,ew291,ew302],4,decodeHints 0x0⟩,
  ⟨0xff00000000ff00,⟨8,by decide⟩,0xea00000000e800,[ew401,ew431,ew444,ew455],4,decodeHints 0x0⟩,
  ⟨0xaaaaaaaaaaaaaaaa,⟨1,by decide⟩,0xaaaaaaa0aaa0a8a0,[ew951,ew954,ew955,ew959,ew960],5,localHints 4 0x2534708d4f95f02fd572ad559141 0x43002100630051008300710099005100⟩,
  ⟨0xcccccccccccccccc,⟨2,by decide⟩,0xccc8c8c0cc80c880,[ew951,ew987,ew1017,ew1040,ew1043],7,localHints 4 0x4c197f126233f57deb1d5aab23a6738e4105 0x321546183217461a3915461cb917461⟩,
  ⟨0xf0f0f0f0f0f0f0f,⟨0,by decide⟩,0xe0a0a000e000800,[ew574,ew605,ew621,ew624,ew625],7,decodeHints 0x0⟩
]
def viewsBlock12 : Array View := #[
  ⟨0xff00ff00ff00ff,⟨0,by decide⟩,0xea00e000a000a0,[ew403,ew439,ew449,ew456,ew458],5,localHints 4 0x12c653ca68b112624446636524a1941 0x32721010a2a210106252104098981040⟩,
  ⟨0xff00ff00ff00ff00,⟨8,by decide⟩,0xee00ea00ee00e800,[ew955,ew1017,ew1047,ew1055,ew1056],5,localHints 4 0x8e11a9f7be57c0c8d63ac457aae95cab2 0x6210435087904350ba10435087904350⟩,
  ⟨0xffff0000ffff,⟨0,by decide⟩,0xeae00000e8a0,[ew256,ew285,ew295,ew303,ew306],7,localHints 4 0x11ae3544989111963ab956aad159ab229250ca0936 0x383212176542191c3b321a1ed542191⟩,
  ⟨0xffff0000ffff0000,⟨16,by decide⟩,0xeeea0000eea00000,[ew959,ew1040,ew1049,ew1055,ew1059],6,localHints 4 0x136e564a67fafbdf4be0790f15de13f 0x373212154642161989821a154642161⟩,
  ⟨0xffffffff,⟨0,by decide⟩,0xeea0e8a0,[ew70,ew83,ew87,ew90,ew91],6,localHints 4 0xfcdf7be57c2f8163ab956aad159ab229250ca0940 0x383212176542191c3e32121bad42191⟩,
  ⟨0xffffffff00000000,⟨32,by decide⟩,0xeeeaeae000000000,[ew960,ew1043,ew1051,ew1056,ew1059],6,decodeHints 0x0⟩,
  ⟨0x6666666666666666,⟨1,by decide⟩,0x6662626066206020,[ew850,ew887,ew892,ew896,ew898],7,localHints 4 0x4a68d5125f2be0596630a5941 0x12003200520044006200770088004400⟩,
  ⟨0xaa55aa55aa55aa55,⟨0,by decide⟩,0xaa40aa40aa00a800,[ew940,ew952,ew955,ew956,ew957],6,localHints 4 0x46a89312223c467caf81952c457aae55a2b2 0x5242103072426030ba98c030ba986030⟩,
  ⟨0x5555aaaa5555aaaa,⟨1,by decide⟩,0x4440aaa04400a8a0,[ew853,ew864,ew869,ew873,ew876],6,localHints 3 0x8e11a9dc2b956aac8b6141 0x300680b40680f00c80b40c80⟩,
  ⟨0xc3c3c3c3c3c3c3c3,⟨0,by decide⟩,0xc2c2c2c0c280c080,[ew924,ew987,ew992,ew996,ew998],7,localHints 4 0x129e5346b8d5126233e57c2f8165ac73a6728e417e 0x321534183217641a391cb41ed917641⟩,
  ⟨0xcc33cc33cc33cc33,⟨0,by decide⟩,0xcc22c820cc20c820,[ew937,ew974,ew1017,ew1021,ew1022],6,localHints 4 0x95929e533f57deb1d59ab230a524a1941 0x3210546082107460b2105460a9107460⟩,
  ⟨0x33cc33cc33cc33cc,⟨2,by decide⟩,0x22c822c022802080,[ew723,ew752,ew765,ew810,ew811],7,localHints 4 0x260cbf8db1aa24c467d6f95f13e03a6738e41a9 0x3217321632154219381ba81dc815481⟩,
  ⟨0xcccc3333cccc3333,⟨0,by decide⟩,0xccc82220cc802020,[ew947,ew984,ew1014,ew1040,ew1041],7,localHints 4 0x4db9812fe3846b8d4fe5f9bef364524a1941 0x321062105210444092108710bac04440⟩,
  ⟨0x3333cccc3333cccc,⟨2,by decide⟩,0x2222c8c02220c880,[ew711,ew742,ew769,ew783,ew796],7,localHints 4 0x95129a24c46810b1d5aab24e074ce71c8 0x321054607210546092805460ba805460⟩,
  ⟨0xcccccccc33333333,⟨0,by decide⟩,0xccc8c8c022202020,[ew950,ew986,ew1016,ew1039,ew1043],7,localHints 4 0x13ea604bf90d216244467d2f95f0be0634524a1941 0x32107210621054109280ba80dc80e480⟩,
  ⟨0x33333333cccccccc,⟨2,by decide⟩,0x22222220cc80c880,[ew705,ew735,ew767,ew784,ew788],7,decodeHints 0x0⟩
]
def viewsBlock13 : Array View := #[
  ⟨0xff00ff00ff00ff0,⟨4,by decide⟩,0xee00ae00ea008a0,[ew578,ew613,ew621,ew626,ew627],7,localHints 4 0x44988cfcdf7be5572a752b141 0x20301010406010508070107080701050⟩,
  ⟨0xf0f00f0ff0f00f0f,⟨0,by decide⟩,0xe0e00a00e0a00800,[ew953,ew982,ew1046,ew1049,ew1050],7,decodeHints 0x0⟩,
  ⟨0xffff0000ffff00,⟨8,by decide⟩,0xeaea0000a0e800,[ew405,ew443,ew453,ew456,ew459],6,localHints 4 0x23846a758b1d622bd574ae5592a2 0x3215461732154619821546198215461⟩,
  ⟨0xff00ffff00ff00,⟨8,by decide⟩,0xea00e0ee00e800,[ew404,ew440,ew450,ew457,ew458],6,decodeHints 0x0⟩,
  ⟨0xffff00000000ffff,⟨0,by decide⟩,0xeeea00000000e8a0,[ew958,ew1038,ew1048,ew1054,ew1059],7,localHints 4 0x27d4db94f29988ac7572ad55a2b3564524a1941 0x9272101065431080baba10c0bad31080⟩,
  ⟨0xffffffff0000,⟨16,by decide⟩,0xeae0eea00000,[ew258,ew286,ew297,ew304,ew306],6,localHints 4 0x114a28c467fafbdf4be0790f15de2ac 0x373212154642161a393218154642161⟩,
  ⟨0xffffffffffffffff,⟨0,by decide⟩,0xeeeaeae0eea0e8a0,[ew961,ew1045,ew1052,ew1057,ew1062,ew1063],9,localHints 5 0x253ca68d71aa24c4888cfcdf7be57c2f8163ab956aad159ab2562524a1941 0x1890208020398a408120609c2080205a9a40812088a02081e09c8a408120ad2b4081e05a9a408120⟩
]

def viewsGet (i : Nat) : Option View :=
  if i < 112 then
    if i < 48 then
      if i < 16 then
        viewsBlock0[(i-0)]?
      else
        if i < 32 then
          viewsBlock1[(i-16)]?
        else
          viewsBlock2[(i-32)]?
    else
      if i < 80 then
        if i < 64 then
          viewsBlock3[(i-48)]?
        else
          viewsBlock4[(i-64)]?
      else
        if i < 96 then
          viewsBlock5[(i-80)]?
        else
          viewsBlock6[(i-96)]?
  else
    if i < 160 then
      if i < 128 then
        viewsBlock7[(i-112)]?
      else
        if i < 144 then
          viewsBlock8[(i-128)]?
        else
          viewsBlock9[(i-144)]?
    else
      if i < 192 then
        if i < 176 then
          viewsBlock10[(i-160)]?
        else
          viewsBlock11[(i-176)]?
      else
        if i < 208 then
          viewsBlock12[(i-192)]?
        else
          viewsBlock13[(i-208)]?

def nodesBlock0 : Array Node := #[
  ⟨0,3,[ew460,ew461,ew462],localHints 4 0x4b195929a3bc708d4fa5f2be0 0x176846877141243573544272510280211585⟩,
  ⟨4,2,[ew501,ew508,ew509],decodeHints 0x9b711a294467f911a264467defbdfac82⟩,
  ⟨56,3,[ew1004,ew1023,ew1026,ew1031],localHints 3 0x9df37e60ae85c8a70e99ce 0x170ba9043bea08428c⟩,
  ⟨56,4,[ew977,ew1004,ew1008,ew1023,ew1031],localHints 4 0x9fd37e60ae85c8b3965aba56a74ce7003 0x9a9239b3539b942428343819a12117130161⟩,
  ⟨56,3,[ew1004,ew1008,ew1032,ew1033],localHints 3 0x9732d9722dc596ad4e99ce 0x4541869118438d5d6⟩,
  ⟨56,4,[ew977,ew1004,ew1008,ew1031,ew1032],localHints 4 0x5029bf33260ae45b0b3965aba56a74ce7005 0xb9533239c324289a973c3a21181901135161⟩,
  ⟨56,4,[ew942,ew1004,ew1008,ew1026,ew1031],localHints 4 0x4fe9bf305742dc59cb2d5d2b756a74ce7003 0x1ab16aca31aca717196769aba21218240252⟩,
  ⟨56,4,[ew942,ew1004,ew1008,ew1031,ew1033],localHints 4 0x2814ed9bf30a60adc5b0b3965aba56a74ce7005 0x9131513bd31618bcb73d3c12182a02353242⟩,
  ⟨56,3,[ew13,ew942,ew977,ew1008],localHints 3 0x9f536e60cbf596ad4e99ce 0xdde9d49845d718632c⟩,
  ⟨56,4,[ew942,ew977,ew1008,ew1029,ew1031],localHints 4 0x5029fd3b66fccc982b6165aba56a74ce7009 0x707637b3c31791a1135179728235321214⟩,
  ⟨56,4,[ew424,ew942,ew977,ew1008,ew1031],localHints 4 0x13fa7d4df982b3963aba56aac8e99ce 0x99a7078055607871224101047a7a3306061414⟩,
  ⟨56,3,[ew430,ew942,ew977,ew1031],localHints 3 0x9f537e60ac756aac8e99ce 0x9f45ea5027ef10429a⟩,
  ⟨56,4,[ew942,ew977,ew1008,ew1031,ew1034],localHints 4 0x5029fd37e664c15d0b3965aba56a74ce700c 0xb8033738c36118a11351428a8235321219⟩,
  ⟨56,4,[ew9,ew942,ew977,ew1008,ew1031],localHints 4 0x2814fe9f53b66dccc9832fd672cb574ad4e99ce 0xbbc299a00240668124210108772d2d050a1318⟩,
  ⟨56,5,[ew942,ew977,ew1004,ew1008,ew1031],localHints 5 0x140a7f4fa9bf305742e45b8b61672cb574ad4e99ce01c0340580a01001c03004 0xaad2d2a5ab55494e948f5a9a52756b1528b6b114a8dac89a21290e73449086220a5098c4290f83511426527ce61949334a54a7b1805292c4c20b4c5304212f4c210⟩,
  ⟨56,3,[ew977,ew1023,ew1032,ew1035],localHints 4 0x137e5ccb75d0b71672cb574ad4e99ce 0x2a2724261137025050039008⟩
]
def nodesBlock1 : Array Node := #[
  ⟨56,4,[ew977,ew1008,ew1023,ew1031,ew1032],localHints 4 0x4ed9bf33260ae85b0b3965aba56a74ce7010 0xb922489a974338390353611419c1c11a1361⟩,
  ⟨56,4,[ew942,ew977,ew1023,ew1026,ew1031],localHints 4 0x9bf305722dc59cb2d5d2b553874ce7003 0x4ab4aba64649baba116769abab4548223305⟩,
  ⟨56,4,[ew594,ew942,ew977,ew1008,ew1031],localHints 4 0x13fa6fcdb982b2d63aba56a74ce71c8 0x37a38897556379723632002479793636114242⟩,
  ⟨56,4,[ew942,ew977,ew1023,ew1031,ew1035],localHints 4 0x2814fe9db30e60adc5b0b3965aba56a74ce7010 0x933538cdc713611cb1b11b34384a04221614⟩,
  ⟨56,3,[ew599,ew942,ew1008,ew1031],localHints 3 0x9fd36e60ac7574ad4e71c8 0x9bc1a81103ae314608⟩,
  ⟨56,4,[ew942,ew977,ew1008,ew1031,ew1036],localHints 4 0x4fe9db37e664c15c8b3965aba56a74ce7015 0xa85338c3011718b11361228c8434391614⟩,
  ⟨56,4,[ew11,ew942,ew977,ew1008,ew1031],localHints 4 0x2814fa9db37e6dccc9832fd672cb574ad4e99ce 0xccd299a00250668a2328050377242d0b0b1138⟩,
  ⟨56,5,[ew942,ew977,ew1008,ew1023,ew1031],localHints 5 0x13fa76cdf9b7305742e45b8b61672cb574ad4e99ce02e0580a01302404405004 0xe948f4a1a527528ab2a32916d65494f8b15152293aca75a511245495441080a2b0aa2286a94d1b50a42e527d28294974a46295c5315296f5c6315a10f6b40842dab⟩,
  ⟨56,4,[ew942,ew977,ew1008,ew1032,ew1033],localHints 4 0x9db37e664c196cb916e2cb56a74ce7005 0x8a863843433411aba6434389852234347709⟩,
  ⟨56,4,[ew597,ew942,ew977,ew1008,ew1031],localHints 4 0x5029bf36e664c159cb2d63aba56a74ce71c8 0x38c3aab855638b82363200278b8b3636114292⟩,
  ⟨56,4,[ew942,ew977,ew1008,ew1032,ew1035],localHints 4 0x5029fd37e664c196eba16e2ce56a74ce7010 0x8a8633bcb618414114144189852277091414⟩,
  ⟨56,4,[ew428,ew942,ew977,ew1008,ew1031],localHints 4 0x27f4fa9db37e664c159cb2d63aba56aac8e99ce 0xccd808b055608d84224607048a8d3307071194⟩,
  ⟨56,5,[ew942,ew977,ew1008,ew1031,ew1032],localHints 5 0x140a76cdf999305742e45b8b61672cb58ead4e99ce03806c0d01902c04406806 0xf7d251930ec5454a1a991629cab4a5635952534ad441080a1b06a1c8aca55255124218b6a96d6310a439e99c52e94a6f9bdef9a94f6304a54d8c9a10f6b40844dad⟩,
  ⟨56,4,[ew836,ew942,ew977,ew1008,ew1031],localHints 4 0x13fa6fcc197eb3965ab556474ce71c8 0x48a41891145177893345001698985454616122⟩,
  ⟨56,3,[ew942,ew1026,ew1033,ew1035],localHints 4 0x13065ccb85d0b91672cb574ad4e99ce 0xaa4722460057143131139118⟩,
  ⟨56,4,[ew942,ew1008,ew1026,ew1031,ew1033],localHints 4 0x4ed9bf33260ae85b0b3965aba56a74ce701f 0x991168bcb765585b053342242ba2a22a2542⟩
]
def nodesBlock2 : Array Node := #[
  ⟨56,4,[ew942,ew977,ew1026,ew1031,ew1035],localHints 4 0x2814fe9c133260ae45b0b3965aba56a74ce701f 0x993358cdc756586b061125422ca2a22a4224⟩,
  ⟨56,3,[ew841,ew977,ew1008,ew1031],localHints 3 0x9fd37e5facb574ac8e99c8 0x57a1700a03752a2608⟩,
  ⟨56,4,[ew942,ew977,ew1008,ew1031,ew1037],localHints 4 0x4fe9db37e664c15b8b3965aba56a74ce7022 0x88335ac511aca6565b02272a9225424224⟩,
  ⟨56,4,[ew12,ew942,ew977,ew1008,ew1031],localHints 4 0x2814fa9db37e6dccc9832fd672cb574ad4e99ce 0xccd799b7454b667114313113a7224d005b1818⟩,
  ⟨56,5,[ew942,ew977,ew1008,ew1026,ew1031],localHints 5 0x13fa6fccc9832fd742e45b8b61672cb574ad4e99ce04808c1082003c04805007 0xead4f399ab574e6cb3233996d664e708a991536b584e64ad5b39c6286c511631b06c6314ce54aca939a6a9a0e897a5214d1f44c52b631625a5895c1696a5204adab⟩,
  ⟨56,4,[ew839,ew942,ew977,ew1008,ew1031],localHints 4 0x5029db37e60cbf59cb2d5d2b556474ce71c8 0x49c419a11461889a33460015a9a9646471b122⟩,
  ⟨56,4,[ew942,ew977,ew1008,ew1033,ew1035],localHints 4 0x5029fd3b66fcc1970ba1722ba56a74ce701f 0x889633bcb69a9511770a2942422424424224⟩,
  ⟨56,4,[ew429,ew942,ew977,ew1008,ew1031],localHints 4 0x27f4fa9db37e664c159cb2d63aba56aac8e99ce 0xccd3ada755731a912231411488ad6300b71414⟩,
  ⟨56,5,[ew942,ew977,ew1008,ew1031,ew1033],localHints 5 0x140a76cdf999305742e45b8b6165aba56aac8e99ce05009c1302304006406808 0x1084a9192ceb6c5ad235715adcbb5296359745ba08ac50ea52b0ac210ab5b05ac6d6d56b615897a5214b1ec4b933a52629a6894ad4c6a98b5a5a964189aa5204b2ac⟩,
  ⟨56,4,[ew840,ew942,ew977,ew1008,ew1031],localHints 4 0x2814fe9db37e60cbf59cb2d5d2b556474ce71c8 0x49c419b11471889233420017a9c964d4717152⟩,
  ⟨56,4,[ew598,ew942,ew977,ew1008,ew1031],localHints 4 0x2814fe9bf36e664c159cb2d63aba56a74ce71c8 0x6bc6aab155612b922642001488cb33d6714242⟩,
  ⟨56,5,[ew942,ew977,ew1008,ew1031,ew1035],localHints 5 0x140a7f4ed999305742e45b8b61672ba56a74ce71c80560a81382304206c0b014 0x118cab193a2bb456ead6d1b463149d2d835a46a6094b934ad685a26a94c52db35a36a6c95194c7b181629ea53953ad6629aaaa5454cb318062aca6250a6a1494b1ac⟩,
  ⟨56,6,[ew942,ew977,ew1008,ew1031],localHints 5 0xa053fa7d4ed9bf36e664c197eba1722dc5b0b3965ac7574ad5591d339c7201602904a0740c00f 0x7ab5996e992ef5a92a8a79ef68e296262f789e8791dac8b94c1b9ad91d477a293856f315694822e89214982da90ad4a921a88ace6821c6020e78adcb⟩,
  ⟨57,4,[ew239,ew268,ew279,ew283],localHints 5 0x4a292123e464808ff15a2944685d07a0ac037fcff1fd3ef7b2f5de7add 0x23c926c64f591a41358e7b1cd689e2129342128a30884180736b66080da31a0f32126828c84988237046214dce⟩,
  ⟨75,4,[ew168,ew177,ew199,ew209,ew219],localHints 4 0x2424778e11aa24c3a848b3965abd4ac630a2941 0xaab5087004309b9b5c5cd019b9b5c5c6022⟩,
  ⟨75,4,[ew177,ew199,ew205,ew209,ew219],localHints 4 0x2424778e11aa24c4787eb3965ac8584630a2941 0xaab59b9b5c5c889b445c002b722c32d2621⟩
]
def nodesBlock3 : Array Node := #[
  ⟨75,3,[ew177,ew199,ew211,ew219],localHints 4 0x4778e11b23543a848b2d642c257eaf4c6141 0x99b6087002501baa1c415030⟩,
  ⟨75,3,[ew177,ew199,ew201,ew219],decodeHints 0x8d51aa382cb2830ea12141282af52b1413191c21f98c3191dd6118c59a504a2941⟩,
  ⟨75,3,[ew177,ew199,ew209,ew220],localHints 4 0x4718e11b23544787f0f21d2cb57a958c6141 0x99b4058003201b711caa8060⟩,
  ⟨75,3,[ew177,ew199,ew202,ew209],decodeHints 0x8d51aa382cb282af52b1412830ea121413191dd6118c3191c21f98c59a504a2941⟩,
  ⟨75,4,[ew104,ew177,ew199,ew209,ew219],decodeHints 0x11aa354705965061d4242825055ea562826323843f3186323bac2318b34c614106912419c49064b2c18acb59c5064218c⟩,
  ⟨75,3,[ew177,ew199,ew212,ew219],localHints 4 0x11de3846a89311d66acb532958c6141 0x88946672002a79794a115232⟩,
  ⟨75,3,[ew177,ew183,ew199,ew219],localHints 4 0x4778e11aa1fc3a848b3565ac84ac630a2941 0x870aab540302b9260102c52⟩,
  ⟨75,3,[ew177,ew199,ew209,ew221],localHints 4 0x11de3846a8930aa122cd596b20c6141 0x88930059223579113a3a4565⟩,
  ⟨75,3,[ew177,ew184,ew199,ew209],decodeHints 0x282af52b1418d51aa382cb88e506121413191dd6118c59a504a29413191c22498c⟩,
  ⟨75,4,[ew146,ew177,ew199,ew209,ew219],localHints 4 0x9091de3846a89311d672cd596b20c61410720e01b836 0xccd7aabd667ebdbd7e7e89f3b2b17074455⟩,
  ⟨75,3,[ew177,ew199,ew209,ew222],decodeHints 0x8d51aa384492830ea12141282af52b1413191c21f98c3191c56118c59c504a2941⟩,
  ⟨75,3,[ew155,ew177,ew199,ew209],decodeHints 0x282af52b1413191dd6118c59a504a29418d51aa382cb874506121418e06321f98c⟩,
  ⟨75,4,[ew170,ew177,ew199,ew209,ew219],decodeHints 0x11aa354708925061d4242825055ea562826323843f3186323bac259c504a29410791241dc49596b2d6714159c5064218c⟩,
  ⟨75,3,[ew177,ew199,ew209,ew213],localHints 4 0x4848e11aa24c4759ab2d612bd4ac630a2941 0xaab6089004302b922c527010⟩,
  ⟨75,3,[ew3,ew177,ew199,ew209],localHints 4 0x11c23544988f11a152cb588b08c6141 0x9404929605049493070118a⟩,
  ⟨75,4,[ew177,ew199,ew209,ew215,ew219],localHints 4 0x9091de3844987509166acb590b15622c23185041f83e 0xc1c08cd8e82ba225522782cdcd338f49262⟩
]
def nodesBlock4 : Array Node := #[
  ⟨75,3,[ew92,ew147,ew199,ew219],decodeHints 0xa0c3a8485063546a8e11255e9414ac504c647087e6322a94128a5056118c⟩,
  ⟨75,4,[ew92,ew177,ew199,ew209,ew219],localHints 4 0x9091de3846a8ad1261d42459ab2d62abd4ac630a0841 0xccda19811431adad0fe7151adad66b1b122⟩,
  ⟨75,4,[ew147,ew177,ew199,ew209,ew219],localHints 4 0x12123bc708930fe1d42459cb2d642c4318514a0841 0x6bc6198115613ca30637121cbcbd64141e3⟩,
  ⟨75,3,[ew177,ew199,ew214,ew219],decodeHints 0x8d51aa382cb2830ea12141282af52b1413191c21f98c3191dd6118c59a504a2941⟩,
  ⟨75,3,[ew148,ew177,ew199,ew219],decodeHints 0x2830ea121413191c21f98c59a504a29418d51aa382cb57a5052b1418ee6316118c⟩,
  ⟨75,4,[ew174,ew177,ew199,ew209,ew219],decodeHints 0x11aa354705965061d4242825055ea562826323843f3191dd6118c59a504a294189312422acb088b2e2b1418ac5064218c⟩,
  ⟨75,3,[ew177,ew199,ew207,ew219],localHints 4 0x9091de3543f875091672cb590630a2941 0x99a4076003402b822a425010⟩,
  ⟨75,3,[ew95,ew177,ew199,ew219],localHints 4 0x11de354498890fd65ac858ea64c6141 0x9808969302059897040115a⟩,
  ⟨75,4,[ew177,ew199,ew209,ew219,ew223],localHints 4 0x2424778e112623c3f59cb2d5ea5631850424047 0xba16606ac6277229a2254233ad86c6c7272⟩,
  ⟨75,3,[ew0,ew150,ew199,ew209],decodeHints 0xa0abd4ac5063546a8e0b2e1d141848504c64775846316694128a5061f98c⟩,
  ⟨75,4,[ew0,ew177,ew199,ew209,ew219],localHints 4 0x2424778e11aa24c3a848b3965abd4ac630a084a 0xaab5187114310db5c5c6161995c5c616122⟩,
  ⟨75,4,[ew150,ew177,ew199,ew209,ew219],localHints 4 0x12123bc7089311e222cd596b095ea56318514a084a 0x7bd71ab115410b33d638121cbd7d79191e3⟩,
  ⟨75,3,[ew199,ew203,ew209,ew219],localHints 4 0x4778e11aa1fc3a848b11612bf4ac630a2941 0xaab52b922c52087004300610⟩,
  ⟨75,3,[ew109,ew199,ew209,ew219],decodeHints 0x8d51aa384492830ea12141282af52b1413191c21f98c3191dd6118c8aa504a2941⟩,
  ⟨75,3,[ew177,ew199,ew209,ew224],decodeHints 0x8d51aa384492830ea1214128309d2b1413191c21f98c3191de3c18c8fa504a2941⟩,
  ⟨75,3,[ew119,ew177,ew199,ew209],decodeHints 0x282af52b1413191dd6118c59a504a29418d51aa382cb874506121418e06321f98c⟩
]
def nodesBlock5 : Array Node := #[
  ⟨75,4,[ew177,ew197,ew199,ew209,ew219],decodeHints 0x11aa354708925061d4242825063ba560a112427c49596b2d621413191c21f98c3191de3c18c8aa504a29413181382698c⟩,
  ⟨75,3,[ew173,ew199,ew209,ew219],localHints 4 0x4778e11aa1fc3a848b3565ac257a958c6141 0xaab5087003201b911c416010⟩,
  ⟨75,3,[ew149,ew199,ew209,ew219],localHints 4 0x4848e11262343f59ab2d63ac4584958c6141 0x6ab699a4552218b113c10017⟩,
  ⟨75,3,[ew177,ew199,ew209,ew216],decodeHints 0x8d51aa382cb2830ea24941282af52b1413191c21f98c3192116118c59a504a2941⟩,
  ⟨75,3,[ew4,ew177,ew199,ew209],localHints 4 0x8e11b23544988d0fe1e43a596958c6141 0x492419a9745439390084161b⟩,
  ⟨75,4,[ew177,ew199,ew209,ew218,ew219],localHints 4 0x9091de3844987eb3565ac4584958c61410aa15029852 0xc3c29cd9e9cdc8449865db515505f75a558⟩,
  ⟨75,4,[ew93,ew177,ew199,ew209,ew219],localHints 4 0x4848f11de3846a8930fd66acb588af4c6141 0x8897797323a19611ab15113797944001c1c⟩,
  ⟨75,4,[ew113,ew177,ew199,ew209,ew219],localHints 4 0x12123bc708ab1261fc3a848b2d622c257a630a2941 0x6ac608703602c922e42b010cacad650e2e2⟩,
  ⟨75,3,[ew199,ew204,ew209,ew219],decodeHints 0x8d51aa382cb3191c21f98c3191dd6118c2830f212141282af52b141282b34a2941⟩,
  ⟨75,3,[ew105,ew199,ew209,ew219],decodeHints 0x8d51aa382cb2830ea12141282af52b1413191c21f98c3191dd6118c59a504a2941⟩,
  ⟨75,3,[ew177,ew199,ew217,ew219],decodeHints 0x8d51aa382cb28310212141282af52b1413191c23898c3191dd6118c59a504a2941⟩,
  ⟨75,3,[ew114,ew177,ew199,ew219],decodeHints 0x2830ea121413191c21f98c59a504a29418d51aa382cb57a5052b1418ee6316118c⟩,
  ⟨75,4,[ew177,ew198,ew199,ew209,ew219],decodeHints 0x11aa3547059650638424282af52b1418931242e2cb0b6b2e221413191c23898c3191dd6118c59a504a29413181682c98c⟩,
  ⟨75,3,[ew176,ew199,ew209,ew219],localHints 4 0x4778e11aa1fc3a848b3565ac257a958c6141 0xaab5087003201b911c416010⟩,
  ⟨75,3,[ew151,ew199,ew209,ew219],localHints 4 0x4848ef1262344487f09166acb58eb08c6141 0x4ab49966334817c112b10015⟩,
  ⟨75,3,[ew177,ew199,ew208,ew219],localHints 4 0x4848ef1aa2ac3f87509165ac257a630a2941 0xaab5076003502c822b429010⟩
]
def nodesBlock6 : Array Node := #[
  ⟨75,3,[ew96,ew177,ew199,ew219],localHints 4 0x8ef1b235449848b2d63ac257eaf4c6141 0x297219a9523269890062141b⟩,
  ⟨75,4,[ew177,ew199,ew209,ew219,ew225],localHints 4 0x9091de384558931121fc24596b08c61410c21802f85e 0xdb37727be744ba87e7a15505f955e65c55a⟩,
  ⟨75,4,[ew1,ew177,ew199,ew209,ew219],localHints 4 0x4848ef1c63846a8ab1262243a596b08c6141 0x88934593b3519a11b217115663b3b001c1c⟩,
  ⟨75,4,[ew116,ew177,ew199,ew209,ew219],localHints 4 0x12123bc708931121fc3a59ab2d612bd4ac630a2941 0x6bd68b004302e922d527010cbd6d6a0e2e2⟩,
  ⟨75,3,[ew177,ew199,ew206,ew226],decodeHints 0x23546a282af52b1412831c23e9413192116118c3191c23898c59a504a2941⟩,
  ⟨75,4,[ew177,ew199,ew206,ew209,ew219],decodeHints 0xb2e248658e11263bacb2830ea12141282af52b14128328a511413192121f98c3192116118c3192124218c59a504a2941⟩,
  ⟨75,4,[ew177,ew199,ew209,ew219,ew226],localHints 4 0x24247d8f11de38c70892b3565ac4318514a0865 0x77558a0144118c114413dd338933ab36121⟩,
  ⟨75,3,[ew178,ew199,ew209,ew219],localHints 4 0x9091de3543f875091622c257e630a2941 0x99a4076003402b822a425010⟩,
  ⟨75,3,[ew175,ew199,ew209,ew219],decodeHints 0x8d51aa384492830ea12141282af52b1413191c21f98c3191dd6118c8aa504a2941⟩,
  ⟨75,4,[ew2,ew177,ew199,ew209,ew219],decodeHints 0x11aa3bc492830ea12141282b11621413192121f98c3191de3c18c59a504a29418e112565acb588505621410d26303418c⟩,
  ⟨75,3,[ew182,ew199,ew209,ew219],localHints 4 0x4848e11aa1fc3c59ab2d612bd4ac630a2941 0xaab6089004302b922c527010⟩,
  ⟨75,3,[ew171,ew199,ew209,ew219],decodeHints 0x8d51aa382cb2830ea12141282af52b1413191c21f98c3191dd6118c59a504a2941⟩,
  ⟨75,4,[ew94,ew177,ew199,ew209,ew219],decodeHints 0x11aa382cb2831c23e941282af52b1413191c23898c3192116118c59a504a29418931263bacb888506221410d86303598c⟩,
  ⟨75,5,[ew177,ew199,ew209,ew219],decodeHints 0xdab2e3846a0d51de24c6a0cf1de384700ccb2e24acb0c8506249410c71123843a0c511224c240ba506381410b0505659410aeb123babd0acb1165a560a25063b9410986322498c0972123847009321224c3f08c6323818c0866316598c0852123bc7708121165ac207a6323b98c075211672cd06a630a09410606316714505f210a0941⟩,
  ⟨94,3,[ew719,ew749,ew801,ew806],localHints 4 0x4f69cd3926dccc98d2fe053ee7d6f81efbd7 0x37b399a700c3667a22381154⟩,
  ⟨94,3,[ew719,ew749,ew762,ew807],localHints 4 0x5059ed3b6734e49b731a5fcba816fb9f5be0 0x16917786a1b15568001c4432⟩
]
def nodesBlock7 : Array Node := #[
  ⟨94,3,[ew677,ew719,ew749,ew762],localHints 4 0x9ed39a724db98d2fdf73eb7c0f65ebbcf 0x14b13342001574a488916672⟩,
  ⟨94,4,[ew685,ew719,ew749,ew762,ew806],decodeHints 0xfae634e67d736e6dce498d3b5f5cf67d72fe5fcc69c8f81f03eb998fba76c0b0e3318384c65aefac37beb7aef5decbd9⟩,
  ⟨94,3,[ew425,ew719,ew749,ew806],localHints 4 0x27bced9cd3926340d7d6f81ecbd7 0x56029522402375308031232⟩,
  ⟨94,3,[ew719,ew749,ew756,ew762],localHints 4 0xa1139a724db98d2fdf73eb7c0f65ebbcf 0x74a414b18891334266720015⟩,
  ⟨94,3,[ew44,ew719,ew749,ew762],localHints 4 0x4f79cd3966dcc697efadecbd7 0x526538233503272405051343⟩,
  ⟨94,4,[ew719,ew749,ew758,ew762,ew806],localHints 4 0x142276ce69c931a0940b7dcfadecbd75ae1d43a073 0x6ac6a2a160634ab446e4d4aba5696575458⟩,
  ⟨94,4,[ew468,ew719,ew749,ew762,ew806],localHints 4 0x5089ed3b6734e49b731a093ee7d6f65ebbcf 0x36937786a3b36862353202a68683c3c1142⟩,
  ⟨94,4,[ew634,ew719,ew749,ew762,ew806],localHints 4 0x5089db39a724cc98d2fdf73eb7c0f65ebbcf 0x47a4179114c1667933480159797c4c4b122⟩,
  ⟨94,3,[ew719,ew757,ew762,ew806],localHints 4 0x9ed3ca734e49b731df73eb7c0f65ebbcf 0x4894778114b126a233420015⟩,
  ⟨94,3,[ew635,ew719,ew762,ew806],localHints 4 0x9ed39a724db98d2fdf73eb7c0f65ebbcf 0x47a466723342889114b10015⟩,
  ⟨94,3,[ew719,ew749,ew802,ew806],localHints 4 0x9ed3ca734e49b7319f73eb7c0f65ebbcf 0x4694778114b128a233420015⟩,
  ⟨94,4,[ew717,ew719,ew749,ew762,ew806],decodeHints 0xfae724e67d736e6dce47aef5df5cf67aef66724f27c0f81f5bd979ef3debbee98d3196bbeb0f6fac3d3d70f2f5e663d9⟩,
  ⟨94,3,[ew719,ew748,ew762,ew806],localHints 4 0xa113da76cdb99931a5fbee7d6f81ebbcf 0x36b3889113a1556422370014⟩,
  ⟨94,3,[ew494,ew719,ew762,ew806],localHints 4 0x4f69cb36e6340d7dcfadebbcf 0x267606500420165618213010⟩,
  ⟨94,3,[ew432,ew719,ew749,ew806],localHints 4 0x27bcf69db3926340d7d6f81ecbd7 0x57029522402365308031232⟩,
  ⟨94,4,[ew719,ew749,ew762,ew806,ew808],localHints 4 0x14227ccf69e53b6724cc98cfadecbd75ae1fc3f07d 0x97266367e6144047a446c45578b6d684a48⟩
]
def nodesBlock8 : Array Node := #[
  ⟨94,4,[ew38,ew719,ew749,ew762,ew806],localHints 4 0x5089f33da76ce69c936e664c697efadecbd7 0x2782667002a03572b250905442c2c090911⟩,
  ⟨94,4,[ew654,ew719,ew749,ew762,ew806],localHints 4 0x5089ed3b6724cc98d2fdf73eb7c0f65ebbcf 0x47c417a114b16723342001597c4c4a1a182⟩,
  ⟨94,3,[ew719,ew745,ew762,ew809],localHints 4 0x1422834e69c936df73eb7c0f65ebbcf 0x41a1667484001533422792⟩,
  ⟨94,4,[ew719,ew745,ew749,ew762,ew806],localHints 4 0x50aa113b6724c697efb9f5be07b2f5de7883 0x58b528025b298b5b5a27783445311263cc3⟩,
  ⟨94,4,[ew719,ew749,ew762,ew806,ew809],localHints 4 0x508a0d3da76ce69c9319f73eb7c0f65eb883 0x664cc447841179094a4522527b233425225⟩,
  ⟨94,3,[ew719,ew749,ew763,ew806],localHints 4 0x4f69db3926dccc98d2fdf6beb7c0f7decbd7 0x47a499b700c4667133482115⟩,
  ⟨94,4,[ew43,ew719,ew749,ew762,ew806],localHints 4 0x2844f69db3926dcc697efb9f5be07b2f5d6b886 0x58d59b8b5c5778344536336a81505223636⟩,
  ⟨94,3,[ew719,ew749,ew773,ew806],localHints 4 0x9db39a724db98d2edf73eb7c0f65ebbcf 0x47a4889114b1296233420015⟩,
  ⟨94,4,[ew493,ew719,ew749,ew762,ew806],localHints 4 0xa1141a76ce69c936e664c67dcfadf03d97aef3d6b888 0x6bc6ab336f34be455642237881606d39494⟩,
  ⟨94,5,[ew719,ew749,ew762,ew806],localHints 5 0xa113da76ce69c936e664c697efb9f5be07b2f5de7ad711221c428841042044007c0f01dc3b072 0x6459166e9466d98646915baf6566964e6f743a8e63b6e632316337a63a2e3be93356f32d69423eef63e3064b7064a3163f6f1c9cd13f2d0bdce04b32⟩,
  ⟨112,2,[ew113,ew511,ew545],localHints 3 0x2384407eafc928186 0x1502a1218⟩,
  ⟨112,3,[ew511,ew527,ew539,ew545],localHints 4 0x4df8e113224c4087efd5e4bc1780940c308b 0xc969298220421b71153112a1⟩,
  ⟨112,3,[ew475,ew511,ew527,ew539],localHints 4 0x4df8e114a24c4087efc9f6bc9782f0128186 0x1631042001509ca99181b070⟩,
  ⟨112,3,[ew113,ew501,ew511,ew544],localHints 4 0x2424708931021fbf57e4940c308b 0x1851370391276221412342⟩,
  ⟨112,4,[ew501,ew511,ew527,ew539,ew544],decodeHints 0x137e24c5289294224c404a0940473c14a061a3843f30c619e4bc030c619283ed11b124464497eaf95fabe57f894242186⟩,
  ⟨112,3,[ew511,ew527,ew540,ew544],localHints 4 0x238449880fc9f2be3780a4d28186 0x898518711661398300352141⟩
]
def nodesBlock9 : Array Node := #[
  ⟨112,3,[ew511,ew527,ew535,ew544],localHints 4 0x9051fe384498810fdf93e5782f0128186 0x48a8187115310960042001b0⟩,
  ⟨112,3,[ew113,ew351,ew511,ew544],localHints 4 0x4828e1126203f47e4a4d28186 0x67673763001651124181⟩,
  ⟨112,4,[ew351,ew511,ew527,ew539,ew544],decodeHints 0x137e24c5289294224c404a0940493c14a1126384498e0fd1f2be67caa4e422508931c224c70122f94483e57f8940c3186⟩,
  ⟨112,4,[ew508,ew511,ew527,ew539,ew544],localHints 4 0x4e48e11262043f7f8fd5f2bce782f0128186 0x5aca1a9117310b800520170caca65717140⟩,
  ⟨112,4,[ew106,ew511,ew527,ew539,ew544],localHints 4 0x2724828e1126203fc7eafb5f2bce792f0528186 0x5ada1a911821abab3454161abab75c1c100⟩,
  ⟨112,4,[ew509,ew511,ew527,ew539,ew544],localHints 4 0x1406424828e11262043f7e4fb5f2bc9782f0128186 0x5be51c9117310b804200160aae5e5c1c1d0⟩,
  ⟨112,4,[ew24,ew511,ew527,ew539,ew544],localHints 4 0x280c849051c224c407f8fd5f93e5782b6928186 0x4ad41b8115312ca64647171996464717100⟩,
  ⟨112,3,[ew524,ew527,ew536,ew544],decodeHints 0x30d1c21f9864a1126202504a061a411867cd1263f4497ca619f1a50⟩,
  ⟨112,2,[ew113,ew352,ew544],decodeHints 0x30d1c21f9864a1126202504a061a41186⟩,
  ⟨112,2,[ew352,ew527,ew546],localHints 3 0x23f44987ef9528186 0x311098068⟩,
  ⟨112,3,[ew352,ew524,ew527,ew544],decodeHints 0x4a1126202507cb1244d449132940c347087e618c3250904619f3186⟩,
  ⟨112,2,[ew113,ew511,ew546],decodeHints 0x30d1c1f19864a0fc9f2a504a061a3f986⟩,
  ⟨112,3,[ew113,ew511,ew524,ew544],decodeHints 0x1f9449138fc8c347087e618c30997c661928449880941f2a504a061a41186⟩,
  ⟨112,3,[ew113,ew511,ew527,ew544],localHints 4 0x2424708930fdfa3f27caf8d28186 0x4784086009203787113050⟩,
  ⟨112,3,[ew511,ew524,ew527,ew546],decodeHints 0x4a1126202507cb1244e25030d1c21f98630c9424118630c26a3f186⟩,
  ⟨112,3,[ew376,ew511,ew524,ew527],decodeHints 0x7e4940c3250904618c33e57cc61a24a508809423fc498e061a1f986⟩
]
def nodesBlock10 : Array Node := #[
  ⟨112,4,[ew511,ew524,ew527,ew544],localHints 5 0xa032124147f8e11262043f7eafc9f33e54a06185009f13c2744d898 0xef3c5ce8bda771d0544dce9920873862520e7338d27be4e619e6344d239e51898e632cc14200b49906⟩,
  ⟨112,3,[ew352,ew527,ew539,ew544],localHints 4 0x4df8e114a24c4087efb5e4bc1780940c3099 0xc9a9298220421b7115311261⟩,
  ⟨112,3,[ew511,ew527,ew539,ew546],localHints 4 0x4df9051c2294498810fde4bc1780940c309c 0xc898287220421a61153112b1⟩,
  ⟨112,3,[ew376,ew511,ew527,ew539],localHints 4 0x4df8e114a24c4087efc9f6bc9782f0128186 0x1631042001509ca99181b070⟩,
  ⟨112,4,[ew511,ew524,ew527,ew539,ew544],decodeHints 0x137e24c5289294224c404a09404ebc114912451c497caf95fe25030d1c21f98630cf25e018630c9424118630c2896d186⟩,
  ⟨112,4,[ew511,ew527,ew539,ew543,ew544],localHints 4 0x2724848e11261fbfc7daf99f2bce782940c309e 0xbaba5ada05baba225831b91144115611c71⟩,
  ⟨112,3,[ew511,ew524,ew527,ew544],localHints 4 0x120a3fc708931021fbf27ccf9528186 0x1761279741085001a00230⟩,
  ⟨112,3,[ew113,ew511,ew544,ew547],decodeHints 0x892fc8c34847c6618c34708e2619282507cb1fe203e57ca619fa186⟩,
  ⟨112,2,[ew113,ew510,ew544],decodeHints 0x30d1c21f9864a1126202504a061a41186⟩,
  ⟨112,3,[ew25,ew113,ew511,ew544],decodeHints 0xc348487e619f2c49905125f29867e861a383f2152619f19864a0941f2bf2⟩,
  ⟨112,4,[ew113,ew511,ew527,ew544],localHints 5 0x280c848e11261fbf57e8fc9f2be34a0618550a814e2744908e 0x14f515ce23dea728ce341ef839a6798ca34030829060192f4c5ce8bde9738623a5474c12c319905a4c6⟩,
  ⟨112,4,[ew113,ew511,ew527,ew539,ew544],localHints 4 0x137e424708a51261fbfc7e4fb5f2bc9780940c309d 0xeabacaca7801c9114311d61caca5522d1d1⟩,
  ⟨112,4,[ew373,ew511,ew527,ew539,ew544],localHints 4 0x2724828e11262043f7f8fc9f33e579c940c30a7 0x4ada2a926421b81145112c1dada04723131⟩,
  ⟨112,4,[ew511,ew526,ew527,ew539,ew544],decodeHints 0x137e24c5289294224c404a0fc9e0a508e112680be5a02f964125030d2121f98630cf25e018630c941f698630d21242186⟩,
  ⟨112,3,[ew511,ew527,ew538,ew544],localHints 4 0x9bf20a3fc708931021fbf27ccf9528186 0xb797176114210850023001a0⟩,
  ⟨112,3,[ew118,ew511,ew527,ew544],localHints 4 0x9bf35a40c70893101fa3f27caf8d28186 0x4b6408a00920778b11343050⟩
]
def nodesBlock11 : Array Node := #[
  ⟨112,4,[ew511,ew527,ew539,ew544,ew547],localHints 4 0x90920a40c7f8e31c224c407caf25e025030c2c0578a8 0x9927717ac744ae8707e3ff33ab336533de3⟩,
  ⟨112,3,[ew510,ew527,ew539,ew544],localHints 4 0x4df8e114a24c4087efb5e4bc1780940c30a9 0xc9a9298220421b7115311261⟩,
  ⟨112,4,[ew25,ew511,ew527,ew539,ew544],decodeHints 0x137e24c52893402414497ca2a9f2c8230d2121f98630cf25e018630d206411868e1125f2d017cb405282501646196d186⟩,
  ⟨112,3,[ew502,ew527,ew539,ew544],localHints 4 0x5008ff1c22043f7e4fb5f2bc9782f0128186 0x5ab51c9117310a8004200160⟩,
  ⟨112,3,[ew511,ew527,ew541,ew544],localHints 4 0x8e31c2294497e4fb5f2bc9782f0128186 0x889519a117310ab004200160⟩,
  ⟨112,3,[ew511,ew525,ew527,ew544],localHints 4 0x4708a51262043f7e4fb5f2bc9782f0128186 0x1a915aba71310c8001600420⟩,
  ⟨112,4,[ew374,ew511,ew527,ew539,ew544],decodeHints 0xf963847f7cb402382504a0fc9e0a5030d1c23898630cf25e018630c941f69868931245b3e516af96412501686196d186⟩,
  ⟨112,3,[ew108,ew527,ew539,ew544],localHints 4 0x4708a51262043f7e4fb5f2bc9782f0128186 0x5aba1a9117310c8004200160⟩,
  ⟨112,3,[ew511,ew539,ew542,ew544],localHints 4 0x4708a51262043f7e4fb5f2bc9782f0128186 0x1a915aba71310c8001600420⟩,
  ⟨112,3,[ew115,ew511,ew539,ew544],localHints 4 0x4df8e114a24c4087efc9f6bc9782f0128186 0xc9a90b700420198116311050⟩,
  ⟨112,4,[ew511,ew527,ew537,ew539,ew544],decodeHints 0xf9624c529c912680be54a1126202504a0fc9e0a504a02e85ca5030d1c21f98630cf25e018630c2e16d18630c941f6986⟩,
  ⟨112,4,[ew511,ew527,ew539,ew544,ew548],localHints 4 0x5019c9362424828a5125fe3ed7caf3928186 0x6633bc715511b811551022009a002200140⟩,
  ⟨112,4,[ew26,ew511,ew527,ew539,ew544],localHints 4 0x5019c937e384498810fdfe3ed7caf3928186 0xac818711551096002200140b83351512020⟩,
  ⟨112,4,[ew117,ew511,ew527,ew539,ew544],localHints 4 0x1406724df9b1212414497e4fb5f2bc9782f0128186 0xcd51d9117310ab00420016088e59191a0a0⟩,
  ⟨112,5,[ew511,ew527,ew539,ew544],decodeHints 0x17cf96724df17b40624c4917940672452176f9624c4916e9423825016720a24c4916320a3844015c94224a5015a941f2a50158ff055bf214cff1f2bc114a94050a505b461a2498612f212384705b521224c3f12c61a381865b4619fa98612af39f2bc95b4f39fabc0128619f29865b4619fe186127211282505b5211fe3ed11e61928186⟩,
  ⟨122,3,[ew636,ew662,ew669,ew673],decodeHints 0x97f2fe634498d51aa384498670ce7347988d11a24c708eb02e05c9499102e05c57⟩
]
def nodesBlock12 : Array Node := #[
  ⟨122,3,[ew363,ew636,ew662,ew669],localHints 4 0x4c697f1e63846a8af126233ed7d6f9df2be0 0x1a71217343bbc688965569⟩,
  ⟨122,4,[ew636,ew659,ew662,ew669,ew672],localHints 4 0x13ae65cc697f1e63846a8af1262340b7d6f94608c0 0xbbc68896ade160622335569744774477447⟩,
  ⟨122,4,[ew636,ew662,ew669,ew671,ew672],localHints 4 0x4eb99731a3cc708af1262340b7dafadf3be5 0x868606a6b086869202c5568744770107232⟩,
  ⟨122,4,[ew143,ew636,ew662,ew669,ew672],localHints 4 0x265cc697f25a3cc708af1262340b7dafadf2be0 0xbbc6868602d55687447723286861192a4a4⟩,
  ⟨122,3,[ew639,ew662,ew669,ew672],localHints 4 0x4c28f31c2354578a11262340b7d6f9df2be0 0xc67699a6001b556a81218433⟩,
  ⟨122,4,[ew359,ew636,ew662,ew669,ew672],localHints 4 0x132e634798e11aa2bc4988d02df5be77caf816f8c5 0x38d8aab823c778b93439669d8d8e3551606⟩,
  ⟨122,3,[ew636,ew662,ew670,ew672],localHints 4 0x99731a5fc5789b126233ed7d6f9df2be0 0x99a63676001b556a81218343⟩,
  ⟨122,3,[ew360,ew636,ew662,ew672],localHints 4 0x4c697f1e63846a8af126233ed7d6f9df2be0 0x889655697343bbc6001a1721⟩,
  ⟨122,4,[ew636,ew660,ew662,ew669,ew672],decodeHints 0x12fe5fcc6892fae24c4d7c0f81f2ccb8e1124643e518ef963cbeb88d11a24cc68aef95f3be58aefadf6beb81725a4b40b⟩,
  ⟨122,3,[ew470,ew662,ew669,ew672],localHints 4 0x136e65c798e115e28446816fadf3be5 0xa45474740908747401062236⟩,
  ⟨122,3,[ew636,ew662,ew668,ew672],localHints 4 0x9972fe3cc708d515e24c46816f9df2be0 0xaab577850019445861216336⟩,
  ⟨122,3,[ew145,ew636,ew662,ew672],localHints 4 0x136e614bf8f31c22bc497cef95f1be0 0x860a8985010486870202352⟩,
  ⟨122,4,[ew636,ew662,ew669,ew672,ew674],localHints 4 0x132e3cc728e115e26c49816fadf3be55be330658ca 0x8824414be466bd94e4d07737bcba454a77a⟩,
  ⟨122,4,[ew35,ew636,ew662,ew669,ew672],localHints 4 0x4cb98d2fe3cc708d515e24c46816fadf3be5 0xaab57950c09445b60106336850c0c223636⟩,
  ⟨122,4,[ew361,ew636,ew662,ew669,ew672],localHints 4 0x4cb8f31ca3846a8af12605bed7d6f9df2be0 0x19c1893001c59a97121734366c1c1b37575⟩,
  ⟨122,4,[ew636,ew662,ew667,ew669,ew672],decodeHints 0xf9624c5298d12665be58d51aa384497c0f81f2c797d7422843eb88d11a24c708aef95f3be581742684c0b8aefadf6beb⟩
]
def nodesBlock13 : Array Node := #[
  ⟨122,3,[ew471,ew662,ew669,ew672],localHints 4 0x136e634798e115e25c46816fb5f5be5 0xa49414548118749400361216⟩,
  ⟨122,3,[ew636,ew661,ew669,ew672],localHints 4 0x9cd31a5fc798d515e24c46816fb5f5be0 0x99a577b50018445a63366121⟩,
  ⟨122,3,[ew362,ew636,ew669,ew672],localHints 4 0x138a634798dd1aa2bc497dafadf1be0 0x690a6765010469680202352⟩,
  ⟨122,4,[ew636,ew662,ew669,ew672,ew675],decodeHints 0x112624be57cb31a65c521a6fadf58d27d731a733eb8f2fadf5c791a302e05adf9c531a63cc68af02e05c578aefadf6beb⟩,
  ⟨122,4,[ew36,ew636,ew662,ew669,ew672],localHints 4 0x4cb98d2fe3cc708d515e24c46816fb5f5be5 0xac577859119445863366121b50019193636⟩,
  ⟨122,4,[ew144,ew636,ew662,ew669,ew672],localHints 4 0x139a714cb98f31a5fc798af12605bed7d6f9df2be0 0x9a13ae30018daba7121734366c183837575⟩,
  ⟨122,5,[ew636,ew662,ew669,ew672],localHints 5 0x4cb98d2fe4ac798e11aa2bc4988d02df6beb7cef95f02df1ac3546a0d019e338668c918c310618c2 0x5bb7a5729a4f37b43a943c2f6362962e2f7242941e1cd1438d0c1ce0639864a93656f36569464af765595649ce6498f655ce6573564a1064b3165610⟩,
  ⟨124,3,[ew631,ew663,ew664,ew666],decodeHints 0x2534a6811125592b28630ce0443188d11a24cac80d01a044578650c605c31⟩,
  ⟨124,3,[ew321,ew631,ew663,ew664],decodeHints 0x1593e064caca0340681115d63ab256eaca534a695912618ab288d11a24cac⟩,
  ⟨124,4,[ew631,ew663,ew664,ew665],localHints 5 0x4b395929a47c858af12623431817022033e97c0c9965ac756eac86c8d8 0x54e5474a939a9ce1045174220609c212848a1d0a30a825b9af9b5ee72e737a92ba256a53e8f7948b109651bc42⟩,
  ⟨184,3,[ew125,ew133,ew136,ew141],decodeHints 0x1fe4528feff2234468a4ff5f7bef7f9161e74438fcf39e73ed902f39de3bc⟩,
  ⟨184,3,[ew107,ew125,ew136,ew141],decodeHints 0x1fe4528feff1de43a86eef1de3e07bcef2234468a4ff5f7bef7f9161e73bc⟩,
  ⟨184,3,[ew125,ew132,ew140,ew141],decodeHints 0x1fe4528feff2234468a4ff5f7bef7f9161ef4528ccf79de3bc7bcf7e40bde⟩,
  ⟨184,3,[ew111,ew125,ew132,ew141],decodeHints 0x2234468a4ff5de43a86eef1de3cf79cef1fe4528feff1f7bef7f9161ef3bc⟩,
  ⟨184,3,[ew125,ew132,ew136,ew142],decodeHints 0x1fe4528feff2234468a4ff5f7bef7f9161de3bc86eff23343786f0e23f437⟩,
  ⟨184,3,[ew112,ew125,ew132,ew136],decodeHints 0x1f7bef7f9161de3e07bcef1de3cf79cef2293fc8feff2234468a4ff61bbbc⟩
]
def nodesBlock14 : Array Node := #[
  ⟨184,2,[ew125,ew127,ew130],localHints 3 0x241c808ff119f7bbc 0x2990a0068⟩,
  ⟨184,3,[ew125,ew127,ew132,ew141],decodeHints 0x2234468a4385fe4528feff1f7bef7790ea1bbbc778f3de73bc778ff241bbc⟩,
  ⟨184,2,[ew30,ew98,ew125],localHints 3 0x4467f8fbdecbbc 0x80840851a⟩,
  ⟨184,3,[ew98,ew125,ew132,ew141],localHints 4 0x23fc588a50ea1bbfc7def65de0e3 0x3073165113214974832121⟩,
  ⟨184,3,[ew125,ew130,ew132,ew136],decodeHints 0x1f7bef7f8386293fc8feff223446778f81ef3bc778f3de73bc77914a403bc⟩,
  ⟨184,3,[ew30,ew125,ew132,ew136],localHints 4 0x23fc5288cff5fe3e07bcf65de0e3 0x7057143117215958672121⟩,
  ⟨184,4,[ew125,ew132,ew136,ew141],localHints 5 0x9051fe2c45288d1161d4377faff1f7bee7c0f79ecbcf79cef0730e51c8388700df1bc3746e0db 0x96a5bc637ad4b129e2f94df38c4d13cca333c672964d951556c56c4a2b0a50d5093e0272a4a5054d9b1a05aa6a⟩,
  ⟨190,4,[ew1006,ew1025,ew1028,ew1040,ew1043],localHints 5 0x4cb98d3062ec5b8af125fe3fa7aaf4de8bcb74ea70e99ce 0x739ea03140014600a9e1098810040b5354211e020080808829⟩,
  ⟨190,5,[ew987,ew1006,ew1017,ew1025,ew1040,ew1043],localHints 5 0xc2332e634c191521e2dc578930c6003fa7eaf4de8bcb74eb3965aba56a74ce70e8 0xa52af13ea2129021c9c31b56328df37908bb104415c641b03178429384410c023004c1⟩,
  ⟨190,5,[ew392,ew987,ew1006,ew1017,ew1040,ew1043],localHints 5 0x99932e634c197922a2dc57892fe5fabef7a6f45e5ba759cb2d5d2b756aac8e99ce 0x294abccf9998c699f2794adb1442338117800a4000e200e00bea10ad2118ee100410⟩,
  ⟨190,5,[ew951,ew1006,ew1017,ew1028,ew1040,ew1043],localHints 5 0xc2532e634c193d16e2bc49830ff1fabd37a2f2dd3ae259cb2d5d2b756a74ce70e8 0xa52b00ca010ad213410633da61861381cedb1c270dcc733850a884c508220c444008a2⟩,
  ⟨190,5,[ew951,ew987,ew1017,ew1030,ew1040,ew1043],localHints 5 0x4cc98d30643c7c8b715a24c31800fe5fabd37a2f2dd3b1061ec3985acb574ad4e99ce 0x2d6bc62889da6694558084f689c204e2002d209000220031a042c507011104100403⟩,
  ⟨190,5,[ew426,ew951,ew987,ew1017,ew1040,ew1043],localHints 5 0x132e634c19791f22dc497f2fd5f7bd37a2f2dd3b1061eb3963aba56aac8e99ce 0x294ac1f09c1ad758118000b480a5300309042c50442204010120881eceb38630180609024⟩,
  ⟨190,5,[ew951,ew987,ew1005,ew1006,ew1017,ew1040],localHints 5 0x3104cb98d30643c5b8af12618bf97eafbde9bd1796e9d672cb574ad4e99ce 0xa52c545d1626099294dd1134557010600044014008380149c2220823085d30802f⟩,
  ⟨190,4,[ew951,ew987,ew1002,ew1017,ew1040],localHints 4 0x9b73065fc5989311a18bf57def2dd3acb574ad4e99ce 0x7782b8ee292baf5aa24aa00add612421311bca0a⟩,
  ⟨190,5,[ew437,ew951,ew987,ew1006,ew1017,ew1040],localHints 5 0x265cc698316e2bc49862fe5fabef7a6f45e5ba761eb3965aba56a74ce70ef 0xc634756d5a370dc152021194260896910ca31104114673a41e3042079060180a82⟩
]
def nodesBlock15 : Array Node := #[
  ⟨190,6,[ew951,ew987,ew1006,ew1017,ew1040,ew1043],localHints 6 0x5d0b2550a65cc698323e43c628b715e24c317f2fd5f7bd97aef4de8bcb74ec4986b0c616c2583b0660ac1181b025f2b8970ace596ae95a9d339c3c0770ed1d83ac750e9 0x22b2bb65aedb2c8a5949189aa5a6a3a42652498a18ed8638a226d25696554d559965505517b6d4e2898b6d4a28912491238c32494638c7947a2c9e89651ec1c74077e275f41b1e21c72c74092422cb1c91cfbcc1da1c8b08ba596eb2c225208b488227a0b5c22220824904b2c024920b210c0a21a2101c720f210426⟩,
  ⟨190,5,[ew951,ew987,ew1017,ew1018,ew1040,ew1043],localHints 5 0x131a60cbd90f1f22b44988d0c6003f57a6f2d873045a4b3965aba56a74ce71c8 0x2b5b42d0b41896207370c6d60ca37be06332868982138cc31424212d42110821906200044⟩,
  ⟨190,5,[ew562,ew987,ew1017,ew1025,ew1040,ew1043],localHints 5 0x99932e634c197b21e3e45689311a18c007f4fd5e9bcb59cb2d5d2b553874ce71c8 0x294abc4fa8849408926908c510c4739e73aa6700050810642be2f2aac5b888522c21⟩,
  ⟨190,5,[ew437,ew562,ew951,ew987,ew1017,ew1040],localHints 5 0x132e634c197b126234317eafbde9bcb59cb2d63aba56a74ce71c8 0xa52c675bce5298624a04330c4011e4b92c661982120a108b9836b5c770a227462e⟩,
  ⟨190,6,[ew562,ew951,ew987,ew1017,ew1040,ew1043],localHints 6 0x1646a1d0b9db32e634c197b23e43c5689311a18bf97eafbdecbd3796c4986b0c616c1d83305608c0d812f95c4b3965ac7574ad4e99ce3903d0798f2 0x1b96499f9269656df7c608689f8622dd19f1866da72669c6db1a618a7de8257a07df2a528a34a9db6e736329b2a024828620a249806185945a9f7ea96515f14598565b61999715b14518630924118614914d34314c14d28a4659557df4a59517df3e69946db4269936db38618c24900618e249a4c116284a0d1d6145⟩,
  ⟨190,5,[ew951,ew987,ew1025,ew1028,ew1040,ew1043],localHints 5 0x30a4cb98d3064f4878f91260c4007f8fe9faae659cb2d5d2b553874ce70e8 0x94a6e241c42312433a663352621895745c73a507084c732cae7b8a9a14852284218c05⟩,
  ⟨190,5,[ew595,ew951,ew987,ew1017,ew1040,ew1043],localHints 5 0x2634c197b21e3e45689311a18c007eaf4de5b0c616b2d63aba56a74ce71c8 0x294abc7268c6c58dce7d60b9aca530c4f8884a4886618800112afabd6859c661982120882⟩,
  ⟨190,4,[ew951,ew975,ew987,ew1017,ew1043],localHints 5 0x4fa9832fe3e44988d0c5ff3f57e4fbdd3ace574ad4e99ce 0x341465ad80018e6431ef1184601408739ac498460100308468⟩,
  ⟨190,5,[ew601,ew951,ew987,ew1017,ew1025,ew1043],localHints 5 0x4cb98d30643c7c8ad12623431800fe9faba7616b3965aba56a74ce70f8 0x1374dc38b0651b5ae0bc2178466091d07084322826092529b80949d6348d0149284⟩,
  ⟨190,5,[ew951,ew987,ew1017,ew1024,ew1025,ew1043],localHints 5 0x62199731a60c878f915a24c46863001fd3f57a2e9d672cb574ad4e99ce 0x126c9b18c9b440a0b110425204c6340e001c039800114036bda108d131886901403⟩,
  ⟨190,6,[ew951,ew987,ew1017,ew1025,ew1040,ew1043],localHints 6 0xbb1672a5ccb98d3064848f90f1f22b44988d0c601c007f4fd5ebbd174ec498830f61cc2183b0660ac1181b025f2b9972ace596ae95a9d339c3e87c8f71ec3cc760e9 0x1eaeab24aacaeb7a4918aeb564919aeb52491679e4cd4d779e486489449a249e846226424978986c82179e26c24fb8b25a24792396b8e59241eb1c714775e71d39b1de1e51251d01c704795094744730924c0cc1c91caacaa64929ae62a490ab0ab5e7adb2c29e291bc829a21124928f29145f2871c230c0071ca30a⟩,
  ⟨190,5,[ew951,ew987,ew988,ew1017,ew1040,ew1043],localHints 5 0x99731a60cbc8f916e24bf97eafbde9bd1796e9d86b065a4b3965aba56aac8e99ce 0x2b5b44b1a15ce796298a2efbbcb018c128800c50007280c00c6610b561108812042400404⟩,
  ⟨190,5,[ew392,ew601,ew951,ew987,ew1017,ew1043],localHints 5 0x265cc69832f23e44988cfd5f7ba759cb2d63aba56aac8e99ce 0x6638cb5b005298046358221807011ef8312951900512248320c18c0701c218aa2a⟩,
  ⟨190,6,[ew392,ew951,ew987,ew1017,ew1040,ew1043],localHints 6 0x2cdd4ca2140a65cc69832f24847c8ad126233f97eafbdebbd174ec498830f61cc1d83305608c0d812f95ccb3965ac7574ad5591d339c3f47e0ea 0x1b92395e8e59246de78938999e7a63a225e2496da72569c6db26524379d7e475f79e0e40c308365b6192d70db0c324829c20a2490dc0c790785e7a19201de787947a5b6e99651db1ce3851cc1ce2491c30cc28a0030c728746491579e4a491479e3e59536db42594f6dba0c1962463430cc28a0430cd28a9ce1161c4⟩,
  ⟨190,5,[ew837,ew951,ew987,ew1017,ew1040,ew1043],localHints 5 0x99732a634c598321e2dc49863001fabd174eb3965ab556474ce71c8 0x1ef8b08e5908a4902d60428384242860c8b2499a4632140009991645334cca4290c130442⟩,
  ⟨190,6,[ew951,ew987,ew1017,ew1028,ew1040,ew1043],localHints 6 0x5ebb5d582afccc99731a60ca293d2423e44983d061fe3f57b2f4de5b12620c3d8730b614c1d83305608c0d812f95ccb89672cb574ad4e99ce1fe3d8760eb 0x1c9a59e09679a67208168204a699782046699471c4279d571c3e79c8388aa082a38a2202087087e779f71c22720dac62181898209268e4820266249349a5c72934b25c24eb0425810e20824d2534dd1661628208a684580516715b71a6e7645705a03a0530514116832814e1472081c21c52051cd1c5245140147247⟩
]
def nodesBlock16 : Array Node := #[
  ⟨190,6,[ew951,ew987,ew1017,ew1042,ew1043],localHints 5 0x603af15debb55e99731a60cbd92123e43c7c89f12618bf57dee9db1b0c604b9965aba56aac8e99ce 0xdb1d545d15dddcedb36cc8cc3d49d1d48cdc8dc340d8b416eb4158540ee3ca9ced52cfdd1cecaaca42380da980c28a539c63398a5c2863c86c1d4dced4ed0c85c1412e440581406e141184c0462310a231063c04a139149386813854139284⟩,
  ⟨190,6,[ew601,ew951,ew987,ew1017,ew1043],localHints 6 0x603c05806f557899932e634c192123e43c7c8ad126234317f2fd5f7ba7618c2d812eb5c4b3965ac7574ad5591d339c7207e8f9 0x8863068da5998da2d48865869035958d77558d759688374384324834a18834a2498431838847448db5968db7588845848441850472450071868442443470c23442823440c334728739275c91e59c91e75d91259639e4d13921913924d239e1863e03d09120c33927d239e10439e7de392104⟩,
  ⟨190,6,[ew951,ew987,ew1017,ew1040,ew1044],localHints 5 0x305587b0d616baccb98d3065e44988d0c6173f57b2f5de9bd1796e9d883035ccb89672ba56a74ce71c8 0x4a6f6e4296e42f0e72944a7a3e4a83d4a10dd711e5610d4b1248693496f349694486e1d04c1dba0cdb8ead06014050141645414c54064148ae249294492e448a82d0b02dbe0ddbf0bd0a0240a42412a44124440aa2c9020308a030821c90a4⟩,
  ⟨190,6,[ew437,ew951,ew987,ew1017,ew1040],localHints 6 0x305609c11802c3ccc99731a60c5689311a18bf97eafbdecbd77a6f45e5ba7620c3d81aeb5ccb3965ac7574ad5591d339c7207a0f0 0x9465d69187d69185d78c67c68c33039145d29142d08c35c334324834a18834a2493431838c47c49155d39157d18c45c43441853472453471863442448870c20442820040c388728739b7dd95e5dd95e7de95b5db3e13d995b18639e71a39b0da39b71b39e0c339b81b39e10439e81e39b104⟩,
  ⟨190,7,[ew951,ew987,ew1017,ew1040,ew1043],localHints 6 0x4cb98d3064848f90f1f22b44988d0c5fcbf57def65ebbd37a2f2dd3b1160ec1982b04606c09672cb58eae95aab23a6738e4104206408809001fc3ec7a8f1 0x620aea62c92a62caeb62092458d20d5e89275e81e258d90d50d81f561b1f56182050db0d58a9235e5ae35e592458aaca50a18a55d81b55d15950a80a4ca40f49134f1114104ca34a58bacb5e99245e9ae658b90b50bb0b55e81c55eb1a50b80b4cb34c0ce40c08e34d4cb40b48e28904b44900b28a48e44e⟩,
  ⟨194,5,[ew168,ew256,ew285,ew295,ew303,ew306],localHints 5 0x4778e11ae24c3e8770d2122cf59cb2d5f2ba572ad55a2b34ac74ce81ca29251ca1941 0x2d6ba8338842d386b7aad08560811047490d2950c000b06558eb7addca729e182cc3⟩,
  ⟨194,5,[ew256,ew259,ew285,ew295,ew303,ew306],localHints 5 0x2e94778e11ae24c4787d0d19a333664c8967ace598b2d642ba572ad55a2b33a6740a4943 0x2d6b9a94add2951ab7a9c843616b61e35855e671800c9da70ce41294c140428088e118428⟩,
  ⟨194,4,[ew177,ew256,ew295,ew303,ew309],decodeHints 0x159ab3573124a1c3b84850ca1abe4ac50ca4c3e868524a4ac1576524a0941286b3a24448892ae61b4269270996714359c50cc6149⟩,
  ⟨194,5,[ew177,ew256,ew276,ew295,ew303,ew306],localHints 5 0x24ac778e11ae2c4498910fa1dc34848ca967ace582af95dab9570acd2b18c29250ca0908 0xb5af4145e2128a245014319026087280c6b48c211306740e73a5eb8ce182609a872083⟩,
  ⟨194,6,[ew177,ew256,ew285,ew295,ew303,ew306],localHints 6 0x2e947a8ef1c235c4988b1121f43b8690919b331660cbd96b2a64ec9592322608b6167ace596b19622c157cae55aab34ac74ce81ce394524a394328242483906 0xdaa9ae8a6baaa368344a049aa926a2212a1044c444d3d14cb10d10ea285aaa97a283aa39734c3ab30e34d0abace207b44117205384106a869e8967aa31a818634d49341234d1931ac1031940c6104b1451b6c96ce3866c6668a1faaa6a8a20aaa7134d834d6134de34d05451d1047545001046db56138e6db2a1186⟩,
  ⟨194,5,[ew121,ew256,ew285,ew295,ew303,ew306],localHints 5 0x11de3846b89312223c3e868b3d672cc596b2160aba572ad5599d0318524a1941 0x529534633aa94b34a53394a6b318d38a0f119261004d11062aceb332ccb084ee3b902⟩,
  ⟨194,5,[ew186,ew256,ew285,ew295,ew303,ew306],localHints 5 0x8ef1c237c6b8931221dc2459eb3965abe574ae55c2b5568acd2b1ca29251ca1941 0x529640630085850ca53518c8b90220d67699ce86802b4a54f9da766a1a8705ea7a863⟩,
  ⟨194,5,[ew256,ew285,ew295,ew303,ew307],localHints 5 0x8ef1c235c588931221ac348610be12c24842b3d672cb590ae95cab5568acca4943 0x25ab79d6f6b12644cc0cb0193626d6620e921d28430842ce54b4a93996c5a1045b88a4252f72bdaa6314f7158c358309861681a738106640cc424110331704ae0c6192681606544c52c150⟩,
  ⟨194,5,[ew244,ew249,ew285,ew295,ew303,ew306],localHints 5 0x24b4708df1622b44989111e1f434664b3d672cc596b29642bb574ae55c2b43a0630a4941 0x5d30b94a984a5759ce8652976631a6bd314210edc9ca5338318042b4040008c4109de1⟩,
  ⟨194,5,[ew244,ew256,ew266,ew285,ew303,ew306],localHints 5 0x11ea3bc708df1ae2bc4988f0ee1232d59cb3165ac857cae95cab856aad159a5639c51ca1941 0xb5b07a6289294f99ce98631a773af4c50c63b5084e94faa8328842b204291042380400⟩,
  ⟨194,6,[ew244,ew256,ew285,ew295,ew303,ew306],localHints 6 0x525a1b1ea3bc708df1ae2c4578ad1262444766ccd199b3265aca99432764ac9167ace598b2d642ba572ae15aab4566524a190f21c4348610b 0x992295e8a592425e25079c7e471f79e42491f38d40935038e7c924b79d86476179e2e42e12472e51cb24986594b40f4673d14102c42cc92399e7a692431e7a824830e20c2490ce38c54c55041556098b28c44a30b2e645149549979e4d509a79e61561624959559824905515b4055155172cb5d55d52cb01519b306⟩
]
def nodesBlock17 : Array Node := #[
  ⟨194,5,[ew17,ew256,ew285,ew295,ew303],localHints 5 0x11de3846f8d71aa2c44989111e2343e8770ea1a2cf596b115f2b956aacd2b1d33a0630a4943 0x2c0a3a54b280e0a9cc8d19073d75a44a2c045929200009ed85db0738561c01c193820062520a02460c8810581a1cf9d6727bd357c801494a800664fca114ad2889e6b3a0439c37210d310⟩,
  ⟨194,6,[ew256,ew285,ew295,ew300,ew303,ew306],localHints 6 0x23bc708d71622bc498911162243e8770d212336668ccd9932d654ca193b25648b3d672cb58cb1160abe574ae55aab34ac74ce81ce394630a49472864448610b 0xdb2bb68aedb2c36835ea2861a09fa285da5db34d75a75d34d6da6c3a0396c8e5a210ec0c350348d41250b0cd0da0150e00cea27aac9eaa283ac3aa34c3ad30e34daadb5a65939c38e68e69c70e2075830d62043830c5b059a8926b2216814534d4d445334d15415a04f16015a0c315a15a6a914e14a58928e185585⟩,
  ⟨194,5,[ew120,ew256,ew285,ew295,ew303,ew306],localHints 5 0x2384588931221f43b86909167ace596b29622c157caed5d2b956a740e518c29251ca1941 0x1f7cbc349042b786d6ba1ce7e0a11047598c6c50c000c06620f37cdce76851144523⟩,
  ⟨194,5,[ew256,ew285,ew295,ew298,ew303,ew306],localHints 5 0x4778e11ae24c4887d0ee1a42466ccd567ace596b19622ba572ad55a2b34ac740e518c29251ca1941 0x35adaa79965ea0da810a8e10b601c632b4215c5c62b284411dea34a5431b9830003019883⟩,
  ⟨194,5,[ew121,ew186,ew256,ew285,ew303,ew306],decodeHints 0x235c6b8e0ad624448892ae559ab356b1dca0c3a842504a0abd56a504a09c828a50623c478931c1642c8596ad5662cc59cae4a49412870921d9432869595f14328651ce514357450594143⟩,
  ⟨194,5,[ew121,ew186,ew285,ew295,ew303,ew306],decodeHints 0x235c6b8e0ad4a0c3a842504a0abd42650624448892ae559ab356b1dce414128a504a4c3487c524a4ab5582ad567141292630e81498df12638449568ad15aacb2865055c2b8572b3d94149⟩,
  ⟨194,5,[ew121,ew256,ew266,ew285,ew303,ew306],localHints 5 0x23bc708d712623c3b87509210acc596b215f2bd574ae55aab34ac74ce71cc28e514a1941 0x2f7c26d8b29084e6b5b61ce7a61004e200312001840010c00ca8109da108d4128560⟩,
  ⟨194,6,[ew121,ew256,ew285,ew295,ew303,ew306],localHints 6 0x16523bc708d71622b44989111e22c3e868cd99a333664cb594325648c1167ace598b2d642c6582ae95cab556674ce818c29250ca091722c4548a113 0xca27a649e9a283243149229688a5924528a2549150c45449294c30d9239a88e692436836630b3692cd30c9a9a4d51356a4d5514344347a07864821a1f1e41c730c4123d030c1d21c30851d91d95141cd1ca54928d2075475e8a1d924628a1c92404c31b4926cc30049265919e50668d35655558d35a55565939e1c7⟩,
  ⟨194,5,[ew240,ew256,ew285,ew295,ew303,ew306],localHints 5 0x4778e11ae24c4887d0ee1a424662cc165aca57cae95cab5568958e99ce318524a1941 0x2d6ba0328042b30694add0c4608120453888e7408000a84a189f57550d434812052928942⟩,
  ⟨194,5,[ew186,ew249,ew285,ew295,ew303,ew306],localHints 5 0x11c237c588931221f43a86908567ace596b29632c4586aed5cab856884ce81c8318524a2941 0x1f7d3c149000c302d6ba5ce7e08008337d5ce7581804213114ea2129e280043289a2⟩,
  ⟨194,6,[ew186,ew256,ew285,ew295,ew303,ew306],localHints 6 0xb5f1ea3bc708df1ae2c4498911121dc2466ccd199b3265aca192b24644b3d672cb588af95d2b9570ad55a2b34ac738e514928e50ca091a2324588a906 0xea26a649a9a283a43869068a88629201a81865064ce49350b18e1909239688e592442842538c42931038e969a50289586196287406191a27aa492aa2846492b38d45435138e114502045686191691a903d158f45042a59662491da2866491ea2871451738e5d451c38e69a55f1860d659b4106d658041069a21f448⟩,
  ⟨194,5,[ew256,ew285,ew295,ew299,ew303,ew306],localHints 5 0x14564b4708b11262443e868cd199b3265ac1167acb594b1160abb574ae55aa563a0630a4943 0x196c32d2b44a566ad8b298a21000ad6c65ad97718cf329a60d2610a501384305043908c41⟩,
  ⟨194,4,[ew249,ew256,ew285,ew295,ew309],decodeHints 0xa1c3b84850d652ca5971c0e514328e50ca4c3e868524a0941286b38a49d031852635c6b8e0b2d5f1434ac50e134268630d960949⟩,
  ⟨194,5,[ew249,ew256,ew276,ew285,ew295,ew306],localHints 5 0x8f31de3846b8b11262443e8770d21232a59cb2d652c8582af95aa563a0728c614928e50ca091d 0x14e22ad6d9308627580e609c26b4949102113c872908e81318cd94240b57de92983964⟩,
  ⟨194,6,[ew249,ew256,ew285,ew295,ew303,ew306],localHints 6 0x28ac708b1126244458890fa1dc34848cd99ab3265eca993b25648c89822d959eb3965aca590b115daba572ad4e99d039c728c614928e50ca091e2384688990e 0x15b1562aa9ab2c56a546a869ec967aa31ac18654649a4d25551ad18faa9aeca6baaa3ec3eb5543da50f555ac4acf2ca5c61972c73c6188b08a2a9a8b2422a20878879555e79108614858520618059620f20d5cc34f2485c86ecb21aaa72cb22aaa79e3a254e8124811860d24a018674f3d95d764f3df5d779e422208⟩,
  ⟨194,5,[ew256,ew285,ew294,ew295,ew303,ew306],localHints 5 0x47d8ef1c237c6b8b112622c34666cc9912cf59cb3165ac8574ae55c2b5568acca4943 0x294b1176c5908492527d9c46900035a66108975296634e66ad61018c893ae2708627294cc⟩
]
def nodesBlock18 : Array Node := #[
  ⟨194,5,[ew139,ew256,ew285,ew295,ew303,ew306],localHints 5 0x8f51de3846b89312223c3e868b3d672cc596b2160aba572ad5599d0318524a1941 0x294a9a319d54a59a5299ca53598c69c50788c9308001344418ab3acccb32c213b8ee40ae2⟩,
  ⟨194,6,[ew256,ew285,ew295,ew303,ew306,ew308],localHints 6 0x24847a8ef1c235c588931162243b8690919b335668ccd98b30658cad9532764ac91912d859eb3965ac457cae55aab34ac738e514928e50c90920 0x175a399d8cd44d25c2497493553499a59d39679a625224e04e09a0826c23803824828668214de0a60823423092cc34708908f50f29828a64a3d03ca48a9269a44e42a62a42482a720a2499279ca1853c208f18328209758489d1179a68978975df88926834da0926234da020a238e8820a838e88a2a93cfa4a2a23cf⟩,
  ⟨194,5,[ew256,ew285,ew295,ew296,ew303,ew306],localHints 5 0x47a8ef1c224c4887d0ee1a33465ac11672c157cae95cab5566958e81ca318524a3943 0x115ba2b0ad91745c12a800b301a0a52a939d177252f2002014e2243102508580081811462⟩,
  ⟨194,5,[ew256,ew285,ew293,ew295,ew303,ew306],localHints 5 0x8ef1c235c498911161f42459eb3965abe574ae55c2b5568acd2b1ca29251ca1941 0x2b5b20368042c28696a59a86a1c19ce8a319172044153dea8c6d439d0d0002b5c8634a54f⟩,
  ⟨194,6,[ew7,ew256,ew285,ew295,ew303,ew306],localHints 6 0x4908f51de3845889312223c458890f99b335668ccd98b30658cad9532764ac91822d959eb3965ac457cae55aab34ac738e514928e50c92123 0x94899a38e64e62632428c27d385f8e30920823423092cc34708908a8e29138a48e32922a42482a620a24992698a1853c208f18328209659e8178178e380926734d9c926034d9c20a038e8020a738e80a2a83cfa0a2a03cf5d795d8e340925d34d54925c34d04209b38e00209a38e50a2993cf44a2983cf5d711d804⟩,
  ⟨194,5,[ew256,ew285,ew287,ew295,ew303,ew306],localHints 5 0x28ac778e11ae2bc4987709196b2c656c8967ace596af95cab5566958e99ca318524a3943 0x2d6ba0139000a30290a3d0e4640c04697a24e746080081a94c4b4b950b414050544249463⟩,
  ⟨194,4,[ew256,ew266,ew295,ew303,ew309],decodeHints 0x159ab3573124a1c3b84850ca1abe4ac50e24448892ae61b426927098e51432930fa1a149292b055d949282504a1aba292740c6149⟩,
  ⟨194,5,[ew256,ew266,ew276,ew295,ew303,ew306],decodeHints 0x8d71ae384492870ee12143286af92b14357312493c49566acd5c94365a50e244488931c22c47792b1dce514359eae5992b92930fa1a149292b055d949282504a1aba292ae15c949292740c6149⟩,
  ⟨194,6,[ew256,ew266,ew285,ew295,ew303,ew306],localHints 6 0xa191de3846b8931162243e8770d212336668ccd9932d650c9d92b24644c116c2cf596b115f2ba572ad55a2b34ac74ce714928e50ca092824c45c87906 0xea68aa7a2aa693a73869c69698e59e11a91864c648e4524cb18e18f9e7569a569e73e93d638c3ea30f38e12aa8f70f70619c7076279dea696679dfa697534d738e5d34dd38e71c26018671c5203cf2292269e49a98889c820e3504cd40e3884c840614808520619005020f20a58a28f288ac820020a68a2832886c8⟩,
  ⟨194,4,[ew134,ew256,ew285,ew295,ew309],decodeHints 0xa1c3b84850d652ca5971c0e514328e50ca4c3e868524a0941286ae8a49d031852635c6b8e0b2d2b14384d09a18c365745255d149⟩,
  ⟨194,5,[ew256,ew285,ew295,ew303,ew309],localHints 6 0x18670c617c2d24e3bc708d716224c4887d0ee1a43184d0919ab3059cb1160abe576ae92b1d33a0738e518c29251ca194125449c8e908 0x5607d875f62081575d15d15381a4dd5858051431526104a634560551d72281c89d7548207985e285789861e86194a26214588a1821451e01ce75b3a06477471d81ce9113983c70473851074c41c514e4ce1c01cc88b323207887⟩,
  ⟨194,5,[ew134,ew256,ew276,ew285,ew295,ew306],localHints 5 0x23cc778e11ae2c4498910fa1dc34848cc965aca590ae95aa563a0728c614928e50ca092a 0x145e29ce97308626d00d589a26309281021128872908d512d6bd102c57384a5cd51144⟩,
  ⟨194,6,[ew256,ew276,ew285,ew295,ew303,ew306],localHints 6 0x14da93d26a2744a3cc778e11ae2c4498911162243e8770d21233666acc997b2d654c9d92b24644b39622c157caed5d2b956a958e99d039c728c614928e50ca092c2564a08f109 0x32aeab28aacaebca8a06a0696b8e5a211ab18610656c4d5c4e1ac1b2a27a6b9e9a28cabae976976cb1d76dc0b2a9186a4b1c218661d61fa2865d0e0a285dd3e0b0f79659d18671659e1865dd420a5022b226a249ab888a0822c211bd446c48804844614858520619159120020da4c36e248a4821d21169145b448748⟩,
  ⟨194,5,[ew246,ew256,ew285,ew295,ew303,ew306],localHints 5 0x174a3846f8b11262443b848cc99632b608b3d672cb594b115f2ba572ae15aab4394524a3943 0x196cb01498009602b5b1d6b65c6008316cd8844300d020c63ba3685a4c2940a0374779c42⟩,
  ⟨194,6,[ew134,ew256,ew285,ew295,ew303,ew306],localHints 6 0x5ec8e11622b4498911162243e8770d21233666acc997b2d654c9592322608b6567acb594b1160abe576ae95cab53a6740e71ca318524a39432824b896113 0x14ad45a8a18aeb528504a0496b8e5a2112b11e7907945047843689eaae7aa8a0dacda944cd61335452a06a34921510454914d1041ab1a6a249ab886a061ac18e5113983c65063840c6a4318410ea4e18d18b54a2cd1c654666badfa286abae0a2879e32050c79e4a010470d3575555cd35d55508e39b1866ce380186⟩,
  ⟨194,5,[ew255,ew256,ew285,ew295,ew303,ew306],localHints 5 0xba51f23bc7089312223c44848ccd822cf59cb3165ac8574ae55c2b5568acca4943 0x93a92317bd0849252998422554a598f3b4c63224eb81ca53329374ea4a900082ee669821⟩
]
def nodesBlock19 : Array Node := #[
  ⟨194,5,[ew194,ew256,ew285,ew295,ew303,ew306],localHints 5 0x4778e11be35c568931221dc2459eb3965abe574ae55c2b5568acd2b1ca29251ca1941 0x2b5ba0318042c286529a8c646081106d3bcce7434000ad2953e779dda86a1c1a05ea7a863⟩,
  ⟨194,6,[ew256,ew285,ew295,ew303,ew306,ew310],localHints 6 0x9451de384588ad126244458890fa1a42466ccd59a333664cb592b24608b6567acb574ae55aab456674ce818c29250c98930 0x155217977894c931630c5cc24e24940989e7a246225e2555026d709579e6d56d55586cc3232498cc31b24928f28d54d35534a48a29e76045d81e78a40a8091ca8872892608a229f28d6cd35f34a6ca2c12c35430d50cb00b0d00dc79a7116437830c920b3082c92433032db2c37c30db0cb7cb0ca0c634518a103343⟩,
  ⟨194,5,[ew256,ew257,ew285,ew295,ew303,ew306],localHints 5 0x28ac778e11ae2c4568930fa1dc24668c89672c157cae95cab5566958e81ca318524a3943 0x2d6ba0118000b30137aa4e746080082ef9cd0e4640d051354d452b890c408020504518942⟩,
  ⟨194,5,[ew254,ew256,ew285,ew295,ew303,ew306],localHints 5 0x11de3846b8931222243b868b3d672cc596b2160aba572ad5599d0318524a1941 0x294a9a109d54a59a5299ca53598c69c53788c9308001344418ab3acccb32e2d084ee3b902⟩,
  ⟨194,6,[ew16,ew256,ew285,ew295,ew303,ew306],localHints 6 0x128a3bc708df1ae2c4568931162243b66ccd59a333664cb592b24644b6167acb574ae55aab456674ce818c29250c9a133 0x981e8517a182025025451865565582064c32224988c31924929029d82075174a80a7491ca84728925d86129c28d64d35c34a64a0e00da45f6a08034030c920b3082c92433032d92c37030d90cb70b0ca0c634518a1033435556d781b4cc3172493cc31624955509764238d35428a48d35428a0430d42cb0030d42cb⟩,
  ⟨194,7,[ew256,ew285,ew295,ew303,ew306],localHints 6 0x23bc708d716224c4888b1121f43b8690919932d654c9d92322608b656c2cf59cb2d622be574ae55aab4566958e99d039c728c614928e50ca09352644bc9692924a4888f91b2304488810a 0x959d338b5c73935d34959c5994ec4e32ed2c2eec6a94ed0e28e78e91d65ca5d796a4e64e95ac70872d308f2c7195ad1a8f265791ad5791a659272d75a1a4d2a2038e8e04cf21a38e950d101efc6d1afd2b950c509d06589db79891b65915079011b38d0d07cd09038e05b7db0106908d5814995691990810⟩,
  ⟨195,5,[ew843,ew959,ew1049,ew1055,ew1059],localHints 5 0x2eddd1a053ba76ce49c72f25acac94d0820f40c7faff1fcbef7dcfa5f03ce790f15de338 0xd835e10be2468185415610ad2828084d160c6c3542308707c68f8c203a0c6629d25398c34a4e208ea118847a9d749da10b528b842c942cc85a536319755b8427558b10b2022c63⟩,
  ⟨195,4,[ew88,ew959,ew1040,ew1049,ew1055],localHints 4 0x9ef3866dcd59892fe574ad95929a0f3f97defa5e43c5 0x2503342dde06f266c066a8624270e0779b71676⟩,
  ⟨195,5,[ew959,ew1040,ew1049,ew1053,ew1055,ew1059],localHints 5 0x13b6724d79892f2574ac84107a05bfd7f2fbdf73e97b0f59e73c878ef159b938 0x2212440100a16858a151090e158538460a52d0c7bd8610c50a40885a1692088d21ca4⟩,
  ⟨195,5,[ew572,ew959,ew1040,ew1049,ew1055,ew1059],localHints 5 0x9db39270cd79892f2574ac83f072063fd7f8fe5f7bee7d2f61e73c878aef19cb05 0x1e123d616838eb3ce118252a3b1ed6429021d4750897218a485a163a8ea18c2c03104⟩,
  ⟨195,4,[ew623,ew959,ew1040,ew1055,ew1059],localHints 4 0xa053866dcd5959035fcbef7dcfa5eb3cf78ef19e2bbc 0x6bf6ddeb88960cb00a6004201eb1196113517010⟩,
  ⟨195,5,[ew959,ew1040,ew1049,ew1055,ew1059,ew1060],localHints 5 0x2814ee9db3926ccd09892fa5acae958ff5fe3f97defa5eb3c878ef158a13b 0x4968319065d4c0108225cc423244aa514f5b1673a0c510c4422db0320c81444d6a9ca⟩,
  ⟨195,5,[ew69,ew959,ew1040,ew1049,ew1055,ew1059],localHints 5 0x27fced9c938e70cd997d2f25acac94cff5fe3f97defa5eb3c878ef159db05 0x1aae30a33108c914a5351ce83144312db3320c81404d6a9ea630c8320541502a02884⟩,
  ⟨195,5,[ew959,ew1040,ew1049,ew1055,ew1059,ew1061],localHints 5 0xa053b6724e39af3425642083cff5fcbef7dcfa5f03d879cf21e2b37 0x35a65acc68ccc10c640599665318a8422a421265318a3884713dc2294c93884711062⟩,
  ⟨195,6,[ew959,ew1040,ew1049,ew1055,ew1059],localHints 6 0x140a774ed9c931a624bc96b2ba564a6841079febfc7f2fbdf73e97c0f65ec3d77acf39e43c778aef19db3a672ce19bb1b628c149f13d2784e89c937 0x25821822a86122a22425885824f9cf1e88611689e724f84f20f78f20861820879c20f60f35d9a53698611a99a225d8613296da31d61a31d6db3296182dd5132df3cf19f5101dd3cf2518601239e00e38612519d12116172196d72196182116db1d93ce091a0e0513cf1d9a19191011196755296292291751⟩,
  ⟨196,6,[ew70,ew83,ew87,ew90,ew91],localHints 6 0x7fafd5f9be97caf85e43c577eef5dc343684d05a033f67ccf59bb24646c798ab0659eb3965ac457cae95cab5568acd2b1d33a0738e518c29251ca1941 0x60c9e66685e68289e780c80c7c17c17e49e26645566019c178144179030f79044978130160daa966b9e976baaa74d9cd71c30a70da0a5cd30c5d7a286cd1856d304155318254d0416839c36a5aa36659e1603a835c330b5ce44b5ce30c5c344354e04054348054304154e48e5033435084c75083445034c3⟩
]
def nodesBlock20 : Array Node := #[
  ⟨198,6,[ew850,ew887,ew892,ew894,ew896,ew898],localHints 6 0xbb367aa7544a052c6564a69091c224c44875091fcbf57e8fc1f4be67caf15de3536a2d41a634b694d21a233c670c9d8f3165f8be578ace59ab2d642c5588b08c6141 0x1ba68aa5a2aa696e5957965469a54965429a536db3eaa966db3aaa86986ae596b9a61a51866de86a7a16db1aa192b9d1981809409268e4962026000b0069b65a24d01b0005400d20c354300c0001800e114318602100a9659e69a79652e69a781fb5b6ed81c9db6d2bc19d80521869d29d24829c81cb000288127000⟩,
  ⟨198,5,[ew850,ew887,ew892,ew893,ew896,ew898],localHints 5 0x4df9632123bc708a512623be5794f01de35064ec7966acb588630a2941 0x28e7ba0e8398861e0e8399364484035c0024c000c6000c60141c212d4214a421464228020⟩,
  ⟨198,6,[ew704,ew850,ew887,ew892,ew896,ew898],localHints 6 0xbf17da724df9792c6424778e114a24c47888fd5f4be57c0f39e53c5780ef1a9b526a2d3da5b44678ce193b1e638c597e2f95deb3966acb588b095ea56318514a2141 0x20b6caa596ab668259484c8a2596852b22520881f86a7e182022a2009408d4923965013000bc072069c2d00200002001e11472040210145145659435430e20de81d7a26c38030c80cd861308183843b8a2430000ca0ae0005559d996546aa988204aaa998203e8a17208068a132083a38d30002e38d6000555a590c3⟩,
  ⟨198,6,[ew850,ew887,ew892,ew897,ew898],localHints 5 0x5b3af9586a4cbd96329a424778e11aa24c3f7eafd1f4be57c0d39a6b2963cc5978aef596b08c6141 0x5323655e7655e315326c28e72dd232dd273d0e235518b50eeb50d83552f431e27de273de23131e675292051d80d1c67319a8e7063e1da720621dd673dd630c8661555ee50581505e15558cd0461cd5ad2d462d05a135718304e130701354e7⟩,
  ⟨198,6,[ew380,ew850,ew887,ew892,ew896,ew898],localHints 6 0xc0b2fa58c848ff1f63bc718e11aa24c447eafa5f2be079cf29e2bc0778d4da9351698d119e33864ec798b2fc5f2bc5672cd596b11612bd4ac630a2941 0x1d45da638e94a77637545225238c75071dd71ea5c79d747a470110208e38129808c002b01975764a3807400070067841870c07800910a88e3a129028c209f09b75a6df6027420870a879ea07142782a092020000890680004948568e13e9a5575d429a5675d4949561c73608140004e081400032aa940822eaa94082⟩,
  ⟨198,7,[ew850,ew887,ew892,ew896,ew898],localHints 6 0x258cac94d2123bc708d51262243f875091fabe97caf81e73ca78af01de34d698d119c32763cc718b2fc5deb59672cd596b11612bd4ac630a514828c514a1141 0x55fb2b5ad9ab5adb2c51f9a614ba275a99a75a9a2848b98b50b7de560b5e5607df50bb4b3c09805a5a235a59a2440a0060060061b7d955b1135007c04802c044a8085ca2c75c08000c69865aaa285aa9a4406a0650684655d7dc55d85a5067c64862c642a82006a2c948680646a34c40600038634246a000⟩,
  ⟨200,5,[ew355,ew853,ew864,ew869,ew873,ew876],localHints 5 0x2774e99c93363bc708d510a1d424808f2ddd3b85b6af55cab5564958e7141 0x224e43df09ad09401ac00287000c2016132a90a40cb1080209c2705214821020082a5⟩,
  ⟨200,5,[ew641,ew853,ew864,ew869,ew873,ew876],localHints 5 0x4ee9d339271ccd90f1de3844287509203bf1794ee5dc3685b6b115cab5564720a3941 0x26904927121188201ee002e700086056368ad2a48c98100208da366a5a9910c0300a5⟩,
  ⟨200,5,[ew843,ew853,ew864,ew869,ew873,ew876],localHints 5 0x4f49db39266c778e11aa2143a848ff5fcbcb774ee5dc2db57aae55aab24ac720a3941 0x26b14ca532952b2820f00308000e301a763192a210b410020b4ed3625a5696e0b81c6⟩,
  ⟨200,5,[ew853,ew864,ew869,ew873,ew874,ew876],localHints 5 0x13a6724e38ef1c23545f875091febf77e2f2ddcbb86d0d8d5eab956a958e7141 0x565592a50521118c87318e6359c607b80008400b18002881495644229a91b07308020⟩,
  ⟨200,4,[ew646,ew853,ew864,ew869,ew876],decodeHints 0x8d51aa382b52830ea12141282af52b1415731c279ab9564ac95ac77390504a3941771336213b87e2ad5b42b59e85056d941770f29dcbb8⟩,
  ⟨200,5,[ew851,ew853,ew864,ew869,ew873,ew876],decodeHints 0xee266c427711aa3547056aad5f8b6856a5061d42428250674adb2825055ea56282ae6384f3794ee1dcbb8564ac95ac77390504a39419c91c0a83b8694ee247ab591ead6311418c4506772b9⟩,
  ⟨200,4,[ew853,ew864,ew868,ew873,ew876],decodeHints 0x771336213b88d51aa18ab556afc5b42b52830ea121412833a56d941282ad5fe1419c738e724f3794ee1dcbb8564ac95ac77390504a3941⟩,
  ⟨200,5,[ew853,ew864,ew869,ew873,ew876,ew877],localHints 5 0x4f39dd3a6724d190f1de3845f8b70c6183f1796ee1b43645b6af55cab54ac738a9141 0x462a5ad4aa4148210249b88462480108007b400b1c0030c052d6f85a96a2489210040⟩,
  ⟨200,5,[ew49,ew853,ew864,ew869,ew873,ew876],localHints 5 0x2774e99c933644c778e11aa2143a848fc5e5bb86d0b6d5eab956a958e7141 0x224d439cf18d471818b00286000a2046af4a1281c070080209bd284a0701c02008084⟩,
  ⟨200,5,[ew647,ew853,ew864,ew869,ew873,ew876],localHints 5 0x13ba74ce49a322643c778e117e2dc448630c1f8bca772ee1b42db57aae55aab24ac720a3941 0x2af2516af295a92822e00328000e305b066296a210b4100209ceeabaa85a160080346⟩
]
def nodesBlock21 : Array Node := #[
  ⟨200,5,[ew364,ew853,ew864,ew869,ew873,ew876],localHints 5 0x27a4ee9c93363bc708d510a0f40c80efc5e53b9770da1622bd572ad559141 0x1e4e3bdf0109461161329ea7290a21c26349d0708451195839c2703aceb68800a0e83⟩,
  ⟨200,5,[ew518,ew853,ew864,ew869,ew873,ew876],localHints 5 0x4f49dd3a6724cd8e110a1d42484107a0ec04794ee9dcbb85b6b115eab956a720a3941 0x229244eb37310a40230002c7015c024ea45a12869097100209d675c230818cc023c8f⟩,
  ⟨200,5,[ew853,ew860,ew864,ew869,ew873,ew876],localHints 5 0x9e93b6724778e11aa1d424841079fa3f17b8ee1b42db57aae55aab24ac720a3941 0x56759ca532958928230002e801c60aceb3529c5716c034ea633566210b41002033de6⟩,
  ⟨200,5,[ew853,ew864,ew869,ew873,ew875,ew876],localHints 5 0x9e93b6724e199b1de3846a88507e0e40c7faff1fcbca774ee5dc2db572ad559141 0x56358966f2dcb0844424a44229c548d620016c4689421c6a31ad63414c5084521b983⟩,
  ⟨200,4,[ew853,ew864,ew871,ew873,ew876],decodeHints 0x7711c23a3b88d51aa382b556afc5b42b5283102121412833516d941282af52b1415731c279ab9794ee1dcbb8564ac95ac77390504a3941⟩,
  ⟨200,5,[ew853,ew862,ew864,ew869,ew873,ew876],localHints 5 0x13d279cee9c93463bc748e11aa224247e2f29dcbb86d0d956dabd572ad559256390568a3941 0x327464a53319eb302700692002080bceccb314611a203cf27731ac294d5180203e307⟩,
  ⟨200,4,[ew255,ew853,ew864,ew869,ew876],decodeHints 0x56b3f25bab59bb3761242482cad5e62b55733f6782b9564ac95ac7757306a032b97711c266bb8770ad6022b5282505dc4e9770ee5e53b8⟩,
  ⟨200,5,[ew853,ew864,ew869,ew873,ew876,ew878],localHints 5 0x274ce49c73363bc7088910a1242083cfc5e53b9770da1aaab956aac8ae141 0x420139ca7938e35ac63a446351860051ed3d4ef58d632318424e8449d071087123184⟩,
  ⟨200,5,[ew50,ew853,ew864,ew869,ew873,ew876],localHints 5 0x4f39d339268c778e91c2354448750820f3f1794ee5dc368572ad559141 0x15cf2b5ae1090412d8e2ccac489221ba83394c5084501a943938b12c5224880050d43⟩,
  ⟨200,5,[ew519,ew853,ew864,ew869,ew873,ew876],localHints 5 0xa073d2724e399b1de384448850e9f8bca772ee1b42db57aae55aab24ac720a3941 0x2a6f516b2295a92baa00590001c60352a66296a210b2100208c6cab2a4591600b9ae6⟩,
  ⟨200,4,[ew853,ew869,ew870,ew873,ew876],decodeHints 0x771336213b82830ea121412833a56d94156b39218ab556afc5b42b557a5052b14157338e722b9794ee1dcbb8390504a3941564ac95acee⟩,
  ⟨200,5,[ew853,ew864,ew867,ew869,ew873,ew876],decodeHints 0xee266c42770ad67243156afc5b42b58e11c27a3b89e8ee23bab52830ea121412833a56d941282af52b141282d94b014157338e722b9794ee1dcbb8564ac95acee57340e81ab9390504a3941⟩,
  ⟨200,4,[ew852,ew864,ew869,ew873,ew876],decodeHints 0x771336213b88d51aa38431808ee1dd3b82830ea121412833a56d941282af52b1415731c279ab9572ee1ee3b8564ac95cc7757250606141⟩,
  ⟨200,5,[ew853,ew864,ew869,ew873,ew876,ew879],localHints 5 0x279ce99c92363bc748e111218c07794ee5dc3645b6b115cab5390588a3941 0x4de9631297c12423e2d62589018c003dc0050e0018c0414a22bea55a549914b118020⟩,
  ⟨200,5,[ew51,ew853,ew864,ew869,ew873,ew876],localHints 5 0x13ba74ce49c733646c778e11aa2143a84901de53b9770b6d622b956a720a3941 0x1e4d3ba1451d4703160054c0014a024e8449d0789090100207bd4751c63280a025896⟩,
  ⟨200,5,[ew370,ew853,ew864,ew869,ew873,ew876],localHints 5 0x9e73ba74ce49a31de3a4708d5111f8bca772ee1b42db57aae55aab24ac720a3941 0x2a1153e052b525041c00550001c60342e66296a210b610020a426a9aa45701c0b1ac6⟩
]
def nodesBlock22 : Array Node := #[
  ⟨200,5,[ew853,ew864,ew869,ew872,ew873,ew876],localHints 5 0x5029dd3b6724d18ef1c235442875091f8bca772ee1b42db57aae55aab24ac720a3941 0x2a50aca8a8c6452b5252e30503dc00590005ac001c6034ae66296a35ee6210b310020⟩,
  ⟨200,5,[ew853,ew864,ew869,ew873,ew876,ew880],localHints 5 0x13fe74ce49c738668cbc9491de38444884ff5fcbb857aae55aab24ac720a3941 0x35a84522b2a5252da052a5250318004a80055e001c603294634e8632946210ae10020⟩,
  ⟨200,4,[ew853,ew863,ew869,ew873,ew876],decodeHints 0x99b3363a4708d51aa382b556afc5b42b52830ea121412833a56d941282af52b1415731c279ab9572fd1ee2b9564ac95ac77390504a3941⟩,
  ⟨200,5,[ew52,ew853,ew864,ew869,ew873,ew876],localHints 5 0x9dd3a6724d199b2923bc708d50ea123fd7f2ee1aaabd572ad5592563905a0a3941 0x4e907be0632d66039a005a40020803c2e73b187294d118020ac14a599661012061d87⟩,
  ⟨200,4,[ew854,ew864,ew869,ew873,ew876],decodeHints 0x77133621bb856b1b6132b556afc5b42b52830f61294128339d6d941282af52b1415731c2722b9794ee1dcbb8564ac95acee390504a3941⟩,
  ⟨200,5,[ew253,ew853,ew864,ew869,ew873,ew876],localHints 5 0x13fe76ce49c738668ccd9791de384447e2f29dcbb86d0d296dabd572ad5592563905a8a3941 0x530c36a6633d6605b0006520020803df07731ac294d2180208c6ac91a468020051c47⟩,
  ⟨200,6,[ew853,ew864,ew869,ew873,ew876],decodeHints 0x2d6ee2723b82d3346384cd2cf346724422ccee2383b82caad63846a2c91de7246a2c71de384702c2ad6722b56b2ad603ab56b2fe5dc3f16b2fe603b686b2ad5dc2b52be506721412bd1123843a2bb112724242b6506381416aa505dc1416ab3b67a4e92b33b5dc2db2b05067a1412ae5060f1412acb115aabd6cab120f2566ca5055a9412aaae6722b92a93ba384702a73ba724e42a2ae6382b9694ae5e5bca694ff5dc3b829eff5e5bb929cae5dc3b829b3b95aab2298ae63bab26c8ae55aab56c93ba3bc776c4ae4e71c86c5080a09416c5080e71476c4ae4a0941⟩,
  ⟨201,5,[ew924,ew987,ew992,ew996,ew998,ew999],localHints 5 0x258cac94f1ea3bc6b8b512612c187dcfa5f2be47a0c8569acc596b1ce99ca 0x1ce4d6a99ce891c543842231b1232000403da001cc0108600864ba4a8b4213228d6301004⟩,
  ⟨201,5,[ew384,ew924,ew987,ew996,ew998,ew1001],localHints 5 0x12c63bc768e11be25449845061f73e97caf91e836667cc8569acc596b1ce99ca 0x80dc358d73b2c421801178009300a368e529b54a5d0040110360cf3aceabb2c0401021⟩,
  ⟨201,6,[ew384,ew924,ew987,ew992,ew996,ew998],localHints 6 0x597b21596a6d149632b253c7a8e11be2a44988d07a0c3ee7d2f95f23d67a0de5bbb766e4d99b135a67cce590b1d602bf9792d65a6b3165ac73a6728b716d 0x1a9a59e09679a66a08058c53208018e31601456857a775e69a16714281f8637e18200a3082b0261a5d824d09a0821441ab10614508c09c8e29208248e372082469970a65c69a92a91040771071014570208818628209c1863e69928200269908204679d569a3a79d469aa506d61452c2093186202090186a100d6703⟩,
  ⟨201,6,[ew227,ew924,ew987,ew992,ew998],localHints 6 0x16fad0d9db352c6584a794d1de3846b8a9126233e97caf91f0be07a6f41e7b746c4d7990afe5eebc96b2cc596b1ce99ca 0x88365881a5981da6598835838805957d76551d75968806408000c27c45021840c380050088f65b21d59b21d65988f58f80f5102120d021251280f0c37d200d20f10d20f0007d210429365329e59629e65c29359c29e69a2930c329369129e0d129300028c10928500085310e2cb2c18533c1⟩,
  ⟨201,5,[ew924,ew987,ew992,ew993,ew996,ew998],localHints 5 0x9bf2d658c7a8e11ae2e4548a5126233ee7d2f95f23e17a0c8568acc596964e99ca 0x2ee7ba6e9b955556529b908554636b5c001cc080010014408ba6e4a554085965b17601004⟩,
  ⟨201,5,[ew59,ew924,ew987,ew992,ew996,ew1001],localHints 5 0x9f137e58caf8ef1da3846f8b9126233e57a0d6990b1d598b2ce99ca 0x9290a1091143d2950007280031816a62993431cc6400300cca6a9114348d6bc0300c21⟩,
  ⟨201,6,[ew59,ew924,ew987,ew992,ew996,ew998],localHints 6 0x5c1b7562e724df96b2c65847a8ef1c22e4548a5126233e97caf85eb3d06f2de1bab666c4cf99cb2163ac057f2f75acb3165ac73a6728b9171 0x1796489a6a295b5da6853857da69f05f15a1455d66225985d716214269972765c69a08e082a0255751520c09708214419810614509809041d81081069a8175e32618d75e09a08d86201458186231458020871862420a018639079369a3d75d38a23575d28a22d86101450186101452820911861c20901863900d3803⟩,
  ⟨201,5,[ew924,ew987,ew994,ew996,ew998,ew1001],localHints 5 0x4b59631de3b4708df19225449833061f73e97caf75e9bcb6eacf96a2cc596964e99ca 0x80dc358d74bac6c19e96a19775d864188919108f5100008da10ce810a501a843828424⟩,
  ⟨201,5,[ew78,ew924,ew987,ew992,ew996,ew998],localHints 5 0x9632b255ca78f51de35c5489311a0cc187dcfa5f2bdd7a6f2d6a2cc596964e99ca 0x294b263190c6c48dce8108d4106418835b042730423584a1091ef4dd371a872000900cc33⟩
]
def nodesBlock23 : Array Node := #[
  ⟨201,6,[ew924,ew987,ew992,ew994,ew996,ew998],localHints 6 0x17b6d8566a914fe5acb195929e50c9d8f51c224c1f83d0660c3ee7d2f95eebd97a6f2dbcb776ecdd5b9b7267cce58eb015fcbc96b2d55a8b3165a593a6728ba974 0x1a9e6a219a89e76a18508610679d28613e79d369a3a8a1469a468a058853618408a21611456857e875f69a168150b5b1551468619629258611a2186b0681a7a031919a190b821950901451901904040e20e38618e28838430da0d829761a583ac3a4ba434030d00e92690cd0dc14572a7031437081c31830c80dc186⟩,
  ⟨201,6,[ew924,ew987,ew992,ew997,ew998],localHints 5 0x57bac552a58ca794b1ea3bc708d7125f73e97caf91f0bdd6e8dcd90b015eebc973ade5acb2ce99ca 0x5be585e6985e6525be8fe0a93dd6533d694e0a425d5ed58b2d589e25d735e265245e9445e52e26895ad405a5e0da4424320543042da609e06813da52d5a94e06415d9ee58561585e15d876d860134442d4610d84414452440581405214458c⟩,
  ⟨201,5,[ew924,ew987,ew992,ew996,ew1000,ew1001],localHints 5 0x4f19bf2c63bc708df19632454893096113ee7caf4de5b7263ab2ce99ca 0x5c1649aceb3c24710a1180cf23c56d5a80069e874a5ac0ad0178428098a10a1017042d⟩,
  ⟨201,5,[ew422,ew924,ew987,ew992,ew996,ew998],localHints 5 0x9bf2c64ec708d71522944984b065f73e97d0f95f0bdd7a6f2d6a2cc596b1ce99ca 0x2f08c273a412955a1583c8e4104223030a04273042b604a109214852cab2863002440b42d⟩,
  ⟨201,6,[ew924,ew987,ew992,ew996,ew998,ew1000],localHints 6 0xb195b6b44ec9c937e58ca59431ea3bc708c11522944984afb9f4be57c2f65e9bcb6f2de1bab7367cce58eb015fcbdd6b2cb3a6728bc978 0xd2dc60f61429484e8613e150c5148e28586218d951861505510d1043445495442c475861d01d1181045135614d551412110d2c268f08d61868d68d3576a76a451490881a51468411f5557c411a5555875833430cd0d61560cb0de6187a57836030d40d21914944039830d50d610459554310359b5836830db0d6696⟩,
  ⟨201,5,[ew923,ew924,ew987,ew992,ew996,ew998],localHints 5 0x137e3bc708a5126234187dcfa5f2bd37a0f2db135e642b55662cb58e74ce51c8 0x2d29c892a1090692319042b3846320452a084c50844a880009692a49a86a5c4a90c1305e2⟩,
  ⟨201,5,[ew487,ew924,ew987,ew992,ew996,ew998],localHints 5 0x26fc778e114a24c46830fb9f4be57a6f41e5b746e6c85662cb58e74ce51c8 0x2b1944919908f612108842a30463204519884b48844708000ba719c58861da4a10a1709c2⟩,
  ⟨201,6,[ew924,ew987,ew992,ew996,ew998,ew1001],localHints 6 0x1626c4581aff2c64ec7a8ef1c237c648a9125f73e57b2f59e9bd0796de5bc3756cccf99cb2d642c7580afe5eeb31659d3394720be17b2f05d0b916e 0xe49e89678b45171571c59ca5041c49c9a28a6aa67227124898d62528a28ce8d24928dc72a9a6a9c7239a31c51ca34a2942873471d21df8a57c38078871e81da71868b3c77071ce1ca8ca2822878c720c21d4dd74c74810822222406192288848821c21b2d96dc5c89c822321d01d7637483887471882862071dd28a⟩,
  ⟨201,7,[ew924,ew987,ew992,ew996,ew998],localHints 6 0x258cac94f1ea3bc708d715224c467dcfa5f2be17b2f59e9bd0796dcdb133e672cb590b1d602bf96b2cc596b1ce99ca3905f4bd1772ec5ccb816f 0x51da274a98674e9a2851d86150b9234258631a592450b84b48b75c4dea5c4de75d48ba4b5088603e292016286150890858858859a7584da1114887484082ca3cc78a0cc2cb4087885099090a68613a69245098494897494db05955b75754954940978901f2cb39f79e4092c93df2073493073892083df30c⟩,
  ⟨202,4,[ew937,ew1003,ew1017,ew1021,ew1022],decodeHints 0x94f29e563f55952721b2ca7defbdfaaca2870ee12143286ef58f14358eb1d651432930fa1a149292efddc149292ad9fc149282504a1ace⟩,
  ⟨202,5,[ew931,ew937,ew974,ew1017,ew1021,ew1022],decodeHints 0x129e53cac7eab2a4e436594fbdf7bf559450e1dc2428650ddeb1e286b1d63aca2865261f434292525dfbb8292525653f8282504a1ace6f92b1bdcac6f4fd5afbf5566acd8b9432fe50d5d149⟩,
  ⟨202,4,[ew590,ew937,ew1017,ew1021,ew1022],localHints 5 0x12b253c9b8770ea13424843055fabbd778c796dac7574acca1941 0x8c649241a4229240396001ca0010400b1e1099010904418020⟩,
  ⟨202,5,[ew937,ew974,ew1017,ew1019,ew1021,ew1022],localHints 5 0x258cac94f22a4347c87709a123ff7f0fd5deb7c6f6de9afb1e62eb39652ba566604a4943 0x5ef8761985b94e48eb218e0e194609c4006a002000e019804b50847648108c8f01804⟩,
  ⟨202,5,[ew323,ew937,ew974,ew1017,ew1021,ew1022],localHints 5 0x12c6564a793922a3e43b86d091fabef77adf1bdb1e59cb2963aba566ac8a4943 0x529569a6f3318d3020e00168014a601251211b62088601c04aaaa9b36cd18c0701c21⟩,
  ⟨202,5,[ew832,ew937,ew974,ew1017,ew1021,ew1022],localHints 5 0x4b195929e4343e8770d2134247fefd5dfbbd770df1bdb1e59cb295d2b3564524a1941 0x5ad7712b1211ee20670085880848708a92109ab10c820002755d37761d8310e1384a2⟩,
  ⟨202,6,[ew937,ew974,ew1017,ew1021,ew1022],localHints 6 0x12c6564a791b21a22c4487d0ee1a426848fddfabef790f15dfbbd770e01bfb7e6fadf1bdb7a6d6d9dafb2e63cc5d7aace594b1d5d2b3564610c1982300524a1941 0x661b6c66e66c6aeb6d6a16a154854856bb6a5ab5a4588b48408860362ba0522861508b885c15c15e8b66628623601b4140138139e85c39e38f4018413812ca38c20a38c2cb381201482b424a94a74e9b654c24c2442b8245f85d35fb9b4028421822071492c71092080c22c2389040382300382041389309⟩
]
def nodesBlock24 : Array Node := #[
  ⟨203,5,[ew723,ew752,ew765,ew800,ew810,ew811],localHints 5 0x99731a60c958f51e62e45b8ad126183ee7d6f95f13d37a2f2dd3b8665eb09602bc4b274ce71c8 0x339d3a523b90e7eb0f6b5db7db0f0d2210ad210ce6109461157421314215ee21188200030⟩,
  ⟨203,5,[ew392,ew437,ew723,ew752,ew810,ew811],localHints 5 0x132e4ac798f11c236c6a8ad125f5bea7caf89f03d174ed15612c057a964e99ce 0x5cacb049e0020e0842454a56518c0c73acbb2de0782a5995b28c6cb52802010216d0cd⟩,
  ⟨203,6,[ew392,ew723,ew752,ew765,ew810,ew811],localHints 6 0x17c6cfd98b2753e8b50899731a60c958f51c237c56893119f73eb7caf91ebbd174ee19c0b726c8d81ab34868ac0d7fadf58cb1161ac23a6738c4187 0x178a18db8638a25db6c179e81b6e079e29b6e05d79238e45d78238c26da71e69c6db09e082202557515a130970828021a71868060a708779d7db6df79e1db6c75d666a5995d71c91cc3041cc1cc8206420877051c209971902288c6db2e288c6dba638d15d73a38cf5d798c61281834209018620208d18694c0d21c3⟩,
  ⟨203,4,[ew692,ew719,ew752,ew765,ew811],localHints 5 0x132a5fc708db15a24c467caf89e9bd174eb09602bc4b274ce71c8 0x7be0d631a1094618c64d52972404e113602118820002e12562⟩,
  ⟨203,5,[ew437,ew719,ew723,ew752,ew765,ew811],localHints 5 0x265c798e11be36c56892fadf2be27a6f45d3aff584b015e2593a6738e418a 0x119b853808462087298c6728c21141b3ab58c6d542489637be8e80a0200d03ab6ad⟩,
  ⟨203,6,[ew719,ew723,ew752,ew765,ew811],localHints 6 0x2eed18a2343e65cc69832563d4798e11b62b44988cfadf2be27aef4de8ba7706d91b02ff5ecb7d632c4584b015e2593a6738e418b 0x166da89c61a2dc6db8966182826178d96d72d96188c26c28827828c85862887848c25823036c331d61831d6db3036038835833097873095858837838dd08130364194308295d65939581f3a161f3a18203956183a15943957143955953a171c3954d138f08238a4d091508238d3929150c3⟩,
  ⟨203,5,[ew723,ew752,ew765,ew803,ew810,ew811],localHints 5 0x4df9971e638452893119f73eb7caf4de8bcb74ee0597ac658874ce71c8 0x28f83e2f8bd665962f8bd735c98c739e10a4e108c6108c6113e221290211082110820002d⟩,
  ⟨203,5,[ew721,ew723,ew752,ew765,ew810,ew813],localHints 5 0x9bf32e634798e11be3145389b12a24c467dcfadf2bd37a2f2dd3ac658874ce71c8 0x2ed4b54d4c12f631a109ca108dc113482120c2110820002bab669b26939be6188642⟩,
  ⟨203,5,[ew437,ew721,ew723,ew752,ew765,ew810],localHints 5 0x137e65c708df1b63145289b126233ee7d6f95f13d37a2f2dd3b485feb09602bc4b274ce71c8 0x6b5d90ad2109461131421188200030c3b2eb5b0fc06a1b8a5aa4a728c641908e296112⟩,
  ⟨203,6,[ew721,ew723,ew752,ew765,ew810,ew811],localHints 6 0x17de9dd2ea594aa724df9972564947a8f31c2314568a513624c467dcfadf2be27b2f5de9bd1796e9dc336d6c8d81ab34868ac0d7fadf58cb11612c0578964e99ce390640c798e 0x1db6cae186bb6376185e09e9e18670627a186775c7ab71e75d9eb9c486092e82486112e10430469d61ac1611d104a8429e20aa8611e1053453e185452915d15bc596dd5c534515e14ba892de1c5a857c40c590314411f91fc8d995861bebad575d4abad375d3a79d079e0279ce79e46594c1043259511043cfa15145⟩,
  ⟨203,5,[ew723,ew752,ew765,ew766,ew810,ew811],localHints 5 0x4df99932e3cc708db1722b452893119f73eb7caf91f13d174eb1961ac0578964e99ce 0x30f83e8fa3d765da73a3d295daac739e0020e0880110104093e8f52966084d7618630140d⟩,
  ⟨203,5,[ew39,ew437,ew723,ew752,ew765,ew810],localHints 5 0x4f89bf33265cc69311c237c6d8d51722b45289b126233eb7caf89e8ba7580964e99ce 0xc63d40520003102383c5ef8d813045576296a4a54053aca3d4f244a10034120868a⟩,
  ⟨203,6,[ew39,ew723,ew752,ew765,ew810,ew811],localHints 6 0xb9970adedbca593926fccc99732a4d4958f51e63c4708b915a2944d893119f5be57c4f5de8ba770cd81ab34868ac0d7faf65beb11602593a6738c9992 0x149a58d75e39995175d50557975de2d85575de5135634d55147a37825d668b59a5d70a8082202494452a9009408280219514680409508b25b7cb7cb5d77d4524ae291451f25f91555f81d7d55648207c20a169a84209f69a2cb70f5d7a5450e8e339450f8e329554c79e01554b79e34208b69a1c208d69a9cb0cf7c3⟩,
  ⟨203,4,[ew437,ew723,ew805,ew810,ew812],decodeHints 0x1ea259996964e71ce4b2fadf13e27cb1590b1d33a6fb4e9bd379674df51d33a715a2544989337e294498ad12624c3089274e661d3⟩,
  ⟨203,5,[ew723,ew765,ew805,ew810,ew811,ew812],localHints 5 0x309ce89bf32e384698c71862b45289b126183ee7d6f95e9bcb588b0d612bc4b274ce7195 0xab947b1eee838213e5d173558544f418c0e7b9565596b3084c13a62125029085111482⟩,
  ⟨203,5,[ew437,ew723,ew752,ew805,ew810,ew811],localHints 5 0x61d99932e4bc959231e63846d8d3125f6beb7d4f95f13d47a6f2da2a5942c74ce7195 0x546ca8422c4a556244042230408455988473096215c62135ceb2aca2b24c79284a0ae2⟩
]
def nodesBlock25 : Array Node := #[
  ⟨203,5,[ew723,ew752,ew765,ew804,ew810,ew811],localHints 5 0xc2732e634c59832563d4798ad126183ee7d6f95f13d37a2f2dd3b8665eb09602bc4b274ce71c8 0x2f7cba523b90e7e6cf6b5da7d2cf0e6210ad210cf61094611632213142156a21188200030⟩,
  ⟨203,6,[ew723,ew752,ew765,ew805,ew810,ew811],localHints 6 0x2f95efb6358ea3d45a81422664cb98d3064ac7a8e1125f73eb7caf65e9bcb70ce11c1b726acd158c3035beb19622c3584af12c9d339c660cb996 0x177de81a7a07df5da69069a39f7d069a09f7d15d74a08125d79a08016db75a69d6db31a69d5d78a08225d77608109d875360969a35b6c069a25b2493499975e9a69257250a032530d075d25025040511b11c69a71b6c46841171169555975042c484f8444041101212e110c10a7472a31847446492042c4109119919⟩,
  ⟨203,5,[ew437,ew495,ew723,ew752,ew765,ew811],localHints 5 0x4cc9971e63846f8db15a24bee7d6f95f23e274eb09602bc4b274ce71c8 0xf8ac31704251845088846208000b1519a90854ce1489426b64b705c1a0a829aa6a⟩,
  ⟨203,6,[ew495,ew723,ew752,ew765,ew811],localHints 6 0x17aaeedd799731a60c958f51e63846d8ad126233ee7d6f95f23e274ee11c1b185ecb7d632c4584b015e2593a6738e419a 0x1365889a5982da6598935963025953176553175963026423027023084c63087043024c28036432db59681b6592835838834c32897078094c58837033140813035c18430828545d435279d35f59d35f79e35259635f4d03526903524d235f69a38e38f39208234a5113520c335251234d0c3⟩,
  ⟨203,5,[ew437,ew723,ew752,ew765,ew810,ew812],localHints 5 0x26fccc99731a5ec728e11be36c638ad14a26c49860fb9f5be57c4f4de5ac257874ce7195 0x113ba2319a4e745c217a2a87a4099084a118a21106280854b3199731ac7b18b60b02⟩,
  ⟨203,5,[ew438,ew723,ew752,ew765,ew810,ew811],localHints 5 0x26fccb97b1e63846d8ad14a24c307dcfadf2be27a6f2d632c4586b00e99ce 0x2ad736108b5084d1b16b089990422282d8842730425284610adb16c689a264a001e409425⟩,
  ⟨203,6,[ew723,ew752,ew765,ew810,ew811,ew812],localHints 6 0x3025ceaf55b2b4ced9c937e65cbd92b24a3d4798e11a6314568a513624c307dcfadf2be27b2f4de5b86708dc9ab345630c0d7b2df58cb095e1d339c674ce196 0xc31f6506553d59509653e556b5559e69596659db55965609680c8203a058a59605681966031a5996605545a551655582580cb437100cc65970c70c2d870b728555a2c91c55572370b59602379c5965cd5c430410d11721712912165984c884644115113a924d54442441161078c61d61448c45dd5c470411d117717⟩,
  ⟨203,5,[ew723,ew752,ew765,ew774,ew810,ew811],localHints 5 0x5b79bf32e3cc708a5126233ee7d6f95e9bd1796e9d97ac658874ce71c8 0x26e7ba0e839545160e839525456b6b5c10a0c108c6108c6113a02124e211082110820002c⟩,
  ⟨203,5,[ew496,ew723,ew752,ew765,ew810,ew813],localHints 5 0x9bf32e634798e11be2b45389b12a24c467dcfadf2bd37a2f2dd3ac658874ce71c8 0x2ed4b54d4c12f631a109ca108dc113482120c2110820002bab669b26939be2190a62⟩,
  ⟨203,5,[ew437,ew496,ew723,ew752,ew765,ew810],localHints 5 0x137e664cb8e11be36c568a513624c467dcfadf2be27a6f45e5ba76e4b09602bc4b274ce71c8 0x631b80a9010946112d22118820002fbb70dad6eea06c2b8a3a9c6518422188b228dcf1⟩,
  ⟨203,6,[ew496,ew723,ew752,ew765,ew810,ew811],localHints 6 0x1812fd5f9be94f29bce49bf32e4ac928f51e6384568a513624c467dcfadf2be27b2f5de9bd1796e9dc3385708e0db935668ac6181adf58cb11612c0578964e99ce390684d019f 0x1db2baa186ab2376185e09e9a18660627a186675c7aa71e75d9aa9945203e184438410e11a7586ae58474412910a7882a918478416f1678619efa0584515d15bc596dd5c530515e14ba492de1c5a457c40c530314411fc1fb4e955861caaa9575d4eaa9275d36699179e02698d79e3cf9151043279d01454279cc145⟩,
  ⟨203,5,[ew722,ew723,ew752,ew765,ew810,ew811],localHints 5 0x137e65c958f31c22b452893119f5be57a6f45e5ba76c8d81632c457874ce71c8 0x2cf83e4f93d9564dce7842a404242044f9084b48854188000c64f93d8661dad9d081204a2⟩,
  ⟨203,5,[ew497,ew723,ew752,ew765,ew810,ew811],localHints 5 0x9bf32e4ac798e114a24c467dcfadf2bd37a2f2dd3b84706b11612c057874ce71c8 0x2f1946719c5b66d2108842b48424a84519884c50845188000be719c5a869dcea54c1789e2⟩,
  ⟨203,6,[ew723,ew752,ew765,ew810,ew811,ew813],localHints 6 0x1832c5583afd42265c958f51e63846f8ad13624bee7d6f95ecbd77a6f45e5ba770ce09c0b72690d159d32f630bfd7b2c658874ce71c834868cd018f 0xe39d85374e34d69369a45a3a931aa5a9618653a56a168ea9b8936ce86188e89249e89a6a696599a6a29621431473871d01c52c514115f8617ce7c58451491586966285056851641478871e41c588518a1883c820e2060861a11a33a08e184600619a1999d765a5462461a21889082222069067051067c418515c7dc⟩,
  ⟨203,5,[ew692,ew723,ew752,ew765,ew810,ew811],localHints 5 0x26fccb9952563cc708db1722b452893119f5be57c4f45d3ac04b274ce718a 0x2ab62def82ce74514a5842628424185cb82d13401324c82d0b60b82d14451314c82d0b442⟩,
  ⟨203,5,[ew723,ew752,ew753,ew765,ew810,ew811],localHints 5 0x4df9972f64ac798e11b62b4528930c1f73eb7caf89e9bcb584af0e99ce 0x28b62dce7acc63cd6f5be6799e288216f5a9a791da88a0000ade10948108c414842948429⟩
]
def nodesBlock26 : Array Node := #[
  ⟨203,6,[ew437,ew723,ew752,ew765,ew810,ew811],localHints 6 0x306607c0d4ea664cb8f51e63846f8db15a24bee7d6f95f13d97aef4de8bcb74ee19b934868ace98c3035feb19622c2580af12c9d339c720d39a6342670cd197326640c5988 0x22c62b29a6cc6c8a98975275e9a63523c62863b218e28b1b2c2c72e6a6998698ba4b2c52df89d7f06cb88b2d42d18cf44434b8cb32932b0e8ae9a4c08c322320bde82270c04c3233120104a338c50c90b28c98a30b2e49a4b9495aa65c6cb1a8a25acb318a25d7a9a8e35669992cb2669952cb22db5330c4edb5830c⟩,
  ⟨203,7,[ew723,ew752,ew765,ew810,ew811],localHints 6 0x99731a60c958f51e63846d8ad126233ee7d6f95f13d97aef4de8bcb74ee11b0356674c6181aff5beb19622c2580af12c9d339c720d41a5344678cd999328644c6989 0x5e2bad5ef9ad5efbae5e29a6263a6856a9a822aa695639a65ea8a15e3be15e38a25eabea1cb9a55a7a651a79a658ba4b5cb14b5df89d69f69b68b88b54bb0b5918cf111b0d58b8cb50ca4c0eb9a652ba6908c98c64c88c66065e5e089c5cc04c54c8cc012b105128ce54cb0c5a42ca4cc9ca60c2cb6249e4⟩,
  ⟨204,5,[ew848,ew947,ew984,ew1014,ew1040,ew1041],localHints 5 0x9d5326634c59811ea3bc7088b111fcbf37def49e83ca748b055f2bb4ac524a1941 0x273ab1b58b56b64435704293842518454a884a40846208000ca10bb2cc8b62d705c1789e2⟩,
  ⟨204,6,[ew945,ew947,ew984,ew1014,ew1040,ew1041],localHints 6 0x13b6754e49bd31a3d4778e11ae22c4487d0ee1a42483d06e01c017f2fd9f9bef7b2f5de538c70ee05b9b5b6aed29a331f632c15632c4582af95da56354524a1941 0x19aabb67aedaaa66765b9e6a2a9a89e76ea6e86586ed61b659a2da01b019278a4b2006704178159965679a0590417c121b1887c405b0429c296c8e59e10ac08238239964e39509d0896c725d1426c2a41002b80081069ba90eaa939e736aa8e9e728e71465931d7506db41d7526db2d659104145658f04128e5d4082⟩,
  ⟨204,5,[ew845,ew947,ew984,ew1014,ew1040,ew1041],localHints 5 0x2724c69811ea3bc708d70fa1dc34848fe5f9bd97aeb055f2bb4ac524a1941 0x273ac1ef82a2a5442d58427384251844e6084840846208000cab0a412954551384e140902⟩,
  ⟨204,5,[ew946,ew947,ew984,ew1014,ew1031,ew1040],decodeHints 0x9bd379f7bef7e71ddfccff978fe4a1bd074850ca1ce19c850ca1abe4ac50ca4bd2794524a4ce46d2524a4ac1576524a09412873b6383f370efce384c670f1c235c6b8e0fe61d94384850e1f149⟩,
  ⟨204,6,[ew946,ew947,ew984,ew1014,ew1040,ew1041],localHints 6 0x295cff9db39270cde9932f23bc7088b1121a41e83700e00bf97e6fbdecbd77a4f41e53a4718e2dc3b6e6d2d6da534663ec6582af35e0b19622c157caed2b1ad358524a1941 0x1fbacad0b2bbae7c47e0320a6ec2942a82e8297de82b7a07dfa6ba41b81990b66bae0710418c171f69c8d805f0419012601c99050600424c24eeb945250a109d7db7616427c20a208a8082a2182802c41002bc0081071bef4d3a17ba80ebad57df36bad17df3e9a528204a9a578203a698b0412e69960414d39d7082⟩,
  ⟨204,6,[ew947,ew984,ew1014,ew1027,ew1040,ew1041],localHints 6 0x159ab255fa8d506724cc99331a6047a8e11161f43483d06e0cc17802fe5fb3f37b2f49e538c714e25b9b5b68cc7d8cb05600bcd702d758cb1161ac1576958a4943 0x189a59e39679a66236138e33e69948e32a69936183279d36184679df8e3b669ad8e37e698861c7e771f6183a79d349a7d4686a46b638eda691a318679db9862c7991986134801940137df1931934c2063062a618a3801a4105b0576165db541601a0ba014c105306842806b0477c41ea0c17c1906141241046064364⟩,
  ⟨204,5,[ew154,ew947,ew984,ew1014,ew1040,ew1041],localHints 5 0x276ce49bd332634c58ef1c235c3b84900e00bf97e6fbde83a457c958a4943 0x273a1dad720c63bc0c5800520003101d07512749d4852015049d47452749d485201505421⟩,
  ⟨204,6,[ew947,ew984,ew1014,ew1031,ew1040,ew1041],localHints 6 0x29c5029db33264cc68f51de3846b8d11162243e8770d21241e83700e00bf97e6fbdecbd77a4f41e53a4718e2dc43876e6da5a534663ec65802f35e0b19622c157caed2b1b035a524a1941 0x1f51f52db5556b514c17b6d514c577df82db2e42cbadb60d60b9f7a0d5e81f7eed6e80c8343f4d0cd205e004b069b67a50941b4106305c7da7236017c10530733b3cd3cc15810640498072641418010ad0aa428aad9820c20a109d7db7616427c20920b2132c8dc824420a208a8082a2182802bc1002cc008106fcef⟩,
  ⟨204,7,[ew947,ew984,ew1014,ew1040,ew1041],localHints 6 0x9db39264cc69811ea3bc708d71162243e8770d21241e83700e00bf97e6fbdecbd77a4f41e53a46e6d6da331f632c15802f35e0b816bac6588b055f2bb4ac6c4d79ae356524a1941 0x49fc2f571b2f571c3019fb1f420b2b56dc2b56db2c520c2036d7de520c5e4a07df52dc6d3c1c81569b27569ca54c1b015c18c15dc7da49c8d84c17c15019014cb80914b907501801442b0256aca856ab26102c8244284249d7db49d8590c27c258288258c80a44c8885028024ee040382cc04420414eecee⟩,
  ⟨205,5,[ew465,ew711,ew742,ew769,ew783,ew796],localHints 5 0x4b39592a243c4988d0c6043e27baf01dcb2659cb2d63aba56a74ce71c8 0x4a5380e2e18d881bdf039e8b394a618a131094910cc3100479c270a368d1986608482⟩,
  ⟨205,5,[ew631,ew711,ew742,ew769,ew783,ew796],localHints 5 0x12ce564a890f1f22dc49863021f33e27b8ef99332159cb2d5d2b556474ce71c8 0x52958126f2118920630085480848609612815ab28c643002585615759d6310c438442⟩,
  ⟨205,4,[ew711,ew776,ew783,ew794,ew796],decodeHints 0x223446892b39eec4989d12659ace56b21e18ab558eb1d65ab556af1590ab55751263e449538a71ef2ba574f75edbdb564ac95aacb⟩,
  ⟨205,4,[ew266,ew711,ew776,ew783,ew796],decodeHints 0x2544a89591255ac87862ad55abbe64cad55d4498f91255d3c27b8ae9592b256ab2e23446892b39eeace58eb1d65ab5538a722baba⟩,
  ⟨205,4,[ew711,ew742,ew776,ew783,ew799],decodeHints 0x2544a88111255aab58630ce0443188d11a24cac59d2cdeeace8610c16744c9571255d449574f9a02c05858ae95d4af538a7204aba⟩
]
def nodesBlock27 : Array Node := #[
  ⟨205,4,[ew322,ew711,ew742,ew776,ew783],decodeHints 0x15abe264cad5674b37bab3963ac7596ad55d3e680b015592b256ab2d4e29c812aea544a895912618ab588d11a24ace892aea56449⟩,
  ⟨205,5,[ew711,ew742,ew776,ew783,ew796],localHints 5 0x96b2ce564a892123e43c7c8ad1262343181302202be97ccf89eeb5864cb3965ac7574ad55929c3706dcdb1b5 0x9779eb73ddecad630cdab6742a1ac6348d0f3a1259bc655ab7ed6f6b2baa54941f78126abcaba50a321494dcc63f4fbb5b7dc1ed63f8f393e7e89e51f98a7494e637d293b0935126c99d47⟩,
  ⟨205,4,[ew711,ew742,ew776,ew783,ew798],decodeHints 0x9512a20444956aad618c498630ce0443188d11a24cac59d2cdeeace39c7396744c9571255d449574f99ee2ba3a674d5d4af574b3a05aba⟩,
  ⟨205,4,[ew348,ew711,ew742,ew776,ew783],localHints 5 0x12ce564a889311a18c0980af99f13dd64cb3965ac7574ad55929c 0x124e234906210a21a96b08445001838422f789a2739e678e2f⟩,
  ⟨205,5,[ew711,ew742,ew769,ew776,ew783,ew796],localHints 5 0x12d659cac9511f22b44988d02e04c087ccf75ee392722b395d2b53a6738dd9ba 0x273a40f0441956543004195654847be0635546108d1898d12c2502ad2518cb6b14ad299c5⟩,
  ⟨205,4,[ew711,ew742,ew769,ew791,ew798],localHints 4 0x133a5444988d0ce18c08772c856f2ce574ad4e99ce 0xdd8c229a89bbc6006464467cec117373375563⟩,
  ⟨205,4,[ew348,ew711,ew742,ew769,ew791],decodeHints 0x15abe264cad4e71ce642b3963ac7596ad4e99d3772ae9592b256ab2d6f2de642aea544a895912618ab588d11a24b21892ee667449⟩,
  ⟨205,5,[ew711,ew742,ew769,ew791,ew796],localHints 5 0x9a733a59cac95123e43c5689311a18c087d2f89dcb26642b79672cb58eae95aab23a6738df1bd 0x862f99df38c4273284b69d6c0896652c0afcb9f0617255ce54c4a939af0b4c04bc89705a7295a0e929d2842ca56e1bb9cf78d36733646d80db969a0669486410c52b50832d4d4a9ab59926⟩,
  ⟨205,5,[ew711,ew742,ew769,ew783,ew791,ew796],localHints 5 0x95921e3e44988d0c6043e9790f15dcb2159cb2d63aba56aac8e99ce 0x2709c2709c1ad1c9c31b1831b1837be07001473a908294c3242300856422d291086621d44⟩,
  ⟨205,5,[ew683,ew711,ew769,ew783,ew794,ew796],localHints 5 0xaa32ce43c7c89d126234317dcfa5eebc56e8c8573ace596b1d5d2b556474ce71b5 0x231921b29cac825604318e4239242ca922a1e52b5e518c8764af20856d5298401042⟩,
  ⟨205,5,[ew266,ew683,ew711,ew769,ew783,ew796],localHints 5 0x168259cac95121e3e45789311a18be67c4f75ee3c577cdd1932ce596b1d5d2b556474ce71b6 0xbdf1325a2423d242ceb32c1a518c8764f535ad996100410a529a1c8318e44168508548⟩,
  ⟨205,4,[ew676,ew711,ew742,ew769,ew783],localHints 5 0x25444988d0ce18c08780ef9dcb215a6b49672ba56a74ce71c8 0x6b98d0a901098a112d2211c82000248c59018db07be0180882⟩,
  ⟨205,5,[ew683,ew711,ew742,ew769,ew783,ew798],decodeHints 0x4a895102224ab556b0c619c0886311a23449958b3a59bdd59d0b5672ce8992ae24aba892ae9f33dc5750b15d2ba95eae96740b387125c9449b0b020dec086410c4dd43139c738e99d3⟩,
  ⟨205,5,[ew348,ew683,ew711,ew742,ew769,ew783],decodeHints 0x2b57c4c995aace966f75672c758eb2d5aaba7ccf715d2b2564ad565aba59d02f0440837d021902b5376ad4e71ce3a674e544a895912618ab588d11a24ace892aea56449892e457a449⟩,
  ⟨205,6,[ew683,ew711,ew742,ew769,ew783,ew796],localHints 6 0x25acb39592a24848f90f1f22b44988d0c605c087dcfa5f33e27baf71c8b906e8da9ac326640c11672cb58eae95aab23a6738e29c4384704e01bf3786e4da1b3 0x20aeab24aacaeb82490d24da249e822236434d80d7ac71e81436c35192396b8e592446b4518111ecb0681b46c46540f44d3d141094d34eacea64929ae63a490eb0e7e075fb1a3a03ad34c39030e34db5040e54e5514555616156169245955989244954958201551178204d54d534d0d509534d05529944a0152d938b⟩,
  ⟨205,3,[ew272,ew711,ew780,ew798],decodeHints 0x39cad5659ce94d299e11d3778ef0e74aa596b3a544a839cc84e73be3a6ee4e9bc0⟩
]
def nodesBlock28 : Array Node := #[
  ⟨205,4,[ew272,ew711,ew769,ew780,ew796],decodeHints 0xe745b89273965c4938eb2d5a9ce94d29a561d3778ef0e74b23a6adde11d389327a544a839cc84e73be596b3965cb33a6ee4e9bc0⟩,
  ⟨205,3,[ew711,ew754,ew780,ew783],decodeHints 0x39cef9909ce9512a1ddacb58eb1d659ce3a6f01dc9d3390720e74323a6ade561d3⟩,
  ⟨205,4,[ew711,ew755,ew780,ew783,ew798],decodeHints 0x2544a8776b2ce72b5596738e73be64273965ace59672d671c77bab38e72ce39cc80e9ab795874ce9bc077274ce71d339d0c95d1d3⟩,
  ⟨205,5,[ew711,ew755,ew769,ew780,ew783,ew796],localHints 5 0x4b39592a24f4828b715e24c097baf01df3bb772c85902ce596ae95bab53a6738e69c9 0xb5af114e22135423c4273e18720a358a1007a048124e83d071b8c6e58c431486580cc3⟩,
  ⟨205,4,[ew272,ew334,ew711,ew769,ew796],decodeHints 0x15ac87862ad6534a695874df03e056ab24e745b892739659ce778ef0e73e689327a544a858eb1d5abe23a6ee4e9bc039cc84e73be⟩,
  ⟨205,5,[ew334,ew711,ew755,ew769,ew783,ew796],localHints 5 0x2564a893d21e2dc568930c605be27baf01df3b971ec9990ace596b2563aba56a74ce89ce 0x318ccc7690c7050e779a1017a0a51ac53c884e608711988205660035203828010011⟩,
  ⟨205,4,[ew338,ew339,ew711,ew742,ew783],localHints 4 0x9592a22dc49862f89f03be772c9990ac756aac8e99ce 0x48542972240236a304041232eefcd4c4c2f2b3⟩,
  ⟨205,4,[ew19,ew339,ew711,ew742,ew783],localHints 4 0x12a224c468670c6043e077cee590ac756aac8e99ce 0x475428622402a9bac4041212d9ee0404121233⟩,
  ⟨205,5,[ew339,ew711,ew742,ew783,ew796],localHints 5 0x259cac9512824dc8f91d21e42c498630b2043e97d0f89f03c577cee593321596b1d5aab23aa750e99ce 0x8f37da6fbce4694350dae6754a1b86344ccead9141ba627097a56fc912842748f8b5fd512242008131820010c42d0b81cf14b14452f4b08a61d7162528007318e0014c638425210a129c84⟩,
  ⟨205,4,[ew339,ew711,ew742,ew783,ew798],localHints 4 0x95112619c31810f01df3b9642b3963aba56aac8e99ce 0xffbe55e0097022411a810104ec33cbdc06061414⟩,
  ⟨205,4,[ew339,ew348,ew711,ew742,ew783],localHints 5 0x4ac95116e24c31858f89f03be772c9990ac756aac8e99ce 0x220a4124e2110027be0d711a4689621994301004088621b1a3⟩,
  ⟨205,5,[ew339,ew711,ew742,ew769,ew783,ew796],localHints 5 0x259cac9511f22dc49810f01df3b9724e4590ace58eae95aab23b075ce99ce 0x273a4070141f57d4118000d480e7400309042e604843040101a0b82aafabca50200809826⟩,
  ⟨205,4,[ew272,ew711,ew742,ew769,ew798],localHints 5 0x4a894d16e24c33863021f33c077cef1dcb2156a74ce71c7 0x630b9a10ac017bd2212522318296aa105a96c0902711448⟩,
  ⟨205,4,[ew272,ew348,ew711,ew742,ew769],decodeHints 0xe72b5596739f03e056a74dde3bc39cf9a18ab58b673a249ce94d29a561d356ac995abe239cc84e73be3a6ee4e9bc08932b2544a8⟩,
  ⟨205,5,[ew272,ew711,ew742,ew769,ew796],localHints 5 0x9672ca564a894d23e43c628b712618c087d2f99f13e078af01df3bc772d6193321596ad4ed9da3a6744e71c9 0x314dab6744a9ac60d838edf16b07a109c2231807384c11f77eb6fdde8ec319a123c24630ce390583530610c952a5adfef7f6e53bcf98d49a68637e71f84347a2810fdeda0c7f92fe31d24e⟩,
  ⟨205,5,[ew272,ew711,ew742,ew769,ew783,ew796],localHints 5 0x4ac90f16e24c31810fb9f4be6790f15672cb574ad4e99ce 0x20d8344f608494880e68006300022002d804283844410401029b06c16b124490140608c27⟩
]
def nodesBlock29 : Array Node := #[
  ⟨205,4,[ew711,ew742,ew754,ew769,ew783],localHints 5 0x2564a889311a19c3182902e043c077cee590ab53a6738e59c8 0x6352c8412f2118f11ca213022739e21a0c31ad831be230004a⟩,
  ⟨205,5,[ew711,ew742,ew755,ew769,ew783,ew798],localHints 5 0x5859592a22dc498670c60a40b810f01df3b9724c85902ce574ad4ef1da3ae74ce71cd 0x16b3e8634a6f951742bc8fc4872486b4085aa086400a022a5c42730428c84710450⟩,
  ⟨205,5,[ew348,ew711,ew742,ew755,ew769,ew783],localHints 5 0x6089592a22dc4986302e043e2780ef9dcb9164cc85902f459cb2d5d2b53b6760e99ce 0x482c911c704111207280021807005ed090c4094200cad6bd2644528ca8280a06e1⟩,
  ⟨205,6,[ew711,ew742,ew755,ew769,ew783,ew796],localHints 6 0x4da9672b25448f90f18a2dc4986305205c087d2f89e43c5780ef9dcb91720dd1b535864cc859030459cb2d5d2b53c077cee9dc3b2758e99d239e738da1b3 0x20aa9ae4a6baaa82490c2cca249e82a332430c80c7eb79f81332b3159245d45d792455455482025421682041441430c1d419430c4544429029aa9669240aa08280272b69c8120ab08238210c30338e08c09400f098085a85b2492caaa164145ac57606ddad916014530c88e3a230c14e15404d158154082154154521⟩,
  ⟨205,5,[ew711,ew742,ew769,ew772,ew783,ew796],localHints 5 0x9a52ce564a890f1f22b44988d0c6043e27baf01dcb265a4b3965aba56a74ce71c8 0x294ac2b0ac1b76dc7370c6c40ca37be06359668982138cc31424212922110821906200044⟩,
  ⟨205,4,[ew312,ew711,ew742,ew783,ew798],decodeHints 0x9512a1ddacb58eb1d65cac59d2cdeeace564ac95d1d33a6f01dc9d3390720e9aba958b2d5aab586302219c3139c73a579d3⟩,
  ⟨205,5,[ew312,ew711,ew742,ew769,ew783,ew796],localHints 5 0x12d659cac9511f22b44988d021eebc0776ee5672cb58eae95aab23c674ce71c8 0x273a41101a1155a1ef825356a4e7444509084c508843080011a90a42aeab8a5086c2⟩,
  ⟨205,5,[ew711,ew742,ew769,ew783,ew787,ew796],localHints 5 0x4ac95121e24c46863021f13dc790f15df32659cb2d63aba56a74ce71c8 0x291a4673a45ce1c9e330c661b503842273a8214a547294c3146821116212d821986200047⟩,
  ⟨205,5,[ew465,ew631,ew711,ew769,ew783,ew796],localHints 5 0x12ce564a890f16e2cc4988d0c615be27baef9de35864cc856f2d059cb2d63aba56a74ce71c8 0x318cd07790c7058c158800d4800818273a1cfa79ca530c400d2c10a9c10986120181⟩,
  ⟨205,5,[ew465,ew631,ew742,ew769,ew783,ew796],localHints 5 0x4ac95121e3e4598930c5f33e27b8f01de3b96b0c996f2d059cb2d5d2b556474ce71c8 0x2f7c4c9691090510149800d48008300589884c70844310e02ceb32c5e518c8608162⟩,
  ⟨205,5,[ew465,ew711,ew769,ew783,ew794,ew796],localHints 5 0x12ce5648789d126234317d2f75e2bc06b0c8573ade59cb2d63aba56a74ce71c8 0x8c64774a72b1c7480ca530c6f48c52a880011c4c40866189b2ac9670854a6b86619882⟩,
  ⟨205,5,[ew266,ew465,ew711,ew769,ew783,ew796],localHints 5 0x259cac95121e24c46862f89eebc5788ef9de32659cb2d63aba56a74ce71c8 0x273a447278c6e40c51a09295886618991a46ac52866198828422769ca530c0011c21⟩,
  ⟨205,5,[ew465,ew711,ew742,ew769,ew783,ew798],localHints 5 0x259cac95113224c468670c616c14810f75e03b9640b395d2b53c674ce71c8 0x139ae24239eb74211a1aaa334c690a34109281098e10046a4691aaeab70dc7084a2⟩,
  ⟨205,5,[ew348,ew465,ew711,ew742,ew769,ew783],localHints 5 0x9672b25444988d0c6043e27baf01dcb2659cb2d63aba56a74ce71c8 0x3620679ace5298625244330c4011e6d9b4661982120a31941c37be0780a4284a50⟩,
  ⟨205,6,[ew465,ew711,ew742,ew769,ew783,ew796],localHints 6 0x136a59cac95123e43c5689311a18c14810fa5f13dd790f01dcb91720dd1ac34064cc81822ce596b1d5d2b53d67a8f49e83ce798f29e43c474ce71c8 0x1fa27a639e9a287e38cc2cc9a39662a132330c7cc7a975e7d33293108e29288a48e34284107d0269a487dc4294243ce40c3903cf90c302a02aa38eaa280a3082a426df69ba5909f08230c80f3e030c08f087180095095410528a178e35e8a148e3469a567df169a517df48c3043cf0cc3123cf555058401555358082⟩,
  ⟨205,4,[ew711,ew742,ew775,ew783,ew798],decodeHints 0x9512a1ddacb56aad565cac8630ce0443139d16d659ce39cef9909ce39cb39671ce5a6b2d5d2cb574f99ee2ba858ae8e99d3390720e72ba⟩
]
def nodesBlock30 : Array Node := #[
  ⟨205,5,[ew711,ew742,ew769,ew775,ew783,ew796],localHints 5 0x25acb39592a23e45b893021f33dc77ceed90ad359cb2d5d2b53da74ce71c8 0x2529bdf37cdd4750cf198d4518840c1e10ad2109ce109cc12be2f2b585a9442418a600025⟩,
  ⟨205,5,[ew320,ew711,ew742,ew769,ew783,ew796],localHints 5 0x2694ac95121e3e45b8ad12618c09810f99f13dc77cc9990ace596b1d5d2b556474ce71c8 0x2f7c48968908d510349042b484c6404b2ac8ae6146324000096589632fcbce498442⟩,
  ⟨205,5,[ew711,ew742,ew769,ew783,ew789,ew796],localHints 5 0xa7b2ce564878f916e24c31810fa5eebc878af01ddb4759cb2d5d2b556474ce71c8 0x2288ddf1ac6cf25204218c4239240ca2109d610ada1090c12c6712b0425298518c8600025⟩,
  ⟨205,5,[ew168,ew711,ew742,ew769,ew783,ew796],localHints 5 0x2564a890f1f22dc49863021f33e277cee59332159cb2d5d2b556474ce71c8 0x294ac0937908c490318042b40424304b0940ad528632180009615855ce310c438442⟩,
  ⟨205,4,[ew631,ew711,ew780,ew783,ew798],decodeHints 0x9512a1ddacb39cad5659ce39cef9909ce956b2d4e2cb574f99ee2ba390720e74af596b3965cac59d2cdeeace85a738e99d3⟩,
  ⟨205,5,[ew631,ew711,ew769,ew780,ew783,ew796],localHints 5 0x4b59672b25449e9051f22dc56892f99eebdc77ceed90ace596ae95aa9c3e474ce71c8 0x2b5b3c317842b484ef19cf751ca133e4f3398600038c1c877d1e845da8804e83cc42⟩,
  ⟨205,5,[ew334,ew631,ew711,ew769,ew783,ew796],localHints 5 0x12d659cac95127a43c7c8b712618be67c4f75ee3be6b0c9990ace596b1d5d2b556474ce71c8 0xbdf122562423d442ca922c1a518c9a95a48465c831904108339042c484e1000250a161⟩,
  ⟨205,5,[ew631,ew711,ew742,ew769,ew783,ew798],localHints 5 0x9672be564ab95116e24c338630b2043e67b8ef990b2059cae95a9f23da74ce71c8 0x139b6252be0d7865108549085e40d2268998b338c6b00268d6356ddb743c6f38442⟩,
  ⟨205,5,[ew348,ew631,ew711,ew742,ew769,ew783],localHints 5 0x4b39592a22dc49863021f33e27b8ef99332159cb2d5d2b556474ce71c8 0x46248152021218256aca3190c0095d4750c4310e110a529c1e488601816709c213⟩,
  ⟨205,6,[ew631,ew711,ew742,ew769,ew783,ew796],localHints 6 0x12d659cac95124247c878f918a2dc49863021f73e97ccf89ee3c577ce45c83746b0d1d93321640c11672cb574ad5591f63ea7d0f99f13e07bcf71e73cc74ce71c8 0x22b2bb64aedb2c8a490e30ea64a292e33a438e88e82d7a08953ad3819019ac96692406c04188172d6dc89406d04140128e38941004e04fb0faa492ab273e490fb4f8627e1b5d3e23ee38d3d034f38eb904040c05c104f5cf664916b2c5a4919b2c4a2888b6d1e2898b6d4d040638e15041338e5d745a0415d709a3c2⟩,
  ⟨205,5,[ew326,ew711,ew742,ew777,ew783,ew796],localHints 5 0x9a52b2544878f915a24c46812f99f13dc77ceedc8b26642b3965ac7574ad5591ce 0x2b5b44b1b14b7516108800b38084048719c46e60c210180314682121a248806009e2⟩,
  ⟨205,5,[ew711,ew742,ew777,ew780,ew783,ew796],localHints 5 0x4f59a52ce564a893d21e4147c89302602be67c4f75ddb5864cb3965aba56aa70e99ce 0xa52af1c9e31ace32bea52dd25194687cde635946000a62c48f83c8c6b4641e021109c4⟩,
  ⟨205,5,[ew711,ew732,ew742,ew769,ew783,ew796],localHints 5 0x259cac95121e4147c8ad12623431829026043e67c4f71c835868ec9965aba56aac8e99ce 0x2f7c487680c6b30e31961b96ce63a8d323c9b96e4a340c0024a92231441086e23de4085e4⟩,
  ⟨205,5,[ew482,ew711,ew742,ew769,ew783,ew796],localHints 5 0x4b39592a243c7c8ad12623431810f89e03b964cb2d63aba56a74ce71c8 0x2529b87160c6a38dad74d745bca530c4e8084940866188001126e9ba8ba2c661982120882⟩,
  ⟨205,5,[ew281,ew711,ew742,ew769,ew783,ew796],localHints 5 0x12b243c7c89311a18c087d2f21e2bc071cd1d672cb574ad4e99ce 0x24f93c516884b589ce78009480022806f83d0850c431280500cef33d8c1104b024090846a⟩,
  ⟨205,6,[ew711,ew742,ew769,ew777,ew783,ew796],localHints 6 0x4d29672b25449091f21e3e45689311a18c14813021f73e97ccf89ee3c577ce45bd36a6b8d61a4b4764cc859030459cb2d5d2b53f87ecfd1f93f07bce99ce 0x1eaa9ae3a6baaa7a38d6aaa4238d0aaa5238d179e1ecb1579e32cb083489e39a736122320878872b69c78f22b20334a2162008e292a8a48e302a00078062b5d878e02b0241a40020004809059003402c820b10b008009a89a238e8aa52638c9ac975e6ddad925e24d34125604d2082432534df2400202cb8000092c9⟩
]
def nodesBlock31 : Array Node := #[
  ⟨205,4,[ew711,ew742,ew744,ew783,ew798],localHints 5 0x5829510c6043c077ceeddcb215a4b3965aba56aac8e99ce 0x1ef514ae18dd06b8072800b400c0108810b1212042400404⟩,
  ⟨205,5,[ew711,ew742,ew744,ew769,ew783,ew796],localHints 5 0x259cac9511f22dc49810f01df3bb772e41ba358680c85822d259cb2d5d2b55647f8e99ce 0x2f7c50d4118d981a8ea2e6d9a4cc21015a001150008300e00d2c10c9e118ca12842500405⟩,
  ⟨205,5,[ew711,ew731,ew742,ew769,ew783,ew796],localHints 5 0x9672b2544878f916e24c31829021f33e27b8ef99332159cb2d5d2b556474ce71c8 0x2b5b44948108c490328842a40424306368d9d775cc4310e12c6712b56518c86000252bc42⟩,
  ⟨205,4,[ew711,ew742,ew783,ew785,ew798],localHints 4 0x863021f4be2790ef9dcb2159cb2d63aba56aac8e99ce 0xd633ccd6ef556070070a80224611f44b990704⟩,
  ⟨205,5,[ew711,ew742,ew769,ew783,ew785,ew796],localHints 5 0x4ac9511f224c46810fa5f13c877cee590ace596b1d5d2b5564804e99ce 0x291a4673a45ef3c4473b8846b5c7842204000802d20318e02c651085852b14a18ca702005⟩,
  ⟨205,5,[ew326,ew334,ew711,ew742,ew783,ew796],localHints 5 0x4d29672b25449b90f21624c2c816f89f03bb6b0c9973ae35a6b4965ac756aac8e99ce 0xad6d12522425d2414a0213502111e22da252b305010a23887198c6a70c643102219563⟩,
  ⟨205,5,[ew326,ew711,ew742,ew783,ew795,ew796],localHints 5 0x4b39591f224c467d2f99e2bbb692c9973ae359cb2d63aba56aac8e99ce 0x3466664671a1a10880a53000d48091944422188e41007011f19c56618d4a7b00701c21⟩,
  ⟨205,3,[ew284,ew326,ew710,ew742],decodeHints 0x7c1035f1be0390720e72ce94cf81f13e058eb1d659ce564ac95d3e059674e189d3⟩,
  ⟨205,4,[ew326,ew710,ew742,ew783,ew798],localHints 5 0x218c0b7ccf71e03be776ee590ace596b1d5d2b240a74ce71c8 0x6759cc63842c484842bdc52860111e22135420002811622⟩,
  ⟨205,4,[ew326,ew651,ew742,ew783,ew798],decodeHints 0x7c0ac971ab25a0ac95bab239cef9909ce596ac95d3dc7ccae95d1ce59c738e9ab256aac8e9bc077274ce41c839cb3a579d3⟩,
  ⟨205,4,[ew326,ew711,ew742,ew782,ew798],localHints 5 0x53e9672a219c31810f99eebdc59cb2d63aba56aac8e99ce 0x738a53000f480422188a410070120618d8b6b00701c21⟩,
  ⟨205,4,[ew284,ew326,ew711,ew742,ew798],localHints 4 0x254433863021f33e27c0f71672cb574814e99ce 0xd5077d20503db880505114d50503639bcba⟩,
  ⟨205,5,[ew326,ew711,ew742,ew783,ew798],localHints 5 0xb9b2ce564a88670c60a4087dcf99ee3c577ceedc8b21640b3965ac7574ad55920941081d032013fc78ce99ce 0x11de61bcc76476b40d63bac735a0e8018053d3a6200f00dd4ada95f5656b57e5df16bfaabc2d60065cec800b72e3dee9add75516ab5ed7f1827b7ac6b40009ce1801a739ef0e961⟩,
  ⟨205,4,[ew284,ew326,ew711,ew742,ew796],localHints 4 0x9ef33e5443185b035f13e059cb2d63aba56aac8e99ce 0xdb08fd88a089cd90709186ded556022486933⟩,
  ⟨205,5,[ew326,ew711,ew742,ew783,ew796,ew798],localHints 5 0x267cb391f22a29c4c8930c616c2c810f99ee3be776e4590ace596b1d5d2b556482ce99ce 0x99c4759df9abcc6380148800c4806329cb6814ae694080154721252baaefc3c0802021⟩,
  ⟨205,6,[ew326,ew711,ew742,ew769,ew783,ew796],localHints 6 0x4b39592a24847c8ad12623414810fb9f33dc78aef9ddb916f4da9ac340642c81822ce596b1d5d2b556483105204406809001ff3f0790e99ce 0x1f9e6a229a89e77e288f48f4a288a4893e23cf7cf4a8a087d93e83c08a18e78638a20270007c06e869b7d30280003ce4073903cf01200d9cd9628a59e436288da0d79f75ea1c35f35248b3433523cf34002041080000d40d5279d68a25a79d88a2468a177df1a8a117df4833183cc140002410100015410492058341⟩
]
def nodesBlock32 : Array Node := #[
  ⟨205,5,[ew711,ew742,ew769,ew792,ew794,ew796],localHints 5 0x2b74ce9672b2544878bd12618c087dcf89eebdc772d6190ade596ad4e99ce 0x8c5d563a4e9b186141a2128621884373dc5001852a462188eea3a673a02110c43210ab⟩,
  ⟨205,4,[ew711,ew742,ew778,ew783,ew796],decodeHints 0x9512a25644956b21e18ab556af89932b588d11a24ace59d2cdddace58eb1d65ab55751263e449574f99dcbb9564ac95aacb538a71e42ba⟩,
  ⟨205,5,[ew711,ew737,ew742,ew769,ew783,ew796],localHints 5 0x9672b2544878f912623431810f99f13dd790ee5c835868ec99902ce596b1d5d2b556483ce99ce 0x339d5898a1091512b5b211b820c6391b65da7366d24110002daf62c9ce18c872a1e5085e5⟩,
  ⟨205,5,[ew488,ew711,ew742,ew769,ew783,ew796],localHints 5 0x4b39592a243c4988d0c6043ee7c4f01dcb2659cb2d63aba56a74ce71c8 0x2529c07170c6b40def81cf469ca530c509884a488661880011e709c28da34661982120982⟩,
  ⟨205,4,[ew711,ew742,ew792,ew795,ew798],localHints 4 0x15f624c46863021ee3be772c9990ae359cad4e99ce 0x226d6d6dbabeccd0085030034d6db977110303⟩,
  ⟨205,5,[ew711,ew742,ew769,ew792,ew795,ew796],localHints 5 0x4f09672b25444988d021ee3c877ceeddcb4964cc8571ace56a848e99ce 0x8c650742509b9c83c05018dc73a9ef8000b3008001004201b0a426d4a421294ec01004⟩,
  ⟨205,4,[ew346,ew711,ew742,ew783,ew798],localHints 5 0x4ac9510ce18c087ccef9dcb2159cb2d63aba56aac8e99ce 0x7bd86294c0029001088622d2901c04818636b1cd01c07085a4⟩,
  ⟨205,5,[ew346,ew711,ew742,ew769,ew783,ew796],localHints 5 0x4b39592a23e44988d021f33c877cee590ace596b1d5d2b5564854e99ce 0x2529c0f011cf471def8000b480c6380b08c0ad5286329c08016709c28ea38840200808585⟩,
  ⟨205,5,[ew711,ew742,ew769,ew783,ew792,ew798],localHints 5 0x4b39592ae5444988d0ce18c087dcf21df3b9642c81672b542a848e99ce 0x1384e118ce0c610836b4cd709af7c005000a049c002941284e010d1486adaa01405⟩,
  ⟨205,6,[ew711,ew742,ew769,ew783,ew792,ew796],localHints 6 0x56ead72d659cac9572a247c878ad12623431810fb9f4be2790f15df3b9722e39bd374692d1d93321640c1174ace596b1d5aa1842e85108a1041c7c4e99ce 0x16a284a2892a285a28aca26a629a9a28ae28934dfa577c934996292522026224b1cb24f2495492cf2c938976971d1912692408a18e88638a202800c14c0020005003043003806a965a0d00290002ca30928c2cb00901ba27aa28aaa286e28934c16d7053a696d36ce3986c925e2cb78925b2cb78001b30c6c001e30c⟩,
  ⟨205,5,[ew711,ew742,ew743,ew769,ew783,ew796],localHints 5 0x9672b243c5b8930c6043ee7d2f01df3bb772dd1672cb574ad4e99ce 0x1af93c517084b409f27c9a66cc4b12c107800968002200a00be410a8e1110411842c0040c⟩,
  ⟨205,5,[ew711,ew736,ew742,ew769,ew783,ew796],localHints 5 0x12ce564a890f1f22dc49863021f13dc790f019332159cb2d5d2b556474ce71c8 0x294ac0937908d49031804364042430615855d6758c4310e12c2505298518c86000252ac42⟩,
  ⟨205,5,[ew711,ew742,ew769,ew770,ew783,ew796],localHints 5 0x134a59cac90f1f224c46863021f13dd7b8f21e2bc0724e45672cb574ad4e99ce 0x1d1a44d13c5d6754537884d70882842200258048009008a01c651421630846a10c4a01403⟩,
  ⟨205,5,[ew236,ew266,ew711,ew742,ew769,ew796],localHints 5 0x5c99672b2544a690f12618c087ccf89f03c5780ef9de374596ad4e99ce 0x13da2749c8188628424e4a4432950b749cc188620018b39e8e8c44312a68318219b08c⟩,
  ⟨205,4,[ew711,ew742,ew769,ew783,ew790],localHints 5 0x12a229c4988d021e03be772e459332159cb2d5d2b556474ce71c8 0x949d021944245247be010b101090e1140a21356218c8200027⟩,
  ⟨205,5,[ew236,ew711,ew742,ew769,ew783,ew798],localHints 5 0x5cdafb2ce564ab8a712623431810fb9eebc878af01c92ce56a878e99ce 0x1172dc31b1eb635ae000e900084041d17190b6298801004138ae92d9464c0401021⟩
]
def nodesBlock33 : Array Node := #[
  ⟨205,6,[ew236,ew711,ew742,ew769,ew783,ew796],localHints 6 0x9a52d659cac95723e43c5689311a18c087dcfa5eebc878af01ddb9171cde9ba36a6b0d25903045d2b3965ac756a87d0ea1c436868e99ce 0x1c91c9df7e792471f7c72c789f86219d1df1c77076a769a7151e71c07de8247a07df0240007005c55d771900c00024828720a24900701892399f7e692461f7ce39660e60e71c6071db2496c71d82496c001828a60001b28a4ce4d07df40e4137df30e95471c3471d22491071ce2490c001128a08000f28a30e054601⟩,
  ⟨205,4,[ew711,ew742,ew779,ew783,ew796],decodeHints 0x9512a25640856b21e18ab556af89932b559d1323eace59d2cdeeace58eb1d65ab557522a3e2ba574f9a02c05564ac95aacb538a7204aba⟩,
  ⟨205,5,[ew711,ew740,ew742,ew769,ew783,ew796],localHints 5 0x56f9b534a59cac95122a43c7d8f912618c0b810f99f13dd7b8c99902ce596b1d5d2b5564884e99ce 0x2f7c3c958908d51118a2119620c639252e634fd3d24110002da652b96518c872a20508765⟩,
  ⟨205,6,[ew711,ew742,ew769,ew783,ew796,ew797],localHints 6 0x56fadd36a5acb39652b25449091f21e3e45b8ad12618c30810fa5f13c577ce45c838e6deda9a3b4064cc85902f45b0b3965ac756a888e99ce 0xe39a8926971d79109243645d05d78a19278648a25cc5c52050d20c33431491433037e279f3590e20c35c35a45565cb0e40c644600d0004401821803006e271ba180220005c05244d45ca02400014418310614500300e38181204e8a280e80f3dd8248e55d79649205d79430e01458030e5145800026186980020186⟩,
  ⟨205,4,[ew698,ew711,ew742,ew783,ew798],decodeHints 0x2544a8776b2d63ac75972b1674b37bab3a55acb958b2e554aa95f02257ace864b395aab5862b2e18c08afb0c4e71ce640b38e99d3⟩,
  ⟨205,5,[ew698,ew711,ew742,ew769,ew783,ew796],localHints 5 0x15be7acb59672ca564ab95115e2b44988d021eebbb6b0d25a0320608b3965ac756a890e99ce 0x273ac0b0114b7615ef818d7698842c690ac2cebbb05c970691930d40ee538635940041821⟩,
  ⟨205,5,[ew644,ew711,ew742,ew769,ew783,ew796],localHints 5 0x4b39652b255ca890f16e24c31810f89df326642b3965ab556474ce71c8 0x2109348f6108a4102e68429384242862d9366ba2c6321400099b26c9745d0a4290c130442⟩,
  ⟨205,5,[ew334,ew711,ew742,ew780,ew783,ew796],localHints 5 0x9a52d659cac95127a43c828f9125f13dd780eeddcb9164cb3965ac7574ad5591d3 0x273a38517084d389d2718d561884039e002d2008456180032d1c52aae540a0500c05⟩,
  ⟨205,3,[ew711,ew780,ew783,ew793],localHints 4 0x4af9592a1e03be776ee590acb58e74ce71c8 0xaa743341185124b22962001c⟩,
  ⟨205,4,[ew711,ew780,ew783,ew794,ew798],localHints 5 0x4b395f2b218c2c78af01ddbb9642b3965aba56a8a0e99ce 0xa6289c54960618cab000cd6ace709481204240a9016042f⟩,
  ⟨205,5,[ew711,ew769,ew780,ew783,ew794,ew796],localHints 5 0x134a5acb395927a4147c892f75e2bc4780eeddcb7a642b3965aba56a8a4e99ce 0x7c9e673e6fa19f37b400321cd39caf114c52c4b6514630be01204240ad216043509481⟩,
  ⟨205,4,[ew266,ew711,ew780,ew795,ew796],localHints 4 0x9692ce564a893d22e3e44964cb8d672cb574ad4e99ce 0xccd48a87224e18911431611f8b85454e001313⟩,
  ⟨205,4,[ew266,ew711,ew780,ew783,ew798],localHints 4 0x95f2b254431858f99eebdc78aef9672cb574ad4e99ce 0xdde42247667c14311a81b11f454e95001313⟩,
  ⟨205,5,[ew266,ew711,ew769,ew780,ew783,ew796],localHints 5 0x25acb39592a24f4828f9125f33dd7b8f15e23be59cb2d5d2b54588ace99ce 0x2529b9d372908550ce198d4118840b9e10b56148435098a1745c761c0031cd009425⟩,
  ⟨205,5,[ew711,ew742,ew780,ew783,ew795,ew796],localHints 5 0x4b59672b24f4828f9125f4be87ccf71ddb7464cb3965aba56a8ace99ce 0x2ba454ba4e995d2734632a12d39dd1718a62c0c2498000b9e1094810ad416043420424⟩,
  ⟨205,3,[ew711,ew741,ew780,ew782],decodeHints 0xe73e281073965ca87bb2a163ac794d29a541d3390720e74af3a6b2e059d3⟩
]
def nodesBlock34 : Array Node := #[
  ⟨205,4,[ew711,ew741,ew780,ew783,ew798],decodeHints 0x9512a20422f39cad6181ce39cef9909ce596b2d674b37bab3a169ce3a6add4e1d33a6f01dc9d3390720e74af3a6b3a059d3⟩,
  ⟨205,3,[ew284,ew491,ew711,ew780],localHints 4 0x12be544a67c4b3965ac757474ce71c8 0x1a71618892445152325969⟩,
  ⟨205,4,[ew491,ew711,ew780,ew783,ew798],localHints 5 0x259caf9590c5eebc077ceeddcb2159cb2d63aba46274ce71c8 0x66518a53042b404462084c488000c1e63b627704e120882⟩,
  ⟨205,4,[ew282,ew711,ew742,ew783,ew798],localHints 4 0x218c2c810fa5f13c878aef9672cb574ad4e99ce 0x99a445476675143118813113224abd005d1c18⟩,
  ⟨205,4,[ew711,ew742,ew780,ew782,ew798],decodeHints 0x9512a15aab55974fa18c338110c565ace5968bd674b37bab38e71ce3a6b2d5d1d33a6f99ee1d385874ce9caf57474ce9aba⟩,
  ⟨205,4,[ew284,ew711,ew742,ew780,ew798],localHints 4 0x9672be544a68670c6164087c4f75672cb5748c4e99ce 0x77ad2d5d00ccd1911e31134da8ab565f3131⟩,
  ⟨205,5,[ew711,ew742,ew780,ew783,ew798],localHints 6 0x2e6cb59672be564a88670c6164087baf21e03bb772e45902ce596ae95aa354688cd192304588a5121f23c674ce71cd 0x31d7183dc61d50b3cf48f35a74d68f3d275d69868a7db85861a7da24f3d075040f3c875d4184077df1985d07d045105068109d08e3cf39d3823c209f09661559f4c260281a6420c209a0a015e38438240208008e40e⟩,
  ⟨205,4,[ew711,ew741,ew780,ew783,ew796],decodeHints 0x2544a8959020e7487860738e73be64273965c498fab2d65cb3776b2d63ac73a72223d9d33a6f01dc9d3390720e74b53a6b2e049d3⟩,
  ⟨205,4,[ew284,ew711,ew742,ew780,ew796],localHints 5 0x4cf96b2ce544a68fb0c5f1be27c0f6d672cb574ad4e99ce 0x10d520ad5b400631a139d0f304292360d108882908e20461⟩,
  ⟨205,5,[ew711,ew742,ew780,ew783,ew796,ew798],localHints 5 0x267cb596723e4748a8fb1f229c4c8930c6043dd780eeddcb9159cb2d5d2b54708dce99ce 0x79866519b98b48432116739b76d8c7308f099cf761c00098a10d2410ad21a843828425⟩,
  ⟨205,5,[ew282,ew711,ew742,ew769,ew783,ew796],localHints 5 0x2564a893d1f224c087d2f89e43c577cb3965aba56a8cce99ce 0x2108b4ad1154a595af698e7418a62a02d704294842520481091b16c58c18cab000c80a429⟩,
  ⟨205,6,[ew711,ew742,ew769,ew780,ew783,ew796],localHints 6 0x25acb39592a25149e92120a3e449810f75e43c0776ee5c8b906f4d61a0320608b3965aba56a8e91ca3645c8b51522744c894fc9f33c874ce79ce 0x1f9e6a209a89e77e08198206279d88205679d37df3a8a177df4e8a1151152080d50c4604517d1528a0b7db46844850f4593d28209679258204a74927d22a8a097de4a84945004990144514884945220a70a38208e78428020a809d7dc7686827c2a47a420c20960a91a9094090451405402442404402482081090490⟩,
  ⟨205,5,[ew711,ew714,ew742,ew769,ew783,ew796],localHints 5 0x5309672b2544878b712618c087c4f01df3b96b0d1d933215a6b3965ac7574ad4e99ce 0x2b5b48548884f488139000d400843024a962f0bc04b1140601832b042e604471040101861⟩,
  ⟨205,5,[ew697,ew711,ew742,ew769,ew783,ew796],localHints 5 0x259cac95121e24c46863021f13dd780ee5ac32659cb2d63aba56a74ce71c8 0x273a447278c6d40e1089cf561ca530c51a084b508661880011e91a46aeab8661992708482⟩,
  ⟨205,5,[ew711,ew742,ew769,ew783,ew786,ew796],localHints 5 0x29ecac93d21e3e449863021f4bc5780ee5a3b2159cb2d63aba56aac8e99ce 0x20985690a41ce1c9e31b4c31b5a384e07001873b108294e30c221204240ad411086120424⟩,
  ⟨205,5,[ew334,ew711,ew769,ew783,ew794,ew796],localHints 5 0x134a59cac93d21e3e449862fa5eebc5780ee590ae759cb2d63aba56aac8e99ce 0x21381db0a42a71c9e3294e31b9030c221204240ad41108618520c002cd4a4c309024⟩
]
def nodesBlock35 : Array Node := #[
  ⟨205,5,[ew266,ew334,ew711,ew769,ew783,ew796],localHints 5 0x9672b25449e90f1f224c317ccf89eebdc78aef9bd32659cb2d63aba56aac8e99ce 0xad6d11ce031b9030c6410bd81108618da2b5297730c240923489da7294e30902400127⟩,
  ⟨205,6,[ew334,ew711,ew742,ew769,ew783,ew796],localHints 6 0x134a59cac95128a4f49091f21e3e449863021f4be27baf21e03b9722e41c7b7a6e8d61a3b26640c11672cb58eae95aab24808fd1f23d47889d019f43de74ce91ce 0x22b2bb64aedb2c8a490d4cd9e49a74e336434d88d86d82189436d351924aaca6a92446c4518912edb4a89f46d45964f44645334d0ac0a8924a2c9429020ad09e89d7ad70288208d30e14c38d3424c238438244208108e44e6a4915b2c56491bb2c4aeb988a226eb978a24c641b34d4d301b44020208338e1c209638e⟩,
  ⟨205,5,[ew707,ew711,ew742,ew769,ew783,ew796],localHints 5 0x259cac90f1f224c46863021f4bdc78aeedac32159cb2d63aba56aac8e99ce 0x1d1a447378c6d50e1089ceb420a530c919448e610421988759291a46ae4b9a368c0059c21⟩,
  ⟨205,5,[ew648,ew711,ew742,ew769,ew783,ew796],localHints 5 0x12ce564a890f1f22dc49863021f33e277cd619332159cb2d5d2b556474ce71c8 0x294ac0937908c490318042b40424304b0940adb14632180009615855d6758c4310e150442⟩,
  ⟨205,5,[ew347,ew711,ew742,ew769,ew783,ew796],localHints 5 0x9a52ce5649e90f1f224c31810f89e2bc0772e49c8b2159cb2d63aba56aac8e99ce 0x1f1ac47380c6e78e3489ced420a538c319042c58442184810922a8a6cfbbcc3001a709024⟩,
  ⟨205,4,[ew711,ew742,ew769,ew783,ew793],decodeHints 0x9512a20444956ab2dc8ab556b14d932b588d11a249ce39cef9909ce39cad5141ce3a7126561d33a6f01dc9d3564ac95a9d3390720e72ba⟩,
  ⟨205,5,[ew711,ew742,ew769,ew783,ew794,ew798],localHints 5 0x1736c14b395914e24c31810f15e03b9724c855d2b548a8a4e99ce 0xd3b46f6adb05908c8c98c72d8d7b54002d465304c0b4a1284250a501094a128425⟩,
  ⟨205,6,[ew711,ew742,ew769,ew783,ew794,ew796],localHints 6 0x306cd29672b24848f90f1f224c31810fa5e43c5780eeddcb91720e39bd374642c81822e95b0b2d5d2b5564919222434848fd1520e3d074ce71c1 0x168615d45d786159459f99fa218689a67e18544677d87cc40c9218e42a032130c24c39438e54e31230c7cc7a879e7da32831c8613e69a98617267144417180547df71471451370e38630c14e39c30c0a60a586196688284234834250209408d1cd09109d7db7446427c208c2cd38b34c30238235c3420c209c08d00d⟩,
  ⟨205,4,[ew329,ew711,ew742,ew783,ew796],localHints 5 0x12b25449b90f21624c31858f89f03be64cc8571ac756aac8e99ce 0x8c64d241a4220c413962124a2110021b1e319d430100408862⟩,
  ⟨205,5,[ew711,ew713,ew742,ew769,ew783,ew796],localHints 5 0x5309672b2544878b715e24c31810f89e03be6e8d1d93321640b3965aba56a920e99ce 0x2b5b447480c6e48c138800c400032822a8e2eb7bc6219c0602c31b042db84651840104881⟩,
  ⟨205,5,[ew703,ew711,ew742,ew769,ew783,ew796],localHints 5 0x259cac95121e24c46863021f13dd78aef9dcb2659cb2d63aba56a74ce71c8 0x273a447278c6d40e1089d4a61ca530c51a084e488661880011e91a46aeab8661996708482⟩,
  ⟨205,4,[ew711,ew742,ew771,ew783,ew798],localHints 5 0x2564a88670c6164087ccf75ee3c878aef9672cb574ad4e99ce 0x841841089173d8e2148731945000ae090610ad216842818423⟩,
  ⟨205,5,[ew711,ew742,ew769,ew771,ew783,ew796],localHints 5 0x9672b25449e8f9126043e67baf71e43c577cb3965aba56a92ce99ce 0x231939d2749b36ccae114b369463741c639d66000c8298a80b9e10b141484290948120424⟩,
  ⟨205,4,[ew266,ew711,ew742,ew795,ew798],localHints 4 0x160a24c31810f15df326574ad4e99ce 0x2249949455681931133131139494a878001313⟩,
  ⟨205,5,[ew266,ew711,ew742,ew769,ew795,ew796],localHints 5 0x4b39592a23e449810f15df3bb6e8c995d2b549a8ace99ce 0x739ec3306c2118f62929541461182c6842528425284a10958f62ceb5c1065980009425⟩,
  ⟨205,5,[ew266,ew711,ew742,ew769,ew783,ew798],localHints 5 0x12ce564a88930ce18c087ccf71e2bbe640ae95aa4d4968b0e99ce 0x10845e52b5c46be2f4a1324b44d0bcc10ad41098c1304267c5f1630ed1b40009826⟩
]
def nodesBlock36 : Array Node := #[
  ⟨205,6,[ew266,ew711,ew742,ew769,ew783,ew796],localHints 6 0xb93722c74b39592a24848f90f1f224c31810fa5f33e27b8f21e2bbe722e41bd3746b0d1d93320608ba56c2cb574ad55924f49c931252494808b50e9f13d274ce71c2 0x2faeab25aacaebba594e48ea259e83243a538e4ce8ac8222d53ac39d96546baed96576b7534dc758758b2c75040738e19041d38e0ab0a9965a6b9829420ac09e1617ac7c24c208e34f40d3ce3824023dd3c20c209d08f00f6a5956aeb5a595aaeb6188dbb2351041938e29041438e61805b7412420843cf2020973cf⟩,
  ⟨205,4,[ew327,ew711,ew742,ew783,ew796],decodeHints 0x9512a25640858f11a182c758eef990ac7565216162b2564f81dcab2564b1ce72b256b0c643ab556ac99f12b539cb1ce72c73a6ac95aab2⟩,
  ⟨205,5,[ew711,ew712,ew742,ew769,ew783,ew796],localHints 5 0x134a564a890f1722b44988d0c61840b810f89e03be772e4193321640b3965aba56a948e99ce 0x318cbc7790c6e48e738800c400032832aa51fa7e86219c0605436c842d584651840104081⟩,
  ⟨205,6,[ew42,ew711,ew742,ew769,ew783,ew796],localHints 6 0x1726e04b39592a25149091f22a43c7c8c515a24c46863021f4be2790f01dcb91720e39b5347680c99902f45b0b2d5d2b556494ce99ce 0x168e29268a48e358b5842c47e375f31712310458456451558a12410f3d868f68f8e36965879241d659a91a6861a110484619a10406306095e8237012c10640535924e44415810440c518314410118115b14168105b0456853cf6508d939658c9241d658e92424618c1042061901043cf01068034104c14508104d145⟩,
  ⟨205,4,[ew708,ew711,ew742,ew783,ew798],localHints 4 0xafb0c6043e97baf15dcb2659cb2d63aba56a74ce71c8 0xc68655611ab126c22d92001733e6edfee1a142⟩,
  ⟨205,5,[ew708,ew711,ew742,ew769,ew783,ew796],localHints 5 0x9672b224c46810fa5eebc5772d25932ce596b1d5d2b54aa74ce71c8 0x1f1944f119cee49e108842c684c6384519084f58847708000a2519466f53c8471d81604a2⟩,
  ⟨205,5,[ew649,ew711,ew742,ew769,ew783,ew796],localHints 5 0xa5f2ce564a890f12623431810f89e03be692d1d9332159cb2d5d2b556474ce71c8 0x294ac8938108e492319042c4042438452a884db08632080009ef2549f67d8c4590e1384a2⟩,
  ⟨205,5,[ew711,ew738,ew742,ew769,ew783,ew796],localHints 5 0x12ce564a890f20a3e44988d0c6043e67c4f71e43906e8d1d9332159cb2d5d2b556474ce71c8 0x318cd0979108f49273a043a40424b05945523a8e8c4590e1152a2141c218c8200025135a2⟩,
  ⟨205,4,[ew489,ew711,ew742,ew783,ew798],localHints 4 0xb050c6043e9780ef9dcb2659cb2d63aba56a74ce71c8 0xc68655611ad126422b92001433e6edfe714242⟩,
  ⟨205,5,[ew489,ew711,ew742,ew769,ew783,ew796],localHints 5 0x4b39591f224c46810fa5e03be772dd1932ce596b1d5d2b54b674ce71c8 0x1f19c4f119cee49e108842c784c6384519084d5884728800096719c68f53c8471d01288a2⟩,
  ⟨205,5,[ew711,ew742,ew783,ew795,ew798],localHints 5 0x1736c6d8589311a19c31810fa5f33dd7b8f21e2b9164cc81672ba56a96d2aa4d42474ce71c8 0x1923d2e7a4a8cbdf5294ef79c979bdf4aace940dec995937b864109829a253a486810cc2d235b38070114848bdd1240ae215048d2114408a21604e9c5c378a6240402480410a128⟩,
  ⟨205,6,[ew711,ew742,ew769,ew783,ew795,ew796],localHints 6 0x283cb39592423e45689311a043e97ccf75ee3c878ae45c737a68ec99903045b0b395d2b54ba9712d2584ae9391721440874ce71c8 0x168e34df7d48e355f7dd8dd95f7e58e375f7d446475675c45c45f7cf44b71f7d444c71631475d71471451205f7a08de81f7c18c104a04e50e39438124105d0571975dd68140105104e70e3853817010a30a27df8a38427c208808d50d3543421c209009875b60464274209c08d0cd35c34244234100238008104d38d⟩,
  ⟨205,4,[ew284,ew710,ew711,ew742,ew769],localHints 4 0x12ce544a68c51262343180af89672cb40a74ce71c8 0x155123720015668dd1b1cc448a99a1a2e2aded⟩,
  ⟨205,5,[ew710,ew711,ew742,ew769,ew783,ew798],localHints 5 0x134259cac8c512623433863021e03be772e4590b2059cb2d5d25f40c74ce71c8 0x493a4633e0e7c63208589084e708a561356210de200027a4aaeab9ea7a261984a2⟩,
  ⟨205,4,[ew651,ew711,ew742,ew769,ew782],localHints 4 0xa7d2a25344988d021f13dd59cb2d5d2b556474ce71c8 0x49a41e811471dde233420017ceae64f4bbc152⟩,
  ⟨205,5,[ew651,ew711,ew742,ew769,ew783,ew798],localHints 5 0x9672b25445c8b712619c31861021e03be772e4590b2059cae95aa6140e74ce71c8 0x15ab8852c22e8066f08589084e70d2c21356210e0200027949d775d10540e1384c2⟩
]
def nodesBlock37 : Array Node := #[
  ⟨205,4,[ew711,ew741,ew742,ew769,ew782],localHints 4 0xa7d2a25344988d052043e2596ae95aab245e74ce71c8 0x58951e911531ce9e75f5bbdde2445200162ca2⟩,
  ⟨205,5,[ew711,ew741,ew742,ew769,ew783,ew798],localHints 5 0x12ce564a88930ce18c30829021e03be772e4590b2059cae95aa6346074ce71c8 0x14a38852c64e886b00b1210c4619cdd675911544e1118c213562118c20002613de2⟩,
  ⟨205,4,[ew284,ew491,ew711,ew742,ew769],localHints 5 0x4b395129a24c4686303e074057c4b3965aba46274ce71c8 0x291844a40800090e75bcc1739e22956d631a1688826be0f⟩,
  ⟨205,5,[ew491,ew711,ew742,ew769,ew783,ew798],localHints 5 0x4b395912623433863021e03be772e4590b2059cb2d5d26546474ce71c8 0x493a4633e0e7c6410b1210bc61148a213562114a2000259ca8ea39ea7a0e1288a2⟩,
  ⟨205,5,[ew711,ew742,ew769,ew782,ew798],localHints 5 0x173ec6d85a7d4e659ca889311a19c31810fb9f33dd7b8e49672ba56a98d30a3441074ce71c8 0x56a8f9d1573c26783e16ac72f7c2b00ce4954933984c10bc38ad70f606a10d8298252448601114489cd0a40a621544e7b5d5589e2140481a11040ac240402480410a128⟩,
  ⟨205,5,[ew284,ew711,ew742,ew769,ew798],localHints 5 0x60ec1773e59ca894d12619c31810f89c92ce5749952fa3541274ce71c8 0x4d14c828260a21042501804330a188411016045079d2f3c2022884c11c673b0e2988e1009001042741d3272e108b18ba2d6c6466d8a10b085684442159cf110a273ac42⟩,
  ⟨205,5,[ew284,ew711,ew742,ew769,ew783,ew798],localHints 5 0xc1773ee6cac95112618c087d2f01df3b9722c85902ce57474ce71c8 0xf8496d6ce2d090810a4c10908110c621290210c62000237398c69da52048118862⟩,
  ⟨205,6,[ew711,ew742,ew769,ew783,ew798],localHints 6 0x2c2cb39592a224c468670c6043c878af01df3b9724e4590b2059cae95aa694d099d332644c49812ea4f48c8d90fa184147d4f51df3a6738e41c4 0x5139e66e19666e19e1a5296569a6956e2955622862618a2360d861622a224429646d79e46d79654029c2a4284231fa1d2df859a42a026026026178976172976028823c39c36d69656d69d6383943a43a0326085e220a1ca438436038836161d66168966036031960811435c11030820165d6⟩,
  ⟨205,5,[ew651,ew711,ew742,ew769,ew783,ew796],localHints 5 0x4b39592a243c5c8b712618c30810f89e03be772e459332159cb2d5d2b556474ce71c8 0x2d6bbc958908e490338042c4042438454b884d588632080009e5255df87e0c4510e1384a2⟩,
  ⟨205,5,[ew711,ew741,ew742,ew769,ew783,ew796],localHints 5 0x12ce564a891521e3e4498630c20a4087c4f01df3b9722c9990ace596ae95aab246e74ce71c8 0x318cc0b6994af514399042d48425186945e61a868e55950115ea213982210a20002614622⟩,
  ⟨205,5,[ew284,ew711,ew742,ew769,ew796],localHints 5 0x61fc3d83b05dcfb9541259ca894d24247c7d8ad12618c087c4f81c934759cae95aa3841674ce71c8 0x5e971a52296ae8b0dc2fa51fc806810e4275ace43856115272dce54a0ae212d461a8cb58b223040238041098e6661d5a52a8b3294ac4ac595916556ba9cec085873d421618d510aa633042⟩,
  ⟨205,6,[ew711,ew742,ew769,ew783,ew796,ew798],localHints 6 0x1636c2580a092ce4fc9e92123e4547d8f915a24c31810f21e2bc077cee5c9391720e39bd36a68ed0190b205b0b395d2b54da9b135a3941874ce71c8 0x1451d55474f2c76d26db45b3d249ba9b9aa9e63e56ce6d450889421451489489555c89b6cc9a62db6e29a205304a3ca29328118104e05e3e47a9801a4105b05999765b34198104c04a88a28428188108508940924f2424020a80a3a218cf7c23820a609a6d86a65826c20a20890c9262242302241002280081049289⟩,
  ⟨205,6,[ew348,ew711,ew742,ew769,ew783],localHints 6 0x18225acb39592a22b44988d0c6043e97c4f21e2bc077cee5c8b26642c8174ace596b1d5d2b55647d8f59e03a6738e41c5 0x38864839881739865038880888264235581335564f8828023822ca38c20a38c2cb3822028838033566543568128836433832073892c73892083832c318908114330110308200930945c81e45f65e45f81f45c65c44e45a45c20845f75b45c09b45c75c45f08245c85c45f0c345f85f45c0c3⟩,
  ⟨205,7,[ew711,ew742,ew769,ew783,ew796],localHints 6 0x12ce564a892123e43c7c8ad12623431810fa5f13c878af01df3b9720e39b534064cc85903045b0b3965ac7574ad55926f4dc9a92f2544a291d20a3b4468810ca0d3fa7dcf61e13a6738e41c6 0x8abd748b6bb46f6d7582bbae816516772bb14f24ac816b96716ad676ada946aadf756d96802bad42fd6d8efbae8c2d42702ac23e7da53a7ade702d8274265835a59831a659742582843d43873bae2f3d70803b83703d832a8ae6268da4703ac37435952176551d7596743643197081143681103082017697⟩,
  ⟨208,3,[ew134,ew578,ew613,ew630],localHints 4 0x4708df1021d3f57e4fbded2594ac720c6141 0x667c0950021037a33843b030⟩,
  ⟨208,4,[ew578,ew613,ew621,ew626,ew630],decodeHints 0x9bf125fac494ad126202564ac9c5e0a5688d11a24c707e6fcdfabe58989592ca562830ea1a141282ef1dc1412831bd2b141282720c6141⟩
]
def nodesBlock38 : Array Node := #[
  ⟨208,4,[ew134,ew578,ew613,ew615,ew627],localHints 5 0x23845889311a2043a868fd5f93ef7b4ae938a594ac720c6141 0x4bca9739f14213003160024e0008201bda31a5431a88330060⟩,
  ⟨208,5,[ew578,ew613,ew615,ew621,ew626,ew627],localHints 5 0x137e384588a5126234408750d1febfc7eafcdf2bc1778ee1cb2ba5729cd392594ac720c6141 0x356bd876a0c6660d362d9ed7b603ad6d9739edc0c8339e3804e4002d40020600210000820⟩,
  ⟨208,5,[ew134,ew474,ew578,ew613,ew621,ew627],localHints 5 0x238458893119febf57e6fc9f7be5626ae95ca734ac74ce4141 0xa7c54e73e294aa027c442518411362f8bc8a3a8a50010f8bc634316b309026210c⟩,
  ⟨208,6,[ew474,ew578,ew613,ew621,ew626,ew627],localHints 6 0x1666cb595a033926fc909051c22c45289311a203fd7f8fedfabf37e4f95ecbd3796f05cbb93714dc9a6341664c4d852ba572add3aa744ac74ce4141 0x169a59df7e79a059f7c38838df7e389d0df0c35836c55db5920ea0dc7de8627a17df7228a165871661c6598565a16da7030dc6db8430c288291f7e48a209f0825825595155930990820c321b1880c309b08d34108d08d71c3228a97dfa628907df2d65a8659a1658f6591030ce6db2830c96db34d1d170734d011080⟩,
  ⟨208,3,[ew134,ew511,ew578,ew629],localHints 4 0x21a3fe7eafc9f7ab94ac84cc6141 0x890556410364370203773⟩,
  ⟨208,4,[ew511,ew578,ew621,ew626,ew629],localHints 5 0x4df8991262343a868fd5f2bc1778ee15ca774ac84cc6141 0x20e5386e28c6440c0c580073000f101ad71549525e378c20⟩,
  ⟨208,4,[ew134,ew511,ew578,ew587,ew627],localHints 4 0x8e1126234408750d1ff3f57e4fbd5ca774ac84cc6141 0x7e470ba00950ddef6675103ec3375380203883⟩,
  ⟨208,5,[ew511,ew578,ew587,ew621,ew626,ew627],localHints 5 0x137e384698b114a24c468810ea1a3fd7f8fd5f63e5782ef1dc354572ae13ca784ac84cc6141 0xd56d51d663195633d4953b1c778c128800a4800d1000638294ae5cc732e3c0e0741c20⟩,
  ⟨208,5,[ew134,ew511,ew578,ew613,ew621,ew627],localHints 5 0x16da384498750d1febf57e4f95f23e07b4c4d5ca794ac74ce4141 0xb845708c0ab2ac807b80041c0128211845665c9a5101508c0632b0aa601205318a⟩,
  ⟨208,6,[ew511,ew578,ew613,ew621,ew626,ew627],localHints 6 0x175aea5d3a033926fc828e114a24c458810ea1a3fd7f8fd5f93ee7d8f95e43c1778ee1cbb93714dc9a6341664c4d6d2b94f69e92ca5642674ce4141 0x169a59e18679a25a18448c49218648df1211045846c765b59412a108861a638e9861223208688a165a869a2162096db2041086c51841008c08217a08dd02100058055a4d559201a00010061b5d810301b00d3413482003403218508e3a6184c8e32da68f596a1a68b59625b6ca10429b6ce10434d71120834d091000⟩,
  ⟨208,6,[ew571,ew578,ew613,ew621,ew626,ew627],localHints 6 0x168a8bd15a033926fc828e11622944988d1161d4347faff1fdbf57e6fc9f2bc8778ee1cbb9672adc9aa34c682c4d852da574ae52b2133a6720c6141 0x159a59e08279a156081a8e39208248e36a082455668a59a55592a90681f8a37e28201a31866176d55db6181951a269918a1866868888808c07a075e8dc0200005405184d455201800034035a68a2840060036c20c60406c02e38e9820a638d08203d5568618a1554f61834d1516853061896db24618e6db34d1d1000⟩,
  ⟨208,4,[ew134,ew569,ew578,ew613,ew627],localHints 4 0x9f520a384498810ea1a3f37e4fbd5cab74ac84ce9941 0x6fc60a9006107dc75610103cb33686402037e3⟩,
  ⟨208,5,[ew569,ew578,ew613,ew621,ew626,ew627],localHints 5 0x2f9cdf8e114a24c408750d1febfc7f6fd5f9be5782ef1dc38a6e4ae55ba7e4ac84ce9941 0x315b5475a0c6458eb7addad731e388c139000a4800510001082b7adf2c430e380cc608020⟩,
  ⟨208,4,[ew134,ew578,ew613,ew628],localHints 5 0x4708df1021d3fd7eafc9f7bda572add2ca563a6720c6141 0x3a92c8258a51e070400f535f04014001c0360867081802408b529707114421c8b62d67291845bcc40008f22c00⟩,
  ⟨208,5,[ew578,ew613,ew621,ew626,ew628],localHints 5 0x188b0ddbb9c937e3846f8b113224c468810ea1a3fd7eafcdf2bc8782ef1dc2b956ea012ca563a6720c6141 0x6ef4fad5fb7b6b526496ad6d9992a42349de1bcd593c445690cd215aa32843dd06ba0f7a1a8bdac8211162dc8406418acb19882a00340c7a98d481e001018b1f04202c0020038086808200⟩,
  ⟨208,4,[ew134,ew516,ew577,ew613,ew627],decodeHints 0x88d11a24ab92830ea1a141282720c61417e512637bf27defbdf92b87b45063546a8e0add592b256efcd2b14156efc95d2b7⟩
]
def nodesBlock39 : Array Node := #[
  ⟨208,5,[ew134,ew516,ew578,ew613,ew627],localHints 5 0x1872ef5b6b6b6d280c708b1126234458810ea1a3fd7eafc9f7bda72aae55ba825009f92ca563a6720c6141 0x156adf15bdacac2818052d2a6220b000a00e021a820801da76ed6f68eeb38d06b94d741dc52bba6380026099b5b38992c42288f83dea292047a1240009a23c0022c8f739eb791c4⟩,
  ⟨208,6,[ew516,ew578,ew613,ew621,ew626,ew627],localHints 6 0x5dcbb554aa8517a033926fc708b114a24c4688b1021d4347faff1fabf37caf21e0bbc770e5dcb3956e4dc1b2b54698d0589ada574ae55ba835029fd2ca563a6720c6141 0x1baa9ae596baa66e5944a04c25970a221251046c4bcd22e6d912e10a9649e89279652a828a75c7db71f75d29b2a732728410a3459c4100a008e5863a200250006c069d61a6d701d01040940410040000a0037c20ca0407c0390392965c101d596551d7516dbbdd7546dbb1079610419f7d028a3df7d328ab502d6000⟩,
  ⟨208,4,[ew134,ew578,ew613,ew616,ew627],localHints 4 0x120a3845889311a203f57e4fbd5d2b95389652b141 0x7bd7aab4667cdbdb00454c1b91e11718215113⟩,
  ⟨208,5,[ew578,ew613,ew616,ew621,ew626,ew627],localHints 5 0x28ccdf8e11622944988d101febfc7eaf95e0b656a8ae95ca9c50a9652b141 0x2908c03070423486709c1485542c09def814aa59641105a52ca709c14b5182609000298b2⟩,
  ⟨208,3,[ew134,ew578,ew614,ew629],decodeHints 0x1f7bef7e563ca0c3a868504a09c83185052cbf27e6fc92b2565745050b141⟩,
  ⟨208,4,[ew134,ew578,ew613,ew629],localHints 5 0x623b716da384408750e61a3f57e4fbd5d2874ee9652b2133a6720c6141 0x9ad4e8a9cb5ce31044095bd316816001c0370874081c02c4ac5ad91815652c8ac73188315c562525000a923000⟩,
  ⟨208,5,[ew578,ew613,ew621,ew626,ew629],localHints 5 0xc358670ad799e73926fc708b113224c468810ea1a3f57caf21e0bbc770e4d5d2884f09652b2133a6720c6141 0x7eb30ad61a83eb52e0b6ad6d8996a52bcbee23ef697e55569bc5375aab18bc21b7bf7085defbdadb2977635ca506009ac938882a003c0e831cf5820001409b2525202c001c03d887d08360⟩,
  ⟨208,4,[ew134,ew578,ew587,ew614,ew627],decodeHints 0x88d11a24e107e512543bf27defbca0c3a868504a09c8318504a0bf25725052cc498951252b2564b2fc9f9bf25745050b141⟩,
  ⟨208,5,[ew134,ew578,ew587,ew613,ew627],localHints 5 0x30860fb716da94d018e116224c4688b1021d4347eafc9f7b95574a29442854f29652b2133a6720c6141 0x3b5a5af4b56bdbddda76eb5ee92eabb3a6bacd05c13ac677802a001c03b087c082c00680b73968581c02dcb8ad717916a52e8afb3dea316c52b0af739ec795c57ad65000ab23c00⟩,
  ⟨208,6,[ew578,ew587,ew613,ew621,ew626,ew627],localHints 6 0x5f0b736ca94527a1d406774e49bf1c22c45289311a22c408750d1fe3f57caf21e0bbc770e5dcb395726e29b934c682c4d6d2ba572a2d44a864f49652b2133a6720c6141 0x1ba27aa38eaa246e38c5985b638ed9a01631456c5b0e2af6d916f16d8e29668a58e3b669a571ca5b6e971c95b6e54654451514463d13d38e3b512558e351c7126dbb1c7146dbc11756145b912d694b0260218df8667808c001b01a71869b5c070000500c38c3051003400070039420eb04094001100c40c308300440⟩,
  ⟨208,6,[ew477,ew578,ew613,ew621,ew626,ew627],localHints 6 0x2f85eebab59e80cee9c937e414708b114a24c4688b0ea1a3fc7f6fd5f93ee7caf21de3b872ee59cab726a8d31a0b13614be96d2ba572add4e2563a6720c6141 0x179e6a618699e25e185c9249618659247218655d970c65c5d796a96d8608e4823861b6492369aa175e869a8d75cc31b41c72342302401f85e7e474084001701669559750068000900870620c1407000090038c20eb0408c036492d861b649128614575ec69ab175d169a4101137044101d38c729860f00039860b000⟩,
  ⟨208,5,[ew120,ew134,ew578,ew613,ew621,ew627],localHints 5 0x2a94828e116224c468750d1febf57e6fc9f7be57c8f81ed2ba572720c6141 0x2a33542111a52a901ee000c50004104e338d14362d6c01e719c6aa1b46d20108⟩,
  ⟨208,5,[ew134,ew578,ew579,ew613,ew621,ew627],localHints 5 0x177ada4708df16224c467fafd5f93ef7caf91caaba572ae12b141 0x96c12c63468425d06c1a54c92358d6f6c1b14912210d6001db06842358cea390e6⟩,
  ⟨208,4,[ew134,ew578,ew611,ew621,ew627],decodeHints 0x1f94498e0fca23446892ae5f7bef7e5160a0c3a868504a0be07b4504a09c8318505f2c498e11252b256572ff5f9bf38f4505f2141⟩,
  ⟨208,5,[ew110,ew134,ew578,ew613,ew621,ew627],localHints 5 0x5cbb6768a7a4708b11262343a868ff5fabf27def95f03da5d8ae95ca904ac720c6141 0x3254646322ad6c9820f001280004102a5490c6571555503123cacc216e5301aa⟩,
  ⟨208,4,[ew134,ew578,ew617,ew621,ew627],localHints 4 0x9051c22c44988d0fdfebf57e6fc9f7be3574ae4c6141 0x6ce6bbc2556d1ae114310019ececf628773131⟩
]
def nodesBlock40 : Array Node := #[
  ⟨208,5,[ew134,ew577,ew578,ew613,ew621,ew627],localHints 5 0xbbd72ed9cf49051c237c58893119febf57e6fc9f7be572abb95d2b9570a4941141 0xa7c94e73c894aa117c9e151543191b6799e755d5520880049f27cd4462d742b108⟩,
  ⟨208,5,[ew126,ew134,ew578,ew613,ew621,ew627],localHints 5 0xb9759e3845889311a1d4347fafd5f9bf27def95f23e07b4bb55d2b94ac720c6141 0x327564a53aad6ca0230001070004102a7598c6a7b4a0482f334ecc210a0281ca⟩,
  ⟨208,5,[ew134,ew578,ew613,ew614,ew621,ew627],localHints 5 0x5cba5320a384498750d1febf57e6fc9f2be07b4e55772ba572a28e9941 0xa845502c28a9a8d08c06a1a84d181ee001070002100021046118494948d8b20080⟩,
  ⟨208,4,[ew103,ew578,ew609,ew621,ew627],decodeHints 0x7e5126383f288d11a24c707defbdf94582830ea1a141282ac94c941282720c6141573126384494ac959f9bf38f45055c141⟩,
  ⟨208,5,[ew103,ew134,ew578,ew613,ew621,ew627],localHints 5 0x2dcc828f51c22c44988d0ea1a3fd7eafc9f7be57c0f695d2b952e720c6141 0x2a1253df09252a881cd000e60004104a12851435b0a028250942aa2126098108⟩,
  ⟨208,5,[ew134,ew578,ew609,ew613,ew621,ew627],localHints 5 0xb6d4a6384498750d1febf57e4f95f23e07b4e555d2b952e958e9941 0xb845708c08b22e708c22b92ccd201ee00107000210002102a11808432298a28120⟩,
  ⟨208,6,[ew134,ew578,ew613,ew621,ew627],localHints 6 0xb976ce80c708b1126234458750d1febf57e6fc9f7be57c8f81ed395626ae95ca9a530a594aa94522a3d4728b5069ed3aa563a6720c6141 0x9da91a9e78a29e79249da89a9d18a19e39219e38a29d19114e36994d14d94d169a4e32239c09009e089f9e091e9c08804c01c04d26964d24d54c06801804401437429834419807409d89189e58a29e59249d88a25145045186844184513dc75c39c45b35875b31c4922d800029849725c000⟩,
  ⟨208,7,[ew578,ew613,ew621,ew626,ew627],localHints 6 0x280ce49bf20a384588a5126234458810ea1a3fd7f8fedfabf37e4f95e43c1778ee1cab4c682cc989aba572add4da8d518a113ea7c4ec9652b2133a6720c6141 0x4dab2b4ed9a64edb274da9a64c5a454ea9a64eaa634c598548568549f35b55f6985455454cf9a54e8a654e89a64cfa4f48f75c4a069c4a075d48f68f3287de44f14544f7c62e81454c0a404e49a24e4a614c09804806804997574996964807402801404507ce4501442407c02003c01c38025033c1500800⟩,
  ⟨210,5,[ew400,ew405,ew443,ew453,ew456,ew459],localHints 5 0x177a75ca992d24e3ec738e11a9e6bac732e55bbb716d8da1a832659eb3963ac6588ae95cab2 0x627499a7599a0b3067608728094a60ca5310a2a108d70002764df3d41d018d2168482⟩,
  ⟨210,5,[ew405,ew443,ew453,ew454,ew456,ew459],localHints 5 0x5a29d739254c9992d24e39c70786f05d639972adddb8b50652c9967ace58cb115d2b9 0x5611841306370d58a16109c71104084800b98080014011410a406d7b4610887301403⟩,
  ⟨210,5,[ew315,ew405,ew443,ew453,ew456,ew459],localHints 5 0x4eb9c92a64cc938fb1ce383cd786eb1b632659eb3963ac6588af55d2b9 0x49ae699af69949301b000288014a60362d2296a2088601c046cdb35314c18c0701c21⟩,
  ⟨210,5,[ew365,ew405,ew443,ew453,ew456,ew459],localHints 5 0x4eb9c92a649c738e11a9e6bc1758da194b2659eb39632c457aae95cab2 0x49f0791f321189205f108688084870b9cf109aa10c82000279be6f6adab310e1384a2⟩,
  ⟨210,6,[ew405,ew443,ew453,ew456,ew459],localHints 6 0x4ee9d7392634ac95328e514938fb1ea39c708d4f35e43c5786f05d639b734e65cab94702de9bbb716d0d65a8343652c99872cf59cb1d632c457aae95cab2542a814fa9e 0x71db2b71c9246dbb256dd924688b886a9924429ba740890864888866075e66088f648748605b4562a92462ab686059055c57455f05ef5b074e5855855452ca54c20a34c2cb345205406923426ba3526924506b864867464a189f4a17534868860c62070892c70492080062c6349144346304446145449309⟩,
  ⟨213,5,[ew180,ew258,ew297,ew304,ew306],localHints 5 0x9451fe3bc738b115a2945188b1122144186f0a61442083d031febfc7f2fbdf73e97c0f39e43c5778d4d7dadd 0x11e4773cefa48ca09925bd4b6624f108f27d08fbd84410a12df35b8665c94a83a5674a1055ad241974329089d25b9c6c18de72d0376b5350a6ad7b421ba6c084869cd21042334a5⟩,
  ⟨213,5,[ew258,ew286,ew297,ew301,ew304,ew306],localHints 5 0x8ff1ce2b4528a310a20c378530a21041e816ff5fcbef7dcfa5ec3d679cf21e3bc5 0x1acf352f4b99264822e000cc054139d148424ca6b5440040294046499271004b11462⟩,
  ⟨213,5,[ew188,ew258,ew286,ew297,ew304,ew306],localHints 5 0x12123fc738cf15a294518830a61442083cff5fcbef7dcfa5f03d6790f1de2bbc 0x1a8e305ed084cb0c211521093102209e33894a6480273aac78d635599669058a62863⟩
]
def nodesBlock41 : Array Node := #[
  ⟨213,5,[ew258,ew286,ew297,ew304,ew305,ew306],localHints 5 0x9452123fc738cf1622b4528a310614c28827009febfa7f2fb9f5be97acf21e3bc5 0x56158128d21c80730110022025c0f7c1324a64a214830040684e02110c802c06326c6⟩,
  ⟨213,5,[ew191,ew258,ew286,ew297,ew304,ew306],localHints 5 0x25147f8e71622b4528a310a20c378530a2013fd7f2fb9f5be97c0f61eb3ce790f1de2bbc 0x22ef4062e085190ce74635094142208e5019d030003519883c53145a321c859665943⟩,
  ⟨213,5,[ew258,ew286,ew297,ew304,ew311],localHints 5 0xb7f5aa514808ff1fa33c588ad14a28c5089f0e21bc23841079febfc7f2fbdf4bd77acf21e3bc571ad85aeafb 0x17b5a6c94ed2bb2c369936425881dec8e27529eb984491b6ae075c5acdf370b5352a6ad784a5a83bc847a0ad21042346c68a5395af294c56bc9091bc224266f48823c6cb9fd45b1⟩,
  ⟨213,5,[ew193,ew258,ew286,ew297,ew304],localHints 6 0x5f5a5b28a3fc588ad14a28c4f86f0ba1041e7faff1fcbef7dcfa5f03d97b0f5deb3ce790f1de2bbc710d85aeafb 0x15415e38e7944853857114133904d145c38e4ca25514554a1931451ce34f44d3ce3874513c51076c41c514f6cf1c01cc4cb31f2074c768269d38e74259a38e75b61a14569b69d14581c65a4d969c6834d30425da1c7⟩,
  ⟨213,5,[ew101,ew258,ew286,ew297,ew304,ew306],localHints 5 0x128a3fc738b114a28c4286f0a60fc1e821031febf97defb9f4be07b0f39e43c5 0x168e2cab2aaec58c64939d054b5490c1e1210a83042608c4195655614009a66909826⟩,
  ⟨213,5,[ew136,ew258,ew286,ew297,ew304,ew306],localHints 5 0x4a28ff162294518851061bc2884107a0ec11821025febee7d2f61eb3ce790f1de2bbc 0x3ab7706500adc1a52a96b5d6284411ce231b1430002819883bd6f539f014bd2f40d03⟩,
  ⟨213,6,[ew258,ew286,ew297,ew304,ew306],localHints 6 0x9451fe3bc738b115a2945188b1122144186f0a61442083cff5fe3f97defb9f4be07b2f61ebbd679cf21e3bc5778e69cc397700de5a9b3764ac497daab554aa5542a754ca95522a3 0x49dc9d4b1b702f1ca631db5d314b542eaca846ab65454c942148d41f375d4338e1414754322b6c2ef2ac2efb6d3222a23ef81f3e275f2a28202af75d3a26583a45142a46552a25143161962ebb692eb167316b5611675c25e81c0de75d25682009e513256b9305651425eb9e29601629b89a35b357356896⟩,
  ⟨214,8,[ew955,ew961,ew1045,ew1052,ew1057,ew1062,ew1063],localHints 7 0x5e1a6b4d299d32a6349291d22a434828fd1ea3b46e8d50296b2c6564a78e116224c4888b1121f43b869091febf97eafcdf83e5790f15dfbbd770edddabb4764eb5d5ba874ae8dd13a1740e7dceb9c63cb3d672cb594b21622bb574ae55a9d33a0738e518c29251ca1941 0x96a1cb896e9ab894e9cb992a1ab59241b9094f1ab594f1bb79241a908e4142990b1d2990b14288e41d109205a8194c9bb094c9aae9205b818c063018c994249099f138e054012c048012e3560e8a348108a056018629ab486d9bb488d9ab58829b8a82295aa82b542a84b55ab842940a2cd880f2e29e8f802881080da0367e283057e480817c483027c28081920db8394cdab194cdbaf920da838e0d403909d5a5909d4238e0d583380ce0338708102e5ca0c7cec0807c0c8807c0c0817cec8917a0c5037a209079820504980c9039269bb7946dab5946dbb79285ab58e6142890655ab90654288e815ab3870e0996888092c7c68d2c580812cf868d8a7c0812c7850a2c749122c5450a80789123870e0b9688183⟩,
  ⟨214,8,[ew961,ew1045,ew1052,ew1057,ew1058,ew1062,ew1063],localHints 7 0x1696ba573ae55c6b855dab956ead559ab155eab554aa72c6564a78f51de3846f8d71622b4498911121dc247fafd5f9bee7d2f95f23e178aef5dbbb5768ec9d6bab750e95d1ba2742e81cf39c63cb3d672cb58cb1161abe576ae95cab856aacd2b1ce394524a3943 0x9299cb892e983890e9cb98e998308e65ab590698309081ab58e658308a5d3268c60b188c7d3268a5e2978e1dab390d983390d9ab58e1d8078a1d3248c9dd248c9d3268a1dd07366cd90921d0878e0180090b9aad90b982c8e01a808802200888d3228c8de138a013002cc4f312c00b008600f002cc4ab12c01e002c3838c863a1858600380822582f82c9aaf84c98308425a897e255297ead32980ad52a80253092cc8eb22c24e097c24e892cc9db22cc83862c253867c243877cc93a77a242037a48000784820178240008e29ab490dd83090ddab58e298308a293258ca15258ca13268a2950a366cd829229082366c3873628d8a2c58a0b7828000783c88d783c000782888a763c48876289089428489943c90f⟩,
  ⟨214,8,[ew403,ew961,ew1045,ew1052,ew1057,ew1062,ew1063],localHints 7 0x171ee35c5b8970ed6dacb576aad4da8b4f69ad25a3ae155698d029632b253c7a8e11be2c4498911121dc247fafe5fabf37e0fb9f2be478aef5dbbb5768ec9d6bab752ea1d33a5746e89d0ba073cc7967ace596b29642c6588b0d5d2b9570ad55a1ce394524a3943 0x9495b3594dd83592ddb369095830903d98f92e183092e19b3903d80f8c3d2a78ea9ba78ea92a58c3db8f900180092b99ad92b982c90019808a022808a8d2a28e8de928c012802800780282d50d882c78f8801500842182f84c59af86c5830862198880214a880ad2a882ad4a9822128828c478e2820a0e7e2078f7ec5fb17c202037c440007a442017a2000090259b292d183092d19b390258308c252a48e994a48e992a58c254893468d053424d09346878f7a240007a3080a7a300007a24809783040778248877424408743088c345db3634818303461b3634698303455bb7347d2a53459bb7346d2a534ecd069484786344c000887858b3478000346858b3464d197e744083474d1d347040834e4d029484482⟩,
  ⟨214,8,[ew866,ew961,ew1045,ew1052,ew1057,ew1062,ew1063],localHints 7 0x5ffbfd7f6fe5fbbd37a2f3de6bcb792f1de2bc177eb8531a392d658cac94f1de3846b8b1126244458890fa1dc34848ff5fabf37d2f95f0bc878aefddebb876eed5da3b275aeadd4ba874ce95d1ba2742e81cfb1e59eb3965ac457cae95cab5568acd2b1d33a0738e518c29251ca1941 0xa0a9e3ba0f5b3b9ef5e3c9ca9b369c31cb89ee9b389ee9cb99c31b0c98315299aadea99aad52a9831e8c9c05b019ecdcb19ecdb2f9c05c819606581969d5259a9e19498055012a04a812c4060f944250994046019035b3590ddcb592ddb369235c8d8c356ac8cb952c8eb96ad8e3550d2adc60a2c3558a8a3460c8add5ab8834305884c081864c30286340819c0dc839ed1b329ed1cb09c0db03980d5039aa16a69aa1524980d6833870e0b387060c380ce0386f8080860c900860c08186f8912840c68384209877e206847e0c9833864e193871b363868e1a3889b36385d6ad387552a38616ad388552a3900e11a08c60c38809123870081390c9129480081387c993387868d386c9938a7c68d3904e0ea08c183⟩,
  ⟨214,9,[ew961,ew1045,ew1052,ew1057,ew1062,ew1063],localHints 7 0x12c6564a78ef1c235c5889312222c4487d0ee1a4247fafd5f9be97caf85e43c577eef5dc3b6766ec9d8bb075eeb9d6baa74ce95d1ba2742e79ceb1e59eb3965ac457cae95cab5568acd582af55cab52b1d33a0738e518c29251ca1941 0x50be0c05109dc03d0a0c13abddbb3a41f3d3cfddbd3cfdf3e3a41d9036417ae38c212e38c17af36421103a05d813ce1f363ce1db43a05f014e053814eb17aa38b0d1836057813404a8134508134c50a894c048014845dba48f1f3a4af1dbb4a45f11444593144cd7b146cd932464579132f080e324580e424481042f18304044305405c081345c30234440813a0df033ce5db73ce5f353a0dd83360d78338b592b38b57a9360d9031a0c80f1848a8f1648810140ca833448080340cb00340c0813448b12320c8833220b873e208843e0cb83⟩
]

def nodesGet (i : Nat) : Option Node :=
  if i < 336 then
    if i < 160 then
      if i < 80 then
        if i < 32 then
          if i < 16 then
            nodesBlock0[(i-0)]?
          else
            nodesBlock1[(i-16)]?
        else
          if i < 48 then
            nodesBlock2[(i-32)]?
          else
            if i < 64 then
              nodesBlock3[(i-48)]?
            else
              nodesBlock4[(i-64)]?
      else
        if i < 112 then
          if i < 96 then
            nodesBlock5[(i-80)]?
          else
            nodesBlock6[(i-96)]?
        else
          if i < 128 then
            nodesBlock7[(i-112)]?
          else
            if i < 144 then
              nodesBlock8[(i-128)]?
            else
              nodesBlock9[(i-144)]?
    else
      if i < 240 then
        if i < 192 then
          if i < 176 then
            nodesBlock10[(i-160)]?
          else
            nodesBlock11[(i-176)]?
        else
          if i < 208 then
            nodesBlock12[(i-192)]?
          else
            if i < 224 then
              nodesBlock13[(i-208)]?
            else
              nodesBlock14[(i-224)]?
      else
        if i < 288 then
          if i < 256 then
            nodesBlock15[(i-240)]?
          else
            if i < 272 then
              nodesBlock16[(i-256)]?
            else
              nodesBlock17[(i-272)]?
        else
          if i < 304 then
            nodesBlock18[(i-288)]?
          else
            if i < 320 then
              nodesBlock19[(i-304)]?
            else
              nodesBlock20[(i-320)]?
  else
    if i < 496 then
      if i < 416 then
        if i < 368 then
          if i < 352 then
            nodesBlock21[(i-336)]?
          else
            nodesBlock22[(i-352)]?
        else
          if i < 384 then
            nodesBlock23[(i-368)]?
          else
            if i < 400 then
              nodesBlock24[(i-384)]?
            else
              nodesBlock25[(i-400)]?
      else
        if i < 448 then
          if i < 432 then
            nodesBlock26[(i-416)]?
          else
            nodesBlock27[(i-432)]?
        else
          if i < 464 then
            nodesBlock28[(i-448)]?
          else
            if i < 480 then
              nodesBlock29[(i-464)]?
            else
              nodesBlock30[(i-480)]?
    else
      if i < 576 then
        if i < 528 then
          if i < 512 then
            nodesBlock31[(i-496)]?
          else
            nodesBlock32[(i-512)]?
        else
          if i < 544 then
            nodesBlock33[(i-528)]?
          else
            if i < 560 then
              nodesBlock34[(i-544)]?
            else
              nodesBlock35[(i-560)]?
      else
        if i < 624 then
          if i < 592 then
            nodesBlock36[(i-576)]?
          else
            if i < 608 then
              nodesBlock37[(i-592)]?
            else
              nodesBlock38[(i-608)]?
        else
          if i < 640 then
            nodesBlock39[(i-624)]?
          else
            if i < 656 then
              nodesBlock40[(i-640)]?
            else
              nodesBlock41[(i-656)]?

def fastViews : QFast.Table View := ⟨215,viewsGet⟩
def fastNodes : QFast.Table Node := ⟨668,nodesGet⟩

def aliasMap1 : Array Nat := #[0,18,0,0,0,0,0,0,0,19,0,0,0,0,0,0,0,22,0,0,0,0,0,0,0,23,0,0,0,0,0,0,0,50,0,0,0,0,0,0,0,51,0,0,0,0,0,0,0,54,0,0,0,0,0,0,0,55,0,0,0,0,0,0]
def aliasMap2 : Array Nat := #[0,2,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,14,0,0,0,0,0,0,0,15,0,0,0,0,0,0]
def aliasMap3 : Array Nat := #[0,8,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,13,0,0,0,0,0,0,0,14,0,0,0,0,0,0,0,15,0,0,0,0,0,0]
def aliasMap4 : Array Nat := #[0,2,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,14,0,0,0,0,0,0,0,50,0,0,0,0,0,0,0,54,0,0,0,0,0,0,0,58,0,0,0,0,0,0,0,62,0,0,0,0,0,0]
def aliasMap5 : Array Nat := #[0,0,0,0,0,0,18,0,0,0,34,0,0,0,0,0,0,0,0,0,0,0,22,0,0,0,38,0,0,0,0,0,0,0,0,0,0,0,26,0,0,0,42,0,0,0,0,0,0,0,0,0,0,0,30,0,0,0,46,0,0,0,0,0]
def aliasMap6 : Array Nat := #[0,3,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,19,0,0,0,0,0,0,0,25,0,0,0,0,0,0,0,35,0,0,0,0,0,0,0,41,0,0,0,0,0,0,0,51,0,0,0,0,0,0,0,57,0,0,0,0,0,0]
def aliasMap7 : Array Nat := #[0,1,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,19,0,0,0,0,0,0,0,27,0,0,0,0,0,0,0,33,0,0,0,0,0,0,0,41,0,0,0,0,0,0,0,51,0,0,0,0,0,0,0,59,0,0,0,0,0,0]
def aliasMap8 : Array Nat := #[0,2,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,18,0,0,0,0,0,0,0,26,0,0,0,0,0,0,0,35,0,0,0,0,0,0,0,43,0,0,0,0,0,0,0,51,0,0,0,0,0,0,0,59,0,0,0,0,0,0]
def aliasMap9 : Array Nat := #[0,27,0,0,0,0,0,0,0,26,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,51,0,0,0,0,0,0,0,50,0,0,0,0,0,0,0,35,0,0,0,0,0,0,0,34,0,0,0,0,0,0]
def aliasMap10 : Array Nat := #[0,2,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,50,0,0,0,0,0,0,0,51,0,0,0,0,0,0,0,58,0,0,0,0,0,0,0,59,0,0,0,0,0,0]
def aliasMap11 : Array Nat := #[0,2,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,19,0,0,0,0,0,0,0,23,0,0,0,0,0,0,0,34,0,0,0,0,0,0,0,38,0,0,0,0,0,0,0,51,0,0,0,0,0,0,0,55,0,0,0,0,0,0]
def aliasMap12 : Array Nat := #[0,18,0,0,0,0,0,0,0,19,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,50,0,0,0,0,0,0,0,51,0,0,0,0,0,0,0,38,0,0,0,0,0,0,0,39,0,0,0,0,0,0]
def aliasMap13 : Array Nat := #[0,2,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,50,0,0,0,0,0,0,0,51,0,0,0,0,0,0,0,54,0,0,0,0,0,0,0,55,0,0,0,0,0,0]
def aliasMap14 : Array Nat := #[0,2,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,42,0,0,0,0,0,0,0,43,0,0,0,0,0,0,0,46,0,0,0,0,0,0,0,47,0,0,0,0,0,0]
def aliasMap15 : Array Nat := #[0,2,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,14,0,0,0,0,0,0,0,19,0,0,0,0,0,0,0,23,0,0,0,0,0,0,0,27,0,0,0,0,0,0,0,31,0,0,0,0,0,0]
def aliasMap16 : Array Nat := #[0,2,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,22,0,0,0,0,0,0,0,23,0,0,0,0,0,0,0,30,0,0,0,0,0,0,0,31,0,0,0,0,0,0]
def aliasMap17 : Array Nat := #[0,27,0,0,0,0,0,0,0,25,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,58,0,0,0,0,0,0,0,56,0,0,0,0,0,0,0,42,0,0,0,0,0,0,0,40,0,0,0,0,0,0]
def aliasMap18 : Array Nat := #[0,8,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,25,0,0,0,0,0,0,0,42,0,0,0,0,0,0,0,43,0,0,0,0,0,0,0,58,0,0,0,0,0,0,0,59,0,0,0,0,0,0]
def aliasMap19 : Array Nat := #[0,8,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,56,0,0,0,0,0,0,0,57,0,0,0,0,0,0,0,58,0,0,0,0,0,0,0,59,0,0,0,0,0,0]
def aliasMap20 : Array Nat := #[0,34,0,0,0,0,0,0,0,33,0,0,0,0,0,0,0,42,0,0,0,0,0,0,0,41,0,0,0,0,0,0,0,50,0,0,0,0,0,0,0,49,0,0,0,0,0,0,0,58,0,0,0,0,0,0,0,57,0,0,0,0,0,0]
def aliasMap21 : Array Nat := #[0,32,0,0,0,0,0,0,0,33,0,0,0,0,0,0,0,40,0,0,0,0,0,0,0,41,0,0,0,0,0,0,0,50,0,0,0,0,0,0,0,51,0,0,0,0,0,0,0,58,0,0,0,0,0,0,0,59,0,0,0,0,0,0]
def aliasMap22 : Array Nat := #[0,18,0,0,0,0,0,0,0,17,0,0,0,0,0,0,0,22,0,0,0,0,0,0,0,21,0,0,0,0,0,0,0,50,0,0,0,0,0,0,0,49,0,0,0,0,0,0,0,54,0,0,0,0,0,0,0,53,0,0,0,0,0,0]
def aliasMap23 : Array Nat := #[0,16,0,0,0,0,0,0,0,17,0,0,0,0,0,0,0,22,0,0,0,0,0,0,0,23,0,0,0,0,0,0,0,48,0,0,0,0,0,0,0,49,0,0,0,0,0,0,0,54,0,0,0,0,0,0,0,55,0,0,0,0,0,0]
def aliasMap24 : Array Nat := #[0,32,0,0,0,0,0,0,0,33,0,0,0,0,0,0,0,36,0,0,0,0,0,0,0,37,0,0,0,0,0,0,0,50,0,0,0,0,0,0,0,51,0,0,0,0,0,0,0,54,0,0,0,0,0,0,0,55,0,0,0,0,0,0]
def aliasMap25 : Array Nat := #[0,0,0,0,0,0,34,0,0,0,48,0,0,0,0,0,0,0,0,0,0,0,35,0,0,0,49,0,0,0,0,0,0,0,0,0,0,0,38,0,0,0,52,0,0,0,0,0,0,0,0,0,0,0,39,0,0,0,53,0,0,0,0,0]
def aliasMap26 : Array Nat := #[0,32,0,0,0,0,0,0,0,33,0,0,0,0,0,0,0,36,0,0,0,0,0,0,0,37,0,0,0,0,0,0,0,42,0,0,0,0,0,0,0,43,0,0,0,0,0,0,0,46,0,0,0,0,0,0,0,47,0,0,0,0,0,0]
def aliasMap27 : Array Nat := #[0,0,0,0,0,0,34,0,0,0,40,0,0,0,0,0,0,0,0,0,0,0,35,0,0,0,41,0,0,0,0,0,0,0,0,0,0,0,38,0,0,0,44,0,0,0,0,0,0,0,0,0,0,0,39,0,0,0,45,0,0,0,0,0]
def aliasMap28 : Array Nat := #[0,16,0,0,0,0,0,0,0,17,0,0,0,0,0,0,0,22,0,0,0,0,0,0,0,23,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,25,0,0,0,0,0,0,0,30,0,0,0,0,0,0,0,31,0,0,0,0,0,0]
def aliasMap29 : Array Nat := #[0,0,0,0,0,0,18,0,0,0,20,0,0,0,0,0,0,0,0,0,0,0,19,0,0,0,21,0,0,0,0,0,0,0,0,0,0,0,26,0,0,0,28,0,0,0,0,0,0,0,0,0,0,0,27,0,0,0,29,0,0,0,0,0]
def aliasMap30 : Array Nat := #[0,0,0,0,16,0,18,0,32,0,34,0,0,0,0,0,0,0,0,0,20,0,22,0,36,0,38,0,0,0,0,0,0,0,0,0,24,0,26,0,40,0,42,0,0,0,0,0,0,0,0,0,28,0,30,0,44,0,46,0,0,0,0,0]
def aliasMap31 : Array Nat := #[61,0,57,0,53,0,49,0,45,0,41,0,37,0,33,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,29,0,25,0,21,0,17,0,13,0,9,0,5,0,1,0]
def aliasMap32 : Array Nat := #[63,0,57,0,55,0,49,0,47,0,41,0,39,0,33,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,0,25,0,23,0,17,0,15,0,9,0,7,0,1,0]
def aliasMap33 : Array Nat := #[61,0,57,0,55,0,51,0,45,0,41,0,39,0,35,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,29,0,25,0,23,0,19,0,13,0,9,0,7,0,3,0]
def aliasMap34 : Array Nat := #[63,0,59,0,55,0,51,0,45,0,41,0,37,0,33,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,0,27,0,23,0,19,0,13,0,9,0,5,0,1,0]
def aliasMap35 : Array Nat := #[0,0,1,0,8,0,9,0,16,0,17,0,24,0,25,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32,0,33,0,40,0,41,0,48,0,49,0,56,0,57,0]
def aliasMap36 : Array Nat := #[0,59,0,27,0,0,0,0,0,51,0,19,0,0,0,0,0,58,0,26,0,0,0,0,0,50,0,18,0,0,0,0,0,43,0,11,0,0,0,0,0,35,0,3,0,0,0,0,0,42,0,10,0,0,0,0,0,34,0,2,0,0,0,0]
def aliasMap37 : Array Nat := #[0,55,0,39,0,0,0,0,0,51,0,35,0,0,0,0,0,54,0,38,0,0,0,0,0,50,0,34,0,0,0,0,0,23,0,7,0,0,0,0,0,19,0,3,0,0,0,0,0,22,0,6,0,0,0,0,0,18,0,2,0,0,0,0]
def aliasMap38 : Array Nat := #[0,2,0,34,0,0,0,0,0,6,0,38,0,0,0,0,0,3,0,35,0,0,0,0,0,7,0,39,0,0,0,0,0,10,0,42,0,0,0,0,0,14,0,46,0,0,0,0,0,11,0,43,0,0,0,0,0,15,0,47,0,0,0,0]
def aliasMap39 : Array Nat := #[63,0,55,0,62,0,54,0,59,0,51,0,58,0,50,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,0,23,0,30,0,22,0,27,0,19,0,26,0,18,0]
def aliasMap40 : Array Nat := #[0,2,0,18,0,0,0,0,0,10,0,26,0,0,0,0,0,3,0,19,0,0,0,0,0,11,0,27,0,0,0,0,0,6,0,22,0,0,0,0,0,14,0,30,0,0,0,0,0,7,0,23,0,0,0,0,0,15,0,31,0,0,0,0]
def aliasMap41 : Array Nat := #[63,0,59,0,62,0,58,0,55,0,51,0,54,0,50,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,47,0,43,0,46,0,42,0,39,0,35,0,38,0,34,0]
def aliasMap42 : Array Nat := #[0,0,2,0,0,0,10,0,0,0,6,0,0,0,14,0,0,0,0,35,0,0,0,43,0,0,0,39,0,0,0,47,0,0,18,0,0,0,26,0,0,0,22,0,0,0,30,0,0,0,0,51,0,0,0,59,0,0,0,55,0,0,0,63]
def aliasMap43 : Array Nat := #[0,0,0,0,55,0,54,0,59,0,58,0,0,0,0,0,0,0,0,0,39,0,38,0,43,0,42,0,0,0,0,0,0,0,0,0,23,0,22,0,27,0,26,0,0,0,0,0,0,0,0,0,7,0,6,0,11,0,10,0,0,0,0,0]
def aliasMap44 : Array Nat := #[0,2,0,34,0,0,0,0,0,22,0,54,0,0,0,0,0,3,0,35,0,0,0,0,0,23,0,55,0,0,0,0,0,10,0,42,0,0,0,0,0,30,0,62,0,0,0,0,0,11,0,43,0,0,0,0,0,31,0,63,0,0,0,0]
def aliasMap45 : Array Nat := #[47,0,39,0,46,0,38,0,59,0,51,0,58,0,50,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,0,7,0,14,0,6,0,27,0,19,0,26,0,18,0]
def aliasMap46 : Array Nat := #[0,0,34,0,0,0,35,0,0,0,50,0,0,0,51,0,0,0,0,42,0,0,0,43,0,0,0,58,0,0,0,59,0,0,6,0,0,0,7,0,0,0,22,0,0,0,23,0,0,0,0,14,0,0,0,15,0,0,0,30,0,0,0,31]
def aliasMap47 : Array Nat := #[0,0,18,0,0,0,19,0,0,0,10,0,0,0,11,0,0,0,0,22,0,0,0,23,0,0,0,14,0,0,0,15,0,0,50,0,0,0,51,0,0,0,42,0,0,0,43,0,0,0,0,54,0,0,0,55,0,0,0,46,0,0,0,47]
def aliasMap48 : Array Nat := #[0,2,0,18,0,0,0,0,0,42,0,58,0,0,0,0,0,3,0,19,0,0,0,0,0,43,0,59,0,0,0,0,0,6,0,22,0,0,0,0,0,46,0,62,0,0,0,0,0,7,0,23,0,0,0,0,0,47,0,63,0,0,0,0]
def aliasMap49 : Array Nat := #[31,0,27,0,30,0,26,0,15,0,11,0,14,0,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,55,0,51,0,54,0,50,0,39,0,35,0,38,0,34,0]
def aliasMap50 : Array Nat := #[0,8,0,40,0,0,0,0,0,9,0,41,0,0,0,0,0,10,0,42,0,0,0,0,0,11,0,43,0,0,0,0,0,24,0,56,0,0,0,0,0,25,0,57,0,0,0,0,0,26,0,58,0,0,0,0,0,27,0,59,0,0,0,0]
def aliasMap51 : Array Nat := #[0,0,16,0,0,0,17,0,0,0,24,0,0,0,25,0,0,0,18,0,0,0,19,0,0,0,26,0,0,0,27,0,0,0,48,0,0,0,49,0,0,0,56,0,0,0,57,0,0,0,50,0,0,0,51,0,0,0,58,0,0,0,59,0]
def aliasMap52 : Array Nat := #[0,0,8,0,1,0,9,0,2,0,10,0,3,0,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,0,24,0,17,0,25,0,18,0,26,0,19,0,27,0]
def aliasMap53 : Array Nat := #[0,0,57,0,0,0,49,0,0,0,58,0,0,0,50,0,0,0,0,41,0,0,0,33,0,0,0,42,0,0,0,34,0,0,25,0,0,0,17,0,0,0,26,0,0,0,18,0,0,0,0,9,0,0,0,1,0,0,0,10,0,0,0,2]
def aliasMap54 : Array Nat := #[0,59,0,27,0,0,0,0,0,49,0,17,0,0,0,0,0,58,0,26,0,0,0,0,0,48,0,16,0,0,0,0,0,43,0,11,0,0,0,0,0,33,0,1,0,0,0,0,0,42,0,10,0,0,0,0,0,32,0,0,0,0,0,0]
def aliasMap55 : Array Nat := #[2,0,3,0,8,0,9,0,18,0,19,0,24,0,25,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,34,0,35,0,40,0,41,0,50,0,51,0,56,0,57,0]
def aliasMap56 : Array Nat := #[0,0,59,0,0,0,51,0,0,0,58,0,0,0,50,0,0,0,0,41,0,0,0,33,0,0,0,40,0,0,0,32,0,0,27,0,0,0,19,0,0,0,26,0,0,0,18,0,0,0,0,9,0,0,0,1,0,0,0,8,0,0,0,0]
def aliasMap57 : Array Nat := #[0,0,59,58,0,0,51,50,0,0,43,42,0,0,35,34,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,25,24,0,0,17,16,0,0,9,8,0,0,1,0]
def aliasMap58 : Array Nat := #[0,55,0,53,0,0,0,0,0,54,0,52,0,0,0,0,0,51,0,49,0,0,0,0,0,50,0,48,0,0,0,0,0,23,0,21,0,0,0,0,0,22,0,20,0,0,0,0,0,19,0,17,0,0,0,0,0,18,0,16,0,0,0,0]
def aliasMap59 : Array Nat := #[0,53,0,37,0,0,0,0,0,49,0,33,0,0,0,0,0,54,0,38,0,0,0,0,0,50,0,34,0,0,0,0,0,21,0,5,0,0,0,0,0,17,0,1,0,0,0,0,0,22,0,6,0,0,0,0,0,18,0,2,0,0,0,0]
def aliasMap60 : Array Nat := #[0,55,0,39,0,0,0,0,0,49,0,33,0,0,0,0,0,54,0,38,0,0,0,0,0,48,0,32,0,0,0,0,0,23,0,7,0,0,0,0,0,17,0,1,0,0,0,0,0,22,0,6,0,0,0,0,0,16,0,0,0,0,0,0]
def aliasMap61 : Array Nat := #[0,0,55,0,0,0,54,0,0,0,37,0,0,0,36,0,0,0,0,51,0,0,0,50,0,0,0,33,0,0,0,32,0,0,23,0,0,0,22,0,0,0,5,0,0,0,4,0,0,0,0,19,0,0,0,18,0,0,0,1,0,0,0,0]
def aliasMap62 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,39,7,0,0,38,6,0,0,35,3,0,0,34,2,0,0,53,21,0,0,52,20,0,0,49,17,0,0,48,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap63 : Array Nat := #[0,8,0,40,0,0,0,0,0,9,0,41,0,0,0,0,0,10,0,42,0,0,0,0,0,11,0,43,0,0,0,0,0,12,0,44,0,0,0,0,0,13,0,45,0,0,0,0,0,14,0,46,0,0,0,0,0,15,0,47,0,0,0,0]
def aliasMap64 : Array Nat := #[0,0,8,0,0,0,9,0,0,0,12,0,0,0,13,0,0,0,0,10,0,0,0,11,0,0,0,14,0,0,0,15,0,0,24,0,0,0,25,0,0,0,28,0,0,0,29,0,0,0,0,26,0,0,0,27,0,0,0,30,0,0,0,31]
def aliasMap65 : Array Nat := #[0,0,15,0,0,0,14,0,0,0,13,0,0,0,12,0,0,0,0,11,0,0,0,10,0,0,0,9,0,0,0,8,0,0,7,0,0,0,6,0,0,0,5,0,0,0,4,0,0,0,0,3,0,0,0,2,0,0,0,1,0,0,0,0]
def aliasMap66 : Array Nat := #[0,0,32,0,0,0,33,0,0,0,36,0,0,0,37,0,0,0,34,0,0,0,35,0,0,0,38,0,0,0,39,0,0,0,40,0,0,0,41,0,0,0,44,0,0,0,45,0,0,0,42,0,0,0,43,0,0,0,46,0,0,0,47,0]
def aliasMap67 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,43,11,0,0,41,9,0,0,35,3,0,0,33,1,0,0,46,14,0,0,44,12,0,0,38,6,0,0,36,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap68 : Array Nat := #[0,2,0,0,0,11,9,0,0,6,4,0,0,15,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,34,32,0,0,43,41,0,0,38,36,0,0,47,45,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap69 : Array Nat := #[0,47,0,45,0,0,0,0,0,14,0,12,0,0,0,0,0,43,0,41,0,0,0,0,0,10,0,8,0,0,0,0,0,39,0,37,0,0,0,0,0,6,0,4,0,0,0,0,0,35,0,33,0,0,0,0,0,2,0,0,0,0,0,0]
def aliasMap70 : Array Nat := #[0,15,0,7,0,0,0,0,0,11,0,3,0,0,0,0,0,13,0,5,0,0,0,0,0,9,0,1,0,0,0,0,0,46,0,38,0,0,0,0,0,42,0,34,0,0,0,0,0,44,0,36,0,0,0,0,0,40,0,32,0,0,0,0]
def aliasMap71 : Array Nat := #[0,1,0,0,0,7,6,0,0,9,8,0,0,15,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33,32,0,0,39,38,0,0,41,40,0,0,47,46,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap72 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,39,7,0,0,38,6,0,0,35,3,0,0,34,2,0,0,45,13,0,0,44,12,0,0,41,9,0,0,40,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap73 : Array Nat := #[0,47,0,39,0,0,0,0,0,43,0,35,0,0,0,0,0,46,0,38,0,0,0,0,0,42,0,34,0,0,0,0,0,13,0,5,0,0,0,0,0,9,0,1,0,0,0,0,0,12,0,4,0,0,0,0,0,8,0,0,0,0,0,0]
def aliasMap74 : Array Nat := #[0,15,0,45,0,0,0,0,0,14,0,44,0,0,0,0,0,11,0,41,0,0,0,0,0,10,0,40,0,0,0,0,0,7,0,37,0,0,0,0,0,6,0,36,0,0,0,0,0,3,0,33,0,0,0,0,0,2,0,32,0,0,0,0]
def aliasMap75 : Array Nat := #[0,10,8,0,0,11,9,0,0,6,4,0,0,7,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,42,40,0,0,43,41,0,0,38,36,0,0,39,37,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap76 : Array Nat := #[0,47,0,39,0,0,0,0,0,11,0,3,0,0,0,0,0,46,0,38,0,0,0,0,0,10,0,2,0,0,0,0,0,45,0,37,0,0,0,0,0,9,0,1,0,0,0,0,0,44,0,36,0,0,0,0,0,8,0,0,0,0,0,0]
def aliasMap77 : Array Nat := #[0,15,0,13,0,0,0,0,0,14,0,12,0,0,0,0,0,7,0,5,0,0,0,0,0,6,0,4,0,0,0,0,0,43,0,41,0,0,0,0,0,42,0,40,0,0,0,0,0,35,0,33,0,0,0,0,0,34,0,32,0,0,0,0]
def aliasMap78 : Array Nat := #[0,47,0,45,0,0,0,0,0,46,0,44,0,0,0,0,0,43,0,41,0,0,0,0,0,42,0,40,0,0,0,0,0,7,0,5,0,0,0,0,0,6,0,4,0,0,0,0,0,3,0,1,0,0,0,0,0,2,0,0,0,0,0,0]
def aliasMap79 : Array Nat := #[0,15,0,39,0,0,0,0,0,11,0,35,0,0,0,0,0,14,0,38,0,0,0,0,0,10,0,34,0,0,0,0,0,13,0,37,0,0,0,0,0,9,0,33,0,0,0,0,0,12,0,36,0,0,0,0,0,8,0,32,0,0,0,0]
def aliasMap80 : Array Nat := #[0,0,16,0,0,0,17,0,0,0,24,0,0,0,25,0,0,0,18,0,0,0,19,0,0,0,26,0,0,0,27,0,0,0,20,0,0,0,21,0,0,0,28,0,0,0,29,0,0,0,22,0,0,0,23,0,0,0,30,0,0,0,31,0]
def aliasMap81 : Array Nat := #[61,0,53,0,62,0,54,0,57,0,49,0,58,0,50,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,29,0,21,0,30,0,22,0,25,0,17,0,26,0,18,0]
def aliasMap82 : Array Nat := #[0,0,16,0,0,0,17,0,0,0,24,0,0,0,25,0,0,0,0,22,0,0,0,23,0,0,0,30,0,0,0,31,0,0,48,0,0,0,49,0,0,0,56,0,0,0,57,0,0,0,0,54,0,0,0,55,0,0,0,62,0,0,0,63]
def aliasMap83 : Array Nat := #[0,0,16,0,0,0,17,0,0,0,20,0,0,0,21,0,0,0,0,50,0,0,0,51,0,0,0,54,0,0,0,55,0,0,24,0,0,0,25,0,0,0,28,0,0,0,29,0,0,0,0,58,0,0,0,59,0,0,0,62,0,0,0,63]
def aliasMap84 : Array Nat := #[0,0,29,0,0,0,25,0,0,0,21,0,0,0,17,0,0,0,30,0,0,0,26,0,0,0,22,0,0,0,18,0,0,0,13,0,0,0,9,0,0,0,5,0,0,0,1,0,0,0,14,0,0,0,10,0,0,0,6,0,0,0,2,0]
def aliasMap85 : Array Nat := #[0,31,0,29,0,0,0,0,0,14,0,12,0,0,0,0,0,27,0,25,0,0,0,0,0,10,0,8,0,0,0,0,0,23,0,21,0,0,0,0,0,6,0,4,0,0,0,0,0,19,0,17,0,0,0,0,0,2,0,0,0,0,0,0]
def aliasMap86 : Array Nat := #[0,31,0,15,0,0,0,0,0,25,0,9,0,0,0,0,0,30,0,14,0,0,0,0,0,24,0,8,0,0,0,0,0,23,0,7,0,0,0,0,0,17,0,1,0,0,0,0,0,22,0,6,0,0,0,0,0,16,0,0,0,0,0,0]
def aliasMap87 : Array Nat := #[0,0,0,16,0,0,0,0,0,10,0,26,0,0,0,0,0,1,0,17,0,0,0,0,0,11,0,27,0,0,0,0,0,4,0,20,0,0,0,0,0,14,0,30,0,0,0,0,0,5,0,21,0,0,0,0,0,15,0,31,0,0,0,0]
def aliasMap88 : Array Nat := #[0,15,0,29,0,0,0,0,0,14,0,28,0,0,0,0,0,11,0,25,0,0,0,0,0,10,0,24,0,0,0,0,0,7,0,21,0,0,0,0,0,6,0,20,0,0,0,0,0,3,0,17,0,0,0,0,0,2,0,16,0,0,0,0]
def aliasMap89 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,9,0,0,10,11,4,5,0,0,6,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24,25,0,0,26,27,20,21,0,0,22,23,0,0]
def aliasMap90 : Array Nat := #[0,0,31,0,0,0,30,0,0,0,29,0,0,0,28,0,0,0,0,11,0,0,0,10,0,0,0,9,0,0,0,8,0,0,23,0,0,0,22,0,0,0,21,0,0,0,20,0,0,0,0,3,0,0,0,2,0,0,0,1,0,0,0,0]
def aliasMap91 : Array Nat := #[0,0,15,0,0,0,14,0,0,0,13,0,0,0,12,0,0,0,0,11,0,0,0,10,0,0,0,9,0,0,0,8,0,0,23,0,0,0,22,0,0,0,21,0,0,0,20,0,0,0,0,19,0,0,0,18,0,0,0,17,0,0,0,16]
def aliasMap92 : Array Nat := #[61,0,57,0,62,0,58,0,53,0,49,0,54,0,50,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,45,0,41,0,46,0,42,0,37,0,33,0,38,0,34,0]
def aliasMap93 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,34,35,40,41,0,0,0,0,38,39,44,45,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,50,51,56,57,0,0,0,0,54,55,60,61,0,0]
def aliasMap94 : Array Nat := #[0,0,32,0,0,0,33,0,0,0,36,0,0,0,37,0,0,0,0,50,0,0,0,51,0,0,0,54,0,0,0,55,0,0,40,0,0,0,41,0,0,0,44,0,0,0,45,0,0,0,0,58,0,0,0,59,0,0,0,62,0,0,0,63]
def aliasMap95 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,34,35,48,49,0,0,0,0,38,39,52,53,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,42,43,56,57,0,0,0,0,46,47,60,61,0,0]
def aliasMap96 : Array Nat := #[0,2,0,18,0,0,0,0,0,9,0,25,0,0,0,0,0,6,0,22,0,0,0,0,0,13,0,29,0,0,0,0,0,34,0,50,0,0,0,0,0,41,0,57,0,0,0,0,0,38,0,54,0,0,0,0,0,45,0,61,0,0,0,0]
def aliasMap97 : Array Nat := #[0,0,2,0,0,0,6,0,0,0,10,0,0,0,14,0,0,0,0,17,0,0,0,21,0,0,0,25,0,0,0,29,0,0,34,0,0,0,38,0,0,0,42,0,0,0,46,0,0,0,0,49,0,0,0,53,0,0,0,57,0,0,0,61]
def aliasMap98 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,50,0,0,22,54,0,0,26,58,0,0,30,62,0,0,1,33,0,0,5,37,0,0,9,41,0,0,13,45,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap99 : Array Nat := #[0,0,2,0,0,0,10,0,0,0,6,0,0,0,14,0,0,0,0,33,0,0,0,41,0,0,0,37,0,0,0,45,0,0,18,0,0,0,26,0,0,0,22,0,0,0,30,0,0,0,0,49,0,0,0,57,0,0,0,53,0,0,0,61]
def aliasMap100 : Array Nat := #[0,1,2,0,0,21,22,0,0,9,10,0,0,29,30,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33,34,0,0,53,54,0,0,41,42,0,0,61,62,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap101 : Array Nat := #[45,0,37,0,46,0,38,0,57,0,49,0,58,0,50,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,0,5,0,14,0,6,0,25,0,17,0,26,0,18,0]
def aliasMap102 : Array Nat := #[0,0,34,0,0,0,33,0,0,0,50,0,0,0,49,0,0,0,0,42,0,0,0,41,0,0,0,58,0,0,0,57,0,0,6,0,0,0,5,0,0,0,22,0,0,0,21,0,0,0,0,14,0,0,0,13,0,0,0,30,0,0,0,29]
def aliasMap103 : Array Nat := #[0,18,0,10,0,0,0,0,0,22,0,14,0,0,0,0,0,17,0,9,0,0,0,0,0,21,0,13,0,0,0,0,0,50,0,42,0,0,0,0,0,54,0,46,0,0,0,0,0,49,0,41,0,0,0,0,0,53,0,45,0,0,0,0]
def aliasMap104 : Array Nat := #[0,2,0,18,0,0,0,0,0,42,0,58,0,0,0,0,0,1,0,17,0,0,0,0,0,41,0,57,0,0,0,0,0,6,0,22,0,0,0,0,0,46,0,62,0,0,0,0,0,5,0,21,0,0,0,0,0,45,0,61,0,0,0,0]
def aliasMap105 : Array Nat := #[0,0,2,0,0,0,6,0,0,0,1,0,0,0,5,0,0,0,0,50,0,0,0,54,0,0,0,49,0,0,0,53,0,0,10,0,0,0,14,0,0,0,9,0,0,0,13,0,0,0,0,58,0,0,0,62,0,0,0,57,0,0,0,61]
def aliasMap106 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,17,0,0,22,21,0,0,26,25,0,0,30,29,0,0,34,33,0,0,38,37,0,0,42,41,0,0,46,45,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap107 : Array Nat := #[0,4,0,20,0,0,0,0,0,9,0,25,0,0,0,0,0,6,0,22,0,0,0,0,0,11,0,27,0,0,0,0,0,36,0,52,0,0,0,0,0,41,0,57,0,0,0,0,0,38,0,54,0,0,0,0,0,43,0,59,0,0,0,0]
def aliasMap108 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,43,11,0,0,41,9,0,0,35,3,0,0,33,1,0,0,62,30,0,0,60,28,0,0,54,22,0,0,52,20,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap109 : Array Nat := #[0,59,0,62,0,0,0,0,0,41,0,44,0,0,0,0,0,51,0,54,0,0,0,0,0,33,0,36,0,0,0,0,0,27,0,30,0,0,0,0,0,9,0,12,0,0,0,0,0,19,0,22,0,0,0,0,0,1,0,4,0,0,0,0]
def aliasMap110 : Array Nat := #[0,18,16,0,0,11,9,0,0,22,20,0,0,15,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,50,48,0,0,43,41,0,0,54,52,0,0,47,45,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap111 : Array Nat := #[0,0,0,16,0,0,0,0,0,9,0,25,0,0,0,0,0,6,0,22,0,0,0,0,0,15,0,31,0,0,0,0,0,32,0,48,0,0,0,0,0,41,0,57,0,0,0,0,0,38,0,54,0,0,0,0,0,47,0,63,0,0,0,0]
def aliasMap112 : Array Nat := #[0,4,0,0,0,13,9,0,0,22,18,0,0,31,27,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,36,32,0,0,45,41,0,0,54,50,0,0,63,59,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap113 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,53,49,39,35,0,0,0,0,60,56,46,42,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,21,17,7,3,0,0,0,0,28,24,14,10,0,0]
def aliasMap114 : Array Nat := #[0,0,31,0,0,0,27,0,0,0,46,0,0,0,42,0,0,0,29,0,0,0,25,0,0,0,44,0,0,0,40,0,0,0,23,0,0,0,19,0,0,0,38,0,0,0,34,0,0,0,21,0,0,0,17,0,0,0,36,0,0,0,32,0]
def aliasMap115 : Array Nat := #[0,0,0,0,0,0,6,0,0,0,8,0,0,0,14,0,0,0,0,17,0,0,0,23,0,0,0,25,0,0,0,31,0,0,32,0,0,0,38,0,0,0,40,0,0,0,46,0,0,0,0,49,0,0,0,55,0,0,0,57,0,0,0,63]
def aliasMap116 : Array Nat := #[0,0,0,32,0,0,0,0,0,17,0,49,0,0,0,0,0,4,0,36,0,0,0,0,0,21,0,53,0,0,0,0,0,10,0,42,0,0,0,0,0,27,0,59,0,0,0,0,0,14,0,46,0,0,0,0,0,31,0,63,0,0,0,0]
def aliasMap117 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,19,0,0,6,23,8,25,0,0,12,29,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,34,51,0,0,38,55,40,57,0,0,44,61,0,0]
def aliasMap118 : Array Nat := #[0,0,47,0,0,0,39,0,0,0,30,0,0,0,22,0,0,0,45,0,0,0,37,0,0,0,28,0,0,0,20,0,0,0,43,0,0,0,35,0,0,0,26,0,0,0,18,0,0,0,41,0,0,0,33,0,0,0,24,0,0,0,16,0]
def aliasMap119 : Array Nat := #[0,24,16,0,0,30,22,0,0,9,1,0,0,15,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,56,48,0,0,62,54,0,0,41,33,0,0,47,39,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap120 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,45,13,0,0,41,9,0,0,60,28,0,0,56,24,0,0,39,7,0,0,35,3,0,0,54,22,0,0,50,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap121 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20,52,0,0,22,54,0,0,5,37,0,0,7,39,0,0,24,56,0,0,26,58,0,0,9,41,0,0,11,43,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap122 : Array Nat := #[0,0,0,16,0,0,0,0,0,33,0,49,0,0,0,0,0,6,0,22,0,0,0,0,0,39,0,55,0,0,0,0,0,8,0,24,0,0,0,0,0,41,0,57,0,0,0,0,0,14,0,30,0,0,0,0,0,47,0,63,0,0,0,0]
def aliasMap123 : Array Nat := #[0,0,0,0,0,0,10,0,0,0,4,0,0,0,14,0,0,0,0,33,0,0,0,43,0,0,0,37,0,0,0,47,0,0,16,0,0,0,26,0,0,0,20,0,0,0,30,0,0,0,0,49,0,0,0,59,0,0,0,53,0,0,0,63]
def aliasMap124 : Array Nat := #[0,0,0,4,0,0,0,0,0,33,0,37,0,0,0,0,0,8,0,12,0,0,0,0,0,41,0,45,0,0,0,0,0,18,0,22,0,0,0,0,0,51,0,55,0,0,0,0,0,26,0,30,0,0,0,0,0,59,0,63,0,0,0,0]
def aliasMap125 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,35,0,0,6,39,16,49,0,0,20,53,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,43,0,0,14,47,24,57,0,0,28,61,0,0]
def aliasMap126 : Array Nat := #[0,32,0,48,0,0,0,0,0,42,0,58,0,0,0,0,0,36,0,52,0,0,0,0,0,46,0,62,0,0,0,0,0,1,0,17,0,0,0,0,0,11,0,27,0,0,0,0,0,5,0,21,0,0,0,0,0,15,0,31,0,0,0,0]
def aliasMap127 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,29,25,23,19,0,0,0,0,60,56,54,50,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,9,7,3,0,0,0,0,44,40,38,34,0,0]
def aliasMap128 : Array Nat := #[0,0,32,0,0,0,36,0,0,0,50,0,0,0,54,0,0,0,40,0,0,0,44,0,0,0,58,0,0,0,62,0,0,0,1,0,0,0,5,0,0,0,19,0,0,0,23,0,0,0,9,0,0,0,13,0,0,0,27,0,0,0,31,0]
def aliasMap129 : Array Nat := #[0,0,48,0,0,0,52,0,0,0,17,0,0,0,21,0,0,0,56,0,0,0,60,0,0,0,25,0,0,0,29,0,0,0,34,0,0,0,38,0,0,0,3,0,0,0,7,0,0,0,42,0,0,0,46,0,0,0,11,0,0,0,15,0]
def aliasMap130 : Array Nat := #[0,0,40,0,0,0,42,0,0,0,36,0,0,0,38,0,0,0,0,9,0,0,0,11,0,0,0,5,0,0,0,7,0,0,56,0,0,0,58,0,0,0,52,0,0,0,54,0,0,0,0,25,0,0,0,27,0,0,0,21,0,0,0,23]
def aliasMap131 : Array Nat := #[0,15,0,23,0,0,0,0,0,11,0,19,0,0,0,0,0,13,0,21,0,0,0,0,0,9,0,17,0,0,0,0,0,46,0,54,0,0,0,0,0,42,0,50,0,0,0,0,0,44,0,52,0,0,0,0,0,40,0,48,0,0,0,0]
def aliasMap132 : Array Nat := #[0,8,0,24,0,0,0,0,0,9,0,25,0,0,0,0,0,6,0,22,0,0,0,0,0,7,0,23,0,0,0,0,0,40,0,56,0,0,0,0,0,41,0,57,0,0,0,0,0,38,0,54,0,0,0,0,0,39,0,55,0,0,0,0]
def aliasMap133 : Array Nat := #[0,1,0,0,0,23,22,0,0,9,8,0,0,31,30,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33,32,0,0,55,54,0,0,41,40,0,0,63,62,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap134 : Array Nat := #[0,0,16,0,0,0,17,0,0,0,24,0,0,0,25,0,0,0,0,6,0,0,0,7,0,0,0,14,0,0,0,15,0,0,48,0,0,0,49,0,0,0,56,0,0,0,57,0,0,0,0,38,0,0,0,39,0,0,0,46,0,0,0,47]
def aliasMap135 : Array Nat := #[0,32,0,48,0,0,0,0,0,33,0,49,0,0,0,0,0,40,0,56,0,0,0,0,0,41,0,57,0,0,0,0,0,6,0,22,0,0,0,0,0,7,0,23,0,0,0,0,0,14,0,30,0,0,0,0,0,15,0,31,0,0,0,0]
def aliasMap136 : Array Nat := #[0,0,0,32,0,0,0,0,0,6,0,38,0,0,0,0,0,1,0,33,0,0,0,0,0,7,0,39,0,0,0,0,0,24,0,56,0,0,0,0,0,30,0,62,0,0,0,0,0,25,0,57,0,0,0,0,0,31,0,63,0,0,0,0]
def aliasMap137 : Array Nat := #[0,16,0,8,0,0,0,0,0,22,0,14,0,0,0,0,0,17,0,9,0,0,0,0,0,23,0,15,0,0,0,0,0,48,0,40,0,0,0,0,0,54,0,46,0,0,0,0,0,49,0,41,0,0,0,0,0,55,0,47,0,0,0,0]
def aliasMap138 : Array Nat := #[0,0,0,8,0,0,0,0,0,6,0,14,0,0,0,0,0,1,0,9,0,0,0,0,0,7,0,15,0,0,0,0,0,48,0,56,0,0,0,0,0,54,0,62,0,0,0,0,0,49,0,57,0,0,0,0,0,55,0,63,0,0,0,0]
def aliasMap139 : Array Nat := #[0,16,0,32,0,0,0,0,0,22,0,38,0,0,0,0,0,17,0,33,0,0,0,0,0,23,0,39,0,0,0,0,0,24,0,40,0,0,0,0,0,30,0,46,0,0,0,0,0,25,0,41,0,0,0,0,0,31,0,47,0,0,0,0]
def aliasMap140 : Array Nat := #[0,16,0,48,0,0,0,0,0,17,0,49,0,0,0,0,0,20,0,52,0,0,0,0,0,21,0,53,0,0,0,0,0,10,0,42,0,0,0,0,0,11,0,43,0,0,0,0,0,14,0,46,0,0,0,0,0,15,0,47,0,0,0,0]
def aliasMap141 : Array Nat := #[0,0,0,16,0,0,0,0,0,42,0,58,0,0,0,0,0,1,0,17,0,0,0,0,0,43,0,59,0,0,0,0,0,4,0,20,0,0,0,0,0,46,0,62,0,0,0,0,0,5,0,21,0,0,0,0,0,47,0,63,0,0,0,0]
def aliasMap142 : Array Nat := #[0,0,32,0,0,0,33,0,0,0,36,0,0,0,37,0,0,0,0,10,0,0,0,11,0,0,0,14,0,0,0,15,0,0,48,0,0,0,49,0,0,0,52,0,0,0,53,0,0,0,0,26,0,0,0,27,0,0,0,30,0,0,0,31]
def aliasMap143 : Array Nat := #[0,0,0,16,0,0,0,0,0,10,0,26,0,0,0,0,0,1,0,17,0,0,0,0,0,11,0,27,0,0,0,0,0,36,0,52,0,0,0,0,0,46,0,62,0,0,0,0,0,37,0,53,0,0,0,0,0,47,0,63,0,0,0,0]
def aliasMap144 : Array Nat := #[0,0,32,0,0,0,33,0,0,0,48,0,0,0,49,0,0,0,0,42,0,0,0,43,0,0,0,58,0,0,0,59,0,0,4,0,0,0,5,0,0,0,20,0,0,0,21,0,0,0,0,14,0,0,0,15,0,0,0,30,0,0,0,31]
def aliasMap145 : Array Nat := #[0,0,0,0,0,0,1,0,0,0,4,0,0,0,5,0,0,0,0,10,0,0,0,11,0,0,0,14,0,0,0,15,0,0,48,0,0,0,49,0,0,0,52,0,0,0,53,0,0,0,0,58,0,0,0,59,0,0,0,62,0,0,0,63]
def aliasMap146 : Array Nat := #[0,32,0,16,0,0,0,0,0,42,0,26,0,0,0,0,0,33,0,17,0,0,0,0,0,43,0,27,0,0,0,0,0,36,0,20,0,0,0,0,0,46,0,30,0,0,0,0,0,37,0,21,0,0,0,0,0,47,0,31,0,0,0,0]
def aliasMap147 : Array Nat := #[0,55,0,45,0,0,0,0,0,54,0,44,0,0,0,0,0,51,0,41,0,0,0,0,0,50,0,40,0,0,0,0,0,23,0,13,0,0,0,0,0,22,0,12,0,0,0,0,0,19,0,9,0,0,0,0,0,18,0,8,0,0,0,0]
def aliasMap148 : Array Nat := #[0,0,55,0,0,0,54,0,0,0,51,0,0,0,50,0,0,0,39,0,0,0,38,0,0,0,35,0,0,0,34,0,0,0,29,0,0,0,28,0,0,0,25,0,0,0,24,0,0,0,13,0,0,0,12,0,0,0,9,0,0,0,8,0]
def aliasMap149 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,55,23,0,0,54,22,0,0,35,3,0,0,34,2,0,0,61,29,0,0,60,28,0,0,41,9,0,0,40,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap150 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,19,0,0,6,7,24,25,0,0,12,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,50,51,0,0,38,39,56,57,0,0,44,45,0,0]
def aliasMap151 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,61,25,55,19,0,0,0,0,60,24,54,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,45,9,39,3,0,0,0,0,44,8,38,2,0,0]
def aliasMap152 : Array Nat := #[0,55,0,61,0,0,0,0,0,54,0,60,0,0,0,0,0,51,0,57,0,0,0,0,0,50,0,56,0,0,0,0,0,7,0,13,0,0,0,0,0,6,0,12,0,0,0,0,0,3,0,9,0,0,0,0,0,2,0,8,0,0,0,0]
def aliasMap153 : Array Nat := #[0,0,0,8,0,0,0,0,0,50,0,58,0,0,0,0,0,1,0,9,0,0,0,0,0,51,0,59,0,0,0,0,0,4,0,12,0,0,0,0,0,54,0,62,0,0,0,0,0,5,0,13,0,0,0,0,0,55,0,63,0,0,0,0]
def aliasMap154 : Array Nat := #[0,0,31,0,0,0,30,0,0,0,23,0,0,0,22,0,0,0,27,0,0,0,26,0,0,0,19,0,0,0,18,0,0,0,45,0,0,0,44,0,0,0,37,0,0,0,36,0,0,0,41,0,0,0,40,0,0,0,33,0,0,0,32,0]
def aliasMap155 : Array Nat := #[0,63,0,31,0,0,0,0,0,51,0,19,0,0,0,0,0,62,0,30,0,0,0,0,0,50,0,18,0,0,0,0,0,45,0,13,0,0,0,0,0,33,0,1,0,0,0,0,0,44,0,12,0,0,0,0,0,32,0,0,0,0,0,0]
def aliasMap156 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,40,0,0,9,41,0,0,26,58,0,0,27,59,0,0,4,36,0,0,5,37,0,0,22,54,0,0,23,55,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap157 : Array Nat := #[0,32,0,4,0,0,0,0,0,33,0,5,0,0,0,0,0,40,0,12,0,0,0,0,0,41,0,13,0,0,0,0,0,50,0,22,0,0,0,0,0,51,0,23,0,0,0,0,0,58,0,30,0,0,0,0,0,59,0,31,0,0,0,0]
def aliasMap158 : Array Nat := #[0,32,0,8,0,0,0,0,0,50,0,26,0,0,0,0,0,33,0,9,0,0,0,0,0,51,0,27,0,0,0,0,0,36,0,12,0,0,0,0,0,54,0,30,0,0,0,0,0,37,0,13,0,0,0,0,0,55,0,31,0,0,0,0]
def aliasMap159 : Array Nat := #[0,0,47,0,0,0,46,0,0,0,43,0,0,0,42,0,0,0,39,0,0,0,38,0,0,0,35,0,0,0,34,0,0,0,29,0,0,0,28,0,0,0,25,0,0,0,24,0,0,0,21,0,0,0,20,0,0,0,17,0,0,0,16,0]
def aliasMap160 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,0,0,6,7,48,49,0,0,52,53,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,11,0,0,14,15,56,57,0,0,60,61,0,0]
def aliasMap161 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,61,49,47,35,0,0,0,0,60,48,46,34,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,29,17,15,3,0,0,0,0,28,16,14,2,0,0]
def aliasMap162 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,14,0,0,7,6,29,28,0,0,21,20,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,43,42,0,0,35,34,57,56,0,0,49,48,0,0]
def aliasMap163 : Array Nat := #[0,47,0,61,0,0,0,0,0,46,0,60,0,0,0,0,0,43,0,57,0,0,0,0,0,42,0,56,0,0,0,0,0,7,0,21,0,0,0,0,0,6,0,20,0,0,0,0,0,3,0,17,0,0,0,0,0,2,0,16,0,0,0,0]
def aliasMap164 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,34,35,48,49,0,0,0,0,38,39,52,53,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,11,24,25,0,0,0,0,14,15,28,29,0,0]
def aliasMap165 : Array Nat := #[0,0,8,0,0,0,9,0,0,0,4,0,0,0,5,0,0,0,0,42,0,0,0,43,0,0,0,38,0,0,0,39,0,0,24,0,0,0,25,0,0,0,20,0,0,0,21,0,0,0,0,58,0,0,0,59,0,0,0,54,0,0,0,55]
def aliasMap166 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,14,0,0,11,10,45,44,0,0,41,40,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23,22,0,0,19,18,53,52,0,0,49,48,0,0]
def aliasMap167 : Array Nat := #[0,10,8,0,0,11,9,0,0,22,20,0,0,23,21,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,42,40,0,0,43,41,0,0,54,52,0,0,55,53,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap168 : Array Nat := #[0,0,8,0,0,0,9,0,0,0,24,0,0,0,25,0,0,0,0,10,0,0,0,11,0,0,0,26,0,0,0,27,0,0,36,0,0,0,37,0,0,0,52,0,0,0,53,0,0,0,0,38,0,0,0,39,0,0,0,54,0,0,0,55]
def aliasMap169 : Array Nat := #[0,31,0,29,0,0,0,0,0,30,0,28,0,0,0,0,0,23,0,21,0,0,0,0,0,22,0,20,0,0,0,0,0,43,0,41,0,0,0,0,0,42,0,40,0,0,0,0,0,35,0,33,0,0,0,0,0,34,0,32,0,0,0,0]
def aliasMap170 : Array Nat := #[0,47,0,55,0,0,0,0,0,11,0,19,0,0,0,0,0,46,0,54,0,0,0,0,0,10,0,18,0,0,0,0,0,45,0,53,0,0,0,0,0,9,0,17,0,0,0,0,0,44,0,52,0,0,0,0,0,8,0,16,0,0,0,0]
def aliasMap171 : Array Nat := #[0,47,0,45,0,0,0,0,0,46,0,44,0,0,0,0,0,43,0,41,0,0,0,0,0,42,0,40,0,0,0,0,0,23,0,21,0,0,0,0,0,22,0,20,0,0,0,0,0,19,0,17,0,0,0,0,0,18,0,16,0,0,0,0]
def aliasMap172 : Array Nat := #[0,8,0,48,0,0,0,0,0,9,0,49,0,0,0,0,0,10,0,50,0,0,0,0,0,11,0,51,0,0,0,0,0,12,0,52,0,0,0,0,0,13,0,53,0,0,0,0,0,14,0,54,0,0,0,0,0,15,0,55,0,0,0,0]
def aliasMap173 : Array Nat := #[0,0,59,43,0,0,58,42,0,0,51,35,0,0,50,34,0,0,27,11,0,0,26,10,0,0,19,3,0,0,18,2,0,0,57,41,0,0,56,40,0,0,49,33,0,0,48,32,0,0,25,9,0,0,24,8,0,0,17,1,0,0,16,0]
def aliasMap174 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32,33,34,35,40,41,42,43,36,37,38,39,44,45,46,47,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,48,49,50,51,56,57,58,59,52,53,54,55,60,61,62,63]
def aliasMap175 : Array Nat := #[0,0,2,3,0,0,10,11,0,0,6,7,0,0,14,15,32,33,0,0,40,41,0,0,36,37,0,0,44,45,0,0,0,0,18,19,0,0,26,27,0,0,22,23,0,0,30,31,48,49,0,0,56,57,0,0,52,53,0,0,60,61,0,0]
def aliasMap176 : Array Nat := #[0,1,2,3,20,21,22,23,8,9,10,11,28,29,30,31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32,33,34,35,52,53,54,55,40,41,42,43,60,61,62,63,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap177 : Array Nat := #[31,30,15,14,29,28,13,12,27,26,11,10,25,24,9,8,55,54,39,38,53,52,37,36,51,50,35,34,49,48,33,32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

def rootAliases : QFast.AliasTable
  | 1 => some (0, aliasMap1)
  | 2 => some (0, aliasMap2)
  | 3 => some (0, aliasMap3)
  | 5 => some (0, aliasMap4)
  | 6 => some (4, aliasMap5)
  | 7 => some (0, aliasMap6)
  | 8 => some (0, aliasMap7)
  | 9 => some (0, aliasMap8)
  | 10 => some (0, aliasMap9)
  | 11 => some (0, aliasMap10)
  | 12 => some (0, aliasMap11)
  | 13 => some (0, aliasMap12)
  | 14 => some (0, aliasMap13)
  | 15 => some (0, aliasMap14)
  | 16 => some (0, aliasMap15)
  | 17 => some (0, aliasMap16)
  | 18 => some (0, aliasMap17)
  | 19 => some (0, aliasMap18)
  | 20 => some (0, aliasMap19)
  | 21 => some (0, aliasMap20)
  | 22 => some (0, aliasMap21)
  | 23 => some (0, aliasMap22)
  | 24 => some (0, aliasMap23)
  | 25 => some (0, aliasMap24)
  | 26 => some (4, aliasMap25)
  | 27 => some (0, aliasMap26)
  | 28 => some (4, aliasMap27)
  | 29 => some (0, aliasMap28)
  | 30 => some (4, aliasMap29)
  | 34 => some (32, aliasMap30)
  | 35 => some (33, aliasMap31)
  | 37 => some (33, aliasMap32)
  | 38 => some (33, aliasMap33)
  | 39 => some (33, aliasMap34)
  | 40 => some (33, aliasMap35)
  | 41 => some (36, aliasMap36)
  | 42 => some (36, aliasMap37)
  | 43 => some (36, aliasMap38)
  | 44 => some (33, aliasMap39)
  | 45 => some (36, aliasMap40)
  | 46 => some (33, aliasMap41)
  | 48 => some (47, aliasMap42)
  | 49 => some (32, aliasMap43)
  | 50 => some (36, aliasMap44)
  | 51 => some (33, aliasMap45)
  | 52 => some (47, aliasMap46)
  | 53 => some (47, aliasMap47)
  | 54 => some (36, aliasMap48)
  | 55 => some (33, aliasMap49)
  | 58 => some (36, aliasMap50)
  | 59 => some (31, aliasMap51)
  | 60 => some (33, aliasMap52)
  | 61 => some (47, aliasMap53)
  | 62 => some (36, aliasMap54)
  | 63 => some (33, aliasMap55)
  | 64 => some (47, aliasMap56)
  | 65 => some (56, aliasMap57)
  | 66 => some (36, aliasMap58)
  | 67 => some (36, aliasMap59)
  | 68 => some (36, aliasMap60)
  | 69 => some (47, aliasMap61)
  | 70 => some (57, aliasMap62)
  | 71 => some (36, aliasMap63)
  | 72 => some (47, aliasMap64)
  | 73 => some (47, aliasMap65)
  | 74 => some (31, aliasMap66)
  | 76 => some (57, aliasMap67)
  | 77 => some (75, aliasMap68)
  | 78 => some (36, aliasMap69)
  | 79 => some (36, aliasMap70)
  | 80 => some (75, aliasMap71)
  | 82 => some (57, aliasMap72)
  | 83 => some (36, aliasMap73)
  | 84 => some (36, aliasMap74)
  | 85 => some (75, aliasMap75)
  | 86 => some (36, aliasMap76)
  | 87 => some (36, aliasMap77)
  | 88 => some (36, aliasMap78)
  | 89 => some (36, aliasMap79)
  | 90 => some (31, aliasMap80)
  | 91 => some (33, aliasMap81)
  | 92 => some (47, aliasMap82)
  | 95 => some (47, aliasMap83)
  | 96 => some (31, aliasMap84)
  | 97 => some (36, aliasMap85)
  | 98 => some (36, aliasMap86)
  | 99 => some (36, aliasMap87)
  | 100 => some (36, aliasMap88)
  | 101 => some (94, aliasMap89)
  | 102 => some (47, aliasMap90)
  | 103 => some (47, aliasMap91)
  | 104 => some (33, aliasMap92)
  | 105 => some (93, aliasMap93)
  | 106 => some (47, aliasMap94)
  | 107 => some (93, aliasMap95)
  | 108 => some (36, aliasMap96)
  | 109 => some (47, aliasMap97)
  | 110 => some (57, aliasMap98)
  | 111 => some (47, aliasMap99)
  | 113 => some (75, aliasMap100)
  | 114 => some (33, aliasMap101)
  | 115 => some (47, aliasMap102)
  | 116 => some (36, aliasMap103)
  | 117 => some (36, aliasMap104)
  | 118 => some (47, aliasMap105)
  | 119 => some (57, aliasMap106)
  | 120 => some (36, aliasMap107)
  | 121 => some (57, aliasMap108)
  | 123 => some (36, aliasMap109)
  | 125 => some (75, aliasMap110)
  | 126 => some (36, aliasMap111)
  | 127 => some (75, aliasMap112)
  | 128 => some (93, aliasMap113)
  | 129 => some (31, aliasMap114)
  | 130 => some (47, aliasMap115)
  | 131 => some (36, aliasMap116)
  | 132 => some (94, aliasMap117)
  | 133 => some (31, aliasMap118)
  | 134 => some (75, aliasMap119)
  | 135 => some (57, aliasMap120)
  | 136 => some (57, aliasMap121)
  | 137 => some (36, aliasMap122)
  | 138 => some (47, aliasMap123)
  | 139 => some (36, aliasMap124)
  | 140 => some (94, aliasMap125)
  | 141 => some (36, aliasMap126)
  | 142 => some (93, aliasMap127)
  | 143 => some (31, aliasMap128)
  | 144 => some (31, aliasMap129)
  | 145 => some (47, aliasMap130)
  | 146 => some (36, aliasMap131)
  | 147 => some (36, aliasMap132)
  | 148 => some (75, aliasMap133)
  | 149 => some (47, aliasMap134)
  | 150 => some (36, aliasMap135)
  | 151 => some (36, aliasMap136)
  | 152 => some (36, aliasMap137)
  | 153 => some (36, aliasMap138)
  | 154 => some (36, aliasMap139)
  | 155 => some (36, aliasMap140)
  | 156 => some (36, aliasMap141)
  | 157 => some (47, aliasMap142)
  | 158 => some (36, aliasMap143)
  | 159 => some (47, aliasMap144)
  | 160 => some (47, aliasMap145)
  | 161 => some (36, aliasMap146)
  | 162 => some (36, aliasMap147)
  | 163 => some (31, aliasMap148)
  | 164 => some (57, aliasMap149)
  | 165 => some (94, aliasMap150)
  | 166 => some (93, aliasMap151)
  | 167 => some (36, aliasMap152)
  | 168 => some (36, aliasMap153)
  | 169 => some (31, aliasMap154)
  | 170 => some (36, aliasMap155)
  | 171 => some (57, aliasMap156)
  | 172 => some (36, aliasMap157)
  | 173 => some (36, aliasMap158)
  | 174 => some (31, aliasMap159)
  | 175 => some (94, aliasMap160)
  | 176 => some (93, aliasMap161)
  | 177 => some (94, aliasMap162)
  | 178 => some (36, aliasMap163)
  | 179 => some (93, aliasMap164)
  | 180 => some (47, aliasMap165)
  | 181 => some (94, aliasMap166)
  | 182 => some (75, aliasMap167)
  | 183 => some (47, aliasMap168)
  | 185 => some (36, aliasMap169)
  | 186 => some (36, aliasMap170)
  | 187 => some (36, aliasMap171)
  | 188 => some (36, aliasMap172)
  | 191 => some (190, aliasMap173)
  | 197 => some (195, aliasMap174)
  | 207 => some (205, aliasMap175)
  | 209 => some (194, aliasMap176)
  | 211 => some (196, aliasMap177)
  | _ => none

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockRoots_0 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 0 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockRoots_16 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 16 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockRoots_32 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 32 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockRoots_48 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 48 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockRoots_64 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 64 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockRoots_80 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 80 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockRoots_96 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 96 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockRoots_112 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 112 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockRoots_128 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 128 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockRoots_144 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 144 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockRoots_160 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 160 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockRoots_176 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 176 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockRoots_192 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 192 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockRoots_208 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 208 7 = true := by decide +kernel

theorem joinRoots_0_0 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 0 32 = true :=
  @QFast.merge_blocks (QFast.symCheckRoot rootAliases fastViews fastNodes) 0 16 16 blockRoots_0 blockRoots_16

theorem joinRoots_0_32 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 32 32 = true :=
  @QFast.merge_blocks (QFast.symCheckRoot rootAliases fastViews fastNodes) 32 16 16 blockRoots_32 blockRoots_48

theorem joinRoots_0_64 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 64 32 = true :=
  @QFast.merge_blocks (QFast.symCheckRoot rootAliases fastViews fastNodes) 64 16 16 blockRoots_64 blockRoots_80

theorem joinRoots_0_96 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 96 32 = true :=
  @QFast.merge_blocks (QFast.symCheckRoot rootAliases fastViews fastNodes) 96 16 16 blockRoots_96 blockRoots_112

theorem joinRoots_0_128 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 128 32 = true :=
  @QFast.merge_blocks (QFast.symCheckRoot rootAliases fastViews fastNodes) 128 16 16 blockRoots_128 blockRoots_144

theorem joinRoots_0_160 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 160 32 = true :=
  @QFast.merge_blocks (QFast.symCheckRoot rootAliases fastViews fastNodes) 160 16 16 blockRoots_160 blockRoots_176

theorem joinRoots_0_192 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 192 23 = true :=
  @QFast.merge_blocks (QFast.symCheckRoot rootAliases fastViews fastNodes) 192 16 7 blockRoots_192 blockRoots_208

theorem joinRoots_1_0 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 0 64 = true :=
  @QFast.merge_blocks (QFast.symCheckRoot rootAliases fastViews fastNodes) 0 32 32 joinRoots_0_0 joinRoots_0_32

theorem joinRoots_1_64 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 64 64 = true :=
  @QFast.merge_blocks (QFast.symCheckRoot rootAliases fastViews fastNodes) 64 32 32 joinRoots_0_64 joinRoots_0_96

theorem joinRoots_1_128 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 128 64 = true :=
  @QFast.merge_blocks (QFast.symCheckRoot rootAliases fastViews fastNodes) 128 32 32 joinRoots_0_128 joinRoots_0_160

theorem joinRoots_2_0 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 0 128 = true :=
  @QFast.merge_blocks (QFast.symCheckRoot rootAliases fastViews fastNodes) 0 64 64 joinRoots_1_0 joinRoots_1_64

theorem joinRoots_2_128 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 128 87 = true :=
  @QFast.merge_blocks (QFast.symCheckRoot rootAliases fastViews fastNodes) 128 64 23 joinRoots_1_128 joinRoots_0_192

theorem joinRoots_3_0 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 0 215 = true :=
  @QFast.merge_blocks (QFast.symCheckRoot rootAliases fastViews fastNodes) 0 128 87 joinRoots_2_0 joinRoots_2_128

theorem certifiedRoots : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 0 215 = true := joinRoots_3_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_0 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 0 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_16 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 16 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_32 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 32 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_48 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 48 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_64 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 64 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_80 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 80 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_96 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 96 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_112 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 112 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_128 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 128 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_144 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 144 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_160 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 160 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_176 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 176 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_192 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 192 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_208 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 208 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_224 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 224 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_240 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 240 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_256 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 256 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_272 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 272 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_288 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 288 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_304 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 304 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_320 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 320 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_336 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 336 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_352 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 352 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_368 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 368 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_384 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 384 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_400 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 400 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_416 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 416 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_432 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 432 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_448 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 448 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_464 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 464 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_480 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 480 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_496 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 496 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_512 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 512 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_528 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 528 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_544 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 544 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_560 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 560 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_576 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 576 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_592 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 592 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_608 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 608 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_624 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 624 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_640 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 640 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockNodes_656 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 656 12 = true := by decide +kernel

theorem joinNodes_0_0 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 0 32 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 0 16 16 blockNodes_0 blockNodes_16

theorem joinNodes_0_32 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 32 32 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 32 16 16 blockNodes_32 blockNodes_48

theorem joinNodes_0_64 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 64 32 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 64 16 16 blockNodes_64 blockNodes_80

theorem joinNodes_0_96 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 96 32 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 96 16 16 blockNodes_96 blockNodes_112

theorem joinNodes_0_128 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 128 32 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 128 16 16 blockNodes_128 blockNodes_144

theorem joinNodes_0_160 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 160 32 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 160 16 16 blockNodes_160 blockNodes_176

theorem joinNodes_0_192 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 192 32 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 192 16 16 blockNodes_192 blockNodes_208

theorem joinNodes_0_224 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 224 32 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 224 16 16 blockNodes_224 blockNodes_240

theorem joinNodes_0_256 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 256 32 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 256 16 16 blockNodes_256 blockNodes_272

theorem joinNodes_0_288 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 288 32 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 288 16 16 blockNodes_288 blockNodes_304

theorem joinNodes_0_320 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 320 32 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 320 16 16 blockNodes_320 blockNodes_336

theorem joinNodes_0_352 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 352 32 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 352 16 16 blockNodes_352 blockNodes_368

theorem joinNodes_0_384 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 384 32 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 384 16 16 blockNodes_384 blockNodes_400

theorem joinNodes_0_416 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 416 32 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 416 16 16 blockNodes_416 blockNodes_432

theorem joinNodes_0_448 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 448 32 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 448 16 16 blockNodes_448 blockNodes_464

theorem joinNodes_0_480 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 480 32 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 480 16 16 blockNodes_480 blockNodes_496

theorem joinNodes_0_512 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 512 32 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 512 16 16 blockNodes_512 blockNodes_528

theorem joinNodes_0_544 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 544 32 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 544 16 16 blockNodes_544 blockNodes_560

theorem joinNodes_0_576 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 576 32 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 576 16 16 blockNodes_576 blockNodes_592

theorem joinNodes_0_608 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 608 32 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 608 16 16 blockNodes_608 blockNodes_624

theorem joinNodes_0_640 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 640 28 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 640 16 12 blockNodes_640 blockNodes_656

theorem joinNodes_1_0 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 0 64 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 0 32 32 joinNodes_0_0 joinNodes_0_32

theorem joinNodes_1_64 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 64 64 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 64 32 32 joinNodes_0_64 joinNodes_0_96

theorem joinNodes_1_128 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 128 64 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 128 32 32 joinNodes_0_128 joinNodes_0_160

theorem joinNodes_1_192 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 192 64 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 192 32 32 joinNodes_0_192 joinNodes_0_224

theorem joinNodes_1_256 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 256 64 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 256 32 32 joinNodes_0_256 joinNodes_0_288

theorem joinNodes_1_320 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 320 64 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 320 32 32 joinNodes_0_320 joinNodes_0_352

theorem joinNodes_1_384 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 384 64 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 384 32 32 joinNodes_0_384 joinNodes_0_416

theorem joinNodes_1_448 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 448 64 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 448 32 32 joinNodes_0_448 joinNodes_0_480

theorem joinNodes_1_512 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 512 64 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 512 32 32 joinNodes_0_512 joinNodes_0_544

theorem joinNodes_1_576 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 576 64 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 576 32 32 joinNodes_0_576 joinNodes_0_608

theorem joinNodes_2_0 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 0 128 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 0 64 64 joinNodes_1_0 joinNodes_1_64

theorem joinNodes_2_128 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 128 128 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 128 64 64 joinNodes_1_128 joinNodes_1_192

theorem joinNodes_2_256 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 256 128 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 256 64 64 joinNodes_1_256 joinNodes_1_320

theorem joinNodes_2_384 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 384 128 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 384 64 64 joinNodes_1_384 joinNodes_1_448

theorem joinNodes_2_512 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 512 128 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 512 64 64 joinNodes_1_512 joinNodes_1_576

theorem joinNodes_3_0 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 0 256 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 0 128 128 joinNodes_2_0 joinNodes_2_128

theorem joinNodes_3_256 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 256 256 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 256 128 128 joinNodes_2_256 joinNodes_2_384

theorem joinNodes_3_512 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 512 156 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 512 128 28 joinNodes_2_512 joinNodes_0_640

theorem joinNodes_4_0 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 0 512 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 0 256 256 joinNodes_3_0 joinNodes_3_256

theorem joinNodes_5_0 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 0 668 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 0 512 156 joinNodes_4_0 joinNodes_3_512

theorem certifiedNodes : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 0 668 = true := joinNodes_5_0

def bMatches (z : Option View) : Bool :=
  match z with
  | none => false
  | some v => vg v == (0xeeeaeae0eea0e8a0 : Word) && vk v == 9 && (vs v).toFinset == Direct64.cols.toFinset

theorem rootNegative : ¬ CoreSigned.build signedOps (0xeeeaeae0eea0e8a0 : BitVec 64) 9 Direct64.cols.toFinset := by
  have shape : bMatches (QFast.get fastViews 214) = true := by decide +kernel
  cases ev : QFast.get fastViews 214 with
  | none => simp [ev, bMatches] at shape
  | some v =>
    have valid := QFast.symCertified rootAliases fastViews fastNodes certifiedRoots certifiedNodes ev
    simp only [ev,bMatches,Bool.and_eq_true,beq_iff_eq] at shape
    change ¬ CoreSigned.build signedOps (vg v) (vk v) (vs v).toFinset at valid
    rwa [shape.1.1,shape.1.2,shape.2] at valid
end SignedProjection
end PEqualNP.Outside.L_meta_93664_aux

open PEqualNP.Outside.L_meta_93664_aux in
theorem PEqualNP.Outside.L_meta_93664 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008372960 * 2 ^ 32 + 4003522720) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008372960 * 2 ^ 32 + 4003522720) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) :=
  LowerSymSix.finish SignedProjection.rootNegative
