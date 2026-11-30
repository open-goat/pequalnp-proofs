import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_92822_aux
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
  ⟨[⟨.and,[5,3]⟩, ⟨.and,[2,5]⟩, ⟨.or,[0,4]⟩, ⟨.and,[0,3]⟩, ⟨.and,[8,1]⟩, ⟨.and,[2,1]⟩, ⟨.or,[6,0]⟩, ⟨.and,[4,12]⟩, ⟨.or,[10,7]⟩, ⟨.or,[13,11]⟩, ⟨.and,[15,14]⟩, ⟨.or,[9,16]⟩],17⟩

theorem size : witness.size = 12 := rfl

theorem monotone : Monotone2 witness := by
  simp [Monotone2,witness]

set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) =
    Nat.testBit (4276677312 * 2 ^ 32 + 3939019392) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel

end LowerSymSix

namespace Direct64
open PEqualNP.CircuitLowerBounds SignedProjection
abbrev W := BitVec 64
abbrev basicOps (a b : W) := signedOps a b
abbrev goal : W := ~~~0xfee8eac0eac8aa80
open CoreSigned (build)
def tableB (x : Fin 6 → Bool) :=
  Nat.testBit (4276677312 * 2 ^ 32 + 3939019392) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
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

theorem low (reject : ¬ build basicOps (0xfee8eac0eac8aa80 : W) 10 cols.toFinset)
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = tableB x) : 10 < binaryCost gs := by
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
    (reject : ¬ CoreSigned.build SignedProjection.signedOps (0xfee8eac0eac8aa80 : BitVec 64) 10 Direct64.cols.toFinset) :
∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276677312 * 2 ^ 32 + 3939019392) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276677312 * 2 ^ 32 + 3939019392) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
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

def ew0 : Word := 0x2288
def ew1 : Word := 0x30c0
def ew2 : Word := 0x32c8
def ew3 : Word := 0x606000
def ew4 : Word := 0x880088
def ew5 : Word := 0xaa00aa
def ew6 : Word := 0xc000c0
def ew7 : Word := 0xc800c8
def ew8 : Word := 0xcc0000
def ew9 : Word := 0xcc0088
def ew10 : Word := 0xcc00cc
def ew11 : Word := 0xf000f0
def ew12 : Word := 0xff0000
def ew13 : Word := 0x2080208
def ew14 : Word := 0x30c0000
def ew15 : Word := 0x30c0208
def ew16 : Word := 0x6600000
def ew17 : Word := 0xaa00aa0
def ew18 : Word := 0xcc00cc0
def ew19 : Word := 0xf000f00
def ew20 : Word := 0xff00000
def ew21 : Word := 0x10401040
def ew22 : Word := 0x104030c0
def ew23 : Word := 0x11440000
def ew24 : Word := 0x12001200
def ew25 : Word := 0x12480000
def ew26 : Word := 0x134c0000
def ew27 : Word := 0x20802080
def ew28 : Word := 0x22880000
def ew29 : Word := 0x22882288
def ew30 : Word := 0x30c00000
def ew31 : Word := 0x30c02080
def ew32 : Word := 0x30c030c0
def ew33 : Word := 0x32c80000
def ew34 : Word := 0x32c830c0
def ew35 : Word := 0x32c832c8
def ew36 : Word := 0x33003300
def ew37 : Word := 0x330033c0
def ew38 : Word := 0x330c3300
def ew39 : Word := 0x33803380
def ew40 : Word := 0x33883300
def ew41 : Word := 0x33cc0000
def ew42 : Word := 0x33cc2080
def ew43 : Word := 0x33cc2288
def ew44 : Word := 0x33cc30c0
def ew45 : Word := 0x40404040
def ew46 : Word := 0x44444444
def ew47 : Word := 0x44884488
def ew48 : Word := 0x50505050
def ew49 : Word := 0x5050f0f0
def ew50 : Word := 0x50a050a0
def ew51 : Word := 0x55005500
def ew52 : Word := 0x55550000
def ew53 : Word := 0x55aa0000
def ew54 : Word := 0x5f5f0000
def ew55 : Word := 0x60006000
def ew56 : Word := 0x60600000
def ew57 : Word := 0x60604040
def ew58 : Word := 0x60606060
def ew59 : Word := 0x66006600
def ew60 : Word := 0x66660000
def ew61 : Word := 0x80088008
def ew62 : Word := 0x88888888
def ew63 : Word := 0xa00a0000
def ew64 : Word := 0xa00aa00a
def ew65 : Word := 0xa0a0a0a0
def ew66 : Word := 0xaa0000aa
def ew67 : Word := 0xaaaa0000
def ew68 : Word := 0xaaaaaaaa
def ew69 : Word := 0xc000c000
def ew70 : Word := 0xc00c0000
def ew71 : Word := 0xc00cc00c
def ew72 : Word := 0xc0c0c0c0
def ew73 : Word := 0xcc0000cc
def ew74 : Word := 0xcc00cc00
def ew75 : Word := 0xcccc0000
def ew76 : Word := 0xcccccccc
def ew77 : Word := 0xf0000000
def ew78 : Word := 0xf00000f0
def ew79 : Word := 0xf000f000
def ew80 : Word := 0xf00f0000
def ew81 : Word := 0xf0f00000
def ew82 : Word := 0xf0f0f0f0
def ew83 : Word := 0xff000000
def ew84 : Word := 0xff00ff00
def ew85 : Word := 0xffff0000
def ew86 : Word := 0x8800008800
def ew87 : Word := 0xa00000a000
def ew88 : Word := 0xaa0000aa00
def ew89 : Word := 0xc0000000c0
def ew90 : Word := 0xc00000c000
def ew91 : Word := 0xcc00000000
def ew92 : Word := 0xcc0000cc00
def ew93 : Word := 0xf000000000
def ew94 : Word := 0xf00000f000
def ew95 : Word := 0xff00000000
def ew96 : Word := 0x44004400440
def ew97 : Word := 0x66000000000
def ew98 : Word := 0xaa000000aa0
def ew99 : Word := 0xcc000000cc0
def ew100 : Word := 0xf0000000f00
def ew101 : Word := 0xff000000000
def ew102 : Word := 0x104010401040
def ew103 : Word := 0x120000001200
def ew104 : Word := 0x120012001200
def ew105 : Word := 0x124800000000
def ew106 : Word := 0x228800000000
def ew107 : Word := 0x228800002288
def ew108 : Word := 0x30c000000000
def ew109 : Word := 0x30c0000030c0
def ew110 : Word := 0x330000000000
def ew111 : Word := 0x330000003300
def ew112 : Word := 0x338800003388
def ew113 : Word := 0x33cc00000000
def ew114 : Word := 0x404000004040
def ew115 : Word := 0x440044004400
def ew116 : Word := 0x444400000000
def ew117 : Word := 0x444400004444
def ew118 : Word := 0x444444444444
def ew119 : Word := 0x480000004800
def ew120 : Word := 0x484800000000
def ew121 : Word := 0x484800004848
def ew122 : Word := 0x500050005000
def ew123 : Word := 0x505000005050
def ew124 : Word := 0x5a0000005a00
def ew125 : Word := 0x5a5a00000000
def ew126 : Word := 0x600000006000
def ew127 : Word := 0x606000000000
def ew128 : Word := 0x606000004040
def ew129 : Word := 0x606000006060
def ew130 : Word := 0x660000000000
def ew131 : Word := 0x660000006600
def ew132 : Word := 0x666600000000
def ew133 : Word := 0x880000000088
def ew134 : Word := 0x888800008888
def ew135 : Word := 0xa00aa00a0000
def ew136 : Word := 0xa0a00000a0a0
def ew137 : Word := 0xc000000000c0
def ew138 : Word := 0xc00cc00c0000
def ew139 : Word := 0xc0c00000c0c0
def ew140 : Word := 0xc8c80000c8c8
def ew141 : Word := 0xcc0000000000
def ew142 : Word := 0xcc000000cc00
def ew143 : Word := 0xcccc00000000
def ew144 : Word := 0xf0000000f000
def ew145 : Word := 0xf000f0000000
def ew146 : Word := 0xf00f00000000
def ew147 : Word := 0xf0f000000000
def ew148 : Word := 0xa000aa000a000
def ew149 : Word := 0xa00a00a00a000
def ew150 : Word := 0xa00aa0a00aa00
def ew151 : Word := 0xaa000000aa000
def ew152 : Word := 0xc000cc000c000
def ew153 : Word := 0xc000ccc00cc00
def ew154 : Word := 0xc00c00c00c000
def ew155 : Word := 0xcc000000cc000
def ew156 : Word := 0xcc00c000cc00c
def ew157 : Word := 0xf0000000f0000
def ew158 : Word := 0xf00000f000000
def ew159 : Word := 0xf0000f0000000
def ew160 : Word := 0xf000f00000000
def ew161 : Word := 0xf00f000000000
def ew162 : Word := 0xf00ff00000000
def ew163 : Word := 0xff00000000000
def ew164 : Word := 0x20002000200020
def ew165 : Word := 0x20002000800080
def ew166 : Word := 0x20008000200080
def ew167 : Word := 0x22000000880000
def ew168 : Word := 0x22002200880088
def ew169 : Word := 0x22002288008800
def ew170 : Word := 0x22008800220088
def ew171 : Word := 0x22008822008800
def ew172 : Word := 0x2200aa002200aa
def ew173 : Word := 0x2200aa2200aa00
def ew174 : Word := 0x22880000228800
def ew175 : Word := 0x28002800280028
def ew176 : Word := 0x2a002a2a002a00
def ew177 : Word := 0x30000000300000
def ew178 : Word := 0x30000000c00000
def ew179 : Word := 0x30003000000000
def ew180 : Word := 0x30003000c000c0
def ew181 : Word := 0x300030c000c000
def ew182 : Word := 0x300030f000f000
def ew183 : Word := 0x3000c000000000
def ew184 : Word := 0x3000c0003000c0
def ew185 : Word := 0x3000c03000c000
def ew186 : Word := 0x30c0000030c000
def ew187 : Word := 0x33000000000000
def ew188 : Word := 0x33000000330000
def ew189 : Word := 0x33000000cc0000
def ew190 : Word := 0x33000033000000
def ew191 : Word := 0x330000cc000000
def ew192 : Word := 0x33003300000000
def ew193 : Word := 0x3300cc00000000
def ew194 : Word := 0x3300ff00000000
def ew195 : Word := 0x33cc0000000000
def ew196 : Word := 0x3f003f00000000
def ew197 : Word := 0x40004000400040
def ew198 : Word := 0x440000cccc0000
def ew199 : Word := 0x44004400440044
def ew200 : Word := 0x44004444004400
def ew201 : Word := 0x4400cc004400cc
def ew202 : Word := 0x44440000444400
def ew203 : Word := 0x44440000888800
def ew204 : Word := 0x44444400888888
def ew205 : Word := 0x48000000480000
def ew206 : Word := 0x48004800000000
def ew207 : Word := 0x48004848004800
def ew208 : Word := 0x4c004c4c004c00
def ew209 : Word := 0x50005050005000
def ew210 : Word := 0x50500000a0a000
def ew211 : Word := 0x540000fcfc0000
def ew212 : Word := 0x55000000aa0000
def ew213 : Word := 0x55550000000000
def ew214 : Word := 0x5a00005a000000
def ew215 : Word := 0x5a005a00000000
def ew216 : Word := 0x60000000600000
def ew217 : Word := 0x60006000000000
def ew218 : Word := 0x60006000600060
def ew219 : Word := 0x60006060006000
def ew220 : Word := 0x60600000000000
def ew221 : Word := 0x60600000606000
def ew222 : Word := 0x66000000660000
def ew223 : Word := 0x66000066000000
def ew224 : Word := 0x66006600000000
def ew225 : Word := 0x66660000000000
def ew226 : Word := 0x70007070007000
def ew227 : Word := 0x77000000770000
def ew228 : Word := 0x80004000800040
def ew229 : Word := 0x80008000400040
def ew230 : Word := 0x88004400880044
def ew231 : Word := 0x88004488004400
def ew232 : Word := 0x88008800000000
def ew233 : Word := 0x88008800440044
def ew234 : Word := 0x88008800880088
def ew235 : Word := 0x88008844004400
def ew236 : Word := 0x88008888008800
def ew237 : Word := 0xa00000000000a0
def ew238 : Word := 0xa00000000a0000
def ew239 : Word := 0xa0000000500000
def ew240 : Word := 0xa0000000a00000
def ew241 : Word := 0xa0005000000000
def ew242 : Word := 0xa0005000a00050
def ew243 : Word := 0xa00050a0005000
def ew244 : Word := 0xa000a000000000
def ew245 : Word := 0xa000a000500050
def ew246 : Word := 0xa000a000a000a0
def ew247 : Word := 0xa000a050005000
def ew248 : Word := 0xa000a0a000a000
def ew249 : Word := 0xa0a00000a0a000
def ew250 : Word := 0xaa000000000000
def ew251 : Word := 0xaa0000000000aa
def ew252 : Word := 0xaa00000000aa00
def ew253 : Word := 0xaa000000550000
def ew254 : Word := 0xaa000000aa0000
def ew255 : Word := 0xaa000055000000
def ew256 : Word := 0xaa0000aa000000
def ew257 : Word := 0xaa005500000000
def ew258 : Word := 0xaa00aa00000000
def ew259 : Word := 0xaa00aa00aa00aa
def ew260 : Word := 0xaa00aaaa00aa00
def ew261 : Word := 0xc00000000000c0
def ew262 : Word := 0xc00000000c0000
def ew263 : Word := 0xc000c000c000c0
def ew264 : Word := 0xc000c0c000c000
def ew265 : Word := 0xc0c00000c0c000
def ew266 : Word := 0xcc000000000000
def ew267 : Word := 0xcc0000000000cc
def ew268 : Word := 0xcc00000000cc00
def ew269 : Word := 0xcc000000cc0000
def ew270 : Word := 0xcc0000cc000000
def ew271 : Word := 0xcc008800cc0088
def ew272 : Word := 0xcc00cc00000000
def ew273 : Word := 0xcc00cc00cc00cc
def ew274 : Word := 0xcc00cccc00cc00
def ew275 : Word := 0xea000000ea0000
def ew276 : Word := 0xf0000000000000
def ew277 : Word := 0xf00000000000f0
def ew278 : Word := 0xf000000000f000
def ew279 : Word := 0xf0000000f00000
def ew280 : Word := 0xf00000f0000000
def ew281 : Word := 0xf000a000f000a0
def ew282 : Word := 0xf000f000000000
def ew283 : Word := 0xf000f000a000a0
def ew284 : Word := 0xf000f000f00000
def ew285 : Word := 0xf000f000f000f0
def ew286 : Word := 0xf000f0f000f000
def ew287 : Word := 0xf0f00000000000
def ew288 : Word := 0xfe000000aa0000
def ew289 : Word := 0xff000000000000
def ew290 : Word := 0xff000000ff0000
def ew291 : Word := 0xff0000ff000000
def ew292 : Word := 0xff00ff00000000
def ew293 : Word := 0x2020000aaaa0000
def ew294 : Word := 0x208020820802080
def ew295 : Word := 0x220022008800880
def ew296 : Word := 0x220088002200880
def ew297 : Word := 0x30003000c000c00
def ew298 : Word := 0x300030030003000
def ew299 : Word := 0x3000c0003000c00
def ew300 : Word := 0x3020000ffaa0000
def ew301 : Word := 0x30c000030c00000
def ew302 : Word := 0x30c030c00000000
def ew303 : Word := 0x330000003300000
def ew304 : Word := 0x33000000cc00000
def ew305 : Word := 0x330033000000000
def ew306 : Word := 0x3300cc000000000
def ew307 : Word := 0x400040004000400
def ew308 : Word := 0x400040008000800
def ew309 : Word := 0x400040044004400
def ew310 : Word := 0x400440004004400
def ew311 : Word := 0x400440044004400
def ew312 : Word := 0x404000008080000
def ew313 : Word := 0x404040400000000
def ew314 : Word := 0x404040408080808
def ew315 : Word := 0x404040480808080
def ew316 : Word := 0x404404008088080
def ew317 : Word := 0x440000004400000
def ew318 : Word := 0x440044000000000
def ew319 : Word := 0x440044004400440
def ew320 : Word := 0x50000000a000000
def ew321 : Word := 0x500000055000000
def ew322 : Word := 0x500050005000500
def ew323 : Word := 0x50005000a000a00
def ew324 : Word := 0x5000500a000a000
def ew325 : Word := 0x50050000a00a000
def ew326 : Word := 0x500550000000000
def ew327 : Word := 0x505000000000000
def ew328 : Word := 0x50500000a0a0000
def ew329 : Word := 0x5050000a0a00000
def ew330 : Word := 0x505050500000000
def ew331 : Word := 0x505505000000000
def ew332 : Word := 0x550000005500000
def ew333 : Word := 0x550055000000000
def ew334 : Word := 0x600060006000600
def ew335 : Word := 0x660000000000000
def ew336 : Word := 0x660000006600000
def ew337 : Word := 0x660060006000600
def ew338 : Word := 0x660066000000000
def ew339 : Word := 0x660066006600000
def ew340 : Word := 0x808000000000808
def ew341 : Word := 0x808080800000000
def ew342 : Word := 0x808080808080808
def ew343 : Word := 0x808080820202020
def ew344 : Word := 0x808080880808080
def ew345 : Word := 0x808202008082020
def ew346 : Word := 0x820082008200820
def ew347 : Word := 0x880044008800440
def ew348 : Word := 0x880088004400440
def ew349 : Word := 0x880088008800880
def ew350 : Word := 0xa000000000a0000
def ew351 : Word := 0xa0005000a000500
def ew352 : Word := 0xa000a0005000500
def ew353 : Word := 0xa0a000000000000
def ew354 : Word := 0xa0a00000a0a0000
def ew355 : Word := 0xa0a0000a0a00000
def ew356 : Word := 0xa0a0a0a00000000
def ew357 : Word := 0xa0a0a0a0a0a0a0a
def ew358 : Word := 0xa0a0a0aa0a0a0a0
def ew359 : Word := 0xaa0000000000aa0
def ew360 : Word := 0xaa0000005500000
def ew361 : Word := 0xaa000000aa00000
def ew362 : Word := 0xaa0055000000000
def ew363 : Word := 0xaa00aa000000000
def ew364 : Word := 0xaa00aa00aa00aa0
def ew365 : Word := 0xc00000000000c00
def ew366 : Word := 0xc000000000c0000
def ew367 : Word := 0xc000c0000000000
def ew368 : Word := 0xc000c000c000c00
def ew369 : Word := 0xc000c0030003000
def ew370 : Word := 0xc000c00c000c000
def ew371 : Word := 0xc0030000c003000
def ew372 : Word := 0xc0c000000000000
def ew373 : Word := 0xc0c00000c0c0000
def ew374 : Word := 0xc0c000030300000
def ew375 : Word := 0xc0c0000c0c00000
def ew376 : Word := 0xc0c08080c0c0808
def ew377 : Word := 0xc0c0c0c00000000
def ew378 : Word := 0xc0c0c0c0c0c0c0c
def ew379 : Word := 0xc0c0c0cc0c0c0c0
def ew380 : Word := 0xc0c0c0ccccccccc
def ew381 : Word := 0xc0c303000000000
def ew382 : Word := 0xc3000000c300000
def ew383 : Word := 0xc300c3000000000
def ew384 : Word := 0xcae00000cae0000
def ew385 : Word := 0xcc0000000000cc0
def ew386 : Word := 0xcc000000cc00000
def ew387 : Word := 0xcc00cc000000000
def ew388 : Word := 0xcc00cc00cc00cc0
def ew389 : Word := 0xe0c00000e0c0000
def ew390 : Word := 0xeee00000eee0000
def ew391 : Word := 0xf00000000000000
def ew392 : Word := 0xf00000000000f00
def ew393 : Word := 0xf0000000f000000
def ew394 : Word := 0xf000000f0000000
def ew395 : Word := 0xf000f0000000000
def ew396 : Word := 0xf000f000f000f00
def ew397 : Word := 0xf000f00f000f000
def ew398 : Word := 0xf0e00000c0c0000
def ew399 : Word := 0xf0f000000000000
def ew400 : Word := 0xf0f00000f0f0000
def ew401 : Word := 0xf0f0000f0f00000
def ew402 : Word := 0xf0f0f0f00000000
def ew403 : Word := 0xff0000000000000
def ew404 : Word := 0xff000000ff00000
def ew405 : Word := 0xff00f000f000f00
def ew406 : Word := 0xff00ff000000000
def ew407 : Word := 0x1000100010001000
def ew408 : Word := 0x1000100050005000
def ew409 : Word := 0x1000104010001040
def ew410 : Word := 0x1000500010005000
def ew411 : Word := 0x1000500050005000
def ew412 : Word := 0x1010101010101010
def ew413 : Word := 0x1010101020202020
def ew414 : Word := 0x1010101080808080
def ew415 : Word := 0x1010404020208080
def ew416 : Word := 0x1010808010108080
def ew417 : Word := 0x1030000010300000
def ew418 : Word := 0x1040000010400000
def ew419 : Word := 0x1040104000000000
def ew420 : Word := 0x1040104010001000
def ew421 : Word := 0x1040104010401040
def ew422 : Word := 0x1040104020802080
def ew423 : Word := 0x1040208010402080
def ew424 : Word := 0x1080108010801080
def ew425 : Word := 0x1100000055000000
def ew426 : Word := 0x1100110011001100
def ew427 : Word := 0x1100110022002200
def ew428 : Word := 0x1100110088008800
def ew429 : Word := 0x1100220011002200
def ew430 : Word := 0x1100440022008800
def ew431 : Word := 0x1100550000000000
def ew432 : Word := 0x110055002200aa00
def ew433 : Word := 0x1100880011008800
def ew434 : Word := 0x1111000011110000
def ew435 : Word := 0x1111000022220000
def ew436 : Word := 0x1111000088880000
def ew437 : Word := 0x1111111100000000
def ew438 : Word := 0x1111444400000000
def ew439 : Word := 0x1111888800000000
def ew440 : Word := 0x1144000011440000
def ew441 : Word := 0x1144000022880000
def ew442 : Word := 0x1144110011441100
def ew443 : Word := 0x1144114400000000
def ew444 : Word := 0x1144228800000000
def ew445 : Word := 0x1155000022aa0000
def ew446 : Word := 0x1188000011880000
def ew447 : Word := 0x1188118800000000
def ew448 : Word := 0x1200000012000000
def ew449 : Word := 0x1200120000000000
def ew450 : Word := 0x1200120012001200
def ew451 : Word := 0x1200124800000000
def ew452 : Word := 0x1248000000000000
def ew453 : Word := 0x1248000000480000
def ew454 : Word := 0x1248000012480000
def ew455 : Word := 0x1248000012481200
def ew456 : Word := 0x1248004800000000
def ew457 : Word := 0x1248120012001200
def ew458 : Word := 0x1248120012481200
def ew459 : Word := 0x1248124800000000
def ew460 : Word := 0x1248124800001200
def ew461 : Word := 0x1248124800480000
def ew462 : Word := 0x1248124812001200
def ew463 : Word := 0x1248124812480000
def ew464 : Word := 0x1400140014001400
def ew465 : Word := 0x1400140028002800
def ew466 : Word := 0x1414000028280000
def ew467 : Word := 0x1414141400000000
def ew468 : Word := 0x143c0000143c0000
def ew469 : Word := 0x1500000015000000
def ew470 : Word := 0x1500000055000000
def ew471 : Word := 0x1500150000000000
def ew472 : Word := 0x1500550000000000
def ew473 : Word := 0x1800180018001800
def ew474 : Word := 0x1818000018180000
def ew475 : Word := 0x1818181800000000
def ew476 : Word := 0x2002200280088008
def ew477 : Word := 0x2008200820082008
def ew478 : Word := 0x2020000002020000
def ew479 : Word := 0x2020000020200000
def ew480 : Word := 0x2020080820200808
def ew481 : Word := 0x2020202000000000
def ew482 : Word := 0x2020202008080808
def ew483 : Word := 0x2020202020202020
def ew484 : Word := 0x2020202080808080
def ew485 : Word := 0x2020808002020808
def ew486 : Word := 0x2020808020208080
def ew487 : Word := 0x2080020820800208
def ew488 : Word := 0x2080208002080208
def ew489 : Word := 0x2080208010401040
def ew490 : Word := 0x2080208020802080
def ew491 : Word := 0x2200008822000088
def ew492 : Word := 0x2200220000880088
def ew493 : Word := 0x2200220011001100
def ew494 : Word := 0x2200880000220088
def ew495 : Word := 0x2222000000000000
def ew496 : Word := 0x2222000000008888
def ew497 : Word := 0x2222000022220000
def ew498 : Word := 0x2222000088880000
def ew499 : Word := 0x2222222200000000
def ew500 : Word := 0x2222222222222222
def ew501 : Word := 0x2222222288888888
def ew502 : Word := 0x2222888800000000
def ew503 : Word := 0x2222888822228888
def ew504 : Word := 0x2288000000002288
def ew505 : Word := 0x2288000011440000
def ew506 : Word := 0x2288228800000000
def ew507 : Word := 0x2288228822882288
def ew508 : Word := 0x22cc228822cc2288
def ew509 : Word := 0x2400240024002400
def ew510 : Word := 0x2424000024240000
def ew511 : Word := 0x2424242400000000
def ew512 : Word := 0x2800280000280028
def ew513 : Word := 0x2800280028002800
def ew514 : Word := 0x2828000028280000
def ew515 : Word := 0x2828282800000000
def ew516 : Word := 0x2828282828282828
def ew517 : Word := 0x2a2a00002a2a0000
def ew518 : Word := 0x3000000003000000
def ew519 : Word := 0x3000000030000000
def ew520 : Word := 0x300000c0300000c0
def ew521 : Word := 0x3000030030000300
def ew522 : Word := 0x30000c0030000c00
def ew523 : Word := 0x3000300000000000
def ew524 : Word := 0x3000300000300030
def ew525 : Word := 0x3000300000c000c0
def ew526 : Word := 0x3000300003000300
def ew527 : Word := 0x300030000c000c00
def ew528 : Word := 0x3000300030003000
def ew529 : Word := 0x30003000c000c000
def ew530 : Word := 0x300030c0300030c0
def ew531 : Word := 0x3000c000003000c0
def ew532 : Word := 0x3000c00003000c00
def ew533 : Word := 0x3000c0003000c000
def ew534 : Word := 0x3000f0003000f000
def ew535 : Word := 0x30030000c00c0000
def ew536 : Word := 0x3003300300000000
def ew537 : Word := 0x300c0000300c0000
def ew538 : Word := 0x300c300c00000000
def ew539 : Word := 0x300f0000300f0000
def ew540 : Word := 0x3030000000000000
def ew541 : Word := 0x303000000000c0c0
def ew542 : Word := 0x3030000003030000
def ew543 : Word := 0x303000000c0c0000
def ew544 : Word := 0x3030000030300000
def ew545 : Word := 0x30300000c0c00000
def ew546 : Word := 0x30300c0c00000000
def ew547 : Word := 0x3030303000000000
def ew548 : Word := 0x3030303030303030
def ew549 : Word := 0x30303030c0c0c0c0
def ew550 : Word := 0x30303030f0f0f0f0
def ew551 : Word := 0x3030c0c000000000
def ew552 : Word := 0x3030c0c03030c0c0
def ew553 : Word := 0x30c00000000030c0
def ew554 : Word := 0x30c00000030c0000
def ew555 : Word := 0x30c0000030c00000
def ew556 : Word := 0x30c0030c00000000
def ew557 : Word := 0x30c0300030c03000
def ew558 : Word := 0x30c030c000000000
def ew559 : Word := 0x30c030c030c030c0
def ew560 : Word := 0x3222000032220000
def ew561 : Word := 0x3300000000000000
def ew562 : Word := 0x3300000000003300
def ew563 : Word := 0x330000000000cc00
def ew564 : Word := 0x3300000000330000
def ew565 : Word := 0x3300000000cc0000
def ew566 : Word := 0x3300000033000000
def ew567 : Word := 0x33000000cc000000
def ew568 : Word := 0x330000cc00000000
def ew569 : Word := 0x3300330000000000
def ew570 : Word := 0x3300330033003300
def ew571 : Word := 0x33003300cc00cc00
def ew572 : Word := 0x330033c0330033c0
def ew573 : Word := 0x3300cc0000000000
def ew574 : Word := 0x3300cc003300cc00
def ew575 : Word := 0x3322000033220000
def ew576 : Word := 0x3333000000000000
def ew577 : Word := 0x3333000033330000
def ew578 : Word := 0x33330000cccc0000
def ew579 : Word := 0x3333333300000000
def ew580 : Word := 0x3333cccc00000000
def ew581 : Word := 0x3344330033443300
def ew582 : Word := 0x3388338833883388
def ew583 : Word := 0x33c0330033c03300
def ew584 : Word := 0x33cc000000000000
def ew585 : Word := 0x33cc000033cc0000
def ew586 : Word := 0x33cc00c033cc00c0
def ew587 : Word := 0x33cc228833cc2288
def ew588 : Word := 0x33cc330033cc3300
def ew589 : Word := 0x33cc33cc00000000
def ew590 : Word := 0x33cc33cc22882288
def ew591 : Word := 0x3c000000003c0000
def ew592 : Word := 0x3c0000003c000000
def ew593 : Word := 0x3c003c0000000000
def ew594 : Word := 0x3c003c003c003c00
def ew595 : Word := 0x3c2800003c280000
def ew596 : Word := 0x3c283c283c283c28
def ew597 : Word := 0x3c3c000000000000
def ew598 : Word := 0x3c3c00003c3c0000
def ew599 : Word := 0x3c3c3c3c00000000
def ew600 : Word := 0x3f0000003f000000
def ew601 : Word := 0x3f003f003f003f00
def ew602 : Word := 0x3f2a00003f2a0000
def ew603 : Word := 0x3f3f000000000000
def ew604 : Word := 0x4000000040000000
def ew605 : Word := 0x4000004040000040
def ew606 : Word := 0x4000400000000000
def ew607 : Word := 0x4000400040004000
def ew608 : Word := 0x4004400440044004
def ew609 : Word := 0x4004400480088008
def ew610 : Word := 0x4008400840084008
def ew611 : Word := 0x4010401040104010
def ew612 : Word := 0x4020402040204020
def ew613 : Word := 0x4040101080802020
def ew614 : Word := 0x4040404008080808
def ew615 : Word := 0x4040404040404040
def ew616 : Word := 0x4040404080808080
def ew617 : Word := 0x4080408040804080
def ew618 : Word := 0x4400000000000000
def ew619 : Word := 0x4400000000440000
def ew620 : Word := 0x4400000044000000
def ew621 : Word := 0x4400004400000000
def ew622 : Word := 0x4400004444000044
def ew623 : Word := 0x4400004488000088
def ew624 : Word := 0x4400110088002200
def ew625 : Word := 0x4400440000000000
def ew626 : Word := 0x4400440000440044
def ew627 : Word := 0x4400440000880088
def ew628 : Word := 0x4400440044004400
def ew629 : Word := 0x4400440088008800
def ew630 : Word := 0x4411000044110000
def ew631 : Word := 0x4411441100000000
def ew632 : Word := 0x4422000044220000
def ew633 : Word := 0x4422442200000000
def ew634 : Word := 0x4444000000000000
def ew635 : Word := 0x4444000000008888
def ew636 : Word := 0x4444000044440000
def ew637 : Word := 0x4444000088880000
def ew638 : Word := 0x4444111100000000
def ew639 : Word := 0x4444404044444040
def ew640 : Word := 0x4444444400000000
def ew641 : Word := 0x4444444444444444
def ew642 : Word := 0x4444444488888888
def ew643 : Word := 0x4488000044880000
def ew644 : Word := 0x4488448800000000
def ew645 : Word := 0x4488448844884488
def ew646 : Word := 0x44cc000044cc0000
def ew647 : Word := 0x4800004848000048
def ew648 : Word := 0x4800480000480048
def ew649 : Word := 0x4800480048004800
def ew650 : Word := 0x4848000048480000
def ew651 : Word := 0x4848484800000000
def ew652 : Word := 0x4848484848484848
def ew653 : Word := 0x5000000000000000
def ew654 : Word := 0x5000000000500000
def ew655 : Word := 0x5000000050000000
def ew656 : Word := 0x5000005050000050
def ew657 : Word := 0x50000050a00000a0
def ew658 : Word := 0x5000500000000000
def ew659 : Word := 0x5000500000500050
def ew660 : Word := 0x5000500000a000a0
def ew661 : Word := 0x500050000a000a00
def ew662 : Word := 0x5000500050005000
def ew663 : Word := 0x50005000a000a000
def ew664 : Word := 0x5005000050050000
def ew665 : Word := 0x50050000a00a0000
def ew666 : Word := 0x5005500500000000
def ew667 : Word := 0x500a0000500a0000
def ew668 : Word := 0x500a500a00000000
def ew669 : Word := 0x5050000000000000
def ew670 : Word := 0x505000000000a0a0
def ew671 : Word := 0x505000000a0a0000
def ew672 : Word := 0x5050000050500000
def ew673 : Word := 0x50500000a0a00000
def ew674 : Word := 0x5050505000000000
def ew675 : Word := 0x5050505050505050
def ew676 : Word := 0x50505050a0a0a0a0
def ew677 : Word := 0x50a0000050a00000
def ew678 : Word := 0x50a050a000000000
def ew679 : Word := 0x50a050a050a050a0
def ew680 : Word := 0x50f0000050f00000
def ew681 : Word := 0x5444000054440000
def ew682 : Word := 0x5454000054540000
def ew683 : Word := 0x54fc000054fc0000
def ew684 : Word := 0x5500000000000000
def ew685 : Word := 0x550000000000aa00
def ew686 : Word := 0x5500000000aa0000
def ew687 : Word := 0x5500000055000000
def ew688 : Word := 0x55000000aa000000
def ew689 : Word := 0x5500005500000000
def ew690 : Word := 0x5500550000000000
def ew691 : Word := 0x5500550055005500
def ew692 : Word := 0x55005500aa00aa00
def ew693 : Word := 0x5555000000000000
def ew694 : Word := 0x5555000055550000
def ew695 : Word := 0x55550000aaaa0000
def ew696 : Word := 0x5555555500000000
def ew697 : Word := 0x55aa000000000000
def ew698 : Word := 0x55aa000055aa0000
def ew699 : Word := 0x55aa55aa00000000
def ew700 : Word := 0x55ff000000000000
def ew701 : Word := 0x5a000000005a0000
def ew702 : Word := 0x5a0000005a000000
def ew703 : Word := 0x5a00005a00000000
def ew704 : Word := 0x5a005a0000000000
def ew705 : Word := 0x5a005a005a005a00
def ew706 : Word := 0x5a5a000000000000
def ew707 : Word := 0x5a5a00005a5a0000
def ew708 : Word := 0x5a5a5a5a00000000
def ew709 : Word := 0x6000006060000060
def ew710 : Word := 0x6000600000600060
def ew711 : Word := 0x6000600060006000
def ew712 : Word := 0x6000600060406040
def ew713 : Word := 0x6000604060006040
def ew714 : Word := 0x6040604060406040
def ew715 : Word := 0x6060000060600000
def ew716 : Word := 0x6060404060604040
def ew717 : Word := 0x6060606000000000
def ew718 : Word := 0x6060606040404040
def ew719 : Word := 0x6060606060600000
def ew720 : Word := 0x6060606060606060
def ew721 : Word := 0x6600000000660000
def ew722 : Word := 0x6600000066000000
def ew723 : Word := 0x6600006600000000
def ew724 : Word := 0x6600220022002200
def ew725 : Word := 0x6600660000000000
def ew726 : Word := 0x6600660066006600
def ew727 : Word := 0x6666000000000000
def ew728 : Word := 0x6666000066660000
def ew729 : Word := 0x6666666600000000
def ew730 : Word := 0x7070000070700000
def ew731 : Word := 0x7350000073500000
def ew732 : Word := 0x7700000077000000
def ew733 : Word := 0x7777000000000000
def ew734 : Word := 0x8008400480084004
def ew735 : Word := 0x8008800820022002
def ew736 : Word := 0x8008800840044004
def ew737 : Word := 0x8008800880088008
def ew738 : Word := 0x8008c00c8008c00c
def ew739 : Word := 0x8020802080208020
def ew740 : Word := 0x8080404080804040
def ew741 : Word := 0x8080808040404040
def ew742 : Word := 0x8484000084840000
def ew743 : Word := 0x8484848400000000
def ew744 : Word := 0x8484848484848484
def ew745 : Word := 0x8800008888000088
def ew746 : Word := 0x8800880000880088
def ew747 : Word := 0x8800880044004400
def ew748 : Word := 0x8800880088008800
def ew749 : Word := 0x8822000088220000
def ew750 : Word := 0x8822882200000000
def ew751 : Word := 0x8822882288228822
def ew752 : Word := 0x8888000000008888
def ew753 : Word := 0x8888000022220000
def ew754 : Word := 0x8888000044440000
def ew755 : Word := 0x8888000088880000
def ew756 : Word := 0x88888080ccccc0c0
def ew757 : Word := 0x8888888800000000
def ew758 : Word := 0x8888888844444444
def ew759 : Word := 0x8888888888888888
def ew760 : Word := 0x88888888cccccccc
def ew761 : Word := 0x8c8c88888c8c8888
def ew762 : Word := 0x8c8c8c8c8c8c8c8c
def ew763 : Word := 0x9000900090009000
def ew764 : Word := 0x9009000090090000
def ew765 : Word := 0x9009900900000000
def ew766 : Word := 0x9090909000000000
def ew767 : Word := 0x9090909090909090
def ew768 : Word := 0x9900990000000000
def ew769 : Word := 0x9900990099009900
def ew770 : Word := 0x9999000000000000
def ew771 : Word := 0x9999000099990000
def ew772 : Word := 0x9999999900000000
def ew773 : Word := 0xa00000a0a00000a0
def ew774 : Word := 0xa0005000a0005000
def ew775 : Word := 0xa000a000000a000a
def ew776 : Word := 0xa000a00000a000a0
def ew777 : Word := 0xa000a00050005000
def ew778 : Word := 0xa000a000a000a000
def ew779 : Word := 0xa00a00000000a00a
def ew780 : Word := 0xa00a000050050000
def ew781 : Word := 0xa00a0000a00a0000
def ew782 : Word := 0xa00a500500000000
def ew783 : Word := 0xa00aa00a00000000
def ew784 : Word := 0xa00aa00aa00aa00a
def ew785 : Word := 0xa0a000000000a0a0
def ew786 : Word := 0xa0a000000a0a0000
def ew787 : Word := 0xa0a0000050500000
def ew788 : Word := 0xa0a00000a0a00000
def ew789 : Word := 0xa0a0505000000000
def ew790 : Word := 0xa0a0a0a000000000
def ew791 : Word := 0xa0a0a0a00a0a0a0a
def ew792 : Word := 0xa0a0a0a050505050
def ew793 : Word := 0xa0a0a0a0a0a0a0a0
def ew794 : Word := 0xa0a0a0a0f0f0f0f0
def ew795 : Word := 0xa5000000a5000000
def ew796 : Word := 0xa500a50000000000
def ew797 : Word := 0xa500a500a500a500
def ew798 : Word := 0xa5a5000000000000
def ew799 : Word := 0xa5a50000a5a50000
def ew800 : Word := 0xa5a5a5a500000000
def ew801 : Word := 0xaa00000000aa0000
def ew802 : Word := 0xaa00000055000000
def ew803 : Word := 0xaa000000aa000000
def ew804 : Word := 0xaa00aa0000000000
def ew805 : Word := 0xaa00aa0000aa00aa
def ew806 : Word := 0xaa00aa0055005500
def ew807 : Word := 0xaa00aa00aa00aa00
def ew808 : Word := 0xaaaa000000000000
def ew809 : Word := 0xaaaa00000000aaaa
def ew810 : Word := 0xaaaa000055550000
def ew811 : Word := 0xaaaa0000aaaa0000
def ew812 : Word := 0xaaaaaaaa00000000
def ew813 : Word := 0xaaaaaaaaaaaaaaaa
def ew814 : Word := 0xae0c0000ae0c0000
def ew815 : Word := 0xaeae0000aeae0000
def ew816 : Word := 0xafaa0000afaa0000
def ew817 : Word := 0xb00b0000b00b0000
def ew818 : Word := 0xb0b0b0b0b0b0b0b0
def ew819 : Word := 0xbbaa0000bbaa0000
def ew820 : Word := 0xc00000c0c00000c0
def ew821 : Word := 0xc000c000000c000c
def ew822 : Word := 0xc000c00000c000c0
def ew823 : Word := 0xc000c00030003000
def ew824 : Word := 0xc000c000c000c000
def ew825 : Word := 0xc00c00000000c00c
def ew826 : Word := 0xc00c000030030000
def ew827 : Word := 0xc00c0000c00c0000
def ew828 : Word := 0xc00cc00c00000000
def ew829 : Word := 0xc00cc00cc00cc00c
def ew830 : Word := 0xc0300000c0300000
def ew831 : Word := 0xc030c03000000000
def ew832 : Word := 0xc030c030c030c030
def ew833 : Word := 0xc0c000000000c0c0
def ew834 : Word := 0xc0c000000c0c0000
def ew835 : Word := 0xc0c0000030300000
def ew836 : Word := 0xc0c00000c0c00000
def ew837 : Word := 0xc0c0c0c000000000
def ew838 : Word := 0xc0c0c0c00c0c0c0c
def ew839 : Word := 0xc0c0c0c0c0c0c0c0
def ew840 : Word := 0xc0cc8088c0cc8088
def ew841 : Word := 0xc0ea0000c0ea0000
def ew842 : Word := 0xc4c4c0c0c4c4c0c0
def ew843 : Word := 0xc8c8c8c8c8c8c8c8
def ew844 : Word := 0xcc0000000000cc00
def ew845 : Word := 0xcc00000000cc0000
def ew846 : Word := 0xcc00000033000000
def ew847 : Word := 0xcc000000cc000000
def ew848 : Word := 0xcc0000cc00000000
def ew849 : Word := 0xcc008800cc008800
def ew850 : Word := 0xcc00cc0000000000
def ew851 : Word := 0xcc00cc0000cc00cc
def ew852 : Word := 0xcc00cc00cc00cc00
def ew853 : Word := 0xcc33000000000000
def ew854 : Word := 0xcc330000cc330000
def ew855 : Word := 0xcc33cc3300000000
def ew856 : Word := 0xccc0ccc0ccc0ccc0
def ew857 : Word := 0xcccc000000000000
def ew858 : Word := 0xcccc00000000cccc
def ew859 : Word := 0xcccc0000cccc0000
def ew860 : Word := 0xcccc8888cccc8888
def ew861 : Word := 0xccccc0c000000000
def ew862 : Word := 0xccccc0c0ccccc0c0
def ew863 : Word := 0xccccc8c8ccccc8c8
def ew864 : Word := 0xcccccccc00000000
def ew865 : Word := 0xcccccccc88888888
def ew866 : Word := 0xcccccccccccccccc
def ew867 : Word := 0xccee0000ccee0000
def ew868 : Word := 0xccfc0000ccfc0000
def ew869 : Word := 0xdcdc0000dcdc0000
def ew870 : Word := 0xe00ea00ae00ea00a
def ew871 : Word := 0xe0c00000e0c00000
def ew872 : Word := 0xe0e00000e0e00000
def ew873 : Word := 0xea000000ea000000
def ew874 : Word := 0xeac00000eac00000
def ew875 : Word := 0xeaea0000eaea0000
def ew876 : Word := 0xeaeaeaeaeaeaeaea
def ew877 : Word := 0xecec0000ecec0000
def ew878 : Word := 0xee000000ee000000
def ew879 : Word := 0xeeaa0000eeaa0000
def ew880 : Word := 0xeecc0000eecc0000
def ew881 : Word := 0xeeee0000eeee0000
def ew882 : Word := 0xeeeeeeeeaaaaaaaa
def ew883 : Word := 0xf00000000000f000
def ew884 : Word := 0xf0000000000f0000
def ew885 : Word := 0xf000000000f00000
def ew886 : Word := 0xf00000000f000000
def ew887 : Word := 0xf0000000f0000000
def ew888 : Word := 0xf00000f000000000
def ew889 : Word := 0xf000f00000000000
def ew890 : Word := 0xf000f00000f000f0
def ew891 : Word := 0xf000f0000f000f00
def ew892 : Word := 0xf000f000f000f000
def ew893 : Word := 0xf00f000000000000
def ew894 : Word := 0xf00f0000f00f0000
def ew895 : Word := 0xf00ff00f00000000
def ew896 : Word := 0xf0c0f0c0f0c0f0c0
def ew897 : Word := 0xf0f0000000000000
def ew898 : Word := 0xf0f000000000f0f0
def ew899 : Word := 0xf0f000000f0f0000
def ew900 : Word := 0xf0f00000f0f00000
def ew901 : Word := 0xf0f0a0a0a0a0a0a0
def ew902 : Word := 0xf0f0f0f000000000
def ew903 : Word := 0xf0f0f0f0f0f0f0f0
def ew904 : Word := 0xf3a20000f3a20000
def ew905 : Word := 0xf5f5000000000000
def ew906 : Word := 0xf8f80000f8f80000
def ew907 : Word := 0xfaaa0000faaa0000
def ew908 : Word := 0xfaf00000faf00000
def ew909 : Word := 0xfafa0000fafa0000
def ew910 : Word := 0xfafafafaaaaaaaaa
def ew911 : Word := 0xfc540000fc540000
def ew912 : Word := 0xfca80000fca80000
def ew913 : Word := 0xfccc0000fccc0000
def ew914 : Word := 0xfcfc000000000000
def ew915 : Word := 0xfcfc0000fcfc0000
def ew916 : Word := 0xfefc0000fefc0000
def ew917 : Word := 0xfefe0000aaaa0000
def ew918 : Word := 0xff00000000000000
def ew919 : Word := 0xff0000000000ff00
def ew920 : Word := 0xff00000000ff0000
def ew921 : Word := 0xff000000ff000000
def ew922 : Word := 0xff00ff0000000000
def ew923 : Word := 0xff00ff00ff00ff00
def ew924 : Word := 0xff33000000000000
def ew925 : Word := 0xff880000ff880000
def ew926 : Word := 0xffaa000000000000
def ew927 : Word := 0xffaa0000ffaa0000
def ew928 : Word := 0xffc00000ffc00000
def ew929 : Word := 0xffc0ffc0ffc0ffc0
def ew930 : Word := 0xffcc0000ffcc0000
def ew931 : Word := 0xffea0000ffea0000
def ew932 : Word := 0xffee0000cccc0000
def ew933 : Word := 0xfff0000000000000
def ew934 : Word := 0xfff00000fff00000
def ew935 : Word := 0xfffa0000f0f00000
def ew936 : Word := 0xfffc0000ff000000
def ew937 : Word := 0xffff000000000000
def ew938 : Word := 0xffff0000ffff0000
def ew939 : Word := 0xffffffff00000000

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
def labelsBlock20 : Array Nat := #[0x4fd,0x501,0x505,0x509,0x50d,0x511,0x515,0x519,0x51d,0x521,0x525,0x529,0x52d,0x531,0x535,0x539]
def labelsBlock21 : Array Nat := #[0x53d,0x541,0x545,0x549,0x54d,0x551,0x555,0x559,0x55d,0x561,0x565,0x569,0x56d,0x571,0x575,0x579]
def labelsBlock22 : Array Nat := #[0x57d,0x581,0x585,0x589,0x58d,0x591,0x595,0x599,0x59d,0x5a1,0x5a5,0x5a9,0x5ad,0x5b1,0x5b5,0x5b9]
def labelsBlock23 : Array Nat := #[0x5bd,0x5c1,0x5c5,0x5c9,0x5cd,0x5d1,0x5d5,0x5d9,0x5dd,0x5e1,0x5e5,0x5e9,0x5ed,0x5f1,0x5f5,0x5f9]
def labelsBlock24 : Array Nat := #[0x5fd,0x601,0x605,0x609,0x60d,0x611,0x615,0x619,0x61d,0x621,0x625,0x629,0x62d,0x631,0x635,0x639]
def labelsBlock25 : Array Nat := #[0x63d,0x641,0x645,0x649,0x64d,0x651,0x655,0x659,0x65d,0x661,0x665,0x669,0x66d,0x671,0x675,0x679]
def labelsBlock26 : Array Nat := #[0x67d,0x681,0x685,0x689,0x68d,0x691,0x695,0x699,0x69d,0x6a1,0x6a5,0x6a9,0x6ad,0x6b1,0x6b5,0x6b9]
def labelsBlock27 : Array Nat := #[0x6bd,0x6c1,0x6c5,0x6c9,0x6cd,0x6d1,0x6d5,0x6d9,0x6dd,0x6e1,0x6e5,0x6e9,0x6ed,0x6f1,0x6f5,0x6f9]
def labelsBlock28 : Array Nat := #[0x6fd,0x700,0x701,0x704,0x705,0x708,0x709,0x70c,0x70d,0x710,0x711,0x714,0x715,0x718,0x719,0x71d]
def labelsBlock29 : Array Nat := #[0x721,0x725,0x729,0x72d,0x81c,0x900,0x904,0x908,0x90c,0x910,0x914,0x918,0x920,0xa00,0xa1c,0xa24]
def labelsBlock30 : Array Nat := #[0xb00,0xb04,0xb08,0xb0c,0xb14,0xb18,0xb20,0xb28,0xc1c,0xc24,0xc2c,0xd00,0xd04,0xd0c,0xd10,0xd14]
def labelsBlock31 : Array Nat := #[0xd18,0xd20,0xd28,0xd30,0xe00,0xe1c,0xe24,0xe2c,0xe34,0xf00,0xf04,0xf0c,0xf14,0xf18,0xf28,0xf30]
def labelsBlock32 : Array Nat := #[0xf38,0x1002,0x1006,0x100a,0x100e,0x1012,0x1016,0x101a,0x101e,0x1022,0x1026,0x102a,0x102e,0x1032,0x1036,0x103a]
def labelsBlock33 : Array Nat := #[0x103e,0x1042,0x1046,0x104a,0x104e,0x1052,0x1056,0x105a,0x105e,0x1062,0x1066,0x106a,0x106e,0x1072,0x1076,0x107a]
def labelsBlock34 : Array Nat := #[0x107e,0x1082,0x1086,0x108a,0x108e,0x1092,0x1096,0x109a,0x109e,0x10a2,0x10a6,0x10aa,0x10ae,0x10b2,0x10ba,0x10be]
def labelsBlock35 : Array Nat := #[0x10c2,0x10c6,0x10ca,0x10ce,0x10d2,0x10d6,0x10da,0x10de,0x10e2,0x10e6,0x10ea,0x10ee,0x10f2,0x10f6,0x10fa,0x10fe]
def labelsBlock36 : Array Nat := #[0x1100,0x1102,0x1106,0x110a,0x110e,0x1112,0x1116,0x111a,0x111c,0x111e,0x1122,0x1124,0x1126,0x112a,0x112c,0x112e]
def labelsBlock37 : Array Nat := #[0x1132,0x1134,0x1136,0x113a,0x113e,0x1142,0x1146,0x114a,0x114e,0x1152,0x1156,0x115a,0x115e,0x1162,0x1166,0x116a]
def labelsBlock38 : Array Nat := #[0x116e,0x1172,0x1176,0x117a,0x117e,0x1182,0x1186,0x118a,0x118e,0x1192,0x1196,0x119a,0x119e,0x11a2,0x11a6,0x11aa]
def labelsBlock39 : Array Nat := #[0x11ae,0x11b2,0x11b6,0x11ba,0x11be,0x11c2,0x11c6,0x11ca,0x11ce,0x11d2,0x11d6,0x11da,0x11de,0x11e2,0x11e6,0x11ea]
def labelsBlock40 : Array Nat := #[0x11ee,0x11f2,0x11f6,0x11fa,0x11fe,0x1202,0x1206,0x120a,0x120e,0x1212,0x1216,0x121a,0x121c,0x121e,0x1222,0x1224]
def labelsBlock41 : Array Nat := #[0x1226,0x122a,0x1232,0x1236,0x123a,0x123c,0x123e,0x1242,0x1246,0x124a,0x124e,0x1252,0x1256,0x125a,0x125e,0x1262]
def labelsBlock42 : Array Nat := #[0x1266,0x126a,0x126e,0x1272,0x1276,0x127a,0x127e,0x1282,0x1286,0x128a,0x128e,0x1292,0x1296,0x129a,0x129e,0x12a2]
def labelsBlock43 : Array Nat := #[0x12a6,0x12aa,0x12ae,0x12b2,0x12b6,0x12ba,0x12be,0x12c2,0x12c6,0x12ca,0x12ce,0x12d2,0x12d6,0x12da,0x12de,0x12e2]
def labelsBlock44 : Array Nat := #[0x12e6,0x12ea,0x12ee,0x12f2,0x12f6,0x12fa,0x12fe,0x1300,0x1302,0x1304,0x1306,0x1308,0x130a,0x130c,0x130e,0x1312]
def labelsBlock45 : Array Nat := #[0x1314,0x1316,0x1318,0x131a,0x131e,0x1320,0x1322,0x1326,0x132a,0x132e,0x1330,0x1332,0x1336,0x133a,0x133e,0x1340]
def labelsBlock46 : Array Nat := #[0x1342,0x1344,0x1346,0x1348,0x134a,0x134e,0x1352,0x1356,0x135a,0x135e,0x1362,0x1366,0x136a,0x136e,0x1372,0x1376]
def labelsBlock47 : Array Nat := #[0x137a,0x137e,0x1382,0x1386,0x138a,0x138e,0x1392,0x1396,0x139a,0x139e,0x13a2,0x13a6,0x13aa,0x13ae,0x13b2,0x13b6]
def labelsBlock48 : Array Nat := #[0x13ba,0x13be,0x13c2,0x13c6,0x13ca,0x13ce,0x141c,0x144c,0x1500,0x151c,0x1524,0x1534,0x154c,0x1600,0x1608,0x160c]
def labelsBlock49 : Array Nat := #[0x1610,0x1614,0x1618,0x1620,0x1630,0x1638,0x1640,0x1644,0x1648,0x1650,0x1654,0x1700,0x1714,0x1718,0x1744,0x1748]
def labelsBlock50 : Array Nat := #[0x1750,0x1754,0x1824,0x1834,0x184c,0x1858,0x1900,0x1904,0x190c,0x1914,0x1920,0x1928,0x1930,0x1940,0x1944,0x1948]
def labelsBlock51 : Array Nat := #[0x1950,0x1954,0x1960,0x1a2c,0x1a4c,0x1a58,0x1a64,0x1b00,0x1b04,0x1b0c,0x1b28,0x1b44,0x1b48,0x1b60,0x1b68,0x1c1c]
def labelsBlock52 : Array Nat := #[0x1c24,0x1c34,0x1c4c,0x1c58,0x1c64,0x1d00,0x1d04,0x1d0c,0x1d14,0x1d18,0x1d20,0x1d30,0x1d38,0x1d44,0x1d50,0x1d54]
def labelsBlock53 : Array Nat := #[0x1d60,0x1d68,0x1d70,0x1e00,0x1e08,0x1e10,0x1e18,0x1e28,0x1e30,0x1e38,0x1e40,0x1e48,0x1e50,0x1e54,0x1e60,0x1e68]
def labelsBlock54 : Array Nat := #[0x1e70,0x1f54,0x1f68,0x2024,0x2124,0x212c,0x2134,0x2164,0x221c,0x2224,0x222c,0x224c,0x231c,0x2324,0x232c,0x233c]
def labelsBlock55 : Array Nat := #[0x234c,0x236c,0x241c,0x2434,0x251c,0x2524,0x2534,0x253c,0x2600,0x2608,0x260c,0x2610,0x2614,0x2618,0x2620,0x2628]
def labelsBlock56 : Array Nat := #[0x2630,0x2638,0x2650,0x2680,0x2688,0x268c,0x2690,0x2694,0x2700,0x2708,0x270c,0x2710,0x2714,0x2718,0x2748,0x2784]
def labelsBlock57 : Array Nat := #[0x278c,0x2790,0x2794,0x2824,0x2834,0x2864,0x2898,0x2900,0x2904,0x290c,0x2914,0x2920,0x2928,0x2930,0x2944,0x2984]
def labelsBlock58 : Array Nat := #[0x298c,0x2994,0x29a0,0x2a00,0x2a2c,0x2a98,0x2aa4,0x2b00,0x2b04,0x2b0c,0x2b28,0x2b84,0x2b88,0x2b8c,0x2ba8,0x2c1c]
def labelsBlock59 : Array Nat := #[0x2c24,0x2c34,0x2c58,0x2c74,0x2c98,0x2ca4,0x2d00,0x2d04,0x2d14,0x2d18,0x2d28,0x2d30,0x2d38,0x2d54,0x2d84,0x2d90]
def labelsBlock60 : Array Nat := #[0x2d94,0x2da0,0x2db0,0x2e00,0x2e08,0x2e10,0x2e18,0x2e28,0x2e30,0x2e38,0x2e88,0x2ea0,0x2ea8,0x2eb0,0x304c,0x3064]
def labelsBlock61 : Array Nat := #[0x3100,0x3124,0x314c,0x3164,0x31a4,0x324c,0x3258,0x3298,0x32b8,0x3300,0x3308,0x330c,0x3344,0x3348,0x3354,0x3368]
def labelsBlock62 : Array Nat := #[0x3384,0x3388,0x338c,0x33c0,0x33c4,0x33c8,0x3458,0x3498,0x3500,0x3504,0x3510,0x3514,0x3544,0x3550,0x3554,0x3570]
def labelsBlock63 : Array Nat := #[0x3584,0x358c,0x3590,0x3594,0x35c0,0x35c4,0x35c8,0x35d0,0x3600,0x3630,0x3648,0x3650,0x3668,0x3670,0x3688,0x3690]
def labelsBlock64 : Array Nat := #[0x36a8,0x36b0,0x36c8,0x36d0,0x3824,0x3864,0x3900,0x3944,0x3960,0x3968,0x3970,0x39c4,0x39c8,0x39e0,0x3a00,0x3a08]
def labelsBlock65 : Array Nat := #[0x3a28,0x3a48,0x3a60,0x3a68,0x3a88,0x3aa0,0x3aa8,0x3ac0,0x3ac4,0x3ac8,0x3ad0,0x3ae0,0x3c00,0x3c20,0x3c30,0x3c48]
def labelsBlock66 : Array Nat := #[0x3c50,0x3c54,0x3c60,0x3c70,0x3ca0,0x3cb0,0x3cc0,0x3cc8,0x3cd0,0x3ce0,0x3e48,0x4100aa,0x4100be,0x41012e,0x41018e,0x4101c6]
def labelsBlock67 : Array Nat := #[0x410242,0x4102ce,0x41035a,0x410366,0x41036e,0x410382,0x41038a,0x410396,0x41039a,0x41039e,0x4200ba,0x420116,0x42012a,0x42012e,0x420146,0x4201c6]
def labelsBlock68 : Array Nat := #[0x42020e,0x42026a,0x4202a6,0x4202b2,0x4202ce,0x42037a,0x420382,0x4210be,0x421116,0x42112e,0x4211c6,0x42120e,0x421242,0x4212a6,0x4212ce,0x42133e]
def labelsBlock69 : Array Nat := #[0x421372,0x421376,0x42137a,0x42137e,0x421382,0x4213a6,0x4213b6,0x4213c6,0x4213ca,0x4213ce,0x4300ce,0x430146,0x43017a,0x43018e,0x43019a,0x4301c6]
def labelsBlock70 : Array Nat := #[0x43020e,0x430242,0x430272,0x430296,0x4302ce,0x430356,0x4310be,0x4310ce,0x4310d6,0x431106,0x431122,0x43119a,0x4311c6,0x43120e,0x431242,0x431296]
def labelsBlock71 : Array Nat := #[0x431312,0x43133e,0x431356,0x4320ae,0x4320b2,0x43212e,0x432146,0x432156,0x43218e,0x4321c6,0x4321ee,0x43220e,0x432242,0x432296,0x4322a2,0x4322ba]
def labelsBlock72 : Array Nat := #[0x4322ce,0x43231e,0x432336,0x43233e,0x432356,0x44035a,0x44038a,0x4403be,0x44135a,0x441366,0x44136e,0x441372,0x441376,0x44137a,0x4413a2,0x4413be]
def labelsBlock73 : Array Nat := #[0x442372,0x442376,0x44237a,0x5100a2,0x5100a6,0x5100e6,0x5100f2,0x51013a,0x510146,0x51015a,0x51019e,0x5101c6,0x5101ce,0x510242,0x510312,0x510366]
def labelsBlock74 : Array Nat := #[0x51036e,0x510382,0x5200e6,0x520116,0x52015a,0x52019e,0x5201c6,0x5201e2,0x520312,0x52037a,0x520382,0x5210ee,0x5210f2,0x521116,0x52113a,0x521142]
def labelsBlock75 : Array Nat := #[0x5211c6,0x5211ce,0x5211e2,0x52120e,0x5212b2,0x521312,0x521366,0x52136e,0x5213ba,0x5300de,0x5300e2,0x5300e6,0x530116,0x53015a,0x530196,0x5301c6]
def labelsBlock76 : Array Nat := #[0x53020e,0x530242,0x530272,0x530312,0x5310f2,0x531116,0x5311c6,0x53120e,0x5312b2,0x531312,0x5321c6,0x5321f2,0x53220e,0x53223a,0x532246,0x5322b2]
def labelsBlock77 : Array Nat := #[0x532312,0x540366,0x54036e,0x5403be,0x6100ba,0x610116,0x61013a,0x61019a,0x6101c6,0x6101ce,0x610286,0x610296,0x6102b2,0x61035a,0x61038a,0x61039a]
def labelsBlock78 : Array Nat := #[0x6200ba,0x6200ee,0x620116,0x6201c6,0x6201e2,0x62020e,0x620286,0x620296,0x6202b2,0x621116,0x6211c6,0x6211ce,0x6211e2,0x62120e,0x621242,0x621262]
def labelsBlock79 : Array Nat := #[0x621296,0x621372,0x621376,0x62137a,0x621382,0x6213aa,0x6213ba,0x6300ba,0x630196,0x63019a,0x6301c6,0x6301ca,0x63020e,0x630222,0x630286,0x630296]
def labelsBlock80 : Array Nat := #[0x6310e2,0x63119a,0x6311c6,0x63120e,0x631242,0x631262,0x631296,0x632196,0x6321c6,0x63220e,0x632242,0x632262,0x6322b2,0x632312,0x64035a,0x64038a]
def labelsBlock81 : Array Nat := #[0x64039e,0x64135a,0x641366,0x64136e,0x64139e,0x6413b2,0x6413be,0x6413c2,0x7100a2,0x710116,0x710132,0x71019a,0x71019e,0x7101c6,0x7101ce,0x710242]
def labelsBlock82 : Array Nat := #[0x710296,0x71033e,0x71035a,0x710366,0x71036e,0x710372,0x710376,0x71037a,0x710382,0x71038a,0x71039a,0x7200e6,0x720116,0x720132,0x720156,0x72015a]
def labelsBlock83 : Array Nat := #[0x72019e,0x7201c6,0x7201e2,0x72020e,0x720296,0x720312,0x72033e,0x720372,0x720376,0x72037a,0x720382,0x7210ee,0x7210f2,0x721116,0x72113a,0x7211c6]
def labelsBlock84 : Array Nat := #[0x7211ce,0x7211e2,0x721242,0x721262,0x721296,0x7212b2,0x721312,0x721366,0x72136e,0x721372,0x721376,0x72137a,0x721382,0x7300de,0x7300e2,0x7300e6]
def labelsBlock85 : Array Nat := #[0x730102,0x730106,0x730116,0x730132,0x730156,0x73019a,0x73019e,0x7301c6,0x7301ee,0x73020e,0x730242,0x730256,0x730296,0x73033e,0x7310f2,0x731116]
def labelsBlock86 : Array Nat := #[0x73113a,0x73119a,0x7311aa,0x7311c6,0x7311da,0x731202,0x73120e,0x731242,0x731262,0x731296,0x7312ce,0x73211a,0x732172,0x7321c6,0x732202,0x73220e]
def labelsBlock87 : Array Nat := #[0x732242,0x732262,0x732296,0x740366,0x74036e,0x740372,0x740376,0x74037a,0x74039e,0x7403a2,0x7403b2,0x7403b6,0x7403ba,0x7403be,0x7403ce,0x74139e]
def labelsBlock88 : Array Nat := #[0x7413be,0x10844237a,0x10861037a,0x10862037a,0x10874037a,0x11013119a,0x1101311c6,0x110131296,0x1103211c6,0x1105201c6,0x110530296,0x110821372,0x110821376,0x11082137a,0x110831262,0x1109311c6]
def labelsBlock89 : Array Nat := #[0x110d1019a,0x110d101ce,0x110d201c6,0x110d201e2,0x11452037a,0x114720372,0x114720376,0x11472037a,0x114720382,0x14802137a,0x1481101c6,0x1485201c6,0x148531312,0x1487201c6,0x14c020196,0x14c3311c6]
def labelsBlock90 : Array Nat := #[0x14c5101c6,0x14c5301c6,0x150021116,0x1500211c6,0x1500311c6,0x1500321c6,0x1502211c6,0x1503311c6,0x1503321c6,0x150420116,0x1504201c6,0x1504301c6,0x1504321c6,0x1504322a2,0x1504322ba,0x15043231e]
def labelsBlock91 : Array Nat := #[0x150432336,0x1506301c6,0x1506321c6,0x1507201c6,0x150810116,0x1508101c6,0x1508301c6,0x15083020e,0x150b101c6,0x150b3120e,0x150c101c6,0x150c211c6,0x150e101c6,0x154021372,0x154021376,0x15402137a]
def labelsBlock92 : Array Nat := #[0x154021382,0x154041366,0x15404136e,0x154041372,0x154041376,0x15404137a,0x154042372,0x154042376,0x15404237a,0x15422137a,0x15481035a,0x154c2137a,0x154c21382,0x1900211c6,0x1901311c6,0x1904301c6]
def labelsBlock93 : Array Nat := #[0x190432262,0x19063220e,0x1908101c6,0x1908301c6,0x190a101c6,0x190c101c6,0x190c211c6,0x190f101c6,0x194442372,0x194442376,0x19444237a,0x194720372,0x194720376,0x19472037a,0x194720382,0x194740366]
def labelsBlock94 : Array Nat := #[0x19474036e,0x194740372,0x194740376,0x19474037a,0x19481035a,0x194841372,0x194841376,0x19484137a,0x194b10372,0x194b10376,0x194b1037a,0x194b10382,0x194b40372,0x194b40376,0x194b4037a,0x194c2137a]
def labelsBlock95 : Array Nat := #[0x194c21382,0x1c81211c6,0x1cc5301c6,0x1d002137a,0x1d00311c6,0x1d01211c6,0x1d05301c6,0x1d09101c6,0x1d09301c6,0x1d0b101c6,0x1d0d101c6,0x1d0d20116,0x1d0d21116,0x1d0d211c6]

def labelsGet (i : Nat) : Nat :=
  if i < 768 then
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
            if i < 736 then
              labelsBlock45.getD (i-720) 3
            else
              if i < 752 then
                labelsBlock46.getD (i-736) 3
              else
                labelsBlock47.getD (i-752) 3
  else
    if i < 1152 then
      if i < 960 then
        if i < 864 then
          if i < 816 then
            if i < 784 then
              labelsBlock48.getD (i-768) 3
            else
              if i < 800 then
                labelsBlock49.getD (i-784) 3
              else
                labelsBlock50.getD (i-800) 3
          else
            if i < 832 then
              labelsBlock51.getD (i-816) 3
            else
              if i < 848 then
                labelsBlock52.getD (i-832) 3
              else
                labelsBlock53.getD (i-848) 3
        else
          if i < 912 then
            if i < 880 then
              labelsBlock54.getD (i-864) 3
            else
              if i < 896 then
                labelsBlock55.getD (i-880) 3
              else
                labelsBlock56.getD (i-896) 3
          else
            if i < 928 then
              labelsBlock57.getD (i-912) 3
            else
              if i < 944 then
                labelsBlock58.getD (i-928) 3
              else
                labelsBlock59.getD (i-944) 3
      else
        if i < 1056 then
          if i < 1008 then
            if i < 976 then
              labelsBlock60.getD (i-960) 3
            else
              if i < 992 then
                labelsBlock61.getD (i-976) 3
              else
                labelsBlock62.getD (i-992) 3
          else
            if i < 1024 then
              labelsBlock63.getD (i-1008) 3
            else
              if i < 1040 then
                labelsBlock64.getD (i-1024) 3
              else
                labelsBlock65.getD (i-1040) 3
        else
          if i < 1104 then
            if i < 1072 then
              labelsBlock66.getD (i-1056) 3
            else
              if i < 1088 then
                labelsBlock67.getD (i-1072) 3
              else
                labelsBlock68.getD (i-1088) 3
          else
            if i < 1120 then
              labelsBlock69.getD (i-1104) 3
            else
              if i < 1136 then
                labelsBlock70.getD (i-1120) 3
              else
                labelsBlock71.getD (i-1136) 3
    else
      if i < 1344 then
        if i < 1248 then
          if i < 1200 then
            if i < 1168 then
              labelsBlock72.getD (i-1152) 3
            else
              if i < 1184 then
                labelsBlock73.getD (i-1168) 3
              else
                labelsBlock74.getD (i-1184) 3
          else
            if i < 1216 then
              labelsBlock75.getD (i-1200) 3
            else
              if i < 1232 then
                labelsBlock76.getD (i-1216) 3
              else
                labelsBlock77.getD (i-1232) 3
        else
          if i < 1296 then
            if i < 1264 then
              labelsBlock78.getD (i-1248) 3
            else
              if i < 1280 then
                labelsBlock79.getD (i-1264) 3
              else
                labelsBlock80.getD (i-1280) 3
          else
            if i < 1312 then
              labelsBlock81.getD (i-1296) 3
            else
              if i < 1328 then
                labelsBlock82.getD (i-1312) 3
              else
                labelsBlock83.getD (i-1328) 3
      else
        if i < 1440 then
          if i < 1392 then
            if i < 1360 then
              labelsBlock84.getD (i-1344) 3
            else
              if i < 1376 then
                labelsBlock85.getD (i-1360) 3
              else
                labelsBlock86.getD (i-1376) 3
          else
            if i < 1408 then
              labelsBlock87.getD (i-1392) 3
            else
              if i < 1424 then
                labelsBlock88.getD (i-1408) 3
              else
                labelsBlock89.getD (i-1424) 3
        else
          if i < 1488 then
            if i < 1456 then
              labelsBlock90.getD (i-1440) 3
            else
              if i < 1472 then
                labelsBlock91.getD (i-1456) 3
              else
                labelsBlock92.getD (i-1472) 3
          else
            if i < 1504 then
              labelsBlock93.getD (i-1488) 3
            else
              if i < 1520 then
                labelsBlock94.getD (i-1504) 3
              else
                labelsBlock95.getD (i-1520) 3

def decodeHints (enc i : Nat) := labelsGet ((enc >>> (i * 11)) % 2048)
def localHints (stride dict enc i : Nat) : Nat :=
  let q := (enc >>> (stride*i)) % (2^stride)
  labelsGet ((dict >>> (11*q)) % 2048)

def viewsBlock0 : Array View := #[
  ⟨0x4400440044004400,⟨10,by decide⟩,0x4400400040000000,[ew607,ew620,ew625],3,decodeHints 0xd7dacb53792f0e07353⟩,
  ⟨0x5000500050005000,⟨12,by decide⟩,0x5000400040000000,[ew607,ew655,ew658],3,decodeHints 0x0⟩,
  ⟨0x5500000055000000,⟨24,by decide⟩,0x5400000040000000,[ew620,ew655,ew684],3,decodeHints 0x0⟩,
  ⟨0x5500550000000000,⟨40,by decide⟩,0x5400400000000000,[ew625,ew658,ew684],3,decodeHints 0x0⟩,
  ⟨0x5555000000000000,⟨48,by decide⟩,0x5440000000000000,[ew634,ew669,ew684],3,decodeHints 0x0⟩,
  ⟨0xaa00aa00000000,⟨33,by decide⟩,0xa8008000000000,[ew232,ew244,ew250],3,decodeHints 0x0⟩,
  ⟨0x3030000030300000,⟨20,by decide⟩,0x3020000020000000,[ew479,ew519,ew540],3,decodeHints 0x0⟩,
  ⟨0x3030303000000000,⟨36,by decide⟩,0x3020200000000000,[ew481,ew523,ew540],3,decodeHints 0x0⟩,
  ⟨0x3333000000000000,⟨48,by decide⟩,0x3220000000000000,[ew495,ew540,ew561],3,decodeHints 0x0⟩,
  ⟨0xc0c0c0c00000000,⟨34,by decide⟩,0xc08080000000000,[ew341,ew367,ew372],3,decodeHints 0x0⟩,
  ⟨0xcc00cc,⟨2,by decide⟩,0xc80080,[ew4,ew6,ew8],3,decodeHints 0x0⟩,
  ⟨0xf0f000000000000,⟨48,by decide⟩,0xe08000000000000,[ew353,ew372,ew391],3,decodeHints 0x0⟩,
  ⟨0xff000000000000,⟨48,by decide⟩,0xe8000000000000,[ew250,ew266,ew276],3,decodeHints 0x0⟩,
  ⟨0x440044004400440,⟨6,by decide⟩,0x440004000400000,[ew307,ew317,ew318],3,decodeHints 0x0⟩,
  ⟨0x4400004444000044,⟨2,by decide⟩,0x4400004040000000,[ew605,ew620,ew621],3,decodeHints 0x0⟩,
  ⟨0x1040104010401040,⟨6,by decide⟩,0x1040004000400000,[ew407,ew418,ew419],3,decodeHints 0x0⟩
]
def viewsBlock1 : Array View := #[
  ⟨0x5500000000550000,⟨16,by decide⟩,0x5400000000400000,[ew619,ew654,ew684],3,decodeHints 0x0⟩,
  ⟨0x3030000003030000,⟨16,by decide⟩,0x3020000002000000,[ew478,ew518,ew540],3,decodeHints 0x0⟩,
  ⟨0x404040408080808,⟨3,by decide⟩,0x400000008080800,[ew308,ew312,ew313],3,decodeHints 0x0⟩,
  ⟨0xc0c000000000c0c,⟨2,by decide⟩,0xc08000000000800,[ew340,ew365,ew372],3,decodeHints 0x0⟩,
  ⟨0x484800004848,⟨3,by decide⟩,0x484000000800,[ew114,ew119,ew120],2,decodeHints 0x47dcf01e06fade0f01e0⟩,
  ⟨0xcc00000000cc,⟨2,by decide⟩,0xc80000000080,[ew133,ew137,ew141],3,decodeHints 0x0⟩,
  ⟨0xcc0000cc00,⟨10,by decide⟩,0xc000008800,[ew86,ew90,ew91],2,decodeHints 0x0⟩,
  ⟨0xc00cc00c,⟨2,by decide⟩,0xc0088000,[ew61,ew69,ew70],3,decodeHints 0x0⟩,
  ⟨0x50500000a0a0000,⟨17,by decide⟩,0x40000000a080000,[ew312,ew320,ew327],3,decodeHints 0x0⟩,
  ⟨0xf000000000f0000,⟨16,by decide⟩,0xe00000000080000,[ew350,ew366,ew391],3,decodeHints 0x0⟩,
  ⟨0x60006000600060,⟨5,by decide⟩,0x60004000400000,[ew197,ew216,ew217],3,decodeHints 0x0⟩,
  ⟨0xa0005000a00050,⟨4,by decide⟩,0xa0004000800000,[ew228,ew240,ew241],3,decodeHints 0x0⟩,
  ⟨0xa000a000500050,⟨4,by decide⟩,0xa0008000400000,[ew229,ew239,ew244],3,decodeHints 0x0⟩,
  ⟨0x3000c0003000c0,⟨6,by decide⟩,0x2000c000000080,[ew166,ew177,ew183],3,decodeHints 0x0⟩,
  ⟨0x30003000c000c0,⟨6,by decide⟩,0x20000000c00080,[ew165,ew178,ew179],3,decodeHints 0x0⟩,
  ⟨0xf00000000000f0,⟨4,by decide⟩,0xe0000000000080,[ew237,ew261,ew276],3,decodeHints 0x0⟩
]
def viewsBlock2 : Array View := #[
  ⟨0x606000006060,⟨5,by decide⟩,0x604000002000,[ew114,ew126,ew127],2,decodeHints 0x0⟩,
  ⟨0xf00000f000,⟨12,by decide⟩,0xc00000a000,[ew87,ew90,ew93],2,decodeHints 0x0⟩,
  ⟨0x60606060,⟨5,by decide⟩,0x60402000,[ew45,ew55,ew56],2,decodeHints 0x0⟩,
  ⟨0x33000000cc0000,⟨18,by decide⟩,0x20000000c80000,[ew167,ew178,ew187],3,decodeHints 0x0⟩,
  ⟨0xf00000000f0000,⟨16,by decide⟩,0xe0000000080000,[ew238,ew262,ew276],3,decodeHints 0x0⟩,
  ⟨0x666600000000,⟨33,by decide⟩,0x624000000000,[ew116,ew127,ew130],2,decodeHints 0x0⟩,
  ⟨0x33cc00000000,⟨34,by decide⟩,0x22c000000000,[ew106,ew108,ew110],2,decodeHints 0x0⟩,
  ⟨0xf00f0000,⟨16,by decide⟩,0xe0080000,[ew63,ew70,ew77],3,decodeHints 0x0⟩,
  ⟨0x4444444444444444,⟨2,by decide⟩,0x4440404040400000,[ew615,ew628,ew636,ew640],4,localHints 3 0x833039beb78630c4986a01 0xfb451b2c471⟩,
  ⟨0x5050505050505050,⟨4,by decide⟩,0x5040404040400000,[ew615,ew662,ew672,ew674],4,decodeHints 0x0⟩,
  ⟨0x5500550055005500,⟨8,by decide⟩,0x5400400040000000,[ew628,ew662,ew687,ew690],6,decodeHints 0x5ad81afb5e6b2d61abb53792f21e3bc382103a0e353⟩,
  ⟨0x5555000055550000,⟨16,by decide⟩,0x5440000040400000,[ew636,ew672,ew687,ew693],4,decodeHints 0x40ac658c30d832c658c30d826c658c30d82303a0e30d⟩,
  ⟨0x5555555500000000,⟨32,by decide⟩,0x5440404000000000,[ew640,ew674,ew690,ew693],4,decodeHints 0x0⟩,
  ⟨0x4411441144114411,⟨0,by decide⟩,0x4400400040000000,[ew611,ew628,ew630,ew631],4,decodeHints 0x402d7dae35a6b2d5daab53792f1de2bc3820d5e07353⟩,
  ⟨0x1144114411441144,⟨2,by decide⟩,0x1040004000400000,[ew421,ew426,ew440,ew443],4,decodeHints 0x0⟩,
  ⟨0x5005500550055005,⟨0,by decide⟩,0x5000400040000000,[ew608,ew662,ew664,ew666],4,decodeHints 0x0⟩
]
def viewsBlock3 : Array View := #[
  ⟨0x550055005500550,⟨4,by decide⟩,0x440004000400000,[ew319,ew322,ew332,ew333],4,decodeHints 0x0⟩,
  ⟨0xaa00aa00aa00aa,⟨1,by decide⟩,0xa8008000880080,[ew234,ew246,ew254,ew258],4,decodeHints 0x0⟩,
  ⟨0xaaaaaaaa00000000,⟨33,by decide⟩,0xaaa8aa8000000000,[ew757,ew790,ew804,ew808],4,decodeHints 0x0⟩,
  ⟨0xaa00aaaa00aa00,⟨9,by decide⟩,0x2002a00000000,[ew236,ew248,ew256,ew258],4,decodeHints 0x0⟩,
  ⟨0x3030303030303030,⟨4,by decide⟩,0x3020200020002000,[ew483,ew528,ew544,ew547],4,decodeHints 0x0⟩,
  ⟨0x3333000033330000,⟨16,by decide⟩,0x3220000022000000,[ew497,ew544,ew566,ew576],4,decodeHints 0x0⟩,
  ⟨0x3333333300000000,⟨32,by decide⟩,0x3220220000000000,[ew499,ew547,ew569,ew576],4,decodeHints 0x0⟩,
  ⟨0xc0c0c0c0c0c0c0c,⟨2,by decide⟩,0xc08080008080800,[ew342,ew368,ew373,ew377],4,decodeHints 0x0⟩,
  ⟨0xcc00cc00cc00cc,⟨2,by decide⟩,0xc800c000c80080,[ew234,ew263,ew269,ew272],4,decodeHints 0x0⟩,
  ⟨0xcc00cc00cc00cc00,⟨10,by decide⟩,0xcc00c800c8008800,[ew748,ew824,ew847,ew850],4,decodeHints 0x0⟩,
  ⟨0xcccc0000cccc,⟨2,by decide⟩,0xc8c000008880,[ew134,ew139,ew142,ew143],3,localHints 3 0x6fade10b1e33c0734e39c1 0xa888c8eb08f0⟩,
  ⟨0xcccccccc,⟨2,by decide⟩,0xc8c88880,[ew62,ew72,ew74,ew75],4,decodeHints 0x0⟩,
  ⟨0xcccccccc00000000,⟨34,by decide⟩,0xccc8c8c000000000,[ew757,ew837,ew850,ew857],4,decodeHints 0x0⟩,
  ⟨0x4848484848484848,⟨3,by decide⟩,0x4848484048480800,[ew615,ew649,ew650,ew651],3,localHints 3 0x1beb7858e854fb9e0 0x4406c0b006c0⟩,
  ⟨0x4488448844884488,⟨3,by decide⟩,0x4488408040880080,[ew617,ew628,ew643,ew644],4,decodeHints 0x0⟩,
  ⟨0x8888888844444444,⟨2,by decide⟩,0x8888888040400000,[ew741,ew747,ew754,ew757],4,decodeHints 0x0⟩
]
def viewsBlock4 : Array View := #[
  ⟨0x4444444488888888,⟨3,by decide⟩,0x4440404088888880,[ew616,ew629,ew637,ew640],4,decodeHints 0x0⟩,
  ⟨0xc00cc00cc00cc00c,⟨2,by decide⟩,0xc008c000c0088000,[ew737,ew824,ew827,ew828],4,decodeHints 0x0⟩,
  ⟨0xcc00cc00cc00cc0,⟨6,by decide⟩,0xcc008c008c00880,[ew349,ew368,ew386,ew387],4,decodeHints 0x0⟩,
  ⟨0xc0c0c0cc0c0c0c0,⟨6,by decide⟩,0xc080800c0c08080,[ew344,ew370,ew375,ew377],4,decodeHints 0x0⟩,
  ⟨0xcc0000cccc0000cc,⟨2,by decide⟩,0xcc0000c0c8000080,[ew745,ew820,ew847,ew848],4,decodeHints 0x0⟩,
  ⟨0xcc00cc0000cc00cc,⟨2,by decide⟩,0xcc00c80000c80080,[ew746,ew822,ew845,ew850],6,decodeHints 0x0⟩,
  ⟨0xcc00cccc00cc00,⟨10,by decide⟩,0xc800c0c8008800,[ew236,ew264,ew270,ew272],4,localHints 3 0xde1b735f6b2d4cf002e 0x61651a71a51⟩,
  ⟨0xcccc00000000cccc,⟨2,by decide⟩,0xccc8000000008880,[ew752,ew833,ew844,ew857],4,decodeHints 0x0⟩,
  ⟨0xf0f00000f0f0000,⟨16,by decide⟩,0xe0800000a080000,[ew354,ew373,ew393,ew399],4,decodeHints 0x0⟩,
  ⟨0xf0f0f0f00000000,⟨32,by decide⟩,0xe080a0000000000,[ew356,ew377,ew395,ew399],4,decodeHints 0x0⟩,
  ⟨0x50505050a0a0a0a,⟨1,by decide⟩,0x40000000a080a00,[ew314,ew323,ew328,ew330],4,decodeHints 0x0⟩,
  ⟨0xf000f000f000f0,⟨4,by decide⟩,0xe000c000c00080,[ew246,ew263,ew279,ew282],5,decodeHints 0x76734e59c1624735869c16fa735bc1c17d6fa1869c1⟩,
  ⟨0xf000f000f000f000,⟨12,by decide⟩,0xf000e000e000a000,[ew778,ew824,ew887,ew889],4,decodeHints 0x0⟩,
  ⟨0xf0f00000f0f0,⟨4,by decide⟩,0xe0c00000a080,[ew136,ew139,ew144,ew147],3,decodeHints 0x0⟩,
  ⟨0xf0f00000f0f00000,⟨20,by decide⟩,0xf0e00000e0c00000,[ew788,ew836,ew887,ew897],4,decodeHints 0x0⟩,
  ⟨0xf0f0f0f0,⟨4,by decide⟩,0xe0c0a080,[ew65,ew72,ew79,ew81],3,decodeHints 0x0⟩
]
def viewsBlock5 : Array View := #[
  ⟨0xf0f0f0f000000000,⟨36,by decide⟩,0xf0e0e0c000000000,[ew790,ew837,ew889,ew897],4,decodeHints 0x0⟩,
  ⟨0x6060606060606060,⟨5,by decide⟩,0x6060604060402000,[ew615,ew711,ew715,ew717],5,localHints 3 0x7d0df5bc31261a7e0f584c 0x898c9d49ec9⟩,
  ⟨0x50a050a050a050a0,⟨5,by decide⟩,0x50a0408040800080,[ew617,ew662,ew677,ew678],4,decodeHints 0x0⟩,
  ⟨0xa0a05050a0a05050,⟨4,by decide⟩,0xa0a04040a0800000,[ew740,ew774,ew788,ew789],4,decodeHints 0x0⟩,
  ⟨0xa0a0a0a050505050,⟨4,by decide⟩,0xa0a0a08040400000,[ew741,ew777,ew787,ew790],4,decodeHints 0x0⟩,
  ⟨0xc030c030c030c030,⟨4,by decide⟩,0xc020c000c0008000,[ew739,ew824,ew830,ew831],5,decodeHints 0x0⟩,
  ⟨0x30c030c030c030c0,⟨6,by decide⟩,0x30c020c020c02080,[ew490,ew528,ew555,ew558],4,decodeHints 0x0⟩,
  ⟨0x3030c0c03030c0c0,⟨6,by decide⟩,0x3020c0c020008080,[ew486,ew533,ew544,ew551],4,decodeHints 0x0⟩,
  ⟨0x30303030c0c0c0c0,⟨6,by decide⟩,0x30202000c0c08080,[ew484,ew529,ew545,ew547],4,decodeHints 0x0⟩,
  ⟨0xf00000f0f00000f0,⟨4,by decide⟩,0xf00000c0e0000080,[ew773,ew820,ew887,ew888],4,decodeHints 0x0⟩,
  ⟨0xf0f00000f0f000,⟨12,by decide⟩,0xe0e00000c0a000,[ew249,ew265,ew279,ew287],4,decodeHints 0x0⟩,
  ⟨0xf000f00000f000f0,⟨4,by decide⟩,0xf000e00000c00080,[ew776,ew822,ew885,ew889],4,decodeHints 0x0⟩,
  ⟨0xf000f0f000f000,⟨12,by decide⟩,0xe000c0e000a000,[ew248,ew264,ew280,ew282],4,decodeHints 0x0⟩,
  ⟨0xf0f000000000f0f0,⟨4,by decide⟩,0xf0e000000000a080,[ew785,ew833,ew883,ew897],4,decodeHints 0x0⟩,
  ⟨0xff000000ff0000,⟨16,by decide⟩,0xe8000000c80000,[ew254,ew269,ew279,ew289],4,decodeHints 0x0⟩,
  ⟨0xff00ff,⟨0,by decide⟩,0xc80080,[ew5,ew10,ew11,ew12],4,decodeHints 0x0⟩
]
def viewsBlock6 : Array View := #[
  ⟨0xff00ff00000000,⟨32,by decide⟩,0xe800c000000000,[ew258,ew272,ew282,ew289],4,decodeHints 0x0⟩,
  ⟨0x66006600660066,⟨1,by decide⟩,0x60004000400000,[ew199,ew218,ew222,ew224],4,decodeHints 0x0⟩,
  ⟨0xaa005500aa0055,⟨0,by decide⟩,0xa8004000880000,[ew230,ew242,ew254,ew257],4,decodeHints 0x0⟩,
  ⟨0xaa00aa00550055,⟨0,by decide⟩,0xa8008000400000,[ew233,ew245,ew253,ew258],6,decodeHints 0x0⟩,
  ⟨0x3300cc003300cc,⟨2,by decide⟩,0x2000c000000080,[ew170,ew184,ew188,ew193],4,decodeHints 0x0⟩,
  ⟨0x33003300cc00cc,⟨2,by decide⟩,0x20000000c80080,[ew168,ew180,ew189,ew192],6,decodeHints 0x0⟩,
  ⟨0xff0000000000ff,⟨0,by decide⟩,0xe8000000000080,[ew251,ew267,ew277,ew289],6,decodeHints 0x0⟩,
  ⟨0xff000000ff000000,⟨24,by decide⟩,0xfe000000ea000000,[ew803,ew847,ew887,ew918],4,decodeHints 0x0⟩,
  ⟨0x6600660066006600,⟨9,by decide⟩,0x40004004400,[ew628,ew711,ew722,ew725],4,decodeHints 0x0⟩,
  ⟨0x5a005a005a005a00,⟨9,by decide⟩,0x100010005000,[ew649,ew662,ew702,ew704],4,decodeHints 0x0⟩,
  ⟨0x55005500aa00aa00,⟨9,by decide⟩,0x100150000000000,[ew629,ew663,ew688,ew690],4,decodeHints 0x0⟩,
  ⟨0x666600006666,⟨1,by decide⟩,0x624000002200,[ew117,ew129,ew131,ew132],3,localHints 3 0x708df5be3796f0898ef9d5 0x479000d63000⟩,
  ⟨0x5a5a00005a5a,⟨1,by decide⟩,0x4a4000000a00,[ew121,ew123,ew124,ew125],3,decodeHints 0x0⟩,
  ⟨0x33cc000033cc,⟨2,by decide⟩,0x22c000002280,[ew107,ew109,ew111,ew113],3,localHints 3 0x6fade1139d83aa734e39c1 0xa888c8eb08f0⟩,
  ⟨0xff000000ff0,⟨4,by decide⟩,0xac000000a80,[ew98,ew99,ew100,ew101],3,decodeHints 0x0⟩,
  ⟨0xff0000ff00,⟨8,by decide⟩,0xc00000aa00,[ew88,ew92,ew94,ew95],3,decodeHints 0x0⟩
]
def viewsBlock7 : Array View := #[
  ⟨0xffff0000,⟨16,by decide⟩,0xeac80000,[ew67,ew75,ew81,ew83],3,decodeHints 0x0⟩,
  ⟨0xffff000000000000,⟨48,by decide⟩,0xfee8000000000000,[ew808,ew857,ew897,ew918],6,decodeHints 0x0⟩,
  ⟨0x6666000066660000,⟨17,by decide⟩,0x6660000062400000,[ew636,ew715,ew722,ew727],4,decodeHints 0x0⟩,
  ⟨0xa5a50000a5a50000,⟨16,by decide⟩,0xa4a00000a0800000,[ew742,ew788,ew795,ew798],5,decodeHints 0x0⟩,
  ⟨0x55aa000055aa0000,⟨17,by decide⟩,0x54a8000040880000,[ew643,ew677,ew687,ew697],4,decodeHints 0x0⟩,
  ⟨0xaaaa000055550000,⟨16,by decide⟩,0xaaa8000040400000,[ew754,ew787,ew802,ew808],4,decodeHints 0x0⟩,
  ⟨0x55550000aaaa0000,⟨17,by decide⟩,0x54400000aa880000,[ew637,ew673,ew688,ew693],4,decodeHints 0x0⟩,
  ⟨0x3c3c00003c3c0000,⟨18,by decide⟩,0x3c28000028080000,[ew514,ew544,ew592,ew597],4,decodeHints 0x0⟩,
  ⟨0xcc330000cc330000,⟨16,by decide⟩,0xcc200000c8000000,[ew749,ew830,ew847,ew853],5,decodeHints 0x0⟩,
  ⟨0xcccc000033330000,⟨16,by decide⟩,0xccc8000022000000,[ew753,ew835,ew846,ew857],4,decodeHints 0x0⟩,
  ⟨0x33330000cccc0000,⟨18,by decide⟩,0x32200000c8c80000,[ew498,ew545,ew567,ew576],4,decodeHints 0x0⟩,
  ⟨0xf00f0000f00f0000,⟨16,by decide⟩,0xf0080000e0080000,[ew781,ew827,ew887,ew893],4,decodeHints 0x0⟩,
  ⟨0xff000000ff00000,⟨20,by decide⟩,0xee000000ac00000,[ew361,ew386,ew393,ew403],4,decodeHints 0x0⟩,
  ⟨0xf0f000000f0f0000,⟨16,by decide⟩,0xf0e000000a080000,[ew786,ew834,ew886,ew897],4,decodeHints 0x0⟩,
  ⟨0xf0f0000f0f00000,⟨20,by decide⟩,0xe080000e0c00000,[ew355,ew375,ew394,ew399],4,decodeHints 0x0⟩,
  ⟨0xff00000000ff0000,⟨16,by decide⟩,0xfe00000000c80000,[ew801,ew845,ew885,ew918],4,decodeHints 0x0⟩
]
def viewsBlock8 : Array View := #[
  ⟨0xff0000ff000000,⟨24,by decide⟩,0xe80000ea000000,[ew256,ew270,ew280,ew289],4,decodeHints 0x0⟩,
  ⟨0x66666666,⟨1,by decide⟩,0x62402200,[ew46,ew58,ew59,ew60],3,decodeHints 0x0⟩,
  ⟨0x55aa55aa,⟨1,by decide⟩,0x40880080,[ew47,ew50,ew51,ew53],4,decodeHints 0x0⟩,
  ⟨0x33cc33cc,⟨2,by decide⟩,0x22c82280,[ew29,ew32,ew36,ew41],5,decodeHints 0xd0734e39c13b0754e39c159ab1d869c13b0755869c1⟩,
  ⟨0xf00ff00f,⟨0,by decide⟩,0xe008a000,[ew64,ew71,ew79,ew80],4,decodeHints 0x0⟩,
  ⟨0xff00ff0,⟨4,by decide⟩,0xac00a80,[ew17,ew18,ew19,ew20],3,decodeHints 0x0⟩,
  ⟨0xff0000ff,⟨0,by decide⟩,0xea000080,[ew66,ew73,ew78,ew83],4,decodeHints 0x0⟩,
  ⟨0x9999999900000000,⟨32,by decide⟩,0x9888888000000000,[ew757,ew766,ew768,ew770],5,decodeHints 0x0⟩,
  ⟨0x6666666600000000,⟨33,by decide⟩,0x6660624000000000,[ew640,ew717,ew725,ew727],4,decodeHints 0x0⟩,
  ⟨0xa5a5a5a500000000,⟨32,by decide⟩,0xa4a0a08000000000,[ew743,ew790,ew796,ew798],5,decodeHints 0x0⟩,
  ⟨0x5a5a5a5a00000000,⟨33,by decide⟩,0x5a484a4000000000,[ew651,ew674,ew704,ew706],4,decodeHints 0x0⟩,
  ⟨0x55aa55aa00000000,⟨33,by decide⟩,0x54a8408000000000,[ew644,ew678,ew690,ew697],3,localHints 3 0xfa1f13d9724e41c4206 0xd10d1b31b31⟩,
  ⟨0x3c3c3c3c00000000,⟨34,by decide⟩,0x3c28280000000000,[ew515,ew547,ew593,ew597],3,decodeHints 0x0⟩,
  ⟨0xcc33cc3300000000,⟨32,by decide⟩,0xcc20c80000000000,[ew750,ew831,ew850,ew853],5,decodeHints 0x0⟩,
  ⟨0x33cc33cc00000000,⟨34,by decide⟩,0x32c822c000000000,[ew506,ew558,ew569,ew584],4,decodeHints 0x0⟩,
  ⟨0x3333cccc00000000,⟨34,by decide⟩,0x3220c8c000000000,[ew502,ew551,ew573,ew576],4,decodeHints 0x0⟩
]
def viewsBlock9 : Array View := #[
  ⟨0xf00ff00f00000000,⟨32,by decide⟩,0xf008e00000000000,[ew783,ew828,ew889,ew893],5,decodeHints 0x0⟩,
  ⟨0xff00ff000000000,⟨36,by decide⟩,0xee00ac000000000,[ew363,ew387,ew395,ew403],4,decodeHints 0x0⟩,
  ⟨0x1818181818181818,⟨3,by decide⟩,0x1808080008080800,[ew412,ew473,ew474,ew475],4,decodeHints 0x0⟩,
  ⟨0x1188118811881188,⟨3,by decide⟩,0x1088008000880080,[ew424,ew426,ew446,ew447],4,decodeHints 0x0⟩,
  ⟨0x1111888811118888,⟨3,by decide⟩,0x1000888000008880,[ew416,ew433,ew434,ew439],4,decodeHints 0x0⟩,
  ⟨0x1111111188888888,⟨3,by decide⟩,0x1000000088888880,[ew414,ew428,ew436,ew437],5,decodeHints 0x0⟩,
  ⟨0x9009900990099009,⟨0,by decide⟩,0x9008800080088000,[ew737,ew763,ew764,ew765],4,decodeHints 0x0⟩,
  ⟨0x2424242424242424,⟨2,by decide⟩,0x2420200020002000,[ew483,ew509,ew510,ew511],4,decodeHints 0x0⟩,
  ⟨0x4422442244224422,⟨1,by decide⟩,0x4420400040000000,[ew612,ew628,ew632,ew633],6,decodeHints 0x0⟩,
  ⟨0x660066006600660,⟨5,by decide⟩,0x660024002400200,[ew319,ew334,ew336,ew338],5,localHints 3 0x7d0df5bc31261a77cea870 0x898c9d49ec9⟩,
  ⟨0x6600006666000066,⟨1,by decide⟩,0x6600004062000000,[ew622,ew709,ew722,ew723],5,decodeHints 0x0⟩,
  ⟨0x66660000666600,⟨9,by decide⟩,0x6040000264400,[ew202,ew221,ew222,ew225],4,localHints 3 0x1e4bc7630900ee873 0x59451a61451⟩,
  ⟨0x6600660000660066,⟨1,by decide⟩,0x6600620000400000,[ew626,ew710,ew721,ew725],5,decodeHints 0x0⟩,
  ⟨0x66006666006600,⟨9,by decide⟩,0x6002604004400,[ew200,ew219,ew223,ew224],4,decodeHints 0x0⟩,
  ⟨0x5050505a0a0a0a0,⟨5,by decide⟩,0x4000000a080a080,[ew315,ew324,ew329,ew330],4,decodeHints 0x0⟩,
  ⟨0x500a500a500a500a,⟨1,by decide⟩,0x5008400040080000,[ew610,ew662,ew667,ew668],4,decodeHints 0x0⟩
]
def viewsBlock10 : Array View := #[
  ⟨0x505050500a0a0a0a,⟨1,by decide⟩,0x504040400a080a00,[ew614,ew661,ew671,ew674],4,decodeHints 0x0⟩,
  ⟨0x1248124812481248,⟨3,by decide⟩,0x1248024002480200,[ew421,ew450,ew454,ew459],5,localHints 3 0x1beb7858e7a4ea88b 0x896c9b096c9⟩,
  ⟨0x5a00005a5a00005a,⟨1,by decide⟩,0x5a0000404a000000,[ew647,ew656,ew702,ew703],5,decodeHints 0x0⟩,
  ⟨0x5a005a00005a005a,⟨1,by decide⟩,0x5a004a0000480000,[ew648,ew659,ew701,ew704],4,decodeHints 0x0⟩,
  ⟨0x5a005a5a005a00,⟨9,by decide⟩,0x12001a10005000,[ew207,ew209,ew214,ew215],4,decodeHints 0x0⟩,
  ⟨0xaa00aa55005500,⟨8,by decide⟩,0xa8008040000000,[ew235,ew247,ew255,ew258],6,decodeHints 0x0⟩,
  ⟨0x5500550000aa00aa,⟨1,by decide⟩,0x5400400000880080,[ew627,ew660,ew686,ew690],4,decodeHints 0x0⟩,
  ⟨0xa00a5005a00a5005,⟨0,by decide⟩,0xa0084000a0080000,[ew734,ew774,ew781,ew782],4,decodeHints 0x0⟩,
  ⟨0xaa005500aa00550,⟨4,by decide⟩,0xaa000400a800000,[ew347,ew351,ew361,ew362],5,decodeHints 0x0⟩,
  ⟨0xaa0055aa005500,⟨8,by decide⟩,0xa80040aa000000,[ew231,ew243,ew256,ew257],5,decodeHints 0x0⟩,
  ⟨0x555500000000aaaa,⟨1,by decide⟩,0x544000000000aa80,[ew635,ew670,ew685,ew693],4,decodeHints 0x0⟩,
  ⟨0x1144228811442288,⟨3,by decide⟩,0x1040228000402280,[ew423,ew429,ew440,ew444],3,decodeHints 0x0⟩,
  ⟨0x2288228811441144,⟨2,by decide⟩,0x2288228000400000,[ew489,ew493,ew505,ew506],5,decodeHints 0x0⟩,
  ⟨0xa00aa00a50055005,⟨0,by decide⟩,0xa008a00040000000,[ew736,ew777,ew780,ew783],4,decodeHints 0x0⟩,
  ⟨0xaa00aa005500550,⟨4,by decide⟩,0xaa00a8000400000,[ew348,ew352,ew360,ew363],5,decodeHints 0x0⟩,
  ⟨0x1414141428282828,⟨3,by decide⟩,0x1400000028082800,[ew413,ew465,ew466,ew467],4,decodeHints 0x0⟩
]
def viewsBlock11 : Array View := #[
  ⟨0x1144114422882288,⟨3,by decide⟩,0x1040004022882280,[ew422,ew427,ew441,ew443],4,decodeHints 0x0⟩,
  ⟨0x4444111188882222,⟨1,by decide⟩,0x4440000088882200,[ew613,ew624,ew637,ew638],4,decodeHints 0x0⟩,
  ⟨0x1111444422228888,⟨3,by decide⟩,0x1000404022008880,[ew415,ew430,ew435,ew438],3,decodeHints 0x0⟩,
  ⟨0x50055005a00aa00a,⟨1,by decide⟩,0x50004000a008a000,[ew609,ew663,ew665,ew666],5,decodeHints 0x0⟩,
  ⟨0x50550500a0aa0a0,⟨5,by decide⟩,0x40040400a08a080,[ew316,ew325,ew328,ew331],4,decodeHints 0x0⟩,
  ⟨0x55000055aa0000aa,⟨1,by decide⟩,0x54000040aa000080,[ew623,ew657,ew688,ew689],4,decodeHints 0x0⟩,
  ⟨0x55550000aaaa00,⟨9,by decide⟩,0x15150000220000,[ew203,ew210,ew212,ew213],3,decodeHints 0x0⟩,
  ⟨0xc300c300c300c30,⟨4,by decide⟩,0xc20080008000800,[ew346,ew368,ew382,ew383],4,decodeHints 0x0⟩,
  ⟨0x300c300c300c300c,⟨2,by decide⟩,0x3008200020082000,[ew477,ew528,ew537,ew538],4,decodeHints 0x0⟩,
  ⟨0xc0c30300c0c3030,⟨4,by decide⟩,0xc08200008082000,[ew345,ew371,ew373,ew381],4,decodeHints 0x0⟩,
  ⟨0x30300c0c30300c0c,⟨2,by decide⟩,0x3020080020000800,[ew480,ew522,ew544,ew546],4,decodeHints 0x0⟩,
  ⟨0xc0c0c0c30303030,⟨4,by decide⟩,0xc08080020002000,[ew343,ew369,ew374,ew377],4,decodeHints 0x0⟩,
  ⟨0x303030300c0c0c0c,⟨2,by decide⟩,0x3020200008080800,[ew482,ew527,ew543,ew547],4,decodeHints 0x0⟩,
  ⟨0x3c003c00003c003c,⟨2,by decide⟩,0x3c00280000080000,[ew512,ew524,ew591,ew593],4,decodeHints 0x0⟩,
  ⟨0x33cc000033cc00,⟨10,by decide⟩,0x20c80000008800,[ew174,ew186,ew188,ew195],4,decodeHints 0x0⟩,
  ⟨0x330033cc00cc00,⟨10,by decide⟩,0x200000c8008800,[ew169,ew181,ew191,ew192],4,decodeHints 0x0⟩
]
def viewsBlock12 : Array View := #[
  ⟨0x330000cc330000cc,⟨2,by decide⟩,0x320000c022000080,[ew491,ew520,ew566,ew568],3,decodeHints 0x0⟩,
  ⟨0x3300330000cc00cc,⟨2,by decide⟩,0x3200220000c80080,[ew492,ew525,ew565,ew569],4,decodeHints 0x0⟩,
  ⟨0x30c0030c30c0030c,⟨2,by decide⟩,0x30c0020020c00200,[ew487,ew521,ew555,ew556],3,decodeHints 0x0⟩,
  ⟨0x30c030c0030c030c,⟨2,by decide⟩,0x30c020c002080200,[ew488,ew526,ew554,ew558],4,decodeHints 0x0⟩,
  ⟨0x30c030c30c030c0,⟨6,by decide⟩,0x208020020c02080,[ew294,ew298,ew301,ew302],5,decodeHints 0x0⟩,
  ⟨0x33cc0000000033cc,⟨2,by decide⟩,0x32c8000000002280,[ew504,ew553,ew562,ew584],4,decodeHints 0x0⟩,
  ⟨0x333300000000cccc,⟨2,by decide⟩,0x3220000000008880,[ew496,ew541,ew563,ew576],4,decodeHints 0x0⟩,
  ⟨0x3300cc003300cc0,⟨6,by decide⟩,0x22008c002000880,[ew296,ew299,ew303,ew306],5,decodeHints 0x0⟩,
  ⟨0x3030c0c003030c0c,⟨2,by decide⟩,0x3020c0c002000800,[ew485,ew532,ew542,ew551],4,decodeHints 0x0⟩,
  ⟨0x3300cc00003300cc,⟨2,by decide⟩,0x3200c80000000080,[ew494,ew531,ew564,ew573],4,decodeHints 0x0⟩,
  ⟨0x3300cc3300cc00,⟨10,by decide⟩,0x2000c022008800,[ew171,ew185,ew190,ew193],3,decodeHints 0x0⟩,
  ⟨0xc00cc00c30033003,⟨0,by decide⟩,0xc008c00020002000,[ew735,ew823,ew826,ew828],4,decodeHints 0x0⟩,
  ⟨0x30033003c00cc00c,⟨2,by decide⟩,0x30002000c0088000,[ew476,ew529,ew535,ew536],4,decodeHints 0x0⟩,
  ⟨0x33003300cc00cc0,⟨6,by decide⟩,0x220020008c00880,[ew295,ew297,ew304,ew305],5,decodeHints 0x0⟩,
  ⟨0xff000000ff000,⟨12,by decide⟩,0x8e0000008a000,[ew151,ew155,ew157,ew163],4,decodeHints 0x0⟩,
  ⟨0xf000f000000f000f,⟨0,by decide⟩,0xf000e00000080000,[ew775,ew821,ew884,ew889],5,decodeHints 0x0⟩
]
def viewsBlock13 : Array View := #[
  ⟨0xf000ff000f000,⟨12,by decide⟩,0x80000e000a000,[ew148,ew152,ew159,ew160],4,decodeHints 0x0⟩,
  ⟨0xf00f00000000f00f,⟨0,by decide⟩,0xf00800000000a000,[ew779,ew825,ew883,ew893],4,decodeHints 0x0⟩,
  ⟨0xf00ff00f0000,⟨16,by decide⟩,0xe000e0080000,[ew135,ew138,ew145,ew146],4,decodeHints 0x0⟩,
  ⟨0xff0000000000ff0,⟨4,by decide⟩,0xee0000000000a80,[ew359,ew385,ew392,ew403],4,decodeHints 0x0⟩,
  ⟨0xf00f00f00f000,⟨12,by decide⟩,0x800c00a00a000,[ew149,ew154,ew158,ew161],3,decodeHints 0x0⟩,
  ⟨0xff00000000ff00,⟨8,by decide⟩,0xe800000000aa00,[ew252,ew268,ew278,ew289],5,decodeHints 0x0⟩,
  ⟨0x5555555555555555,⟨0,by decide⟩,0x5440404040400000,[ew641,ew675,ew691,ew694,ew696],7,localHints 4 0x83906607c0e6fadedbcb78632c618b312620c3986a2b 0x765e76543214321ba98ba984321dcf1⟩,
  ⟨0xaaaaaaaaaaaaaaaa,⟨1,by decide⟩,0xaaa8aa80aa88aa80,[ew759,ew793,ew807,ew811,ew812],5,localHints 4 0x3ee7d0b3563a323aa72ce39c1 0x42103330651033308210333065703330⟩,
  ⟨0x3333333333333333,⟨0,by decide⟩,0x3220220022002200,[ew500,ew548,ew570,ew577,ew579],5,localHints 4 0x20e3f57e6fc1f73ec7d6fa9f4be846c770eb1d5 0x32c21010b2a2101092821010765410d0⟩,
  ⟨0xcccccccccccccccc,⟨2,by decide⟩,0xccc8c8c0c8c88880,[ew759,ew839,ew852,ew859,ew864],7,localHints 4 0x81cdf5bc30d59ab1cf19e039a71ce08a9 0x321542176815481a39154917681b481⟩,
  ⟨0xf0f0f0f0f0f0f0f,⟨0,by decide⟩,0xe080a000a080a00,[ew357,ew378,ew396,ew400,ew402],5,localHints 4 0x104e072e159ab2d64ac7498770eb1d5 0x3282101076541010a282101076541090⟩,
  ⟨0xf0f0f0f0f0f0f0f0,⟨4,by decide⟩,0xf0e0e0c0e0c0a080,[ew793,ew839,ew892,ew900,ew902],7,localHints 4 0x41c7d6fa1beb78624c34f79eb39a72ce08af 0x32154217361546193815481ba61c461⟩,
  ⟨0xff00ff00ff00ff,⟨0,by decide⟩,0xe800c000c80080,[ew259,ew273,ew285,ew290,ew292],7,decodeHints 0x170734e59c938e714e19c159ab2d64ac761c715869c16fa735bd9c96f2715bc1c159ab2d64ac77d2fa1869c1⟩,
  ⟨0xff00ff00ff00ff00,⟨8,by decide⟩,0xfe00ea00ea00aa00,[ew807,ew852,ew892,ew921,ew922],7,localHints 4 0x839042073c9790f1de1b606bed79acb586aed4d159d5 0x1080706050403020c0b0a090e0d0f020⟩,
  ⟨0xffff0000ffff0000,⟨16,by decide⟩,0xfee80000eac80000,[ew811,ew859,ew900,ew921,ew937],8,localHints 4 0x41c81cfb9f63e865cc998c30d5c6b8563945 0x321534176217641a321984176b1c641⟩,
  ⟨0xffffffff,⟨0,by decide⟩,0xeac8aa80,[ew68,ew76,ew82,ew84,ew85],6,localHints 4 0x61cc3566acb592b1ceb1d539a72ce49c738a70ce094e 0x765432198989821dcbaf3e1989898e1⟩
]
def viewsBlock14 : Array View := #[
  ⟨0xffffffff00000000,⟨32,by decide⟩,0xfee8eac000000000,[ew812,ew864,ew902,ew922,ew937],7,localHints 4 0x1072073f07d0f89f0be07b2e89cfb9770ce11bc276 0x633221154545411a987cb1154d4e411⟩,
  ⟨0x9999999999999999,⟨0,by decide⟩,0x9888888088888880,[ew759,ew767,ew769,ew771,ew772],6,localHints 4 0x211c1c59ab1d469e33c0724e39c1 0x52104310761043109210431076104380⟩,
  ⟨0x6666666666666666,⟨1,by decide⟩,0x6660624062402200,[ew641,ew720,ew726,ew728,ew729],7,localHints 4 0x1f5be86fadf1bcb78630c4988b0e61a77cea955 0x272111165431111ba981111d5c31111⟩,
  ⟨0xa5a5a5a5a5a5a5a5,⟨0,by decide⟩,0xa4a0a080a080a080,[ew744,ew793,ew797,ew799,ew800],6,localHints 4 0x81f039f9bee7d6fa1481ef3d672ce29c1 0x5210423092104230821042307260ba30⟩,
  ⟨0x5a5a5a5a5a5a5a5a,⟨1,by decide⟩,0x5a484a404a480a00,[ew652,ew675,ew705,ew707,ew708],6,localHints 4 0x1beb7b6f4de170acd58e7a4ea956 0x5221111434311119876111143431111⟩,
  ⟨0x55aa55aa55aa55aa,⟨1,by decide⟩,0x54a8408040880080,[ew645,ew679,ew691,ew698,ew699],7,localHints 4 0x3e8792b3563a2b3ea72ce39c1 0x42103210651065107210321065806580⟩,
  ⟨0xaaaaaaaa55555555,⟨0,by decide⟩,0xaaa8aa8040400000,[ew758,ew792,ew806,ew810,ew812],7,decodeHints 0x4d0c658c31673ec658c316624c418730d624c418730d71ae2dc4b8872ee5dcbb887b4f65f430d72ee5dcbb0d⟩,
  ⟨0x55555555aaaaaaaa,⟨1,by decide⟩,0x54404040aa88aa80,[ew642,ew676,ew692,ew695,ew696],7,localHints 3 0x726b35639d539671ce095f 0xd1921d51921ed1921d51921⟩,
  ⟨0x3c3c3c3c3c3c3c3c,⟨2,by decide⟩,0x3c28280028082800,[ew516,ew548,ew594,ew598,ew599],6,localHints 4 0x40e7dcc3166ac73ce78cf0166 0x3632121545421217363212154548181⟩,
  ⟨0xcc33cc33cc33cc33,⟨0,by decide⟩,0xcc20c800c8008800,[ew751,ew832,ew852,ew854,ew855],7,localHints 4 0x81cfadf53e97d0f25e3bc36bed65abb533ce784f0167 0x373212163532141a3932181edcbf141⟩,
  ⟨0x33cc33cc33cc33cc,⟨2,by decide⟩,0x32c822c022c82280,[ew507,ew559,ew570,ew585,ew589],7,localHints 4 0xdf5bc30d59ab1cec1d539a71ce0989 0x321542176815481a391549176815481⟩,
  ⟨0x3333cccc3333cccc,⟨2,by decide⟩,0x3220c8c022008880,[ew503,ew552,ew574,ew577,ew580],6,localHints 4 0x37d6f0c24f19e039a71ce098a 0x3215421632154218371547183715471⟩,
  ⟨0x33333333cccccccc,⟨2,by decide⟩,0x32202200c8c88880,[ew501,ew549,ew571,ew578,ew579],7,localHints 4 0x1ba30d59ab1d351e33c0734e39c1 0x52104310768043809210431076804380⟩,
  ⟨0xf00ff00ff00ff00f,⟨0,by decide⟩,0xf008e000e008a000,[ew784,ew829,ew892,ew894,ew895],7,localHints 4 0x20e3c9790f0da9ae159ab2d64ac73e67b0f599c 0x383212176542191c3b321a17654d191⟩,
  ⟨0xff00ff00ff00ff0,⟨4,by decide⟩,0xee00ac00ac00a80,[ew364,ew388,ew396,ew404,ew406],7,localHints 4 0x7d6fa1beb78624c34ed1d539a72ce099f 0x32154217361546193815481ba615461⟩,
  ⟨0xf0f0f0f00f0f0f0f,⟨0,by decide⟩,0xf0e0e0c00a080a00,[ew791,ew838,ew891,ew899,ew902],7,decodeHints 0x0⟩
]
def viewsBlock15 : Array View := #[
  ⟨0xf0f0f0ff0f0f0f0,⟨4,by decide⟩,0xe080a00e0c0a080,[ew358,ew379,ew397,ew401,ew402],6,decodeHints 0x0⟩,
  ⟨0xff00ff0000ff00ff,⟨0,by decide⟩,0xfe00ea0000c80080,[ew805,ew851,ew890,ew920,ew922],7,decodeHints 0x48c734e59c938e714e19c159ab2d64ac761c715869c1730e5dcc397730e5de19c1730e5e072c7838e5d869c1⟩,
  ⟨0xff00ffff00ff00,⟨8,by decide⟩,0xe800c0ea00aa00,[ew260,ew274,ew286,ew291,ew292],7,localHints 4 0xde1b23606bed79acb586aed4cea9b6 0x181716151413121919191a191919121⟩,
  ⟨0xffff00000000ffff,⟨0,by decide⟩,0xfee800000000aa80,[ew809,ew858,ew898,ew919,ew937],7,decodeHints 0x0⟩,
  ⟨0xffffffffffffffff,⟨0,by decide⟩,0xfee8eac0eac8aa80,[ew813,ew866,ew903,ew923,ew938,ew939],10,localHints 5 0x839039f4be86fadedbcb7861cc3566acb592b1ceb1d53a6734e59c938e714e19c1 0x398a4188204a1284a0206b16a789c04a1284a1c099a4488a004a1284a2006b16aad1c04a2c8ba1c0⟩
]

def viewsGet (i : Nat) : Option View :=
  if i < 128 then
    if i < 64 then
      if i < 32 then
        if i < 16 then
          viewsBlock0[(i-0)]?
        else
          viewsBlock1[(i-16)]?
      else
        if i < 48 then
          viewsBlock2[(i-32)]?
        else
          viewsBlock3[(i-48)]?
    else
      if i < 96 then
        if i < 80 then
          viewsBlock4[(i-64)]?
        else
          viewsBlock5[(i-80)]?
      else
        if i < 112 then
          viewsBlock6[(i-96)]?
        else
          viewsBlock7[(i-112)]?
  else
    if i < 192 then
      if i < 160 then
        if i < 144 then
          viewsBlock8[(i-128)]?
        else
          viewsBlock9[(i-144)]?
      else
        if i < 176 then
          viewsBlock10[(i-160)]?
        else
          viewsBlock11[(i-176)]?
    else
      if i < 224 then
        if i < 208 then
          viewsBlock12[(i-192)]?
        else
          viewsBlock13[(i-208)]?
      else
        if i < 240 then
          viewsBlock14[(i-224)]?
        else
          viewsBlock15[(i-240)]?

def nodesBlock0 : Array Node := #[
  ⟨0,3,[ew607,ew620,ew625],localHints 4 0x416827039e63c9786d7dacb53 0x176846877141243573544272510280211585⟩,
  ⟨20,2,[ew114,ew119,ew120],decodeHints 0x3c0e9db71e06f0de1be9f770a780f29e0⟩,
  ⟨42,3,[ew472,ew628,ew662,ew687],decodeHints 0x6aed5dacbcc6b0d61acbcd6bcd79afc1b82104209b5978ef1de4b5f790f21e4b60⟩,
  ⟨42,4,[ew604,ew628,ew662,ew687,ew690],decodeHints 0x208410826f25e3bc779304e1242484af31e43c879308e0ac1582cf35e5bcb79906c01bc9408f25acb596bed7db0360⟩,
  ⟨42,4,[ew469,ew628,ew662,ew687,ew690],localHints 4 0x85308e0dc16826f35e63cb792f21e3b606bed65ac357 0x27b2557b0029667e112a889db7b7c2f933da44⟩,
  ⟨42,3,[ew470,ew628,ew662,ew690],decodeHints 0x78ef1de4b5f790f21e4b606bcd79afc1b82104209b596aed5dacbcc6b0d61acbcd⟩,
  ⟨42,4,[ew606,ew628,ew662,ew687,ew690],decodeHints 0x208410826d6611422846d7dabb576b305a09412826d81ac3586b3095af35e6bf06de4bc900cd6501b59798d7de6b60⟩,
  ⟨42,4,[ew471,ew628,ew662,ew687,ew690],localHints 4 0x8530960dc16826f35e63c9790f1db035f6bcd65ac357 0x28c26684002c7785112e334db8c2c2f494d5a5⟩,
  ⟨42,3,[ew607,ew620,ew655,ew690],localHints 4 0x42383905609c0e796f25e1b606bed6501a02 0xbbc68896220a556933174417⟩,
  ⟨42,4,[ew607,ew620,ew662,ew687,ew690],localHints 5 0x42984b0921141e83704e093cd792f21b035f6b280d01009 0x631473b4ea739e049d4718d700acc63a90f1208429448⟩,
  ⟨42,3,[ew607,ew625,ew658,ew687],localHints 4 0x108a0e416825039e4b5e6b2d4d02202 0x99a36673550722384a144714⟩,
  ⟨42,4,[ew607,ew625,ew662,ew687,ew690],localHints 5 0x42984908e1141e83705a0abcd792d81af3596b08110100b 0x631c46b5c023c8a39d24511700acce11863228a532046⟩,
  ⟨42,4,[ew607,ew628,ew655,ew687,ew690],decodeHints 0x82104209bc9844f2611bc96b2d65e4c1279308e0ac1582c0260dc2940306de3bc779304de6416406f31afb5f406f31b0360⟩,
  ⟨42,4,[ew607,ew628,ew658,ew687,ew690],decodeHints 0x82104209b59792f261235984ad660941282602dacc156b30960dc2940306dafc13408d7dabb576b3059afbcc408d7daf35e⟩,
  ⟨42,5,[ew607,ew628,ew662,ew687,ew690],localHints 5 0x10a612c2484708a0dc1682b04e09410792d81afb5940880d0120101c0340600a01001c02804 0xc9428f8525263d897bf52b69ef3ca4963354c698c352887beb78d5ef2dee8632b99d58c267354553ad25291bdeb9496f78a520b18aa514c602944a1abd352972eae⟩,
  ⟨42,4,[ew410,ew628,ew662,ew687,ew690],localHints 4 0x84b08e0dc1682b04e083cd798f25e43606bed79acb57 0x99a66a63003c556ebbc8223d6a6afc11738d44⟩
]
def nodesBlock1 : Array Node := #[
  ⟨42,3,[ew411,ew628,ew687,ew690],decodeHints 0x82104209b59790f21e4b606b0d61acbcd78ef1de4b5f6aed5dacbcc6bcd79afc1b⟩,
  ⟨42,4,[ew618,ew628,ew662,ew687,ew690],decodeHints 0x20f41e846d65e3bc7792d7dabb576b2f31e43c8792d81ac3586b2f35af35e6bf0a609bc982cd6408b5f404d7e0db60⟩,
  ⟨42,4,[ew431,ew628,ew662,ew687,ew690],localHints 4 0x10a612c1682704a083cd798f25b035f6bcd65ac357 0x99b24b740027aab51128334e66d2c274748585⟩,
  ⟨42,3,[ew620,ew625,ew662,ew684],localHints 4 0x20f41c798f21e1b5f6b0d4d02203 0x889469065564391322373613⟩,
  ⟨42,4,[ew620,ew625,ew662,ew687,ew690],localHints 4 0x84b09211c2283cf35e63cb790d81afb5e6b081101814 0xbbd0ccd5e55977af1a85956d263344596a26⟩,
  ⟨42,4,[ew620,ew628,ew655,ew662,ew690],decodeHints 0x78ef1de4c1383d07a11bc96bed7de43c879308de5bcb798025e6c25402f3608410826f260b3cc404f31acb59405059b0360⟩,
  ⟨42,4,[ew620,ew628,ew662,ew684,ew690],decodeHints 0x83d079e3bc7792d7dafc2484ad7de43c8792051e6c25402f35afbcb6bf0a5acbc9408d65acc16408d65abb576b2f31ac358⟩,
  ⟨42,5,[ew620,ew628,ew662,ew687,ew690],localHints 5 0x10a612c2484707a09bcd798f2de4bc878ed81afb5940880d0120102e0580a81302404005004 0xaadb31b66b53c62d8be757ce316d5b3ce1aa6b72d99a688c297852312def445159ca94a435b4d4a8d6875a256ab8c575a8e315218bcb04d6a6734b5a09cd4a72e8e⟩,
  ⟨42,4,[ew408,ew628,ew662,ew687,ew690],localHints 4 0x84b08e0dc1682704a083cd798f2de4bc76c0d7dacb58 0x99b144eb1c17aab3001f633deb551c1c223d38⟩,
  ⟨42,4,[ew425,ew628,ew662,ew687,ew690],localHints 4 0x214c2382b04e083cd798f25e43c76c0d7daf359 0x99c6446272275563b338112dc6a60027273838⟩,
  ⟨42,4,[ew625,ew628,ew658,ew662,ew687],decodeHints 0x6aed5dacc1683d07a11b59845089ac3586b3095af35e6be02db0423402d8208410826d6609b5f404d7de4bc940504e09412⟩,
  ⟨42,4,[ew625,ew628,ew662,ew684,ew687],decodeHints 0x83d079abb576b2f3211422846d7dac3586b2051b0423402d81af35e6bf0a5e4b59406d65e4c13406f25e3bc7792d7de43c8⟩,
  ⟨42,5,[ew625,ew628,ew662,ew687,ew690],localHints 5 0x10a612c2384507a0b3cd798f25b035f6bcd65ac35740880d0120103806c0d01902a04806007 0xec5aabb571871dd0c5e6bbcf1881a1373215641ce9d67144578c2d6b439b1cb62e70f39441f1d3e308075a5a24bc48b5aa9ce556a2738939a6104ce608416ba2e31⟩,
  ⟨42,4,[ew310,ew628,ew662,ew687,ew690],localHints 4 0x8530961242382d04e083cd798f25e3b606bed79acb58 0x99a6556adde76c64004e224f6c6cbe117f3384⟩,
  ⟨42,3,[ew311,ew662,ew687,ew690],decodeHints 0x82104209b5978ef1de4b5f6aed5dacbcc790f21e4b606b0d61acbcd6bcd79afc1b⟩,
  ⟨42,4,[ew628,ew653,ew662,ew687,ew690],decodeHints 0x208410826d65e3bc7792d7dabb576b2f3211bc984ad6614b5f790f21e4b606b0d61acbcd6bcd79afc1b6c007d00b60⟩
]
def nodesBlock2 : Array Node := #[
  ⟨42,4,[ew326,ew628,ew662,ew687,ew690],localHints 4 0x211c2283d06e0b3cd798f25b035f6bcd65ac357 0xbbd2ccd400275d851128334a66929274748585⟩,
  ⟨42,3,[ew628,ew655,ew658,ew684],localHints 4 0x20840e79af1de1b606aed4d02203 0x690639133613889455642237⟩,
  ⟨42,4,[ew628,ew655,ew658,ew687,ew690],localHints 4 0x82d05609c12820f35e63cb78ed81afb5e6ae81101822 0xbbd0779f195d25335925ccd6e66a6896445a⟩,
  ⟨42,4,[ew628,ew655,ew662,ew684,ew690],localHints 5 0x41b82d056083cd798f2de4bc878ed81acb586ae81101022 0x6b4e74816f0aca9114af1146342126339e6518d0210ac⟩,
  ⟨42,5,[ew628,ew655,ew662,ew687,ew690],localHints 5 0x108e0dc1682b04e083cd798f2de4bc878ed81afb5940880d0120104808c1082003c05806804 0xab5711ae2d63c6298be767ce3135ad34cd58c294a2eb4b8c57ad12315258bc314a6ae6d74614d42918bb4ea62ee539d875054cce4e4b9d376439a228e1b9c875014⟩,
  ⟨42,4,[ew309,ew628,ew662,ew687,ew690],localHints 4 0x85309611c2282d04e083cd798f2de4bc86c0d7dacb57 0x99a1ccd2001b44ad1e18262fad551e1e2f2733⟩,
  ⟨42,4,[ew321,ew628,ew662,ew687,ew690],localHints 4 0x42483d06e09bcd798f25e43c76c0d7daf359 0xbb964462c22755638338112a96960027273838⟩,
  ⟨42,4,[ew628,ew658,ew662,ew684,ew687],localHints 5 0x41b82704a083cd792f21e3b606bed79acb586ae80d01022 0x6b463280ef09d651156f12d29210ac739e8318f052968⟩,
  ⟨42,5,[ew628,ew658,ew662,ew687,ew690],localHints 5 0x10960dc1682704a083cd798f25b035f6bcd65ac35740880d0120105009c1302304006c07007 0xebd70bae2f771dd04c177bad6b4b990c320e713185a64bbc8dad29ce56b437396b9ae108ded45da97bc451a39b1d362e75354cc1f14be30864398a2342d288a4411⟩,
  ⟨42,4,[ew115,ew628,ew662,ew687,ew690],localHints 4 0x85309611c1e83705a0ac13824f31e4bc76c0d7dacb57 0xccd144520016575d191e2f2b5d581e1a2f2f33⟩,
  ⟨42,4,[ew122,ew628,ew662,ew687,ew690],localHints 4 0x42484506e0b413820f35e4bc86c0d7dacb58 0x77815b581c1944530016a33a58581919223a3a⟩,
  ⟨42,5,[ew628,ew662,ew684,ew687,ew690],localHints 5 0x10a60dc16826f35e63c9790f1db035f6bcd65ac35740880d012010560a8140240400700b812 0xe53974a2d6b5aaeba516bc2dce852555cab4a40b0ab9905320e754958261a3eb49d40708d2765ced4a4451b39b15362e758368a23936728cc411cc1f1d3e3086759⟩,
  ⟨42,6,[ew628,ew662,ew687,ew690],localHints 5 0x85309611c1b82d04e083cd798f25e43c76c0d7daf3596b0d5d022034048041602904a0740c00f 0x432d54de554ded62b24c3ba504ced04ce5223ace3cd8a43aea4398c1cef333e514d3314d25213f2f3518b43f4b43d8c0d354361cd3bf6d3bdce06378⟩,
  ⟨70,4,[ew236,ew264,ew270,ew272],localHints 5 0x7caf89c8384702de1b8b6e6d4d7dacb5367ccdd99a174007e4fb9e0 0x49132632446a58c53dd063a0f7a98c8250a921494c250030137be6c581e004807498f228120044035087108140⟩,
  ⟨75,4,[ew164,ew246,ew263,ew279,ew282],localHints 4 0x3f77e6fb9f5b866fade18cb1261a734e59c1 0x99a46675334827a224b2025a7a7b4b411c2⟩,
  ⟨75,4,[ew197,ew246,ew263,ew279,ew282],localHints 4 0x1fbbf37e4fb9f6beb718df58e319624734e59c1 0x88a31761153196a6b3c301d6a6a3c3c4122⟩
]
def nodesBlock3 : Array Node := #[
  ⟨75,4,[ew240,ew246,ew263,ew279,ew282],localHints 4 0x3f77e6fb9beb78642c658930d438734e59c1 0x59a58891445129a22530016a9a9b57171c2⟩,
  ⟨75,4,[ew246,ew263,ew279,ew281,ew282],localHints 4 0xfddf9bee7dafadc337d6f0c718cb12612870e69cb 0xc8c8aac844778090090630b8c811de20505⟩,
  ⟨75,4,[ew244,ew246,ew263,ew279,ew282],localHints 4 0x3f77e6fb9c937d6f0c658930d43a734e59c1 0x58b57781445128325b20016a8b5b59191c2⟩,
  ⟨75,4,[ew246,ew263,ew279,ew282,ew283],localHints 4 0x1fbbf37e4fb9f5b8c6fadd18cb1261a874e69cb 0x774cc499a450050860334011ad2b4c40505⟩,
  ⟨75,4,[ew89,ew246,ew263,ew279,ew282],localHints 4 0x3fb7eefcdf93ee7d6df590319624c34e69cb 0x77866c6424a168119a15114686833001b1b⟩,
  ⟨75,4,[ew177,ew246,ew263,ew279,ew282],localHints 4 0x7eefcdf73866fade18cb1261a734e59c1 0x47946671341279224b200189797a451b2b2⟩,
  ⟨75,4,[ew6,ew246,ew263,ew279,ew282],localHints 4 0x3ff7eefcdf73ed7d6e45c337d6f0c48e69cb 0x77923592c25189112a16115442a2a001b1b⟩,
  ⟨75,4,[ew179,ew246,ew263,ew279,ew282],localHints 4 0x7eefcdf73866fade18cb1261a734e59c1 0x47a4671334127b224a2001597a4a481b2b2⟩,
  ⟨75,4,[ew246,ew263,ew276,ew279,ew282],localHints 4 0x4037eefcdf737d6f0c658930d440734e59c1 0x58398a5778144511cc128b225b22bb20016⟩,
  ⟨75,4,[ew246,ew263,ew279,ew282,ew284],localHints 4 0x1fdbf77e6fc9f73ed7ccdf58cb12440734e59c1 0x66449b315511d7115512cc228922ab20015⟩,
  ⟨75,5,[ew246,ew263,ew279,ew282],localHints 5 0xfddf9bee7d6e19beb78632c4986a2043e8790ea1c436734e59c10740e41c03706c0d41a0330640c41802f 0xa5b9ba773b5f79c55b364b73846b989eb399b78d3b6d535fb595ed6937ad8bb8e8fb392fb9c23b2e83bae87ad61fbbd13ace0f9ac03aec7b9ad7faf7⟩,
  ⟨81,2,[ew57,ew714,ew715],localHints 3 0x3e8634c48f81eb 0x110314608⟩,
  ⟨81,3,[ew714,ew715,ew716,ew717],localHints 4 0x3f37dced9beb1a6247c0f583c 0x2052357382165114211431⟩,
  ⟨81,3,[ew114,ew714,ew715,ew717],localHints 4 0x1f73e876ce1dbeb1261ac2cf81eb 0x88950750032019514160⟩,
  ⟨81,2,[ew128,ew714,ew717],localHints 3 0x3e870edf4f81eb 0x110314608⟩,
  ⟨81,3,[ew714,ew715,ew717,ew718],localHints 4 0x1f9bee70edf5a2b1a6247c0f583f 0x8202323693142117611531⟩
]
def nodesBlock4 : Array Node := #[
  ⟨81,3,[ew45,ew714,ew715,ew717],decodeHints 0x7d0fa1f73123d6de1bb1eb3d6d15891eb6fa7c0f83f36247c18d1eb⟩,
  ⟨81,4,[ew615,ew714,ew715,ew717],localHints 5 0x3f37dcfa1e03b66fad3da2b1a62486cf81eb0821001f03d 0xef7416e83de759c8b235ec6ad647908722a0951ce4810ab28def12d65794a72861001ce5814c641484⟩,
  ⟨81,3,[ew57,ew615,ew711,ew715],localHints 4 0x3e878cdf5bc3156247e0f583c 0x184158355101383861712565⟩,
  ⟨81,4,[ew615,ew711,ew715,ew716,ew717],localHints 4 0xfcdf73b66fadd9a7b4c634c55892233f07ac2183d 0xb1b45bd5e52ca229922562bdb7335787202⟩,
  ⟨81,3,[ew615,ew713,ew715,ew717],localHints 4 0x7dcfa1db37d6acd25a2b1a624c34f81eb 0xaab7098005301b8122614010⟩,
  ⟨81,4,[ew114,ew615,ew711,ew715,ew717],localHints 4 0x7e6fb9f43b66fadd9a2b1a624c3585a1b3f07ac2283e 0xddeb2ca22952beb868f8202bebe77421233⟩,
  ⟨81,3,[ew128,ew615,ew711,ew717],localHints 4 0x3e8702df5ab31261a7e0f583f 0x187138633101486841512343⟩,
  ⟨81,4,[ew615,ew711,ew715,ew717,ew718],localHints 4 0xfcdf73c0778e1dc0b7d68ac4985a213f07ac23840 0xd8166468e62cc228922752338ab6e6aa202⟩,
  ⟨81,3,[ew615,ew712,ew715,ew717],localHints 4 0x7e6fb9f43b976cdf5bc345634c48f81eb 0x99a20760042055811b213010⟩,
  ⟨81,4,[ew45,ew615,ew711,ew715,ew717],localHints 4 0x7e6fb9f43b670edf5bc37668ac4985a1b3f07ac24841 0xdde62c8227529be6f6bb202aa6f6f421233⟩,
  ⟨81,4,[ew615,ew711,ew715,ew717,ew719],localHints 4 0x7e6fb9e03876fad3d8d3124467e0f81eb 0x7744ab306600a90066025522a8225525010⟩,
  ⟨81,5,[ew615,ew711,ew715,ew717],localHints 5 0x3f37dcfa1e4bc076ce1dbeb786ecd65a7b45634c4986b0b4468850d9f83e07ac2584a09011822042 0x5bb7a572ba2f37b5baae59b264e2b74e33359aa651a464c5d04c64c519c65a2b425b741dab55a368521cd13f8d0bdce523884bd2f4a0c64a0074bcc6⟩,
  ⟨131,3,[ew29,ew32,ew39,ew41],localHints 4 0x325628c4986ae359ab1cf41dc3b0754ea1c7 0x37b399a700c3667a22381154⟩,
  ⟨131,3,[ew29,ew32,ew36,ew42],localHints 4 0x33f64ac618a31261ab3563a8c3d2770ec1d5 0x16917786a1b15568001c4432⟩,
  ⟨131,3,[ew26,ew29,ew32,ew36],localHints 4 0x64ac518930d59ab1cee1d83aa734e39c1 0x14b13342001574a488916672⟩,
  ⟨131,4,[ew27,ew29,ew32,ew36,ew41],decodeHints 0x76166b143b0c3586b1259ac60ec3253b0b1d63acd624754ea9d85c67718c1e909eb34272cd416760269d838e71ce69cd⟩
]
def nodesBlock5 : Array Node := #[
  ⟨131,3,[ew7,ew29,ew32,ew41],localHints 4 0x193318628c49669eb3b0754e69c7 0x56029522402375308031232⟩,
  ⟨131,3,[ew29,ew32,ew33,ew36],localHints 4 0x686c518930d59ab1cee1d83aa734e39c1 0x74a414b18891334266720015⟩,
  ⟨131,3,[ew2,ew29,ew32,ew36],localHints 4 0x326628c4d86acd58e760e69c7 0x526538233503272405051343⟩,
  ⟨131,4,[ew29,ew32,ew35,ew36,ew41],localHints 4 0xd0d8c314624b35059f03d2770ec1cd38e14c29051 0x5ac5a2a150593ab335e3d3aba4585464347⟩,
  ⟨131,4,[ew13,ew29,ew32,ew36,ew41],localHints 4 0x34364ac618a31261ab34f81dc3b0734e39c1 0x36937786a3b36862353202a68683c3c1142⟩,
  ⟨131,4,[ew21,ew29,ew32,ew36,ew41],localHints 4 0x343630c51892e359ab1cee1d83aa734e39c1 0x47a4179114c1667933480159797c4c4b122⟩,
  ⟨131,3,[ew29,ew34,ew36,ew41],localHints 4 0x64ac898a31261ab48ee1d83aa734e39c1 0x4894778114b126a233420015⟩,
  ⟨131,3,[ew22,ew29,ew36,ew41],localHints 4 0x64ac518930d59ab1cee1d83aa734e39c1 0x47a466723342889114b10015⟩,
  ⟨131,3,[ew29,ew32,ew40,ew41],localHints 4 0x64ac898a31261ab34ee1d83aa734e39c1 0x4694778114b128a233420015⟩,
  ⟨131,4,[ew28,ew29,ew32,ew36,ew41],decodeHints 0x761893143b0c3586b1238e71cec32538e735893223aa754ec1cd382704e39dc59ab35059d80b27602c1c70ae71d719cd⟩,
  ⟨131,3,[ew29,ew31,ew36,ew41],localHints 4 0x686c958c30d5c6b35639dc3b0754e39c1 0x36b3889113a1556422370014⟩,
  ⟨131,3,[ew15,ew29,ew36,ew41],localHints 4 0x325626c35669eb3b8760e39c1 0x267606500420165618213010⟩,
  ⟨131,3,[ew9,ew29,ew32,ew41],localHints 4 0x193325630c49669eb3b0754e69c7 0x57029522402365308031232⟩,
  ⟨131,4,[ew29,ew32,ew36,ew41,ew43],localHints 4 0xd0d97b25644c61892e359a82cec1cd38e1742e05b 0x97255657e5133037a335c34478b5d583a38⟩,
  ⟨131,4,[ew0,ew29,ew32,ew36,ew41],localHints 4 0x34365ec958c314624c3571acd58e760e69c7 0x2782667002a03572b250905442c2c090911⟩,
  ⟨131,4,[ew23,ew29,ew32,ew36,ew41],localHints 4 0x34364ac61892e359ab1cee1d83aa734e39c1 0x47c417a114b16723342001597c4c4a1a182⟩
]
def nodesBlock6 : Array Node := #[
  ⟨131,3,[ew29,ew30,ew36,ew44],localHints 4 0xd0da0b14624c34ee1d83aa734e39c1 0x41a1667484001533422792⟩,
  ⟨131,4,[ew29,ew30,ew32,ew36,ew41],localHints 4 0x352686c61892cd58e770ec1d539a71ce0861 0x58b528025b298b5b5a27783445311263cc3⟩,
  ⟨131,4,[ew29,ew32,ew36,ew41,ew44],localHints 4 0x343682c958c314624b34ee1d83aa734e3861 0x664cc447841179094a4522527b233425225⟩,
  ⟨131,3,[ew29,ew32,ew37,ew41],localHints 4 0x325630c4986ae359ab1ced9d83aa750e69c7 0x47a499b700c4667133482115⟩,
  ⟨131,4,[ew1,ew29,ew32,ew36,ew41],localHints 4 0x1a1b25630c4986acd58e82cee1d83aa734e3864 0x48d49b8b4c4778233425225a86404112525⟩,
  ⟨131,3,[ew29,ew32,ew38,ew41],localHints 4 0x630c518930d59aa3cee1d83aa734e39c1 0x47a4889114b1296233420015⟩,
  ⟨131,4,[ew14,ew29,ew32,ew36,ew41],localHints 4 0x686d058c314624c3571acd416770ec1d539a71ce0866 0x5bc5ab225f23be344531126887505d29393⟩,
  ⟨131,5,[ew29,ew32,ew36,ew41],localHints 5 0x686c958c314624c3571acd58e82cee1d83aa734e39c10ce194318620c017c2f05a0ac1542a050 0x9425096e9496e58942905b6f6566964e6f74368d9376d94a1094b7a9360d3ba93356f32d69423aee93a0f9476f9461093b6e1c5ac13b2c0b9ad04731⟩,
  ⟨153,3,[ew96,ew334,ew336,ew338],decodeHints 0x7d0fa1f73123aae5dba9d53aac99851d56f0de1be9df61ac35891df634754ed9d5⟩,
  ⟨153,3,[ew319,ew336,ew337,ew338],localHints 4 0x3fc72edf5bc37564cc698930d61477ced9d5 0xb805ac5703099a260104452⟩,
  ⟨153,3,[ew319,ew334,ew335,ew339],decodeHints 0x1f43e83aac99851d53aafb9fe1d561ac35891df3befba049df634754ed9d5⟩,
  ⟨153,4,[ew319,ew334,ew335,ew336,ew338],decodeHints 0xc49be86b7dcdf5f9b123aae5dba9d53aac99851d53aa86c351d56f0de1be9df61ac35891df3be1a5071df634754ed9d5⟩,
  ⟨153,4,[ew319,ew334,ew336,ew338,ew339],localHints 4 0x812ff1f9bee6facc58d3123be76cea86b 0x7744890166118a11661355338b335535121⟩,
  ⟨153,4,[ew16,ew319,ew334,ew336,ew338],localHints 4 0x3f37dcfa1cbb7d6f0dd598b1a62477ced9d5 0xac809600550778224424010b83350504242⟩,
  ⟨153,4,[ew97,ew319,ew334,ew336,ew338],localHints 4 0x812ff1f9bee7d0e85c3b7d64cc698930d61477ced9d5 0xbc50ce007302cf24452601088d5a0a09292⟩,
  ⟨153,5,[ew319,ew334,ew336,ew338],localHints 5 0x105a09bf37dcfa1d0b9770edf5bc37566acc59331a624c358521b41c77ced9d50de1b83686c 0x1aef6162560e2f702e4b41324456544573041244413444396d43b494116439a513cef13ce5239ae63996a3b30a3b16b39b06431ec41884419e543084⟩
]
def nodesBlock7 : Array Node := #[
  ⟨155,3,[ew202,ew220,ew221,ew222],decodeHints 0x1842404a2901e4a4077a901e3bc73ba9018a9dd3ba7d0f91dd3bafb9de1dd⟩,
  ⟨155,3,[ew3,ew202,ew221,ew222],localHints 3 0x78eee98c315616900fc1dd 0x3a682801c1a6af208⟩,
  ⟨155,4,[ew202,ew221,ew222,ew225],localHints 5 0x7eafb9ea3d0798f25e3ba6746e79ce31a630c5585b084a2900fc1f43e477439071 0x358d5952b671a465ca330c67292c0b9a50b319693ccc614850b3e1268ac21284c3198a508c212c45b90ab18ae2⟩,
  ⟨161,4,[ew421,ew448,ew450,ew454,ew459],decodeHints 0xb1decb7058e755cbb6d3aa75563b14846df611b7d84ab1da19d56f0de1be9e961ab1d692c770a754ed9d53d2d11a21e9⟩,
  ⟨161,4,[ew421,ew450,ew454,ew458,ew459],localHints 4 0x109611c1e7fae15beb78686d09a032c628b1cf49d5 0xd9d9c9d92279b900e738891a11a1541611a⟩,
  ⟨161,3,[ew421,ew450,ew454,ew460],decodeHints 0x58ef660f2c73aa755b6b7d64cb1dfcac76f0de1beb4461ab1d692c77007a4f4b6d⟩,
  ⟨161,3,[ew421,ew450,ew454,ew456],localHints 4 0x3d96fade1b836d684c5186ad258e7a4ed9d5 0x3c930b800360aab253437010⟩,
  ⟨161,4,[ew103,ew421,ew450,ew454,ew459],decodeHints 0xb1decb7058ed0dbebfd6fac99a1ac76f0de1be9e961ab1d692c76847a4f4b850eedf43b37d84ab1cea9d53d2d10f4b44⟩,
  ⟨161,3,[ew409,ew450,ew454,ew459],localHints 4 0x4257b2e5dbeb786e0db5a12d258e7a4ed9d5 0x3b730a6003c0889223435010⟩,
  ⟨161,3,[ew421,ew450,ew454,ew461],decodeHints 0x58eb1db837d3aae5db69d53aac99d91d56f0de1be9e93d2d01961e970a754ed9d5⟩,
  ⟨161,3,[ew421,ew450,ew451,ew454],localHints 4 0x3976fade1b836d684c5186ad258e7a4ed9d5 0xb39303600c805343aab27010⟩,
  ⟨161,4,[ew205,ew421,ew450,ew454,ew459],decodeHints 0x1079bec236fa755cbb6d3aac9a129d56f0de1be9e93d2d01961e970a754ed9d50f6df43d37d58eb1da19d50f27a5081e9⟩,
  ⟨161,4,[ew421,ew449,ew450,ew454,ew459],decodeHints 0xb1decb7058e755beb6d3aab1d8a1d5846df612ac784ab1dd01d56f0de1be9e961ab1d692c7684754ed9d53d2ed5da9e9⟩,
  ⟨161,3,[ew420,ew450,ew454,ew459],localHints 4 0x802f65ceb976f0dc1b6b42658b1cf49d5 0x2a62085002b0779112324010⟩,
  ⟨161,4,[ew421,ew450,ew454,ew459,ew462],decodeHints 0xdf5beac77c4f8963ac783d08d639d53ab08dd036d740b1e00ac74207a4f487e3d2ec1ce9e961ab1d692c770a7a4f4b85⟩,
  ⟨161,3,[ew421,ew450,ew455,ew459],decodeHints 0x58ef660f2c772ee5dfcb7d3aa7558a2c76f0de1be9e961ab1d692c75b47a4f4b85⟩
]
def nodesBlock8 : Array Node := #[
  ⟨161,3,[ew421,ew450,ew453,ew459],decodeHints 0x58ef65b82c73aae5db69d53aab1d8a1d56f0de1be9e961ab1d692c770a754ed9d5⟩,
  ⟨161,4,[ew24,ew421,ew450,ew454,ew459],localHints 4 0x847005ecba072ee15beb786e0c35692c73d275440880 0x4d74bc9c4e488936454a33af91404223a3a⟩,
  ⟨161,4,[ew206,ew421,ew450,ew454,ew459],decodeHints 0xb1e0f42358ee5e119d53aab1d8a1d53d2ec1ce9e961ab1d692c7684754ed9d56fadf5f12c77c4b1dd01d570a7a5c29e9⟩,
  ⟨161,3,[ew102,ew450,ew454,ew459],decodeHints 0x58ef65b82c73aae5db69d53aab1d8a1d56f0de1be9e961ab1d692c7684754ed9d5⟩,
  ⟨161,3,[ew421,ew454,ew457,ew459],localHints 4 0x3976fade1b836d684c5186ad258e7a4ed9d5 0xc803b933060aab270105343⟩,
  ⟨161,3,[ew104,ew421,ew454,ew459],decodeHints 0x58ef65b82c76f0de1be9e961ab1d692c73aae5db69d53aab1d8a1d53aad08ed9d5⟩,
  ⟨161,4,[ew421,ew450,ew452,ew454,ew459],decodeHints 0xb1dbeb70846df5f12c73aae5db69d53aab1d8a1d53aa218429d56f0de1be9e961ab1d692c73d2211081e9684754ed9d5⟩,
  ⟨161,4,[ew421,ew450,ew454,ew459,ew463],localHints 4 0x108e053fd7c4e81c2b7d6e0d11a1b4258e7a4ed9d5 0x8833eb705500ac00550266229d226624010⟩,
  ⟨161,4,[ew25,ew421,ew450,ew454,ew459],localHints 4 0x211be27b2e5dbeb786dad11a1b4258e7a4ed9d5 0xbc90a700550889226624010d93350506262⟩,
  ⟨161,4,[ew105,ew421,ew450,ew454,ew459],localHints 4 0x847029febe27b2e81c2b7d684c5186ad258e7a4ed9d5 0xbf30ad0036029e25343701088c3a0a09292⟩,
  ⟨161,5,[ew421,ew450,ew454,ew459],localHints 6 0x109611be27b2e81cbb856fade1b836d688d0da1314624c35692c74207a4ed9d5114224440871062083f87d0f81e03a874 0x2d08502a06df2608592106d01cc84c19e6dd15e85810c6cc0cc88c09641005689400c40c3ce6da3dc3da3dc6db3ce3ce3ce4d23d74103d74d13ce4103dc5953ce30c3ce58d3dc30c⟩,
  ⟨217,4,[ew843,ew852,ew860,ew862,ew864],localHints 4 0x83304debba971ce29beb6e666a55461fd3ee78ce69c7 0xa9019e101032c8220f042219b950507151d2625⟩,
  ⟨217,5,[ew839,ew843,ew852,ew859,ew860,ew864],localHints 5 0xb4506609bdd7b6ea5c537d6e0db99e333630c4971acd41c7f4fb9e73c6734e388c 0x142a244de85207270cc318868b0e148244415d094306d1a43180441094280042338561⟩,
  ⟨217,5,[ew759,ew843,ew852,ew859,ew862,ew864],localHints 5 0x16a60cc137f4f5dd4b8a6fadb9adb1862ac49692cd4267f4fb9e73c6734e388c 0xc1e153e8a4047170c61a846a58df37b02c0d94c5486d1b04f38822094490086618882⟩,
  ⟨217,5,[ew759,ew839,ew852,ew859,ew863,ew864],localHints 5 0x1059edbd5752e29c237d6e0db99ab15624b3524a4548890cfe9f73ce78ce69c7 0x207825557aaca14dc2308481298204a008800a5800268030a046152d411144100404⟩,
  ⟨217,5,[ew140,ew759,ew839,ew852,ew859,ew864],localHints 5 0x20cc1682904e083d5752e29beb6e66ac6186ae359ab1cfe9f73ce78ce69c7 0x22d9344f60853a080e68129500025802d804c64044510401011b26c8e7154550280a08c28⟩
]
def nodesBlock9 : Array Node := #[
  ⟨217,6,[ew759,ew839,ew843,ew852,ew859,ew864],localHints 6 0xa333564b49583305a09be27b6f25d6ba9720e29beb706dcd658c315624b3524a444869091fa3d4788ed1d2394708dd14a1341c800fe9f73ce78ce69c712023c4708d 0x1aa5aa219e8a606a168698696192599f1a1186786ada6ab79c19a1958614e9a588614a9a5169a0eaa8269a46aa9618642bad71863ebac48448e98a38611291046c439a6816db11a104384b061ac38b10610db9d119105345b6186d34c16114569a35b6c069a15b1451862ab24a18616b14ebc715914e10414d154508⟩,
  ⟨217,4,[ew759,ew839,ew840,ew859,ew864],localHints 4 0x81cea5d3b7d6f0dc1b533766ac61892cd3c6780e69c7 0xffa43ce33543bbc0046070032d92284221322602⟩,
  ⟨217,5,[ew368,ew759,ew839,ew859,ew860,ew864],localHints 5 0x20cc137b6f55d4b846fade1b836e678cd599b18624b8d66a423c6734e3892 0x147d1e59b4a72b9cf0c021804a8099f278845324280987160c0319065a8d4158c66⟩,
  ⟨217,5,[ew759,ew839,ew852,ew860,ew862,ew864],localHints 5 0x16d20cc137f4f6debbd5752df5b7356678cd599b18624b8d66a8c3c6734e388c 0x2c9c53ba8729cb61bda3196a360c6774dc8084e83c50350cce838a62a4421ac6621006⟩,
  ⟨217,5,[ew373,ew759,ew839,ew852,ew860,ew864],localHints 5 0x83305a09bdb7aaea5d2b846fade1b836e6accf199b18624c3d86ae359a78ce69c7 0xefa9c526096211dce780a5040028808f9bc2112844040061d1a3b0c62b890020c69⟩,
  ⟨217,5,[ew376,ew759,ew839,ew852,ew859,ew864],localHints 5 0x104dedbd5752e95c237d6f0dc1b7315624c3571acd486908fe9e73c6734e39c1 0x1157207368c6860def8594a5a22390c50a090b4086518800126d0b410b42c671982120922⟩,
  ⟨217,5,[ew759,ew839,ew849,ew859,ew860,ew864],localHints 5 0x5fb83304dedbd5752e11beb786e0db99e335666c61892e359a78ce69c7 0x126c9a38ac65189ea150421cc4c6340e001c019800120046c1a108c871244401804⟩,
  ⟨217,6,[ew759,ew839,ew852,ew859,ew860,ew864],localHints 6 0x52c9c528a0cc137caf89edbd5792eb5d4b846fade1b836e6becf99e335666c61892e359a92522a4147c8f11da3a4728e11ba2941e838f19cd38e25c4b09512824c4788d 0x16b2c4a38d4b2c4638d7b17aa3a6ab215e35ccbd95d65c99c99a39669e026324b3cf2552494c918e389b89b575edbad2572478e292c8a48e31ec1e41641cd1c704790d9071076975da0da1d71c70877c925f29c1c91d8318ae38eb3286238d0c086162105d760c61031b60925eb5d789258b586071cc69a0071d8698⟩,
  ⟨217,5,[ew759,ew839,ew842,ew852,ew859,ew864],localHints 5 0x4197f4f6dd4ba46fadc1b7335630c55892cd58e9111d9e73c6780e69c7 0x1127207168c6850de6795284a283a0df37ad284a16360c000be0139d01108612042420424⟩,
  ⟨217,5,[ew368,ew636,ew759,ew839,ew859,ew864],localHints 5 0x419826f6dd4ba46fade1b836e66ac61892e359ab1cf39e33c0734e39c1 0x7934ee73c213a8227c046388000966f9bd27505414089161087a116118c8225284⟩,
  ⟨217,5,[ew636,ew759,ew839,ew852,ew862,ew864],localHints 5 0x10660b4137f4f6debba9748df5b7335630c55892e35a4b35639e73c6780e69c7 0xd27187068c66b0dd372c0058d830b9e1294c410861204274ba89a992350d694c501⟩,
  ⟨217,6,[ew636,ew759,ew839,ew852,ew859,ew864],localHints 6 0xa5728e1dc19826f89edbc975ceb5d4ba4708df5bc3706dcd7d9ab18624b8d66ac74929151fa3c4768e91ca3846e8a5071e73c6780e69c738226c4d099 0x159d599e9669dc55e54790789e86291b1de1c7387a15568ae81d51c479d7e775f79e1271043846155580981151040446871da2591071052858de7a32a015e14e294395545385147188a062071c5a052040c56031441086083e79d379e4279d179ea4e5d3555328a121c7368a0e1c72d860e10401860e104a8e593145⟩,
  ⟨217,6,[ew759,ew839,ew852,ew859,ew865],localHints 5 0x2a94bc9772ea5cc19826f55e4bc6748df5bd3786d4da1afb5966ac618ab1261ab3520a2942678ce69c7 0x2a2e829a4629ae62a248296b4e0a42e0aa2e7252d8982d60c6de189d08c22aa50282f0282402aaea18107ca8c71a908c80c0d0060db442db46bd0040297a1e4e4124cc625908258c624d08d5842dcf0fe4c42d5b16ccc002114e20c00ccd51⟩,
  ⟨217,4,[ew756,ew759,ew839,ew852,ew859],localHints 5 0x41081cfe1e33c36fedf5bd378624b8d669e73c6780e69c7 0x7be03438e84316809cc11086122128294ea50da3021480902a⟩,
  ⟨217,5,[ew640,ew759,ew839,ew852,ew859,ew862],localHints 5 0x83304dfd3d7748e05beb35630c55892e359a8fcf39e33c0734e389e 0x7392732112a204295c164610a21144940863208a21140d699a9925a47122d6ade2⟩,
  ⟨217,5,[ew373,ew640,ew759,ew839,ew852,ew859],localHints 5 0x106609ba5748e05beb78630c558930d5c6b34f39e33c0734e39c1 0x44a88848424804493886320800095a98a5a47118c685e231a4491161388e28b62d⟩
]
def nodesBlock10 : Array Node := #[
  ⟨217,6,[ew640,ew759,ew839,ew852,ew859],localHints 6 0x552a9f53aa6cbc83305a09bc9748e11c0b7d6f0d7dacb35630c558930d5c6b3563a4147e8a50c20e3ce78cf01cd38e7045009f 0x8c654689f38e8df5528863860434508533900134518433838832438d61868d621488318328438d28f44d28f38e2844449041858c77c58c71868847c48470c22844c22840c38474c72d87982dd38e2dd79d2d838e2d87d891c18691c7d99181862dd6972d80d72d86982dd0c332031b918104⟩,
  ⟨217,6,[ew759,ew839,ew856,ew859,ew864],localHints 6 0x55f98b2b255c9383304df13db75ceb5d4ba5748dfdbeb7066ac4971acd58e90d1ba1341c79cf29e33c0778e69c7 0x74c68c79945879969074c44c7c44442962957d64517c47c428438429b30c29b38e28430474f4517946927d445174f68f25438e24f30c24f38e25430c28a8007cf1007411c17974517972137414411c130b70d38b1cd30c70138128d1032816c328110428d6cd2462422413c12411c12463c5⟩,
  ⟨217,6,[ew368,ew759,ew839,ew859,ew864],localHints 6 0x157e9e53ba313160cc16826f89edbae75aea5d23846fade1b836e66ac618930d5c6b3563a434848dd0c2133ce78cf01cd38e7044d093 0x90e7ce95e5dd95e7d590e5ce9835d69587d69585d79037c328345029239029245128338390424495c5d795c2199045c404438d8cf44d00f38e8c44442870c22844822840c32874872c67c699b5da99b7d49865c62c68062e138e2e18202c63863223139860c32e11c52c61052c61c62e1104⟩,
  ⟨217,5,[ew639,ew759,ew839,ew852,ew859,ew864],localHints 5 0x20cbdb752e91c537d6e0db99ab1862ac4966ac74828fcf39e33c0734e39c1 0x1347a49371089590318042950424684b0941084a863254000960781949526a4a918160442⟩,
  ⟨217,5,[ew759,ew839,ew852,ew859,ew861,ew862],localHints 5 0x17f20cc137f4f5deab816facd58c315624b8d669e73c6780e69c7 0x12594a75c0e38c4635b0633a06002deb49d2e48d43204240ada109cc11086120424⟩,
  ⟨217,6,[ew759,ew839,ew852,ew859,ew862,ew864],localHints 6 0xa7b3a662419827009fd3d7792eb9d6ba9748df5b735f6b2cd58c315624b8d66a4948a91121a3c4768e91ca3846e8a50a2133ce78cf01cd38e2945209f1362504788e 0x188a250d5168a24c64dbadbb628adaeb6e26cfb996d864a9ca9629259e12a228a44ab17b2c56c29028a7cab1b6ec7dc29b29d8a2aaba6a8a276b752bc77581d26db74f7523e874f76028a80f79d28a2042268a298c8c88882c52c838820120b38b20321a6db6826886c820a24bb092ca288b082cf2c874820020b74b⟩,
  ⟨217,5,[ew759,ew761,ew839,ew852,ew859,ew864],localHints 5 0x104dedbd5752e95c237d6f0dc1b733c63ec618ab1261ab8d66a3e47078ce69c7 0xb57145368845489ef800e740002902d0b40a82a04410c11028d0a40a82a04c1180b01821⟩,
  ⟨217,6,[ew373,ew759,ew839,ew852,ew859,ew864],localHints 6 0x157a56c4883304de63c975ceb5d4ba5748e11beb786dcd658c315624c3571acd4929152123c4768e91ca3846e8a5099e73c6780e69c738229c50095 0x17997a9d76a9a65dd5c790789d86291b1dd1c76879d75e76981d71c475c7a671e75d12610e2d63975c438410b1251c794b8041c414116375d8c97c574514e1555d75405455c51471889c62071c59c52040c57831441087883e699375d42698f75da0e5135d43279d21c73679d11c7a4e65310429554e14509554e145⟩,
  ⟨217,7,[ew759,ew839,ew852,ew859,ew864],localHints 6 0x20cc137c4f6de4bae75aea5d23846fade1b836e6bed659ab1862ac4986ae359ab1d2323c4768e51c23745279cf19e039a71ce08a814c28c510a113a2704c091 0x4d7b1752b8ea52bb214d78d754da4d5678e6567a6054d8cd48d78d46d5d74ad79b44d5cd4ca8e2524b225248e34cab0a20a69941c5d91dc69a40a5ca44a18a49f34d49f15d44a34a4cb10b5288e35280e54cb8cb08b5d63d86960585d73cb68b44b34c48eb4c48e34d44bb4b40e2893cb70900b28a40e70e⟩,
  ⟨219,6,[ew672,ew793,ew839,ew892,ew900,ew902],localHints 6 0x14ba144237e6fb9f5bc9784f01dc3b170cdf5bc3766c0d49a7b48686c758e319624c2d84a624be9792e2594b09592aa544a69492824f468840f99ef3d6734e59c1 0xbaa9ae2a6baaa2a2884a049a2966a2012210428476b71d2d612b1018a18ea8638a206a04128162b6582d506b041b817c411f19b044042a829e28a7aa40a208f3da3ebac23c20840c5b43144102b4214100260008104560532cb148a236cb108a22cf5d4ad722db5210426db531041d860f0413986110412cf794082⟩,
  ⟨219,6,[ew674,ew793,ew839,ew892,ew900,ew902],localHints 6 0x2aa42884afcdf73eb784f01dc38d718e19beb766e8d81acb5269ed21a1b41632c4986b0b4c49853025d4b29592aa544a69492824f468840f99ef3d6734e59c1 0x16a68a8da2aa6958c5843049a99663601291047446d669b7541161013018a98e235f0690415955ea55759606a041b4178411e19904404f3e43e9a423c20aa09c59672a6025820840c5b03144102b021410025c00810455c534f853a612abad35962ebacf59622cb1110426cb121041e288f0413a289004134f9d3082⟩,
  ⟨219,6,[ew793,ew839,ew896,ew900,ew902],localHints 6 0x12be574989290a1fbbf37dcfade13c0770ed1d8b806fad49a7b48686d058a3124b69691a2104107ccf81ef3d67a0e69cb 0x84c6da89c4da89c6db1cc4cc2c44c42d86d72d84d32c46c42c43042d17102d130c2c470424f4d38966d48964d324f6db25630c84f70d84f30c25671c2cb2802cf1002016c18994d38996d57c14c120170185230c85270e7c13012dd1032c17832c11042dd79d2462422413c18018018063c5⟩,
  ⟨219,5,[ew793,ew839,ew892,ew900,ew901,ew902],localHints 5 0x850fddf9bee7d6ee1beb786ecd21a1b19624c3585a5749e7bce69cb 0x20d835ef81cf189c4e5888210c4a2898c68100020c6380024820d8342189e2714c5202008⟩,
  ⟨219,6,[ew793,ew839,ew892,ew897,ew900,ew902],localHints 6 0x11de144037eefcdf73c9784f01dc3b170cdf5bc3766c0d65a934f690d0da0b19624c3585a624c29812ea594aa95129a524a093d1a22a4107ccf79eb39a72ce08ad 0x1751752288f3cf514a548a2514a945d71681668a59a880588515e15c5db71e5455c515216d2adb4bb454c50a28633e18e28823820975983566175c230208e0ac26cb07b024420ae09f1457c76821420ce0e78a29cf9038830cc0dd5d774d6435c30d00eb22bac0ac33830c5106b44185143b431820436010c2086606⟩,
  ⟨219,7,[ew793,ew839,ew892,ew900,ew902],localHints 6 0x850fcdf73eb792f09e03b8762e19beb786ecd81acb5269ed21a1b41632c4986b0b4b49592aa534a093d1a22a41081cf99ef3d6734e59c115c2b0558aa 0x416a6846a86846aa690d68563c89c84658644659df3888483c874841b59a41b7543885882c5860462a60462861345a45285595417a95417596345a854c54c54de2083de099385205046a46466861466a63306846006a8641c59641ca983065863862073c9ac73c9208386ac63491443065c44861454895c9⟩,
  ⟨220,5,[ew227,ew259,ew273,ew285,ew290,ew292],localHints 5 0x1fbbf57dcf6dbeb7b6f2dc18cb18624b8d70acd596b24e69cb39271ce29c3 0x112721ef8884860a10890c641000150b1994e74142113063236719c5686098269124a9545⟩
]
def nodesBlock11 : Array Node := #[
  ⟨220,5,[ew234,ew254,ew273,ew285,ew290,ew292],localHints 5 0x59eb0afddfabf47dcfb5c337d6f6de58d319630c598931061cb8d66a6739a724e39c5 0x4c26973a0139d217be0c421310a8359427029681a86cc6b070c0c6920c000ac4219ae3⟩,
  ⟨220,6,[ew234,ew259,ew273,ew285,ew290,ew292],localHints 6 0xa373e26bcbe8bb0b5fbbf57e6fb9f6be27b6e19c237d6f6de5b831a632c618b312620c3966a6b4d49a533a664c693d189cd39671c588b0 0xd78d7186dc7953583426166625996180a208240e48d39241008d09361769e5da6184de4da34d4df3d334d69f6a20824e04530828a082379d85862179e8d860534d85042134d0504220828524a10828924a12212134c82142e62e661892390b61800d3494101cd34a4108820884921820884929c80cc4c394810c844⟩,
  ⟨220,5,[ew201,ew259,ew273,ew285,ew290,ew292],localHints 5 0x3f77eafcdf73eb7b8df5bcb1e630c49872e35c2b7d66ac939a72ce39c5 0x2108a9ad70529505cf71c845482c09c6e88c6a90c000acc31d1d174552294330cc421d068⟩,
  ⟨220,5,[ew254,ew259,ew269,ew273,ew285,ew292],localHints 5 0x5908bcfd5f9bf07dcfadc337d6f6de58c312620c3984ae359a99ce69cb39271ce29c3 0x73a027be0400056642ec529825acb09942113463244ac316529c282a8aa4490e7c3105⟩,
  ⟨220,6,[ew254,ew259,ew273,ew285,ew290,ew292],localHints 6 0xaab3e63c45e87afd5f7386708df5bdb79632c618931061cb8d70acd4d69a533a6349e8e1189cd396724e39c53862d0598b1 0x1575581a6a075d55a5456986df61b69a15f14555358c4d655515f14769971d65c69a1dd1c755444c5115551c21d11431de0c714545e44874885a6a175d21a20834835554c30c7c510858420515f5962471885c62071c05d78dd74f69a3dd76069a8cd40f5507de78b1452de79f14505144a1c729144e1c788d48f208⟩,
  ⟨220,5,[ew172,ew259,ew273,ew285,ew290,ew292],localHints 5 0x1fabf37dcfadeab7d6f6de58cb18624c41872e35c2b7d66acb39a72ce39c3 0x2529adce80529585ef8094a588000d5108c08442c2c0a046136709c28b2942c0b04d11c63⟩,
  ⟨220,6,[ew259,ew269,ew273,ew285,ew290,ew292],localHints 6 0x158683d018d7125fbbf57e6fb9f5be57aae19c237d6f6de58c3095c6b8566a6b4d298d27a3139a72ce49c738a70c5b0b4 0x1f6996d465b69a7d450451255e49551411e1046c444a4516d111e10651359a4d651419a1862c62db6cb2d078408670218411e71c8a188c51431f31f51488b34c6cd79144b10425144b10480b38c1861da1d851461a5c75071db1cf28f3db3c70073c40c74431c410f44f7461475851c619d5961cb1cf04f3c83c72c7⟩,
  ⟨220,7,[ew259,ew273,ew285,ew290,ew292],localHints 6 0x3f77eafcdf73e57c4f6deab86708df5bdb796e0c658c31261cb8d70acd596b2535a6a4d09953226349e8e1189cd396724e39c53862dc5a8b2 0x4549544637a246395b45479434579c39f2dc39f79e3452c52c56173195173196182c550540779d42095d42079e4079472875123159923155140879872d51432c79c32c71452d59d53c89483e479e3e49613c87882485133166133165140486082d61442c86442c81452d66562681c62886862881c702869a⟩,
  ⟨222,6,[ew811,ew859,ew906,ew921,ew937],localHints 6 0x5b583706609c0b80f00dfdbf77eafb9f6bec7ccf4db035f6a4d3da6b44686cc998b2e64cc658c30d618c1d71a784ee94d1aa2c 0x90c84c92069f92085690c68c90969891b85891b69a90984908949109430c09448d08930c90784791e69d91e85790768704788705530c05588f04730c0a32480876c80872490a36db90e69991c85991c69a90e84e01c30b00e88b00e30c01c8a210e6c51132451136d010e24904e1c60412860c31c70ce28a⟩,
  ⟨222,6,[ew730,ew811,ew859,ew921,ew937],localHints 6 0x2e951e83304e05c077eafb9f63e57c8f75ee3d57a6f49b035f6a4d3da6b44686cc998b2e64cc658c30d5c6b8563a7c4ee9291aa2c 0x94c88c9617a096189794c78c94688695b79995b8969467860468c605530c0558cf04630694778795c89a95c79894788700730b00e8cb00e30c0078c704e1850472850c71860ce28a94979d95f89d95f79e94988908949109430c09448d08930c09f28808918810928911f1860894c991f1c709f4d00891c7⟩,
  ⟨222,6,[ew811,ew859,ew900,ew925,ew937],localHints 6 0x5ba83706609c0b80f00dfdbf77eafb9f6bec7ccf4db035f6a4d3da6b44686cd19933165cc9992319630c3570a7d4ee9b11aa2c 0x90b84b92069f92085690b68b90769891b85891b69a9078470874910942cb09448c0872cb90884891e69d91e8579086881088851152c511588f1082cb0631c60486c60481c70636db90e68e91c85991c69a90e84e09c2ca08e88a08e2cb09c8a200e6ce0131c70136d000e1c704d04904e2090ce0ce0cd208⟩,
  ⟨222,6,[ew732,ew811,ew859,ew900,ew937],localHints 6 0x2ead3283304e05c077eafb9f63e57c8f75ee3d57a6f49b035f6a4d3da6b44686cc998b2e64cc658c30d5c6b8563a794ee98d1aa2c 0x94979d95f89d95f79e94988994688695b79995b89694678604624804a7c804a2490467c694778795c89a95c7989478870077c70132490137d000724704e1850472850c71860ce28a94c88c9617a096189794c78c08c50c09225109250d08c24c08c54c9231860a354f08c1860a338b08c1cb10c38c9231c7⟩,
  ⟨222,6,[ew733,ew811,ew859,ew900,ew921],localHints 6 0x10be0cc1381701e01bfb7eefd5f73ed7d8f55e9bd26c0d7da934f69ad11a1b32662cb993319630c3571ae158e9fd3da774ea8d51622844886504a07 0x10f61711a49201a6130cf49218ca4c19b49219ba5518c48c18c3ce19088e1903cf18c88c14d491154a5115449214da4d14d88d1593cf15989614d3cd19430b18d40b20d30c2144100e19e61e84920689dd1e14920a889f1e13df0618a11e83cfaa1964aa830c2a895c2a130caa88e0aa134d2618de26834d⟩,
  ⟨222,7,[ew755,ew811,ew859,ew900,ew921,ew937],localHints 6 0x28ecd885f06e0cc1381701e01bfb7eefd5f73ed7d8f99e9b606bed49a7b4d688d0d9933165cc998d319630c3571ae14fa9e13ba764d898d29a4a46a8b1038bd1782ec5d0b9 0xbd7b17beb96abebb21bd7957bd3963be6b23be6965bd3b1315375c15f5d715f7581535d7bd4b14be9968be9b22bd49541d4b541e05d71e0b5a1d45d71ee4d21d49921d44d31ee9a6bd9964be7b24be7965bd9b191a75d6199b561995d71a7b6d19999919e4d319e99b1994d31d91d91c751434d355bef1c434c965bccbcc36f9651ca1c334f5d71cb1c234a5d71c81c134e4d31c91c03484d31f11d034f5101f01d134f651⟩,
  ⟨222,6,[ew672,ew811,ew859,ew881,ew900,ew921,ew937],decodeHints 0x1974077a6cb9f63ec7dd04da6b2e662cb9f74237dd08d9742865d0a1facd97ea9e170bdc7a4b8570b2e832b8570b1e618b858cae15c6f75eaae365ccf1972e363efd571b325c6b8571b36846fba11bee850cba1432e630c62d32784f89f11aae14eeb86cd2e3⟩,
  ⟨222,6,[ew566,ew811,ew859,ew881,ew900,ew921,ew937],localHints 5 0xb636827242984706609c117eafb9f63dd7b8f55e935b678ced9ab34664cb98f31a632c6171ae14fa9e53ba2c 0x318cdab5b18d069adbb6f5dd0cdc37093891da2112621c85a48a57b0a535cab290a8ddb7652b86e1be310fc401425⟩
]
def nodesBlock12 : Array Node := #[
  ⟨222,6,[ew811,ew859,ew872,ew881,ew900,ew921,ew937],localHints 5 0x2fbc9c8530a211c2283706609c077dcf75ee3d57a6f49a7b3c664cb990b1a630b8d70a854f09dd1aa07 0x1547aa789d5aa6aa799e55a5687b14eb3ab54d51cfd2162e29556295292dca54a4a6940ca628c6d80cb31b81314c8⟩,
  ⟨222,6,[ew811,ew859,ew878,ew881,ew900,ew921,ew937],localHints 5 0x5fa94f0a61442384104dfbbf57dcfb1eebdc7aaf49afb3e65cc798d319630b8d70a854fa9dd16203 0x2f7b4e5299ced69e789e07911f47d5a769ad6d3b4fc2160e29720295472a0a5d84a68bcc6630c63d0d53198c314c9⟩,
  ⟨222,5,[ew859,ew881,ew900,ew907,ew921,ew937],localHints 5 0x211c1980efd5f73ec7baf71eabd37a4d49a6b44678cc998b2e63cc698cb185c6b8540a63 0x1178207388d0b40e94a91a84a083b0eb9ab90e4006a1848e2305278848c086211847208a2⟩,
  ⟨222,5,[ew811,ew881,ew900,ew913,ew921,ew937],localHints 5 0x42383301dfabee7d8f75ee3d57a6f49b0343678cc998b2e63cc698cb185c6b8540a4a 0x1167a05170848b8a73a10884a0e220a98a350d430451048d2007280d0b40c4311864a8d43⟩,
  ⟨222,5,[ew390,ew811,ew859,ew900,ew921,ew937],localHints 5 0x42985108e03bee7d8f75ee3d57a6f49b035f6a4d3d9e332662cb98f31a632c6171ae1 0x355e69ce82118e6045c0019a0014400ca01324c10896100404a5a9635cca1604c00c0d0a02b⟩,
  ⟨222,6,[ew811,ew859,ew881,ew887,ew900,ew921,ew937],decodeHints 0x1974077a6cb9f63ec7dcc618c32e66308df74237dcd3d9735f630fba11bee846cb93632e4c6c6129b18494a0462a77502b85ee3d25c2b85974195c2b858f3185c2b851a8c45c2c6570ae37baf5571b2e678cb971ae3630fd571ae345830d71b325c6b8571b1a⟩,
  ⟨222,7,[ew811,ew859,ew881,ew900,ew921,ew937],localHints 6 0xa3b3624dc2985108e0cc1381701dfabee7d8f95f23dd7b8f55e9bd26bed3da6b3e678cc998b2e642c798d319630b8d70a7d4f09dd3b26c4c694d2523545881d018c6184304600bf 0xc58b18c6ba2ac6bb21c58a18c53a27c69b27c69a28c53b1319379d15f61819f7991136183b1a28c4dbae38da28c71bae39061814cbef38c6180cbbef38f4d318ac3038a4d3089c30c51b11c65a23c65b20c51a11051b51205618145b6d2116111914d1217a561974d3211a511c7c94391411c52a12c66b24c66a22c52b121526181dcb5b15c6181d2b52012a521c64d3186a691d24d2208cda3924122084511d21d238e395⟩,
  ⟨222,7,[ew497,ew811,ew859,ew900,ew921,ew937],localHints 6 0x4d89370be0dc1982702e03c037f6fd5f73ec7ccf95eebd57a6d81afb4f69ad0d9f33c664cc597319630c3571ae158e9f53c2764d898d29a4a46a8b103a03 0xb119d1b26865b269dbb11851b0f860b229e0b22861b0f9cf04f61701945105961200f451b109d0b24863b249dfb10850010a100da45101aa160d04510693ce0d088e0503cf0e98a2b0d84db1e9ddb1e85cb0d9cd08d451095a1409545108da0d08d88d0823cf0818a208d3cd0c308b08d08d0c3410b2c861b089e7b08861b2c9e7086451087a2808745108aa280848a20893cf0858a20843cf0ab08cb0a40c0ea0d3b0a34d⟩,
  ⟨222,7,[ew636,ew811,ew859,ew900,ew921,ew937],localHints 6 0x14764dc2f83304e05c077eefd5f73ed7d8f91ee3d37a4d7da934f69ad119933165cc9990b1e632c6171ae158e9f53c2764d898d29a4a46a8b103a03 0xa93993aa5864aa599ca93853a8e85faa299faa2861a8e98e04e61705a4d305a61404e4d3a8c98ca9e85da9e99ba8c84c0cc9cc0c34d30c09e70cc4cc0cc38c0d18900d138e0cc88ca95860aa39a0aa3861a959950234d20959d20154d30a39e705589509938e05989609538e0c308b0c330c0d50d5aaa9a6a88861a889a6aaa8610c69e70ca4d30c79e70c64d30c438e0c58a20c538e0c98a20e80cfa8a30c0e90cda8a54d⟩,
  ⟨222,6,[ew811,ew859,ew877,ew900,ew921,ew937],localHints 6 0x5aab114767549c92f0a611c1982702e03c027f4fd5f73e57baf55e9b5f69ed119932e64cc858d318618b8d70a854fe9f93ea7c4f09dd3b26c4948b103a03 0x5235227618a365475441d4208df81d7508d04174185146175d051429d7459652dd76c9652575c45141175c95141d042999e2104079a64a34ac75db238d27524a44815140249125140d041299249040398f0eb35230d39d39c8db71d68e8ce3944d591355450e90e3a83a84109c258e40e56a54e20e3863951d555248e08e392395091⟩,
  ⟨222,7,[ew788,ew811,ew859,ew900,ew921,ew937],localHints 6 0x43f85306609c0b80f009fd3f57dcf95f23dd7b8f55e9bd26c0d7da934f688d0d9932e64cc858cb1861ab8d70ac74fa9e13b26c4c694d2523545881d018ca 0xb14a54b288e7b28a5db148d4b108d0b26a65b268e3b10a5019061015a51419a618150514b0da4db218dfb21a5cb0d8cd04da8d09b51405ba9608d50d14d40f191acf19141014dacdb0e8ceb22a60b228deb0ea4e0ce5130d5a930d55140cea8e28e28e28a4101860d70d534c0ce44c0ce34d0d5451b2c8e3b09a69b098e3b2ca6914761814851414861814751428a2a428b41014449214534d14049214534d28a29928b38e⟩,
  ⟨222,7,[ew811,ew859,ew900,ew909,ew921,ew937],localHints 6 0x94d06e0cc1381701dfbbf57dcfb5f63e47b8f4de93606a4d3da734d688d0d98b2e63cc658c30c5c6b853ea784ec9b131a5346a8b103a03 0x9d09109e37e29e391a9d07d09e77df9c79249c77df9e79241054101069651064101059659e77dd9e091d9e07df9e792412059410041010459112041020820d22024d9ca90a9dc7db9dc9199ca7ca04a94a05841005895204a40a12606610a10a10a10a1260e610a04a10e80f10e10c10a80a9d77de9e191e9e17df9d79240214100979550174100a196520820b21724b20882021721710409305728a08138e04128a09738e⟩,
  ⟨222,6,[ew811,ew859,ew900,ew905,ew921],localHints 6 0x4e385306609c11807009fdbf77dcfb5f63e67aad81afb5269ed35a2343664cc597326632c6186ae35c2b1d4127b4f09d529a2c44a84903a05 0xdf9a41a54510259a519f45114e5d61594511595d214e45124e7dd26295da227dfa0e94e0cb98b09a45105a9940cb44b18b94b0a37e106395c18b7cb14b38d14f9cd14f38e14b9cb10c45011399011345110c98ca0c7cca2095e2207db20c94c1cc1cc1d838e1d81d51cc38c1132ca10c3ca10c2cb1133cf⟩,
  ⟨222,7,[ew354,ew811,ew859,ew900,ew921,ew937],localHints 6 0x4e394d0fe14c1982702e03c027f4fddfabee7daf91ee3d37a4d81afb5269ed39a1b2e63ec658c30d5c6b853ea784ec9b131a5346a8b1038cd 0xa108d0a22721a228d8a10710a0d70da208dfa2071ca0d8cd10d4cd1154101154d310d410a0a8caa1a719a1a8d7a0a70a04a90a05641005691104a40a10a34c10e94c10e34d10a94aa1471ba1e8dba1e71ca148e309e41009491209441009e92420820f21421420834d09428a08238e08128a09438e22820020871c20720720871c2054102084d32064102084d322721d20934d20328a20838e20128a20838e22620b20950b⟩,
  ⟨222,6,[ew811,ew859,ew869,ew900,ew921,ew937],localHints 6 0x5f5ba96cec44ea9b106609c0b80f00dfdbf57dcfb1f33e57baf55e9b606bed3da6b43664cc597326640c658c2e35c2a153fa7e4fa9f13c2774ec9b125207 0x4654647e39256517d135f7a095e81f7cd94d3565574515d648d4512259437df26596a7df1e69824510a6987451a4d36882018d36b8203a53a27e18a574e7ce3a639845162650e45104d34e80e38d3418201452ce28b31f31c95b71f68c94c3114139904d144c98c32030534d16080c34c4ec4cc9cc3063131134c03cc38c30431338e⟩,
  ⟨222,5,[ew672,ew811,ew859,ew914,ew921],localHints 5 0x59bb230a211c1982700e013ec7d0f99f2bdc7acd81afb44686cd59932e64cc658c30d5c6b8563a7c 0x298a5d08be2f44205813908761624085715a90b5e42a08683a7074a103c0c749c6f38d283b8d2208cc118849318ba2b5086e945420b92d694ae5e5a500621444298a010b9b61463⟩
]
def nodesBlock13 : Array Node := #[
  ⟨222,6,[ew672,ew811,ew859,ew915,ew921,ew937],localHints 6 0x2f8d9db374c28f49c8530a211c1982702e03c03804fedfd3f57dcfb1f33e57baf59eabd36c0d7da934f69ad0d9ab32662cb993319630c3171ae14f89e1298d0 0x2a32a26e18a350a6cab5b69cb1a71b6ec0407103ea28aa902dc28a1a31a06de8236466c61a419328a4e438628a06910670415b1588d761b5458c514a24c90930a28590531c30508515c14c08c30618520514614c2081e51df6dd7e55876c71e61d228a4a634728a0689c77070c82071871c81c3186ae8447145⟩,
  ⟨222,5,[ew731,ew811,ew859,ew900,ew921,ew937],localHints 5 0x8530a211c19827045fabee7d8f75ee3d57a4d11a1b3c676cd19932e63ec798cb18618b8d70ac7 0xb5af49ce97ae3550c5e10ada10986114a021314211dc200025cd3344235821375284a148922⟩,
  ⟨222,6,[ew566,ew672,ew811,ew859,ew900,ew921,ew937],decodeHints 0x208c11826fb9f63ec7dd04dfac1940efd570bdc7a4b859dc195c2b858f30c5c2b8deebd55c6b8d9e3345c6c7dfaae358eb1d70b19846fba11bee4c706536419630c618cae1632b85a92e3846fba11bee65ccb9253f54a6fd5b02e1664b8d992e34f09f469281⟩,
  ⟨222,7,[ew672,ew811,ew859,ew900,ew921,ew937],localHints 6 0x14c65343f85108e0cc1381701dfabee7d8f95f23dd7b8f55e9bd26c0d49a7b4d686cc998b2e64cc7d8f319630c3171ae158e9f53c2764d898d29a4a46a8b103a031a6344678bf 0xc98b18caba2acabb21c98a18cb2a27ca9b27ca9a28cb2b2c26975c208618244759229618c90b10ca5a23ca5b20c90a100d0b5015f61811fb5b150610210210254a55254092210a50c91a11ca6b24ca6a22c91b1111161719ab5711a618191b5134d35634da6935135115a40f19150f01141019a514372bae34da2834cbae34da2834abef34d61834bbef34d61837035334ea5334751434d41034151434d41037135e34e451⟩,
  ⟨222,4,[ew875,ew880,ew900,ew921,ew937],decodeHints 0x82304609bee7d8fb1f741384d09a143f55c2f71e92e15c2cba0cae15c2c5d862e15c6f75eaae35c6cbd9a2e35c6c61faae358eb1d70bf7⟩,
  ⟨222,5,[ew811,ew871,ew880,ew900,ew921,ew937],decodeHints 0x104608c137dcfb1f63ee82709a134287eab85ee3d25c2b85974195c2b85fab0c448fbad5beea830653ec19630c618cae15c6f75eaae35c6cbd9a2e35c6fd1faae358eb1d70bf75c68b06aae3⟩,
  ⟨222,4,[ew682,ew880,ew900,ew921,ew937],decodeHints 0x82304609bee7d0fa1f7318630d6d9ab1858ef65e72c758ec99922c758ec6d8c2c75c6f55eeae35c6cd197ae35c6fd18c2e3632b1d71ac7⟩,
  ⟨222,5,[ew811,ew880,ew900,ew916,ew921,ew937],decodeHints 0x104608c137dcfbad5bee44b066764194fac61fd3ee630c61adb35630fd58c3197f6f998cb196b8d0d8cae15c2c618cb0c5c6f75eaae35c6cbd9a2e31aeb8d71c9a5c6c61fbae3640b8d71b19⟩,
  ⟨222,5,[ew389,ew811,ew880,ew900,ew921,ew937],localHints 5 0x85109a0cc13822fedfbbf57e8fb9f63e67baf55ae343668cbd90319630c3571ae1 0x4e74735aea5ad78124c21128208900ad41098e10be0128424a3a8eadeb718c000c431⟩,
  ⟨222,5,[ew417,ew811,ew880,ew900,ew921,ew937],localHints 5 0x10a20cc13822fe9fbbf57dcf75ee3d57a4d6d9ab3465ecb98cb1861ab8d70ac7 0x4e747924f21149205ab084d508c811398211d0211222000317d1f4b56d5810a188a22⟩,
  ⟨222,6,[ew811,ew880,ew900,ew921,ew937],localHints 6 0x16ae4d42883304e08bf77eafb9f63e57c8f75ee3d57a4d81afb5b686cd99ab3465ecb98cb1861ab8d70ac74fa9e531a2c1b43646c0d6 0x9a68a19a37a19a38a29a679e98c79d99f89d99f79e98c88c14c90c9558d495591114c8cc98988999b79999b8979897891c98c91d690e1d68d31c99090c930b08d7cb04d30c0097c998a78a99c89a99c79898a88a14a14a9528cf19219018a8ca10a7ca12030c1207df10a30a12024894a34810a24912034d⟩,
  ⟨222,5,[ew811,ew836,ew880,ew900,ew921,ew937],decodeHints 0x82304609bee7d8fb1f741384d09a143f55c2f71e92e15c2cba0cae15c2fd5862e1448fbad5beea830653ec19630c618cae15c6f75eaae35c6cbd9a2e35c6d45faae358eb1d70bf75c68b06aae3⟩,
  ⟨222,5,[ew811,ew880,ew900,ew915,ew921,ew937],decodeHints 0x208c11826fb9f75ab7dc8960ccec8329f58c3fa7dcc618c35b66ac61fab18632fedf331965ccb9a1b195c2b858ca81630c658c30c5c6f75eaae35c6cf19a2e31aeb8d71b365c6c61fbae3640b8d71b19⟩,
  ⟨222,5,[ew373,ew811,ew880,ew900,ew921,ew937],localHints 5 0x42884d06609c117f6fddfabf47dcfb1f33dd7aad0d9e336668cb990319630c3571ae1 0xa52af739f5bdf1124da431944108910b1610a4e10c22128424abeafb62d818c000c828⟩,
  ⟨222,5,[ew544,ew811,ew880,ew900,ew921,ew937],localHints 5 0x85106609c117f4fddfabee7baf71eabd26b6cd59a32f65cc658c30d5c6b8563a80 0x294ac0b3814ab5144e60847b08842886f68c6848c6590c2114a15856f6bda25008c290e43⟩,
  ⟨222,6,[ew811,ew859,ew880,ew900,ew921,ew937],localHints 6 0x173ad5d86a3b0a20cc13822fddfabee7d8f95eebd56bed6d9f33c66ccd59a33265cc6171ae150a9fd3f27d4f89e53ba764c694d2522c1be3786e8dc 0xa648e58239649298204a07e191f8608129124a649b95a6e65929523649088203a49298203254cc99332594c9a61524868612d2485861a64929820a6492982032594c9a632594c9a60d248286105248086130c40c3d046045e91d7a071191144745995864a5519514614624928a18514918a7511a91449462a22884891111444462117⟩
]
def nodesBlock14 : Array Node := #[
  ⟨222,6,[ew646,ew811,ew900,ew921,ew937],localHints 6 0x173e9951c83304e05c077eafb9f63e57c8f75ee3d57a6f49b035f6a4d3da6b44686cc998b2e64cc658c30d5c6b8563a794ee98d1aa2c 0x98c88c9a17a09a189798c78c98979d99f89d99f79e98988908949191430c91448d08930c98778799c89a99c79898788708730b90e8cb10e30c1078c70077c70132490137d000724798688699b79999b8969867860868c695530c9158cf08630604624804a7c804a2490467c604a1c50463850c61c694a38a⟩,
  ⟨222,6,[ew811,ew859,ew908,ew921,ew937],localHints 6 0x16da52c19827045fabee7d8f95f23dd7b8f55e93606bed71a2343668cc59832e632c6186ae35c2b1d402794f098d29a2c 0x88e7de8a071e8a07df88e70e88a71b89d7db89d71c88a7ca14a38c15380c85338e08a80a8877c78997178997d588770708780785439285481008738704728904b74904b28a04774788870889a7d889a7168887c808838885180d11138f1088080c87480d128a0d17510c82880111c60082c60081c70112cb⟩,
  ⟨222,6,[ew680,ew811,ew859,ew921,ew937],localHints 6 0x2e9d309d70a20cc1381701dfbbf57dcfb1f2be47baf71eabd37a4d81afb44686cc998b2e64cc658c30d5c6b8563a814f298d2522c 0x94c80c95f6de95f81494c6cc9468069586d69588139466c608684691230c91284f0863069476c79598179596d594780708730b90e84b0ce30c0c784700e18500728500718600e28a9496da95c81a95c6db94980908988991130c11188d10930c05c28804918804928905c1860497498dc1c705c7509091c7⟩,
  ⟨222,5,[ew700,ew811,ew859,ew900,ew915,ew921],localHints 5 0x1045fdbfa7eafb9f33dd7aaf4da934f686cc997326640c658c30c5c6b853aa24 0x312c4952c4cca64ad22114c44212350c6a195a338c66b25c904a41a1645a9a2680de3⟩,
  ⟨222,5,[ew373,ew700,ew811,ew859,ew900,ew921],localHints 5 0x419827045fdbf57dcfb1f33dd7aaf4da834d688d0d9933165cc9990319630c3571ae1 0x30e8390ea38894318e10b56128424b1dc794a77a9224805e1c1f0718c000a429bcef3⟩,
  ⟨222,6,[ew700,ew811,ew859,ew900,ew921],localHints 6 0xaad17e0cc13822fd5f73ec7caf91eebdc7aaf4de93606bed49a7b4d688d0d9933165cc998cb1861ab8d70ac750a9ed3ca754c68b112a24432834728e4 0x1d0658adb4d3adb6541d04d31cda4dadc4d3adca561cd4cd0cd40f05198f0114100cd98d1ce4d2ad5a522554d324ea4e18e98e19a41019a99718e40e19534c18e44c18e34d195451aa5a67aa84d32e8a5e2e54d31689a42254240a59a52284100a58a022834d12889d22534daa88e1aa538e2a58df2a838e⟩,
  ⟨222,5,[ew811,ew859,ew874,ew900,ew921,ew937],localHints 5 0x42884d0660bc13822fddfabf47dcfb1eebdc7aaf499a33265cc658c30c5c6b8563a804fa9f13b275 0xbdf1394a78def9504c335ac9a4a495341c63674635506328663c5e73e9a73d2a73b047294d6⟩,
  ⟨222,5,[ew803,ew859,ew875,ew900,ew921,ew937],decodeHints 0x82304609bee7d8fb1f741384d09a143f55c6f75eaae35c70659a2e35c6c61faae35c2f71e92e15c2d760cae15c2c5d862e158eb1d70bf7432fbad1bee65ccba75bf54f0fd5992e346ab846aae1⟩,
  ⟨222,6,[ew803,ew811,ew836,ew859,ew900,ew921,ew937],decodeHints 0x208c11826fb9f63ec7dd04e13426850fd570bdc7a4b8570c17832b8570bf5618891f745f7dc98e0ca6c832c618c3195c2b8deebd55c6b8e0cb345c6fd1faae358eb1d70bf75c68b0742e3432fba253ee65ccb9253f54a6fd51aae11b8b853e2791cea05992e3⟩,
  ⟨222,5,[ew683,ew811,ew859,ew900,ew921,ew937],localHints 5 0x53283301dfdbfa7eefd5f73e67baf55e9b4f69ad0d9db35664cb993320632c61862e35c2a053b275 0x56a2a362a67a98a3e6876a9ca31cc524e444a54421ae441087a86a0daa0a358c218cfc22c8b⟩,
  ⟨222,5,[ew682,ew803,ew859,ew900,ew921,ew937],localHints 5 0x26cc1982704602bf47dcfa1eebd97aaf39ae35b67ccd59a33264cc918db19630b8d638d7 0xb5af394a631b1430c1c10b4c10946144eb339d03c8d010044f88849c08541888110562⟩,
  ⟨222,6,[ew803,ew811,ew859,ew900,ew915,ew921,ew937],decodeHints 0x208c11826fb9f745f7dc8960ca6c83298d8c3fa7dcc618c35b66ac61fab18632fedf3319632d71a1b195c2b858c319618b8deebd55c6b8e0cb341d6b8d71a2c5c6c61fbae3640b8d71b191c8fba583ee65ccb8752804f89e5253184a6c611ab191bac65992e3⟩,
  ⟨222,5,[ew811,ew814,ew859,ew900,ew921,ew937],localHints 5 0x85109a0cc13822fedfbbf57dcfb1f33dd7aad89ae343678cd19932e640c658c30d5c6b8540a7d 0xbdf1394a78d6b7435a2633586210d4c4f134233b0d0a5108061c1e31ad431ba8338c6648c75⟩,
  ⟨222,6,[ew373,ew803,ew811,ew859,ew900,ew921,ew937],decodeHints 0x208c11826fb9f63ec7dd04e13426850fd58cbfb7ccc658cb5c686c6586b197eab8deebd55c6b8e0cb345c6fd1faae3640b8d71b191cafba753ee65ccb9253f54a6fd51ab191bcc65992e3826fba09bee8330a20cc28630c6170ae15c6fdd71bf74f294c76a80⟩,
  ⟨222,6,[ew544,ew803,ew811,ew859,ew900,ew921,ew937],decodeHints 0x208c11826fb98c3fa7dcc618c35b66ac6170bdc7a4b8570c17832b8586b185c2b8deebd55c6b8e0cb345c6c61fbae358eb1d70bf7432fba9fbee65ccb9253184a6c611aae11beb85992e37dd04df7413851066144197eac618cae17eeb8dfbae34f292903a81⟩,
  ⟨222,7,[ew803,ew811,ew859,ew900,ew921,ew937],localHints 6 0xaaf3ea2fc2883304e08bf77eafb9f63e57c8f75ee3d57a4d81afb5c6b6d0d9ab34664cb98cb1861ab8d70ac74fa9e53c2764d898d29a4a46a8b0778ee1d83a4730e31c4384700db 0xc71badc6faadc6fbaec71aaac58aa9c6bba9c6baaac58b98398c183e1bdf3e1c1d398bd8c55b95c67aa5c67ba3c55a95395bd53e2c203e2bde395c15255617219ad71d9618195ad5c56a96c68ba6c68aa4c56b963963963cfbef49249c296ad62ac6182acaeb2966162ac5542966542965552ac659c71385490aaac50c504b1aaa3b339a493bda38c38449161838d38348e61838b38249355538138048e5553f23db493596⟩
]
def nodesBlock15 : Array Node := #[
  ⟨222,4,[ew575,ew875,ew900,ew921,ew937],decodeHints 0x81d039e9b2e7d8fb1f741369acb998b2e58ef65e72c758ecdd972c758ec3583ac75c2f49ee2e15c305d972e15c2c318bae1664b1d70ac7⟩,
  ⟨222,5,[ew859,ew875,ew900,ew921,ew927,ew937],decodeHints 0x1f75a37dc869974077a6cba0cb2e7d8fb1f7413a80fd5faa7869acb998b2e7dd021f73325c6b8d9928165ccc997334630c61a23325c2f71e92e11e2b8570b1a5c2cba0dae15c2c79862e1632b8570b32⟩,
  ⟨222,5,[ew602,ew811,ew859,ew900,ew921,ew937],localHints 5 0x106e0cc0880efd5f73ec7b8f4de935f69ad119a332662cb98fb19630c3571ae15029f13b275 0x55e4aa52a77a96a24e2422b44318e4ae2ac5314d49dc722088a86a056543b1e072208829582⟩,
  ⟨222,5,[ew603,ew811,ew859,ew900,ew921,ew927],localHints 5 0x1066044077dcfb1ee3d37a4d81afb4d688cd19933165cc658c30d5c6b853aa19 0x58e56b4ac3a0e6108c23b8442144319d2a495651184604e61a1e0794a65889e2ace69⟩,
  ⟨222,5,[ew575,ew811,ew836,ew900,ew921,ew937],localHints 5 0x9c905e09c0e7f6fd5f73ec7ccf71ecbd37a4f39a834d66ecc998b2e642c6586b0c60eb85638f1 0xc6208a52b96212835e6632368294317042b4042d184260044f9085a40844b08e250441⟩,
  ⟨222,6,[ew811,ew836,ew859,ew900,ew921,ew927,ew937],decodeHints 0x1f744a7dc869974077a6cba0cb2e7d8fb1f74134a6fd5faa4a69acb998b2e5c2f71e92e11eab8570a355c2cba0dae15c2fd5860f47dd2fdf70f35009e53e26365c9b197318630c6570bee810fb9992e35c6cb999334664d41a23325c2cf570b326648b079332⟩,
  ⟨222,5,[ew811,ew859,ew900,ew912,ew921,ew937],localHints 5 0x40880efedfd3ee7ccf4db035f6a4d3d9f334664cb993321632c6186b0c5c6b853b275 0x55e4aa0680729ca35686329ca342063da673aa2a10907294c4a628b4a54c18dab599e641d07⟩,
  ⟨222,4,[ew300,ew811,ew859,ew900,ew921],localHints 5 0x21041c823039f73ed7d8fa1eebdc7b2d7d97319630c3571ae1 0x84225739e0108602bca95298339c042bcaf30d6b01008085a9⟩,
  ⟨222,5,[ew811,ew859,ew900,ew914,ew921,ew927],localHints 5 0x419826fb9f63e67b8d81afb4d688cd19933165cc658c30d5c6b853a8f8 0x50e0948323cce56b4ac3a0f18c8a6108c23b8427c0442144319d2a94e494956511846⟩,
  ⟨222,4,[ew211,ew811,ew859,ew900,ew921],localHints 5 0x41c823039f73ec7d0f75ee3d969ed0d97326632c6171ae1 0x840e5738c54b049210a15ad8142123395e51304c000690b42a⟩,
  ⟨222,5,[ew811,ew859,ew900,ew915,ew921,ew926],localHints 5 0x82701dfabee7baf4da934f686cc997326640c658c30c5c6b853a8fa 0x264e4c0100b12c496702952c4c4a684cc64ad22114c41be034212350c6a195a338c66⟩,
  ⟨222,6,[ew811,ew859,ew900,ew915,ew921,ew927,ew937],localHints 5 0x12fe5841981101dfdbfa7eafb9f33d36c0d7da934f67ccd19932e642c658c30c5c6b8540a7c4f23ec7c8f7 0x2ddb099aa338cb7ac120ca08320c4e2c94ca494b20cba559aa94b5a94c9b0c64a916dd9a73b1ae6bded6a6295a96a⟩,
  ⟨222,5,[ew811,ew859,ew900,ew904,ew921,ew937],localHints 5 0x20cc1380efedfabee7d8f99eebd57a6d81afb4d688cf19933165cc858cb1861ab8d70ac7 0x3dde7a62983e4f99ce8461d07236a42da4529dc72982118c95146023a8e2125221116200045⟩,
  ⟨222,5,[ew373,ew811,ew859,ew900,ew921,ew926],localHints 5 0x117209c077eafb9f63dd7a6d41a6b44686cc998b2e64cc818cb1861ab8d70a6c 0x228f44632ab509416552950b40cb31424239d021398230845acab2b2008210211284a⟩,
  ⟨222,6,[ew373,ew811,ew859,ew900,ew921,ew927,ew937],decodeHints 0x1f74ea7dc3f9974077a6cba0cb2e7d8fb1f74134a6fd5faa4a69acb998b2e632fedf3319632c8590b19632cb9b032e61ac65fabee810fb9992e35c6cb999334664d41a2332642c6590b19826fba09bee1faa053ca534c6cb93632e630c6170ae167ccc99f332⟩,
  ⟨222,5,[ew544,ew575,ew811,ew900,ew921,ew937],localHints 5 0x20bc0e7f6fe1fabee7ccf71ecbd37a4f39ae3536a4d3d9bb3265cc818f31961ab8563a81 0x31881c76a0c6c50c3170429384235844f908593884328d0110493b908769ea3204c120802⟩
]
def nodesBlock16 : Array Node := #[
  ⟨222,6,[ew544,ew811,ew859,ew900,ew921,ew927,ew937],localHints 5 0x14fe0dc1982702203bfa7eafb9ee3d37a4d7da934f67acd19932e632c6186ae35c2a013ca4a46a86903900 0x2deb0999a338c562ca54a4a5320c3d66701ce33b3a74a8f6d59a8431ae6aa2a3bcedb6edb098a48320cba9678b62d⟩,
  ⟨222,5,[ew566,ew811,ew859,ew900,ew926],localHints 5 0x1686c9c298470460740d81701dfabee7d8f91eebd36a4d3da6b44686cc998b2e64cc658c30d5c6b8563a79 0xb49d753ad285d145acca9996b42a084521aa4314a2a88741e351c5283d0c751bca57d58328d4208cc11884a3191b45f56bee08d211c438ad771282a3dd5a042028e819d0a47463⟩,
  ⟨222,6,[ew566,ew811,ew859,ew900,ew927,ew937],localHints 6 0xbe5686cfd3ea6529e14c2884706609c1181b02e044077eafb9f63e47b8f4de93606bed6da934f69ad119ab34664cc597319630c3571ae14fa9e536102 0xada822a6089a6a90401da65b8596da6878471e81d38924c13478871211186976215446842222040c41221080c81071886c62071c46c431a31f85d7da68c84c06714c88531b3111c745b38c1c72c410c20c30410b20826325e69c7a35896890669098892652501cf4252891c9aa650910408b2c930924b26630c⟩,
  ⟨222,6,[ew575,ew811,ew859,ew900,ew921,ew937],localHints 6 0xbed73ade4e49b106609c0b80f00dfdbf57dcfb1f33e57baf55e9b5f6a4d3da6b44678cc998b2e632c6186ae35c2b1d42a7f4fc9f53e2794ee9d93625349480c800f5 0x5295288e7a297548d44a38a4a629238d2a5249a65c51471a5525144e94e68e59a98538d34ea4ec51416aa935140524539114d2480924423420a5f823790a50414516a97594510a9042441b4926e46104905823904ce4074164d3be38cca691a38cba6929452eaaab5450aaaa0e49094921249034922083cd4cf1d658a4102965ab410⟩,
  ⟨222,4,[ew398,ew811,ew859,ew921,ew926],localHints 5 0x21141c826fb1f43d26b6d4d9932e64cc958db1862ec3571ae1 0x8422813982128c26b5c139d0128862239ee22168008820a424⟩,
  ⟨222,5,[ew811,ew859,ew900,ew921,ew926,ew932],localHints 5 0x41b82704606c0b7eafb9f23dd7a4d35a2332662cb9933185c6b850d105 0x39c6840c694cc0210249bc8a31cc214dab69a8623c8d40c681b223294c31912340c68⟩,
  ⟨222,5,[ew198,ew811,ew859,ew900,ew921,ew926],localHints 5 0x41b82701dfabee7dafb1f23dc7a6d35a2332662cb9933185c6b854226c 0x1a4b339d0228c7331b069a862448d1be03294c31912340c689c02601891244421a068⟩,
  ⟨222,5,[ew811,ew859,ew900,ew921,ew926,ew935],localHints 5 0x211c20826fd5f73ed7c8d49a7b4365cc998cb185c6b8563a75 0x3da74a4e7844e4235c049d27114a21356211d02114a21a9431b1a3318e31a94308445⟩,
  ⟨222,6,[ew811,ew859,ew900,ew921,ew926],localHints 6 0x97f1ce09c0d81701dfabee7d8f91eebdc7a6f49b035f6a4d3da6b44686cc998b2e64cc658c30d5c6b8563a844f49e53aa6c43480c8410720c4087f0fb 0x314a54327926ae7a5fad49142519231e5a63165924251a5121169921c51421c69521151424ea4e1229200e2a5e24e90e20e08e21d51421d21720e50e1ce4500529500124511ce94e2cf90f2e8a61ae8924acfa4f20f51321621329651428f28f1cf94fa9b45119b958a8f44f19638da8f48d18f38ea96492⟩,
  ⟨222,7,[ew811,ew859,ew900,ew921,ew927,ew937],localHints 6 0x5579f52fe0cc1381b02e044077eafb9f63e47b8f4de93606bed49a7b4d688cf99a332662cb98cb1861ab8d70a7d4f29e13b26c4a69291aa2c406424821032023fc7e0f6 0x3ee9a6b8db8d3cd9a6bae306b96b16baa9a8baab22b9699630cbed3d6416b949a5ba7b25ba79a6b94b143142d43df39f3df31f31429431475c31f59631f757314596b91b11ba49a3ba4b21b919913151553d14113d13113152553111113205963203203115910d15130959d30555140119d1b989a6babb29bab9a6b98b1830cc123d841230c5963183183cf3d91d89d821e5141de9db2185141d845121a5551da451218555⟩,
  ⟨222,6,[ew811,ew859,ew867,ew900,ew921,ew937],localHints 6 0x5fab9d6c68eca78530a211c19827045fabee7d8f95f23dd7b8f55e935f6b6d49a233b66acd19932e64cc858f31a632c6171ae150a9fd3f27d4f89e53ba764d894d2522c 0xba79a8926a279ee9243a48e59e396490e9ce3aa39ca1b72a5cea0e264904a692a492ea69228a30aaa1a8508a9404e382aeb1ce381aeb32732191f86774c90c32832ca980e8a0ca8c30e31295148e38c94c0ef3cc2cc3643629e08a478d9cd3404d5a1354358da0d36535a38e6a564d38d56d54d20d34535521554c30d00d34c315010⟩,
  ⟨222,5,[ew811,ew841,ew859,ew900,ew921,ew937],localHints 5 0x42985109a0dc19827046043f57dcfb1ee3d26c2d41a233d664cb99331e634c658c30c5c6b8540a7c 0xb5af394a77d6b741460213f02120829de770e14a2969c118599d66b4a5785b9ab1304718c0b⟩,
  ⟨222,5,[ew254,ew859,ew875,ew900,ew921,ew937],localHints 5 0x42985109a0dc1982f04e08c087eafb9f63dc7a4d119932e64cc798d319630c3171ae1 0x8c64e6b5d2b5aef741c939d3418d490316004e800184020009749d2421f87e02105405⟩,
  ⟨222,5,[ew254,ew603,ew811,ew859,ew900,ew921],localHints 5 0x20cc13823021fabee7d8f71e935c6b6d11a1b35664cb993319630c3571ae1 0xd681818900843014f538d43010049ce907be03701a09420731a2388c040102185214⟩,
  ⟨222,6,[ew254,ew811,ew836,ew859,ew900,ew921,ew937],decodeHints 0x208c11826fb9f63ec7dd04e13426850fd570bdc7a4b8570c17832b8570bf5618439f74fa7dc98e0ca6c832c618c3195c2fba043ee664c9999419664d41a23325c2cf570b326648b086b327dd04df741365ccb9fac297eb0a570c1b5c306d3e26c218a0171ae3⟩,
  ⟨222,5,[ew811,ew859,ew900,ew911,ew921,ew937],localHints 5 0x83304e044077eafb9f63dc7a6f49a934f686cf99933165cc998f319630b8d70ac7 0x3d1e7b4ad261ee78c64319d0798c730c1c109d61090810946195649318f74a84248da300024⟩
]
def nodesBlock17 : Array Node := #[
  ⟨222,5,[ew254,ew811,ew859,ew900,ew914,ew921],localHints 5 0x235419827045f73ec7ccf71ae35b688d0d9ab3265cc998cb1861ab8d70a53 0x4a538918924211205aa085cf08c64099148ce28411640942539e338cea40102509442⟩,
  ⟨222,6,[ew254,ew811,ew859,ew900,ew915,ew921,ew937],decodeHints 0x208c11826fb9f74fa7dc4460ca6c83298d8c3fa7dcc618c35b66ac61fab18632fedf3319632d71a1b195c2b858c319618fba043ee664c9999419664cf99f332664c61a9318642c6590b197dd04df741365ccb8882814f89b1253184a6c6190b19642c6571ae3⟩,
  ⟨222,5,[ew384,ew811,ew859,ew900,ew921,ew937],localHints 5 0x8530a21342383304e08bf57dcfb1eebdc7aaf49a2343676cd19932e64cc7d8cb1861ac3171ae1 0xad6d394a76ce754041c002d8018c400c5e139d41099a1004059e278be908a6c84014050a429⟩,
  ⟨222,6,[ew254,ew373,ew811,ew859,ew900,ew921,ew937],localHints 5 0x214c2884d06609c11810fedfabee7d8f99ae350688d0d9f33265cc9990b19630c3571ae15029b129913 0x318cd273a677be551692111720c8ad2f46299a641ec4a128cd334d735c39c846b1aca66995aebdaf5284a0a508803⟩,
  ⟨222,6,[ew254,ew544,ew811,ew859,ew900,ew921,ew937],localHints 5 0x4288370660bc13823021fd3f57dcf71e935b6a4cf59ab3265cc998cb1861ab8d70a804d894d25207 0x2f7c4d159a1106a0b2894b9d14e82ced36299a621e82b8ac9e278e6b9aa21257b1ec9e2785ac28120bb2ecc608c04⟩,
  ⟨222,7,[ew254,ew811,ew859,ew900,ew921,ew937],localHints 6 0x4fa97f17e1441982704606c087eafb9f63e47b8f49b035f6b8d6da9344686cf99ab3265cc998cb1861ab8d70a7d4f09d9362534948d5161152284488790b 0xb2c9e6b288a6b289e7b2c8a2b108a1b239e1b238a2b109d0250a5025ca1a25ca55250a10b0d9cdb2089fb209deb0d88d24da0d25da5b25da1724da4d10d40f0d18cf09141004d8cdb148a2b259e4b258a2b149d4249152254254249a281548d41594101598d815441015434d15645115634d154451b2c8a2b0a9e7b0a8a2b2c9e726b253b0ca132478e324b4102488e324941024634d24945124034d24c45126a24eb0c50e⟩,
  ⟨222,5,[ew687,ew859,ew875,ew900,ew921,ew937],localHints 5 0x214c1b83304e03bf77eafb9f63dd7b8f55e9bd269acc998b2e64cc618bb0c5c6b8563a80 0x1156a231959684a07070ce740c6698c4f60848c084520821152d2b4ae8ccf3300d43c0b02⟩,
  ⟨222,6,[ew687,ew811,ew836,ew859,ew900,ew921,ew937],decodeHints 0x1974077a6cb9f63ec7dd04da6b2e662cb970bdc7a4b8570b2e836b8570bf5618891f75577dc98d9726c65cc618c3195c2b8deebd55c6c99972e35c6fd1faae358eb1d70bf75c68b08bae3826fba09bee832cba14bf5852fd60dae1836b853e263406a05992e3⟩,
  ⟨222,5,[ew682,ew687,ew859,ew900,ew921,ew937],localHints 5 0x419811019fa3ee7d0f75ecbd579ef39b035068acf59e332662c998db19630b8d63a81 0xd679a73a0d6639831704266842518514bd30640d83405411424211926154622044112002⟩,
  ⟨222,6,[ew687,ew811,ew859,ew900,ew915,ew921,ew937],localHints 5 0xaaf06609c077f6fe9fbbf57dcf99eebd57a6d81afb4f664cb993320632c61862e35c2a013e26345889501919 0x1dc9baffb8a0e8395aba94e83b0a5eecb5ba4e39d4b4a2b4435c80210342b286210bedfb7f38262922a8aa4b92de8⟩,
  ⟨222,6,[ew373,ew687,ew811,ew859,ew900,ew921,ew937],localHints 5 0x10a60cc1380efedfbbf57e8fb9f63e67baf55e9b6069acc998b2e64cc818cb1861ab8d70a804d898d29a03 0x19b8b2b5b71ec6b13aa252c830e9c1a7232d8635f06518c9e5b96eb3d8f6209825c6e5b961306c420a5364d910404⟩,
  ⟨222,6,[ew544,ew687,ew811,ew859,ew900,ew921,ew937],localHints 5 0x83706609c077f4fddfabee7baf71eabd37a4d7da7b3265cc998cb1861ab8d70ac750298d25207 0x17882d17a210b6acb2794abd94e829a7132966322c6210b6cd334d2dc872365d9586a66996adabaa125b1ac610403⟩,
  ⟨222,7,[ew687,ew811,ew859,ew900,ew921,ew937],localHints 6 0x2abcbf8bf06609c0b80efddfabee7d8f95f23dd7b8f55e9bd26c0d7da7b4d664cc597326632c6186ae35c2b1d3ea784ec9b131a534948d51620323846c8d118 0xb55a55b68927b68a5db55915b52923b65a63b65924b52a5225265829a55529a656252555b4fa4fb6191fb61a5cb4f90f24f24f29b55529b11b24f54f0cf49109395105349200f94fb50910b62a60b6291eb50a5028a15428a5552502501109501664921269651504901263ce1504ce1103cf1664d3b6da69b4b924b4ba69b6d92426b26ab4d55524769a24949224869a24c4922466db24d3cf2446db2493cf2ac297b4d410⟩,
  ⟨222,5,[ew859,ew873,ew875,ew900,ew921,ew937],decodeHints 0x104608c137dcfb1f63ee82709a134287eab8deebd55c6b8e0cb345c6c61faae3432fbad1bee65ccba75bf54f0fd5992e35c2f71e92e15c305e0cae15c2c5d862e158eb1d70bf75c28d46aae1⟩,
  ⟨222,5,[ew859,ew875,ew900,ew921,ew931,ew937],decodeHints 0xfbad1bee434cba03bd365d065973ec7d8fba09d407eafd53c34d65ccc5973ee810fb9992e35c6cb999334664d41a23325c2f71e92e11e2b8570c975c2cba0dae15c2c5d862e167ab8570b32⟩,
  ⟨222,5,[ew275,ew859,ew875,ew900,ew921,ew937],localHints 5 0x8530a21341b83305e09c11810fd5f73ec7b8f49a834467acc99732662ec3171ae1 0x42116b18d8d6b6735ed310d33250602d4004a6000c40380066c5b1295d775c2105014⟩
]
def nodesBlock18 : Array Node := #[
  ⟨222,5,[ew469,ew859,ew875,ew900,ew921,ew937],localHints 5 0x42983706609c077eefd5f73ec7baf71eabd37a4d359933165cc998c317618b8d70ac7 0x1e8c3c211aa8e8389ed118e2116420b96109ee10906100033ac6b1b1f12c4922b86e1⟩,
  ⟨222,6,[ew859,ew875,ew900,ew921,ew937],localHints 6 0x5a392f0a60dc1982702e03bf57dcfb1f2be47baf71eabd37a4d49a7b4d688cc998b2e64cc698c317618b8d70ac74f89e1252352424808f91e 0xa108d0a227e1a228d8a107d0a287dea208dea207dfa288e39e05541664109e6551160410a0a7caa1d8dba1d7d9a0a8ca0ca40f09290f05241000a90a18a80a19698d19681318a98aa098c9a1c7daa1c8d7a097c91099091254101259241094091491499ce80c1ce1cb1c98091252889c9488109289125492⟩,
  ⟨222,6,[ew811,ew859,ew875,ew900,ew921,ew937],localHints 6 0x5f9b476266c42983706609c0b80efd5f73ec7c8f71e9bd269ed3598b2e642c798d319630c3171ae150a9f13da7a4f29e13ba764d898d2523522e434790e8 0x625624863925758858ae18229608a186b96589b6a8618a1b66261832184896536186b9651986079a62d86069a62a24caa132a288aa2842541f85e7e57108504264276189e69906104054178965ce4908909e9510b10409427aa7ae186b965ae186b9650d86029a60586009a62a288aa282a288aa2838e44e3d11104049e71104049d5⟩,
  ⟨222,6,[ew517,ew859,ew900,ew921,ew937],localHints 6 0x17368f4d683304e05c077eafb9f63e57c8f75ee3d57a6f49b035f6a4d3da6b44686cc998b2e64cc658c30d5c6b8563a7c4ee9291aa2c 0x98c88c9a17a09a189798c78c98979d99f89d99f79e98988990949109430c91448d08930c98688699b79999b8969867860468c605530c0558cf04630608624890a7c810a2491067c698778799c89a99c79898788700730b00e8cb00e30c0078c70877c79532499137d008724704e1850472850c718694e28a⟩,
  ⟨222,6,[ew811,ew859,ew900,ew928,ew937],localHints 6 0x5bb95d06609c0b80efd5f73ec7caf91eebdc7aaf4de935269ed35a234366acc998b2e64cc95862e35c2b1d4027d4f89b125235 0x90c84c92075f92085690c74c90f75c91e85c91e75d90f84f15e4d214f30c08f4cd09e30c90784791a75891a85590774710788711030c1108901073070473c78d078a0d03c90c778790874891b85991b75790884808830b08e88b08e30c0888880487888d43cf8d47910483c800e1c60084060081c700e410⟩,
  ⟨222,6,[ew600,ew811,ew859,ew900,ew937],localHints 6 0x175aa0d3e85306e0cc1381701dfabee7d8f95f23dd7b8f55e9bd26a4d3da6b44686cc998b2e64cc658c30d5c6b8563a814f898d25235 0x98971b99d81b99d71c98980998680699971799981498670604624890a7480ca2490c674698770799a81899a71698780704774791324991375004724700e18500728500718600e28a98c80c99f71e99f81598c70c08c8cc0922511128cd10c24c08c88c9611860a188f08c1860a138b08c1cb08c38c0a11c7⟩,
  ⟨222,6,[ew603,ew811,ew859,ew900,ew921],localHints 6 0xac112a0cc1381701dfabee7d8f95f23dd7b8f55e9bd26c0d7da934f69ad11a1b32662cb993319630c3571ae158ea0d3fa7c4ea9291aa24432830870f4 0xacf61719a492ada61318f49214ca4c15b49215ba5514c48c18c3cead094e2103cf20c94c10d491054a5101449210da4d18d94dad93cfad995618d3cd15430b14d40b14d30c1544101249e61e84920a89dd1e4492aa8963aa43e32a49642a83cfaa485faa830c26885c26430c0a88a01e434d0e489e1e834d⟩,
  ⟨222,7,[ew811,ew836,ew859,ew900,ew921,ew937],localHints 6 0x29fcea8950a60dc1982702e03bf57dcfb1f2be47baf71eabd37a4d49a834f69ad119933165cc998cb18618b8d70ac74fa9f13c2764d898d29a4a46a8b09392624a4909192223043c7b0e9 0xcdbbdbceeaedceebe4cdbadbcf3aeacecbeacecaebcf3bef36c81f3326db37281c32c6dbcd5bd5ce8ae6ce8be3cd5ad52d5c152f16db2f1c302d56d531531534db2c492497cf3309490aebcd0cd04b3aeb30e3084936db30f30748e6db335318493b18374359493555cd6ad6ce9be7ce9ae5cd6bd60d66da09dc1a05d6db016c16316b16362ca1362b1e316c962dd5542d6c542d65552ddc5d49645630c28630c144496316⟩,
  ⟨222,6,[ew682,ew811,ew859,ew900,ew921,ew937],localHints 6 0x17e6fadb8a3b3660cc1381b02e044077eafb9f63e47b8f4de93606bed3da6b43664cc59732663cc658c2e35c2b1d42a7c4f69e93ca784ee9d9362634a681c8c8eb 0x5685668a49a8795895462863a218e2891a1145a65b5556da5915553e83e089f82874f88f3e93dc55572960f54f3d13d28d349144f8cf5e28a7a259e2897a17055517a545d5540a695e35ea4510e38d74515cf38248e1cf3d7492b68a0b8a21a8a0a8a2129a49555169a4455521146e8e3b114488e31d24883cf2124ab3cf30c40d5d0⟩,
  ⟨222,4,[ew288,ew811,ew859,ew900,ew914],localHints 5 0x420839046073ee7aad35a2b37660cb993319630c3571ae1 0x7be036b5c0108602b9652a4e52a0053398630d4601006094c5⟩,
  ⟨222,5,[ew811,ew859,ew900,ew914,ew917,ew921],localHints 5 0x41982700e013f77dcfb1f2bdc7aad35a1b3165cc658c30d5c6b851292a 0x1c070bcf43cdea3a0e58c4ae73ca23a446108c26484421447a1da31bdab6960511846⟩,
  ⟨222,5,[ew293,ew811,ew859,ew900,ew914,ew921],localHints 5 0x20cc13822fedfd3f77dcf99f2bdd7acd35a1b3165cc658c30d5c6b8541253 0x4cf43a8e83962b288e910a4e1108511ea76b1b469605118463d4f57bc250144611863⟩,
  ⟨222,5,[ew811,ew859,ew900,ew914,ew921,ew936],localHints 5 0x108e11419827049f73e56c0d7da233265cc658c30d5c6b8563a75 0x1ced6c1e02a9452a9452c64512d6212d62139e2210a21a1031a1031bd831952308446⟩,
  ⟨222,6,[ew811,ew859,ew900,ew914,ew921],localHints 6 0x9611a20cc1382300e013ee7d8f99f2bdd7b8f55b035f6a4d3da6b44686cc998b2e64cc658c30d5c6b8563a824fc9f13aa5344a81c9692c2564447c8d0 0x1e4a67268514168a6826451421169921c51421c695211514311923325a23ae5924ad1a111cea4ea9d51419da57a8e50e2cea0e2e691fae6a22ace90e20e45021221029245128e28e1cf513096a530565141cfa4f24f90f121a200e191e24fa0f20f00f21b45121b21820f44fa9638d18f48d18f38ea96492⟩,
  ⟨222,7,[ew811,ew859,ew900,ew915,ew921,ew937],localHints 6 0x29fcea96106609c0b80f00e013fb7f4fd5f73e67caf75eabd36c0d7da934f686cc997326642c818cb18618b8d70a7d4f89e13b26c4c694d1aa2c40e4b89491a2243f0760d1 0xbd9b59bec96bbecb60bd99593ef965bcdbcd3cd965bef2863d071c28c6593cc71c28b659bd4954be9b67be9965bd4b5429471429e65929e71c29465928ac263d4414bd5b55bea968beab64bd59551d5b9525f6591dfb9b25565928ac513d541128a5142952953cf3d3bd2952be3b62be3961bd2b521126580dab9809a659052b9229a15a3d23923d229229a21a29201229d51429d29d29251225a5d61d25521d25d225a555⟩,
  ⟨222,6,[ew811,ew815,ew859,ew900,ew921,ew937],localHints 6 0x2fcdf7b4d3624e42985108e0cc1381701dfabee7d8f95f23dd7b8f55e9bd26c0d3da6b4367ccf19933165cc7d8cb1861ac3171ae150a9f13da7a4f29e13ba764d898d29a35 0x4e84e79269e8753913be48e5a2396492fa2895a66c4d3b1a5254d332832191f86870c90c32931b4d36e960c4cc3003d194f44138c94c224904aaa26492faaa0934c3aeb1d34c2aeb1a5970b2c2a5406b1028c32e45114c306451364362a208a478da0d3534d7a565d34cda4d36536db1206594db0d00c30d44d34c30045107154d2cd⟩
]
def nodesBlock19 : Array Node := #[
  ⟨222,7,[ew373,ew811,ew859,ew900,ew921,ew937],localHints 6 0x4ea96112a14c1982702e03c037f6fd5f73ec7ccf95eebd57a6d81a935069ed35a2343664cc597326642c818cb1861ab8d70a7d4f09d9362634a68d5161302364507f8ee 0xc15ad5c2a969c2aadfc15955c30964c26ae4c26965c30aeb1e66da1ed5551ed6d61e6555c11ad1c28967c28ae3c11951191b1119e55519eb181915551c718f1d11d11c79a6c0e94ec22ae1c22960c0eace0ce554097b1405755500eb0e1ce98e1ddb5c1dd9991ceb4e1974d218e44e18e4ce197451c30aebc0a965c0aaebc309651c8b2c1cc5551c9b2c1c85551ef1d0c0c9901ee1cdc0c44d1c538e1c75d71c438e1cb5d7⟩,
  ⟨222,7,[ew544,ew811,ew859,ew900,ew921,ew937],localHints 6 0x53f96112a0dc1982702e03c027f4fd5f73e57c8f75ee3d57a6f49afb5269ecc997326632c6186ae35c2b1d3ea784ec9b131a534948d516207238454808ef 0xb159d5b26865b269dbb15855b12852b249e3b24861b129d22125d21d95552195d71d2555b0f9cfb1f85db1f9dab0f84f10fa0f1a9555129a2818f54f2081912084921cf1cfb10850b209deb2085cb109d00d0554096a14056555010a101d01d02184922181181d04901963ce110a4e1103cf196a56b2c861b0b9e7b0b861b2c9e71c95d71ca5551ca5d71cd5551ea1e2b0d49222b213b0d3cf1c56181cc4101c46181c7410⟩,
  ⟨222,6,[ew811,ew859,ew879,ew900,ew921,ew937],localHints 6 0xbe96927d4d894f26a1442383304e05c077eafb9f63e47b8f4de935f69ed35a1b3e668cc597319630c3571ae150a9f53da7a4f29e13ba764c694d1aa07 0x4624617a08626917913de75f89d7de78f88f3d759845161748f45121e78492425e7aa9242914699631d144a9651986023cf0986063cf32231c79b72264c78c32732745198154c44c30f3907ce40f3cc7cc42840c28c30531029051e7aa8a2a9e7948940d145495451144395351f5003cf01f7d43cf0eb3542cd04c31441050c301410⟩,
  ⟨222,7,[ew811,ew847,ew859,ew900,ew921,ew937],localHints 6 0x8d90a20cc1381701dfabee7d8f95f23dd7b8f55e9bd26c0d7da934f69ad11a1b3e664cc597326632c6186ae35c2b1d3ea764d898d29a4a46a8b103933 0xad1a11ae7926ae7a1dad1911ace923ae5a23ae5924acea0e18e6171da4511da61218e451acba0bae191fae1a1cacb90b24b24b2494511c70d50cb38d0cf94d0cf38e0cb94baeba28ac8924ac8a28aeb92424926924945118469a18638e18569a18638e24925b2492cbacc90cae2a20ae291eacca0c18c4501d3a901d345118ca8c04c94c05938e05995604c38c0d32ca0cc3ca0cc2cb0d33cf18c18c19409419401418c18c⟩,
  ⟨222,7,[ew811,ew859,ew900,ew921,ew930,ew937],localHints 6 0x4c683706609c12822fddfabee7d8f95eebd56c0d7daf35b6a4d11a1b3c66acd19932e630b8d70a7d4ec9b129a4a46a8b103a03 0x92486190771c90786192471c92485f92271f92286192471c20820c22220c90b71b91d85b91d71c90b84b19d15d18b18b18b18b19d11d18b04b19689419618f18b88b91786092371c92386191771c2082092172092088a22172171860d10632cb0d77550572cb0e375d90a70a91a85991a71890a84a19e01e18a18a18a18a19e09e18a00a18d89018d18e18a88a00a74a0532cb05375200a2ca0cd00d00a5ca00a00a0cd5cd⟩,
  ⟨222,6,[ew811,ew859,ew900,ew921,ew924],localHints 6 0xa050a20dc1381701dfbbf57dcfb5f63d37a4d81afb5269ed35a2343664cc597326632c6186ae35c2b1d4227f4fa9d53623543484504a07 0x2519112637e29e391c9d17d118e7dd0e091d0607df18e90e14e5d61594511595d214e4519cb90b9e57df22591b20b7cb1cb1cb1da4511da1d41cb44b10b38d10f80d10f38e10b80b18c7cc0a191e0617df18c90c14c45015399015345114c98c0cc80c09838e0188150cc38c1132ca10c3ca10c2cb1133cf⟩,
  ⟨222,7,[ew269,ew811,ew859,ew900,ew921,ew937],localHints 6 0x2814c68d90a20dc1982704a05c077eafb9f63e57baf55e9b606bed79a934f69ad119db32662cb9933185c6b853ea764d894d2523545881d01936 0xa4e8cea617a0a618d9a4e78ea4c79da5f8dda5f79ea4c8cc1cc5131d738e1d750f1cc38ea588e2a6579ea658e3a5879e24925125825824938e12530c1187d611830c1257dfa4b78ba5c8dba5c79aa4b8cb1cb38d1d098d1d038e1cb98b08b7cb09530c0957d208b30b11011010b60b10b04b11061026924024979e24824824979e26826424938e24530c2495d724630c2495d726724a24960a2432cb2494102412cb249410⟩,
  ⟨222,6,[ew811,ew819,ew859,ew900,ew921,ew937],localHints 6 0x17dafa5d7b4f4767d41982703605c0880efd5f73ec7c8f71e9bd26bed49a7b4d688cc998b2e632c6186ae35c2a153ea7b4f49e53c2774ec98d29a03 0x42342175f86365075039d71e8dc79d74e8ce3955174105d544e4102e32db75a6e360b74b2e42c941026490b40b2ce34f78d3ce38b78b1dd7438e321d7678e3a5042592419042892415e78138e05e78538e98b2ea3cf18b2c43cf49d7628e089d7528d209041291249040292449e49638e59e4d238e48b2c03cf10b2d23cf24931228c⟩,
  ⟨222,7,[ew566,ew811,ew859,ew900,ew921,ew937],localHints 6 0xac731a3642984706609c117eafb9f63e57c8f75ee3d57a4d81afb5b6a4d119e33b66acd19932e632c6186ae35c2b1d3ea764d898d29a4a46a8b103a0327040c698c0 0xbefa68bea9a8beaa69bef9a6bd29a5be7a65be79a6bd2a522922922dda9c2dd157292a92bcfa4fbe39a1be3a5fbcf98f34d35834daaa34f34f14f4911d39d11534921cf9cfbd0990be4a62be49a0bd0a502902902d5a992d5096290a900509d015b49215b9da1104901d53ce1104ce0103cf1d54d336faeb34d9a634caeb34d9a636d35434da94348b2c34d492349b2c34d49236e35e34d3cf34655534d41034355534d410⟩,
  ⟨222,5,[ew560,ew811,ew859,ew900,ew921,ew937],localHints 5 0x83304e03bfb7eafb9f63e67baf55e9b5269ad119e332662cb98cb1861ab8d70ac7 0xd569a3191166398b4814a6b986324c4f708c9308445080011656958d735e649902140982⟩,
  ⟨222,6,[ew811,ew859,ew900,ew907,ew921,ew937],localHints 6 0x2d2d929f52960cc1381701dfabee7d8f91ee3d37a4d81afb5269ed35a233165cc658c30d5c6b8542a815009ed3d2794f09dd3b26346a80c9d0c3 0x4e44e38228e47138132608059242a08299242d34e79652134e89654607e191f8608119114575a64d33175114d34474612d98478511d13a439e81d7a46ce80e3a539a4d36a568e4ce48148e0ce3863920d239141285049144e84e620829924a608189241134d89586134c496530c3d834f1e185845162154745160e38249200e398492⟩,
  ⟨222,5,[ew681,ew811,ew859,ew900,ew921,ew937],localHints 5 0x106609c077eafb9f6bec7b8f4de936069ad0d9933165cc998f319630b8d70ac7 0xf471e1090d6741c2f684275042518631924c63d92398c000a6b2acac7b1c731cc8160442⟩,
  ⟨222,6,[ew811,ew859,ew900,ew913,ew921,ew937],localHints 6 0x5acb1f3aa0cc1381701dfabee7d8f95eebd57a6d81afb5269ed0d9933165cc998c2e35c2a1540a804fe9f93ea7c4ee9d931a4a45881c9e0c4 0x4e44e38228e46d38132a49068202e49288203255c94d32659494d34607e191f8608119114454594d364d5114d38668513114484619e16a4928820a2491a82026595a4d36a55894d334d3da38f11145a85a69144486142041e91d7a07109104134959525534d09505415500d04074150d5421418451621610450542550690400415695⟩,
  ⟨222,7,[ew811,ew859,ew887,ew900,ew921,ew937],localHints 6 0x15b68447984706609c0b80efd5f73ec7caf91eebdc7aaf4de93606bed49a7b32662cb993319630c3571ae158ea053ea784ec9b131a534948d5162074064f49d8c6 0xb16a56b28967b28a5eb16956b13964b26a64b26965b13a5325325328a59638e397b2caeb38b965b0baeb3ac96526e25938d5962ad29b38d4d3b10a50b22960b22a5db10950250a9029c59629ca9c2505901d04d22149922144d31d099039035025c19c25c09c390250b11951b23a61b2395fb11a51251595298a95298596251a911d199121a4d321a99a1d14d139131125a15a25a05a39125111840f0d150f011410118514⟩,
  ⟨222,6,[ew811,ew859,ew900,ew921,ew933],localHints 6 0x132a14c2882701e01bfb7eefb9f6bec7ccd81afb5269ed35a2343664cc597326632c6186ae35c2b1d422825029d53625342484503a03 0x2518d12647a29a48e399179120e79c2258dc9a579e98e8ce14e5d61594511d95d21ce45118b8cb0e17a00618db18b78b14b04b15a45115a15414b44b10b38d10f94d10f38e10b94b18c78c09f8dd01f79e18c8cc14c45015391015345114c90c10c00c11838e11811510c38c0d32ca08c3ca04c2cb0d33cf⟩,
  ⟨222,7,[ew811,ew859,ew900,ew921,ew934,ew937],localHints 6 0x15b6844ca8530a211420826fb9f2be47baf71eabd26c0d7dae3526a0d3da7344686cc998b2e632c6171ae158ea053ea784ec9b129a3545881d0193f 0x2a88a2a07a072878a2a28180a168e4a268a4a268e3a16896186a50296250a1a8a2a278e5a278a2a1a8da186a8e29a24e18659619a19a28a291a0c8cca2089ea208dca0c88c18c08c28f24f28f18f18c10c18c08c19b59919b19318c58c14c68c14f9cf14f68f14c9cca0d88da218dfa2189da0d8cd18d04d29221229219218d0cd18d58d19299519259618d98d14d04d15869715815414d68d09230b08d3cb08d30c0923cf⟩
]
def nodesBlock20 : Array Node := #[
  ⟨222,6,[ew811,ew859,ew868,ew900,ew921,ew937],localHints 6 0x17f6d94ea9650a611c1982702e03c03804fedfd3f57dcf99f2bdd7aaf4dafb5269ed35a2335664cb993321640c658c30c5c6b8542a815009fd3f27d4f89dd3b26c4948b103a03 0x5ab5aa8e9aab7968d6463467ae59e38d1ad144b69d5967446115962638c5b6d2a38f1b6d22cb3259632c6c8596311470ba41d1448bae4ab4a88e6a2b8928d24ac4af59612cb125960d1452b92491443b902cb39234e3e33e1ae08637cfacf3d6557b155d658fb0f3c33dc45170164f44f5c05cf08f3c63d70975d44cf48f3d43d7492⟩,
  ⟨222,7,[ew279,ew811,ew859,ew900,ew921,ew937],localHints 6 0x5089951e614c2283304e05c077eefb9f2be47baf71eabd37a4d81afb526a0d3da6b44664cb993319630b8d70ac75009f53c2764d894d2523545881d01941 0xb12992b258a4b2599cb12892b198a2b299a8b298a2b199992cb2d51d91d91c7492b0d98db2089eb2099bb0d88d1cd9cd1da4921da9da1cd48d14d64d190a5019065014da4db0e88eb2199fb2189db0e98e1ce4911d39d11d34921ce9ce14e14e19865719805414e64e09334c04e40c04e34d093410b2c8a22c89a6b088a22ec9a61eb1d62ca4921ea1cf2ca64f1c44102c734d1c04102ca34d1c38e32c938e1c18e32c738e⟩,
  ⟨222,6,[ew811,ew816,ew859,ew900,ew921,ew937],localHints 6 0xbf16a2984fa9630a211c1982703605c0880efd5f73ec7c8f71e9bd26c0d7da7b4d686cf99a332662cb98cb1861ab8d70a85502a013da7a4f29e13ba764c694d1aa07 0x4a74a58639677528524218229e08a18509d041960a492b594d049236735f85e7e770d84d34335b4926c05cd48d3503d188f45040d88d221844a6926186ea692d24acaa81d2486aaa1a28af4102e268641004d34045114d3414515218669e49a18549d40d2494a94512483a9552252b4100a289441050d35645158d35445128a39430e⟩,
  ⟨222,7,[ew393,ew811,ew859,ew900,ew921,ew937],localHints 6 0x15b6654798510820dc137eafb9f63e57c8f75ee3d57a4d81afb5c6a4d3da734d686cc997319630c3571ae158ea013ea784ec9b131a5346a8b103943 0xa96926aa78a6aa7924a96896a8f8a1aa3921aa38a2a8f90f28a29418659614f14fa8c90ca9f89da9f91ba8c88c14c14c19a59819a05314c58c10c3ce1108ce1103cf10c8cca8d88daa091eaa089ca8d90d14d58d1929d519259614d9cd10d8cd1173cf1178d710d3cd05230b04d40b04d30c052410aaa9242878a2a879242aa8a21681512895911a91992893cf14396528930c14196528530c14249228534d14049228834d⟩,
  ⟨222,8,[ew811,ew859,ew900,ew921,ew937],localHints 6 0x83304e05c077eafb9f63e57c8f75ee3d57a6f49b035f6a4d3da6b44686cc998b2e64cc658c30d5c6b8563a76288508a013e2724dc9a9342644c49792823a458850f01a8338660cb192320638be 0x620da0635cb4635dab620ca061dcb1633db1633cb261dd9d5dd9a55a88205689a151d82061ad9a62fcad62fdaa61ac9a4dadda4a9820469de341a81a3da75c39ecdc35e75d31acda61bc9b630dae630cac61bd9b2db81f2a2ddf26282021bddb1dbcdb1a775d167ce411b75b0e269909b79905b69a02279e⟩,
  ⟨223,4,[ew54,ew68,ew76,ew82,ew84],decodeHints 0x3d8758ed1d63c2758ec1d638670ce3ae13aa754eb1cd38a714e39dc392724e59dc64e759259d661cc39891c7592b25669cb596b2d669cd⟩,
  ⟨223,5,[ew65,ew68,ew76,ew82,ew84,ew85],localHints 5 0x64ec618b31261cb8d70acd596b253aa4b3de7a4f31e13b8760eb1d539a72ce3946 0x16ec2ce7482cab2b9d0120a62d4428bdf0a108591eca12447041b0595650845114463⟩,
  ⟨223,5,[ew48,ew68,ew76,ew82,ew84,ew85],localHints 5 0x327632c61892e35c2b3565ac9512991259ec3cc784ee1da3b0758ea9cd39671ce29c3 0x1b0d30a55130c8342121a8c7300029c632a94a6a04491ac69acab2719e6b0ae3b8c84⟩,
  ⟨223,5,[ew5,ew68,ew76,ew82,ew85],localHints 5 0x13862032e65ac9d93319630c49872e159ab25439ef3dc7b0f59e33c4784f01da3b075ceb1d539a72ce39c3 0x36ade75bdac198453953d2a4e62f0a8100bc010434f509326ed9dce64b108123eed78424b908222f09588c4c10b32f2d6e4f45b14a12c2e8805c5b94a22b30760945c17b119484⟩,
  ⟨223,4,[ew49,ew68,ew76,ew84,ew85],decodeHints 0x3acc9d259d6592b25669cb3c2758ec1d6596b2d669cd3aa754eb1cd392724e59dc61cc39891c73d8758ed1d638670ce3ae138a714e39dc⟩,
  ⟨223,5,[ew67,ew68,ew76,ew82,ew84,ew85],localHints 5 0x65cc898ab12620c3971ae159a950f61e13b8768ec1d63aa734e59c938e714e194a 0x229544a541b50a44e742b1094042381a9639d061086b210ab7bee8ba00370e0581626⟩,
  ⟨223,5,[ew52,ew68,ew76,ew82,ew84,ew85],localHints 5 0x327632c61892e35c2b3565ac9516991259ec3c2770ed1d83ac754e69cb39271ce29c3 0x1f0d38a56130e93c21222ce8380029c645318e50844a18c8aac9c779ec2b0ae4b9285⟩,
  ⟨223,5,[ew68,ew76,ew81,ew82,ew84,ew85],localHints 5 0x35269ec9d8cb18624b8566acb5929d5259ec3c2770ed1d83ac754e69cb39271ce29c3 0x1ecd38a2e61d279c6e7b9e827be2459d0700052256a484225318e50844a2e30518c8a⟩,
  ⟨223,6,[ew68,ew76,ew82,ew84,ew85],localHints 6 0x6c0d7dacb2e64ec658c31261cb8d70acd596b2545a89510a1d3aa644a892d1d9ef3d878cf09dc3b4760eb1d539a72ce49c738a70ca694c296524a4147 0x74da4d768827668a5660d80d5c892366582366592414880870851372a34d62a50f60834d54a81e66155e66182054a54a6ca4916eb34d6eb48e6ca34d5612065ca5465ca20856156110b81f66291f6628200cb90b60b34c61008c69034d68b68b0502075cb9475cb20801095055028954b98954b28a550990⟩,
  ⟨226,6,[ew636,ew641,ew720,ew726,ew728,ew729],localHints 6 0x2a1cef8830fa0cc137eafcdf83ee7d6f25cfb9770ee11beb7c6f2d91afb2e656c998d318624a91512a153ca39432774e0959259f83ec7c8f79eb3be768eb9d5 0xc92399d8e69242dd74088085d82189a01d000ac062659830902601475b7a86de75d52851e9a550c51499478b79414464001914250000375c7e471f75d0e40c32c332698c3177e97c30000e905f0000d40c89c72141839c3368a0e75d3a8a0d75db4b4d2993b29a50000429a51000a9450b79e29450f79eb0c5520c3⟩,
  ⟨226,6,[ew640,ew641,ew720,ew726,ew728,ew729],localHints 6 0x568a0b18a2dc1982cfd5f9bee7d8fadcfb9c72ee1dc237d6c8d7dacb2e64cc698c312622c39522a353ca39432774e0959259f83ec7c8f79eb3be768eb9d5 0x1492294e8a592450d500a808647e139b0240006406145d864901401592374e8dd92454d55d51256749551476775514468001a1425400033433a490e3a00d44d69535945039435a85830000e80560000d50c8987215183983b0d71191c2e79cd5143279cd514ae8a10000428a11000a5d74d55529d74f555ace7910c3⟩
]
def nodesBlock21 : Array Node := #[
  ⟨226,4,[ew118,ew720,ew724,ew728,ew729],decodeHints 0x1f5beb7dcc48eab976c8754eab26496755bcb796fac618730e624e10f59d53b4755be37c6fac6988b11624e1ceb9d562ec5d8c3f5⟩,
  ⟨226,5,[ew118,ew720,ew726,ew728,ew729],localHints 6 0x2e84fd9f6fd5f9bee7d6f25cfb9770ee11beb7c6f2d91afb5965cc998d318624c45872864e092cfc1f63e47bcf59df3b475cea951 0x3e07e165f86080f64f05e05d65c75e5816410540533d24d42813c14195da91769965031068f3508cd40f3da2da4061550415460d004111961b8186d964480410f39184e44f3c48444404440411250910411101098882501c4884⟩,
  ⟨226,5,[ew118,ew641,ew720,ew726,ew728,ew729],localHints 5 0x2c74c2831031fabf37dcfadcbb846fade5b2326630c498724b3d677ced1d5 0x1ce7980d480082014a59ca5330600816f5bcd034260900f13c56f5bcd0342a0a00f13c442⟩,
  ⟨226,6,[ew641,ew720,ew726,ew727,ew728,ew729],localHints 6 0x15c685c7683302dfabf37dcf25cfb9770ee11beb7c6f2d91afb5965cc998d318624c45872a4546a39432774e09992b24b4527e0fb1f23de7acef9da3ae754a9952 0x174574a1852492b919d4861b52a145d70a60a586496678284209c09b5da6dc3025c20930aa3aaa93a825026217e249f8a18584588975584156175e23e2611629b29a4da5845860719d0827471180821618234a08e18454451575994166575c53c515115104044b2c544566b64508216b0d908215814aa49298205a45⟩,
  ⟨226,7,[ew641,ew720,ew726,ew728,ew729],localHints 6 0x83305a09bf57e6fb9f5bc973ee5dc3b846fadf1bcb646bed6597326634c618931161ca8d50aa053ea393ba6d4cc95925a293f07d8f91ef3d677ced1d73aa550a814f 0x459aa94ab8e94abaaa0998d9583a035a78e64a7a203c38c354378355d65c45d78d3c364339a8e14a4b614a48e339ab5a3a465745ab9745a6593a4ba43da20741f0c351f20551a0c33068e24a5aa24a58e3046a8630665845bad845b659006ac64dbbdb4c60c34c6bc44db0c338668638bb0a38b689386b06⟩,
  ⟨228,6,[ew652,ew675,ew705,ew707,ew708],localHints 6 0x214425846f89edbc973ee5dc33856fadedbd3706c8d81acb4465cc998cb1261eb85692cd58eaad552a9550a9d532995229c53724b47a8a90a9f73ec7a8f49e33c0764ec1d5 0x3d8bd83ee9ed3eebe43d89d8540b0056b9ea5abb235809c050084051f61e51f84c5006004859e54a84a53e89e73c528538571b2a06182a0719385618468c68445000345c423680003da9e63e9be63e99e73dabda3a961725ac172da6183a9c294da1034e20004e21014da0002da20729d14541d20641a145⟩,
  ⟨231,5,[ew445,ew642,ew676,ew692,ew695,ew696],localHints 5 0x416804f55c9b7c6f4dc9b4363672cb970acd3d6780ed1d83aa72ce39c1 0x2519447260c6b50c2f68434984e328c5070849488c320c000a6519450850d439866148922⟩,
  ⟨231,6,[ew629,ew642,ew676,ew692,ew695,ew696],localHints 6 0x8530a212c16804f5deabcd798ec5d239370ce11be37a6e4dadb436365cc9970acd58eaf15d2b75389ed37a4d4968b4f79eb3c6768ec1d539671ce0957 0x14954a2082895a520504804aa596a818125104a045d4597a0b1141028827a071e8990a0082a429d4527a660940822488c41232460841038437e075f85b0e00c35135694d55140e90c3403404110405542043ac10c2095ad53e18508202a1850820028a125143a8a105143501d21043238d10824638d00823509120c3⟩,
  ⟨231,5,[ew432,ew642,ew676,ew692,ew695,ew696],localHints 5 0x42582cf5deabcd798e4dbe37a6e4dadb433b672b8566ac73aa72ce39c1 0xae515d1744e5a142c484259042f7844d588842884880800099d17468599463785e180a02⟩,
  ⟨231,5,[ew637,ew642,ew676,ew688,ew692,ew696],localHints 5 0x85309612416808f5deab95726df1bd3726d6da1b1b2659ab1d5e2b83d6780ed1d83aa72ce39c1 0x1d5a3bce9360c31704e328c39d0452808c320c5a408000ed737ad6348d784ad61b054a⟩,
  ⟨231,6,[ew637,ew642,ew676,ew692,ew695,ew696],localHints 6 0x10f214c25849066024027aaf35e63b1748e4dc33846f8de9b93686c6cb9933095c2b355e2bb572ae15bab15389ed37a4d4968b50ca053de7acf19e03b4760ea9cb38e704ad159 0x12aedc269b0aeb326985985babaee99f16b145c0579275ec0f141143a039268a4a200e60c3c03b12becc300f20c32caa451692c70c51449c49668e59e11261045845b0c175dc10922a145a89184145c83084c421030f2c714ebad49a63abad39a6596699c1a02eb9914546eb9514542cb0d0c336cb180c35966d9104⟩,
  ⟨231,6,[ew330,ew642,ew676,ew692,ew695,ew696],localHints 6 0xad5592b155baa109610c1b833059e6bb3762e4dc33846f8de9b9b7265cc9970acd58eaf15daba56cab553aa55389ed37a4d49690516a19426810f79eb3c6780ed1d83aa72ce39c1 0x1cc9caa79eaca87277039c3acdb6b9e10ca0c3a837dc79fa8f0dc0d55625679c154106e07271ccaeb817010492330c3c491410c30af0a59e39708029c209c6ddb9b75c702b820871a90c3a471020c37410022c008105d41d51599a9e632aa9971c4aaa9571c62bad60c346bad80c351591a0414ecb170823acb15082⟩,
  ⟨231,5,[ew204,ew642,ew676,ew692,ew695,ew696],localHints 5 0x214c2583705a0abd77aae91c9b7a6d6da1b1b2659a92cf59e33b4754e59c7 0xed59c4f488483080c50007800a2189cd734f13d0822081504dcd734f43c8822081505421⟩,
  ⟨231,6,[ew642,ew676,ew688,ew692,ew695,ew696],localHints 6 0x8e90a60dc1680b009ebbd579af31d8ba4726e19c237c6f4dc9b5b686c6cb970acd58eaf55e2bb574ae15bab14f69bd26a4b4828b50ca053de7acf19e03b4760ea9cb38e704ae95a 0x1cb1cce79d3b217277059c5cecb129df16c14564565c71a69032fbd49e73afbcc9e7659c1971c6597991450e90e59e39698039c30cd0ee71cb93b437030cb2aa145a8b1c31450d70f2472c97c836031281269e49a88849c411c6dd4db75c70400410922b145ac9184145116131071c4fc44544743084c821030ddc9d⟩,
  ⟨231,7,[ew642,ew676,ew692,ew695,ew696],localHints 6 0x10a612c1982d009ebbd579af31d8ba4726e19c237c6f4dc9b5b686c6cb9932e159ab1d5d29c4f69bd26a4b4828b50ca1340a810f79eb3c6780ed1d83aa72ce39c12bc570ad958 0x5dbb1b4af9e75efb213db9db5879c74b0b2c5b09df387b07587bc75de6dd5debd40c76c7085a455659e34a5a605459c5445c455ee6db5eec6d5456c564534c66a1c75aa3495451c74c6a064a69e4626a226069c64c66da5dcc5a5dc6db046c464c62ca5ab1c75ab2c80061c755c144406c844c614555cc9c⟩,
  ⟨232,4,[ew468,ew516,ew548,ew594,ew599],decodeHints 0x3c6ea5b71e361904def30c3da78cf21e33ceea9d21e73c0780f1ae33ce7c8f51e759af6db82cd59a78d859e359afc5682cd58eb1d669e7⟩
]
def nodesBlock22 : Array Node := #[
  ⟨232,5,[ew513,ew516,ew548,ew594,ew598,ew599],decodeHints 0xb35edb7059b04608c137dd05166c1659ac3209bde618fc566ad059ac320cc1a618b8deebd55c6b1d63acd82cb8e0cb345c6fd983ae356cfb9623ee2c0b353e2cd3c678d5f30c57ec30f39e7⟩,
  ⟨232,4,[ew516,ew548,ew594,ew595,ew599],decodeHints 0x59af6db82cd3c6ea5b71e33c6b35859e361904def30c7e2b35682cd3da78cf21e33ceea9d21e758eb1d669e73c0780f1b343ce7c8f51e7⟩,
  ⟨232,5,[ew516,ew548,ew594,ew596,ew598,ew599],decodeHints 0xb35edb7059afb95b3ee588b353e2cd2c478dd4b6e3c678d66b0b3c7064f1b0c826f79863f159ab4166abe618c315f9ed3c6790f19e7754e90f3acd674b34f3ae33ce78cf3b343ce7c8f51e7⟩,
  ⟨232,5,[ew175,ew516,ew548,ew594,ew598,ew599],localHints 5 0x41a83305a0a413822fc5f73de7b6ea9d2370674c3171ad059aafd5f1f23d479cf19e0 0x1dec3ce748d4f63aa90548e83aaf8509cd11d6710057110628d2343d8f60854551922⟩,
  ⟨232,5,[ew464,ew516,ew548,ew594,ew598,ew599],localHints 5 0x10660b4137ecfc5f73de7baf6deaba96e0db98630b60eb8d682cd58eafd5f1ed3ce790f19e0 0x224f4060e0850c0b7146d909410220aa7151ce8c802a55d6ac5715ca328d04ad33463⟩,
  ⟨232,6,[ew516,ew548,ew594,ew598,ew599],localHints 6 0x41982d04df9bf17dcf89ef3db75ceb5d53a9748dc1b734f618c2d71ad059ab1d622c3584b05602bf57cad94f2995249f1051f33e47bcf69ea3ce790f19e02ca590b1961 0x39badb3ea3a83eaae239b39b645b85666ae43e6ba1345ac5385bc53a06db3a0bde3856c561fadf618bae5d7ae95dfb9f596b6c59f6db55fb5c5556db51f2895141454d32864df145347ac73e7ba54a7ae3487b873876da39dbda39d6db387bc70dd144087c0404714501dc1d4477c744c44b40c7c8407407⟩,
  ⟨233,7,[ew751,ew832,ew852,ew854,ew855],localHints 6 0x105a09bf77eafcdf73eb798f25e3bae756ea9d43a46cad7dae3596aecf99db3a670ccd4fa934fa969272003fc7f0fd1f73ce790f09e0 0x3148603227a032286131479430178131b85931b7973018412c15012d188f2d15092c188131679d31f95d31f79e3169562df5132d69932d65142df99f2a31852960412961822a304130384331c79a31c8583037832c38832d25102d288e2c35033640403435403430413645552838c32885872888c4283583⟩,
  ⟨234,5,[ew507,ew559,ew582,ew585,ew588,ew589],localHints 5 0x2dbc25847079feb99726df5bc36d686c898c3145aab34f89e83b8760e69c7 0x1418293a6e3096e8b84b1568b421ad7000248009481200246e7b8431106750c2101403⟩,
  ⟨234,5,[ew112,ew507,ew559,ew570,ew585,ew589],localHints 5 0x211b99726df5bc36d686c958c31261ab8d68acd58ea50f89e83b8760e69c7 0x192ab0548084c78a319016b60002700729c8e7530431100500d323490813c4f0340d0846a⟩,
  ⟨234,6,[ew507,ew559,ew570,ew582,ew585,ew589],localHints 6 0x299ce599127a4cc2984b08df13db744e81ccb93708df5bc3706dad0d99318624c3568acd594afd5bab3550a694a2724708b9081f33e27a0ee1d839a71cb4968 0x1499495e92599c51e5139a635e7919a641e78e5140575ce5143175c498489e86299b11e1049c42d45009e711410eb1a11510279d7c975f79e0aa0825d66145985d70940983d80920823c2609602a42a04128a68084085ac58de7a32a015e7855146575d95141575ceb431550ce10414e14e386142088607202085605⟩,
  ⟨234,5,[ew507,ew559,ew570,ew587,ew588,ew589],localHints 5 0x213c2584707a023fd7b6e11beb786e0d0d92b23644c618a3125c6b354d28f45c760e69c7 0x34de6b46f1320c57469110b0e4a61088006502400481968171ac4cb30c21211670300b⟩,
  ⟨234,5,[ew269,ew507,ew559,ew570,ew587,ew589],localHints 5 0x108e0f4047b6ed1ccb96708df5bc3706dad0d9fb23644c61892e359a760e69c7 0x2aeb385158a42149ad701e003c02800eea382111c49020071cd8328d42180c020c67⟩,
  ⟨234,5,[ew271,ew507,ew559,ew570,ew585,ew589],localHints 5 0x42984b08dedbb472ce4dc23806fade1b832a630c4971acd594a50f89dc3b0754e69c7 0x1156a2cf83e88ba1ce78008580189808f93d0c4104222405010ef33d0a45c630441108524⟩,
  ⟨234,6,[ew507,ew559,ew570,ew585,ew587,ew589],localHints 6 0x2accfc99f2a252429846f95f13db7aaed1d0399708df5bc3706dad49a1b3265ec9591318624b8d68acd56eacd592a8534a513923845c840ec1cd38e5b4b616b 0x119e729e78f9e739e7909d095e9259dc41e407b134114059c585e8219db15e1620a21481452c588888504565041901915014379d7c675f79e0ea0df31f0c60c33037c67c3a43510414a540d00c3643a051686560c50d2ad299e7a61e349e789b4449110941048748d3554851586576051526524830da5146830d2512⟩,
  ⟨234,5,[ew507,ew559,ew570,ew581,ew585,ew589],localHints 5 0x42784b08dfebdb726df5bc370686c958c314624b35639dc3b0734e39c1 0xd061a4e938e69996e8ba66418636b5c1099210a5210d141139e2294c2110821108200024⟩,
  ⟨234,5,[ew440,ew507,ew559,ew570,ew588,ew589],localHints 5 0x109e12c2383cff5edb936fade1b834364ac898c314624b35639dc3b0734e39c1 0xd16998f93c63739e1099210d96113e02294c211082000249be8f399954212148542⟩
]
def nodesBlock23 : Array Node := #[
  ⟨234,6,[ew440,ew507,ew559,ew570,ew585,ew589],localHints 6 0x14d697d0c98118214c237c4f6dd13a0732e4dc237d6f0dc1b6b4364ac61892e35a2b3563ab3550a694a2724708b913a103b8760ea9cd38e704b816f 0x129128dc8a391a49c48690681c7e091919c18630661249805819218371b7496dd71c0ea0c3303592496a560d20c36039461a56170c60c4a0485c72129e11c10c2913124843041061476051c61846041c30845821030c758742491371c36491071c98c5534922d860e18601860c18621658f0c33d658c0c39cc513104⟩,
  ⟨234,4,[ew442,ew559,ew570,ew585,ew590],localHints 5 0x4237aaebdca39364ac618a31259ab1cee1d83aa734e39c1 0x318e218c8221d240002a09d4109161808a241de771184605a1⟩,
  ⟨234,5,[ew507,ew559,ew570,ew585,ew588,ew590],localHints 5 0x213c2584707a023fd7aae4dbeb7a6f0da1a1b25630c5166a2e3b0734e3972 0x136cdb26cda52a5b068c744996b09c27384273843540442039c473e2e7b9cf0a82c⟩,
  ⟨234,6,[ew507,ew559,ew570,ew585,ew590],localHints 6 0x4fe9872f65d42984b08deabb175ee4dbeb7a6f0da5b434364ac618a31261ab3966ab75668b913a103b0734e3973 0x20c68c20954920968920c54c2106902035432036832105551436c37502490106cd74324320e5532012937c154120e10e78130b10e24b78e30c14124178140111c0c379c40f7410c12081c27d654219624919930c19924919630c7590c31964121960c3759417196041798391818041816394⟩,
  ⟨234,5,[ew507,ew559,ew570,ew585,ew586,ew589],localHints 5 0x2e8c237f4f5dccb936fadb5a1b25630c4971ad159aa50f69dc3b0754e69c7 0x1e67a14fa28e71c5c31b5a31a9a37cdeb0017552d5228d830be01204240a9211086120424⟩,
  ⟨234,4,[ew263,ew507,ew555,ew588,ew589],localHints 5 0x211c1d732e4dbeb786dad29a3b43680c4cee1d83aa734e39c1 0x8f5920d8b524135c218c82128e2631a1091010990100025⟩,
  ⟨234,5,[ew263,ew507,ew555,ew570,ew585,ew589],localHints 5 0x174614c27847089edbd7732e4dbeb786e0db5a8344686c61892cd58e770ec1d539a71ce0976 0x455e82cdc52a005b46f14a305c947190ce740c8428c6d60e1088848a096212b4208446⟩,
  ⟨234,5,[ew263,ew507,ew559,ew585,ew588,ew589],localHints 5 0x5b9b3909e12c2484707e0f3fd732e4dbeb6d686c516aacd51e7b4ee1d83aa734e3976 0x23d848b66d411b26dcc4b1294a804d7086320849388a2115b06af045914a5d42111445⟩,
  ⟨234,6,[ew263,ew507,ew559,ew570,ew585,ew589],localHints 6 0x9db3726d4d49932ce25c2984b08e113e27b6e89d0399726df5b836d686c4971ad159eb3966ac757eaa14a2724b68e1081ed3b8760ea9cd38e5e0bb975 0x1189181a7e089945a44688675a71d89819a1868c62914428e31911ab69a90b86469a9e79cb59691146459605144f3c890f90f18612a11e69a7896c4684111415590551444584106147a051c61842841c91c49041291079074da6928a235a6938a231658f45101658f45198f5d418694f0d490338410f1c724410f1c7⟩,
  ⟨234,5,[ew507,ew559,ew570,ew583,ew585,ew589],localHints 5 0x214c25846ff5edbd7726df5bc370686c958c314624b35639dc3b0734e39c1 0xd161a6e9b8e6a196e93a86418636b5c109a010a6a10d541139e2294c2110821108200024⟩,
  ⟨234,5,[ew507,ew555,ew559,ew570,ew588,ew589],localHints 5 0x84b08e0f3fd7b6f5dc9b7d6f0dc1a5b43682c618a31259ab1cee1d839a71ce0976 0xf371d90a40847be0211e4210182ac2d041d974a5421c223318e3194a3084451b563⟩,
  ⟨234,6,[ew507,ew555,ew559,ew570,ew585,ew589],localHints 6 0xacd43681c4387508df13db7aee89d0399726e11beb786e0db5a9343630c4971ad159eb3563abf550a513925b47089d081dc3b0754e69c73825ecbd177 0x1299295d92599b49d48798785d82199a1dd1c73476124980981d21c475c78c71e75d12a10434435248d3231181001c73186041c44e699475d3a699375dacd5944922d86101c705860d1c7a4d5d410416816275d88a7c57451524559d15524853451471886062071c56052040c578314410878814d1593d96496453c5⟩,
  ⟨234,5,[ew507,ew559,ew570,ew572,ew585,ew589],localHints 5 0x47085309611bfa7b6ed1cb393700df5b8318624c3571acd58ea50f81e83b8760e69c7 0x1136a1c6762c85a2ae7ba48b2042751cc52988002ec65e2c0ba0139d01484290948118423⟩,
  ⟨234,5,[ew109,ew507,ew559,ew570,ew588,ew589],localHints 5 0x10961242383d075febdb726df5b8343630c5189b1261ab3563abf3b8760e69c7 0x341a663a2e109d272ce7599754a42e784a5304231846108dd474c864194ab300008c23⟩,
  ⟨234,5,[ew109,ew269,ew507,ew559,ew570,ew589],localHints 5 0x211c1e83af6dda399726df5b836d68ed0d8c31261ab35639dc3b0754e69c7 0x7060dd37256388c2e7844218481090d26994339d26294c1755d488e230002409106⟩,
  ⟨234,6,[ew109,ew507,ew559,ew570,ew585,ew589],localHints 6 0x13a2734e09a131e36c29847009fd3e27b6ed1d13a0732e4dbeb706dad0d92b18624c3571ad159eb3966acc58eafd542944e496d1c2103b8760ea9cd38e5fcbf17d 0x119d191d8e49dc45d4469c681d7e09db19d18608669145a05a19119875d98a96675d62b61041660a60b45161a628186a1a65818612e12175d8487847441113d5b0f551444b041061476851c61846841c81c460412d1076074dd7529e731d7549e7a8a5d445126288e186022889186a4b0d46033441081c720410d1c7⟩
]
def nodesBlock24 : Array Node := #[
  ⟨234,5,[ew32,ew507,ew559,ew570,ew585,ew588],localHints 5 0x84b08e0fc1e83aff5fd3886fade9bc343654c898a2cd3b8760e69c7 0x4208534152d6a52f6a531424231842730423185895257292d7282d6e42c0908c2b⟩,
  ⟨234,6,[ew32,ew507,ew559,ew570,ew585],localHints 5 0x14027f4f784b08e113fa7f0e29c437e6fade9bc343628c4971acf59cb3563a5b44e840ee1d83aa734e3981 0x39364f414a0436ff1144445d146157461ce445514461146484466144449138949e35c93354ae09c2f0883e160331484f0a02416d540a31e8ad2e96315cdce5e94a5e9ce5cd4a5ce135e8845ea105cc846318164e315cc425aca5598425ccb3⟩,
  ⟨234,5,[ew442,ew507,ew559,ew570,ew585,ew589],localHints 5 0x212c237b6e65beb786e0db5a1b25630c51892cd58e770ec1d539a71ce0972 0x1137a0b2714a85161088848588456087100ce740c8428c2112e91a4528aa1a569562588c3⟩,
  ⟨234,5,[ew507,ew557,ew559,ew570,ew585,ew589],localHints 5 0x109611bdb7aee65c9b7d6f0dc1b6b43630c51892cd58e7ccee1d83aa734e39c1 0x1147209269088511ef8042898424606b0ac128b2184611611422239d0218c8200025118c2⟩,
  ⟨234,6,[ew507,ew559,ew570,ew585,ew588,ew589],localHints 6 0x56fa13336664b59690a613c25847079feba2726e11beb78686ca992b22630c5171ad159aafd4d2945109c92da3845c770ec1cd38e704c21833025f8bd9782e65c0b5968 0x189e75218549e74e186d9e6a218689e7b61850bd7a185df9dfba186e9e57e1852c0d7d8352a287d07d241a2e18221e08a184bb0b2d12db59b6d16cb24b2e82db19b6e86cb14b2df2ea129a9f74b40b32b3248619038cc84c30830e3ce39538c3cc302319a1e64170ca0c31030e7ce38038c7cc38b28c6ca30b2ce6ce⟩,
  ⟨234,5,[ew507,ew508,ew559,ew570,ew585,ew589],localHints 5 0x212bdb7aaed1ccb96708df5bc3706dad0d97b18624b8d66ab7566760e69c7 0xb46145158845a89ad70005400028006e238a72d4521280f03cce9b8a62d4491180801821⟩,
  ⟨234,5,[ew507,ew530,ew559,ew570,ew585,ew589],localHints 5 0x1095fd3db768e65c9b7d6e0db5a1b25630c4986acf59cb35639dc3b0754e69c7 0xd47987270c66b0e1582d295996360e07822c6519a398c000c221294c1108612042420424⟩,
  ⟨234,6,[ew269,ew507,ew559,ew570,ew585,ew589],localHints 6 0x15bea35459991ee14c25847079da3a2740e65cb393708df5bc36d686ca994322630b8d68acd594b215fa9a528a213925b45c89cee1d83aa734e39c130e618bf96c 0x2e9e6a1e7a89e7b9e7889c88de8a39dc21e212499368a0834815e75f29d7de785b451681570575e85c5345165169208a658452051ac1a479e90a80678618d196a1a580606a061881c99472482069462451065c41851495c93ae39579e3cd3d379ea8d515a14acd6d52080d75cd1453175d11452d659018609658d186⟩,
  ⟨234,7,[ew507,ew559,ew570,ew585,ew589],localHints 6 0x85309611be27b6e89d0399726e11beb786e0db5a1b25630c518930d5c6b3d66ac7566aa14a2884b68e1172103b8760ea9cd38e704c4185304600be1792e85c4b716a 0x519b5956c96b56cb6351995950eb4e569968569b6250e94e24eb8e4a1659221b9e48e64e50b9645661e46a696568b68b4cb75c19f65c4df75d14b64b4cb84b12f38e4ef86048b38b5cc5cc5ea96556a0e750c94c08c65845b75805b65944c74c48c38d44f84d00f38e48c84c40f2ca4cc7ca58c2cb58f7cf⟩,
  ⟨235,6,[ew503,ew552,ew574,ew577,ew580],localHints 6 0x850fd5f8bee7cef31e4bae75aea5d2384704df5bc36e69ecc998b2e656ca184b065aeb596a2d358ab054da964d2971272484748d4f39e33c0734e39c1 0x415a1542779e327a1f31579e4c49444e37a232395c3047842c42c42d85563d83c93c454448179d4a049d32079e3012813815413aa3a92aa5482812814416c14661044666d9441101302a0232479e324a213027821c254219a9d735a5543429c22c21032c5ac32c51042c2ac2285040282800282041285805⟩,
  ⟨237,5,[ew784,ew817,ew829,ew892,ew894,ew895],localHints 5 0x42379af25e43bb76eec5b33606b6d65ac3546a4d3571ae159a7fcfd1f83e67b4f61eb 0x1d6c38338842c706b5b21ad75ca110716c58e75054145d101d2431b9630002f198831a563⟩,
  ⟨237,5,[ew608,ew784,ew827,ew892,ew894,ew895],localHints 5 0x212c2383cf49e6bc9790eeddbbb16ccd81adb4b68cd0570adf592ab9402513f07ccf61eb 0xbdf140c5e10ac814d2d439d21684528084c508000b44848a73a62b92d5a1685c932462⟩,
  ⟨237,6,[ew608,ew784,ew829,ew892,ew894,ew895],localHints 6 0x14868fd1a93b19218425846f91f13dc7b6f25e13be776eddd8b706ccd81adb596a4d35a5b465c8b856dad959ab255faba55ca994ea804a29412122f430809001ff3f67e8f99ed3d87acc618b 0x17bd7b6aaedbe45ea5c3a83a369a8aa30cb0c380379771e80f0d70daaaabafb2eaaa6af68d5d66b059a5d7070c1a1c6d030f41c46830c5305a6a9e9ca516a1455d77e075f5d716014a0c21610850c332185144845a685445d6aa98bef52aa99bef0208115d74208135d72a18520c33a18550c3c5189b69acd125b145⟩,
  ⟨237,5,[ew738,ew784,ew829,ew892,ew894,ew895],localHints 5 0x109611bdb792eeddbbb16e0d99b035b6b2d61a32e159ab2d28a003f67ccf61eb 0xf479c3170429286759b4ea3d86118452808c6388000b04420a759d4f63ac611850820882⟩,
  ⟨237,5,[ew664,ew784,ew827,ew829,ew892,ew895],localHints 5 0x109611c1e7b6f35e4bc8776eddd8b706ccd6dacb4159ab2d64a9d4847fcfd1f83e67b4f61eb 0xc9e1a52b9284415de0b585c14a47388c000b86620d4a58f18cd5c1707563d9ab42d83⟩,
  ⟨237,6,[ew664,ew784,ew829,ew892,ew894,ew895],localHints 6 0xab54da96cc190118611be27b6f35e4bc8784ef9ddbb7762dc1b33606b6d65a6b465c8b8d712e15bab3565ac9574ab9402514a090917a28404800ff9fb3f47e0f99ed3d87acc798e 0x16b56b29aecb625a9583a439b2926a610cc0c3c4375671d4500d60d8a68aada2aa6962d62a594611518596a81a982078030e02046030c53459e9967be31691524954965854852c30857c21430cd7df15814a809298185805cedb59a694edb5ba69b9279b5962df7d20c33df7d70c30208126183a0812618c1269b145⟩
]
def nodesBlock25 : Array Node := #[
  ⟨237,6,[ew666,ew784,ew829,ew892,ew894],localHints 6 0xabb562a9d5184b08e0f3cd794f25e43c4762d81adb5969ad1971ae15c0b3565ac9574ad128a2f450861012003fe7ecfd1f83e67b4f61eb 0x94160199749699760d2c14819204909948d09944922e08e091418595a04195a18229404130349199561199549230360331504094364094304131565530350390868790850430368339e8e13a24923a28e239e4923897dc9de04139e7de3930413a281d39e51d39e81e3a25143cf3db9de0c3⟩,
  ⟨237,5,[ew539,ew784,ew829,ew892,ew894,ew895],localHints 5 0x108de6bc9790eeddbbb16ccd81acb586a8d3571ae159a7fcfd1f83e67b4f61eb 0x1b4b34317842b68673a218c6d4a11047280c6d48c000a46620ed4b50e7505414550e48d23⟩,
  ⟨237,5,[ew784,ew824,ew827,ew892,ew894,ew895],decodeHints 0x83d07a11bc93d8eddb31ec3d8d19289ec5c2f25e93c9592b25709ec84e7b1e43c879308de6c25500f34fd1ec6c0b856eae13e6eedd89f33e6d2da09f33d67acf62e33e6b7d709f33e67fcfc1f3⟩,
  ⟨237,6,[ew784,ew824,ew829,ew892,ew894,ew895],localHints 6 0x2a14ee8e313218c2c84d09611be47c4f71edbc9784ef9ddbb7762dc1b33606b2d35a32e45c6b85702de5bab3565ac957ea0128a504848bd0c2024007ecf99ed3d87acc9992 0x12a529e4967a5e4a44839038af82291d0cc0c36c369265a6cd0d20d6924a299a89245a958b4905aa41649206aa963d63c30cf3c4ba4914a69524915a6901b6cf49239b6d3492c4f1980c3c0f7185961491639218ed7c59051524576d15d24856c55c3085ac21430d7ad71561472c71d61c5b0514f1472871c81c53c5⟩,
  ⟨237,5,[ew784,ew829,ew870,ew892,ew894,ew895],localHints 5 0x4257b6f55e6bca792f21dbb706ccd81adb5968cb8d70acd592ae95a2513f47ccf69ec 0x117820117800b200b334d0c46014052529a4e745460081c94d553b4d0a4600d028424a935⟩,
  ⟨237,5,[ew534,ew784,ew829,ew892,ew894,ew895],localHints 5 0x42a84af6de6bc9790eedd8b706c0d6dad3596a8b8d70ae05bcb3565ac93fe7e0f99ec 0xd681a98a396b71a73a2484355ad72432884a5305410a82310687a22e661800aa5e90a82a⟩,
  ⟨237,5,[ew784,ew827,ew829,ew887,ew892,ew895],decodeHints 0x3d8eddb31ec83d07a11bc968c7b1e43c879308cfd1ec3da7b1e6c25484f3566bdb6e0b35669ec7b07b166b5957eb3564ac93e6eedd89f33d67acf62e33e6d2da09f33e67fcfc1f3596b2d669f3⟩,
  ⟨237,6,[ew784,ew827,ew829,ew892,ew894,ew895],localHints 6 0xacf4123744f88909611c1e79af25e43c277ceeddbbb16ccd6da6b4b68cd05722e35c4b856eacd55ca5d44a804a29412122f450800ff9fb3f47e0f99ed3d87accb99632a64cc798c 0x31b6cbaab2eb6dc6aa87a879f0967aa31cf1c7b878547e1b931c51f1aa9aeda6baaac6db6b46b52eb9451444c2eb1c7acc2021c7c4f55baaa5b159daaacd161db981228921c74a28991c7c9469dada24f268aa6a2f909a8924125cba0714789b897071898862471dc89c24024eacd391289ac925725c41c703709409⟩,
  ⟨237,5,[ew156,ew784,ew829,ew892,ew894,ew895],localHints 5 0x109611bdb792eeddbbb16e0d99b03596b0d1971ae159ab2d28a003f67ccf61eb 0xf479c317042a286759b4eb3d86118452808c6388000a44420a759d4f63b0611850820882⟩,
  ⟨237,6,[ew784,ew829,ew887,ew892,ew894,ew895],localHints 6 0x15c2854838f913a23c237c4f6de6bca792f21e13be776eddd8b706ccd81acb5269ab9171ae25c2b796eacd596b25402514a090917a28404800ff9fb3f47e0f99ed3d87accc997 0x14b14ae7aabb205275039c39308a49df0cf0c3543554515550becb189e75acb1a9e7c9575a514c556da0c35e79a9b26a679d7b17a544974525d45290295c81de0c37881170c35d55de05e78e79755714c1659e396e8459c51544d9453654505b45643085a021430d9a1915515c35c70b70554515714a789297185785⟩,
  ⟨237,6,[ew784,ew829,ew889,ew892,ew894],localHints 6 0x11ea34c6684b08e0f3cd792f21e13bb76eec5b035b6b2d35a32e35c2b816f2cd596b2528a50450861012003fe7ecfd1f83e67b4f61eb 0x3015c19964159965cd30140149f8e14a24104a28e249f41049149b49f04196040e9938ce9934102e08e03131853190413191823130414937de4a089e4a07df4938932c340f9945cf9944109035c331404030360030304131461448348349d7dc49d25a4837c32834c39486479484c4903643⟩,
  ⟨237,7,[ew784,ew829,ew892,ew894,ew895],localHints 6 0x425846f89edbcd792f21e13be776eddd8b706ccd81adb5969ad1971ae15bcb3565ac9574a5d402514a090917a024007fcfd9fa3f07ccf69ec3d666ccd198328644c818d 0x59abda5aeaed5aebe459aada6c8ac86e86e65a8ae35881884c880855f69e55f81414868859caea5acbea5acaeb59cbdc4ac69855cc1855c69a12cc2c49c34c4e22084e23490dc20858a08a5a9ae75e95e55caaca04a69955d81955d69a44a80a41d2074ca8474ca20845d85d00a70a48f88e48f70b44a88a⟩,
  ⟨238,5,[ew364,ew388,ew404,ew405,ew406],localHints 6 0x5b0b5f6bad6cce99700e003fc744e85cd39370cdf5bc37566acc998b2964ac898cb1261ac28ee1da3aa734e59c1 0x11811649559840448421821949265860848820d31910464d1881040524537114d248180104f05a10468f2c11010481c96c72482017c109e0974925dc5024820840c53c31441023c209d08e20839b282202141002240081045245⟩,
  ⟨238,6,[ew364,ew388,ew396,ew403,ew404,ew406],localHints 6 0x4829031fe3f47583700dfbbf37dce89d0b9a726e19beb786eacd599331652c9591319624c35852e55b8ad54c28a5029cd27a43460770ed1d539a72ce099d 0x1341341d74d34d4108d075d4109104d314c16176084d6c574514a1584d760b4454c514c14c24932800530509d71e35c79d742b020934942d25134c2ac208c0a63e69889823c209a0a71459da5821420ea0e275d88d7c37430e90d94d364b5434c30ce0e51e594e9433030c51066841851436831820435010c2086506⟩,
  ⟨238,7,[ew364,ew388,ew396,ew404,ew406],localHints 6 0x20dc16826fcdf73eb744e85cd39370cdf5bc37566acc998b2964ac898cb1261ac296e2d456aabd5029850293d21a3041c770ed1d539a72ce099e 0x2d49643267a43269650147942859c53227a13229dc285785285a052d95182d9a1228550524279d31f95d45f79e4429422425132d59934155144029822826c22a91452a96d72821423c39433e379e32396020378338398339a5142da9962035032831442866c42861452836c31c6081243541343082346546⟩,
  ⟨242,5,[ew226,ew260,ew274,ew286,ew291,ew292],localHints 5 0x3e47c4f45c939071ee19c0b766dad9db2b646c6d81afb596b0c99911fe3e6780ef9d5 0x2cc7320c83117451ec6b0e744a6a560115800628004180020820c8311745d295615518060⟩
]
def nodesBlock26 : Array Node := #[
  ⟨242,5,[ew236,ew260,ew264,ew286,ew291,ew292],decodeHints 0x7a2d91b3b646ead91b33646b2fc1acbe2700d91c0b646b0d61acbe26bcd78eab816c6754eab26644754ea9eb3d2754eab603f0755b6b646cad91f03597c4d65f23f54c2f91c9360b0ed80f01d5⟩,
  ⟨242,6,[ew236,ew260,ew274,ew286,ew291,ew292],localHints 6 0x2ae4ff7eefd5f9be27a6f45c939070ce11c0b766eadb9b3b666c8d8db035f6bcd65ac357664c99912e758cac1562ab5489d130a473e67acf49e73be754d09a0 0x169e6a1b6e89dd59b6d881f89b6e281c61b6e25946285185968a889979e8db6e379e65b6e35956695595968e98c861766a5d961806aa826c2ae186b6da0a1082a024d6493a110960829021d81879050980822c22d964b2c3b5e78d6db35e78f6db2a8a0e5963a8a0b59602490b61826490c618b0b950659b4b110082⟩,
  ⟨242,5,[ew208,ew260,ew274,ew286,ew291,ew292],localHints 5 0x7eafcde8b92720e3dc23816eadb9b3b666c8d8db035f6b2d5d933223d67a4f39d5 0x2ab6adeb62cc63c5cb72cf63d11245c10500052000310001081cb72cf63d91744d2908020⟩,
  ⟨242,5,[ew248,ew260,ew264,ew274,ew291,ew292],decodeHints 0x7a2d91b3b646dad91b2b646b2f81acbf36fed91c0b646aed5dacb846bcd78eab816c6754eab26644754ea9e03be754eab5f3ee755bab646ccd91f83597e6d65fabe448ef91c835fb14d7cf59d5⟩,
  ⟨242,6,[ew248,ew260,ew274,ew286,ew291,ew292],localHints 6 0x2b4d067e6f95f23e27a6f45c939070ce11c0b7f6ecdb9b6b676cad91b1b606bed79acb586aecc9933225ceb81582ac5569d130a473e67a4f39e03be754d21a3 0x159e6a1a6a89dc55a6977e089a6a27df5da6a25535e84d75558a889879d8da6a379b61a6a355462b5185558eb8e95d66095985d7a41a42682aa186a6990a1082a02495452a100950822c22d75cb2c60a50856041650c2602b5f7cc69a31f7ce69a2abacd55536bacb555b0b90f5d702594b61822594b618b4b1cf082⟩,
  ⟨242,6,[ew256,ew260,ew274,ew286,ew291,ew292],localHints 6 0x5728fb195fabe47c4f4dc939070ce11c0b766eadb9b6b666cad91b1b606bed79acb586aecc9912e7560aad522854e898523a2242e7ccf59e93ce780ef9d5 0x15995a9a68c9a655a69781f89a6a281c5da6a25535cc4d755588b89879d8da6a379b61a6a355460c5185558cb8e85d66295985d7a29a00680ae186b6990210003c03d554f3d10240065c51a41005c00250036020e5040600b2699069a4269ab69a3cf9d0555229a4b5d72a9a4e5d71e8a0b618268a0d6183cf490000⟩,
  ⟨242,5,[ew176,ew260,ew274,ew286,ew291,ew292],localHints 5 0x3f57c8f89e8b92720e19c23816eadb5b3b666cad91b035f6bcd65ac3574007fcff1d5 0x2aa6a9ea62884345ca5a8a5348e745d5050c66b0c211a0421a550542c6b1b089a2e9a2400⟩,
  ⟨242,5,[ew196,ew260,ew274,ew286,ew291,ew292],localHints 5 0x7eafcdf2be47c4e19c2381700dfdb23606bed79acb586aec99911eb3d2780ef9d5 0x1309a5ce82ce74cdef831084d94a5d010a80062800418002081ad9a669bae2ba324ca82a0⟩,
  ⟨242,5,[ew260,ew264,ew272,ew286,ew291,ew292],decodeHints 0x7a2d91b3b646ead91b33646b2fc1acbe26dad91f03597c4d65f23f54c2f91b03646eed91ac3586b2f89af35e6c0e19703603aafbdb19d53aac99911d53aa7acf49d53aaf8df21d53aa7fcfc1d5⟩,
  ⟨242,5,[ew260,ew264,ew274,ew282,ew291,ew292],decodeHints 0x7a2d91b3b646ead91f83597e6d65b6b646cad91acbe06b2fcdf23f548ef91afb646ded91abb576b2f89afb8458cd7daf35e3aaf7db19d53aac99911d53aafd1fa9d53aa780ef9d53aa7f8fb9d5⟩,
  ⟨242,6,[ew260,ew264,ew274,ew286,ew291,ew292],localHints 6 0xa4136dfabf37e0f95f23e27c0f4de8b816ecdd5b736d6ced99b2b646c6d81afb59664c99912e75c0aad42a744ca98523a3344485d001f33d67a4f39e03be754d51a935069cd21a1 0x1caa9b2082caa37208129e6c608319e216081271cc6cbf171c3acb11964b6082d96112081171cb70aed71c3f0c2d46d4b1c524920e8a138204e8a1782051c715b2c55c714b2ccd1758c5dc92798b5e1a01aea28ba07c6a061ac19b71a6ec6467061b118c48b3312860461ad18944826d1c600619018d08d350346586⟩,
  ⟨242,5,[ew173,ew260,ew274,ew286,ew291,ew292],localHints 5 0x3f57e6f89e8b92720e19c23816eadb5b3b666cad91b035f6bcd65ac35767ccf59d1d5 0x2aa6a9ea62884345ca5a8a5348e746150540211986898c421a550542e6b1a689a289a2400⟩,
  ⟨242,5,[ew194,ew260,ew274,ew286,ew291],localHints 6 0x15aeb2bf77eafcde9bd1724e41c3384702dd9bab6e6dad9db33656c8d8db035f6bcd65ac357664c99912744447ccf59e93ce780ef9d5 0x70e31094c40e39c21c74e35188d44e39d89d9903d18cf4504078e302200b38a2e224038001e00640519e10040001f0034420df0404404e24e13a08625933934dc4da41969c5534134dd4d845761d5134536e46d30004e449b000⟩,
  ⟨242,6,[ew260,ew270,ew274,ew286,ew291,ew292],localHints 6 0x5349cf1ca213f57e6fc1f3be57a6f45c939070ce11c1b816ecdd5b736d6ced99b2b646c6d81afb5967ccc9933225ceb61632b0548a153a26148e889069f33d67a4f39e03be754d69ac 0x32aeabdc72fadf35c7198e299c7268de65c726bee64e659bd998d98b8609dc72785d25c7273673afbd24ad2d9667c259d964ac3024d05371c4cd4d171cd0d613bd829964d9a631964d9a6cce6939da09c0ac924b1c6c29020af096c555af5023420a80886472281826420a90859c41690c29c20900970175d05c23c2⟩,
  ⟨242,5,[ew182,ew260,ew274,ew286,ew291,ew292],localHints 5 0x1ff3f37c8f89efbd170ce11c1b7f6ecdb5b3b656c8d8db035f6b2d61933223e6780ef9d5 0x28b6ae0b7acf93c9cb62cc63e2294dc15500052000318002081eb7acf63d9084dd3318060⟩,
  ⟨242,6,[ew260,ew272,ew274,ew286,ew291,ew292],localHints 6 0xab93fe31c5a7eafcdf7be57c4f4de8b9070ce11bb3756dcd9db33656c8d8db035f6bcd65ac357664c99912e75c0b19562744c291d069f33d67a4f39e03be754d79a9 0x169a59db6e799e59b6d886089b6e285d61b6e25946275185968a789939939b6ce39c296559a95656589aaa2985d9ad7658600aebbce7d06db3279d05964279ce59606288e6182e288f618b8e8d065909b0a8b69a1b682b420a70935924e74425820a40886072241826020ac08564414a0c264208e0a8be8a0da02382⟩
]
def nodesBlock27 : Array Node := #[
  ⟨242,5,[ew150,ew260,ew274,ew286,ew291,ew292],localHints 5 0x7c8f89e8b92720e19c23816eadb5b3b666cad91b035f6bcd65ac3576a4d41a59d5 0x2aa6a9ea62884345ca5a8a5348e745d5054021198421a069a0d50542c6b1a689a289a2400⟩,
  ⟨242,5,[ew162,ew260,ew274,ew286,ew291],localHints 6 0x15bab63e57c8f89e9bd1724e41c3384702dd9bab6e6dad9db33656c8d8db035f6bcd65ac357664c999127442e7ccf59e93ce780ef9d5 0x70e31088c40e39c89c74e35198d44e39d21d8d03d194f4504231e302200b38a2e224038001e00640519e10040001f0034420df0404404e24e13a08625933934dc4da41969c5534134dd4d845761d5134536e46d30004e449b000⟩,
  ⟨242,6,[ew260,ew274,ew280,ew286,ew291,ew292],localHints 6 0x5449e121226be57c8f89f03d77a6f45c939070ce11c1b816ecdd5b736d6ced99b2b646c6d81afb596a4cc9933225ceb99702b0556a153a26148e85d069f33d67a4f39e03be754d91b1 0x32aeab9c72eadf35c70c8e299c7268de25c7263663aeb924ac24d05371c4cd4d171cd0d613b98cce6539996a182771c9e175a71c9eeb5a39a6ae6a7367be695a31a6a66af2af9cd9da29a68b6a736709c0b0924c1c6c29020ae096c555ae5023420a80889872281829820900970175d05c23c20a90856841690c2682⟩,
  ⟨242,5,[ew153,ew260,ew274,ew286,ew291,ew292],localHints 5 0x3ff7eafcdf13df7a2e19c23836eadb9b3b666c8d8db035f6b2d5d933223d67a4f39d5 0x26b6adeb62cc63d5cb72cf83c91045c14500052000310001081cb72cf63d9174452908020⟩,
  ⟨242,6,[ew260,ew274,ew282,ew286,ew291,ew292],localHints 6 0xad341a37c677eefcdf2be47c4f7de9bd1724e19c23766dcdb5b3b666cad91b1b606bed79acb586aecc9933225ceb81562744c291d069f33d67a4f39e03be754da1aa 0x159649da6a795d55a69739739a68e39c2d54d79d35d55499e7bce80f69a32aa8f5553eaa8e555b8e84f5d761f7a269a89f6d869a895518a94615562aa2a175982d66175e802860e62206288a89839809a0a9b66a5a642b420a70925514a74025420ac0885c720b1825c208e0abbebacdac23820a30856041630c2602⟩,
  ⟨242,7,[ew260,ew274,ew286,ew291,ew292],localHints 6 0x1fabf37caf91f13d37a2e49c8386708e05bb3756dcdb5b3b666cad91b1b606bed79acb586aecc9933225ceac1562854ca98523a3341a7ccf59e93ce780ef9d536a6ccd81ae356698d29a2 0x5ddc2f5f18a2531c253dd8a249fa684eb8a24eba641df8a24ab75b51fc5b51f75d1abc6b4609e64ec8a24ec9e31608a246c75c520d1c52075d12cd2c4727de4a0d5e4a07df0f2d72548888573aaa5738a1548a88588c4859a75951ac58088748408b4848e7cd48eb4c0487c8408b8844b80a44bb89008808⟩,
  ⟨244,8,[ew615,ew813,ew866,ew903,ew923,ew938,ew939],localHints 7 0xbd5776dfd98b2f65acad24a470da14c1b83304dfabf37dcf89edbc9744e7dcc393724e41c638a6fadc1b235965cc9d8cb18624c1581301600bfd7f2fd5f4bd579af05d2b8d70acd596b25259f33de7b0f39e33c2770ed1d83ac754e69cb39271ce29c3 0x8651b9488d95b588d9baa8651594841da0788c95b188c9a29821d587861d407869ca26869d411861ca07800958288b9d2c88b95ab8009d02860918286e4a1486e51a38608a02820878e84f438784f478982083877e1158488bdbad88bd5ab7e11b848610a128655c128654a148611c04821060b84f038784f0608821038736541003611c8036101023655c952e29b8a88cd5ab88cdbb02e295ab8628a1386591938658a1486291a382583868429d8684283878259d9634281013441e8134401023429e8a32282033235e037c342047c29e0a36755ab3681bb736815ab3685bb7370d1a3366ca1436611a33670a14367cd9f36783873678d9e367c387371cda436881023718da536882043714d853688505⟩,
  ⟨244,8,[ew813,ew818,ew866,ew903,ew923,ew938,ew939],localHints 7 0x2f5deabd37a2a6529a4948a19c1b83304df9bee7c4f6de4ba273ee61c9b92718e11beb796e0d91afb5965cc9d8c316624c3982b02602c017fafa5ecbd57a2f35e2bc1762e95c6b8566acb59292cfb9f33de79cf19e13b8760eb1d539a72ce49c7 0x8845c118add6b68addc2b88456918615a858acd6b28acdaaa84156858815405889c8a6889d40e88148857e956ac8ab9d2c8ab96ad7e95d2588b91a288948a288951a388b8891849458b86a428586a458b84942857a096828ac1c2f8ac16ad7a09c02880888f8849c8f88488918809c82840848886f028586f048684082857e492a47e09f8238092823848e122a5dc388a7d6ad8a7dc382a816ad8911cb988588918859cb98910891847858b8674285867458b84782853870e0038852807e641027f0491238701023870912281dc078ad16ad8ad1c317c1d6ad881c890884d190884c891881d1a3844c284861dd84861c285844dd93341cd07343128c7e31f8d7e1d287301c1013029e018028102801de07341cd033430d037e30c8c7e1cd87⟩,
  ⟨244,9,[ew641,ew813,ew866,ew903,ew923,ew938,ew939],localHints 7 0x14a293d26a4b4920cc137eefd5f9bee7c4f6de4ba273ee61c9b92718e11beb796e0d91afb59664cb993b19630c49873055fcbf17daf95e8bcd792f15e0bbd772ed5d6ba5742e159ab2546a4b468820f99f13de7b0f19e13b8768ec1d63aa734e59c938e70cdc1b7 0x925e01794fdabe94fe033925da979021e8894edaba94edeb28e21a88922180892b8bad92b98149220b888c0dab494da23494d9ab5240e203920d52992acba992ad52a920cb838e0c78e90c440890c478a8e0c4083615a8594e203794e1ab536160059214b9692620969260b9792160858e1468c912040891206898e1440836601828c161028c141833662118342e00b94f1ab594f2039322dab5922cb9792bd52a92bcb97922d52a8f0c407902e287902c4088f0e2c5342c1838c455908c44183322d58b4489104468c285462d18b2a81ab544920409485ab5449e040932552a447cb97927d52a4524b978e762c54494408907a2c5449840826055ab44701838c715ab4400183468d1ac46a0285468d18646a0586⟩,
  ⟨244,8,[ew762,ew813,ew866,ew903,ew923,ew938,ew939],localHints 7 0x2ef5ddbb976ee4d239e937a6ec3485306609bf57e6fb9f13db792e89cfb98726e41c53866fadedb83646c0d6597327632c618b312620c157f2fd5f8bed7d2f65eabd179af25e0ba974ae359ab2d259f33de7b0f39e33b8768eb1d539a72ce39c5 0x883db0f8ad55b48ad5b29883d58f86159858ac55b08ac59a88415585881530588947a4889530d881478578055818ab9cad8ab95ab7805c81880500188e078f88e10208804781840458a86ec28586ec5868404285808d5aa8ab1b2a8ab15ab808db2388b078f888db9f888c78f88b1bac848c408869c285869c408848c28578f0081788dc21328c0813265c38221db078ac95ab8ac9b2f7a1d5ab881c78e884100e884078f881d0208440284861dd04861c2858441d102e1c0802e31d807830081781dd872a1ca872a251897c25f097c1d1872475cb98a515ab8a51cb924755ab891078f884d020884c78f8871020846c40886682858668408846c285785808178fdc3832640813265c223264c8232791822a584832a6038379044897c58387⟩,
  ⟨244,9,[ew675,ew813,ew866,ew903,ew923,ew938,ew939],localHints 7 0x53aa734e29bd2395311614419826fd5f9bee7c4f6de4ba273ee61c9b90714e19beb7b6e0d91b035965cc9d8cb18624c1580b005febe17aaf45e4bc5782ef5dcbb575ae95d0b8d70acd596b254824b46e828f79ec3ce798f19e13b8768ec1d63aa734e59c738a70cdd1b7 0x966201898fdabe98fe0339661a989421e8898edaba98edeb29221a88962180896bcc2e96bd8149620c083c11a8498e21b798e1ab53c1218496115849708c1897095ab9610c0492108909528408952888a92104089015ab498da03498d9ab524160059614c1696660969664c189616085921468c94c440894c468992144083c642023c161023c142043c66119382e00b98f1ab598f2039362dab5962cc1796695979668c18962d5ab9268407942e207942c408926a21a4a952833c782043c2cd8b382c285903d68e903c285362d68b2a89ab54aa6040988dab54a9a040972d5ab4a84c1896855ab4b2cc18927e2c54a9c40894822c54aa04083d18dac4aa820426056ad4a9028590756ad4a002853d1cf064aa8586⟩,
  ⟨244,8,[ew760,ew813,ew866,ew903,ew923,ew938,ew939],localHints 7 0xbc778af0de0ae744287d0e86b08e0dc19806ffdfabf37dcf89edbcd744e7dcc39371ae29c3384706df5bdb706d8d91afb5965cc9d8c31261cc157f2fd5f8bed7d2f95f0bd179af15e0bb5762ea5d2b8d66acb4967bcf61e33b8768eb1d539a72ce39c5 0x7e35b8d7ed9fb57ed9ba87e34a0d7e15f057ec9bb17ec9f267e15b858e152058e8c6a28e8d20b8e146857e05b817eb1fae7eb1ba77e04a018e0501f8e8469f8e850208e046818a045098c942858c945068a042853a74ea93ab5ba93ab4ead3a75bb78eb468d8eedc3a8eec68d8eb5c2d8ab44088cd02858cd04088ab428586f408188b5cab88b408186f5cb92e0db832ecdf2f84cdbb0840df038e0c68c8e3900c8e3868d8e0d0038a0c2848c1de048c1c2858a0de031e1c080880d080880c081801d0872a1ca872a0d683820e083821d6873a74e9d3a75bb73a74eaa3a75baa8f1c68d8e4dc388e4c68d8e71c388a6c4088c682858c684088a6c2852044081884962c8848081206562c3a74e823a796822a5818384603877e601838258387⟩,
  ⟨244,8,[ew794,ew813,ew866,ew903,ew923,ew938,ew939],localHints 7 0x2f75edbd977eba514a2321e2342983304e013f37dcf89edbcc744e7dcc39371ae31c33846fade5ba3706c8d81acb2e64ec6589305604c05802ff5f4be57c2f65eabc5782ec5d6ba974ae35c2b3565ac94967bcf19e13b8760eb1d539a72ce49c7 0x7a39b8e7ad9eb57ad9ba87a38b0e7a15d057ac9bb17ac9d277a15b858a152858a907238a9128b8a147057cf9baa7cb1d2a3eb1bb73e7dd3a8ab10a18ae470e8ae50a18ab070e86b050a88d028588d050a86b02857a09d027ab5bae7ab5d297a09b828a0870c8a3dc0c8a3c70e8a09c028608488889828588984868608285823d60f8209e028209602823de0f320db8332cdd2f80cdbb0800dd038a0c70d8a4108d8a4070e8a0d083860c284881dd84881c285860dd832e1cb872e0d603820e0837a1d607221c101840d101840c1027e1d1077a69bb77c79d3a3e7dbab3e7dd2b8b150a18a5470e8a550a18b1470e867450a8870285887050a86742853e7cf803e816002848102285078f284c102286c78f2e5c1837c783877a781837a60387⟩,
  ⟨244,8,[ew696,ew813,ew839,ew866,ew903,ew923,ew938,ew939],localHints 7 0x17cec257eafb5f2bdd7aaf35debb575ae95ce955159bf23e434598b115e2a4538a5146284398710ba14c1b833059fabf37dcfb1f23e27b8f6de93a273ee61c6b7d6e0d91acb2e64ec49863025f4be1792f15dabad74ae85c6b8566acb59293125a2d3de7b0f19e13b8768ec1d63aa734e59c7 0x8af22b1eaa58bd191784423c089d7a64ef51045e10221088089f40846842211eaf5cc5eae62bd7bd78f289e3cc48916278f51224588b14d42046a2c331081093c24b57ab5af54925e4a8911e4980f24448d160c090910d020468242920810946251d8b1972cebd78627af5e65e9998bd7d23c7a5112328f1ea2448c86d2268409247499c102458c02831010e381a0480b76e95c2f5e09c0204448133c409912208f020410187660c38408099820ec43826a08131041da870e483826808112041da070e543822808115041e08770e12405e928b2650089176c99372245cb366f820474cd9bf08123b56b098b12ed5ab762c633468dc9122cd1a442448db736dcd1a1cdc6449871c385100102⟩,
  ⟨244,9,[ew696,ew813,ew866,ew903,ew923,ew938,ew939],localHints 7 0x2bbd76aeb5d2b9c1982cfd5f9bee7c4f6dd139f730e35c638a70ce11beb746e0db1b23606bed6597327632c618930e60ac1181b015fcbe57c2f25e2bc177aee5dabad74ae85c6b8566acb59292cf79ec3c6784ee1da3b0758ea9cd396724e39c53866f8de9bc 0x405601540fd03e40fe0334054f954028f8a40f203b40f1031402a00a922970a92b4aac92b57129228a8a401600540d903840da0324014f8592154a892a8aa892a94a99214a858e1489090bc50a90bc88c8e1450a401cf8740de03940dd034401e007921ca93925a0939258a95921e0878e1c78e90c050a90c078b8e1c50a8a582838c1e1038c1c285045a11642850ba448a04044211089220a94925d494925ca9592214888e205099036209903450a8e2220832342848c215048c20285303550d32343868a215868a20387303558d4489135449e03543261c3429ca95427a1c34284a954272244429450a4276244429850a4205b364290285426db3642842854201bb742843874269bb7428c387448913d449c408⟩,
  ⟨244,8,[ew813,ew866,ew876,ew903,ew923,ew938,ew939],localHints 7 0x2e05bfb7d6f6ca4de94127e14c1b83305a09bf57e6fb9f13db792e7dcc392720e31c537d6e0d91acb2e64ec658c31260abe97caf85eebd97aaf45e6bc1772e95c2b3564a4b4007f4fc1f73de7b0f19e13b8768ec1d639a72ce39c3 0x804991282c543082c592780494127e1178482b942d82b97a67c114048011284809092380912908010904760540182adaa982ad4287605a81800500180d091280d102080049017c0458a7ee42047ee45867c0420428714288275ab582754282871ab581009128059b3680589128101b367c542047e6dbb77e6c2047c55bb732640813265ca176680817661cb9740940282b192a82b142874099028008911804d991804c91280099827c084887ee02047ee04857c08204764c0807609a003c080813c4da132ee0c222e08d027808c0276e1eb8280d90383054288305932280d403800c91281010208100912800d0037c0c2047e3db8e7e3c2047c0db833264081320dc83760c08176edc8c3c78f073c0cf832e5c1022e0dc03780c10278f1c0d⟩
]
def nodesBlock28 : Array Node := #[
  ⟨244,8,[ew813,ew839,ew866,ew876,ew903,ew923,ew938,ew939],localHints 7 0x5c0b7f6faded99b0760a5049f8b315229c528a31421cc3886f0da1942b85306e0cc16826fd5f9bee7d8f91f13dc7b6f25cfb986fadc1b235965cc9d8930c60abe97a2ed5d8b8566ac949892d18a003fa7bcf61e33c2770ed1d83ac734e59c7 0x8a82294fa34aa0f113e441a20684fa04288e833e0c19c066c89a3670703220de9f3ea95a7547cf9356ae19932a88915464cc3224550a12bc1835e282aa060da1f3ee95ab6a7cfb956ae19122e162c70448c358b1b0306dd6ad660c1b65ab592a54fd7af80a953d5ebc91f3e994244c7cf92504a191204949024448c352a49080eb81835c20212060c916245952a2c58c2e7cb891424499125c5170f3e7cb285110f9f2ca14433264b11230cc992c448c12c34b030708b302c0c1bd2c00b2a00c4b152cecbbd2c04b120209402887cfc450a011f04088918664cc32244119040818318b458c060c12d04f552a04bc1025409eaf5e58b0604ec13c244812e040890278b97162c581310458b16⟩,
  ⟨244,8,[ew813,ew839,ew866,ew903,ew929,ew938,ew939],localHints 6 0x1732e5dcaa953ca5c4b796d15a2ac518570a60dc19826fd5f9bee7d8f91f13dc7b6e89cfb98726df5b834366acb993b12618c017d2ec5c6b8566acb592930f79ec3c6784ee1da3b0758ea9cd 0xd4d90dda169fda1919d4d68db02682d9d91cd9d69ab02902d42502d56355d56514d42342c3069ada69e3da669ac109e7d75514d6634dd66514d7534dba6248baa082b2a244b26082bce69ada2920da269abce90ed7534bd4e94bd4e34dd75965b4e1c6b69082b291c3b0e08244e44e4519a645145344a69a45192447669a45192447551445134d47551445134d46c452bb1082473457bb1997472458bb138e280900d9e69ad9e91bd00680d4034cd4f50cd4f34dd40500b0f081b00a01b00082b0fa0fc05985c00a80c00980c05a85bc5385bc0a40bc0380bc5a45445445440d00440ac0445445⟩,
  ⟨244,8,[ew601,ew813,ew839,ew866,ew903,ew938,ew939],localHints 6 0xbe17bef2549a9151e7b4f59e31462842e85306e0cc16826fd5f9bee7d8f91f13dc7b6e89cfb98726df5b836465cc9d8930c600bfd7d2ec5c6b8566acb592a2125a313de7b0f19e13b8768ec1d63aa734e59c7 0xe91a11ee57a3ee5a1de91791df779eeeaae7eea79edd4aebeba659eaa451eaa659eba451d9279eee6a24ee679ed92a12eba44fe92a4fe92451ebaa69552552555aaa55555854e79e555a2857b79e555a2857a65955545157a659555451578540d57a80573541d57481c02a02ee279eee2a1fe42782e82450e93650e93451e82642dc7a87dc2bc2dc2a82dc7bc7d87487d82b82d82482d87b87547547542e42542302547547c44ac4ee17a0ee1adcc44784e84b04e9b45ae9bb0de84444c44bc4c4ba8ad4bbc6d44a84c44b84c49488d09b85d04484555c96d445c4c6d1c3c44083c441c4c6d082⟩,
  ⟨244,8,[ew813,ew839,ew866,ew902,ew923,ew938,ew939],localHints 7 0x1636c658bb0345e7a48f91d2262a45385306e0cc137eafcdf83e47c4f71edbd2784f05e03be76ae89d0b9f736e61c9b846fadc1b63646bed659ab2e64ec618930e602bb5762eb5c6b8566acb59292cf19e13b8760eb1d539a71ce29c3 0x7235a0d72bdcad72bda1e7235c0d7215a057291ca27291a1c7215c058414d0584606978460d0a841468578f1e1f7ccda1f70fd9317ccc68d70cd9327ce068d70cd4a87cdc28570dd4a57ccc2857239a0e72c1cae72c1a2c7239c0e850868b843990b843868d8509932803848882d828582d848680382857c39c0e70e19b370e08107c3998e7209c02784da34724dc9d7c09a028408a9476586948458a9576086828008882766c285826c89976082857c09c02784d9a0724dc937c0998224f49007c08700720dc037299a237299ca1720da03840c68c843ca8c843c68d840ca83800c284821da84821c285800da837c0d98370adbaa70ad9a77c0db83741c707740db03740c703741db07761c101220cb01220c102761cb07⟩,
  ⟨244,9,[ew813,ew839,ew866,ew903,ew923,ew938,ew939],localHints 7 0x54b9e7152294518a10ca14c1b83304dfabf37dcfb1f23e27b8f6de4ba273ee61c9b7d6e0d91acb2e64ec4986305602c017fafe5f4bd1792f15e0bbd772ed5d6ba171ae159ab2d64a4c4967bcf61e33c2770ed1d83ac754e69cb39071ce31c4384700df1b7 0x8a5dd978ce18368ce1daf8a5d817882da8b8ccd8328ccdaae862d80b8a2d68b8ab0bab8ab16938a2cb8b38718308cf5f3a8cf5830381df3e8b1552a8af4b978af552a8b14b9786f4911890458b890490d86f458b36618308ce5db78ce58303661d988b14b958a61e158a60b978b15e3c866080f890058b890080c866058b3860d983871ebd468d1a92881830469ddbb8c858304691dbb8b1552a467cb978a7d52a4714b97867429d469458b887821e469858b3920d8646a1e86391ce0846a0c080225d898cd18308cd1db184258098a24b968a655168a64b978a25509862458a8839f8a883858b8625f893839e8e38260893825e89383a08e3638c0e36260093624c09363a00e463800e8424d090624109463910e⟩,
  ⟨244,8,[ew813,ew866,ew882,ew903,ew923,ew938,ew939],localHints 7 0x2e2dc4b8770abc50f9a328614423832fd5f9bee7caf89edbae758e91cfb98724e31c53846fadd1b836c6c8d81afb5965cc9d8cb18624c3982afe5f2be17baf65eabd179af15e0bb976aec5d2b8566ac94967bcf61e33c2768ec1d639a72ce39c3 0x7c35c0d7cd9f357cd9c297c34a0d7c11e047cc5c307cc5e277c11c048a112048a8c6a28a8d20b8a106847c05c017cb1f2d7cb1c287c04a018a04f9e8a8069e8a80f9f8a0468186045098894204889450686042043469c2b346de2b826dc383469e3c8b1468d8a4cf9f8a4c68d8b14f9f86482048865ebd88642048649ebd1e5c081844502084600811e410203808e0238bdc2e38bce2a3809c028a0868c8a39c8c8a3868d8a09c8286084078898204889840586082047e380808409d0084080817e39d0e2a84b218208d828008b027c84da13469c3834d1e3c82d1c328305e328ad068d8adcf9f8adc68d8ad0f9f86dc20488d1db388d020486dddb71ed0081850902085080811ed10203870e0338d0e832a541022ad10a180d010281010a1⟩,
  ⟨244,8,[ew550,ew813,ew866,ew903,ew923,ew938,ew939],localHints 7 0x2f3de6bcb602a651291506609c027e6fb9f23e27b8f6de63a273ee6dcc393720e11beb796e8dc1b23606b2cb993b19624c1581301600bfd7f2fa5ecbd578af05d8ba5742e35c2b3565ac94967bcf19e13b8760eb1d539a72ce49c7 0x7a39b0e7ad1eb27ad1b267a38a8e7a15c857abdb2d7abdca57a15b0582151858288721828918b82147057cf9b287ca9ca83aa9b363a75cb982a8f9f82e070e82e0f9f82a870e7ea850a80c428580c450a7ea82853209c8232d5b3332d5ca73209b02820870c823db8c823c70e8209b827e08488809028580904867e082857a3d50f7609d823009502303cc0f7a0db037ac1cae7ac1b2c7a0dc83820c70d8240f8d824070e820cf837e0c284801dd04801c2857e0dd03761d587760d503760d583761d507781c101780d001780c102781d0077af5b367c71cb93a75b293a75ca98304f9f825070e8250f9f830470e7e6c50a8068285806850a7e6c2853a74e803a795007a701027af478f30601027c7078f264418326583872648183265c387⟩,
  ⟨244,9,[ew813,ew864,ew866,ew903,ew923,ew938,ew939],localHints 7 0x12364648b91521611c197eafcdf73ec7d6f89d73ad744e7dcdb98726e19c237d6e8d91b035f6b2cb993b19630c4987305608c0d80afe5e4bc5782ef5dcbb575ae85c6b8566acb59292d051ef3d878cf09dc3b4760eb1d539c734e61cb39271ce29c3 0x3e55e953ee8fbb3ee9ebd3e54f153e260893ed9eb43eda0ae3e25e898c255898ca8aa98ca95928c24a893e09e823ec4fbc3ec5ebd3e08f028c093258c9caa58c9d3268c08a82880880f8ab04898ab080b880848940110044081ebd408102f8c10a938c59f138c58a958c11f04881070d8ab44898ab470a881048932581008611f8086101023259f96407d0304091eb04119d3a4090a954075d3a4080a95406dc3840884894071c38408c489401d8b1408410240698b14080102407d03240902043e19e863ede0b53eddeb33e1a0868c18a948c5d3148c5ca958c1930688184888a320088a30489881a006223010186193818618102843138c323020332194033218204323140c401900640e4c3940e42b94019006⟩,
  ⟨244,8,[ew813,ew866,ew903,ew910,ew923,ew938,ew939],localHints 7 0x5c8b8f71ae0d7f9a734a55419826fddfabf37dcf89edbc277eec5cfb98720e31c53866fadd1b836c6c8d81afb5965cc9d8cb18624c3982b02602be57c2f75ecbd57a2f35e2bc1772ea5d2b8566ac94967bcf61e33c2768ec1d639a72ce39c3 0x7a35b8d7ad9eb57ad9ba97a3498d7a11d847ac5bb07ac5da77a11b848811204888c6a2888d20b88106847e6dbab3269dab8069bb7326ddbb891068d8848f9f884868d8910f9f84442048661e3c86602048445e3c7e05b817ebddad38bdba83805d818804f9e888069e8880f9f880468184045098694204869450684042042c80b207e04d817a04b817a80da07a09d827ab1bae7ab1daa7a09b82880868c8839c0c883868d8809c0284084078698204869840584082048284aa11e08a028208a821e848217c380807c09c807c080817c39c8e3265bb732d1dbb80d1bb28101db288d068d88e8f9f88e868d88d0f9f84e820486d1e3386d020484e9e3c3870e0338d0e832c580812cd10207ad00817cf90201ed010283050a183041021ed10a1⟩,
  ⟨244,8,[ew380,ew813,ew866,ew903,ew923,ew938,ew939],localHints 7 0xbb5766ec516a273d244c1982700dffbf57e6fb9f63e27b6f35d139f736e61c9b9270ce11c1b7d6f6dc1b63646bed6597327630c4987305604c057f2fd5f8bed7d2f45e6bc5782ea5d2b8d66acb4967bcf61e33b8768eb1d539a72ce39c5 0x7c35b0d7cd1f337cd1b267c3490d7c15d857cc1b2e7cc1da47c15b05861510586846a0868510b86146858005b0180e1db536e1b253605d818604f1d867c69d867cf1e86046818204509848c285848c50682042853265da732adb2732addbb3265b3686ac68d86e9bb986e868d86adbab82ac40884c828584c840882ac2857efc0817cadc292aac0812a55c387c0db037cc5daf7cc5b2d7c0dd83860c68c8638f0c863868d860cf03820c284841de04841c285820de037e1c0807e0cf807e0c0817e1cf877a1d6077a0d5837a0d6037a1d5873269dbb3265b363265da88069b28870c68d8645bb7864468d8661bb7825c40884582858458408825c2857c680817cf9c382a540818069c2a366cd8236715822050183204c387203c1832050387⟩,
  ⟨244,9,[ew813,ew866,ew902,ew903,ew923,ew938,ew939],localHints 7 0x124a48c909132220cc137e6f89ee3db7a4f09e03a273ee6dcc39370ce11beb706d8d91b035f6b2cb993b19630c4987305608c0d813015fcbe57c2f25e2bc177aee5dabad742e35c2b3565ac9496820f79ec3c6784ee1da3b0758ea9d13a0734e59c939071ce29c3 0x405a2164109040410a2344058f96402a20a40ed03940ee2324028f8a942978a94b8b2d94b97939428b0a480920248922444a952b3940952994acb2994ad52a9408b02900889092c050a92c088c900850a48912354aa22353f2a1c34aa0b163e7a1c34a7cb163e71ebd4a9850a3e75ebd4a9c50a48912364aa0102401620540dd04140de23f4014f859414b14945e194945cb169416185901478e92c450a92c478b901450a365c1003614d803614102365c1974a14f853edc4373edcd374a151854018f8640f223a40f1038401a2069418b1594615159460b16941950690185099236289923450a901a286363410136195813618102363558d4a190863ef8cbe3ef83be4a1910624342848e196048e182858c3560d⟩,
  ⟨244,10,[ew813,ew866,ew903,ew923,ew938,ew939],localHints 6 0x20cc137eafcdf73e27b6f25d139f730e4dc33846fadedbcb706c8d81afb5965cc9d8cb18624c39792f05debb976aeb5d0b8d70acd596b25259ef3d878cf09dc3b4760eb1d53a473ce69cb394724e39c53866fcdd9b9 0x818e58878bf7878e6c818bd87cdd8d874bf3874dab78dbcd80da0d827626827a1580d60d745bed870f2d870bef2c5f058058e28246228248e38056057855137e934d7e950f78534d708bee871e6e871bef288e48808616819e96819618808e887884917ea34d7ea48e78834d719143748ec37481451d9ed9089e49875bef875e726c9bc980961781a8d781a6188098c978934c7d0f4c7d034d789f490501447499047491456d09100102067099467092086d0950⟩
]

def nodesGet (i : Nat) : Option Node :=
  if i < 224 then
    if i < 112 then
      if i < 48 then
        if i < 16 then
          nodesBlock0[(i-0)]?
        else
          if i < 32 then
            nodesBlock1[(i-16)]?
          else
            nodesBlock2[(i-32)]?
      else
        if i < 80 then
          if i < 64 then
            nodesBlock3[(i-48)]?
          else
            nodesBlock4[(i-64)]?
        else
          if i < 96 then
            nodesBlock5[(i-80)]?
          else
            nodesBlock6[(i-96)]?
    else
      if i < 160 then
        if i < 128 then
          nodesBlock7[(i-112)]?
        else
          if i < 144 then
            nodesBlock8[(i-128)]?
          else
            nodesBlock9[(i-144)]?
      else
        if i < 192 then
          if i < 176 then
            nodesBlock10[(i-160)]?
          else
            nodesBlock11[(i-176)]?
        else
          if i < 208 then
            nodesBlock12[(i-192)]?
          else
            nodesBlock13[(i-208)]?
  else
    if i < 336 then
      if i < 272 then
        if i < 240 then
          nodesBlock14[(i-224)]?
        else
          if i < 256 then
            nodesBlock15[(i-240)]?
          else
            nodesBlock16[(i-256)]?
      else
        if i < 304 then
          if i < 288 then
            nodesBlock17[(i-272)]?
          else
            nodesBlock18[(i-288)]?
        else
          if i < 320 then
            nodesBlock19[(i-304)]?
          else
            nodesBlock20[(i-320)]?
    else
      if i < 400 then
        if i < 368 then
          if i < 352 then
            nodesBlock21[(i-336)]?
          else
            nodesBlock22[(i-352)]?
        else
          if i < 384 then
            nodesBlock23[(i-368)]?
          else
            nodesBlock24[(i-384)]?
      else
        if i < 432 then
          if i < 416 then
            nodesBlock25[(i-400)]?
          else
            nodesBlock26[(i-416)]?
        else
          if i < 448 then
            nodesBlock27[(i-432)]?
          else
            nodesBlock28[(i-448)]?

def fastViews : QFast.Table View := ⟨245,viewsGet⟩
def fastNodes : QFast.Table Node := ⟨460,nodesGet⟩

def aliasMap1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,12,0,0,0,14,0,0,0,0,0,0,0,0,0,0,0,28,0,0,0,30,0,0,0,0,0,0,0,0,0,0,0,44,0,0,0,46,0,0,0,0,0,0,0,0,0,0,0,60,0,0,0,62,0]
def aliasMap2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,24,0,0,0,26,0,0,0,0,0,0,0,0,0,0,0,28,0,0,0,30,0,0,0,0,0,0,0,0,0,0,0,56,0,0,0,58,0,0,0,0,0,0,0,0,0,0,0,60,0,0,0,62,0]
def aliasMap3 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,40,0,0,0,42,0,0,0,0,0,0,0,0,0,0,0,44,0,0,0,46,0,0,0,0,0,0,0,0,0,0,0,56,0,0,0,58,0,0,0,0,0,0,0,0,0,0,0,60,0,0,0,62,0]
def aliasMap4 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,48,0,0,0,50,0,0,0,0,0,0,0,0,0,0,0,52,0,0,0,54,0,0,0,0,0,0,0,0,0,0,0,56,0,0,0,58,0,0,0,0,0,0,0,0,0,0,0,60,0,0,0,62,0]
def aliasMap5 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,33,0,0,0,35,0,0,0,0,0,0,0,0,0,0,0,37,0,0,0,39,0,0,0,0,0,0,0,0,0,0,0,49,0,0,0,51,0,0,0,0,0,0,0,0,0,0,0,53,0,0,0,55,0]
def aliasMap6 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,20,0,0,0,21,0,0,0,0,0,0,0,0,0,0,0,28,0,0,0,29,0,0,0,0,0,0,0,0,0,0,0,52,0,0,0,53,0,0,0,0,0,0,0,0,0,0,0,60,0,0,0,61,0]
def aliasMap7 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,36,0,0,0,37,0,0,0,0,0,0,0,0,0,0,0,44,0,0,0,45,0,0,0,0,0,0,0,0,0,0,0,52,0,0,0,53,0,0,0,0,0,0,0,0,0,0,0,60,0,0,0,61,0]
def aliasMap8 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,48,0,0,0,49,0,0,0,0,0,0,0,0,0,0,0,52,0,0,0,53,0,0,0,0,0,0,0,0,0,0,0,56,0,0,0,57,0,0,0,0,0,0,0,0,0,0,0,60,0,0,0,61,0]
def aliasMap9 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,34,0,0,0,35,0,0,0,0,0,0,0,0,0,0,0,42,0,0,0,43,0,0,0,0,0,0,0,0,0,0,0,50,0,0,0,51,0,0,0,0,0,0,0,0,0,0,0,58,0,0,0,59,0]
def aliasMap10 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,2,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,18,0,0,0,19,0,0,0,0,0,0,0,0,0,0,0,22,0,0,0,23,0]
def aliasMap11 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,48,0,0,0,49,0,0,0,0,0,0,0,0,0,0,0,50,0,0,0,51,0,0,0,0,0,0,0,0,0,0,0,56,0,0,0,57,0,0,0,0,0,0,0,0,0,0,0,58,0,0,0,59,0]
def aliasMap12 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,48,0,0,0,49,0,0,0,0,0,0,0,0,0,0,0,50,0,0,0,51,0,0,0,0,0,0,0,0,0,0,0,52,0,0,0,53,0,0,0,0,0,0,0,0,0,0,0,54,0,0,0,55,0]
def aliasMap13 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,10,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,26,0,0,0,22,0,0,0,0,0,0,0,0,0,0,0,42,0,0,0,38,0,0,0,0,0,0,0,0,0,0,0,58,0,0,0,54,0]
def aliasMap14 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,2,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,26,0,0,0,30,0,0,0,0,0,0,0,0,0,0,0,34,0,0,0,38,0,0,0,0,0,0,0,0,0,0,0,58,0,0,0,62,0]
def aliasMap15 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,12,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,28,0,0,0,22,0,0,0,0,0,0,0,0,0,0,0,44,0,0,0,38,0,0,0,0,0,0,0,0,0,0,0,60,0,0,0,54,0]
def aliasMap16 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,16,0,0,0,18,0,0,0,0,0,0,0,0,0,0,0,20,0,0,0,22,0,0,0,0,0,0,0,0,0,0,0,56,0,0,0,58,0,0,0,0,0,0,0,0,0,0,0,60,0,0,0,62,0]
def aliasMap17 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,16,0,0,0,17,0,0,0,0,0,0,0,0,0,0,0,24,0,0,0,25,0,0,0,0,0,0,0,0,0,0,0,52,0,0,0,53,0,0,0,0,0,0,0,0,0,0,0,60,0,0,0,61,0]
def aliasMap18 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,27,0,0,0,19,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,58,0,0,0,50,0,0,0,0,0,0,0,0,0,0,0,42,0,0,0,34,0]
def aliasMap19 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,2,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,50,0,0,0,51,0,0,0,0,0,0,0,0,0,0,0,58,0,0,0,59,0]
def aliasMap20 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,2,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,42,0,0,0,43,0,0,0,0,0,0,0,0,0,0,0,46,0,0,0,47,0]
def aliasMap21 : Array Nat := #[0,0,0,10,0,0,34,0,0,0,0,11,0,0,35,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14,0,0,38,0,0,0,0,15,0,0,39,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap22 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,2,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,14,0,0,0,15,0,0,0,0,0,0,0,0,0,0,0,18,0,0,0,19,0,0,0,0,0,0,0,0,0,0,0,30,0,0,0,31,0]
def aliasMap23 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,27,0,0,0,25,0,0,0,0,0,0,0,0,0,0,0,19,0,0,0,17,0,0,0,0,0,0,0,0,0,0,0,58,0,0,0,56,0,0,0,0,0,0,0,0,0,0,0,50,0,0,0,48,0]
def aliasMap24 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,16,0,0,0,17,0,0,0,0,0,0,0,0,0,0,0,18,0,0,0,19,0,0,0,0,0,0,0,0,0,0,0,56,0,0,0,57,0,0,0,0,0,0,0,0,0,0,0,58,0,0,0,59,0]
def aliasMap25 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,5,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,21,0,0,0,22,0,0,0,0,0,0,0,0,0,0,0,37,0,0,0,38,0,0,0,0,0,0,0,0,0,0,0,53,0,0,0,54,0]
def aliasMap26 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,4,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,21,0,0,0,23,0,0,0,0,0,0,0,0,0,0,0,36,0,0,0,38,0,0,0,0,0,0,0,0,0,0,0,53,0,0,0,55,0]
def aliasMap27 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,4,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,20,0,0,0,22,0,0,0,0,0,0,0,0,0,0,0,37,0,0,0,39,0,0,0,0,0,0,0,0,0,0,0,53,0,0,0,55,0]
def aliasMap28 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,20,0,0,0,21,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,52,0,0,0,53,0,0,0,0,0,0,0,0,0,0,0,38,0,0,0,39,0]
def aliasMap29 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,23,0,0,0,22,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,53,0,0,0,52,0,0,0,0,0,0,0,0,0,0,0,37,0,0,0,36,0]
def aliasMap30 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,4,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,52,0,0,0,53,0,0,0,0,0,0,0,0,0,0,0,54,0,0,0,55,0]
def aliasMap31 : Array Nat := #[0,0,0,5,0,0,6,0,0,0,0,13,0,0,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,37,0,0,38,0,0,0,0,45,0,0,46,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap32 : Array Nat := #[0,0,0,12,0,0,36,0,0,0,0,13,0,0,37,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14,0,0,38,0,0,0,0,15,0,0,39,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap33 : Array Nat := #[0,0,0,5,0,0,6,0,0,0,0,13,0,0,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,21,0,0,22,0,0,0,0,29,0,0,30,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap34 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,23,0,0,0,22,0,0,0,0,0,0,0,0,0,0,0,19,0,0,0,18,0,0,0,0,0,0,0,0,0,0,0,53,0,0,0,52,0,0,0,0,0,0,0,0,0,0,0,49,0,0,0,48,0]
def aliasMap35 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,16,0,0,0,17,0,0,0,0,0,0,0,0,0,0,0,18,0,0,0,19,0,0,0,0,0,0,0,0,0,0,0,52,0,0,0,53,0,0,0,0,0,0,0,0,0,0,0,54,0,0,0,55,0]
def aliasMap36 : Array Nat := #[0,0,0,34,0,0,33,0,0,0,0,38,0,0,37,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,42,0,0,41,0,0,0,0,46,0,0,45,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap37 : Array Nat := #[0,0,0,40,0,0,34,0,0,0,0,41,0,0,35,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,44,0,0,38,0,0,0,0,45,0,0,39,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap38 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,16,0,0,0,17,0,0,0,0,0,0,0,0,0,0,0,18,0,0,0,19,0,0,0,0,0,0,0,0,0,0,0,28,0,0,0,29,0,0,0,0,0,0,0,0,0,0,0,30,0,0,0,31,0]
def aliasMap39 : Array Nat := #[0,0,4,0,0,0,6,0,0,0,12,0,0,0,14,0,0,0,20,0,0,0,22,0,0,0,28,0,0,0,30,0,0,0,36,0,0,0,38,0,0,0,44,0,0,0,46,0,0,0,52,0,0,0,54,0,0,0,60,0,0,0,62,0]
def aliasMap40 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32,0,34,0,36,0,38,0,40,0,42,0,44,0,46,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,48,0,50,0,52,0,54,0,56,0,58,0,60,0,62,0]
def aliasMap41 : Array Nat := #[8,0,0,0,2,0,0,0,0,0,12,0,0,0,6,0,24,0,0,0,18,0,0,0,0,0,28,0,0,0,22,0,40,0,0,0,34,0,0,0,0,0,44,0,0,0,38,0,56,0,0,0,50,0,0,0,0,0,60,0,0,0,54,0]
def aliasMap42 : Array Nat := #[0,0,0,0,2,0,0,0,0,0,12,0,0,0,14,0,16,0,0,0,18,0,0,0,0,0,28,0,0,0,30,0,32,0,0,0,34,0,0,0,0,0,44,0,0,0,46,0,48,0,0,0,50,0,0,0,0,0,60,0,0,0,62,0]
def aliasMap43 : Array Nat := #[8,0,0,0,4,0,0,0,0,0,10,0,0,0,6,0,24,0,0,0,20,0,0,0,0,0,26,0,0,0,22,0,40,0,0,0,36,0,0,0,0,0,42,0,0,0,38,0,56,0,0,0,52,0,0,0,0,0,58,0,0,0,54,0]
def aliasMap44 : Array Nat := #[0,0,1,0,0,0,3,0,0,0,33,0,0,0,35,0,0,0,5,0,0,0,7,0,0,0,37,0,0,0,39,0,0,0,17,0,0,0,19,0,0,0,49,0,0,0,51,0,0,0,21,0,0,0,23,0,0,0,53,0,0,0,55,0]
def aliasMap45 : Array Nat := #[63,0,0,0,61,0,0,0,0,0,55,0,0,0,53,0,59,0,0,0,57,0,0,0,0,0,51,0,0,0,49,0,47,0,0,0,45,0,0,0,0,0,39,0,0,0,37,0,43,0,0,0,41,0,0,0,0,0,35,0,0,0,33,0]
def aliasMap46 : Array Nat := #[31,0,0,0,29,0,0,0,0,0,55,0,0,0,53,0,27,0,0,0,25,0,0,0,0,0,51,0,0,0,49,0,15,0,0,0,13,0,0,0,0,0,39,0,0,0,37,0,11,0,0,0,9,0,0,0,0,0,35,0,0,0,33,0]
def aliasMap47 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,5,0,12,0,13,0,20,0,21,0,28,0,29,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,36,0,37,0,44,0,45,0,52,0,53,0,60,0,61,0]
def aliasMap48 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,0,17,0,24,0,25,0,20,0,21,0,28,0,29,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,48,0,49,0,56,0,57,0,52,0,53,0,60,0,61,0]
def aliasMap49 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32,0,33,0,40,0,41,0,36,0,37,0,44,0,45,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,48,0,49,0,56,0,57,0,52,0,53,0,60,0,61,0]
def aliasMap50 : Array Nat := #[0,0,2,0,0,0,3,0,0,0,34,0,0,0,35,0,0,0,10,0,0,0,11,0,0,0,42,0,0,0,43,0,0,0,18,0,0,0,19,0,0,0,50,0,0,0,51,0,0,0,26,0,0,0,27,0,0,0,58,0,0,0,59,0]
def aliasMap51 : Array Nat := #[0,0,55,0,0,0,51,0,0,0,23,0,0,0,19,0,0,0,54,0,0,0,50,0,0,0,22,0,0,0,18,0,0,0,39,0,0,0,35,0,0,0,7,0,0,0,3,0,0,0,38,0,0,0,34,0,0,0,6,0,0,0,2,0]
def aliasMap52 : Array Nat := #[63,0,0,0,59,0,0,0,0,0,62,0,0,0,58,0,47,0,0,0,43,0,0,0,0,0,46,0,0,0,42,0,31,0,0,0,27,0,0,0,0,0,30,0,0,0,26,0,15,0,0,0,11,0,0,0,0,0,14,0,0,0,10,0]
def aliasMap53 : Array Nat := #[0,0,31,0,0,0,30,0,0,0,23,0,0,0,22,0,0,0,27,0,0,0,26,0,0,0,19,0,0,0,18,0,0,0,15,0,0,0,14,0,0,0,7,0,0,0,6,0,0,0,11,0,0,0,10,0,0,0,3,0,0,0,2,0]
def aliasMap54 : Array Nat := #[63,0,0,0,62,0,0,0,0,0,59,0,0,0,58,0,55,0,0,0,54,0,0,0,0,0,51,0,0,0,50,0,47,0,0,0,46,0,0,0,0,0,43,0,0,0,42,0,39,0,0,0,38,0,0,0,0,0,35,0,0,0,34,0]
def aliasMap55 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,55,0,51,0,39,0,35,0,62,0,58,0,46,0,42,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23,0,19,0,7,0,3,0,30,0,26,0,14,0,10,0]
def aliasMap56 : Array Nat := #[0,0,63,0,0,0,30,0,0,0,55,0,0,0,22,0,0,0,59,0,0,0,26,0,0,0,51,0,0,0,18,0,0,0,47,0,0,0,14,0,0,0,39,0,0,0,6,0,0,0,43,0,0,0,10,0,0,0,35,0,0,0,2,0]
def aliasMap57 : Array Nat := #[31,0,0,0,23,0,0,0,0,0,27,0,0,0,19,0,15,0,0,0,7,0,0,0,0,0,11,0,0,0,3,0,62,0,0,0,54,0,0,0,0,0,58,0,0,0,50,0,46,0,0,0,38,0,0,0,0,0,42,0,0,0,34,0]
def aliasMap58 : Array Nat := #[0,0,63,0,0,0,51,0,0,0,31,0,0,0,19,0,0,0,62,0,0,0,50,0,0,0,30,0,0,0,18,0,0,0,47,0,0,0,35,0,0,0,15,0,0,0,3,0,0,0,46,0,0,0,34,0,0,0,14,0,0,0,2,0]
def aliasMap59 : Array Nat := #[55,0,0,0,59,0,0,0,0,0,54,0,0,0,58,0,39,0,0,0,43,0,0,0,0,0,38,0,0,0,42,0,23,0,0,0,27,0,0,0,0,0,22,0,0,0,26,0,7,0,0,0,11,0,0,0,0,0,6,0,0,0,10,0]
def aliasMap60 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,0,30,0,15,0,14,0,23,0,22,0,7,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,59,0,58,0,43,0,42,0,51,0,50,0,35,0,34,0]
def aliasMap61 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,63,0,59,0,39,0,35,0,62,0,58,0,38,0,34,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,0,27,0,7,0,3,0,30,0,26,0,6,0,2,0]
def aliasMap62 : Array Nat := #[0,0,0,0,0,0,0,0,63,0,62,0,59,0,58,0,0,0,0,0,0,0,0,0,47,0,46,0,43,0,42,0,0,0,0,0,0,0,0,0,23,0,22,0,19,0,18,0,0,0,0,0,0,0,0,0,7,0,6,0,3,0,2,0]
def aliasMap63 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,63,0,62,0,15,0,14,0,59,0,58,0,11,0,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,55,0,54,0,7,0,6,0,51,0,50,0,3,0,2,0]
def aliasMap64 : Array Nat := #[0,0,16,0,0,0,17,0,0,0,48,0,0,0,49,0,0,0,18,0,0,0,19,0,0,0,50,0,0,0,51,0,0,0,24,0,0,0,25,0,0,0,56,0,0,0,57,0,0,0,26,0,0,0,27,0,0,0,58,0,0,0,59,0]
def aliasMap65 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32,0,33,0,40,0,41,0,34,0,35,0,42,0,43,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,48,0,49,0,56,0,57,0,50,0,51,0,58,0,59,0]
def aliasMap66 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32,0,40,0,1,0,9,0,34,0,42,0,3,0,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,48,0,56,0,17,0,25,0,50,0,58,0,19,0,27,0]
def aliasMap67 : Array Nat := #[63,0,0,0,61,0,0,0,0,0,62,0,0,0,60,0,47,0,0,0,45,0,0,0,0,0,46,0,0,0,44,0,31,0,0,0,29,0,0,0,0,0,30,0,0,0,28,0,15,0,0,0,13,0,0,0,0,0,14,0,0,0,12,0]
def aliasMap68 : Array Nat := #[0,0,4,5,0,0,6,7,0,0,12,13,0,0,14,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,36,37,0,0,38,39,0,0,44,45,0,0,46,47,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap69 : Array Nat := #[63,0,0,0,62,0,0,0,0,0,61,0,0,0,60,0,55,0,0,0,54,0,0,0,0,0,53,0,0,0,52,0,31,0,0,0,30,0,0,0,0,0,29,0,0,0,28,0,23,0,0,0,22,0,0,0,0,0,21,0,0,0,20,0]
def aliasMap70 : Array Nat := #[0,0,4,5,0,0,6,7,0,0,12,13,0,0,14,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20,21,0,0,22,23,0,0,28,29,0,0,30,31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap71 : Array Nat := #[63,0,0,0,62,0,0,0,0,0,61,0,0,0,60,0,55,0,0,0,54,0,0,0,0,0,53,0,0,0,52,0,47,0,0,0,46,0,0,0,0,0,45,0,0,0,44,0,39,0,0,0,38,0,0,0,0,0,37,0,0,0,36,0]
def aliasMap72 : Array Nat := #[0,0,55,0,0,0,53,0,0,0,62,0,0,0,60,0,0,0,39,0,0,0,37,0,0,0,46,0,0,0,44,0,0,0,23,0,0,0,21,0,0,0,30,0,0,0,28,0,0,0,7,0,0,0,5,0,0,0,14,0,0,0,12,0]
def aliasMap73 : Array Nat := #[0,0,63,0,0,0,46,0,0,0,55,0,0,0,38,0,0,0,61,0,0,0,44,0,0,0,53,0,0,0,36,0,0,0,31,0,0,0,14,0,0,0,23,0,0,0,6,0,0,0,29,0,0,0,12,0,0,0,21,0,0,0,4,0]
def aliasMap74 : Array Nat := #[0,0,63,0,0,0,30,0,0,0,55,0,0,0,22,0,0,0,61,0,0,0,28,0,0,0,53,0,0,0,20,0,0,0,47,0,0,0,14,0,0,0,39,0,0,0,6,0,0,0,45,0,0,0,12,0,0,0,37,0,0,0,4,0]
def aliasMap75 : Array Nat := #[0,0,0,0,4,5,14,15,0,0,0,0,0,0,0,0,0,0,0,0,20,21,30,31,0,0,0,0,0,0,0,0,0,0,0,0,36,37,46,47,0,0,0,0,0,0,0,0,0,0,0,0,52,53,62,63,0,0,0,0,0,0,0,0]
def aliasMap76 : Array Nat := #[55,0,0,0,61,0,0,0,0,0,54,0,0,0,60,0,39,0,0,0,45,0,0,0,0,0,38,0,0,0,44,0,23,0,0,0,29,0,0,0,0,0,22,0,0,0,28,0,7,0,0,0,13,0,0,0,0,0,6,0,0,0,12,0]
def aliasMap77 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,47,0,46,0,15,0,14,0,39,0,38,0,7,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,61,0,60,0,29,0,28,0,53,0,52,0,21,0,20,0]
def aliasMap78 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,0,30,0,15,0,14,0,23,0,22,0,7,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,61,0,60,0,45,0,44,0,53,0,52,0,37,0,36,0]
def aliasMap79 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,63,0,61,0,39,0,37,0,62,0,60,0,38,0,36,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,0,29,0,7,0,5,0,30,0,28,0,6,0,4,0]
def aliasMap80 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,12,13,0,0,14,15,0,0,0,0,0,0,0,0,0,0,44,45,0,0,46,47,0,0,20,21,0,0,22,23,0,0,0,0,0,0,0,0,0,0,52,53,0,0,54,55,0,0,0,0,0,0,0,0]
def aliasMap81 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,63,0,61,0,23,0,21,0,62,0,60,0,22,0,20,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,47,0,45,0,7,0,5,0,46,0,44,0,6,0,4,0]
def aliasMap82 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,12,13,0,0,14,15,0,0,0,0,0,0,0,0,0,0,28,29,0,0,30,31,0,0,36,37,0,0,38,39,0,0,0,0,0,0,0,0,0,0,52,53,0,0,54,55,0,0,0,0,0,0,0,0]
def aliasMap83 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,63,0,62,0,15,0,14,0,61,0,60,0,13,0,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,55,0,54,0,7,0,6,0,53,0,52,0,5,0,4,0]
def aliasMap84 : Array Nat := #[0,0,16,0,0,0,18,0,0,0,48,0,0,0,50,0,0,0,17,0,0,0,19,0,0,0,49,0,0,0,51,0,0,0,20,0,0,0,22,0,0,0,52,0,0,0,54,0,0,0,21,0,0,0,23,0,0,0,53,0,0,0,55,0]
def aliasMap85 : Array Nat := #[0,0,0,0,1,0,0,0,0,0,2,0,0,0,3,0,4,0,0,0,5,0,0,0,0,0,6,0,0,0,7,0,16,0,0,0,17,0,0,0,0,0,18,0,0,0,19,0,20,0,0,0,21,0,0,0,0,0,22,0,0,0,23,0]
def aliasMap86 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32,0,34,0,36,0,38,0,33,0,35,0,37,0,39,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,48,0,50,0,52,0,54,0,49,0,51,0,53,0,55,0]
def aliasMap87 : Array Nat := #[1,0,0,0,2,0,0,0,0,0,5,0,0,0,6,0,17,0,0,0,18,0,0,0,0,0,21,0,0,0,22,0,33,0,0,0,34,0,0,0,0,0,37,0,0,0,38,0,49,0,0,0,50,0,0,0,0,0,53,0,0,0,54,0]
def aliasMap88 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,17,0,19,0,4,0,6,0,21,0,23,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32,0,34,0,49,0,51,0,36,0,38,0,53,0,55,0]
def aliasMap89 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,2,0,4,0,6,0,0,0,0,0,0,0,0,0,16,0,18,0,20,0,22,0,0,0,0,0,0,0,0,0,33,0,35,0,37,0,39,0,0,0,0,0,0,0,0,0,49,0,51,0,53,0,55,0]
def aliasMap90 : Array Nat := #[16,0,0,0,17,0,0,0,0,0,20,0,0,0,21,0,2,0,0,0,3,0,0,0,0,0,6,0,0,0,7,0,48,0,0,0,49,0,0,0,0,0,52,0,0,0,53,0,34,0,0,0,35,0,0,0,0,0,38,0,0,0,39,0]
def aliasMap91 : Array Nat := #[0,0,0,0,0,0,0,0,32,0,33,0,36,0,37,0,0,0,0,0,0,0,0,0,48,0,49,0,52,0,53,0,0,0,0,0,0,0,0,0,2,0,3,0,6,0,7,0,0,0,0,0,0,0,0,0,18,0,19,0,22,0,23,0]
def aliasMap92 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,1,0,2,0,3,0,0,0,0,0,0,0,0,0,4,0,5,0,6,0,7,0,0,0,0,0,0,0,0,0,48,0,49,0,50,0,51,0,0,0,0,0,0,0,0,0,52,0,53,0,54,0,55,0]
def aliasMap93 : Array Nat := #[63,0,0,0,61,0,0,0,0,0,62,0,0,0,60,0,59,0,0,0,57,0,0,0,0,0,58,0,0,0,56,0,31,0,0,0,29,0,0,0,0,0,30,0,0,0,28,0,27,0,0,0,25,0,0,0,0,0,26,0,0,0,24,0]
def aliasMap94 : Array Nat := #[61,0,0,0,57,0,0,0,0,0,62,0,0,0,58,0,45,0,0,0,41,0,0,0,0,0,46,0,0,0,42,0,29,0,0,0,25,0,0,0,0,0,30,0,0,0,26,0,13,0,0,0,9,0,0,0,0,0,14,0,0,0,10,0]
def aliasMap95 : Array Nat := #[59,0,0,0,57,0,0,0,0,0,62,0,0,0,60,0,43,0,0,0,41,0,0,0,0,0,46,0,0,0,44,0,27,0,0,0,25,0,0,0,0,0,30,0,0,0,28,0,11,0,0,0,9,0,0,0,0,0,14,0,0,0,12,0]
def aliasMap96 : Array Nat := #[31,0,0,0,29,0,0,0,0,0,62,0,0,0,60,0,27,0,0,0,25,0,0,0,0,0,58,0,0,0,56,0,15,0,0,0,13,0,0,0,0,0,46,0,0,0,44,0,11,0,0,0,9,0,0,0,0,0,42,0,0,0,40,0]
def aliasMap97 : Array Nat := #[0,1,4,0,0,3,6,0,0,9,12,0,0,11,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33,36,0,0,35,38,0,0,41,44,0,0,43,46,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap98 : Array Nat := #[0,0,4,5,0,0,6,7,8,9,0,0,10,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,36,37,0,0,38,39,40,41,0,0,42,43,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap99 : Array Nat := #[0,8,32,0,0,10,34,0,0,9,33,0,0,11,35,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,36,0,0,14,38,0,0,13,37,0,0,15,39,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap100 : Array Nat := #[0,0,31,30,0,0,29,28,0,0,27,26,0,0,25,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23,22,0,0,21,20,0,0,19,18,0,0,17,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap101 : Array Nat := #[0,0,0,0,0,0,0,0,63,0,62,0,61,0,60,0,0,0,0,0,0,0,0,0,59,0,58,0,57,0,56,0,0,0,0,0,0,0,0,0,55,0,54,0,53,0,52,0,0,0,0,0,0,0,0,0,51,0,50,0,49,0,48,0]
def aliasMap102 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,18,22,0,0,26,30,0,0,0,0,0,0,0,0,0,0,50,54,0,0,58,62,0,0,17,21,0,0,25,29,0,0,0,0,0,0,0,0,0,0,49,53,0,0,57,61,0,0,0,0,0,0,0,0]
def aliasMap103 : Array Nat := #[0,0,0,0,16,18,21,23,0,0,0,0,0,0,0,0,0,0,0,0,24,26,29,31,0,0,0,0,0,0,0,0,0,0,0,0,48,50,53,55,0,0,0,0,0,0,0,0,0,0,0,0,56,58,61,63,0,0,0,0,0,0,0,0]
def aliasMap104 : Array Nat := #[0,0,55,0,0,0,53,0,0,0,62,0,0,0,60,0,0,0,51,0,0,0,49,0,0,0,58,0,0,0,56,0,0,0,23,0,0,0,21,0,0,0,30,0,0,0,28,0,0,0,19,0,0,0,17,0,0,0,26,0,0,0,24,0]
def aliasMap105 : Array Nat := #[0,0,63,0,0,0,30,0,0,0,55,0,0,0,22,0,0,0,61,0,0,0,28,0,0,0,53,0,0,0,20,0,0,0,59,0,0,0,26,0,0,0,51,0,0,0,18,0,0,0,57,0,0,0,24,0,0,0,49,0,0,0,16,0]
def aliasMap106 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,0,29,0,23,0,21,0,27,0,25,0,19,0,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,62,0,60,0,54,0,52,0,58,0,56,0,50,0,48,0]
def aliasMap107 : Array Nat := #[0,0,59,0,0,0,58,0,0,0,61,0,0,0,60,0,0,0,51,0,0,0,50,0,0,0,53,0,0,0,52,0,0,0,27,0,0,0,26,0,0,0,29,0,0,0,28,0,0,0,19,0,0,0,18,0,0,0,21,0,0,0,20,0]
def aliasMap108 : Array Nat := #[0,0,0,0,16,17,26,27,0,0,0,0,0,0,0,0,0,0,0,0,20,21,30,31,0,0,0,0,0,0,0,0,0,0,0,0,48,49,58,59,0,0,0,0,0,0,0,0,0,0,0,0,52,53,62,63,0,0,0,0,0,0,0,0]
def aliasMap109 : Array Nat := #[0,0,63,0,0,0,29,0,0,0,59,0,0,0,25,0,0,0,62,0,0,0,28,0,0,0,58,0,0,0,24,0,0,0,55,0,0,0,21,0,0,0,51,0,0,0,17,0,0,0,54,0,0,0,20,0,0,0,50,0,0,0,16,0]
def aliasMap110 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,0,30,0,27,0,26,0,23,0,22,0,19,0,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,61,0,60,0,57,0,56,0,53,0,52,0,49,0,48,0]
def aliasMap111 : Array Nat := #[0,0,63,0,0,0,51,0,0,0,31,0,0,0,19,0,0,0,62,0,0,0,50,0,0,0,30,0,0,0,18,0,0,0,61,0,0,0,49,0,0,0,29,0,0,0,17,0,0,0,60,0,0,0,48,0,0,0,28,0,0,0,16,0]
def aliasMap112 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,24,25,0,0,26,27,0,0,0,0,0,0,0,0,0,0,56,57,0,0,58,59,0,0,20,21,0,0,22,23,0,0,0,0,0,0,0,0,0,0,52,53,0,0,54,55,0,0,0,0,0,0,0,0]
def aliasMap113 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,63,0,62,0,27,0,26,0,61,0,60,0,25,0,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,55,0,54,0,19,0,18,0,53,0,52,0,17,0,16,0]
def aliasMap114 : Array Nat := #[0,0,31,0,0,0,29,0,0,0,59,0,0,0,57,0,0,0,30,0,0,0,28,0,0,0,58,0,0,0,56,0,0,0,23,0,0,0,21,0,0,0,51,0,0,0,49,0,0,0,22,0,0,0,20,0,0,0,50,0,0,0,48,0]
def aliasMap115 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,63,0,61,0,23,0,21,0,62,0,60,0,22,0,20,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,59,0,57,0,19,0,17,0,58,0,56,0,18,0,16,0]
def aliasMap116 : Array Nat := #[0,0,31,0,0,0,30,0,0,0,55,0,0,0,54,0,0,0,29,0,0,0,28,0,0,0,53,0,0,0,52,0,0,0,27,0,0,0,26,0,0,0,51,0,0,0,50,0,0,0,25,0,0,0,24,0,0,0,49,0,0,0,48,0]
def aliasMap117 : Array Nat := #[0,1,2,0,0,5,6,0,0,9,10,0,0,13,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17,18,0,0,21,22,0,0,25,26,0,0,29,30,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap118 : Array Nat := #[8,0,0,0,12,0,0,0,0,0,10,0,0,0,14,0,1,0,0,0,5,0,0,0,0,0,3,0,0,0,7,0,24,0,0,0,28,0,0,0,0,0,26,0,0,0,30,0,17,0,0,0,21,0,0,0,0,0,19,0,0,0,23,0]
def aliasMap119 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,12,0,13,0,2,0,3,0,14,0,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,0,17,0,28,0,29,0,18,0,19,0,30,0,31,0]
def aliasMap120 : Array Nat := #[0,0,4,5,0,0,6,7,8,9,0,0,10,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20,21,0,0,22,23,24,25,0,0,26,27,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap121 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,24,0,25,0,2,0,3,0,26,0,27,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,5,0,28,0,29,0,6,0,7,0,30,0,31,0]
def aliasMap122 : Array Nat := #[0,0,0,0,32,36,35,39,0,0,0,0,0,0,0,0,0,0,0,0,40,44,43,47,0,0,0,0,0,0,0,0,0,0,0,0,48,52,51,55,0,0,0,0,0,0,0,0,0,0,0,0,56,60,59,63,0,0,0,0,0,0,0,0]
def aliasMap123 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,34,38,0,0,42,46,0,0,0,0,0,0,0,0,0,0,50,54,0,0,58,62,0,0,33,37,0,0,41,45,0,0,0,0,0,0,0,0,0,0,49,53,0,0,57,61,0,0,0,0,0,0,0,0]
def aliasMap124 : Array Nat := #[0,0,0,0,32,34,37,39,0,0,0,0,0,0,0,0,0,0,0,0,40,42,45,47,0,0,0,0,0,0,0,0,0,0,0,0,48,50,53,55,0,0,0,0,0,0,0,0,0,0,0,0,56,58,61,63,0,0,0,0,0,0,0,0]
def aliasMap125 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,36,38,0,0,44,46,0,0,0,0,0,0,0,0,0,0,52,54,0,0,60,62,0,0,33,35,0,0,41,43,0,0,0,0,0,0,0,0,0,0,49,51,0,0,57,59,0,0,0,0,0,0,0,0]
def aliasMap126 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,34,0,35,0,42,0,43,36,0,37,0,44,0,45,0,0,50,0,51,0,58,0,59,52,0,53,0,60,0,61,0]
def aliasMap127 : Array Nat := #[0,0,0,0,32,33,42,43,0,0,0,0,0,0,0,0,0,0,0,0,36,37,46,47,0,0,0,0,0,0,0,0,0,0,0,0,48,49,58,59,0,0,0,0,0,0,0,0,0,0,0,0,52,53,62,63,0,0,0,0,0,0,0,0]
def aliasMap128 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,40,41,0,0,44,45,0,0,0,0,0,0,0,0,0,0,56,57,0,0,60,61,0,0,34,35,0,0,38,39,0,0,0,0,0,0,0,0,0,0,50,51,0,0,54,55,0,0,0,0,0,0,0,0]
def aliasMap129 : Array Nat := #[0,0,47,0,0,0,43,0,0,0,61,0,0,0,57,0,0,0,46,0,0,0,42,0,0,0,60,0,0,0,56,0,0,0,39,0,0,0,35,0,0,0,53,0,0,0,49,0,0,0,38,0,0,0,34,0,0,0,52,0,0,0,48,0]
def aliasMap130 : Array Nat := #[0,0,0,0,32,33,44,45,0,0,0,0,0,0,0,0,0,0,0,0,34,35,46,47,0,0,0,0,0,0,0,0,0,0,0,0,48,49,60,61,0,0,0,0,0,0,0,0,0,0,0,0,50,51,62,63,0,0,0,0,0,0,0,0]
def aliasMap131 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,40,41,0,0,42,43,0,0,0,0,0,0,0,0,0,0,56,57,0,0,58,59,0,0,36,37,0,0,38,39,0,0,0,0,0,0,0,0,0,0,52,53,0,0,54,55,0,0,0,0,0,0,0,0]
def aliasMap132 : Array Nat := #[0,0,4,0,0,0,3,0,0,0,36,0,0,0,35,0,0,0,12,0,0,0,11,0,0,0,44,0,0,0,43,0,0,0,20,0,0,0,19,0,0,0,52,0,0,0,51,0,0,0,28,0,0,0,27,0,0,0,60,0,0,0,59,0]
def aliasMap133 : Array Nat := #[0,0,8,0,0,0,3,0,0,0,40,0,0,0,35,0,0,0,12,0,0,0,7,0,0,0,44,0,0,0,39,0,0,0,24,0,0,0,19,0,0,0,56,0,0,0,51,0,0,0,28,0,0,0,23,0,0,0,60,0,0,0,55,0]
def aliasMap134 : Array Nat := #[0,0,16,0,0,0,3,0,0,0,48,0,0,0,35,0,0,0,20,0,0,0,7,0,0,0,52,0,0,0,39,0,0,0,24,0,0,0,11,0,0,0,56,0,0,0,43,0,0,0,28,0,0,0,15,0,0,0,60,0,0,0,47,0]
def aliasMap135 : Array Nat := #[0,0,0,0,31,27,60,56,0,0,0,0,0,0,0,0,0,0,0,0,23,19,52,48,0,0,0,0,0,0,0,0,0,0,0,0,15,11,44,40,0,0,0,0,0,0,0,0,0,0,0,0,7,3,36,32,0,0,0,0,0,0,0,0]
def aliasMap136 : Array Nat := #[0,0,0,0,0,0,3,0,0,0,32,0,0,0,35,0,0,0,12,0,0,0,15,0,0,0,44,0,0,0,47,0,0,0,16,0,0,0,19,0,0,0,48,0,0,0,51,0,0,0,28,0,0,0,31,0,0,0,60,0,0,0,63,0]
def aliasMap137 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,5,0,10,0,13,0,18,0,21,0,26,0,29,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,34,0,37,0,42,0,45,0,50,0,53,0,58,0,61,0]
def aliasMap138 : Array Nat := #[0,0,0,0,0,0,0,0,1,0,5,0,10,0,14,0,0,0,0,0,0,0,0,0,17,0,21,0,26,0,30,0,0,0,0,0,0,0,0,0,33,0,37,0,42,0,46,0,0,0,0,0,0,0,0,0,49,0,53,0,58,0,62,0]
def aliasMap139 : Array Nat := #[0,0,2,26,0,0,6,30,1,25,0,0,5,29,0,0,0,0,34,58,0,0,38,62,33,57,0,0,37,61,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap140 : Array Nat := #[0,0,2,42,0,0,6,46,1,41,0,0,5,45,0,0,0,0,18,58,0,0,22,62,17,57,0,0,21,61,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap141 : Array Nat := #[0,0,0,0,0,0,0,0,0,9,10,0,0,13,14,0,0,33,34,0,0,37,38,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,25,26,0,0,29,30,0,0,49,50,0,0,53,54,0,0,0,0,0,0,0,0,0]
def aliasMap142 : Array Nat := #[0,0,32,0,0,0,5,0,0,0,48,0,0,0,21,0,0,0,34,0,0,0,7,0,0,0,50,0,0,0,23,0,0,0,40,0,0,0,13,0,0,0,56,0,0,0,29,0,0,0,42,0,0,0,15,0,0,0,58,0,0,0,31,0]
def aliasMap143 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,3,0,17,0,19,0,12,0,14,0,28,0,30,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33,0,35,0,49,0,51,0,44,0,46,0,60,0,62,0]
def aliasMap144 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,36,38,0,0,44,46,0,0,0,0,0,0,0,0,0,0,52,54,0,0,60,62,0,0,1,3,0,0,9,11,0,0,0,0,0,0,0,0,0,0,17,19,0,0,25,27,0,0,0,0,0,0,0,0]
def aliasMap145 : Array Nat := #[0,0,4,28,0,0,6,30,1,25,0,0,3,27,0,0,0,0,36,60,0,0,38,62,33,57,0,0,35,59,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap146 : Array Nat := #[0,0,59,0,0,0,19,0,0,0,62,0,0,0,22,0,0,0,57,0,0,0,17,0,0,0,60,0,0,0,20,0,0,0,43,0,0,0,3,0,0,0,46,0,0,0,6,0,0,0,41,0,0,0,1,0,0,0,44,0,0,0,4,0]
def aliasMap147 : Array Nat := #[0,0,0,0,0,0,0,0,0,9,12,0,0,11,14,0,0,33,36,0,0,35,38,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,25,28,0,0,27,30,0,0,49,52,0,0,51,54,0,0,0,0,0,0,0,0,0]
def aliasMap148 : Array Nat := #[0,0,0,0,0,0,0,0,8,0,10,0,12,0,14,0,0,0,0,0,0,0,0,0,24,0,26,0,28,0,30,0,0,0,0,0,0,0,0,0,33,0,35,0,37,0,39,0,0,0,0,0,0,0,0,0,49,0,51,0,53,0,55,0]
def aliasMap149 : Array Nat := #[0,0,1,0,0,0,3,0,0,0,40,0,0,0,42,0,0,0,5,0,0,0,7,0,0,0,44,0,0,0,46,0,0,0,17,0,0,0,19,0,0,0,56,0,0,0,58,0,0,0,21,0,0,0,23,0,0,0,60,0,0,0,62,0]
def aliasMap150 : Array Nat := #[0,0,0,0,0,0,17,0,0,0,32,0,0,0,49,0,0,0,2,0,0,0,19,0,0,0,34,0,0,0,51,0,0,0,12,0,0,0,29,0,0,0,44,0,0,0,61,0,0,0,14,0,0,0,31,0,0,0,46,0,0,0,63,0]
def aliasMap151 : Array Nat := #[0,0,4,21,0,0,6,23,8,25,0,0,10,27,0,0,0,0,36,53,0,0,38,55,40,57,0,0,42,59,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap152 : Array Nat := #[0,0,32,49,0,0,34,51,8,25,0,0,10,27,0,0,0,0,36,53,0,0,38,55,12,29,0,0,14,31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap153 : Array Nat := #[0,0,15,0,0,0,7,0,0,0,62,0,0,0,54,0,0,0,13,0,0,0,5,0,0,0,60,0,0,0,52,0,0,0,11,0,0,0,3,0,0,0,58,0,0,0,50,0,0,0,9,0,0,0,1,0,0,0,56,0,0,0,48,0]
def aliasMap154 : Array Nat := #[0,0,45,41,0,0,60,56,39,35,0,0,54,50,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,9,0,0,28,24,7,3,0,0,22,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap155 : Array Nat := #[0,0,2,35,0,0,6,39,8,41,0,0,12,45,0,0,0,0,18,51,0,0,22,55,24,57,0,0,28,61,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap156 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,0,33,0,45,0,2,0,14,0,35,0,47,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,0,28,0,49,0,61,0,18,0,30,0,51,0,63,0]
def aliasMap157 : Array Nat := #[0,0,4,37,0,0,6,39,8,41,0,0,10,43,0,0,0,0,20,53,0,0,22,55,24,57,0,0,26,59,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap158 : Array Nat := #[0,0,36,0,0,0,44,0,0,0,34,0,0,0,42,0,0,0,52,0,0,0,60,0,0,0,50,0,0,0,58,0,0,0,5,0,0,0,13,0,0,0,3,0,0,0,11,0,0,0,21,0,0,0,29,0,0,0,19,0,0,0,27,0]
def aliasMap159 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,34,38,0,0,3,7,0,0,0,0,0,0,0,0,0,0,50,54,0,0,19,23,0,0,40,44,0,0,9,13,0,0,0,0,0,0,0,0,0,0,56,60,0,0,25,29,0,0,0,0,0,0,0,0]
def aliasMap160 : Array Nat := #[0,0,31,0,0,0,13,0,0,0,27,0,0,0,9,0,0,0,23,0,0,0,5,0,0,0,19,0,0,0,1,0,0,0,62,0,0,0,44,0,0,0,58,0,0,0,40,0,0,0,54,0,0,0,36,0,0,0,50,0,0,0,32,0]
def aliasMap161 : Array Nat := #[0,0,48,52,0,0,56,60,0,0,34,38,0,0,42,46,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17,21,0,0,25,29,0,0,3,7,0,0,11,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap162 : Array Nat := #[0,0,0,0,31,29,19,17,0,0,0,0,0,0,0,0,0,0,0,0,15,13,3,1,0,0,0,0,0,0,0,0,0,0,0,0,62,60,50,48,0,0,0,0,0,0,0,0,0,0,0,0,46,44,34,32,0,0,0,0,0,0,0,0]
def aliasMap163 : Array Nat := #[0,0,15,0,0,0,13,0,0,0,27,0,0,0,25,0,0,0,7,0,0,0,5,0,0,0,19,0,0,0,17,0,0,0,46,0,0,0,44,0,0,0,58,0,0,0,56,0,0,0,38,0,0,0,36,0,0,0,50,0,0,0,48,0]
def aliasMap164 : Array Nat := #[0,0,31,0,0,0,7,0,0,0,62,0,0,0,38,0,0,0,29,0,0,0,5,0,0,0,60,0,0,0,36,0,0,0,27,0,0,0,3,0,0,0,58,0,0,0,34,0,0,0,25,0,0,0,1,0,0,0,56,0,0,0,32,0]
def aliasMap165 : Array Nat := #[0,0,48,50,0,0,17,19,0,0,52,54,0,0,21,23,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,40,42,0,0,9,11,0,0,44,46,0,0,13,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap166 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,5,0,10,0,11,0,20,0,21,0,26,0,27,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,36,0,37,0,42,0,43,0,52,0,53,0,58,0,59,0]
def aliasMap167 : Array Nat := #[0,0,2,0,0,0,3,0,0,0,34,0,0,0,35,0,0,0,12,0,0,0,13,0,0,0,44,0,0,0,45,0,0,0,18,0,0,0,19,0,0,0,50,0,0,0,51,0,0,0,28,0,0,0,29,0,0,0,60,0,0,0,61,0]
def aliasMap168 : Array Nat := #[0,0,4,0,0,0,5,0,0,0,36,0,0,0,37,0,0,0,12,0,0,0,13,0,0,0,44,0,0,0,45,0,0,0,18,0,0,0,19,0,0,0,50,0,0,0,51,0,0,0,26,0,0,0,27,0,0,0,58,0,0,0,59,0]
def aliasMap169 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,3,0,10,0,11,0,20,0,21,0,28,0,29,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,34,0,35,0,42,0,43,0,52,0,53,0,60,0,61,0]
def aliasMap170 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,5,0,12,0,13,0,20,0,21,0,28,0,29,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,34,0,35,0,42,0,43,0,50,0,51,0,58,0,59,0]
def aliasMap171 : Array Nat := #[0,0,2,0,0,0,3,0,0,0,36,0,0,0,37,0,0,0,10,0,0,0,11,0,0,0,44,0,0,0,45,0,0,0,18,0,0,0,19,0,0,0,52,0,0,0,53,0,0,0,26,0,0,0,27,0,0,0,60,0,0,0,61,0]
def aliasMap172 : Array Nat := #[0,0,4,0,0,0,44,0,0,0,2,0,0,0,42,0,0,0,5,0,0,0,45,0,0,0,3,0,0,0,43,0,0,0,20,0,0,0,60,0,0,0,18,0,0,0,58,0,0,0,21,0,0,0,61,0,0,0,19,0,0,0,59,0]
def aliasMap173 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,0,17,0,10,0,11,0,20,0,21,0,14,0,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,48,0,49,0,42,0,43,0,52,0,53,0,46,0,47,0]
def aliasMap174 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32,0,33,0,10,0,11,0,36,0,37,0,14,0,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,48,0,49,0,26,0,27,0,52,0,53,0,30,0,31,0]
def aliasMap175 : Array Nat := #[0,0,2,3,0,0,6,7,0,0,24,25,0,0,28,29,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,34,35,0,0,38,39,0,0,56,57,0,0,60,61,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap176 : Array Nat := #[0,0,61,0,0,0,60,0,0,0,23,0,0,0,22,0,0,0,57,0,0,0,56,0,0,0,19,0,0,0,18,0,0,0,45,0,0,0,44,0,0,0,7,0,0,0,6,0,0,0,41,0,0,0,40,0,0,0,3,0,0,0,2,0]
def aliasMap177 : Array Nat := #[0,0,61,41,0,0,60,40,55,35,0,0,54,34,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,29,9,0,0,28,8,23,3,0,0,22,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap178 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,8,9,0,0,44,45,0,0,0,0,0,0,0,0,0,0,24,25,0,0,60,61,0,0,2,3,0,0,38,39,0,0,0,0,0,0,0,0,0,0,18,19,0,0,54,55,0,0,0,0,0,0,0,0]
def aliasMap179 : Array Nat := #[0,0,23,22,0,0,7,6,29,28,0,0,13,12,0,0,0,0,51,50,0,0,35,34,57,56,0,0,41,40,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap180 : Array Nat := #[0,0,61,0,0,0,60,0,0,0,55,0,0,0,54,0,0,0,57,0,0,0,56,0,0,0,51,0,0,0,50,0,0,0,13,0,0,0,12,0,0,0,7,0,0,0,6,0,0,0,9,0,0,0,8,0,0,0,3,0,0,0,2,0]
def aliasMap181 : Array Nat := #[0,0,2,0,0,0,3,0,0,0,48,0,0,0,49,0,0,0,6,0,0,0,7,0,0,0,52,0,0,0,53,0,0,0,10,0,0,0,11,0,0,0,56,0,0,0,57,0,0,0,14,0,0,0,15,0,0,0,60,0,0,0,61,0]
def aliasMap182 : Array Nat := #[0,0,20,21,0,0,6,7,24,25,0,0,10,11,0,0,0,0,52,53,0,0,38,39,56,57,0,0,42,43,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap183 : Array Nat := #[0,0,47,0,0,0,11,0,0,0,61,0,0,0,25,0,0,0,46,0,0,0,10,0,0,0,60,0,0,0,24,0,0,0,39,0,0,0,3,0,0,0,53,0,0,0,17,0,0,0,38,0,0,0,2,0,0,0,52,0,0,0,16,0]
def aliasMap184 : Array Nat := #[0,0,16,0,0,0,56,0,0,0,2,0,0,0,42,0,0,0,17,0,0,0,57,0,0,0,3,0,0,0,43,0,0,0,20,0,0,0,60,0,0,0,6,0,0,0,46,0,0,0,21,0,0,0,61,0,0,0,7,0,0,0,47,0]
def aliasMap185 : Array Nat := #[0,0,48,49,0,0,52,53,24,25,0,0,28,29,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,34,35,0,0,38,39,10,11,0,0,14,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap186 : Array Nat := #[0,0,0,0,0,0,12,0,0,0,16,0,0,0,28,0,0,0,1,0,0,0,13,0,0,0,17,0,0,0,29,0,0,0,34,0,0,0,46,0,0,0,50,0,0,0,62,0,0,0,35,0,0,0,47,0,0,0,51,0,0,0,63,0]
def aliasMap187 : Array Nat := #[0,0,32,0,0,0,44,0,0,0,2,0,0,0,14,0,0,0,33,0,0,0,45,0,0,0,3,0,0,0,15,0,0,0,48,0,0,0,60,0,0,0,18,0,0,0,30,0,0,0,49,0,0,0,61,0,0,0,19,0,0,0,31,0]
def aliasMap188 : Array Nat := #[0,0,23,22,0,0,7,6,27,26,0,0,11,10,0,0,0,0,53,52,0,0,37,36,57,56,0,0,41,40,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap189 : Array Nat := #[0,0,16,0,0,0,17,0,0,0,48,0,0,0,49,0,0,0,18,0,0,0,19,0,0,0,50,0,0,0,51,0,0,0,12,0,0,0,13,0,0,0,44,0,0,0,45,0,0,0,14,0,0,0,15,0,0,0,46,0,0,0,47,0]
def aliasMap190 : Array Nat := #[0,0,0,0,0,1,44,45,0,0,0,0,0,0,0,0,0,0,0,0,2,3,46,47,0,0,0,0,0,0,0,0,0,0,0,0,16,17,60,61,0,0,0,0,0,0,0,0,0,0,0,0,18,19,62,63,0,0,0,0,0,0,0,0]
def aliasMap191 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32,0,33,0,12,0,13,0,34,0,35,0,14,0,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,48,0,49,0,28,0,29,0,50,0,51,0,30,0,31,0]
def aliasMap192 : Array Nat := #[0,0,0,0,0,0,12,0,0,0,2,0,0,0,14,0,0,0,1,0,0,0,13,0,0,0,3,0,0,0,15,0,0,0,48,0,0,0,60,0,0,0,50,0,0,0,62,0,0,0,49,0,0,0,61,0,0,0,51,0,0,0,63,0]
def aliasMap193 : Array Nat := #[0,0,32,0,0,0,44,0,0,0,16,0,0,0,28,0,0,0,33,0,0,0,45,0,0,0,17,0,0,0,29,0,0,0,34,0,0,0,46,0,0,0,18,0,0,0,30,0,0,0,35,0,0,0,47,0,0,0,19,0,0,0,31,0]
def aliasMap194 : Array Nat := #[0,0,59,0,0,0,58,0,0,0,55,0,0,0,54,0,0,0,57,0,0,0,56,0,0,0,53,0,0,0,52,0,0,0,11,0,0,0,10,0,0,0,7,0,0,0,6,0,0,0,9,0,0,0,8,0,0,0,5,0,0,0,4,0]
def aliasMap195 : Array Nat := #[0,0,48,49,0,0,50,51,24,25,0,0,26,27,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,36,37,0,0,38,39,12,13,0,0,14,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap196 : Array Nat := #[0,0,48,49,0,0,50,51,8,9,0,0,10,11,0,0,0,0,52,53,0,0,54,55,12,13,0,0,14,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def aliasMap197 : Array Nat := #[0,2,0,3,0,10,0,11,0,38,0,39,0,46,0,47,0,18,0,19,0,26,0,27,0,54,0,55,0,62,0,63,0,0,1,0,8,0,9,0,36,0,37,0,44,0,45,0,16,0,17,0,24,0,25,0,52,0,53,0,60,0,61,0]
def aliasMap198 : Array Nat := #[0,0,4,5,0,0,6,7,0,0,12,13,0,0,14,15,32,33,0,0,34,35,0,0,40,41,0,0,42,43,0,0,0,0,20,21,0,0,22,23,0,0,28,29,0,0,30,31,48,49,0,0,50,51,0,0,56,57,0,0,58,59,0,0]
def aliasMap199 : Array Nat := #[0,8,48,56,2,10,50,58,0,0,0,0,0,0,0,0,4,12,52,60,6,14,54,62,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,9,49,57,3,11,51,59,0,0,0,0,0,0,0,0,5,13,53,61,7,15,55,63]

def rootAliases : QFast.AliasTable
  | 1 => some (0, aliasMap1)
  | 2 => some (0, aliasMap2)
  | 3 => some (0, aliasMap3)
  | 4 => some (0, aliasMap4)
  | 5 => some (0, aliasMap5)
  | 6 => some (0, aliasMap6)
  | 7 => some (0, aliasMap7)
  | 8 => some (0, aliasMap8)
  | 9 => some (0, aliasMap9)
  | 10 => some (0, aliasMap10)
  | 11 => some (0, aliasMap11)
  | 12 => some (0, aliasMap12)
  | 13 => some (0, aliasMap13)
  | 14 => some (0, aliasMap14)
  | 15 => some (0, aliasMap15)
  | 16 => some (0, aliasMap16)
  | 17 => some (0, aliasMap17)
  | 18 => some (0, aliasMap18)
  | 19 => some (0, aliasMap19)
  | 21 => some (0, aliasMap20)
  | 22 => some (20, aliasMap21)
  | 23 => some (0, aliasMap22)
  | 24 => some (0, aliasMap23)
  | 25 => some (0, aliasMap24)
  | 26 => some (0, aliasMap25)
  | 27 => some (0, aliasMap26)
  | 28 => some (0, aliasMap27)
  | 29 => some (0, aliasMap28)
  | 30 => some (0, aliasMap29)
  | 31 => some (0, aliasMap30)
  | 32 => some (20, aliasMap31)
  | 33 => some (20, aliasMap32)
  | 34 => some (20, aliasMap33)
  | 35 => some (0, aliasMap34)
  | 36 => some (0, aliasMap35)
  | 37 => some (20, aliasMap36)
  | 38 => some (20, aliasMap37)
  | 39 => some (0, aliasMap38)
  | 41 => some (40, aliasMap39)
  | 44 => some (43, aliasMap40)
  | 46 => some (45, aliasMap41)
  | 47 => some (45, aliasMap42)
  | 48 => some (45, aliasMap43)
  | 49 => some (40, aliasMap44)
  | 50 => some (45, aliasMap45)
  | 51 => some (45, aliasMap46)
  | 52 => some (43, aliasMap47)
  | 53 => some (43, aliasMap48)
  | 54 => some (43, aliasMap49)
  | 55 => some (40, aliasMap50)
  | 56 => some (40, aliasMap51)
  | 57 => some (45, aliasMap52)
  | 59 => some (40, aliasMap53)
  | 60 => some (45, aliasMap54)
  | 62 => some (43, aliasMap55)
  | 63 => some (40, aliasMap56)
  | 64 => some (45, aliasMap57)
  | 65 => some (40, aliasMap58)
  | 66 => some (45, aliasMap59)
  | 67 => some (43, aliasMap60)
  | 68 => some (43, aliasMap61)
  | 69 => some (42, aliasMap62)
  | 71 => some (43, aliasMap63)
  | 72 => some (40, aliasMap64)
  | 73 => some (43, aliasMap65)
  | 74 => some (43, aliasMap66)
  | 76 => some (45, aliasMap67)
  | 77 => some (58, aliasMap68)
  | 78 => some (45, aliasMap69)
  | 79 => some (58, aliasMap70)
  | 80 => some (45, aliasMap71)
  | 82 => some (40, aliasMap72)
  | 83 => some (40, aliasMap73)
  | 84 => some (40, aliasMap74)
  | 85 => some (75, aliasMap75)
  | 86 => some (45, aliasMap76)
  | 87 => some (43, aliasMap77)
  | 88 => some (43, aliasMap78)
  | 89 => some (43, aliasMap79)
  | 90 => some (70, aliasMap80)
  | 91 => some (43, aliasMap81)
  | 92 => some (70, aliasMap82)
  | 93 => some (43, aliasMap83)
  | 94 => some (40, aliasMap84)
  | 95 => some (45, aliasMap85)
  | 96 => some (43, aliasMap86)
  | 97 => some (45, aliasMap87)
  | 98 => some (43, aliasMap88)
  | 99 => some (42, aliasMap89)
  | 100 => some (45, aliasMap90)
  | 101 => some (42, aliasMap91)
  | 102 => some (42, aliasMap92)
  | 103 => some (45, aliasMap93)
  | 104 => some (45, aliasMap94)
  | 105 => some (45, aliasMap95)
  | 106 => some (45, aliasMap96)
  | 108 => some (107, aliasMap97)
  | 110 => some (109, aliasMap98)
  | 111 => some (107, aliasMap99)
  | 112 => some (58, aliasMap100)
  | 113 => some (42, aliasMap101)
  | 114 => some (70, aliasMap102)
  | 115 => some (75, aliasMap103)
  | 116 => some (40, aliasMap104)
  | 117 => some (40, aliasMap105)
  | 118 => some (43, aliasMap106)
  | 119 => some (40, aliasMap107)
  | 120 => some (75, aliasMap108)
  | 121 => some (40, aliasMap109)
  | 122 => some (43, aliasMap110)
  | 123 => some (40, aliasMap111)
  | 124 => some (70, aliasMap112)
  | 125 => some (43, aliasMap113)
  | 126 => some (40, aliasMap114)
  | 127 => some (43, aliasMap115)
  | 128 => some (40, aliasMap116)
  | 129 => some (107, aliasMap117)
  | 130 => some (45, aliasMap118)
  | 132 => some (43, aliasMap119)
  | 133 => some (109, aliasMap120)
  | 134 => some (43, aliasMap121)
  | 135 => some (75, aliasMap122)
  | 136 => some (70, aliasMap123)
  | 137 => some (75, aliasMap124)
  | 138 => some (70, aliasMap125)
  | 140 => some (139, aliasMap126)
  | 141 => some (75, aliasMap127)
  | 142 => some (70, aliasMap128)
  | 143 => some (40, aliasMap129)
  | 144 => some (75, aliasMap130)
  | 145 => some (70, aliasMap131)
  | 146 => some (40, aliasMap132)
  | 147 => some (40, aliasMap133)
  | 148 => some (40, aliasMap134)
  | 149 => some (75, aliasMap135)
  | 150 => some (40, aliasMap136)
  | 151 => some (43, aliasMap137)
  | 152 => some (42, aliasMap138)
  | 154 => some (131, aliasMap139)
  | 156 => some (131, aliasMap140)
  | 157 => some (155, aliasMap141)
  | 158 => some (40, aliasMap142)
  | 159 => some (43, aliasMap143)
  | 160 => some (70, aliasMap144)
  | 162 => some (131, aliasMap145)
  | 163 => some (40, aliasMap146)
  | 164 => some (155, aliasMap147)
  | 165 => some (42, aliasMap148)
  | 166 => some (40, aliasMap149)
  | 167 => some (40, aliasMap150)
  | 168 => some (131, aliasMap151)
  | 169 => some (131, aliasMap152)
  | 170 => some (40, aliasMap153)
  | 171 => some (109, aliasMap154)
  | 172 => some (131, aliasMap155)
  | 173 => some (43, aliasMap156)
  | 174 => some (131, aliasMap157)
  | 175 => some (40, aliasMap158)
  | 176 => some (70, aliasMap159)
  | 177 => some (40, aliasMap160)
  | 178 => some (58, aliasMap161)
  | 179 => some (75, aliasMap162)
  | 180 => some (40, aliasMap163)
  | 181 => some (40, aliasMap164)
  | 182 => some (58, aliasMap165)
  | 183 => some (43, aliasMap166)
  | 184 => some (40, aliasMap167)
  | 185 => some (40, aliasMap168)
  | 186 => some (43, aliasMap169)
  | 187 => some (43, aliasMap170)
  | 188 => some (40, aliasMap171)
  | 189 => some (40, aliasMap172)
  | 190 => some (43, aliasMap173)
  | 191 => some (43, aliasMap174)
  | 192 => some (58, aliasMap175)
  | 193 => some (40, aliasMap176)
  | 194 => some (109, aliasMap177)
  | 195 => some (70, aliasMap178)
  | 196 => some (131, aliasMap179)
  | 197 => some (40, aliasMap180)
  | 198 => some (40, aliasMap181)
  | 199 => some (131, aliasMap182)
  | 200 => some (40, aliasMap183)
  | 201 => some (40, aliasMap184)
  | 202 => some (109, aliasMap185)
  | 203 => some (40, aliasMap186)
  | 204 => some (40, aliasMap187)
  | 205 => some (131, aliasMap188)
  | 206 => some (40, aliasMap189)
  | 207 => some (75, aliasMap190)
  | 208 => some (43, aliasMap191)
  | 209 => some (40, aliasMap192)
  | 210 => some (40, aliasMap193)
  | 211 => some (40, aliasMap194)
  | 212 => some (109, aliasMap195)
  | 213 => some (131, aliasMap196)
  | 239 => some (231, aliasMap197)
  | 240 => some (235, aliasMap198)
  | 243 => some (241, aliasMap199)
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
theorem blockRoots_208 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 208 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockRoots_224 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 224 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem blockRoots_240 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 240 5 = true := by decide +kernel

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

theorem joinRoots_0_192 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 192 32 = true :=
  @QFast.merge_blocks (QFast.symCheckRoot rootAliases fastViews fastNodes) 192 16 16 blockRoots_192 blockRoots_208

theorem joinRoots_0_224 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 224 21 = true :=
  @QFast.merge_blocks (QFast.symCheckRoot rootAliases fastViews fastNodes) 224 16 5 blockRoots_224 blockRoots_240

theorem joinRoots_1_0 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 0 64 = true :=
  @QFast.merge_blocks (QFast.symCheckRoot rootAliases fastViews fastNodes) 0 32 32 joinRoots_0_0 joinRoots_0_32

theorem joinRoots_1_64 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 64 64 = true :=
  @QFast.merge_blocks (QFast.symCheckRoot rootAliases fastViews fastNodes) 64 32 32 joinRoots_0_64 joinRoots_0_96

theorem joinRoots_1_128 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 128 64 = true :=
  @QFast.merge_blocks (QFast.symCheckRoot rootAliases fastViews fastNodes) 128 32 32 joinRoots_0_128 joinRoots_0_160

theorem joinRoots_1_192 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 192 53 = true :=
  @QFast.merge_blocks (QFast.symCheckRoot rootAliases fastViews fastNodes) 192 32 21 joinRoots_0_192 joinRoots_0_224

theorem joinRoots_2_0 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 0 128 = true :=
  @QFast.merge_blocks (QFast.symCheckRoot rootAliases fastViews fastNodes) 0 64 64 joinRoots_1_0 joinRoots_1_64

theorem joinRoots_2_128 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 128 117 = true :=
  @QFast.merge_blocks (QFast.symCheckRoot rootAliases fastViews fastNodes) 128 64 53 joinRoots_1_128 joinRoots_1_192

theorem joinRoots_3_0 : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 0 245 = true :=
  @QFast.merge_blocks (QFast.symCheckRoot rootAliases fastViews fastNodes) 0 128 117 joinRoots_2_0 joinRoots_2_128

theorem certifiedRoots : QFast.passBlock (QFast.symCheckRoot rootAliases fastViews fastNodes) 0 245 = true := joinRoots_3_0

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
theorem blockNodes_448 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 448 12 = true := by decide +kernel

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

theorem joinNodes_2_0 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 0 128 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 0 64 64 joinNodes_1_0 joinNodes_1_64

theorem joinNodes_2_128 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 128 128 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 128 64 64 joinNodes_1_128 joinNodes_1_192

theorem joinNodes_2_256 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 256 128 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 256 64 64 joinNodes_1_256 joinNodes_1_320

theorem joinNodes_2_384 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 384 76 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 384 64 12 joinNodes_1_384 blockNodes_448

theorem joinNodes_3_0 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 0 256 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 0 128 128 joinNodes_2_0 joinNodes_2_128

theorem joinNodes_3_256 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 256 204 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 256 128 76 joinNodes_2_256 joinNodes_2_384

theorem joinNodes_4_0 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 0 460 = true :=
  @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 0 256 204 joinNodes_3_0 joinNodes_3_256

theorem certifiedNodes : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 0 460 = true := joinNodes_4_0

def bMatches (z : Option View) : Bool :=
  match z with
  | none => false
  | some v => vg v == (0xfee8eac0eac8aa80 : Word) && vk v == 10 && (vs v).toFinset == Direct64.cols.toFinset

theorem rootNegative : ¬ CoreSigned.build signedOps (0xfee8eac0eac8aa80 : BitVec 64) 10 Direct64.cols.toFinset := by
  have shape : bMatches (QFast.get fastViews 244) = true := by decide +kernel
  cases ev : QFast.get fastViews 244 with
  | none => simp [ev, bMatches] at shape
  | some v =>
    have valid := QFast.symCertified rootAliases fastViews fastNodes certifiedRoots certifiedNodes ev
    simp only [ev,bMatches,Bool.and_eq_true,beq_iff_eq] at shape
    change ¬ CoreSigned.build signedOps (vg v) (vk v) (vs v).toFinset at valid
    rwa [shape.1.1,shape.1.2,shape.2] at valid
end SignedProjection
end PEqualNP.Outside.L_meta_92822_aux

open PEqualNP.Outside.L_meta_92822_aux in
theorem PEqualNP.Outside.L_meta_92822 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276677312 * 2 ^ 32 + 3939019392) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276677312 * 2 ^ 32 + 3939019392) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) :=
  LowerSymSix.finish SignedProjection.rootNegative
