import PEqualNP.Defs





namespace PEqualNP.Outside.L_meta_83889_aux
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
        if kept.length ≤ k then some (z :: kept) else none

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
    have mem : z :: kept ∈ children n ws := by
      apply List.mem_flatMap.mpr
      refine ⟨(a,b,r),hmem,List.mem_flatMap.mpr ⟨z,List.mem_toFinset.mp hop,?_⟩⟩
      simpa only [hzws,ite_false] using
        (List.mem_filterMap.mpr ⟨kept,hkeep,by simp [show kept.length ≤ n by omega]⟩ :
          (z::kept) ∈ ((keepChoices a b r).filterMap fun kept =>
            if kept.length ≤ n then some (z :: kept) else none))
    exact children_ _ mem hraw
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
    | some a => (nv a == vID) && (nk a == k) && (ns a == ws || ns a == ordered ws)
    | none => false
  | 2 =>
    let j := val % 64
    if j < vID then
      match (get views j) with
      | some v => quickCut v g k ws (val/64)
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
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
    have no := closed _ a ha ok.1.1 ok.1.2
    rcases ok.2 with eq | eq
    · exact eq ▸ no
    · rw [eq, perm_set (ordered_perm ws)] at no
      exact no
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
namespace LowerSymSix
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and,[0,1]⟩, ⟨.and,[1,3]⟩, ⟨.and,[7,4]⟩, ⟨.and,[2,3]⟩, ⟨.or,[6,9]⟩, ⟨.or,[3,4]⟩, ⟨.and,[11,5]⟩, ⟨.or,[2,12]⟩, ⟨.and,[0,13]⟩, ⟨.or,[14,8]⟩, ⟨.and,[15,10]⟩],16⟩

theorem size : witness.size = 11 := rfl

theorem monotone : Monotone2 witness := by
  simp [Monotone2,witness]

set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) =
    Nat.testBit (3901270144 * 2 ^ 32 + 3900743808) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel

end LowerSymSix

namespace Direct64
open PEqualNP.CircuitLowerBounds SignedProjection
abbrev W := BitVec 64
abbrev basicOps (a b : W) := signedOps a b
abbrev goal : W := ~~~0xe888a880e880a080
open CoreSigned (build)
def tableB (x : Fin 6 → Bool) :=
  Nat.testBit (3901270144 * 2 ^ 32 + 3900743808) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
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

theorem low (reject : ¬ build basicOps (0xe888a880e880a080 : W) 9 cols.toFinset)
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
    (reject : ¬ CoreSigned.build SignedProjection.signedOps (0xe888a880e880a080 : BitVec 64) 9 Direct64.cols.toFinset) :
∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3901270144 * 2 ^ 32 + 3900743808) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3901270144 * 2 ^ 32 + 3900743808) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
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

def hints (stride bits i : Nat) : Nat := (bits >>> (stride*i)) % (2^stride)

def indexedHints (iw indices vw values i : Nat) : Nat := hints vw values (hints iw indices i)

def v0 : View := ⟨0xff000000, 24, 0xe8000000, [0xaa000000,0xcc000000,0xf0000000], 3, (hints 13 0xe9b32d986ccba69b32d986c)⟩

def v1 : View := ⟨0xff00000000000000, 56, 0xe800000000000000, [0xaa00000000000000,0xcc00000000000000,0xf000000000000000], 3, (hints 14 0x17aece7b38ece7d3aece7b38ec)⟩

def v2 : View := ⟨0xf0f00000, 20, 0xe0800000, [0xa0a00000,0xc0c00000,0xf0000000], 3, (hints 13 0x4d972ab945caba5972ab945c)⟩

def v3 : View := ⟨0xf0f0000000000000, 52, 0xe080000000000000, [0xa0a0000000000000,0xc0c0000000000000,0xf000000000000000], 3, (hints 14 0x376dcd7734dcd7d36dcd7734dc)⟩

def v4 : View := ⟨0xcccc0000, 18, 0xc8800000, [0x88880000,0xc0c00000,0xcc000000], 3, (hints 13 0x8d9726b925c9b659726b925c)⟩

def v5 : View := ⟨0xcc00cc00, 10, 0xc8008000, [0x88008800,0xc000c000,0xcc000000], 3, (hints 12 0x15e3cb3ca3cb6ce3cb3ca3c)⟩

def v6 : View := ⟨0xaaaa00000000, 33, 0xa88000000000, [0x888800000000,0xa0a000000000,0xaa0000000000], 3, (hints 14 0x6659c8e7219c8eb259c8e7219c)⟩

def v7 : View := ⟨0xaaaa0000, 17, 0xa8800000, [0x88880000,0xa0a00000,0xaa000000], 3, (hints 13 0xed5726b915c9b655726b915c)⟩

def v8 : View := ⟨0x808080808080808, 3, 0x808080008000000, [0x800080008000800,0x808000008080000,0x808080800000000], 3, (hints 13 0x10cdb16d836c5d64db16d836c)⟩

def v9 : View := ⟨0xffff00000000, 32, 0xa88000000000, [0xaaaa00000000,0xcccc00000000,0xf0f000000000,0xff0000000000], 4, (hints 14 0x46a69c967249c8e7229c867209c8eb269c967249c8e7229c867209c)⟩

def v10 : View := ⟨0xffff0000, 16, 0xe8800000, [0xaaaa0000,0xcccc0000,0xf0f00000,0xff000000], 6, (hints 13 0x66d972ab945c9ae49722b905c9b65972ab945c9ae49722b905c)⟩

def v11 : View := ⟨0xffff000000000000, 48, 0xe888000000000000, [0xaaaa000000000000,0xcccc000000000000,0xf0f0000000000000,0xff00000000000000], 4, (indexedHints 3 0xc88a88888688 14 0x10ee7d35f4c7d32ccc7330cc)⟩

def v12 : View := ⟨0xff00ff00, 8, 0xe800a000, [0xaa00aa00,0xcc00cc00,0xf000f000,0xff000000], 4, (indexedHints 3 0xcaa20889a208 13 0x45b2d8b6c4b630d1268834)⟩

def v13 : View := ⟨0xff00ff0000000000, 40, 0xe800a80000000000, [0xaa00aa0000000000,0xcc00cc0000000000,0xf000f00000000000,0xff00000000000000], 4, (indexedHints 3 0xa88688888688 14 0x41aef8a6d2aaca6b28ac)⟩

def v14 : View := ⟨0xff000000ff000000, 24, 0xe8000000e8000000, [0xaa000000aa000000,0xcc000000cc000000,0xf0000000f0000000,0xff00000000000000], 3, (indexedHints 3 0x888688888688 13 0x106cba69b32d986c)⟩

def v15 : View := ⟨0xf0f0f0f000000000, 36, 0xe080a08000000000, [0xa0a0a0a000000000,0xc0c0c0c000000000,0xf000f00000000000,0xf0f0000000000000], 4, (indexedHints 3 0xa88688888688 14 0x43aef896d269c967249c)⟩

def v16 : View := ⟨0xf0f00000f0f00000, 20, 0xe0800000e0800000, [0xa0a00000a0a00000,0xc0c00000c0c00000,0xf0000000f0000000,0xf0f0000000000000], 3, (indexedHints 3 0x888688888688 13 0x10eaba5972ab945c)⟩

def v17 : View := ⟨0xcccccccc, 2, 0xc8808080, [0x88888888,0xc0c0c0c0,0xcc00cc00,0xcccc0000], 4, (indexedHints 3 0xc88a88888688 13 0x45a6d8b6c1b6187063821c)⟩

def v18 : View := ⟨0xcccccccc00000000, 34, 0xc888888000000000, [0x8888888800000000,0xc0c0c0c000000000,0xcc00cc0000000000,0xcccc000000000000], 5, (indexedHints 3 0xa88688888688 14 0x7363cc8eb269c8e7229c)⟩

def v19 : View := ⟨0xcccc0000cccc0000, 18, 0xc8880000c8800000, [0x8888000088880000,0xc0c00000c0c00000,0xcc000000cc000000,0xcccc000000000000], 4, (indexedHints 3 0xa88688888688 13 0x2253cc9b659726b925c)⟩

def v20 : View := ⟨0xcc00cc00cc00cc00, 10, 0xc8008800c8008000, [0x8800880088008800,0xc000c000c000c000,0xcc000000cc000000,0xcc00cc0000000000], 4, (indexedHints 3 0xa88688888688 12 0x116bacb6ce3cb3ca3c)⟩

def v21 : View := ⟨0xc0c0c0c0c0c0c0c, 2, 0x808080008000000, [0x808080808080808,0xc000c000c000c00,0xc0c00000c0c0000,0xc0c0c0c00000000], 4, (hints 13 0x9169b26d926c5b629b06d826c5d669b26d926c5b629b06d826c)⟩

def v22 : View := ⟨0xaaaaaaaa, 1, 0xa880a080, [0x88888888,0xa0a0a0a0,0xaa00aa00,0xaaaa0000], 4, (indexedHints 3 0xa88688888688 12 0x11eb6c53451c31c11c)⟩

def v23 : View := ⟨0xaaaaaaaa00000000, 33, 0xa888a88000000000, [0x8888888800000000,0xa0a0a0a000000000,0xaa00aa0000000000,0xaaaa000000000000], 4, (indexedHints 3 0xa88688888688 14 0x46a3cc8eb259c8e7219c)⟩

def v24 : View := ⟨0xaaaa0000aaaa, 1, 0xa8800000a080, [0x888800008888,0xa0a00000a0a0,0xaa000000aa00,0xaaaa00000000], 4, (indexedHints 3 0xa88688888688 12 0x11abac53451c31c11c)⟩

def v25 : View := ⟨0xaaaa0000aaaa0000, 17, 0xa8880000a8800000, [0x8888000088880000,0xa0a00000a0a00000,0xaa000000aa000000,0xaaaa000000000000], 4, (indexedHints 3 0xa88688888688 13 0x23d3cc9b655726b915c)⟩

def v26 : View := ⟨0xa0a0a0a0a0a0a0a, 1, 0x808080008000000, [0x808080808080808,0xa000a000a000a00,0xa0a00000a0a0000,0xa0a0a0a00000000], 4, (hints 13 0x9165b26d916c5b625b06d816c5d665b26d916c5b625b06d816c)⟩

def v27 : View := ⟨0x8888888888888888, 3, 0x8888888088808080, [0x8080808080808080,0x8800880088008800,0x8888000088880000,0x8888888800000000], 4, (indexedHints 3 0xa18408818408 13 0x244bac9b62db06d831c)⟩

def v28 : View := ⟨0xffffffff, 0, 0xe880a080, [0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000], 7, (indexedHints 4 0x96543210765432108654321076543210 12 0x12ab6c53461c51c41c31c21c11c01c)⟩

def v29 : View := ⟨0xffffffff00000000, 32, 0xe888a88000000000, [0xaaaaaaaa00000000,0xcccccccc00000000,0xf0f0f0f000000000,0xff00ff0000000000,0xffff000000000000], 7, (indexedHints 4 0x96543210765432108654321076543210 14 0x7e63cc8eb269c967249c8e7229c867209c)⟩

def v30 : View := ⟨0xffff0000ffff0000, 16, 0xe8880000e8800000, [0xaaaa0000aaaa0000,0xcccc0000cccc0000,0xf0f00000f0f00000,0xff000000ff000000,0xffff000000000000], 7, (indexedHints 4 0x96543210765432108654321076543210 13 0x2553cc9b65972ab945c9ae49722b905c)⟩

def v31 : View := ⟨0xff00ff00ff00ff00, 8, 0xe800a800e800a000, [0xaa00aa00aa00aa00,0xcc00cc00cc00cc00,0xf000f000f000f000,0xff000000ff000000,0xff00ff0000000000], 6, (indexedHints 3 0xeaa20889a208caa20889a208 13 0x10eaeb32d8b6c4b630d1268834)⟩

def v32 : View := ⟨0xf0f0f0f0f0f0f0f, 0, 0x808080008000000, [0xa0a0a0a0a0a0a0a,0xc0c0c0c0c0c0c0c,0xf000f000f000f00,0xf0f00000f0f0000,0xf0f0f0f00000000], 5, (hints 13 0xb569b32d986c9b649b22d906c5b629b12d886c1b609b02d806c5d669b32d986c9b649b22d906c5b629b12d886c1b609b02d806c)⟩

def v33 : View := ⟨0xf0f0f0f0f0f0f0f0, 4, 0xe080a080e080a080, [0xa0a0a0a0a0a0a0a0,0xc0c0c0c0c0c0c0c0,0xf000f000f000f000,0xf0f00000f0f00000,0xf0f0f0f000000000], 4, (indexedHints 3 0xa88688888688a88688888688 12 0x142e7853461c51c41c)⟩

def v34 : View := ⟨0xcccccccccccccccc, 2, 0xc8888880c8808080, [0x8888888888888888,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xcccc0000cccc0000,0xcccccccc00000000], 7, (indexedHints 3 0xe88a88888688c88a88888688 13 0x138aeb26d8b6c1b6187063821c)⟩

def v35 : View := ⟨0xaaaaaaaaaaaaaaaa, 1, 0xa888a880a880a080, [0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xaaaa0000aaaa0000,0xaaaaaaaa00000000], 7, (indexedHints 3 0xc88688888688a88688888688 12 0x2adbacb6c53451c31c11c)⟩

def v36 : View := ⟨0xffffffffffffffff, 0, 0xe888a880e880a080, [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000], 9, (indexedHints 4 0xa654321076543210865432107654321096543210765432108654321076543210 12 0x2b9bacb6c53461c51c41c31c21c11c01c)⟩

def n0 : Node := ⟨0, 3, [0xaa000000,0xcc000000,0xf0000000], (indexedHints 3 0x551d8dab2798bc6ceb0a331a408 13 0xc3a65d34f186cd3665b38f1c74)⟩

def n1 : Node := ⟨1, 3, [0xaa00000000000000,0xcc00000000000000,0xf000000000000000], (indexedHints 3 0x551d8dab2798bc6ceb0a331a408 14 0xe3d39f4ebe38ecebb39ecf3e3cf4)⟩

def n2 : Node := ⟨2, 3, [0xa0a00000,0xc0c00000,0xf0000000], (indexedHints 3 0x551d8dab2798bc6ceb0a331a408 13 0xa3a55d2cf145cb2e55738f1c74)⟩

def n3 : Node := ⟨3, 3, [0xa0a0000000000000,0xc0c0000000000000,0xf000000000000000], (indexedHints 3 0x551d8dab2798bc6ceb0a331a408 14 0xd3d35f4dbe34dcdb735dcf3e3cf4)⟩

def n4 : Node := ⟨4, 3, [0x88880000,0xc0c00000,0xcc000000], (indexedHints 3 0x551d8dab2798bc6ceb0a331a408 13 0x9364db2cf125cb2e4d734f1a6c)⟩

def n5 : Node := ⟨5, 3, [0x88008800,0xc000c000,0xcc000000], (indexedHints 3 0x551d8dab2798bc6ceb0a331a408 13 0x5362db1cf0a3c71e2cf34f1a6c)⟩

def n6 : Node := ⟨6, 3, [0x888800000000,0xa0a000000000,0xaa0000000000], (indexedHints 3 0x551d8dab2798bc6ceb0a331a408 14 0x86b23ac96d219c967239ca6d29ac)⟩

def n7 : Node := ⟨7, 3, [0x88880000,0xa0a00000,0xaa000000], (indexedHints 3 0x551d8dab2798bc6ceb0a331a408 13 0x8b64db2ae915caae4d732e996c)⟩

def n8 : Node := ⟨8, 3, [0x800080008000800,0x808000008080000,0x808080800000000], (indexedHints 3 0x551d8dab2798bc6ceb0a331a408 14 0xeb0bac4f3036c4db0b6c8f323ac)⟩

def n9 : Node := ⟨10, 3, [0x7f000000,0xaaaa0000,0xcccc0000,0xf0f00000], (hints 13 0x8ae45726b996c92e49726b9a6ca2e5172ab9c749b64d72ae935c8b655726d955c93659726d965c)⟩

def n10 : Node := ⟨10, 4, [0x80800000,0xaaaa0000,0xcccc0000,0xf0f00000,0xff000000], (hints 13 0x22e936caba4db22d916c9b655d32d9974d3c65b24d926c9b659e34d9874cba69b30d986ccb671d004b36c0814db26b935caae5572cb965c)⟩

def n11 : Node := ⟨10, 4, [0x70700000,0xaaaa0000,0xcccc0000,0xf0f00000,0xff000000], (indexedHints 4 0x6896ff89ee64dd8cbb61aa4298987654332100 13 0x8b645724d967892e61b2ae936ccba4d738f196caae71d34d965c)⟩

def n12 : Node := ⟨10, 3, [0x70f00000,0xaaaa0000,0xcccc0000,0xff000000], (hints 13 0xaae45b26d955cb2e49b26d965ca2e5172ab9c749ae4db2ae935c8ae45726b996c92e49726b9a6c)⟩

def n13 : Node := ⟨10, 4, [0x88000000,0xaaaa0000,0xcccc0000,0xf0f00000,0xff000000], (hints 13 0x26b9174aba4d72ab9574b3c55722b915c9ae65d2cb9474aba59724b925c9ae69e28b945caae71d26d936c018cd7021535ccb655734d965c)⟩

def n14 : Node := ⟨10, 4, [0x77000000,0xaaaa0000,0xcccc0000,0xf0f00000,0xff000000], (indexedHints 4 0x68763f83ee670d80cc6baa3298767653432010 13 0x8b645724d925cd3c5172ae936ccba4d738f196caae71d34d965c)⟩

def n15 : Node := ⟨10, 3, [0x88880000,0xa0a00000,0xc0c00000,0xff000000], (hints 13 0x83c4db2cf136c83a4db2ae936c9ae4d7023d87483641b26d9574aae557023d86cb2e597022586c)⟩

def n16 : Node := ⟨10, 4, [0x88880000,0xa0a00000,0xcccc0000,0xf0f00000,0xff000000], (indexedHints 4 0x67677676ee5dc767bb9a1988760540332210 13 0x61e007b4749ae71e38e926c9b655d34f010aaae5970225a6c)⟩

def n17 : Node := ⟨10, 3, [0x88880000,0xaa000000,0xcc000000,0xf0f00000], (hints 13 0x83c4d728f135c83a4d728e935c9b64db023d47482e41726b9974a2e65b023d45ca2e69b022545c)⟩

def n18 : Node := ⟨10, 4, [0x88880000,0xaa000000,0xcccc0000,0xf0f00000,0xff000000], (indexedHints 4 0x5445ee8d5454ccb5459a1908706654330210 13 0x51e008b36cc3a71e38e967808149726b9974a2e69b022565c)⟩

def n19 : Node := ⟨10, 4, [0x88880000,0xaaaa0000,0xc0c00000,0xf0f00000,0xff000000], (indexedHints 5 0x89cc781da77bcee3b58c2ad2a12508398252046310400 13 0x22e94789ae51d2cf187401ef1e38e916c9b655d32e810aaae047b2d965c)⟩

def n20 : Node := ⟨10, 4, [0x88880000,0xaaaa0000,0xcc000000,0xf0f00000,0xff000000], (indexedHints 5 0x2c505841e5595ce434ac2ad2a12428384c62902310400 13 0x22e936cc3c51d008b874d3c71e38e957408145726b9974cb6047aab945c)⟩

def n21 : Node := ⟨10, 5, [0x88880000,0xaaaa0000,0xcccc0000,0xf0f00000,0xff000000], (indexedHints 5 0x85a0cd6996b435036b4ab595adbad63420a631508b18c26b433a85ada4e6242030905088c20110465288427b5ae5adcd6b16b521093192841cc6108822904300820 13 0x2881368e8049b3c61d0083a7801c840a6d8035aba00b421535c014e5d38f155c089047b8e965c)⟩

def n22 : Node := ⟨10, 4, [0x4c4c0000,0xaaaa0000,0xcccc0000,0xf0f00000,0xff000000], (indexedHints 4 0xf9893893ee36dd9c2b62aa3198987655432100 13 0x8ba45724d9678c3a51726d9574d3c65d26b996caae69b38e965c)⟩

def n23 : Node := ⟨10, 3, [0x4ccc0000,0xaaaa0000,0xf0f00000,0xff000000], (hints 13 0x9ae4db2ae935cb2e49b26d965c92e49726b9a6caae45b26d955c8ae45726b996ca2e5172ab9c74)⟩

def n24 : Node := ⟨10, 4, [0xa0000000,0xaaaa0000,0xcccc0000,0xf0f00000,0xff000000], (hints 13 0x26b936cb3c4d72ab916c9b655722b915c9ae65b2cb926c9b659724b925c9ae69b28b945caae71e2ae936ccba4d700bb55c08955738e965c)⟩

def n25 : Node := ⟨10, 4, [0x5f000000,0xaaaa0000,0xcccc0000,0xf0f00000,0xff000000], (indexedHints 4 0x4dc42332bb430110aa41992877645432321010 13 0x22e95748ae49728b9c789b669e32e935ccb655734d965c)⟩

def n26 : Node := ⟨10, 3, [0xa0a00000,0xaa000000,0xcccc0000,0xf0000000], (indexedHints 4 0x7ba729528727065044030210 13 0x83c49e2ae906caae65d023d05ccb649b021525c)⟩

def n27 : Node := ⟨10, 4, [0xa0a00000,0xaa000000,0xcccc0000,0xf0f00000,0xff000000], (indexedHints 4 0xdd8c43343443bb2a12943408706655430210 13 0x24f006993669e30d967808149728b955ccb669b021565c)⟩

def n28 : Node := ⟨10, 4, [0xa0a00000,0xaaaa0000,0xc0c00000,0xcccc0000,0xff000000], (indexedHints 5 0x8c4c7819a67bdce3358c22d2a12506398242906310400 13 0x22d9278aae49b2cf186c01ee9e34d9174aba4db022596c9ae047b2e965c)⟩

def n29 : Node := ⟨10, 4, [0xa0a00000,0xaaaa0000,0xcccc0000,0xf0000000,0xff000000], (indexedHints 5 0x89d303a52f625ce3b56c22d2a4a047308452086310400 13 0x2ae916cc3c49b00d3a78d3661b2ab9c789b6040b2e811e8ae4d732d925c)⟩

def n30 : Node := ⟨10, 5, [0xa0a00000,0xaaaa0000,0xcccc0000,0xf0f00000,0xff000000], (indexedHints 5 0x36b54b5a9adc2d665988db916b334c4510c331946258825d433a856ba4e611046a50842118c184826346107b5ae5adcd6b16b109225250631c84398c52104300820 13 0x758b601c64d806db3c61b0083c78032840aae80619b669e26b8059089557005396c085047b4d965c)⟩

def n31 : Node := ⟨10, 4, [0x44cc0000,0xaaaa0000,0xcccc0000,0xf0f00000,0xff000000], (indexedHints 4 0x5f75eed7545d1c71bb5a911287665454331210 13 0x8ba45b32d947492e69e30d9678aba4db26b9974aae71d2cb9a6c)⟩

def n32 : Node := ⟨10, 4, [0x50f00000,0xaaaa0000,0xcccc0000,0xf0f00000,0xff000000], (indexedHints 4 0xd5c53b5323321a510110993875654432321010 13 0x22e99748b649b28b9c78b3c55d26d935caae65b2cb9a6c)⟩

def n33 : Node := ⟨10, 4, [0xaa000000,0xaaaa0000,0xcc000000,0xcccc0000,0xf0f00000], (indexedHints 5 0x8c4f079d27715ad3b16b2a8091810711c453148418820 13 0x22b997493c65b24b9a78a2e0116cf11749ae044aab936c08f55d34d965c)⟩

def n34 : Node := ⟨10, 4, [0xaa000000,0xaaaa0000,0xcccc0000,0xf0000000,0xf0f00000], (indexedHints 5 0x89e103bc4e589ad3b00b2814a1246741c6628c8218820 13 0x32e915ccb651e24b8069b3c51738f010a9ae55d023d16c9b655724d965c)⟩

def n35 : Node := ⟨10, 5, [0xaa000000,0xaaaa0000,0xcccc0000,0xf0f00000,0xff000000], (indexedHints 5 0x97a5635adeb4e124790c3319e625c864d88bb112932cc00806f784210a6a09d4094d273092408480424610085c17b9ab5b12962d6a4a50631c84398c52102310400 13 0x89042c5724b806dd3c5170093c78b3c4db010210acba01866b807d08965b006b55c08169b023d65c)⟩

def n36 : Node := ⟨10, 4, [0x2a2a0000,0xaaaa0000,0xcccc0000,0xf0f00000,0xff000000], (indexedHints 4 0xe9c9dd9c47640890bb06aa0398987655432210 13 0x45d22d957492e51726d9678cba69e26b996ce3c55734d965c)⟩

def n37 : Node := ⟨10, 3, [0x2aaa0000,0xcccc0000,0xf0f00000,0xff000000], (hints 13 0x9ae4db2ae935caae45b26d955c8ae45726b996cb2e49b26d965c92e49726b9a6ca2e5172ab9c74)⟩

def n38 : Node := ⟨10, 4, [0xaaaa0000,0xc0000000,0xcccc0000,0xf0f00000,0xff000000], (hints 13 0x26b936caba4d72ab916c9b655722b915c9ae65b2cf136cd3c4d738f155cb2e49b26d965c92e49726b9a6ca2e5172ab9c74b2e025423d65c)⟩

def n39 : Node := ⟨10, 4, [0x3f000000,0xaaaa0000,0xcccc0000,0xf0f00000,0xff000000], (indexedHints 4 0x45542332aa4301109941882766545432321010 13 0x45724b945ce3a4db32e935ccb655734d965c)⟩

def n40 : Node := ⟨10, 3, [0xaaaa0000,0xc0c00000,0xcc000000,0xf0000000], (indexedHints 4 0x469416911481376335432210 13 0x22410a83a45d20d916cb2e41722b9a6c)⟩

def n41 : Node := ⟨10, 4, [0xaaaa0000,0xc0c00000,0xcc000000,0xf0f00000,0xff000000], (indexedHints 4 0xdd9cbb4a6419817714613003033035432210 13 0x22e80a18b665d2ae81028ae042b0d996cb2e5172ab9a6c)⟩

def n42 : Node := ⟨10, 4, [0xaaaa0000,0xc0c00000,0xcccc0000,0xf0000000,0xff000000], (indexedHints 5 0x821ef439a65b428604265854a2250421cc42908310820 13 0x11748b602872d810208945724d936cc3a65d30d965ce3a49726b9a6c)⟩

def n43 : Node := ⟨10, 5, [0xaaaa0000,0xc0c00000,0xcccc0000,0xf0f00000,0xff000000], (indexedHints 5 0xcae56e72eb5c39c875cf5b9dceb56a741d8b5a108a35b373a6d6c9ce422235c50c80cf0138406bc0e709a202c026084b1014029d2240847114c500c022084310020 13 0x22e80a98b60296ae809d08102666b955c9364db2cf010acba01c70d8112cb601378e809108f5970053a6c)⟩

def n44 : Node := ⟨10, 4, [0x22aa0000,0xaaaa0000,0xcccc0000,0xf0f00000,0xff000000], (indexedHints 4 0x5e852872dd5cbba7545a292387665454232100 13 0x45d22b997493669b30d9574b3c4db26b9a78e3c55732d965c)⟩

def n45 : Node := ⟨10, 4, [0x30f00000,0xaaaa0000,0xcccc0000,0xf0f00000,0xff000000], (indexedHints 4 0x65653a53233219510110883765654432321010 13 0x45b24d945ce3a55d26d935caae65b2cb9a6c)⟩

def n46 : Node := ⟨10, 4, [0xaaaa0000,0xcc000000,0xcccc0000,0xf0000000,0xf0f00000], (indexedHints 5 0x825ef4b886610296a426605645292801cc02948300820 13 0x11748ae02842141128b649726b9a6ca3a55d28b955ce3a49b26d965c)⟩

def n47 : Node := ⟨10, 5, [0xaaaa0000,0xcc000000,0xcccc0000,0xf0f00000,0xff000000], (indexedHints 5 0xb72eafcd5ce5e16749dee725294aee7adceb5dab54a6837526a5496b929515ad2f80ce7038027884e101a012d805300b5894229d004a007394c500c022084310020 13 0x22e80b98ae02972e936c05a842813396c08155d010b25c9ae69e022545caae01478e80b108f69b006b65c)⟩

def n48 : Node := ⟨10, 4, [0xaaa0000,0xaaaa0000,0xcccc0000,0xf0f00000,0xff000000], (indexedHints 4 0x47842e72dd4c7b784a45212978764543212100 13 0x45b22b996ca3a61d38e96789b655d34f135ccba55738f165c)⟩

def n49 : Node := ⟨10, 4, [0xccc0000,0xaaaa0000,0xcccc0000,0xf0f00000,0xff000000], (indexedHints 4 0x46546565434319618847011065654343221010 13 0x24d925cd364db2ae935ccba5572cb9c74)⟩

def n50 : Node := ⟨10, 5, [0xaaaa0000,0xcccc0000,0xf0000000,0xf0f00000,0xff000000], (indexedHints 5 0xa62a0e7318c6334673990c994a138548628e70ae2a2ac26584a552b4148419843208a221b86883d0e70da34296362c6a52128198603800600ca3008830906210020 13 0x55d32e916c05cc57015396c06284481321029364db011210a92e4d700eba6c06084780c345cb2e55738f1c74)⟩

def n51 : Node := ⟨10, 6, [0xaaaa0000,0xcccc0000,0xf0f00000,0xff000000], (indexedHints 5 0x6aeeb952106d2f7d2e0b38e0394ef93ce10c0ee33cd7668e9638d6bace9329204921d12a210791c42a16c6912c2916b5212828066390262906310020 13 0x3262d80bdaba457015b974cb6040a4d936c046d9e021525c9ae01e74f1a6c089517023d65caae01578f1c74)⟩

def n52 : Node := ⟨18, 3, [0x8888888800000000,0xc0c0c0c000000000,0xcc80cc8000000000,0xcccc000000000000], (indexedHints 4 0x7ab7caba9987165144132210 14 0x2af8bbe23cc8e736f88eb22cceab269ccb32a9cba72aac)⟩

def n53 : Node := ⟨18, 3, [0x4c004c0000000000,0x8888888800000000,0xc0c0c0c000000000,0xcccc000000000000], (indexedHints 4 0x37630ba09938576553432010 14 0x8b3369c8a72aac8f32ef88eb36f88e722acba7269c)⟩

def n54 : Node := ⟨18, 3, [0x8888888800000000,0xc0c0c0c000000000,0xcc00cc0000000000,0xcccc808000000000], (indexedHints 4 0x3893aa987363551014312210 14 0x239cbbe23cccbe36f89a722ac8eb329cda72aac)⟩

def n55 : Node := ⟨18, 3, [0x4c4c000000000000,0x8888888800000000,0xc0c0c0c000000000,0xcc00cc0000000000], (indexedHints 4 0x36b30a908837564653432010 14 0xdbe22acba7229caab23ac8f32ef88e722ccda7269c)⟩

def n56 : Node := ⟨18, 4, [0x8080808000000000,0x8888888800000000,0xc0c0c0c000000000,0xcc00cc0000000000,0xcccc000000000000], (indexedHints 5 0x8b1148b12c04f129cd531825a928394c52086208400 14 0x2af8bbe32f8dbe22cceab22accb32aacebe2eac03740d98f300d503463ac8e7269c)⟩

def n57 : Node := ⟨18, 3, [0x8888888800000000,0xc0c0c0c000000000,0xc800c80000000000,0xcccc000000000000], (indexedHints 4 0x9ba91ba11981376335432210 14 0x8f32ef88eb36f88b3369c8ab2e9c9a7229c8e72eac)⟩

def n58 : Node := ⟨18, 3, [0xc800c800000000,0x8888888800000000,0xc0c0c0c000000000,0xcccc000000000000], (indexedHints 4 0x467419814140376345431210 14 0x9b7369cbbe23cccbe239c8eb2e9c9a722ac)⟩

def n59 : Node := ⟨18, 3, [0x8888888800000000,0xc0c0c0c000000000,0xc8c8000000000000,0xcc00cc0000000000], (indexedHints 4 0x9b8b1ba11981376335432210 14 0x8eb36f88f32ef88ab2e9c8b3369c9a7229c8e72aac)⟩

def n60 : Node := ⟨18, 3, [0xc8c800000000,0x8888888800000000,0xc0c0c0c000000000,0xcc00cc0000000000], (indexedHints 4 0x46541a914148676345431210 14 0x26bcba72eacbbe23acabe239c8f3369c9a722cc)⟩

def n61 : Node := ⟨18, 4, [0x8888888800000000,0xc0c0c0c000000000,0xc8c8c8c800000000,0xcc00cc0000000000,0xcccc000000000000], (indexedHints 5 0x298b5320c7a9ca6898b1094912041398212902308820 14 0xf103b40e903963ccbbe23acdbe3af89b7369c9af2e9caab239c9a72eac)⟩

def n62 : Node := ⟨18, 4, [0x808080800000000,0x8888888800000000,0xc0c0c0c000000000,0xcc00cc0000000000,0xcccc000000000000], (indexedHints 4 0x4654e656d4340cb00a90807656543432210 14 0x2af8cbe26dcda726bcba7229cebe23ccbbe23acdbe239caab269c)⟩

def n63 : Node := ⟨18, 4, [0x4040404000000000,0x8888888800000000,0xc0c0c0c000000000,0xcc00cc0000000000,0xcccc000000000000], (indexedHints 4 0x3563156113417cb7aa39817656543432100 14 0x22cceab22accb3229caab2ef88f336f88eb3af88e7269c)⟩

def n64 : Node := ⟨18, 3, [0x8888888800000000,0xc8c0c8c000000000,0xcc00cc0000000000,0xcccc000000000000], (indexedHints 4 0xcbab1ba11981376335432210 14 0x26f88f32ef88eb36f88b3369c9ab2e9c9a7229c8e732cc)⟩

def n65 : Node := ⟨18, 3, [0x40c040c000000000,0x8888888800000000,0xcc00cc0000000000,0xcccc000000000000], (indexedHints 4 0x46547ba77987165114312210 14 0x8b3369c8ab2e9c9a723ccbbe23acdbe229c8e72aac)⟩

def n66 : Node := ⟨18, 3, [0x8888888800000000,0xc0c0c0c000000000,0xcc00cc0000000000,0xcccc880000000000], (indexedHints 4 0xccab1ba11981376335432210 14 0x23ac8f32ef8cbe36f8aab369ccab2e9c9a7229c8e73aac)⟩

def n67 : Node := ⟨18, 3, [0x44cc000000000000,0x8888888800000000,0xc0c0c0c000000000,0xcc00cc0000000000], (indexedHints 4 0x36b30a908837564653432010 14 0xdbe22acba7229caab23ac8f32ef88e722ccda7269c)⟩

def n68 : Node := ⟨18, 4, [0x8800880000000000,0x8888888800000000,0xc0c0c0c000000000,0xcc00cc0000000000,0xcccc000000000000], (indexedHints 5 0x44d0308d0109ec101cd0018b52849418e62948218820 14 0x9be2ef8cbe22ccda736f8ba7229ccb3010d04263cc8eb0105040639caab269c)⟩

def n69 : Node := ⟨18, 3, [0x8888888800000000,0xc080c08000000000,0xcc00cc0000000000,0xcccc000000000000], (indexedHints 4 0x8a981a911871065044332210 14 0x23ccbbe23acebe22cceab22acba7229c8e72aac)⟩

def n70 : Node := ⟨18, 3, [0xc080c0800000000,0x8888888800000000,0xcc00cc0000000000,0xcccc000000000000], (indexedHints 4 0x356309800270165114312010 14 0x8b7329cba72ef88f332f88eb2aac8e7229c)⟩

def n71 : Node := ⟨18, 3, [0x8888888800000000,0xc0c0c0c000000000,0xcc00cc0000000000,0xcc88000000000000], (indexedHints 4 0x9ba91ba11981376335432210 14 0x8f32ef88eb3af88b33aac8ab2e9c9a7229c8e72aac)⟩

def n72 : Node := ⟨18, 3, [0xcc8800000000,0x8888888800000000,0xc0c0c0c000000000,0xcc00cc0000000000], (indexedHints 4 0x467461994841676345432210 14 0xba72abc9be23acbbe239c8f3269caab22cc)⟩

def n73 : Node := ⟨18, 4, [0x8888888800000000,0xc0c0c0c000000000,0xcc00cc0000000000,0xcc88cc8800000000,0xcccc000000000000], (indexedHints 4 0xcfce4cb4d41cb1a11914810760554031210 14 0x48411ddbe23ccbbe01190457af8abb3aac9a723acba72abc8e72aac)⟩

def n74 : Node := ⟨18, 4, [0x88008800000000,0x8888888800000000,0xc0c0c0c000000000,0xcc00cc0000000000,0xcccc000000000000], (indexedHints 4 0xd54525422c826ba69682726545433212100 14 0x9be32f8abb3aac8ab36f8aaf2aac8f32ef88eb239cebe269c)⟩

def n75 : Node := ⟨18, 4, [0x4400440000000000,0x8888888800000000,0xc0c0c0c000000000,0xcc00cc0000000000,0xcccc000000000000], (indexedHints 4 0x4674267224320cb0a409928767654323210 14 0x22ccda722ac8a732ccbbe23ccdbe23acebe239caab269c)⟩

def n76 : Node := ⟨18, 3, [0x8888888800000000,0xc8c8c0c000000000,0xcc00cc0000000000,0xcccc000000000000], (indexedHints 4 0x9ca91ba11981376335432210 14 0x26f88f32ef88eb36f89b3369c8ab2e9c9a7229c8e72aac)⟩

def n77 : Node := ⟨18, 3, [0x4040c0c000000000,0x8888888800000000,0xcc00cc0000000000,0xcccc000000000000], (indexedHints 4 0x46547ba77987165114312210 14 0x8b3369c8ab2e9c9a723ccbbe23acdbe229c8e72aac)⟩

def n78 : Node := ⟨18, 3, [0x8888888800000000,0xc0c0c0c000000000,0xcc88cc0000000000,0xcccc000000000000], (indexedHints 4 0x9ca91ba11981376335432210 14 0x23ccabe2ef88eb36f8ab3369c8ab2e9c9a7229c8e72aac)⟩

def n79 : Node := ⟨18, 3, [0x4400cc0000000000,0x8888888800000000,0xc0c0c0c000000000,0xcccc000000000000], (indexedHints 4 0x37630ba09938576553432010 14 0x8b3369c8a72aac8f32ef88eb36f88e722acba7269c)⟩

def n80 : Node := ⟨18, 4, [0x8888000000000000,0x8888888800000000,0xc0c0c0c000000000,0xcc00cc0000000000,0xcccc000000000000], (indexedHints 5 0x162e28a0e108af101cd0316052849420e53148218820 14 0x9be2af8dbe2ef8da722acba7229caab23cc04f41398eb013504c639ccb3269c)⟩

def n81 : Node := ⟨18, 3, [0x8888888800000000,0xc0c0808000000000,0xcc00cc0000000000,0xcccc000000000000], (indexedHints 4 0x4a841a911481076655432210 14 0x23ccebe36f88b3369c8ab23accb3229c8e72aac)⟩

def n82 : Node := ⟨18, 3, [0xc0c080800000000,0x8888888800000000,0xcc00cc0000000000,0xcccc000000000000], (indexedHints 4 0x35630a900870165114312010 14 0x32ccda722bcaa72af88f336f88eb2aac8e7229c)⟩

def n83 : Node := ⟨18, 3, [0x8888888800000000,0xc0c0c0c000000000,0xcc00880000000000,0xcccc000000000000], (indexedHints 4 0x4a841a911481376335432210 14 0x23ccebe36f88b3369c8ab23ac9a7229c8e732cc)⟩

def n84 : Node := ⟨18, 3, [0xcc008800000000,0x8888888800000000,0xc0c0c0c000000000,0xcccc000000000000], (indexedHints 4 0x356309883730165134312210 14 0xcb3369c8af26f88f336f88e7269c8eb22ac)⟩

def n85 : Node := ⟨18, 4, [0x8888888800000000,0xc0c0c0c000000000,0xcc00cc0000000000,0xcccc000000000000,0xcccc888800000000], (indexedHints 4 0xe6d33c3683b11a169113817760534301210 14 0x2ef8054414d0524145ebe36f89a723ccda732ec8eb32dc8e732cc)⟩

def n86 : Node := ⟨18, 4, [0x888800000000,0x8888888800000000,0xc0c0c0c000000000,0xcc00cc0000000000,0xcccc000000000000], (indexedHints 4 0x4c942b922432a6948462726554343212100 14 0x26f8abe22ccbbe32eccb732cc8f323acdbe239cebe269c)⟩

def n87 : Node := ⟨18, 4, [0x4444000000000000,0x8888888800000000,0xc0c0c0c000000000,0xcc00cc0000000000,0xcccc000000000000], (indexedHints 4 0x465426322452c600ba09928765454323210 14 0x22cc8ab2e9c8a72aacbbe23ccdbe23acebe239ccb3269c)⟩

def n88 : Node := ⟨18, 3, [0x8888888800000000,0xc000c00000000000,0xccc0ccc000000000,0xcccc000000000000], (indexedHints 4 0x49a4b9a984076055430210 14 0x9be2ef88f323bc8b3369c8a7239ccb326bcba7269c)⟩

def n89 : Node := ⟨18, 4, [0x8888888800000000,0xc000c00000000000,0xc0c0c0c000000000,0xcc00cc0000000000,0xcccc000000000000], (indexedHints 4 0x5bc53bc335dcbcba5930870065044320110 14 0x586ef88f336f8ebe22ccda722ac8eb229c8e72aacbaf269c)⟩

def n90 : Node := ⟨18, 4, [0x8888888800000000,0xc0c0c0c000000000,0xcc00cc0000000000,0xccc0ccc000000000,0xcccc000000000000], (indexedHints 4 0xbabaeabaddcaba998761541311310210110 14 0x26f88eb2af8bbe23cc8e736f8ebe01618b3369ccb32e9c9a72aac)⟩

def n91 : Node := ⟨18, 3, [0x8888888800000000,0xc0c0c0c000000000,0xcc00cc0000000000,0xcccc00c000000000], (indexedHints 4 0x375399876353011014312110 14 0x8e72ef88f323bc9be22ac8eb329c9a72aac)⟩

def n92 : Node := ⟨18, 3, [0x8888888800000000,0xc0c0c0c000000000,0xcc00cc0000000000,0xcc0c000000000000], (indexedHints 4 0x9ba91ba11981376335432210 14 0x8f32ef88eb3af88b33aac8ab2e9c9a7229c8e72aac)⟩

def n93 : Node := ⟨18, 4, [0xc000c000000000,0x8888888800000000,0xc0c0c0c000000000,0xcc00cc0000000000,0xcccc000000000000], (indexedHints 4 0x35d3e5d5cb31a9118310110756543221010 14 0x2af8bbe23bcebe22ccda722ac05c416d8f336f88eb239c9a72aac)⟩

def n94 : Node := ⟨18, 3, [0x8888888800000000,0xc0c0c0c000000000,0xcc00cc0000000000,0xcccc0c0000000000], (indexedHints 4 0xaa9818611761305330432210 14 0x23acbbe23cc8ef2af8da72e9c9a7229c8e72aac)⟩

def n95 : Node := ⟨18, 3, [0x8888888800000000,0xc0c0c0c000000000,0xc0cc000000000000,0xcc00cc0000000000], (indexedHints 4 0x9b8b1ba11981376335432210 14 0x8eb36f88f32ef88ab2e9c8b3369c9a7229c8e72aac)⟩

def n96 : Node := ⟨18, 4, [0xc000c0000000000,0x8888888800000000,0xc0c0c0c000000000,0xcc00cc0000000000,0xcccc000000000000], (indexedHints 4 0xf5e525e2dc20ba001908821756544321010 14 0x9be2ef88ef36f88b3369cba7229c05f41798f323acebe239caab269c)⟩

def n97 : Node := ⟨18, 3, [0x8888888800000000,0xc0c0000000000000,0xcc00cc0000000000,0xccccc0c000000000], (hints 14 0x8eb239cdbe239c8f7239c9be23acbbe23ac8a7229c8e72aac9a722acba7269c9a726dcda7269c)⟩

def n98 : Node := ⟨18, 4, [0x8888888800000000,0xc0c0000000000000,0xc0c0c0c000000000,0xcc00cc0000000000,0xcccc000000000000], (indexedHints 4 0xacba3ce3ab3dcbaba930870065044320110 14 0x185bbe23ccdbe23acebe22cceab22acba7229c8e72aacdb7269c)⟩

def n99 : Node := ⟨18, 4, [0x8888888800000000,0xc0c0c0c000000000,0xcc00cc0000000000,0xcccc000000000000,0xccccc0c000000000], (indexedHints 4 0xee67766db6ccba986760110154113210110 14 0x23cc9be239cbbe3af806172f8dbe23accb3369c8ab2e9c9a72aac)⟩

def n100 : Node := ⟨18, 3, [0x8888888800000000,0xc0c0c0c000000000,0xcc00ccc000000000,0xcccc000000000000], (indexedHints 4 0x7ab7caba9987165141132110 14 0x23dc9be23cc8e736f88eb22cceab22accb32a9c9a726ac)⟩

def n101 : Node := ⟨18, 3, [0x8888888800000000,0xc0c0c0c000000000,0xcc000c0000000000,0xcccc000000000000], (indexedHints 4 0x4a841a911481376335432210 14 0x23ccebe36f88b3369c8ab23ac9a7229c8e72aac)⟩

def n102 : Node := ⟨18, 4, [0xc0c000000000,0x8888888800000000,0xc0c0c0c000000000,0xcc00cc0000000000,0xcccc000000000000], (indexedHints 4 0x36c3fe6d3c31ba119810110765343221010 14 0x8f73af8cbe36f88b33aac8ab2e9cbbe23cc06541918eb239c9a72aac)⟩

def n103 : Node := ⟨18, 3, [0x8888888800000000,0xc0c0c0c000000000,0xcc0ccc0000000000,0xcccc000000000000], (indexedHints 4 0x9ca91ba11981376335432210 14 0x23cc8f72ef88eb32f8ab3369c8ab2e9c9a7229c8e72aac)⟩

def n104 : Node := ⟨18, 3, [0x8888888800000000,0xc000cc0000000000,0xc0c0c0c000000000,0xcccc000000000000], (indexedHints 4 0x4ba49ba99484076055430210 14 0x8f32ef88eb36f88b3369c8a7239caab22acba7269c)⟩

def n105 : Node := ⟨18, 4, [0xc0c000000000000,0x8888888800000000,0xc0c0c0c000000000,0xcc00cc0000000000,0xcccc000000000000], (indexedHints 5 0x120e23dc2111a20058002d404a44839cc42906208020 14 0x26f88f72ef8dbe369c8ab2e9c8a72aac8f301a106763acebe239ccb3269c)⟩

def n106 : Node := ⟨18, 3, [0x8888888800000000,0xc0c0c0c000000000,0xcc00000000000000,0xcccccc0000000000], (hints 14 0x8fb23ac8e723acebe239c8e72af8bbe239c9a722acba7269c9a72aeceab269c8a7229c8e72aac)⟩

def n107 : Node := ⟨18, 4, [0x8888888800000000,0xc0c0c0c000000000,0xcc00000000000000,0xcc00cc0000000000,0xcccc000000000000], (indexedHints 4 0xabedbca1b911a9119913873365334432210 14 0x1a9bbe36f88f323acebe22ccda722acba73aec9a7229c8e72aac)⟩

def n108 : Node := ⟨18, 4, [0x8888888800000000,0xc0c0c0c000000000,0xcc00cc0000000000,0xcccc000000000000,0xcccccc0000000000], (indexedHints 4 0xddcc86b1aa1198117613003354330032210 14 0x8f323ac06a7af8abe2ef8cbe36f8cb33aac9a7229c8e72aac)⟩

def n109 : Node := ⟨18, 3, [0x8888888800000000,0xc0c0ccc000000000,0xcc00cc0000000000,0xcccc000000000000], (indexedHints 4 0xcbab1ba11981376335432210 14 0x23ec8f32af88eb36f88b3369c9ab2a9c9a7229c8e732cc)⟩

def n110 : Node := ⟨18, 3, [0x8888888800000000,0xc0c000c000000000,0xcc00cc0000000000,0xcccc000000000000], (indexedHints 4 0x4a841a911481376335432210 14 0x23ccebe36f88b3369c8ab23ac9a7229c8e72aac)⟩

def n111 : Node := ⟨18, 4, [0xcc0000000000,0x8888888800000000,0xc0c0c0c000000000,0xcc00cc0000000000,0xcccc000000000000], (indexedHints 4 0xeb626d22cb20a9001108821765542321010 14 0x23ecebe32f8dbe22ccda7229cbbe23cc8eb01b906d639caab269c)⟩

def n112 : Node := ⟨18, 3, [0x8888888800000000,0xc0ccc0c000000000,0xcc00cc0000000000,0xcccc000000000000], (indexedHints 4 0x9ca91ba11981376335432210 14 0x23ec8f32ef88eb32f89b3329c8ab2e9c9a7229c8e72aac)⟩

def n113 : Node := ⟨18, 3, [0x8888888800000000,0xc000c0c000000000,0xcc00cc0000000000,0xcccc000000000000], (indexedHints 4 0x9ba91ba11981376335432210 14 0x8f32ef88eb3af88b33aac8ab2e9c9a7229c8e72aac)⟩

def n114 : Node := ⟨18, 4, [0xcc000000000000,0x8888888800000000,0xc0c0c0c000000000,0xcc00cc0000000000,0xcccc000000000000], (indexedHints 5 0x41c513dc2115a20058002d404a44839cc52086208020 14 0x23ecabe2ef8ebe3aac8ab2e9c8a72aac8f336f88eb01c5070639ccb3269c)⟩

def n115 : Node := ⟨18, 5, [0x8888888800000000,0xc0c0c0c000000000,0xcc00cc0000000000,0xcccc000000000000], (indexedHints 6 0x94c44c9095148c945188c50c8434438015147c145178350374324370130c6c12496833036445046154575955134844444043043c024e34030b2842442000c61c40461440c3080040 14 0x7241bd06c41ad06941990634189060417505a416505741598b30155cb323ccda70141bbe012d04a62ac04963acba70111dbe00fd03e629c03d669c8e700e1ebe2aac)⟩

def n116 : Node := ⟨29, 4, [0x4ccc4ccc00000000,0xaaaaaaaa00000000,0xf0f0f0f000000000,0xff00ff0000000000,0xffff000000000000], (indexedHints 5 0x34e8624e4421a24641ec639ac5ac8a0a50109cc12948310820 14 0x35b48f339b496d22ccda722acba7269c8a72aac873359c86b23ac867239ca6b249c9672cb4)⟩

def n117 : Node := ⟨29, 5, [0xa000a00000000000,0xaaaaaaaa00000000,0xcccccccc00000000,0xf0f0f0f000000000,0xff00ff0000000000,0xffff000000000000], (indexedHints 5 0xe9d1ca9d14a7c9458b885638ab52d01390011801ef2b9ad13169525073148218820 14 0x2ef8dbe21ccd6721ac86729ac8b3369c8ab2e9c8a72aac9273cf8049812e8f325b48eb29b48e701d1052a59cb2d269c)⟩

def n118 : Node := ⟨29, 5, [0x5f005f0000000000,0xaaaaaaaa00000000,0xcccccccc00000000,0xf0f0f0f000000000,0xff00ff0000000000,0xffff000000000000], (indexedHints 5 0x248a4888490939105180843189ef20c0e680010818c2056b129284a0e7310a41886208020 14 0x35b486d25b4873359c86722ccda7229c9273cf8bbe23cc8eb3af8a6d239ca6b259caab269c)⟩

def n119 : Node := ⟨29, 5, [0xa0a0a0a000000000,0xaaaaaaaa00000000,0xcccccccc00000000,0xf000f00000000000,0xff00ff0000000000,0xffff000000000000], (indexedHints 5 0x3a727d2729c1d77b2d753ad747adb3936313c1af7356c5a84940847308452086310400 19 0xabe0177c025b4043980d67010d6038f8045980eab01156032cc075f00bab01556028ac04b380f3e011e64232e04758004d814da0015e0433808e7014d60229c)⟩

def n120 : Node := ⟨29, 6, [0xa0a0a0a000000000,0xaaaaaaaa00000000,0xcccccccc00000000,0xf0f0f0f000000000,0xff00ff0000000000,0xffff000000000000], (indexedHints 6 0xa68a94f3e56a428f2836a324f3c969a88f3c330c24a28930c84a2863c67c581f3de18518628610c74428a18c1842441851862461051013c15da7173db05a05729905864128a5d85c10810c92420960861815150461855144134113cf4524503cf38c30d28a34c30b28a0822022481461871041c6185104083002040 19 0x1afa035b4055f10089800ee821cc063980d67010d6022cc075580bbe01156036f8065980bab0145603cf800234004380097001260479800764009b025b4003aa08eb01d7c0239c002940967200a5029ac0027c0057815560269c)⟩

def n121 : Node := ⟨29, 5, [0x50f050f000000000,0xaaaaaaaa00000000,0xcccccccc00000000,0xf0f0f0f000000000,0xff00ff0000000000,0xffff000000000000], (indexedHints 5 0xa849668ace859947288c7028c431882f7042d604010816b1a9284a0e5314841886208020 14 0xe6d21b4a6d21ccd6721ac8b3369c8ab2e9c9273cf8bbe23ccdbe25b48eb239c96729ac9a72aac)⟩

def n122 : Node := ⟨29, 5, [0xaa00aa0000000000,0xaaaaaaaa00000000,0xcccccccc00000000,0xf000f00000000000,0xf0f0f0f000000000,0xffff000000000000], (indexedHints 5 0x3ab27d2b2ac1c57b0ab53d05370812882103bc0e6818c12c6a48c6741c6628c8218820 19 0x9be0177c029b4043980d67010ce029ac069f008b301b4e0229c065980dbe0174e0249c079f008f3211970013e04738096d000af021ac047580967011560269c)⟩

def n123 : Node := ⟨29, 6, [0xaa00aa0000000000,0xaaaaaaaa00000000,0xcccccccc00000000,0xf0f0f0f000000000,0xff00ff0000000000,0xffff000000000000], (indexedHints 6 0x36a538f3ce69a90f3c86888cf3e36a220f20838828328a38a2212043c47c581f3de10510438418518638610510621d10a74420818a1803c059a7163db01a0000400ce3810595886005d80082165d60445405150041055144134113cf4524503cf04134138d30a28b2082ca2892081461871041c6185104043081000 19 0x137c40326073e80e6d000f4821cc063980d67010ce022cc06d380bbe0174e0229c075f00cb30124e03cf80023400418009700126047980dbe011d6001e50027c0a6d000ea8239c002940a6b201250259c0026c0aab000af0269c)⟩

def n124 : Node := ⟨29, 5, [0xaaa0aaa00000000,0xaaaaaaaa00000000,0xcccccccc00000000,0xf0f0f0f000000000,0xff00ff0000000000,0xffff000000000000], (indexedHints 5 0xea49c8a4908741055a085338a52245707acee3a08d2144c12d49524e83988520c4110400 14 0x873359c86b219ca6b2cf4f2d24b4a2d2cbcb2d23ccbbe36f88eb25b4ebe239ca6d259cf3e269c)⟩

def n125 : Node := ⟨29, 6, [0xaaaaaaaa00000000,0xcccccccc00000000,0xf000f00000000000,0xf0f0f0f000000000,0xff00ff0000000000,0xffff000000000000], (indexedHints 6 0xe44e9134d045139338a44a9134cc45129328a30a40e38c30c8914634d38d14624d384c80638e7d078628a09309c59d7136c258208e09859a60e38258260a64259908a2985980970815810570425820d30d44555134834430ce0c840f20e38334320a2c330b0ca2882480c60c01c00060031430021030440c2080040 19 0x4232e0025c0049b0925025b4e24940a6d010e6031cc06b38086b010ce029ac00295049281166032cc047980da70177c001360455808eb000f48013e0453808e7000ee82aac003e20057800ea8249c04d38096701e7c02cb4)⟩

def n126 : Node := ⟨29, 7, [0xaaaaaaaa00000000,0xcccccccc00000000,0xf0f0f0f000000000,0xff00ff0000000000,0xffff000000000000], (indexedHints 6 0x4904d06665964a64e551059030a4ca6645963244e350a58a30a74a49b41031b75d88a40a0835830a00a10a059f08308308340309a75e09a41008374309a29c0836dc08328a09a6da1445846574d81575955044c414440448735114740f38434414728b30420b14428a2472071400c60840461440c3080040 14 0x35f4d6d39f4e6d01f587331ccd6721ac96d219ca6d29ac04ba2cccb323ccda70126bbe01368ab23acba701eddbe013e8a7239c0787af8aab249c057a69c967014af3e2cb4)⟩

def n127 : Node := ⟨31, 4, [0x4c004c004c004c00,0xaa00aa00aa00aa00,0xf000f000f000f000,0xff000000ff000000,0xff00ff0000000000], (indexedHints 5 0x3ce871ce4319e23041e0039a06306b2a925420e628c8310020 14 0x2e782eb293464d0aacb0d0a6c70d083469b09ace5b096c2db29ac65b0b3424d186c38d0c34)⟩

def n128 : Node := ⟨31, 4, [0x5f0000005f000000,0xaa00aa00aa00aa00,0xcc00cc00cc00cc00,0xf000f000f000f000,0xff00ff0000000000], (indexedHints 5 0x326a69527289a0603dc06b4cc02d4022504218e62948310020 14 0xa4d09ace5b196c24f0b342ab2c3420d1a6c30f0e342eb2e7864d093425b0b6ca6b0a6c70d0c34)⟩

def n129 : Node := ⟨31, 5, [0xa000a000a000a000,0xaa00aa00aa00aa00,0xcc00cc00cc00cc00,0xf000f000f000f000,0xff000000ff000000,0xff00ff0000000000], (indexedHints 5 0x151b2b91a764b0287170dac5a868e0be727c62583dcd6302b52128394c52106110400 14 0xb9e3a7829e09ace5b096ca6b18782ab3a6c29b0e7869b1a78bab186c71e013204d8bac080413a2db093407f415265b0c34)⟩

def n130 : Node := ⟨31, 4, [0xaa00aa00aa00aa00,0xc800c800c800c800,0xf000f000f000f000,0xff000000ff000000,0xff00ff0000000000], (indexedHints 5 0x6d2ad25264236447c60f739ac591440250001cc02948300820 14 0xb9e0baca4d193426b396c65b096c2db29ac24f0b3432d2c3431d1c3420d0934bab0c3c38d0c34)⟩

def n131 : Node := ⟨31, 4, [0xaa00aa00aa00aa00,0xcc00cc00cc00cc00,0xf000f000f000f000,0xfa000000fa000000,0xff00ff0000000000], (indexedHints 5 0x6d2ad25264236447c60f739ac591440250001cc02948300820 14 0xb9e0baca4d193426b396c65b096c2db29ac24f0b342ab2c3429b1c3420d0934aab0c3c38d0c34)⟩

def n132 : Node := ⟨31, 5, [0xaa00aa00aa00aa00,0xcc00cc00cc00cc00,0xf000f000f000f000,0xfa00fa00fa00fa00,0xff000000ff000000,0xff00ff0000000000], (indexedHints 5 0x42fc85f77d4330c12f6212152508d9c9b18c1ee6b58b228804a000398050100300820 14 0x2e7804d813204e820d2eb293464d1a7826b396c25b0b6ca6b015265b020924f0b3432d2c3431d1c3469b0934bab0c3c38d0c34)⟩

def n133 : Node := ⟨31, 5, [0xa000a000a000a00,0xaa00aa00aa00aa00,0xcc00cc00cc00cc00,0xf000f000f000f000,0xff000000ff000000,0xff00ff0000000000], (indexedHints 5 0x19193311865cc530ed51d28698e4c18230001ee0340c02d4042507314c52106218820 14 0xb9e3a7829e09ace5b096ca6b187832d2c3431d1c3420d1a7830f0e3404d8bac04c8b6c39e093465b1c7869b0c34)⟩

def n134 : Node := ⟨31, 5, [0x5000500050005000,0xaa00aa00aa00aa00,0xcc00cc00cc00cc00,0xf000f000f000f000,0xff000000ff000000,0xff00ff0000000000], (indexedHints 5 0x14f828cf718cb6186b40ce65944701adee5b5a53306b5282249d07314c520c4110400 14 0x2e78a4d193426b396c25b29ac24f0b342ab3a6c29b083469b186c04c81362eb0e782db1a7824d1c7865b0c34)⟩

def n135 : Node := ⟨31, 6, [0xaa00aa00aa00aa00,0xcc00cc00cc00cc00,0xf000f000f000f000,0xff000000ff000000,0xff00ff0000000000], (indexedHints 6 0x4d24d25a76184e74e659261258a54a5a56185a55a458a60a40a3ca4e34924e33e240a48a08460409e0a109e62008408409e49f08409f08449209e09e08471d08128a08171b08428a58060059959a5996175805404004804c73d44c74914003c038728c34020c2c028a247207080100085046085103080040 14 0xbbe2e78a6d293465d193426b396c25b29ac24f0b3c2cd0aacaab0bacb0d013604c8a6c04e8b6c70d010639e0219085483408449340815a7869b0c3c38f196c38d015271e0c34)⟩

def n136 : Node := ⟨34, 4, [0x8888888888888888,0xc8c0c0c0c8c0c0c0,0xcc00cc00cc00cc00,0xcccc0000cccc0000,0xcccccccc00000000], (hints 14 0x39e0bacb9e0e7859e03acd9e167819e067839e23ac0c7039c8c7031c0c7035c4c7031c0c7033c2c7031c187069c987061c187065c587061c187063c387061c087021c0c71a78)⟩

def n137 : Node := ⟨34, 5, [0x8800000088000000,0x8888888888888888,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xcccc0000cccc0000,0xcccccccc00000000], (hints 14 0x39e0bacb9e0e7859e03acd9e167819e067839e23ac0c7039c8c7031c0c7035c4c7031c0c7033c2c7031c187069c987061c187065c587061c187063c387061c087021c0c71a780518bac0528bac2db0b6c4db136c055831c088431c69b061c)⟩

def n138 : Node := ⟨34, 5, [0x44cc000044cc0000,0x8888888888888888,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xcccc0000cccc0000,0xcccccccc00000000], (indexedHints 5 0xe951cd7b1ab539454988431885288810780010800e6818c12d4952507314841886208020 14 0xeb36780db039c8c7033c2c7069c987063c387021c69e13cc2eb0e782db16788eb136c4d7031c597061c)⟩

def n139 : Node := ⟨34, 5, [0x8800880088008800,0x8888888888888888,0xc0c0c0c0c0c0c0c0,0xcc000000cc000000,0xcccc0000cccc0000,0xcccccccc00000000], (indexedHints 5 0xe316c2b365d6859c0857b0855288149801288005801ef139ad62d0a4a0e73148218820 14 0x3ccd9e0b6c0e7231c0d7131c49e069c987065c5873acc0871a780eb0bac4f323cc053a3ac4db016e59e033c2c7031c18f061c)⟩

def n140 : Node := ⟨34, 6, [0x8800880088008800,0x8888888888888888,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xcccc0000cccc0000,0xcccccccc00000000], (indexedHints 6 0xc3cc9114643e9311309449a0f3e846724f24330c26498930c9649041c48918e24211111042847cc81f29e10c10424419d18624611d1004406c171b45a00100030060a65831700a0000400c92410565045404d50041144d34114523cf4914503cf38c30d28a34c30b28a0412012481461871041c6185104043081000 19 0x173c036f806cf0019e00116823cc0073808e70118e0035c026b804c7200ab0069c04d3809870032e0165c02c3803870010e032cc034f00052805d64024a02798008a400a700b6c0044a039e00b3c0136c0024402cf000ab0031c002a4038f000b70061c)⟩

def n141 : Node := ⟨34, 5, [0x4400cc004400cc00,0x8888888888888888,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xcccc0000cccc0000,0xcccccccc00000000], (indexedHints 5 0x10ab2089512b521c549885288843188107800e680010818c12d4952507318a41886208020 14 0x2e780db039c8c7035c4c7069c987065c587021c69e0bac4f30e788f30b6c59e136c2cf031c38f061c)⟩

def n142 : Node := ⟨34, 5, [0x8888000088880000,0x8888888888888888,0xc0c0c0c0c0c0c0c0,0xcc000000cc000000,0xcc00cc00cc00cc00,0xcccccccc00000000], (indexedHints 5 0xe716c2af65d6859c0857b0855288149801288005801ef139ab62d484a0e73148218820 14 0x3acb9e136c0e7231c0cf0b1c29e069c987063c3873aac0871a780f313cc2eb23cc054a3ac2db016e39e035c4c7031c197061c)⟩

def n143 : Node := ⟨34, 6, [0x8888000088880000,0x8888888888888888,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xcccc0000cccc0000,0xcccccccc00000000], (indexedHints 6 0xe44ea8f3ea46938f38a3ca911a243e72912a43a628328a38a9259041c488f8e242110f1043841a018638612010420478a7de21d10a1003c06c171b3da0010000400ce38105900a0172185ca5802005045404d50041144d34114523cf4914503cf04134138d30a28b2082ca2892081461871041c6185104043081000 19 0xbbe0173c003ac06cf0019e0011c823ac0073808e70118e402560067802cf0058e0069c04d38098700b0e0063c01c7803870010e02aac034f00052809e64034a01758039e005b600235002a404db00112816780024404d7000ab0031c0029c0597000b70061c)⟩

def n144 : Node := ⟨34, 6, [0x8888888800000000,0x8888888888888888,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xcccc0000cccc0000], (indexedHints 6 0x3ce4664cc4a63cc45194e48e2456c51a34644e36e21854452455c51a03213e05df18530508044009d6de09d45c0806c00803000995da0993180805c00941560805560801450945542814814cd4514cd48d28145128d3903c130c3c138128d30c18120b28a145289207181145082103081000 19 0xdb0008b0035c026b804c70019e00b3c01638019700b2e0161c01cf0018f0071e00e1c02cf0008700d3c01a6c8069c08f3005b6003ac806a408eb009e60136c007380051800910239c0463900d58018e0014a00d38005b805d60061c)⟩

def n145 : Node := ⟨34, 5, [0xc0000000c000000,0x8888888888888888,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xcccc0000cccc0000,0xcccccccc00000000], (indexedHints 5 0x2e6e5f3bd6718bd855a0853908518080f7000d6000b5012910506398a52106208020 14 0x2e780eb367859e067839e23ac0e7231c0d7131c0cf0b1c1a7261c197161c18f0e1c08701460528bac2db136c69e031c69b061c)⟩

def n146 : Node := ⟨34, 5, [0x8888888888888888,0xc0c0c0c0c0c0c0c0,0xc0cc0000c0cc0000,0xcc00cc00cc00cc00,0xcccc0000cccc0000,0xcccccccc00000000], (indexedHints 5 0x233a4617b42b58be93a4e5183dce0b5810a5210ad410a5211a0e319083198a31908310820 14 0xeb36780db13cc2eb0e782db16788eb136c0e7231c0cf0b1c4d7069c987063c387165c187021c0c71a6c)⟩

def n147 : Node := ⟨34, 5, [0xc000c000c000c00,0x8888888888888888,0xc0c0c0c0c0c0c0c0,0xcc000000cc000000,0xcccc0000cccc0000,0xcccccccc00000000], (indexedHints 5 0xcad4b22f04bdc56a885498852208118000f70001081ad1058c5a8e941cc62906208020 14 0xf336782db039c8c7035c4c712781a7261c197161c08703ac2eb13cc8f3014e8eb136c05596782c7031c69b061c)⟩

def n148 : Node := ⟨34, 6, [0xc000c000c000c00,0x8888888888888888,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xcccc0000cccc0000,0xcccccccc00000000], (indexedHints 6 0xc3cc9514653ea311309449a4f3e946824f24630c2659c930c9a59441c48d19231e211110428480c86029f10c1071de1892441c401101c41d7116c004000c01929a64c6002800150162575955002400844c00530041021c24114523cf4914503cf38c30d28a34c30b28a1c72032481c61431040420830000c2081000 19 0xb9e01b7c0367800cf00093411e60039c0473808c7001ae0135c0263800cf0034e0269c04c38019700b2e0161c00c78038f300b700e1c004380052805d66124a027980092400a700b6c0048a039e00b3c0136c002ac00548059e0031c002dc069b000910061c)⟩

def n149 : Node := ⟨34, 5, [0x8888888888888888,0xc000cc00c000cc00,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xcccc0000cccc0000,0xcccccccc00000000], (indexedHints 5 0x1d0b394f82ab55347498c7288c6948e0f83dcd6316a48d23020e0018a0004202106200420 14 0x2e780db039c8c7035c4c70bac4f30e788f30b6c59e136c2cf069c987065c587021c0c71a6c38f061c)⟩

def n150 : Node := ⟨34, 5, [0xc0c00000c0c0000,0x8888888888888888,0xc0c0c0c0c0c0c0c0,0xcc000000cc000000,0xcc00cc00cc00cc00,0xcccccccc00000000], (indexedHints 5 0xce54b22b04bdc56a885498852208118000f70001081ad1058a5a92741cc62906208020 14 0xeb2e784db039c8c7033c2c70a781a7261c18f0e1c08703cc4f30bac8f301528eb0b6c0558e784c7031c69b061c)⟩

def n151 : Node := ⟨34, 6, [0xc0c00000c0c0000,0x8888888888888888,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xcccc0000cccc0000,0xcccccccc00000000], (indexedHints 6 0xe44eacf3eb46a38f38a3ca951a653e82912a53a728628a38a9669441c48cf9231e210f1071e118e3841c410811f2a07c878428400f01c41d70f6c004001801939a6585c038000a01521654a5002000844c00530041021c24114523cf4914503cf1c734338d30a28b2082ca2892081c61431040420830000c2081000 19 0x5df00b9e001d60367800cf00096411d60039c0473808c7001ae0033c0167802c70034e0269c04c38019700b2e6026e02c38018f0071e00e1c004380052809e66134a01758039e005b600255002a404db0012281678002ac0053809ae0031c002dc069b000910061c)⟩

def n152 : Node := ⟨34, 6, [0xc0c0c0c00000000,0x8888888888888888,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xcccc0000cccc0000], (indexedHints 6 0x3ce4664cc4a63cc45194e48e2c86c82e34642e36e22c84482c85c82e03212e05df2c83081404404dd6de15d45c1c06c01403003d95da1593181c05c01542162c05561402082d45540444844cd4514cd48d04445104d3903c430c3c438404d30c2cb2891442080470c61440001440c2041000 19 0xdb0008b0035c026b804c70019e00b3c01638019700b2e0161c01cf0018f0071e00e1c02cf0008700d3c01a6cc269c08f3005b6003acc26a408eb009e60136c002ac00528118e0031c0024402ab301b700bac055580e9b000a30061c)⟩

def n153 : Node := ⟨34, 5, [0x88888800888888,0x8888888888888888,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xcccc0000cccc0000,0xcccccccc00000000], (indexedHints 5 0xead1c99c12f739456a885498852889907b1ce61dad610411314b52507318a418c4110400 14 0x2e780eb367819e039c8c7035c4c7033c2c71aece9b0a6c49b1a6c0528bac051a3cc39e0b6c8eb16784db031c69e061c)⟩

def n154 : Node := ⟨34, 5, [0x8888888888888888,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xccc0c0c0ccc0c0c0,0xcccc0000cccc0000,0xcccccccc00000000], (indexedHints 5 0x1d0c3af0b42b5735549aa5272631525707adcb7358c52d490a0e1098a12042408c4100420 14 0x2e78051814a2db03acd9e06784db0bace9e0e788f3031c69e16788eb069c987065c5872aac18f0e1c1871a6c)⟩

def n155 : Node := ⟨34, 6, [0x8888888888888888,0xc0c0c0c0c0c0c0c0,0xcc000000cc000000,0xcc00cc00cc00cc00,0xcccc0000cccc0000,0xcccccccc00000000], (indexedHints 6 0x13b2e416590b2c65658d5ad2acb4a59666cb0a34a4d040d34d654aea596a99a9959634da46429353a062a80940a65a79999425820a40a24238938424020a009e29f78d74228209c08168105b0426820d60d76585d65435030d00d14d24503c33830ca0cb34c2ca2432030c60c01c00060031430021030440c2080040 19 0xf3001d6013cc0028c0052805b60136c0073808e70118e00259006b804d70098e0024d0067802cf0058e00245004d20055a11a50069c04d3802eb0130e001160029c019700b2e023cc02c38008e400a90063c01c7808eb0070e0022d004ca005b801128021c00c3800c700d3c01a6c)⟩

def n156 : Node := ⟨34, 7, [0x8888888888888888,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xcccc0000cccc0000,0xcccccccc00000000], (indexedHints 6 0x552b125e9659569b2f5d265238b64b5e8b2e3a866d5cbb0b3a84ab54ba6b38b492aa8a685c39c30a56665e55e40836438c33c30a14a25613e00834837c320309d2de39d21c0832c31446445da5db15a6585c45841444845533d41534914043c41442c438c20d14c2ca2442041400c61c40461440c3080040 14 0xb9e03acd9e13cc0db026d8f323ac098439c8e7231c097435c4d7131c094433c2cf0b1c1a7269c2eb261c0528241053865c5970b6c587023d39e015218f0e3c4db0e1c08c5678048821c05b861c0c7015669e1a6c)⟩

def n157 : Node := ⟨35, 5, [0x88008800880088,0x8800880088008800,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xaaaa0000aaaa0000,0xaaaaaaaa00000000], (indexedHints 5 0x1feebd9cdb19acb078b8c76a8c7460e33946107b9ac58d430250001cc02808418820 14 0xbac4f305b494d057454d039c8c7035c4c7013426b396c65b096c2db29ac14f053424f0b34167251c157151ce73011c0c7093405b851c)⟩

def n158 : Node := ⟨35, 6, [0x8800880088008800,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xaaaa0000aaaa0000,0xaaaaaaaa00000000], (indexedHints 6 0xc38c29040a38e310308408a0ea6842720e20830894a9a532420a2041c48908e21e11101041c47cc81f1de10c10420449c75220811c1004006816da4190010003005c16173160010000400c82010554c45004940041134923d041138e45040f38e2cc30d28a34c30b28a0412412081461871041c6185104043081000 19 0x2da025b404a68015d00aba015340073808e70118e0035c026b804c70009a4016a00b3809670128e0055c02ab8054701ce60011c06398024d000af00bac002b404f3000b300b6c002c408f3009b6005340024402cf000b50031c004ea065b000b70051c)⟩

def n159 : Node := ⟨35, 6, [0x88008800880088,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xaaaa0000aaaa0000,0xaaaaaaaa00000000], (indexedHints 6 0xa40a30e38c41028e2883888d09233a221020828880c86029f20c2061c674e79d1dc18e1861c668a6da1d918a1862061176042081971813814c259339504205329404250128a4c24c20920420432080461871040861811043d041138e45040f38e2cc30d28a34c30b28a0822422081461871041c6185104083002040 19 0x5b404b68094d002ba0157402a6800e7011ce0231c006b804d70098e00134e02d4026b01cb60096c05358014f000af013cc002b402eb000b3023cc002c402db009b6005340024400c7000b500934004ea005b80cb60051c)⟩

def n160 : Node := ⟨35, 6, [0x8888000088880000,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xaaaaaaaa00000000], (indexedHints 6 0x78c40c72046172041f78c44c78524519b41d71b25a18540524530519239925231818538508040009609709641508008008038009330c09338e08030009315408049408014509349228144128d41028d45128140128d38f28130c28138128d30c18120b28a145289207181145082103081000 19 0x1d6023ac04a6900d6801ce4035e0473808c70009a00b1c00b3809670128e0011c05358024d009e600bac006d804db011e600534006b80058800910135c02639009a8018e0016600ab8005b805b60051c)⟩

def n161 : Node := ⟨35, 6, [0x888800008888,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xaaaaaaaa00000000], (indexedHints 5 0xda9eacb5ddcb5fcda9cad9d07361face11731de741d47316364155531e27185e11cc741cdf218461186211c14a1c2301854a1c0e7184a5184e71c0a5209e222dce22def209c222dad2094a209ac22d4a308e7210a9220e7308a518c8018820 19 0x1d602534e06b400e7381af0239c04638004d0058e001cc043980957009b60096c0175804f3011d60036c04798014d0098e0012200639c09a8049a00166002dc02db002ae0051c)⟩

def n162 : Node := ⟨35, 6, [0x8888888800000000,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xaaaa0000aaaa0000], (indexedHints 6 0x44c40c4d74a14d742044c48c44524519e41f4de25d1854052453051945dc25431b1855c508040009909a0994180800800805c009530c0955d70803000951560805160801450955144414814cd4104cd48d44141028d38f28130c28138128d30c18120b28a145289207181145082103081000 19 0x1b601534006b804d70098e0013401638015700aae0151c026d8004700cb600934806cc08f3201b100b6c0075808eb009e600534007380056800910239c0463900da8018e0015e00b38005b805d60051c)⟩

def n163 : Node := ⟨35, 6, [0x88888888,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xaaaa0000aaaa0000], (indexedHints 5 0x729ea831ba831f9729aa71d0735df885d1631de741d47315954155431d87185ef1c8731c9ef184611858c1c54a1c58c1854a1c4e7184a5184e71c4a5709ef82dab82def709a222d8c2094a2098c22d4a308e7210a9220e7308a518c8018820 19 0xdb00a9a0035c026b804c70009a00b1c003980473004d670366016d9c0d8811e60136c02798014d0118e0012200639c0da8049a0015e002dc02eb002ce0051c)⟩

def n164 : Node := ⟨35, 5, [0xa000a000a000a00,0x8888888888888888,0xaa00aa00aa00aa00,0xaaa0aaa0aaa0aaa0,0xaaaa0000aaaa0000,0xaaaaaaaa00000000], (indexedHints 5 0xc8d989ac9098b9176aad749ae440460003dc06b48c02d401250211cc22906310020 14 0x4f3039c8c7035c4c705b494d057454d0134167251c157151c04731cc14d196ca4d0bac64d0b6c05b831c2c7093424f051c)⟩

def n165 : Node := ⟨35, 6, [0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xaaa0aaa0aaa0aaa0,0xaaaa0000aaaa0000,0xaaaaaaaa00000000], (indexedHints 6 0xb7cb6cf3db7df2cf2e53cf99f7e63cf95f7e32cb91b6e42cb8db6c53c585f8a13e015f1452c575b79d2dc15b1534da1491404c064f3d94d800f0004c05cb2d74d600b0144d50095541450130134d208f09021140f38220208b08c20d30b2822021c91c2202089087207086081145046042142043102002083081000 19 0x57800ad00166002c4016d012da0253402798015d00aba015340479804db014da02934032e8064d0018e00291002d402c7002ce0259c017580947002ae0155c016d80547000b70012206399405b8029a0093c01678014700cb600934)⟩

def n166 : Node := ⟨35, 6, [0xa000a000a000a00,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xaaaa0000aaaa0000,0xaaaaaaaa00000000], (indexedHints 6 0xc38c29040a38e31030840894e9a542420e20830888a8e232120a2041c47d081f1de1101041c470c75c1db10c1071da1882041c40100180596105c004000c01505654c5000400130022080930802000844800520041021c23d041138e45040f38e2cc30d28a34c30b28a1c72432081c61431040420830000c2081000 19 0x16d012da0253400ae8055d00a9a0039c0473808c7001ae0135c02638004d002ce0259c04a38015700aae0151cc02dc0047000af00bac002b404f3000b300b6c002c408f3009b600534002d400a44049a0031c002dc065b000910051c)⟩

def n167 : Node := ⟨35, 6, [0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xaaaaa0a0aaaaa0a0,0xaaaaaaaa00000000], (indexedHints 5 0x5b38c5ea105eb9c5b20c71e079e79e9e61d71f875e59b59f4759d875e7591104415e1815c561120412c5529195110e410134100e71112428e039c5122c60f70d032a98d58d6328d835a90a28d23404e72852940ce32848610c0328c8310400 19 0xeb0129a013cc006d808f3011d60139c073680e4d0018e01134a26bc0167012ce00bac04a3944d6804b600b6c002cc0a6b009b60012200a680447281370131c00a38005a80cb601934)⟩

def n168 : Node := ⟨35, 6, [0xa0a00000a0a0000,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xaaaaaaaa00000000], (indexedHints 5 0x9adebbfa1fbf9fd9ae0b51d4756dfc56d5a51de751d67545b95457851da7201e0bd4d6255f4980c0201a030d6b20dad3016020cf250232200e750e3108a020b1ef0b210089e20b1ae0896b089a20b16b52928208e709865208002086208400 19 0x75808eb0129a0039c0473808c70009a00b1cc26bc0167012ce0251cc26b400470049a013cc0175800db009b6023cc00a68005a800b30131c006380048804b66026e032d802db000b10051c)⟩

def n169 : Node := ⟨35, 6, [0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xaaaa0000aaaa0000,0xaaaaaaaaa0a0a0a0], (indexedHints 5 0x7b34c55e317df5a5322c8262981f4781e278274951d877a6f97a59851ee7140562923611044151951505311184110e410132100e7111242862180e0328e238050128d837b50e2b58b50d0328d23404e72852940ce32848610c0328c8310400 19 0x4f3001b6015340479800c7011ae0397407268084d005d60015ea26cc015700aae00b6c02a3944d8809b60012200a680847281b70231c00a38005a80cb602934)⟩

def n170 : Node := ⟨35, 6, [0xa0a0a0a00000000,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xaaaa0000aaaa0000], (indexedHints 6 0x44c40c4d74a14d742044c48c2c82c82de41f2de2dd2c84082c83082d45dc2d431b2c85c81404004d91da1594184401c01405c01d530c1555d71c03001552162c05161402082d55144444844cd4104cd48d44441004d38f04430c04438404d30c2cb2891442080470c61440001440c2041000 19 0x1b601534006b804d70098e0013401638015700aae0151c026d8004700cb600934c26cc08f3309b100b6c0075808eb009e600534002d400578118e0031c00244026b301b700bac053580e5b000ad0051c)⟩

def n171 : Node := ⟨35, 7, [0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xaaaa0000aaaa0000,0xaaaaaaaa00000000], (indexedHints 6 0x4cfb4f36a5d74eab6d34f5cf5485c86efb706ef5ee548b483483c84caaac4ca3eb348a88543a430a75e86e79a50835c33439030a23e34e28600833c37c320308029e74021c0832831445c46d86991585d65445041443c44d04911503ce3443041442842c120814128a2442041410c61c40061440c3081000 14 0x3ac8eb25344f3036c54d23cc0aa439c8e702a58c702a10d7135c0a7531c0a641340a54b1c057828d167259c2eb251c05682890598285157155c2db151c058828109f536c09e4534048811c05b851c0c7016a65b0934)⟩

def n172 : Node := ⟨36, 8, [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf000f000f000f000,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000], (indexedHints 6 0x94dd0d972451972d3694d44da8a44aab1d35ab1451a8ad0aab1373a8acb3a8a34dab1cb180880882f47082f82e8084488082c882c36d82c2eb80834880880882028a82a8298288278204518268268204518252cb82034d8242cb82034d8238220862a282181f08620850344351d51e51d45c50350350334351a51b51a35950350350328351651851628a50350351621750351750320851651650354350150150154150350308444409209309245008408408434408e2cf08e34c0842c40842840800800802800840840872090840890842080870870841840800800801800840840800c50840450840c3080040 19 0xb9e001d6013cc006d808f3011d60039c0473808c7001ae0135c02638005f8058e42376002e4005da11bd0017ac251c014d3894700182012680167012ce0251c00ab8055700a8e0116c00238065b000c54128a00d3809a7005d60261c00cb80597005b60161c01cf004db0010e0031c034d800638020e0061c00a3904a380e3c00c34)⟩

def n173 : Node := ⟨36, 8, [0xf000f000f000f00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000], (indexedHints 6 0x4935534b45d74b457b4935d328d5cd2b957a2b95f828d54d28d4cd2b6d372b64f528dd0d3083083f25f33323313c85c83084483ef4f032f46e3c84c83ca3ed30a34d3c83c81445c416b16c16b5ea1441441444c41681691684e714414414474414634d1467461443441462261441661442081461460405c00640650645e30400400404c00614620614e004044004034005975f05935e04074004221c04005c04020804204205911b04069b0401040596995965d73185555985d73165554924d33144514944d33124513d03ce04334d30b289043208145186147104147186145104041082043000043082041000 19 0x5cf0016d012da0253400ae8055d00a9a023cc0073808e70118e0035c026b804c70009a0059c04b380947002ae0155c02a3800470034e0269c04c38019700b2e0161c00868038700b3c0021c00838071e0061a001760175988dd809e60017a016d988de8073c4128e0030404db0029a00186a251c005f8049a0031c00314065b309450051c0031c069b309470061c)⟩

def n174 : Node := ⟨36, 9, [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000], (indexedHints 6 0x9d0cd09f05149f0cf79d051090c50caf5cf6935534accccc90c40c9dbc3291b4319ccc0cac8bc8aed52eaedaecac85089c83889e942a9e93a89c84089883089176e59173238886c864350366066166051f64364364340365d65e65d41c6436436436c365830c6586db64330365821a6435da6432086585d708450409509609551308408408440409139209140f08438408430408028d08030b0842840862090841c90842080861c60800c50840450840c3080040 14 0xb9e03ac8eb25344f3036c54d23cc05c839c8e7231c05d835c4d7131c05e82b504d017e2c702b1167259c947055c557151c4db011c062996c24d069c9a70bac987065c5970b6c5870e7810d05343871678087031c69e1a6c107061c147018e71e0c34)⟩

def fastViews : QFast.Table View := ⟨37, fun i => (if i < 18 then (if i < 9 then (if i < 4 then (if i < 2 then (if i < 1 then some v0 else some v1) else (if i < 3 then some v2 else some v3)) else (if i < 6 then (if i < 5 then some v4 else some v5) else (if i < 7 then some v6 else (if i < 8 then some v7 else some v8)))) else (if i < 13 then (if i < 11 then (if i < 10 then some v9 else some v10) else (if i < 12 then some v11 else some v12)) else (if i < 15 then (if i < 14 then some v13 else some v14) else (if i < 16 then some v15 else (if i < 17 then some v16 else some v17))))) else (if i < 27 then (if i < 22 then (if i < 20 then (if i < 19 then some v18 else some v19) else (if i < 21 then some v20 else some v21)) else (if i < 24 then (if i < 23 then some v22 else some v23) else (if i < 25 then some v24 else (if i < 26 then some v25 else some v26)))) else (if i < 32 then (if i < 29 then (if i < 28 then some v27 else some v28) else (if i < 30 then some v29 else (if i < 31 then some v30 else some v31))) else (if i < 34 then (if i < 33 then some v32 else some v33) else (if i < 35 then some v34 else (if i < 36 then some v35 else some v36))))))⟩

def fastNodes : QFast.Table Node := ⟨175, fun i => (if i < 87 then (if i < 43 then (if i < 21 then (if i < 10 then (if i < 5 then (if i < 2 then (if i < 1 then some n0 else some n1) else (if i < 3 then some n2 else (if i < 4 then some n3 else some n4))) else (if i < 7 then (if i < 6 then some n5 else some n6) else (if i < 8 then some n7 else (if i < 9 then some n8 else some n9)))) else (if i < 15 then (if i < 12 then (if i < 11 then some n10 else some n11) else (if i < 13 then some n12 else (if i < 14 then some n13 else some n14))) else (if i < 18 then (if i < 16 then some n15 else (if i < 17 then some n16 else some n17)) else (if i < 19 then some n18 else (if i < 20 then some n19 else some n20))))) else (if i < 32 then (if i < 26 then (if i < 23 then (if i < 22 then some n21 else some n22) else (if i < 24 then some n23 else (if i < 25 then some n24 else some n25))) else (if i < 29 then (if i < 27 then some n26 else (if i < 28 then some n27 else some n28)) else (if i < 30 then some n29 else (if i < 31 then some n30 else some n31)))) else (if i < 37 then (if i < 34 then (if i < 33 then some n32 else some n33) else (if i < 35 then some n34 else (if i < 36 then some n35 else some n36))) else (if i < 40 then (if i < 38 then some n37 else (if i < 39 then some n38 else some n39)) else (if i < 41 then some n40 else (if i < 42 then some n41 else some n42)))))) else (if i < 65 then (if i < 54 then (if i < 48 then (if i < 45 then (if i < 44 then some n43 else some n44) else (if i < 46 then some n45 else (if i < 47 then some n46 else some n47))) else (if i < 51 then (if i < 49 then some n48 else (if i < 50 then some n49 else some n50)) else (if i < 52 then some n51 else (if i < 53 then some n52 else some n53)))) else (if i < 59 then (if i < 56 then (if i < 55 then some n54 else some n55) else (if i < 57 then some n56 else (if i < 58 then some n57 else some n58))) else (if i < 62 then (if i < 60 then some n59 else (if i < 61 then some n60 else some n61)) else (if i < 63 then some n62 else (if i < 64 then some n63 else some n64))))) else (if i < 76 then (if i < 70 then (if i < 67 then (if i < 66 then some n65 else some n66) else (if i < 68 then some n67 else (if i < 69 then some n68 else some n69))) else (if i < 73 then (if i < 71 then some n70 else (if i < 72 then some n71 else some n72)) else (if i < 74 then some n73 else (if i < 75 then some n74 else some n75)))) else (if i < 81 then (if i < 78 then (if i < 77 then some n76 else some n77) else (if i < 79 then some n78 else (if i < 80 then some n79 else some n80))) else (if i < 84 then (if i < 82 then some n81 else (if i < 83 then some n82 else some n83)) else (if i < 85 then some n84 else (if i < 86 then some n85 else some n86))))))) else (if i < 131 then (if i < 109 then (if i < 98 then (if i < 92 then (if i < 89 then (if i < 88 then some n87 else some n88) else (if i < 90 then some n89 else (if i < 91 then some n90 else some n91))) else (if i < 95 then (if i < 93 then some n92 else (if i < 94 then some n93 else some n94)) else (if i < 96 then some n95 else (if i < 97 then some n96 else some n97)))) else (if i < 103 then (if i < 100 then (if i < 99 then some n98 else some n99) else (if i < 101 then some n100 else (if i < 102 then some n101 else some n102))) else (if i < 106 then (if i < 104 then some n103 else (if i < 105 then some n104 else some n105)) else (if i < 107 then some n106 else (if i < 108 then some n107 else some n108))))) else (if i < 120 then (if i < 114 then (if i < 111 then (if i < 110 then some n109 else some n110) else (if i < 112 then some n111 else (if i < 113 then some n112 else some n113))) else (if i < 117 then (if i < 115 then some n114 else (if i < 116 then some n115 else some n116)) else (if i < 118 then some n117 else (if i < 119 then some n118 else some n119)))) else (if i < 125 then (if i < 122 then (if i < 121 then some n120 else some n121) else (if i < 123 then some n122 else (if i < 124 then some n123 else some n124))) else (if i < 128 then (if i < 126 then some n125 else (if i < 127 then some n126 else some n127)) else (if i < 129 then some n128 else (if i < 130 then some n129 else some n130)))))) else (if i < 153 then (if i < 142 then (if i < 136 then (if i < 133 then (if i < 132 then some n131 else some n132) else (if i < 134 then some n133 else (if i < 135 then some n134 else some n135))) else (if i < 139 then (if i < 137 then some n136 else (if i < 138 then some n137 else some n138)) else (if i < 140 then some n139 else (if i < 141 then some n140 else some n141)))) else (if i < 147 then (if i < 144 then (if i < 143 then some n142 else some n143) else (if i < 145 then some n144 else (if i < 146 then some n145 else some n146))) else (if i < 150 then (if i < 148 then some n147 else (if i < 149 then some n148 else some n149)) else (if i < 151 then some n150 else (if i < 152 then some n151 else some n152))))) else (if i < 164 then (if i < 158 then (if i < 155 then (if i < 154 then some n153 else some n154) else (if i < 156 then some n155 else (if i < 157 then some n156 else some n157))) else (if i < 161 then (if i < 159 then some n158 else (if i < 160 then some n159 else some n160)) else (if i < 162 then some n161 else (if i < 163 then some n162 else some n163)))) else (if i < 169 then (if i < 166 then (if i < 165 then some n164 else some n165) else (if i < 167 then some n166 else (if i < 168 then some n167 else some n168))) else (if i < 172 then (if i < 170 then some n169 else (if i < 171 then some n170 else some n171)) else (if i < 173 then some n172 else (if i < 174 then some n173 else some n174))))))))⟩

set_option maxRecDepth 100000 in
theorem viewsOK_0_4 : QFast.passBlock (QFast.checkRootAt fastViews fastNodes) 0 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem viewsOK_4_9 : QFast.passBlock (QFast.checkRootAt fastViews fastNodes) 4 5 = true := by decide +kernel

theorem viewsOK_0_9 : QFast.passBlock (QFast.checkRootAt fastViews fastNodes) 0 9 = true := @QFast.merge_blocks (QFast.checkRootAt fastViews fastNodes) 0 4 5 viewsOK_0_4 viewsOK_4_9

set_option maxRecDepth 100000 in
theorem viewsOK_9_13 : QFast.passBlock (QFast.checkRootAt fastViews fastNodes) 9 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem viewsOK_13_18 : QFast.passBlock (QFast.checkRootAt fastViews fastNodes) 13 5 = true := by decide +kernel

theorem viewsOK_9_18 : QFast.passBlock (QFast.checkRootAt fastViews fastNodes) 9 9 = true := @QFast.merge_blocks (QFast.checkRootAt fastViews fastNodes) 9 4 5 viewsOK_9_13 viewsOK_13_18

theorem viewsOK_0_18 : QFast.passBlock (QFast.checkRootAt fastViews fastNodes) 0 18 = true := @QFast.merge_blocks (QFast.checkRootAt fastViews fastNodes) 0 9 9 viewsOK_0_9 viewsOK_9_18

set_option maxRecDepth 100000 in
theorem viewsOK_18_22 : QFast.passBlock (QFast.checkRootAt fastViews fastNodes) 18 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem viewsOK_22_27 : QFast.passBlock (QFast.checkRootAt fastViews fastNodes) 22 5 = true := by decide +kernel

theorem viewsOK_18_27 : QFast.passBlock (QFast.checkRootAt fastViews fastNodes) 18 9 = true := @QFast.merge_blocks (QFast.checkRootAt fastViews fastNodes) 18 4 5 viewsOK_18_22 viewsOK_22_27

set_option maxRecDepth 100000 in
theorem viewsOK_27_32 : QFast.passBlock (QFast.checkRootAt fastViews fastNodes) 27 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem viewsOK_32_37 : QFast.passBlock (QFast.checkRootAt fastViews fastNodes) 32 5 = true := by decide +kernel

theorem viewsOK_27_37 : QFast.passBlock (QFast.checkRootAt fastViews fastNodes) 27 10 = true := @QFast.merge_blocks (QFast.checkRootAt fastViews fastNodes) 27 5 5 viewsOK_27_32 viewsOK_32_37

theorem viewsOK_18_37 : QFast.passBlock (QFast.checkRootAt fastViews fastNodes) 18 19 = true := @QFast.merge_blocks (QFast.checkRootAt fastViews fastNodes) 18 9 10 viewsOK_18_27 viewsOK_27_37

theorem viewsOK_0_37 : QFast.passBlock (QFast.checkRootAt fastViews fastNodes) 0 37 = true := @QFast.merge_blocks (QFast.checkRootAt fastViews fastNodes) 0 18 19 viewsOK_0_18 viewsOK_18_37

set_option maxRecDepth 100000 in
theorem nodesOK_0_5 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 0 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_5_10 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 5 5 = true := by decide +kernel

theorem nodesOK_0_10 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 0 10 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 0 5 5 nodesOK_0_5 nodesOK_5_10

set_option maxRecDepth 100000 in
theorem nodesOK_10_15 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 10 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_15_18 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 15 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_18_21 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 18 3 = true := by decide +kernel

theorem nodesOK_15_21 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 15 6 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 15 3 3 nodesOK_15_18 nodesOK_18_21

theorem nodesOK_10_21 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 10 11 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 10 5 6 nodesOK_10_15 nodesOK_15_21

theorem nodesOK_0_21 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 0 21 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 0 10 11 nodesOK_0_10 nodesOK_10_21

set_option maxRecDepth 100000 in
theorem nodesOK_21_26 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 21 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_26_29 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 26 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_29_32 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 29 3 = true := by decide +kernel

theorem nodesOK_26_32 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 26 6 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 26 3 3 nodesOK_26_29 nodesOK_29_32

theorem nodesOK_21_32 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 21 11 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 21 5 6 nodesOK_21_26 nodesOK_26_32

set_option maxRecDepth 100000 in
theorem nodesOK_32_37 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 32 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_37_40 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 37 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_40_43 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 40 3 = true := by decide +kernel

theorem nodesOK_37_43 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 37 6 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 37 3 3 nodesOK_37_40 nodesOK_40_43

theorem nodesOK_32_43 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 32 11 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 32 5 6 nodesOK_32_37 nodesOK_37_43

theorem nodesOK_21_43 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 21 22 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 21 11 11 nodesOK_21_32 nodesOK_32_43

theorem nodesOK_0_43 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 0 43 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 0 21 22 nodesOK_0_21 nodesOK_21_43

set_option maxRecDepth 100000 in
theorem nodesOK_43_48 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 43 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_48_51 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 48 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_51_54 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 51 3 = true := by decide +kernel

theorem nodesOK_48_54 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 48 6 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 48 3 3 nodesOK_48_51 nodesOK_51_54

theorem nodesOK_43_54 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 43 11 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 43 5 6 nodesOK_43_48 nodesOK_48_54

set_option maxRecDepth 100000 in
theorem nodesOK_54_59 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 54 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_59_62 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 59 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_62_65 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 62 3 = true := by decide +kernel

theorem nodesOK_59_65 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 59 6 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 59 3 3 nodesOK_59_62 nodesOK_62_65

theorem nodesOK_54_65 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 54 11 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 54 5 6 nodesOK_54_59 nodesOK_59_65

theorem nodesOK_43_65 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 43 22 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 43 11 11 nodesOK_43_54 nodesOK_54_65

set_option maxRecDepth 100000 in
theorem nodesOK_65_70 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 65 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_70_73 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 70 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_73_76 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 73 3 = true := by decide +kernel

theorem nodesOK_70_76 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 70 6 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 70 3 3 nodesOK_70_73 nodesOK_73_76

theorem nodesOK_65_76 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 65 11 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 65 5 6 nodesOK_65_70 nodesOK_70_76

set_option maxRecDepth 100000 in
theorem nodesOK_76_81 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 76 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_81_84 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 81 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_84_87 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 84 3 = true := by decide +kernel

theorem nodesOK_81_87 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 81 6 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 81 3 3 nodesOK_81_84 nodesOK_84_87

theorem nodesOK_76_87 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 76 11 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 76 5 6 nodesOK_76_81 nodesOK_81_87

theorem nodesOK_65_87 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 65 22 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 65 11 11 nodesOK_65_76 nodesOK_76_87

theorem nodesOK_43_87 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 43 44 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 43 22 22 nodesOK_43_65 nodesOK_65_87

theorem nodesOK_0_87 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 0 87 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 0 43 44 nodesOK_0_43 nodesOK_43_87

set_option maxRecDepth 100000 in
theorem nodesOK_87_92 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 87 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_92_95 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 92 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_95_98 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 95 3 = true := by decide +kernel

theorem nodesOK_92_98 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 92 6 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 92 3 3 nodesOK_92_95 nodesOK_95_98

theorem nodesOK_87_98 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 87 11 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 87 5 6 nodesOK_87_92 nodesOK_92_98

set_option maxRecDepth 100000 in
theorem nodesOK_98_103 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 98 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_103_106 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 103 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_106_109 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 106 3 = true := by decide +kernel

theorem nodesOK_103_109 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 103 6 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 103 3 3 nodesOK_103_106 nodesOK_106_109

theorem nodesOK_98_109 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 98 11 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 98 5 6 nodesOK_98_103 nodesOK_103_109

theorem nodesOK_87_109 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 87 22 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 87 11 11 nodesOK_87_98 nodesOK_98_109

set_option maxRecDepth 100000 in
theorem nodesOK_109_114 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 109 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_114_117 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 114 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_117_120 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 117 3 = true := by decide +kernel

theorem nodesOK_114_120 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 114 6 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 114 3 3 nodesOK_114_117 nodesOK_117_120

theorem nodesOK_109_120 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 109 11 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 109 5 6 nodesOK_109_114 nodesOK_114_120

set_option maxRecDepth 100000 in
theorem nodesOK_120_125 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 120 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_125_128 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 125 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_128_131 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 128 3 = true := by decide +kernel

theorem nodesOK_125_131 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 125 6 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 125 3 3 nodesOK_125_128 nodesOK_128_131

theorem nodesOK_120_131 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 120 11 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 120 5 6 nodesOK_120_125 nodesOK_125_131

theorem nodesOK_109_131 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 109 22 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 109 11 11 nodesOK_109_120 nodesOK_120_131

theorem nodesOK_87_131 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 87 44 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 87 22 22 nodesOK_87_109 nodesOK_109_131

set_option maxRecDepth 100000 in
theorem nodesOK_131_136 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 131 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_136_139 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 136 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_139_142 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 139 3 = true := by decide +kernel

theorem nodesOK_136_142 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 136 6 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 136 3 3 nodesOK_136_139 nodesOK_139_142

theorem nodesOK_131_142 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 131 11 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 131 5 6 nodesOK_131_136 nodesOK_136_142

set_option maxRecDepth 100000 in
theorem nodesOK_142_147 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 142 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_147_150 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 147 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_150_153 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 150 3 = true := by decide +kernel

theorem nodesOK_147_153 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 147 6 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 147 3 3 nodesOK_147_150 nodesOK_150_153

theorem nodesOK_142_153 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 142 11 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 142 5 6 nodesOK_142_147 nodesOK_147_153

theorem nodesOK_131_153 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 131 22 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 131 11 11 nodesOK_131_142 nodesOK_142_153

set_option maxRecDepth 100000 in
theorem nodesOK_153_158 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 153 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_158_161 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 158 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_161_164 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 161 3 = true := by decide +kernel

theorem nodesOK_158_164 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 158 6 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 158 3 3 nodesOK_158_161 nodesOK_161_164

theorem nodesOK_153_164 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 153 11 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 153 5 6 nodesOK_153_158 nodesOK_158_164

set_option maxRecDepth 100000 in
theorem nodesOK_164_169 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 164 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_169_172 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 169 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodesOK_172_175 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 172 3 = true := by decide +kernel

theorem nodesOK_169_175 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 169 6 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 169 3 3 nodesOK_169_172 nodesOK_172_175

theorem nodesOK_164_175 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 164 11 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 164 5 6 nodesOK_164_169 nodesOK_169_175

theorem nodesOK_153_175 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 153 22 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 153 11 11 nodesOK_153_164 nodesOK_164_175

theorem nodesOK_131_175 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 131 44 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 131 22 22 nodesOK_131_153 nodesOK_153_175

theorem nodesOK_87_175 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 87 88 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 87 44 44 nodesOK_87_131 nodesOK_131_175

theorem nodesOK_0_175 : QFast.passBlock (QFast.checkNodeAt fastViews fastNodes) 0 175 = true := @QFast.merge_blocks (QFast.checkNodeAt fastViews fastNodes) 0 87 88 nodesOK_0_87 nodesOK_87_175

theorem rootNegative : ¬ CoreSigned.build signedOps (0xe888a880e880a080 : Word) 9 Direct64.cols.toFinset := by
  exact QFast.certified_view fastViews fastNodes viewsOK_0_37 nodesOK_0_175 (i := 36) (v := v36) rfl
end SignedProjection
end PEqualNP.Outside.L_meta_83889_aux

theorem PEqualNP.Outside.L_meta_83889 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3901270144 * 2 ^ 32 + 3900743808) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3901270144 * 2 ^ 32 + 3900743808) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_83889_aux.LowerSymSix.finish PEqualNP.Outside.L_meta_83889_aux.SignedProjection.rootNegative
