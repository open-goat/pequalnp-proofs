import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73538_aux

namespace Physical73538

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

abbrev W := BitVec 88
def goal : W := (-1 : BitVec 44) ++ (0 : BitVec 44)
def ops (a b : W) : List W := [a &&& b,a ||| b]

inductive Build : Nat → Nat → Finset W → Prop where
  | done {s} : goal ∈ s → Build 0 0 s
  | binary {b u s a c z} : a ∈ s → c ∈ s → a ≠ c → z ∈ ops a c →
      Build b u (insert z s) → Build (b+1) u s
  | unary {b u s a} : a ∈ s → Build b u (insert (~~~a) s) → Build b (u+1) s
  | skipBinary {b u s} : Build b u s → Build (b+1) u s
  | skipUnary {b u s} : Build b u s → Build b (u+1) s

inductive Live : Nat → Nat → Finset W → Prop where
  | done : Live 0 0 {goal}
  | binary {b u s a c z rest} : a ≠ c → z ∈ ops a c → z ∉ s →
      s = insert a (insert c rest) → Live b u (insert z rest) → Live (b+1) u s
  | unary {b u s a rest} : ~~~a ∉ s → s = insert a rest →
      Live b u (insert (~~~a) rest) → Live b (u+1) s

theorem need_new {s t : Finset W} {z : W} (hs : t ⊆ insert z s) (loss : ¬ t ⊆ s) :
    z ∈ t ∧ z ∉ s ∧ t.erase z ⊆ s := by
  have hz : z ∈ t := by
    by_contra no
    apply loss
    intro p hp
    exact (Finset.mem_insert.mp (hs hp)).resolve_left (fun he => no (he ▸ hp))
  have hn : z ∉ s := by
    intro yes
    apply loss
    simpa only [Finset.insert_eq_of_mem yes] using hs
  refine ⟨hz,hn,?_⟩
  intro p hp
  obtain ⟨ne,member⟩ := Finset.mem_erase.mp hp
  exact (Finset.mem_insert.mp (hs member)).resolve_left ne

theorem compress {b u : Nat} {s : Finset W} (h : Build b u s) :
    ∃ b' ≤ b, ∃ u' ≤ u, ∃ t ⊆ s, Live b' u' t := by
  induction h with
  | done here =>
    exact ⟨0,le_rfl,0,le_rfl,{goal},Finset.singleton_subset_iff.mpr here,Live.done⟩
  | skipBinary _ ih =>
    obtain ⟨b,hb,u,hu,t,ht,hl⟩ := ih
    exact ⟨b,by omega,u,hu,t,ht,hl⟩
  | skipUnary _ ih =>
    obtain ⟨b,hb,u,hu,t,ht,hl⟩ := ih
    exact ⟨b,hb,u,by omega,t,ht,hl⟩
  | @binary b u s a c z ha hc ne hop _ ih =>
    obtain ⟨d,hd,e,he,t,ht,hl⟩ := ih
    by_cases same : t ⊆ s
    · exact ⟨d,by omega,e,he,t,same,hl⟩
    obtain ⟨hz,hn,hr⟩ := need_new ht same
    let r := t.erase z
    have backed : insert z r = t := Finset.insert_erase hz
    have hs : insert a (insert c r) ⊆ s := Finset.insert_subset ha (Finset.insert_subset hc hr)
    refine ⟨d+1,by omega,e,he,_,hs,Live.binary ne hop (fun hz => hn (hs hz)) rfl ?_⟩
    rw [backed]
    exact hl
  | @unary b u s a ha _ ih =>
    obtain ⟨d,hd,e,he,t,ht,hl⟩ := ih
    by_cases same : t ⊆ s
    · exact ⟨d,hd,e,by omega,t,same,hl⟩
    obtain ⟨hz,hn,hr⟩ := need_new ht same
    let r := t.erase (~~~a)
    have backed : insert (~~~a) r = t := Finset.insert_erase hz
    have hs : insert a r ⊆ s := Finset.insert_subset ha hr
    refine ⟨d,hd,e+1,by omega,_,hs,Live.unary (fun hz => hn (hs hz)) rfl ?_⟩
    rw [backed]
    exact hl

theorem live_card {b u : Nat} {s : Finset W} (h : Live b u s) : s.card ≤ b+1 := by
  induction h with
  | done => simp
  | @binary b u s a c z rest _ _ fresh eq _ ih =>
    have hn : z ∉ rest := fun atR => fresh (eq ▸ by simp [atR])
    rw [Finset.card_insert_of_notMem hn] at ih
    rw [eq]
    have l := Finset.card_insert_le a (insert c rest)
    have r := Finset.card_insert_le c rest
    omega
  | @unary b u s a rest fresh eq _ ih =>
    have hn : ~~~a ∉ rest := fun atR => fresh (eq ▸ by simp [atR])
    rw [Finset.card_insert_of_notMem hn] at ih
    rw [eq]
    have l := Finset.card_insert_le a rest
    omega


end Physical73538

namespace Physical73538

def directed (i : Fin 44) (w : W) : Prop :=
  w.getLsbD (44+i.val) = true ∧ w.getLsbD i.val = false

def separates (i : Fin 44) (w : W) : Prop :=
  w.getLsbD (44+i.val) ≠ w.getLsbD i.val

def slot (u : Nat) (i : Fin 44) (w : W) : Prop :=
  if u = 0 then directed i w else separates i w

theorem binary_slot (u : Nat) (i : Fin 44) (a b z : W) (hz : z ∈ ops a b)
    (h : slot u i z) : slot u i a ∨ slot u i b := by
  simp only [ops,List.mem_cons,List.not_mem_nil,or_false] at hz
  by_cases m : u = 0
  · simp only [slot,m,ite_true,directed] at *
    rcases hz with rfl | rfl
    · simp only [BitVec.getLsbD_and,Bool.and_eq_true,Bool.and_eq_false_iff] at h
      tauto
    · simp only [BitVec.getLsbD_or,Bool.or_eq_true,Bool.or_eq_false_iff] at h
      tauto
  · simp only [slot,m,ite_false,separates] at *
    by_contra! fail
    rcases hz with rfl | rfl <;>
      simp_all only [BitVec.getLsbD_and,BitVec.getLsbD_or] <;> exact h rfl

theorem unary_slot (u : Nat) (nonzero : u ≠ 0) (i : Fin 44) (a : W)
    (h : slot u i (~~~a)) : slot u i a := by
  have hi : i.val < 88 := by omega
  have hi' : 44+i.val < 88 := by omega
  simp only [slot,nonzero,ite_false,separates,BitVec.getLsbD_not,hi,hi',decide_true,
    Bool.true_and] at *
  intro eq
  exact h (congrArg Bool.not eq)

set_option maxRecDepth 16000 in
theorem goal_slot (u : Nat) (i : Fin 44) : slot u i goal := by
  have hd : ∀ j : Fin 44, directed j goal := by unfold directed; decide +kernel
  have hs : ∀ j : Fin 44, separates j goal := by unfold separates; decide +kernel
  by_cases hu : u = 0 <;> simp only [slot,hu,ite_true,ite_false,hd,hs]

theorem live_slot {b u budget : Nat} {s : Finset W} (h : Live b u s) (count : u ≤ budget)
    (i : Fin 44) : ∃ w ∈ s, slot budget i w := by
  induction h with
  | done => exact ⟨goal,by simp,goal_slot budget i⟩
  | @binary b u s a c z rest distinct op fresh eq tail ih =>
    obtain ⟨q,hq,hslot⟩ := ih count
    rw [eq]
    rcases Finset.mem_insert.mp hq with rfl | here
    · rcases binary_slot budget i a c _ op hslot with left | right
      · exact ⟨a,Finset.mem_insert_self _ _,left⟩
      · exact ⟨c,Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),right⟩
    · exact ⟨q,by simp [here],hslot⟩
  | @unary b u s a rest fresh eq tail ih =>
    obtain ⟨q,hq,hslot⟩ := ih (by omega)
    rw [eq]
    rcases Finset.mem_insert.mp hq with rfl | here
    · exact ⟨a,Finset.mem_insert_self _ _,unary_slot budget (by omega) i a hslot⟩
    · exact ⟨q,Finset.mem_insert_of_mem here,hslot⟩

def mask (u : Nat) (w : W) : BitVec 44 :=
  if u = 0 then ((w >>> 44) &&& ~~~w).setWidth 44
  else ((w >>> 44) ^^^ w).setWidth 44

def combined (u : Nat) (ws : List W) : BitVec 44 :=
  ws.foldr (fun w r => mask u w ||| r) 0

theorem mask_slot (u : Nat) (i : Fin 44) (w : W) :
    (mask u w).getLsbD i.val = true ↔ slot u i w := by
  have hi : i.val < 88 := by omega
  have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
  by_cases hu : u = 0
  · simp [mask,slot,hu,directed,i.isLt,hi,Nat.add_comm]
  · simp [mask,slot,hu,separates,i.isLt,hi,Nat.add_comm,bx]

theorem combined_slot (u : Nat) (ws : List W) (i : Fin 44) :
    (combined u ws).getLsbD i.val = true ↔ ∃ w ∈ ws, slot u i w := by
  induction ws with
  | nil => simp [combined]
  | cons w ws ih =>
    change (mask u w ||| combined u ws).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, mask_slot, ih]
    simp

theorem whole_mask {b u budget : Nat} {ws : List W}
    (h : Live b u ws.toFinset) (allow : u ≤ budget) : combined budget ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_slot h allow ⟨j,hj⟩
  have hb := (combined_slot budget ws ⟨j,hj⟩).mpr (by simpa using hw)
  change (combined budget ws)[j] = (BitVec.allOnes 44)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hb

end Physical73538

namespace Physical73538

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



def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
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

theorem kept_one {a : W} {ws r : List W} {t : Finset W}
    (perm : ws.Perm (a::r)) (nd : ws.Nodup) (equal : ws.toFinset=insert a t) :
    ∃ kept ∈ [r,a::r], kept.Nodup ∧ kept.toFinset=t := by
  have fresh : a ∉ r := (List.nodup_cons.mp (perm.nodup_iff.mp nd)).1
  have restIn : ∀ x, x ∈ r ↔ x ∈ t ∧ x ≠ a := by
    intro x
    have h : x ∈ insert a t ↔ x = a ∨ x ∈ r := by
      rw [←equal,List.mem_toFinset,perm.mem_iff]
      simp
    simp only [Finset.mem_insert] at h
    have hn : x ∈ r → x ≠ a := fun here eq => fresh (eq ▸ here)
    tauto
  by_cases here : a ∈ t
  · refine ⟨a::r,by simp,perm.nodup_iff.mp nd,?_⟩
    ext w
    simp only [List.mem_toFinset,List.mem_cons,restIn]
    by_cases same : w = a
    · subst w; simp [here]
    · simp [same]
  · refine ⟨r,by simp,(List.nodup_cons.mp (perm.nodup_iff.mp nd)).2,?_⟩
    ext w
    simp only [List.mem_toFinset,restIn]
    exact ⟨And.left,fun h => ⟨h,fun eq => here (eq ▸ h)⟩⟩

theorem ops_swap (a b : W) : ops a b = ops b a := by
  simp [ops,BitVec.and_comm a b,BitVec.or_comm a b]

def allowed (width u : Nat) (state : List W) : Bool :=
  decide (state.length ≤ width) && (combined u state == -1)

theorem admitted {b u width U} {ws : List W} (h : Live b u ws.toFinset)
    (nd : ws.Nodup) (size : b+1 ≤ width) (uses : u ≤ U) : allowed width U ws = true := by
  have k := live_card h
  rw [List.toFinset_card_of_nodup nd] at k
  simp [allowed,le_trans k size,whole_mask h uses]

def roots (B U : Nat) (raw : List W) : List (List W) :=
  raw.sublists.filter (allowed (B+1) U)

end Physical73538

namespace Physical73538

section PackedInputValues

def packed0 : W := (285245444#44) ++ (0#44)
def packed1 : W := (139654595584#44) ++ (0#44)
def packed2 : W := (244344423424#44) ++ (274609471488#44)
def packed3 : W := (244344424243#44) ++ (274609475583#44)
def packed4 : W := (283468382272#44) ++ (0#44)
def packed5 : W := (283468787776#44) ++ (4190208#44)
def packed6 : W := (283468788595#44) ++ (4194303#44)
def packed7 : W := (527813211200#44) ++ (274613661696#44)
def packed8 : W := (567267065988#44) ++ (264241152#44)
def packed9 : W := (567267066807#44) ++ (264245247#44)
def packed10 : W := (811611489412#44) ++ (274873712640#44)
def packed11 : W := (850437619904#44) ++ (17583596110064#44)
def packed12 : W := (850437620723#44) ++ (17583596113919#44)
def packed13 : W := (850438025408#44) ++ (17583600300272#44)
def packed14 : W := (850735448260#44) ++ (17583860351216#44)
def packed15 : W := (850735853764#44) ++ (268431360#44)
def packed16 : W := (1094782043328#44) ++ (17591917609200#44)
def packed17 : W := (1095080278007#44) ++ (274877906943#44)
def packed18 : W := (1134412566801#44) ++ (0#44)
def packed19 : W := (1134412567347#44) ++ (4095#44)
def packed20 : W := (1343860380945#44) ++ (274609471488#44)
def packed21 : W := (1417881219409#44) ++ (4190208#44)
def packed22 : W := (1701675438485#44) ++ (264241152#44)
def packed23 : W := (1984850186705#44) ++ (17583596110064#44)
def packed24 : W := (2268825133602#44) ++ (0#44)
def packed25 : W := (2268825133875#44) ++ (4095#44)
def packed26 : W := (2443376338466#44) ++ (274609471488#44)
def packed27 : W := (2552293651042#44) ++ (4190208#44)
def packed28 : W := (2836083810982#44) ++ (264241152#44)
def packed29 : W := (3119262753506#44) ++ (17583596110064#44)
def packed30 : W := (3403237700403#44) ++ (0#44)
def packed31 : W := (3970492183479#44) ++ (264241152#44)
def packed32 : W := (4253675320307#44) ++ (17583596110064#44)
def packed33 : W := (4402341543944#44) ++ (0#44)
def packed34 : W := (4402626789388#44) ++ (8321626127#44)
def packed35 : W := (4402626790207#44) ++ (8321630207#44)
def packed36 : W := (4646971212812#44) ++ (274609598479#44)
def packed37 : W := (4686095577164#44) ++ (8325689359#44)
def packed38 : W := (4969608609932#44) ++ (8585867279#44)
def packed39 : W := (5253064409292#44) ++ (17591917736191#44)
def packed40 : W := (5537039356189#44) ++ (8321626127#44)
def packed41 : W := (6671451922990#44) ++ (8321626127#44)
def packed42 : W := (8656302109695#44) ++ (17591917736191#44)
def packed43 : W := (8935883934720#44) ++ (268308224#44)
def packed44 : W := (8935883935539#44) ++ (268308479#44)
def packed45 : W := (9040573762560#44) ++ (274877779712#44)
def packed46 : W := (9219352722496#44) ++ (268435200#44)
def packed47 : W := (9503151000708#44) ++ (268308224#44)
def packed48 : W := (9786321554624#44) ++ (17583864418288#44)
def packed49 : W := (10070296501521#44) ++ (268308224#44)
def packed50 : W := (11204709068322#44) ++ (268308224#44)
def packed51 : W := (12339121635123#44) ++ (268308224#44)
def packed52 : W := (13189559255027#44) ++ (17583864418288#44)
def packed53 : W := (13338510724108#44) ++ (8589934351#44)
def packed54 : W := (16497105766408#44) ++ (17317308137472#44)
def packed55 : W := (16497105767227#44) ++ (17317308141567#44)
def packed56 : W := (16497391011852#44) ++ (17325629763599#44)
def packed57 : W := (16532006705433#44) ++ (17317308137472#44)
def packed58 : W := (16566907644458#44) ++ (17317308137472#44)
def packed59 : W := (16601808583483#44) ++ (17317308137472#44)
def packed60 : W := (16636760361992#44) ++ (17317576445696#44)
def packed61 : W := (16741450189832#44) ++ (17591917608960#44)
def packed62 : W := (16741748424511#44) ++ (8589934351#44)
def packed63 : W := (16780574554184#44) ++ (17317312327680#44)
def packed64 : W := (17024918978427#44) ++ (17591921803263#44)
def packed65 : W := (17064372832396#44) ++ (17317572378624#44)
def packed66 : W := (17308717256639#44) ++ (17592181854207#44)
def packed67 : W := (17347543386312#44) ++ (17583596110064#44)
def packed68 : W := (17347841620991#44) ++ (17317576572927#44)
def packed69 : W := (17592186043596#44) ++ (17592186040320#44)

end PackedInputValues

def raw : List W := [14408000370380799#88,
  packed5,
  packed8,
  packed2,
  packed54,
  packed18,
  packed24,
  packed34,
  packed11,
  packed43]
def xIndices : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,4,4,4,4,4,4,0,0,2,4,0,0,1,2,0,0,3,4,1,1,1,2,4,1,1,1,3,4,2,2,2,2,3,4,2,3,3,3,4,1,2,3,3,3,1,2,4,4,4,4]
def yIndices : List Nat := [2,2,2,2,3,3,3,3,4,4,4,4,2,2,2,2,2,4,4,4,4,4,4,4,4,4,4,4,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,0,1,2,2,0,1,3,3,0,1,4,4,0,1,3,2,2,0,1,3,4,4,0,1,2,3,4,4,2,0,1,4,2,3,3,0,1,4,3,3,0,1,2,4]
def row (i : Fin 88) : Fin 5 := Fin.ofNat 5 (xIndices.getD i.val 0)
def col (i : Fin 88) : Fin 5 := Fin.ofNat 5 (yIndices.getD i.val 0)
def target (u v : Fin 5) : Bool := (24755555 : Nat).testBit (5 * u.val + v.val)
theorem raw_unique : raw.Nodup := by decide +kernel
end Physical73538

namespace Physical73538
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def bit (k : Fin 88) (z : W) : Bool := z[k.val]
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem read_bit (w : List W) (i : ℕ) (k : Fin 88) :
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

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 88) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#88)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      bit0,Bool.not_false]

def holds (av : Finset W) (z : W) : Prop := z = 0 ∨ z = ~~~0 ∨ z ∈ av

theorem holds_insert {av : Finset W} {z u : W} (h : holds av z) : holds (insert u av) z := by
  rcases h with zero | ones | avail
  · exact .inl zero
  · exact .inr (.inl ones)
  · exact .inr (.inr (Finset.mem_insert_of_mem avail))

theorem read_available {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · exact .inl (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : w.length ≤ i)])

def outcome (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ ops a b

theorem and_outcome {av : Finset W} {a b : W} (ha : holds av a) (hb : holds av b) :
    outcome av (a &&& b) := by
  by_cases same : a = b
  · exact Or.inl (by simpa [same] using hb)
  rcases ha with rfl | rfl | la
  · exact Or.inl (by simp [holds])
  · left
    change holds av (~~~(0#88) &&& b)
    rw [BitVec.not_zero, BitVec.allOnes_and]
    exact hb
  rcases hb with rfl | rfl | lb
  · exact Or.inl (by simp [holds])
  · left
    change holds av (a &&& ~~~(0#88))
    rw [BitVec.not_zero, BitVec.and_allOnes]
    exact .inr (.inr la)
  · exact Or.inr ⟨a,la,b,lb,same,by simp [ops]⟩

theorem or_outcome {av : Finset W} {a b : W} (ha : holds av a) (hb : holds av b) :
    outcome av (a ||| b) := by
  by_cases same : a = b
  · exact Or.inl (by simpa [same] using hb)
  rcases ha with rfl | rfl | la
  · exact Or.inl (by simpa using hb)
  · left
    change holds av (~~~(0#88) ||| b)
    rw [BitVec.not_zero, BitVec.allOnes_or]
    exact .inr (.inl BitVec.not_zero.symm)
  rcases hb with rfl | rfl | lb
  · exact Or.inl (by simpa using (show holds av a from .inr (.inr la)))
  · left
    change holds av (a ||| ~~~(0#88))
    rw [BitVec.not_zero, BitVec.or_allOnes]
    exact .inr (.inl BitVec.not_zero.symm)
  · exact Or.inr ⟨a,la,b,lb,same,by simp [ops]⟩


theorem binaryGate (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (a : g.op = .and ∨ g.op = .or) (cap : g.inputs.length ≤ 2) :
    outcome av (action w g) := by
  obtain ⟨op,args⟩ := g
  change op = .and ∨ op = .or at a
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases a with rfl | rfl <;>
    simp only [action,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons]
  · exact .inl (.inr (.inl rfl))
  · exact .inl (.inl rfl)
  · change outcome av (w.getD i 0 &&& ~~~(0#88))
    rw [BitVec.not_zero, BitVec.and_allOnes]
    exact .inl (read_available hw i)
  · change outcome av (w.getD i 0 ||| (0#88))
    rw [BitVec.or_zero]
    exact .inl (read_available hw i)
  · change outcome av (w.getD i 0 &&& (w.getD j 0 &&& ~~~(0#88)))
    rw [BitVec.not_zero, BitVec.and_allOnes]
    exact and_outcome (read_available hw i) (read_available hw j)
  · change outcome av (w.getD i 0 ||| (w.getD j 0 ||| (0#88)))
    rw [BitVec.or_zero]
    exact or_outcome (read_available hw i) (read_available hw j)

theorem unaryGate (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (h : g.op = .not) :
    holds av (action w g) ∨ ∃ v ∈ av, action w g = ~~~v := by
  rw [action,h]
  rcases g.inputs with _ | ⟨a,_⟩
  · exact .inl (.inr (.inl rfl))
  · change holds av (~~~(w.getD a 0)) ∨ ∃ v ∈ av, ~~~(w.getD a 0) = ~~~v
    rcases read_available hw a with eq | eq | hit
    · exact .inl (.inr (.inl (congrArg _ eq)))
    · rw [eq,BitVec.not_not]
      exact .inl (.inl rfl)
    · exact .inr ⟨_,hit,rfl⟩

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true

def binaryCost (gs : List Gate) : Nat := gs.countP isBinary
def unaryCost (gs : List Gate) : Nat := gs.countP (fun g => !isBinary g)

theorem size_sum (gs : List Gate) : binaryCost gs + unaryCost gs = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases z : isBinary g <;>
      simp only [binaryCost,unaryCost,List.countP_cons,z,Bool.not_false,Bool.not_true,
        Bool.false_eq_true,ite_true,ite_false,List.length_cons] at *
    all_goals omega

set_option maxRecDepth 8000 in
theorem compile (gs : List Gate) (out : Nat) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k goal) :
    Build (binaryCost gs) (unaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have got : w.getD out 0 = goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil,read_bit,bit] using he ⟨i,hi⟩
    have done := got ▸ read_available hw out
    rcases done with zero | ones | h
    · exact ((by decide : goal ≠ 0) zero).elim
    · exact ((by decide : goal ≠ ~~~0) ones).elim
    · exact Build.done h
  | cons g gs ih =>
    let z := action w g
    have good := hg g (by simp)
    have tailEval (k : Fin 88) :
        (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      simpa only [List.foldl_cons,action_spec w g good k] using he k
    have cont (A : Finset W) (old : ∀ u ∈ w, holds A u) (new : holds A z) :
        Build (binaryCost gs) (unaryCost gs) A :=
      ih (fun t ht => hg t (by simp [ht])) _ _ (by
        intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · exact old u hu
        · exact (List.mem_singleton.mp hu) ▸ new) tailEval
    have existing : holds av z → Build (binaryCost gs) (unaryCost gs) av := cont av hw
    have useNew : Build (binaryCost gs) (unaryCost gs) (insert z av) :=
      cont (insert z av) (fun u hu => holds_insert (hw u hu))
        (.inr (.inr (Finset.mem_insert_self _ _)))
    have liftBin (h : g.op = .and ∨ g.op = .or) : Build (binaryCost gs+1) (unaryCost gs) av := by
      rcases binaryGate w av hw g h good.2 with live | ⟨a,ha,b,hb,ne,term⟩
      · exact Build.skipBinary (existing live)
      · exact Build.binary ha hb ne term useNew
    have liftUn (h : g.op = .not) : Build (binaryCost gs) (unaryCost gs+1) av := by
      rcases unaryGate w av hw g h with live | ⟨a,ha,eq⟩
      · exact Build.skipUnary (existing live)
      · have he : z = ~~~a := eq
        exact Build.unary ha (he ▸ useNew)
    rcases good.1 with eq | eq | eq
    · simpa [binaryCost,unaryCost,isBinary,eq,List.countP_cons] using liftBin (.inl eq)
    · simpa [binaryCost,unaryCost,isBinary,eq,List.countP_cons] using liftBin (.inr eq)
    · simpa [binaryCost,unaryCost,isBinary,eq,List.countP_cons] using liftUn eq

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem actualRows : ∀ k : Fin 88, raw.map (bit k) = oneEach (row k) (col k) := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem actualTarget : ∀ k : Fin 88, target (row k) (col k) = bit k goal := by
  decide +kernel

theorem bridge (C : Circuit) (model : FanInTwo C) (spec : Represents target C) :
    Build (binaryCost C.gates) (unaryCost C.gates) raw.toFinset := by
  apply compile C.gates C.output
  · intro g hg
    simpa only [legal,Set.mem_insert_iff,Set.mem_singleton_iff] using model g hg
  · exact fun w hw => .inr (.inr (List.mem_toFinset.mpr hw))
  · intro k
    change C.eval (raw.map (bit k)) = bit k goal
    rw [actualRows,spec,actualTarget]

end Physical73538

namespace Prototype73538

noncomputable section

section PackedCutsWithCreditToLMeta73898

abbrev State := List (Nat × Nat × Nat)
def lineMask : Nat := 17592186044415
def wordMask : Nat := 2^88-1
def outputMask : Nat := lineMask <<< 44

def force (w : Nat) (next : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (next 0) (fun x _ => next (x+1)) w

def orB (a b : Bool) : Bool := Bool.rec b true a

def mask0 (w : Nat) : Nat := Nat.land (w >>> 44) (lineMask-(w &&& lineMask))
def mask1 (w : Nat) : Nat := (Nat.xor (w >>> 44) w) &&& lineMask

def annotate (w : Nat) (next : (Nat × Nat × Nat) → Bool) : Bool :=
  force w (fun v => force (mask0 v) (fun a => force (mask1 v) (fun b => next (v,a,b))))

def tag (u : Nat) (v : Nat × Nat × Nat) : Nat := Bool.rec v.2.2 v.2.1 (Nat.beq 0 u)

def seen (z : Nat) (ws : State) : Bool :=
  ws.foldr (fun a r => orB (Nat.beq z a.1) r) false

def covered (u : Nat) (ws : State) : Nat :=
  ws.foldr (fun a b => Nat.lor (tag u a) b) 0

def revK (ws acc : State) (next : State → Bool) : Bool :=
  (List.rec (motive := fun _ => State → Bool) (fun acc => next acc)
     (fun w _ ih acc => ih (w::acc)) ws) acc

def consume (need : Nat) (next : State → Bool) (ws : State) : Bool :=
  Bool.rec false (next ws) (Nat.beq need lineMask)

def buildBinary (space u : Nat) (next : State → Bool) (a b : Nat × Nat × Nat)
    (base : Nat) (pre mid post : State) (z : Nat) : Bool :=
  annotate z (fun new =>
    Bool.rec
      (force (Nat.lor (tag u new) base) (fun k =>
        revK mid post (fun r => revK pre r (fun rest =>
          orB (consume k next (new::rest))
            (Bool.rec false
              (orB (consume (Nat.lor k (tag u a)) next (new::a::rest))
                (orB (consume (Nat.lor k (tag u b)) next (new::b::rest))
                  (Bool.rec false (next (new::a::b::rest)) (Nat.ble 2 space))))
              (Nat.ble 1 space))))))
      false
      (orB (Nat.beq new.1 a.1) (orB (Nat.beq new.1 b.1)
         (orB (seen new.1 pre) (orB (seen new.1 mid) (seen new.1 post))))))

def inner (space u : Nat) (next : State → Bool) (a : Nat × Nat × Nat)
    (pre : State) (preMask : Nat) (rest mid : State) (midMask : Nat) : Bool :=
  (List.rec (motive := fun _ => State → Nat → Bool) (fun _ _ => false)
    (fun b post ih mid midMask =>
      let base := Nat.lor (Nat.lor preMask midMask) (covered u post)
      Bool.rec (ih (b::mid) (Nat.lor midMask (tag u b))) true
        (orB (buildBinary space u next a b base pre mid post (Nat.land a.1 b.1))
          (buildBinary space u next a b base pre mid post (Nat.lor a.1 b.1))))
    rest) mid midMask

def outer (space u : Nat) (next : State → Bool) (ws pre : State) (preMask : Nat) : Bool :=
  (List.rec (motive := fun _ => State → Nat → Bool) (fun _ _ => false)
    (fun a rest ih pre preMask =>
      Bool.rec (ih (a::pre) (Nat.lor preMask (tag u a))) true
        (inner space u next a pre preMask rest [] 0)) ws) pre preMask

def negs (space u : Nat) (next : State → Bool) (ws pre : State) : Bool :=
  (List.rec (motive := fun _ => State → Bool) (fun _ => false)
    (fun w rest ih pre =>
      Bool.rec (ih (w::pre)) true
        (annotate (wordMask-w.1) (fun z =>
          Bool.rec
            (revK pre rest (fun r =>
              let cover := Nat.lor (tag u z) (covered u r)
              orB (consume cover next (z::r))
                (Bool.rec false (consume (Nat.lor cover (tag u w)) next (z::w::r)) (Nat.ble 1 space))))
            false (orB (seen z.1 pre) (seen z.1 rest)))))
    ws) pre

def scan : Nat → Nat → Nat → State → Bool
  | 0,_,_,xs => seen outputMask xs
  | m+1,b,u,xs =>
    let space := b+1-xs.length
    orB (seen outputMask xs)
      (orB (Bool.rec false (outer space u (scan m (b-1) u) xs [] 0) (Nat.ble 1 b))
        (Bool.rec false (negs space (u-1) (scan m b (u-1)) xs []) (Nat.ble 1 u)))

def start (xs : List Nat) (state : State) (next : State → Bool) : Bool :=
  (List.rec (motive := fun _ => State → Bool) next
    (fun w _ ih state => annotate w (fun q => ih (q::state))) xs) state

end PackedCutsWithCreditToLMeta73898
end
end Prototype73538

namespace Physical73538
open Prototype73538

def ann (x : W) : Nat × Nat × Nat := (x.toNat, mask0 x.toNat, mask1 x.toNat)
def S (ws : List W) : State := ws.map ann

@[simp] theorem force_eq (x : Nat) (f : Nat → Bool) : force x f = f x := by
  cases x <;> rfl

@[simp] theorem annotate_eq (x : W) (f : (Nat × Nat × Nat) → Bool) :
    annotate x.toNat f = f (ann x) := by simp [annotate,ann]

@[simp] theorem orB_eq (a b : Bool) : orB a b = (a || b) := by
  cases a <;> rfl

@[simp] theorem tag_eq (u : Nat) (x : W) : tag u (ann x) = (mask u x).toNat := by
  have high : x.toNat >>> 44 < 2^44 := by
    simpa only [BitVec.toNat_ushiftRight] using x.toNat_ushiftRight_lt 44 (by decide)
  have modHigh := Nat.mod_eq_of_lt high
  by_cases h : u = 0
  · subst u
    change mask0 x.toNat = (((x >>> 44) &&& ~~~x).setWidth 44).toNat
    simp only [mask0,BitVec.toNat_setWidth,BitVec.toNat_and,
      BitVec.toNat_ushiftRight,BitVec.toNat_not]
    have low : (2^88-1-x.toNat) % (2^44) = 2^44-1-x.toNat % (2^44) := by
      have hx := x.isLt
      omega
    rw [Nat.and_mod_two_pow,modHigh,low]
    change (x.toNat >>> 44) &&& ((2^44-1) - (x.toNat &&& (2^44-1))) =
      (x.toNat >>> 44) &&& ((2^44-1) - x.toNat % (2^44))
    rw [Nat.and_two_pow_sub_one_eq_mod]
  · have hbeq : ((0 : Nat) == u) = false := by simp [Ne.symm h]
    change Nat.beq 0 u = false at hbeq
    simp only [tag,ann,hbeq,mask,if_neg h,mask1,BitVec.toNat_setWidth,
      BitVec.toNat_xor,BitVec.toNat_ushiftRight]
    change ((x.toNat >>> 44) ^^^ x.toNat) &&& (2^44-1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]

@[simp] theorem cover_eq (u : Nat) (ws : List W) :
    covered u (S ws) = (combined u ws).toNat := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Nat.lor (tag u (ann x)) (covered u (S xs)) = _
    simp [combined,BitVec.toNat_or,ih]

@[simp] theorem length_S (ws : List W) : (S ws).length = ws.length := by simp [S]

@[simp] theorem seen_eq (z : W) (ws : List W) :
    seen z.toNat (S ws) = ws.contains z := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem]
  induction ws with
  | nil => simp [seen,S]
  | cons x xs ih =>
    change orB (z.toNat == x.toNat) (seen z.toNat (S xs)) = true ↔ _
    rw [orB_eq,Bool.or_eq_true,ih]
    simp [List.mem_cons,BitVec.toNat_inj]

@[simp] theorem revK_eq (ws acc : State) (next : State → Bool) :
    revK ws acc next = next (ws.reverse ++ acc) := by
  induction ws generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    change revK xs (x::acc) next = _
    rw [ih,List.reverse_cons,List.append_assoc]
    rfl

theorem start_eq (ws : List W) (acc : State) (next : State → Bool) :
    start (ws.map BitVec.toNat) acc next = next (S ws.reverse ++ acc) := by
  induction ws generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    change annotate x.toNat (fun q => start (xs.map BitVec.toNat) (q::acc) next) = _
    rw [annotate_eq,ih,List.reverse_cons]
    simp [S,List.append_assoc]

theorem test_cover {u : Nat} {ws : List W} (h : combined u ws = -1) :
    covered u (S ws) = lineMask := by
  rw [cover_eq,h]
  rfl

theorem complement (x : W) : wordMask - x.toNat = (~~~x).toNat := by
  rw [BitVec.toNat_not]
  rfl

end Physical73538

namespace Physical73538
open Prototype73538

@[simp] theorem S_cons (x : W) (xs : List W) : S (x::xs) = ann x :: S xs := rfl
@[simp] theorem S_nil : S [] = [] := rfl
@[simp] theorem S_append (a b : List W) : S (a++b) = S a ++ S b := by simp [S]
@[simp] theorem S_reverse (a : List W) : S a.reverse = (S a).reverse := by simp [S]

@[simp] theorem rec_or (a b : Bool) : Bool.rec a true b = (b || a) := by cases b <;> rfl
@[simp] theorem rec_guard (a b : Bool) : Bool.rec false b a = (a && b) := by cases a <;> rfl
@[simp] theorem rec_skip (a b : Bool) : Bool.rec a false b = (!b && a) := by cases b <;> rfl

theorem covered_cons (u : Nat) (x : W) (xs : List W) :
    covered u (S (x::xs)) = tag u (ann x) ||| covered u (S xs) := rfl

theorem covered_append (u : Nat) (a b : List W) :
    covered u (S (a++b)) = covered u (S a) ||| covered u (S b) := by
  induction a with
  | nil => simp [covered]
  | cons x xs ih => rw [List.cons_append,covered_cons,ih,covered_cons,Nat.or_assoc]

theorem covered_reverse (u : Nat) (xs : List W) :
    covered u (S xs.reverse) = covered u (S xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons,covered_append,ih,covered_cons,covered_cons]
    change covered u (S xs) ||| (tag u (ann x) ||| 0) = _
    rw [Nat.or_zero,Nat.or_comm]

theorem test_allowed {width u : Nat} {xs : List W} (h : allowed width u xs = true) :
    xs.length ≤ width ∧ covered u (S xs) = lineMask := by
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  exact ⟨h.1,test_cover h.2⟩

theorem consume_ok {u : Nat} {xs : List W} {next : State → Bool}
    (h : covered u (S xs) = lineMask) (pass : next (S xs) = true) :
    consume (covered u (S xs)) next (S xs) = true := by
  unfold consume
  rw [h]
  exact pass

def leftovers (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)

theorem covered_leftovers (u : Nat) (pre mid post : List W) :
    covered u (S (leftovers pre mid post)) =
      (covered u (S pre) ||| covered u (S mid)) ||| covered u (S post) := by
  simp only [leftovers,covered_append,covered_reverse,Nat.or_assoc]

set_option maxHeartbeats 500000 in
theorem buildBinary_hit (B u : Nat) (next : State → Bool) (a b z : W)
    (pre mid post kept : List W)
    (keep : kept ∈ keepChoices a b (leftovers pre mid post))
    (fresh : z ∉ a::b::leftovers pre mid post)
    (cap : allowed B u (z::kept) = true)
    (pass : next (S (z::kept)) = true) :
    buildBinary (B+1-(leftovers pre mid post).length-2) u next (ann a) (ann b)
      (covered u (S (leftovers pre mid post))) (S pre) (S mid) (S post) z.toNat = true := by
  let r := leftovers pre mid post
  have ha : Nat.beq z.toNat a.toNat = false := by
    change (z.toNat == a.toNat) = false
    have h : z ≠ a := fun e => fresh (by simp [e])
    simp [BitVec.toNat_inj,h]
  have hb : Nat.beq z.toNat b.toNat = false := by
    change (z.toNat == b.toNat) = false
    have h : z ≠ b := fun e => fresh (by simp [e])
    simp [BitVec.toNat_inj,h]
  have hpre : pre.contains z = false := by
    simp only [List.contains_eq_mem,decide_eq_false_iff_not]
    exact fun h => fresh (by simp [leftovers,h])
  have hmid : mid.contains z = false := by
    simp only [List.contains_eq_mem,decide_eq_false_iff_not]
    exact fun h => fresh (by simp [leftovers,h])
  have hpost : post.contains z = false := by
    simp only [List.contains_eq_mem,decide_eq_false_iff_not]
    exact fun h => fresh (by simp [leftovers,h])
  change kept ∈ keepChoices a b r at keep
  obtain ⟨width,cover⟩ := test_allowed cap
  have hr : (S pre).reverse ++ ((S mid).reverse ++ S post) = S r := by
    simp [r,leftovers]
  have ch := fun xs : List W => covered_cons u z xs
  simp only [buildBinary,annotate_eq,force_eq,revK_eq,orB_eq,ann,ha,hb,seen_eq,hpre,hmid,hpost,
    Bool.or_false,rec_skip,Bool.not_false,Bool.true_and,hr] 
  change (consume (Nat.lor (tag u (ann z)) (covered u (S r))) next (S (z::r)) ||
    Bool.rec false
      (consume (Nat.lor (Nat.lor (tag u (ann z)) (covered u (S r))) (tag u (ann a))) next (S (z::a::r)) ||
        (consume (Nat.lor (Nat.lor (tag u (ann z)) (covered u (S r))) (tag u (ann b))) next (S (z::b::r)) ||
          Bool.rec false (next (S (z::a::b::r))) (Nat.ble 2 (B+1-r.length-2))))
      (Nat.ble 1 (B+1-r.length-2))) = true
  simp only [keepChoices,List.mem_cons,List.not_mem_nil,or_false] at keep
  simp only [Bool.or_eq_true,rec_guard,Bool.and_eq_true,Nat.ble_eq]
  rcases keep with rfl | rfl | rfl | rfl
  · exact .inl (consume_ok cover pass)
  · refine .inr ⟨?_,.inl ?_⟩
    · simp only [List.length_cons] at width; omega
    · have eq : Nat.lor (Nat.lor (tag u (ann z)) (covered u (S r))) (tag u (ann a)) = covered u (S (z::a::r)) := by
        rw [ch,covered_cons]
        exact (Nat.or_assoc _ _ _).trans (congrArg (tag u (ann z) ||| ·) (Nat.or_comm _ _))
      rw [eq]
      exact consume_ok cover pass
  · refine .inr ⟨?_,.inr (.inl ?_)⟩
    · simp only [List.length_cons] at width; omega
    · have eq : Nat.lor (Nat.lor (tag u (ann z)) (covered u (S r))) (tag u (ann b)) = covered u (S (z::b::r)) := by
        rw [ch,covered_cons]
        exact (Nat.or_assoc _ _ _).trans (congrArg (tag u (ann z) ||| ·) (Nat.or_comm _ _))
      rw [eq]
      exact consume_ok cover pass
  · right
    simp only [List.length_cons] at width
    exact ⟨by omega,.inr (.inr ⟨by omega,pass⟩)⟩

end Physical73538

namespace Physical73538
open Prototype73538

@[simp] theorem ann_val (a : W) : (ann a).1 = a.toNat := rfl

set_option maxHeartbeats 700000 in
theorem inner_hit {b : W} {ws r : List W} (one : (b,r) ∈ singles ws)
    (B u : Nat) (next : State → Bool) (a z : W) (pre mid kept : List W)
    (operation : z ∈ ops a b)
    (keep : kept ∈ keepChoices a b (leftovers pre mid r))
    (fresh : z ∉ a::b::leftovers pre mid r)
    (cap : allowed B u (z::kept) = true) (pass : next (S (z::kept)) = true) :
    inner (B+1-(leftovers pre mid r).length-2) u next (ann a)
      (S pre) (covered u (S pre)) (S ws) (S mid) (covered u (S mid)) = true := by
  induction ws generalizing r mid with
  | nil => simp [singles] at one
  | cons x xs ih =>
    simp only [singles,List.mem_cons,List.mem_map] at one
    rw [S_cons]
    change Bool.rec _ true _ = true
    rw [rec_or,orB_eq,Bool.or_eq_true,Bool.or_eq_true]
    rcases one with h | ⟨⟨y,ys⟩,h,eq⟩
    · cases h
      have hit := buildBinary_hit B u next a b z pre mid xs kept keep fresh cap pass
      rw [covered_leftovers] at hit
      simp only [ops,List.mem_cons,List.not_mem_nil,or_false] at operation
      rcases operation with rfl | rfl
      · left; left
        change buildBinary _ u next (ann a) (ann b) (_ ||| _ ||| _) (S pre) (S mid) (S xs)
          (a.toNat &&& b.toNat) = true
        simpa only [BitVec.toNat_and] using hit
      · left; right
        change buildBinary _ u next (ann a) (ann b) (_ ||| _ ||| _) (S pre) (S mid) (S xs)
          (a.toNat ||| b.toNat) = true
        simpa only [BitVec.toNat_or] using hit
    · simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      have same : leftovers pre (x::mid) ys = leftovers pre mid (x::ys) := by
        simp [leftovers,List.reverse_cons,List.append_assoc]
      right
      have cm : Nat.lor (covered u (S mid)) (tag u (ann x)) = covered u (S (x::mid)) := by
        rw [covered_cons]
        exact Nat.or_comm _ _
      change inner _ u next (ann a) (S pre) (covered u (S pre)) (S xs) (S (x::mid)) _ = true
      rw [cm]
      simpa only [same] using ih h (x::mid) (same.symm ▸ keep) (same.symm ▸ fresh)

set_option maxHeartbeats 700000 in
theorem outer_hit {a b : W} {ws r : List W} (two : (a,b,r) ∈ pairs ws)
    (B u : Nat) (next : State → Bool) (z : W) (pre kept : List W)
    (operation : z ∈ ops a b)
    (keep : kept ∈ keepChoices a b (pre.reverse ++ r))
    (fresh : z ∉ a::b::(pre.reverse ++ r))
    (cap : allowed B u (z::kept) = true) (pass : next (S (z::kept)) = true) :
    outer (B+1-(pre.reverse ++ r).length-2) u next
      (S ws) (S pre) (covered u (S pre)) = true := by
  induction ws generalizing r pre with
  | nil => simp [pairs] at two
  | cons x xs ih =>
    simp only [pairs,List.mem_append,List.mem_map] at two
    rw [S_cons]
    change Bool.rec _ true _ = true
    rw [rec_or,Bool.or_eq_true]
    rcases two with ⟨⟨y,ys⟩,h,eq⟩ | ⟨⟨v,y,ys⟩,h,eq⟩
    · simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl,rfl⟩ := eq
      left
      simpa only [leftovers,List.reverse_nil,List.nil_append,S_nil,covered,List.foldr_nil] using
        inner_hit h B u next x z pre [] kept operation keep fresh cap pass
    · simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl,rfl⟩ := eq
      have same : (x::pre).reverse ++ ys = pre.reverse ++ (x::ys) := by
        simp [List.reverse_cons,List.append_assoc]
      right
      have cm : Nat.lor (covered u (S pre)) (tag u (ann x)) = covered u (S (x::pre)) := by
        rw [covered_cons]
        exact Nat.or_comm _ _
      change outer _ u next (S xs) (S (x::pre)) _ = true
      rw [cm]
      simpa only [same] using ih h (x::pre) (same.symm ▸ keep) (same.symm ▸ fresh)

set_option maxHeartbeats 650000 in
theorem negs_hit {a : W} {ws r : List W} (one : (a,r) ∈ singles ws)
    (B u : Nat) (next : State → Bool) (pre kept : List W)
    (keep : kept ∈ [pre.reverse ++ r,a::(pre.reverse ++ r)])
    (fresh : (~~~a) ∉ a::(pre.reverse ++ r))
    (cap : allowed (B+1) u ((~~~a)::kept) = true) (pass : next (S ((~~~a)::kept)) = true) :
    negs (B+1-(pre.reverse ++ r).length-1) u next (S ws) (S pre) = true := by
  induction ws generalizing r pre with
  | nil => simp [singles] at one
  | cons x xs ih =>
    simp only [singles,List.mem_cons,List.mem_map] at one
    rw [S_cons]
    change Bool.rec _ true _ = true
    rw [rec_or,Bool.or_eq_true]
    rcases one with h | ⟨⟨y,ys⟩,h,eq⟩
    · cases h
      left
      let z := ~~~a
      let rest := pre.reverse ++ xs
      have new : wordMask-a.toNat = z.toNat := complement a
      have hpre : pre.contains z = false := by
        simp only [List.contains_eq_mem,decide_eq_false_iff_not]
        exact fun h => fresh (by simp [h,z])
      have hxs : xs.contains z = false := by
        simp only [List.contains_eq_mem,decide_eq_false_iff_not]
        exact fun h => fresh (by simp [h,z])
      have hr : (S pre).reverse ++ S xs = S rest := by simp [rest]
      obtain ⟨width,cover⟩ := test_allowed cap
      simp only [ann_val,new,annotate_eq,revK_eq,orB_eq,seen_eq,hpre,hxs,Bool.or_false,
        rec_skip,Bool.not_false,Bool.true_and,hr]
      change (consume (Nat.lor (tag u (ann z)) (covered u (S rest))) next (S (z::rest)) ||
        Bool.rec false
          (consume (Nat.lor (Nat.lor (tag u (ann z)) (covered u (S rest))) (tag u (ann a)))
            next (S (z::a::rest))) (Nat.ble 1 (B+1-rest.length-1))) = true
      simp only [List.mem_cons,List.not_mem_nil,or_false] at keep
      simp only [Bool.or_eq_true,rec_guard,Bool.and_eq_true,Nat.ble_eq]
      change kept = rest ∨ kept = a::rest at keep
      rcases keep with rfl | rfl
      · exact .inl (consume_ok cover pass)
      · refine .inr ⟨by simp only [List.length_cons] at width; omega,?_⟩
        have eq : Nat.lor (Nat.lor (tag u (ann z)) (covered u (S rest))) (tag u (ann a)) =
            covered u (S (z::a::rest)) := by
          rw [covered_cons,covered_cons]
          exact (Nat.or_assoc _ _ _).trans (congrArg (tag u (ann z) ||| ·) (Nat.or_comm _ _))
        rw [eq]
        exact consume_ok cover pass
    · simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      have same : (x::pre).reverse ++ ys = pre.reverse ++ (x::ys) := by
        simp [List.reverse_cons,List.append_assoc]
      right
      change negs _ u next (S xs) (S (x::pre)) = true
      simpa only [same] using ih h (x::pre) (same.symm ▸ keep) (same.symm ▸ fresh)

end Physical73538

namespace Physical73538
open Prototype73538

theorem found_goal {ws : List W} (h : goal ∈ ws) : seen outputMask (S ws) = true := by
  change seen goal.toNat (S ws) = true
  rw [seen_eq,List.contains_iff_mem]
  exact h

set_option maxHeartbeats 2200000 in
theorem opt_complete {b u : Nat} {s : Finset W} (w : Live b u s)
    (fuel B U : Nat) (ws : List W) (room : b+u ≤ fuel)
    (bin : b ≤ B) (un : u ≤ U) (supply : ws.toFinset=s) (nd : ws.Nodup) :
    scan fuel B U (S ws) = true := by
  induction w generalizing fuel B U ws with
  | done =>
    have h : goal ∈ ws := List.mem_toFinset.mp (by rw [supply]; simp)
    cases fuel <;> simp [scan,found_goal h]
  | @binary b u s a c z rest ne op fresh defS tail ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have eqSet : ws.toFinset=insert a (insert c rest) := supply.trans defS
      have ha : a ∈ ws := List.mem_toFinset.mp (by rw [eqSet]; simp)
      have hc : c ∈ ws := List.mem_toFinset.mp (by rw [eqSet]; simp)
      obtain ⟨r,choice,permuted⟩ := pick_two ha hc ne
      have step {a c : W} (perm : ws.Perm (a::c::r))
          (setEq : ws.toFinset=insert a (insert c rest)) (operation : z ∈ ops a c)
          (existsPair : (a,c,r) ∈ pairs ws) : scan (fuel+1) B U (S ws) = true := by
        obtain ⟨kept,inKeep,noDup,keepSet⟩ := recover_kept perm nd setEq
        have missing : z ∉ kept := by
          intro inK
          apply fresh
          rw [←supply,setEq]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (keepSet ▸ List.mem_toFinset.mpr inK))
        have unique : (z::kept).Nodup := List.nodup_cons.mpr ⟨missing,noDup⟩
        have state : Live b u (z::kept).toFinset := by simpa [keepSet] using tail
        have unavailable : z ∉ a::c::r := fun h => fresh (supply ▸ List.mem_toFinset.mpr (perm.mem_iff.mpr h))
        have allow : allowed B U (z::kept) = true := admitted state unique (by omega) un
        have pass := ih fuel (B-1) U (z::kept) (by omega) (by omega) un (by simp [keepSet]) unique
        have hit := outer_hit existsPair B U (scan fuel (B-1) U) z [] kept operation inKeep unavailable allow pass
        have width : ws.length = r.length+2 := by simpa only [List.length_cons,Nat.add_assoc] using perm.length_eq
        have space : B+1-ws.length = B+1-r.length-2 := by omega
        simp only [scan,orB_eq,rec_guard,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,length_S,space]
        exact .inr (.inl ⟨by omega,by simpa only [List.reverse_nil,List.nil_append,S_nil,covered,List.foldr_nil] using hit⟩)
      rcases choice with normal | switched
      · exact step permuted eqSet op normal
      · exact step (permuted.trans (.swap _ _ _)) (by rwa [Finset.insert_comm]) (ops_swap a c ▸ op) switched
  | @unary b u s a rest fresh defS tail ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have eqSet : ws.toFinset=insert a rest := supply.trans defS
      have ha : a ∈ ws := List.mem_toFinset.mp (by rw [eqSet]; simp)
      obtain ⟨r,one,perm⟩ := pick_one ha
      obtain ⟨kept,inKeep,noDup,keepSet⟩ := kept_one perm nd eqSet
      let z := ~~~a
      have missing : z ∉ kept := by
        intro inK
        apply fresh
        rw [←supply,eqSet]
        exact Finset.mem_insert_of_mem (keepSet ▸ List.mem_toFinset.mpr inK)
      have unique : (z::kept).Nodup := List.nodup_cons.mpr ⟨missing,noDup⟩
      have state : Live b u (z::kept).toFinset := by simpa [z,keepSet] using tail
      have unavailable : z ∉ a::r := fun h => fresh (supply ▸ List.mem_toFinset.mpr (perm.mem_iff.mpr h))
      have allow : allowed (B+1) (U-1) (z::kept) = true := admitted state unique (by omega) (by omega)
      have pass := ih fuel B (U-1) (z::kept) (by omega) bin (by omega) (by simp [keepSet,z]) unique
      have hit := negs_hit one B (U-1) (scan fuel B (U-1)) [] kept inKeep unavailable allow pass
      have width : ws.length = r.length+1 := by simpa only [List.length_cons] using perm.length_eq
      have space : B+1-ws.length = B+1-r.length-1 := by omega
      simp only [scan,orB_eq,rec_guard,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,length_S,space]
      exact .inr (.inr ⟨by omega,by simpa only [List.reverse_nil,List.nil_append,S_nil] using hit⟩)

noncomputable def optSearch (B U : Nat) (raw : List W) : Bool :=
  (roots B U raw).any (fun ws => start (ws.map BitVec.toNat) [] (scan (B+U) B U))

theorem opt_search_complete {b u B U : Nat} (raw : List W) (nd : raw.Nodup)
    (hb : b ≤ B) (hu : u ≤ U) (h : Build b u raw.toFinset) :
    optSearch B U raw = true := by
  classical
  obtain ⟨p,hp,q,hq,s,sub,plan⟩ := compress h
  let ws := raw.filter (· ∈ s)
  have actual : ws.toFinset = s := by
    ext w
    simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (sub hw)
  have distinct := nd.filter (· ∈ s)
  have active : ws ∈ roots B U raw := List.mem_filter.mpr
    ⟨List.mem_sublists.mpr (List.filter_sublist ..),admitted (actual.symm ▸ plan) distinct (by omega) (by omega)⟩
  apply List.any_eq_true.mpr
  refine ⟨ws,active,?_⟩
  rw [start_eq,List.append_nil]
  exact opt_complete plan _ _ _ _ (by omega) (by omega) (by omega) (by simpa using actual) (List.nodup_reverse.mpr distinct)

theorem conditional_opt
    (negative : ∀ u : Fin 10, optSearch (9-u.val) u.val raw = false) :
    ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 9 ∧ PEqualNP.Represents.Represents target C := by
  rintro ⟨C,model,_,cap,hrep⟩
  let cnt := unaryCost C.gates
  have len : C.gates.length ≤ 9 := cap
  have count := size_sum C.gates
  have hu : cnt < 10 := by dsimp [cnt]; omega
  have bound : binaryCost C.gates ≤ 9-cnt := by dsimp [cnt]; omega
  have yes := opt_search_complete raw raw_unique bound (le_refl cnt) (bridge C model hrep)
  exact Bool.noConfusion ((negative ⟨cnt,hu⟩).symm.trans yes)

end Physical73538

namespace Physical73538
open Prototype73538

noncomputable def scanWith (fuel B U : Nat) (book : List State) (xs : State) : Bool :=
  if xs ∈ book then false else scan fuel B U xs

theorem scanWith_eq (fuel B U : Nat) (book : List State)
    (good : ∀ xs ∈ book, scan fuel B U xs = false) :
    scanWith fuel B U book = scan fuel B U := by
  funext xs
  by_cases h : xs ∈ book
  · simpa [scanWith,h] using (good xs h).symm
  · simp [scanWith,h]

noncomputable def replayWith (fuel B U : Nat) (binaries unaries : List State) (xs : State) : Bool :=
  let space := B+1-xs.length
  orB (seen outputMask xs)
    (orB (Bool.rec false (outer space U (scanWith fuel (B-1) U binaries) xs [] 0) (Nat.ble 1 B))
      (Bool.rec false (negs space (U-1) (scanWith fuel B (U-1) unaries) xs []) (Nat.ble 1 U)))

theorem replayWith_eq (fuel B U : Nat) (binaries unaries : List State)
    (bg : ∀ xs ∈ binaries, scan fuel (B-1) U xs = false)
    (ug : ∀ xs ∈ unaries, scan fuel B (U-1) xs = false)
    (xs : State) : replayWith fuel B U binaries unaries xs = scan (fuel+1) B U xs := by
  unfold replayWith
  rw [scanWith_eq _ _ _ _ bg,scanWith_eq _ _ _ _ ug]
  rfl

theorem rejected_nil (fuel B U : Nat) : ∀ xs ∈ ([] : List State), scan fuel B U xs = false := by simp

theorem rejected_cons (fuel B U : Nat) (ws : State) (book : List State)
    (bad : scan fuel B U ws = false)
    (good : ∀ xs ∈ book, scan fuel B U xs = false) :
    ∀ xs ∈ ws::book, scan fuel B U xs = false := by
  intro xs hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact bad
  · exact good xs hx

theorem closed_input (xs : List W) (next : State → Bool) :
    start (xs.map BitVec.toNat) [] next = next (S xs.reverse) := by
  rw [start_eq,List.append_nil]

end Physical73538

namespace Physical73538
open Prototype73538

noncomputable section

def wireTag (u v : Nat) : Nat := Bool.rec (mask1 v) (mask0 v) (Nat.beq 0 u)

def buildBinaryFast (space u : Nat) (next : State → Bool) (a b : Nat × Nat × Nat)
    (base : Nat) (pre mid post : State) (z : Nat) : Bool :=
  force z (fun v =>
    force (Nat.lor (wireTag u v) base) (fun k =>
      let allowedNext (keep : State → State) : Bool :=
        Bool.rec
          (annotate v (fun new =>
            revK mid post (fun r => revK pre r (fun rest => next (new :: keep rest)))))
          false
          (orB (Nat.beq v a.1) (orB (Nat.beq v b.1)
            (orB (seen v pre) (orB (seen v mid) (seen v post)))))
      orB (Bool.rec false (allowedNext id) (Nat.beq k lineMask))
        (Bool.rec false
          (orB (Bool.rec false (allowedNext (a::·)) (Nat.beq (Nat.lor k (tag u a)) lineMask))
            (orB (Bool.rec false (allowedNext (b::·)) (Nat.beq (Nat.lor k (tag u b)) lineMask))
              (Bool.rec false (allowedNext (fun xs => a::b::xs)) (Nat.ble 2 space))))
          (Nat.ble 1 space))))

theorem annotateNat (v : Nat) (f : (Nat × Nat × Nat) → Bool) :
    annotate v f = f (v,mask0 v,mask1 v) := by simp [annotate]

theorem buildBinaryFast_eq (space u : Nat) (next : State → Bool) (a b : Nat × Nat × Nat)
    (base : Nat) (pre mid post : State) (z : Nat) :
    buildBinaryFast space u next a b base pre mid post z =
      buildBinary space u next a b base pre mid post z := by
  unfold buildBinaryFast buildBinary
  simp only [annotateNat,force_eq,revK_eq,consume]
  cases hseen : orB (Nat.beq z a.1) (orB (Nat.beq z b.1)
      (orB (seen z pre) (orB (seen z mid) (seen z post)))) <;>
    simp [wireTag,tag,orB_eq,rec_guard]

def innerFast (space u : Nat) (next : State → Bool) (a : Nat × Nat × Nat)
    (pre : State) (preMask : Nat) (rest mid : State) (midMask : Nat) : Bool :=
  (List.rec (motive := fun _ => State → Nat → Bool) (fun _ _ => false)
    (fun b post ih mid midMask =>
      let base := Nat.lor (Nat.lor preMask midMask) (covered u post)
      Bool.rec (ih (b::mid) (Nat.lor midMask (tag u b))) true
        (orB (buildBinaryFast space u next a b base pre mid post (Nat.land a.1 b.1))
          (buildBinaryFast space u next a b base pre mid post (Nat.lor a.1 b.1))))
    rest) mid midMask

theorem innerFast_eq (space u : Nat) (next : State → Bool) (a : Nat × Nat × Nat)
    (pre : State) (preMask : Nat) (rest mid : State) (midMask : Nat) :
    innerFast space u next a pre preMask rest mid midMask =
      inner space u next a pre preMask rest mid midMask := by
  induction rest generalizing mid midMask with
  | nil => rfl
  | cons b post ih =>
    simp only [innerFast,inner,buildBinaryFast_eq]


def outerFast (space u : Nat) (next : State → Bool) (ws pre : State) (preMask : Nat) : Bool :=
  (List.rec (motive := fun _ => State → Nat → Bool) (fun _ _ => false)
    (fun a rest ih pre preMask =>
      Bool.rec (ih (a::pre) (Nat.lor preMask (tag u a))) true
        (innerFast space u next a pre preMask rest [] 0)) ws) pre preMask

theorem outerFast_eq (space u : Nat) (next : State → Bool) (ws pre : State) (preMask : Nat) :
    outerFast space u next ws pre preMask = outer space u next ws pre preMask := by
  induction ws generalizing pre preMask with
  | nil => rfl
  | cons a rest ih =>
    simp only [outerFast,outer,innerFast_eq]


def scanFast (fuel : Nat) : Nat → Nat → State → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → State → Bool)
    (fun _ _ xs => seen outputMask xs)
    (fun _ next b u xs =>
      let space := b+1-xs.length
      orB (seen outputMask xs)
        (orB (Bool.rec false (outerFast space u (next (b-1) u) xs [] 0) (Nat.ble 1 b))
          (Bool.rec false (negs space (u-1) (next b (u-1)) xs []) (Nat.ble 1 u))))
    fuel

theorem scanFast_eq (fuel : Nat) : scanFast fuel = scan fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext b u xs
    change orB (seen outputMask xs)
        (orB (Bool.rec false (outerFast (b+1-xs.length) u (scanFast fuel (b-1) u) xs [] 0) (Nat.ble 1 b))
          (Bool.rec false (negs (b+1-xs.length) (u-1) (scanFast fuel b (u-1)) xs []) (Nat.ble 1 u))) = _
    rw [ih,outerFast_eq]
    rfl

def scanFastWith (fuel B U : Nat) (book : List State) (xs : State) : Bool :=
  if xs ∈ book then false else scanFast fuel B U xs

theorem scanFastWith_eq (fuel B U : Nat) (book : List State) :
    scanFastWith fuel B U book = scanWith fuel B U book := by
  funext xs
  simp [scanFastWith,scanWith,scanFast_eq]

def replayFastWith (fuel B U : Nat) (binaries unaries : List State) (xs : State) : Bool :=
  let space := B+1-xs.length
  orB (seen outputMask xs)
    (orB (Bool.rec false (outerFast space U (scanFastWith fuel (B-1) U binaries) xs [] 0) (Nat.ble 1 B))
      (Bool.rec false (negs space (U-1) (scanFastWith fuel B (U-1) unaries) xs []) (Nat.ble 1 U)))

theorem replayFastWith_eq (fuel B U : Nat) (binaries unaries : List State)
    (bg : ∀ xs ∈ binaries, scan fuel (B-1) U xs = false)
    (ug : ∀ xs ∈ unaries, scan fuel B (U-1) xs = false)
    (xs : State) : replayFastWith fuel B U binaries unaries xs = scan (fuel+1) B U xs := by
  simpa only [replayFastWith,replayWith,outerFast_eq,scanFastWith_eq] using
    replayWith_eq fuel B U binaries unaries bg ug xs


end
end Physical73538

namespace Physical73538
open Prototype73538

noncomputable def st_cert_0 : State := S [packed67,packed30,packed43,packed34,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_0 : scanFast 7 7 0 st_cert_0 = false := by decide +kernel
theorem cert_0 : scan 7 7 0 st_cert_0 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_0


noncomputable def st_cert_1 : State := S [packed47,packed30,packed11,packed34,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_1 : scanFast 7 7 0 st_cert_1 = false := by decide +kernel
theorem cert_1 : scan 7 7 0 st_cert_1 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_1


noncomputable def st_cert_2 : State := S [packed37,packed30,packed43,packed11,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_2 : scanFast 7 7 0 st_cert_2 = false := by decide +kernel
theorem cert_2 : scan 7 7 0 st_cert_2 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_2


noncomputable def st_cert_3 : State := S [packed36,packed30,packed43,packed11,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_3 : scanFast 7 7 0 st_cert_3 = false := by decide +kernel
theorem cert_3 : scan 7 7 0 st_cert_3 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_3


noncomputable def st_cert_4 : State := S [packed59,packed30,packed43,packed11,packed34,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_4 : scanFast 7 7 0 st_cert_4 = false := by decide +kernel
theorem cert_4 : scan 7 7 0 st_cert_4 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_4


noncomputable def st_cert_5 : State := S [packed31,packed30,packed43,packed11,packed34,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_5 : scanFast 7 7 0 st_cert_5 = false := by decide +kernel
theorem cert_5 : scan 7 7 0 st_cert_5 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_5


noncomputable def st_cert_6 : State := S [packed51,packed30,packed11,packed34,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_6 : scanFast 7 7 0 st_cert_6 = false := by decide +kernel
theorem cert_6 : scan 7 7 0 st_cert_6 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_6


noncomputable def st_cert_7 : State := S [packed32,packed30,packed43,packed34,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_7 : scanFast 7 7 0 st_cert_7 = false := by decide +kernel
theorem cert_7 : scan 7 7 0 st_cert_7 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_7


noncomputable def st_cert_8 : State := S [packed46,packed30,packed11,packed34,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_8 : scanFast 7 7 0 st_cert_8 = false := by decide +kernel
theorem cert_8 : scan 7 7 0 st_cert_8 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_8


noncomputable def st_cert_9 : State := S [packed16,packed30,packed43,packed34,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_9 : scanFast 7 7 0 st_cert_9 = false := by decide +kernel
theorem cert_9 : scan 7 7 0 st_cert_9 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_9


noncomputable def st_cert_10 : State := S [packed30,packed43,packed11,packed34,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_10 : replayFastWith 7 8 0 [st_cert_0,st_cert_1,st_cert_2,st_cert_3,st_cert_4,st_cert_5,st_cert_6,st_cert_7,st_cert_8,st_cert_9] [] st_cert_10 = false := by decide +kernel
theorem cert_10 : scan 8 8 0 st_cert_10 = false :=
  (replayFastWith_eq 7 8 0 _ _
    (rejected_cons 7 7 0 st_cert_0 _ cert_0 (rejected_cons 7 7 0 st_cert_1 _ cert_1 (rejected_cons 7 7 0 st_cert_2 _ cert_2 (rejected_cons 7 7 0 st_cert_3 _ cert_3 (rejected_cons 7 7 0 st_cert_4 _ cert_4 (rejected_cons 7 7 0 st_cert_5 _ cert_5 (rejected_cons 7 7 0 st_cert_6 _ cert_6 (rejected_cons 7 7 0 st_cert_7 _ cert_7 (rejected_cons 7 7 0 st_cert_8 _ cert_8 (rejected_cons 7 7 0 st_cert_9 _ cert_9 (rejected_nil 7 7 0)))))))))))
    (rejected_nil 7 8 0) st_cert_10).symm.trans piece_cert_10


noncomputable def st_cert_11 : State := S [packed30,packed67,packed43,packed34,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_11 : scanFast 7 7 0 st_cert_11 = false := by decide +kernel
theorem cert_11 : scan 7 7 0 st_cert_11 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_11


noncomputable def st_cert_12 : State := S [packed47,packed67,packed34,packed24,packed18,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_12 : scanFast 7 7 0 st_cert_12 = false := by decide +kernel
theorem cert_12 : scan 7 7 0 st_cert_12 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_12


noncomputable def st_cert_13 : State := S [packed36,packed67,packed43,packed24,packed18,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_13 : scanFast 7 7 0 st_cert_13 = false := by decide +kernel
theorem cert_13 : scan 7 7 0 st_cert_13 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_13


noncomputable def st_cert_14 : State := S [packed37,packed67,packed43,packed24,packed18,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_14 : scanFast 7 7 0 st_cert_14 = false := by decide +kernel
theorem cert_14 : scan 7 7 0 st_cert_14 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_14


noncomputable def st_cert_15 : State := S [packed46,packed67,packed34,packed24,packed18,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_15 : scanFast 7 7 0 st_cert_15 = false := by decide +kernel
theorem cert_15 : scan 7 7 0 st_cert_15 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_15


noncomputable def st_cert_16 : State := S [packed1,packed43,packed67,packed34,packed24,packed18,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_16 : scanFast 7 7 0 st_cert_16 = false := by decide +kernel
theorem cert_16 : scan 7 7 0 st_cert_16 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_16


noncomputable def st_cert_17 : State := S [packed67,packed43,packed34,packed24,packed18,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_17 : replayFastWith 7 8 0 [st_cert_11,st_cert_12,st_cert_13,st_cert_14,st_cert_15,st_cert_16] [] st_cert_17 = false := by decide +kernel
theorem cert_17 : scan 8 8 0 st_cert_17 = false :=
  (replayFastWith_eq 7 8 0 _ _
    (rejected_cons 7 7 0 st_cert_11 _ cert_11 (rejected_cons 7 7 0 st_cert_12 _ cert_12 (rejected_cons 7 7 0 st_cert_13 _ cert_13 (rejected_cons 7 7 0 st_cert_14 _ cert_14 (rejected_cons 7 7 0 st_cert_15 _ cert_15 (rejected_cons 7 7 0 st_cert_16 _ cert_16 (rejected_nil 7 7 0)))))))
    (rejected_nil 7 8 0) st_cert_17).symm.trans piece_cert_17


noncomputable def st_cert_18 : State := S [packed30,packed47,packed11,packed34,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_18 : scanFast 7 7 0 st_cert_18 = false := by decide +kernel
theorem cert_18 : scan 7 7 0 st_cert_18 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_18


noncomputable def st_cert_19 : State := S [packed67,packed47,packed34,packed24,packed18,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_19 : scanFast 7 7 0 st_cert_19 = false := by decide +kernel
theorem cert_19 : scan 7 7 0 st_cert_19 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_19


noncomputable def st_cert_20 : State := S [packed37,packed47,packed11,packed24,packed18,packed54,packed2]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_20 : scanFast 7 7 0 st_cert_20 = false := by decide +kernel
theorem cert_20 : scan 7 7 0 st_cert_20 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_20


noncomputable def st_cert_21 : State := S [packed36,packed47,packed11,packed24,packed18,packed54,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_21 : scanFast 7 7 0 st_cert_21 = false := by decide +kernel
theorem cert_21 : scan 7 7 0 st_cert_21 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_21


noncomputable def st_cert_22 : State := S [packed16,packed47,packed34,packed24,packed18,packed54,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_22 : scanFast 7 7 0 st_cert_22 = false := by decide +kernel
theorem cert_22 : scan 7 7 0 st_cert_22 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_22


noncomputable def st_cert_23 : State := S [packed4,packed11,packed47,packed34,packed24,packed18,packed54,packed2]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_23 : scanFast 7 7 0 st_cert_23 = false := by decide +kernel
theorem cert_23 : scan 7 7 0 st_cert_23 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_23


noncomputable def st_cert_24 : State := S [packed47,packed11,packed34,packed24,packed18,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_24 : replayFastWith 7 8 0 [st_cert_18,st_cert_19,st_cert_20,st_cert_21,st_cert_22,st_cert_23] [] st_cert_24 = false := by decide +kernel
theorem cert_24 : scan 8 8 0 st_cert_24 = false :=
  (replayFastWith_eq 7 8 0 _ _
    (rejected_cons 7 7 0 st_cert_18 _ cert_18 (rejected_cons 7 7 0 st_cert_19 _ cert_19 (rejected_cons 7 7 0 st_cert_20 _ cert_20 (rejected_cons 7 7 0 st_cert_21 _ cert_21 (rejected_cons 7 7 0 st_cert_22 _ cert_22 (rejected_cons 7 7 0 st_cert_23 _ cert_23 (rejected_nil 7 7 0)))))))
    (rejected_nil 7 8 0) st_cert_24).symm.trans piece_cert_24


noncomputable def st_cert_25 : State := S [packed30,packed37,packed43,packed11,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_25 : scanFast 7 7 0 st_cert_25 = false := by decide +kernel
theorem cert_25 : scan 7 7 0 st_cert_25 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_25


noncomputable def st_cert_26 : State := S [packed47,packed37,packed11,packed24,packed18,packed54,packed2]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_26 : scanFast 7 7 0 st_cert_26 = false := by decide +kernel
theorem cert_26 : scan 7 7 0 st_cert_26 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_26


noncomputable def st_cert_27 : State := S [packed67,packed37,packed43,packed24,packed18,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_27 : scanFast 7 7 0 st_cert_27 = false := by decide +kernel
theorem cert_27 : scan 7 7 0 st_cert_27 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_27


noncomputable def st_cert_28 : State := S [packed37,packed43,packed11,packed24,packed18,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_28 : replayFastWith 7 8 0 [st_cert_25,st_cert_26,st_cert_27] [] st_cert_28 = false := by decide +kernel
theorem cert_28 : scan 8 8 0 st_cert_28 = false :=
  (replayFastWith_eq 7 8 0 _ _
    (rejected_cons 7 7 0 st_cert_25 _ cert_25 (rejected_cons 7 7 0 st_cert_26 _ cert_26 (rejected_cons 7 7 0 st_cert_27 _ cert_27 (rejected_nil 7 7 0))))
    (rejected_nil 7 8 0) st_cert_28).symm.trans piece_cert_28


noncomputable def st_cert_29 : State := S [packed30,packed36,packed43,packed11,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_29 : scanFast 7 7 0 st_cert_29 = false := by decide +kernel
theorem cert_29 : scan 7 7 0 st_cert_29 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_29


noncomputable def st_cert_30 : State := S [packed67,packed36,packed43,packed24,packed18,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_30 : scanFast 7 7 0 st_cert_30 = false := by decide +kernel
theorem cert_30 : scan 7 7 0 st_cert_30 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_30


noncomputable def st_cert_31 : State := S [packed47,packed36,packed11,packed24,packed18,packed54,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_31 : scanFast 7 7 0 st_cert_31 = false := by decide +kernel
theorem cert_31 : scan 7 7 0 st_cert_31 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_31


noncomputable def st_cert_32 : State := S [packed36,packed43,packed11,packed24,packed18,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_32 : replayFastWith 7 8 0 [st_cert_29,st_cert_30,st_cert_31] [] st_cert_32 = false := by decide +kernel
theorem cert_32 : scan 8 8 0 st_cert_32 = false :=
  (replayFastWith_eq 7 8 0 _ _
    (rejected_cons 7 7 0 st_cert_29 _ cert_29 (rejected_cons 7 7 0 st_cert_30 _ cert_30 (rejected_cons 7 7 0 st_cert_31 _ cert_31 (rejected_nil 7 7 0))))
    (rejected_nil 7 8 0) st_cert_32).symm.trans piece_cert_32


noncomputable def st_cert_33 : State := S [packed46,packed11,packed34,packed24,packed18,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_33 : scanFast 8 8 0 st_cert_33 = false := by decide +kernel
theorem cert_33 : scan 8 8 0 st_cert_33 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_33


noncomputable def st_cert_34 : State := S [packed16,packed43,packed34,packed24,packed18,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_34 : scanFast 8 8 0 st_cert_34 = false := by decide +kernel
theorem cert_34 : scan 8 8 0 st_cert_34 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_34


noncomputable def st_cert_35 : State := S [packed4,packed11,packed43,packed34,packed24,packed18,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_35 : scanFast 8 8 0 st_cert_35 = false := by decide +kernel
theorem cert_35 : scan 8 8 0 st_cert_35 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_35


noncomputable def st_cert_36 : State := S [packed1,packed43,packed11,packed34,packed24,packed18,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_36 : scanFast 8 8 0 st_cert_36 = false := by decide +kernel
theorem cert_36 : scan 8 8 0 st_cert_36 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_36


noncomputable def st_cert_37 : State := S [packed30,packed24,packed43,packed11,packed34,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_37 : scanFast 8 8 0 st_cert_37 = false := by decide +kernel
theorem cert_37 : scan 8 8 0 st_cert_37 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_37


noncomputable def st_cert_38 : State := S [packed30,packed18,packed43,packed11,packed34,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_38 : scanFast 8 8 0 st_cert_38 = false := by decide +kernel
theorem cert_38 : scan 8 8 0 st_cert_38 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_38


noncomputable def st_cert_39 : State := S [packed58,packed24,packed43,packed11,packed34,packed18,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_39 : scanFast 8 8 0 st_cert_39 = false := by decide +kernel
theorem cert_39 : scan 8 8 0 st_cert_39 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_39


noncomputable def st_cert_40 : State := S [packed57,packed18,packed43,packed11,packed34,packed24,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_40 : scanFast 8 8 0 st_cert_40 = false := by decide +kernel
theorem cert_40 : scan 8 8 0 st_cert_40 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_40


noncomputable def st_cert_41 : State := S [packed28,packed24,packed43,packed11,packed34,packed18,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_41 : scanFast 8 8 0 st_cert_41 = false := by decide +kernel
theorem cert_41 : scan 8 8 0 st_cert_41 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_41


noncomputable def st_cert_42 : State := S [packed22,packed18,packed43,packed11,packed34,packed24,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_42 : scanFast 8 8 0 st_cert_42 = false := by decide +kernel
theorem cert_42 : scan 8 8 0 st_cert_42 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_42


noncomputable def st_cert_43 : State := S [packed50,packed24,packed11,packed34,packed18,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_43 : scanFast 8 8 0 st_cert_43 = false := by decide +kernel
theorem cert_43 : scan 8 8 0 st_cert_43 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_43


noncomputable def st_cert_44 : State := S [packed49,packed18,packed11,packed34,packed24,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_44 : scanFast 8 8 0 st_cert_44 = false := by decide +kernel
theorem cert_44 : scan 8 8 0 st_cert_44 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_44


noncomputable def st_cert_45 : State := S [packed29,packed24,packed43,packed34,packed18,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_45 : scanFast 8 8 0 st_cert_45 = false := by decide +kernel
theorem cert_45 : scan 8 8 0 st_cert_45 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_45


noncomputable def st_cert_46 : State := S [packed23,packed18,packed43,packed34,packed24,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_46 : scanFast 8 8 0 st_cert_46 = false := by decide +kernel
theorem cert_46 : scan 8 8 0 st_cert_46 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_46


noncomputable def st_cert_47 : State := S [packed27,packed24,packed43,packed11,packed34,packed18,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_47 : scanFast 8 8 0 st_cert_47 = false := by decide +kernel
theorem cert_47 : scan 8 8 0 st_cert_47 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_47


noncomputable def st_cert_48 : State := S [packed26,packed24,packed43,packed11,packed34,packed18,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_48 : scanFast 8 8 0 st_cert_48 = false := by decide +kernel
theorem cert_48 : scan 8 8 0 st_cert_48 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_48


noncomputable def st_cert_49 : State := S [packed21,packed18,packed43,packed11,packed34,packed24,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_49 : scanFast 8 8 0 st_cert_49 = false := by decide +kernel
theorem cert_49 : scan 8 8 0 st_cert_49 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_49


noncomputable def st_cert_50 : State := S [packed20,packed18,packed43,packed11,packed34,packed24,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_50 : scanFast 8 8 0 st_cert_50 = false := by decide +kernel
theorem cert_50 : scan 8 8 0 st_cert_50 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_50


noncomputable def st_cert_51 : State := S [packed41,packed24,packed43,packed11,packed18,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_51 : scanFast 8 8 0 st_cert_51 = false := by decide +kernel
theorem cert_51 : scan 8 8 0 st_cert_51 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_51


noncomputable def st_cert_52 : State := S [packed40,packed18,packed43,packed11,packed24,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_52 : scanFast 8 8 0 st_cert_52 = false := by decide +kernel
theorem cert_52 : scan 8 8 0 st_cert_52 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_52


noncomputable def st_cert_53 : State := S [packed67,packed11,packed43,packed34,packed24,packed18,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_53 : scanFast 8 8 0 st_cert_53 = false := by decide +kernel
theorem cert_53 : scan 8 8 0 st_cert_53 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_53


noncomputable def st_cert_54 : State := S [packed47,packed43,packed11,packed34,packed24,packed18,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_54 : scanFast 8 8 0 st_cert_54 = false := by decide +kernel
theorem cert_54 : scan 8 8 0 st_cert_54 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_54


noncomputable def st_initial_0_1022 : State := S [packed43,packed11,packed34,packed24,packed18,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_0_1022 : replayFastWith 8 9 0 [st_cert_10,st_cert_17,st_cert_24,st_cert_28,st_cert_32,st_cert_33,st_cert_34,st_cert_35,st_cert_36,st_cert_37,st_cert_38,st_cert_39,st_cert_40,st_cert_41,st_cert_42,st_cert_43,st_cert_44,st_cert_45,st_cert_46,st_cert_47,st_cert_48,st_cert_49,st_cert_50,st_cert_51,st_cert_52,st_cert_53,st_cert_54] [] st_initial_0_1022 = false := by decide +kernel
theorem initial_0_1022 : scan 9 9 0 st_initial_0_1022 = false :=
  (replayFastWith_eq 8 9 0 _ _
    (rejected_cons 8 8 0 st_cert_10 _ cert_10 (rejected_cons 8 8 0 st_cert_17 _ cert_17 (rejected_cons 8 8 0 st_cert_24 _ cert_24 (rejected_cons 8 8 0 st_cert_28 _ cert_28 (rejected_cons 8 8 0 st_cert_32 _ cert_32 (rejected_cons 8 8 0 st_cert_33 _ cert_33 (rejected_cons 8 8 0 st_cert_34 _ cert_34 (rejected_cons 8 8 0 st_cert_35 _ cert_35 (rejected_cons 8 8 0 st_cert_36 _ cert_36 (rejected_cons 8 8 0 st_cert_37 _ cert_37 (rejected_cons 8 8 0 st_cert_38 _ cert_38 (rejected_cons 8 8 0 st_cert_39 _ cert_39 (rejected_cons 8 8 0 st_cert_40 _ cert_40 (rejected_cons 8 8 0 st_cert_41 _ cert_41 (rejected_cons 8 8 0 st_cert_42 _ cert_42 (rejected_cons 8 8 0 st_cert_43 _ cert_43 (rejected_cons 8 8 0 st_cert_44 _ cert_44 (rejected_cons 8 8 0 st_cert_45 _ cert_45 (rejected_cons 8 8 0 st_cert_46 _ cert_46 (rejected_cons 8 8 0 st_cert_47 _ cert_47 (rejected_cons 8 8 0 st_cert_48 _ cert_48 (rejected_cons 8 8 0 st_cert_49 _ cert_49 (rejected_cons 8 8 0 st_cert_50 _ cert_50 (rejected_cons 8 8 0 st_cert_51 _ cert_51 (rejected_cons 8 8 0 st_cert_52 _ cert_52 (rejected_cons 8 8 0 st_cert_53 _ cert_53 (rejected_cons 8 8 0 st_cert_54 _ cert_54 (rejected_nil 8 8 0))))))))))))))))))))))))))))
    (rejected_nil 8 9 0) st_initial_0_1022).symm.trans piece_initial_0_1022


noncomputable def st_initial_0_1023 : State := S [packed43,packed11,packed34,packed24,packed18,packed54,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_0_1023 : scanFast 9 9 0 st_initial_0_1023 = false := by decide +kernel
theorem initial_0_1023 : scan 9 9 0 st_initial_0_1023 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_0_1023


noncomputable def st_cert_57 : State := S [packed12,packed34,packed24,packed18,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_57 : scanFast 8 7 1 st_cert_57 = false := by decide +kernel
theorem cert_57 : scan 8 7 1 st_cert_57 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_57


noncomputable def st_cert_58 : State := S [packed30,packed11,packed34,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_58 : scanFast 8 7 1 st_cert_58 = false := by decide +kernel
theorem cert_58 : scan 8 7 1 st_cert_58 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_58


noncomputable def st_cert_59 : State := S [packed26,packed11,packed34,packed18,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_59 : scanFast 8 7 1 st_cert_59 = false := by decide +kernel
theorem cert_59 : scan 8 7 1 st_cert_59 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_59


noncomputable def st_cert_60 : State := S [packed20,packed11,packed34,packed24,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_60 : scanFast 8 7 1 st_cert_60 = false := by decide +kernel
theorem cert_60 : scan 8 7 1 st_cert_60 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_60


noncomputable def st_initial_1_495 : State := S [packed11,packed34,packed24,packed18,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_495 : replayFastWith 8 8 1 [st_cert_57,st_cert_58,st_cert_59,st_cert_60] [] st_initial_1_495 = false := by decide +kernel
theorem initial_1_495 : scan 9 8 1 st_initial_1_495 = false :=
  (replayFastWith_eq 8 8 1 _ _
    (rejected_cons 8 7 1 st_cert_57 _ cert_57 (rejected_cons 8 7 1 st_cert_58 _ cert_58 (rejected_cons 8 7 1 st_cert_59 _ cert_59 (rejected_cons 8 7 1 st_cert_60 _ cert_60 (rejected_nil 8 7 1)))))
    (rejected_nil 8 8 0) st_initial_1_495).symm.trans piece_initial_1_495


noncomputable def st_cert_62 : State := S [packed12,packed34,packed24,packed18,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_62 : scanFast 8 7 1 st_cert_62 = false := by decide +kernel
theorem cert_62 : scan 8 7 1 st_cert_62 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_62


noncomputable def st_cert_63 : State := S [packed37,packed11,packed24,packed18,packed54,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_63 : scanFast 8 7 1 st_cert_63 = false := by decide +kernel
theorem cert_63 : scan 8 7 1 st_cert_63 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_63


noncomputable def st_cert_64 : State := S [packed30,packed11,packed34,packed54,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_64 : scanFast 8 7 1 st_cert_64 = false := by decide +kernel
theorem cert_64 : scan 8 7 1 st_cert_64 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_64


noncomputable def st_cert_65 : State := S [packed58,packed11,packed34,packed18,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_65 : scanFast 8 7 1 st_cert_65 = false := by decide +kernel
theorem cert_65 : scan 8 7 1 st_cert_65 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_65


noncomputable def st_cert_66 : State := S [packed57,packed11,packed34,packed24,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_66 : scanFast 8 7 1 st_cert_66 = false := by decide +kernel
theorem cert_66 : scan 8 7 1 st_cert_66 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_66


noncomputable def st_cert_67 : State := S [packed35,packed11,packed24,packed18,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_67 : scanFast 8 7 1 st_cert_67 = false := by decide +kernel
theorem cert_67 : scan 8 7 1 st_cert_67 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_67


noncomputable def st_cert_68 : State := S [packed28,packed24,packed11,packed34,packed18,packed54,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_68 : scanFast 8 7 1 st_cert_68 = false := by decide +kernel
theorem cert_68 : scan 8 7 1 st_cert_68 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_68


noncomputable def st_cert_69 : State := S [packed22,packed18,packed11,packed34,packed24,packed54,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_69 : scanFast 8 7 1 st_cert_69 = false := by decide +kernel
theorem cert_69 : scan 8 7 1 st_cert_69 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_69


noncomputable def st_cert_70 : State := S [packed30,packed24,packed11,packed34,packed54,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_70 : scanFast 8 7 1 st_cert_70 = false := by decide +kernel
theorem cert_70 : scan 8 7 1 st_cert_70 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_70


noncomputable def st_cert_71 : State := S [packed30,packed18,packed11,packed34,packed54,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_71 : scanFast 8 7 1 st_cert_71 = false := by decide +kernel
theorem cert_71 : scan 8 7 1 st_cert_71 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_71


noncomputable def st_cert_72 : State := S [packed65,packed54,packed11,packed34,packed24,packed18,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_72 : scanFast 8 7 1 st_cert_72 = false := by decide +kernel
theorem cert_72 : scan 8 7 1 st_cert_72 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_72


noncomputable def st_cert_73 : State := S [packed58,packed54,packed11,packed34,packed18,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_73 : scanFast 8 7 1 st_cert_73 = false := by decide +kernel
theorem cert_73 : scan 8 7 1 st_cert_73 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_73


noncomputable def st_cert_74 : State := S [packed58,packed24,packed11,packed34,packed18,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_74 : scanFast 8 7 1 st_cert_74 = false := by decide +kernel
theorem cert_74 : scan 8 7 1 st_cert_74 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_74


noncomputable def st_cert_75 : State := S [packed57,packed54,packed11,packed34,packed24,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_75 : scanFast 8 7 1 st_cert_75 = false := by decide +kernel
theorem cert_75 : scan 8 7 1 st_cert_75 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_75


noncomputable def st_cert_76 : State := S [packed57,packed18,packed11,packed34,packed24,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_76 : scanFast 8 7 1 st_cert_76 = false := by decide +kernel
theorem cert_76 : scan 8 7 1 st_cert_76 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_76


noncomputable def st_cert_77 : State := S [packed27,packed24,packed11,packed34,packed18,packed54,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_77 : scanFast 8 7 1 st_cert_77 = false := by decide +kernel
theorem cert_77 : scan 8 7 1 st_cert_77 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_77


noncomputable def st_cert_78 : State := S [packed21,packed18,packed11,packed34,packed24,packed54,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_78 : scanFast 8 7 1 st_cert_78 = false := by decide +kernel
theorem cert_78 : scan 8 7 1 st_cert_78 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_78


noncomputable def st_cert_79 : State := S [packed33,packed34,packed11,packed24,packed18,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_79 : scanFast 8 7 1 st_cert_79 = false := by decide +kernel
theorem cert_79 : scan 8 7 1 st_cert_79 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_79


noncomputable def st_cert_80 : State := S [packed41,packed24,packed11,packed18,packed54,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_80 : scanFast 8 7 1 st_cert_80 = false := by decide +kernel
theorem cert_80 : scan 8 7 1 st_cert_80 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_80


noncomputable def st_cert_81 : State := S [packed40,packed18,packed11,packed24,packed54,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_81 : scanFast 8 7 1 st_cert_81 = false := by decide +kernel
theorem cert_81 : scan 8 7 1 st_cert_81 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_81


noncomputable def st_initial_1_503 : State := S [packed11,packed34,packed24,packed18,packed54,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_503 : replayFastWith 8 8 1 [st_cert_62,st_cert_63,st_cert_64,st_cert_65,st_cert_66,st_cert_67,st_cert_68,st_cert_69,st_cert_70,st_cert_71,st_cert_72,st_cert_73,st_cert_74,st_cert_75,st_cert_76,st_cert_77,st_cert_78,st_cert_79,st_cert_80,st_cert_81] [] st_initial_1_503 = false := by decide +kernel
theorem initial_1_503 : scan 9 8 1 st_initial_1_503 = false :=
  (replayFastWith_eq 8 8 1 _ _
    (rejected_cons 8 7 1 st_cert_62 _ cert_62 (rejected_cons 8 7 1 st_cert_63 _ cert_63 (rejected_cons 8 7 1 st_cert_64 _ cert_64 (rejected_cons 8 7 1 st_cert_65 _ cert_65 (rejected_cons 8 7 1 st_cert_66 _ cert_66 (rejected_cons 8 7 1 st_cert_67 _ cert_67 (rejected_cons 8 7 1 st_cert_68 _ cert_68 (rejected_cons 8 7 1 st_cert_69 _ cert_69 (rejected_cons 8 7 1 st_cert_70 _ cert_70 (rejected_cons 8 7 1 st_cert_71 _ cert_71 (rejected_cons 8 7 1 st_cert_72 _ cert_72 (rejected_cons 8 7 1 st_cert_73 _ cert_73 (rejected_cons 8 7 1 st_cert_74 _ cert_74 (rejected_cons 8 7 1 st_cert_75 _ cert_75 (rejected_cons 8 7 1 st_cert_76 _ cert_76 (rejected_cons 8 7 1 st_cert_77 _ cert_77 (rejected_cons 8 7 1 st_cert_78 _ cert_78 (rejected_cons 8 7 1 st_cert_79 _ cert_79 (rejected_cons 8 7 1 st_cert_80 _ cert_80 (rejected_cons 8 7 1 st_cert_81 _ cert_81 (rejected_nil 8 7 1)))))))))))))))))))))
    (rejected_nil 8 8 0) st_initial_1_503).symm.trans piece_initial_1_503


noncomputable def st_cert_83 : State := S [packed30,packed11,packed34,packed54,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_83 : scanFast 8 7 1 st_cert_83 = false := by decide +kernel
theorem cert_83 : scan 8 7 1 st_cert_83 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_83


noncomputable def st_cert_84 : State := S [packed56,packed11,packed24,packed18,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_84 : scanFast 8 7 1 st_cert_84 = false := by decide +kernel
theorem cert_84 : scan 8 7 1 st_cert_84 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_84


noncomputable def st_cert_85 : State := S [packed26,packed11,packed34,packed18,packed54,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_85 : scanFast 8 7 1 st_cert_85 = false := by decide +kernel
theorem cert_85 : scan 8 7 1 st_cert_85 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_85


noncomputable def st_cert_86 : State := S [packed20,packed11,packed34,packed24,packed54,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_86 : scanFast 8 7 1 st_cert_86 = false := by decide +kernel
theorem cert_86 : scan 8 7 1 st_cert_86 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_86


noncomputable def st_cert_87 : State := S [126976#88,packed34,packed11,packed24,packed18,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_87 : scanFast 8 7 1 st_cert_87 = false := by decide +kernel
theorem cert_87 : scan 8 7 1 st_cert_87 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_87


noncomputable def st_cert_88 : State := S [packed58,packed11,packed34,packed18,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_88 : scanFast 8 7 1 st_cert_88 = false := by decide +kernel
theorem cert_88 : scan 8 7 1 st_cert_88 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_88


noncomputable def st_cert_89 : State := S [packed57,packed11,packed34,packed24,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_89 : scanFast 8 7 1 st_cert_89 = false := by decide +kernel
theorem cert_89 : scan 8 7 1 st_cert_89 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_89


noncomputable def st_cert_90 : State := S [packed35,14408000370380799#88,packed11,packed24,packed18,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_90 : scanFast 8 7 1 st_cert_90 = false := by decide +kernel
theorem cert_90 : scan 8 7 1 st_cert_90 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_90


noncomputable def st_cert_91 : State := S [packed12,14408000370380799#88,packed34,packed24,packed18,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_91 : scanFast 8 7 1 st_cert_91 = false := by decide +kernel
theorem cert_91 : scan 8 7 1 st_cert_91 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_91


noncomputable def st_cert_92 : State := S [packed6,packed5,packed11,packed34,packed24,packed18,packed54,packed2]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_92 : scanFast 8 7 1 st_cert_92 = false := by decide +kernel
theorem cert_92 : scan 8 7 1 st_cert_92 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_92


noncomputable def st_cert_93 : State := S [packed6,14408000370380799#88,packed11,packed34,packed24,packed18,packed54,packed2]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_93 : scanFast 8 7 1 st_cert_93 = false := by decide +kernel
theorem cert_93 : scan 8 7 1 st_cert_93 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_93


noncomputable def st_cert_94 : State := S [packed55,14408000370380799#88,packed11,packed34,packed24,packed18,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_94 : scanFast 8 7 1 st_cert_94 = false := by decide +kernel
theorem cert_94 : scan 8 7 1 st_cert_94 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_94


noncomputable def st_initial_1_507 : State := S [packed11,packed34,packed24,packed18,packed54,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_507 : replayFastWith 8 8 1 [st_cert_83,st_cert_84,st_cert_85,st_cert_86,st_cert_87,st_cert_88,st_cert_89,st_cert_90,st_cert_91,st_cert_92,st_cert_93,st_cert_94] [] st_initial_1_507 = false := by decide +kernel
theorem initial_1_507 : scan 9 8 1 st_initial_1_507 = false :=
  (replayFastWith_eq 8 8 1 _ _
    (rejected_cons 8 7 1 st_cert_83 _ cert_83 (rejected_cons 8 7 1 st_cert_84 _ cert_84 (rejected_cons 8 7 1 st_cert_85 _ cert_85 (rejected_cons 8 7 1 st_cert_86 _ cert_86 (rejected_cons 8 7 1 st_cert_87 _ cert_87 (rejected_cons 8 7 1 st_cert_88 _ cert_88 (rejected_cons 8 7 1 st_cert_89 _ cert_89 (rejected_cons 8 7 1 st_cert_90 _ cert_90 (rejected_cons 8 7 1 st_cert_91 _ cert_91 (rejected_cons 8 7 1 st_cert_92 _ cert_92 (rejected_cons 8 7 1 st_cert_93 _ cert_93 (rejected_cons 8 7 1 st_cert_94 _ cert_94 (rejected_nil 8 7 1)))))))))))))
    (rejected_nil 8 8 0) st_initial_1_507).symm.trans piece_initial_1_507


noncomputable def st_cert_96 : State := S [packed35,packed11,packed24,packed18,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_96 : scanFast 8 7 1 st_cert_96 = false := by decide +kernel
theorem cert_96 : scan 8 7 1 st_cert_96 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_96


noncomputable def st_cert_97 : State := S [packed30,packed11,packed34,packed54,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_97 : scanFast 8 7 1 st_cert_97 = false := by decide +kernel
theorem cert_97 : scan 8 7 1 st_cert_97 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_97


noncomputable def st_cert_98 : State := S [packed58,packed11,packed34,packed18,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_98 : scanFast 8 7 1 st_cert_98 = false := by decide +kernel
theorem cert_98 : scan 8 7 1 st_cert_98 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_98


noncomputable def st_cert_99 : State := S [packed57,packed11,packed34,packed24,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_99 : scanFast 8 7 1 st_cert_99 = false := by decide +kernel
theorem cert_99 : scan 8 7 1 st_cert_99 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_99


noncomputable def st_cert_100 : State := S [packed26,packed11,packed34,packed18,packed54,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_100 : scanFast 8 7 1 st_cert_100 = false := by decide +kernel
theorem cert_100 : scan 8 7 1 st_cert_100 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_100


noncomputable def st_cert_101 : State := S [packed20,packed11,packed34,packed24,packed54,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_101 : scanFast 8 7 1 st_cert_101 = false := by decide +kernel
theorem cert_101 : scan 8 7 1 st_cert_101 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_101


noncomputable def st_cert_102 : State := S [packed10,packed2,packed11,packed34,packed24,packed18,packed54,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_102 : scanFast 8 7 1 st_cert_102 = false := by decide +kernel
theorem cert_102 : scan 8 7 1 st_cert_102 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_102


noncomputable def st_cert_103 : State := S [packed0,packed34,packed11,packed24,packed18,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_103 : scanFast 8 7 1 st_cert_103 = false := by decide +kernel
theorem cert_103 : scan 8 7 1 st_cert_103 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_103


noncomputable def st_cert_104 : State := S [packed35,packed34,packed11,packed24,packed18,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_104 : scanFast 8 7 1 st_cert_104 = false := by decide +kernel
theorem cert_104 : scan 8 7 1 st_cert_104 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_104


noncomputable def st_cert_105 : State := S [packed65,packed54,packed11,packed34,packed24,packed18,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_105 : scanFast 8 7 1 st_cert_105 = false := by decide +kernel
theorem cert_105 : scan 8 7 1 st_cert_105 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_105


noncomputable def st_cert_106 : State := S [packed26,packed2,packed11,packed34,packed18,packed54,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_106 : scanFast 8 7 1 st_cert_106 = false := by decide +kernel
theorem cert_106 : scan 8 7 1 st_cert_106 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_106


noncomputable def st_cert_107 : State := S [packed20,packed2,packed11,packed34,packed24,packed54,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_107 : scanFast 8 7 1 st_cert_107 = false := by decide +kernel
theorem cert_107 : scan 8 7 1 st_cert_107 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_107


noncomputable def st_cert_108 : State := S [packed61,packed2,packed11,packed34,packed24,packed18,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_108 : scanFast 8 7 1 st_cert_108 = false := by decide +kernel
theorem cert_108 : scan 8 7 1 st_cert_108 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_108


noncomputable def st_cert_109 : State := S [240#88,packed11,packed34,packed24,packed18,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_109 : scanFast 8 7 1 st_cert_109 = false := by decide +kernel
theorem cert_109 : scan 8 7 1 st_cert_109 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_109


noncomputable def st_cert_110 : State := S [packed58,packed54,packed11,packed34,packed18,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_110 : scanFast 8 7 1 st_cert_110 = false := by decide +kernel
theorem cert_110 : scan 8 7 1 st_cert_110 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_110


noncomputable def st_cert_111 : State := S [packed57,packed54,packed11,packed34,packed24,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_111 : scanFast 8 7 1 st_cert_111 = false := by decide +kernel
theorem cert_111 : scan 8 7 1 st_cert_111 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_111


noncomputable def st_cert_112 : State := S [packed55,packed54,packed11,packed34,packed24,packed18,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_112 : scanFast 8 7 1 st_cert_112 = false := by decide +kernel
theorem cert_112 : scan 8 7 1 st_cert_112 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_112


noncomputable def st_cert_113 : State := S [packed14,packed11,packed34,packed24,packed18,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_113 : scanFast 8 7 1 st_cert_113 = false := by decide +kernel
theorem cert_113 : scan 8 7 1 st_cert_113 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_113


noncomputable def st_cert_114 : State := S [packed61,packed54,packed11,packed34,packed24,packed18,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_114 : scanFast 8 7 1 st_cert_114 = false := by decide +kernel
theorem cert_114 : scan 8 7 1 st_cert_114 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_114


noncomputable def st_cert_115 : State := S [packed56,packed54,packed11,packed24,packed18,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_115 : scanFast 8 7 1 st_cert_115 = false := by decide +kernel
theorem cert_115 : scan 8 7 1 st_cert_115 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_115


noncomputable def st_initial_1_509 : State := S [packed11,packed34,packed24,packed18,packed54,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_509 : replayFastWith 8 8 1 [st_cert_96,st_cert_97,st_cert_98,st_cert_99,st_cert_100,st_cert_101,st_cert_102,st_cert_103,st_cert_104,st_cert_105,st_cert_106,st_cert_107,st_cert_108,st_cert_109,st_cert_110,st_cert_111,st_cert_112,st_cert_113,st_cert_114,st_cert_115] [] st_initial_1_509 = false := by decide +kernel
theorem initial_1_509 : scan 9 8 1 st_initial_1_509 = false :=
  (replayFastWith_eq 8 8 1 _ _
    (rejected_cons 8 7 1 st_cert_96 _ cert_96 (rejected_cons 8 7 1 st_cert_97 _ cert_97 (rejected_cons 8 7 1 st_cert_98 _ cert_98 (rejected_cons 8 7 1 st_cert_99 _ cert_99 (rejected_cons 8 7 1 st_cert_100 _ cert_100 (rejected_cons 8 7 1 st_cert_101 _ cert_101 (rejected_cons 8 7 1 st_cert_102 _ cert_102 (rejected_cons 8 7 1 st_cert_103 _ cert_103 (rejected_cons 8 7 1 st_cert_104 _ cert_104 (rejected_cons 8 7 1 st_cert_105 _ cert_105 (rejected_cons 8 7 1 st_cert_106 _ cert_106 (rejected_cons 8 7 1 st_cert_107 _ cert_107 (rejected_cons 8 7 1 st_cert_108 _ cert_108 (rejected_cons 8 7 1 st_cert_109 _ cert_109 (rejected_cons 8 7 1 st_cert_110 _ cert_110 (rejected_cons 8 7 1 st_cert_111 _ cert_111 (rejected_cons 8 7 1 st_cert_112 _ cert_112 (rejected_cons 8 7 1 st_cert_113 _ cert_113 (rejected_cons 8 7 1 st_cert_114 _ cert_114 (rejected_cons 8 7 1 st_cert_115 _ cert_115 (rejected_nil 8 7 1)))))))))))))))))))))
    (rejected_nil 8 8 0) st_initial_1_509).symm.trans piece_initial_1_509


noncomputable def st_cert_117 : State := S [packed37,packed11,packed24,packed18,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_117 : scanFast 8 7 1 st_cert_117 = false := by decide +kernel
theorem cert_117 : scan 8 7 1 st_cert_117 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_117


noncomputable def st_cert_118 : State := S [packed30,packed11,packed34,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_118 : scanFast 8 7 1 st_cert_118 = false := by decide +kernel
theorem cert_118 : scan 8 7 1 st_cert_118 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_118


noncomputable def st_cert_119 : State := S [packed58,packed11,packed34,packed18,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_119 : scanFast 8 7 1 st_cert_119 = false := by decide +kernel
theorem cert_119 : scan 8 7 1 st_cert_119 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_119


noncomputable def st_cert_120 : State := S [packed57,packed11,packed34,packed24,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_120 : scanFast 8 7 1 st_cert_120 = false := by decide +kernel
theorem cert_120 : scan 8 7 1 st_cert_120 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_120


noncomputable def st_cert_121 : State := S [packed26,packed11,packed34,packed18,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_121 : scanFast 8 7 1 st_cert_121 = false := by decide +kernel
theorem cert_121 : scan 8 7 1 st_cert_121 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_121


noncomputable def st_cert_122 : State := S [packed20,packed11,packed34,packed24,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_122 : scanFast 8 7 1 st_cert_122 = false := by decide +kernel
theorem cert_122 : scan 8 7 1 st_cert_122 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_122


noncomputable def st_cert_123 : State := S [packed65,packed54,packed11,packed34,packed24,packed18,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_123 : scanFast 8 7 1 st_cert_123 = false := by decide +kernel
theorem cert_123 : scan 8 7 1 st_cert_123 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_123


noncomputable def st_cert_124 : State := S [packed10,packed2,packed11,packed34,packed24,packed18,packed54,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_124 : scanFast 8 7 1 st_cert_124 = false := by decide +kernel
theorem cert_124 : scan 8 7 1 st_cert_124 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_124


noncomputable def st_cert_125 : State := S [packed58,packed54,packed11,packed34,packed18,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_125 : scanFast 8 7 1 st_cert_125 = false := by decide +kernel
theorem cert_125 : scan 8 7 1 st_cert_125 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_125


noncomputable def st_cert_126 : State := S [packed57,packed54,packed11,packed34,packed24,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_126 : scanFast 8 7 1 st_cert_126 = false := by decide +kernel
theorem cert_126 : scan 8 7 1 st_cert_126 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_126


noncomputable def st_cert_127 : State := S [packed63,packed54,packed11,packed34,packed24,packed18,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_127 : scanFast 8 7 1 st_cert_127 = false := by decide +kernel
theorem cert_127 : scan 8 7 1 st_cert_127 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_127


noncomputable def st_cert_128 : State := S [packed26,packed2,packed11,packed34,packed18,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_128 : scanFast 8 7 1 st_cert_128 = false := by decide +kernel
theorem cert_128 : scan 8 7 1 st_cert_128 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_128


noncomputable def st_cert_129 : State := S [packed20,packed2,packed11,packed34,packed24,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_129 : scanFast 8 7 1 st_cert_129 = false := by decide +kernel
theorem cert_129 : scan 8 7 1 st_cert_129 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_129


noncomputable def st_cert_130 : State := S [packed61,packed54,packed11,packed34,packed24,packed18,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_130 : scanFast 8 7 1 st_cert_130 = false := by decide +kernel
theorem cert_130 : scan 8 7 1 st_cert_130 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_130


noncomputable def st_cert_131 : State := S [packed61,packed2,packed11,packed34,packed24,packed18,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_131 : scanFast 8 7 1 st_cert_131 = false := by decide +kernel
theorem cert_131 : scan 8 7 1 st_cert_131 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_131


noncomputable def st_cert_132 : State := S [packed56,packed54,packed11,packed24,packed18,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_132 : scanFast 8 7 1 st_cert_132 = false := by decide +kernel
theorem cert_132 : scan 8 7 1 st_cert_132 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_132


noncomputable def st_cert_133 : State := S [packed4,packed11,packed34,packed24,packed18,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_133 : scanFast 8 7 1 st_cert_133 = false := by decide +kernel
theorem cert_133 : scan 8 7 1 st_cert_133 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_133


noncomputable def st_cert_134 : State := S [packed16,packed11,packed34,packed24,packed18,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_134 : scanFast 8 7 1 st_cert_134 = false := by decide +kernel
theorem cert_134 : scan 8 7 1 st_cert_134 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_134


noncomputable def st_initial_1_510 : State := S [packed11,packed34,packed24,packed18,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_510 : replayFastWith 8 8 1 [st_cert_117,st_cert_118,st_cert_119,st_cert_120,st_cert_121,st_cert_122,st_cert_123,st_cert_124,st_cert_125,st_cert_126,st_cert_127,st_cert_128,st_cert_129,st_cert_130,st_cert_131,st_cert_132,st_cert_133,st_cert_134] [] st_initial_1_510 = false := by decide +kernel
theorem initial_1_510 : scan 9 8 1 st_initial_1_510 = false :=
  (replayFastWith_eq 8 8 1 _ _
    (rejected_cons 8 7 1 st_cert_117 _ cert_117 (rejected_cons 8 7 1 st_cert_118 _ cert_118 (rejected_cons 8 7 1 st_cert_119 _ cert_119 (rejected_cons 8 7 1 st_cert_120 _ cert_120 (rejected_cons 8 7 1 st_cert_121 _ cert_121 (rejected_cons 8 7 1 st_cert_122 _ cert_122 (rejected_cons 8 7 1 st_cert_123 _ cert_123 (rejected_cons 8 7 1 st_cert_124 _ cert_124 (rejected_cons 8 7 1 st_cert_125 _ cert_125 (rejected_cons 8 7 1 st_cert_126 _ cert_126 (rejected_cons 8 7 1 st_cert_127 _ cert_127 (rejected_cons 8 7 1 st_cert_128 _ cert_128 (rejected_cons 8 7 1 st_cert_129 _ cert_129 (rejected_cons 8 7 1 st_cert_130 _ cert_130 (rejected_cons 8 7 1 st_cert_131 _ cert_131 (rejected_cons 8 7 1 st_cert_132 _ cert_132 (rejected_cons 8 7 1 st_cert_133 _ cert_133 (rejected_cons 8 7 1 st_cert_134 _ cert_134 (rejected_nil 8 7 1)))))))))))))))))))
    (rejected_nil 8 8 0) st_initial_1_510).symm.trans piece_initial_1_510


noncomputable def st_initial_1_511 : State := S [packed11,packed34,packed24,packed18,packed54,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_511 : scanFast 9 8 1 st_initial_1_511 = false := by decide +kernel
theorem initial_1_511 : scan 9 8 1 st_initial_1_511 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_1_511


noncomputable def st_cert_137 : State := S [packed30,packed43,packed34,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_137 : scanFast 8 7 1 st_cert_137 = false := by decide +kernel
theorem cert_137 : scan 8 7 1 st_cert_137 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_137


noncomputable def st_cert_138 : State := S [packed38,packed43,packed24,packed18,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_138 : scanFast 8 7 1 st_cert_138 = false := by decide +kernel
theorem cert_138 : scan 8 7 1 st_cert_138 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_138


noncomputable def st_cert_139 : State := S [packed27,packed43,packed34,packed18,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_139 : scanFast 8 7 1 st_cert_139 = false := by decide +kernel
theorem cert_139 : scan 8 7 1 st_cert_139 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_139


noncomputable def st_cert_140 : State := S [packed21,packed43,packed34,packed24,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_140 : scanFast 8 7 1 st_cert_140 = false := by decide +kernel
theorem cert_140 : scan 8 7 1 st_cert_140 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_140


noncomputable def st_cert_141 : State := S [8321499136#88,packed34,packed43,packed24,packed18,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_141 : scanFast 8 7 1 st_cert_141 = false := by decide +kernel
theorem cert_141 : scan 8 7 1 st_cert_141 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_141


noncomputable def st_cert_142 : State := S [packed28,packed43,packed34,packed18,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_142 : scanFast 8 7 1 st_cert_142 = false := by decide +kernel
theorem cert_142 : scan 8 7 1 st_cert_142 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_142


noncomputable def st_cert_143 : State := S [packed22,packed43,packed34,packed24,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_143 : scanFast 8 7 1 st_cert_143 = false := by decide +kernel
theorem cert_143 : scan 8 7 1 st_cert_143 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_143


noncomputable def st_cert_144 : State := S [packed35,14408000370380799#88,packed43,packed24,packed18,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_144 : scanFast 8 7 1 st_cert_144 = false := by decide +kernel
theorem cert_144 : scan 8 7 1 st_cert_144 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_144


noncomputable def st_cert_145 : State := S [packed44,14408000370380799#88,packed34,packed24,packed18,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_145 : scanFast 8 7 1 st_cert_145 = false := by decide +kernel
theorem cert_145 : scan 8 7 1 st_cert_145 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_145


noncomputable def st_cert_146 : State := S [packed3,packed2,packed43,packed34,packed24,packed18,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_146 : scanFast 8 7 1 st_cert_146 = false := by decide +kernel
theorem cert_146 : scan 8 7 1 st_cert_146 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_146


noncomputable def st_cert_147 : State := S [packed3,14408000370380799#88,packed43,packed34,packed24,packed18,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_147 : scanFast 8 7 1 st_cert_147 = false := by decide +kernel
theorem cert_147 : scan 8 7 1 st_cert_147 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_147


noncomputable def st_cert_148 : State := S [packed9,14408000370380799#88,packed43,packed34,packed24,packed18,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_148 : scanFast 8 7 1 st_cert_148 = false := by decide +kernel
theorem cert_148 : scan 8 7 1 st_cert_148 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_148


noncomputable def st_initial_1_751 : State := S [packed43,packed34,packed24,packed18,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_751 : replayFastWith 8 8 1 [st_cert_137,st_cert_138,st_cert_139,st_cert_140,st_cert_141,st_cert_142,st_cert_143,st_cert_144,st_cert_145,st_cert_146,st_cert_147,st_cert_148] [] st_initial_1_751 = false := by decide +kernel
theorem initial_1_751 : scan 9 8 1 st_initial_1_751 = false :=
  (replayFastWith_eq 8 8 1 _ _
    (rejected_cons 8 7 1 st_cert_137 _ cert_137 (rejected_cons 8 7 1 st_cert_138 _ cert_138 (rejected_cons 8 7 1 st_cert_139 _ cert_139 (rejected_cons 8 7 1 st_cert_140 _ cert_140 (rejected_cons 8 7 1 st_cert_141 _ cert_141 (rejected_cons 8 7 1 st_cert_142 _ cert_142 (rejected_cons 8 7 1 st_cert_143 _ cert_143 (rejected_cons 8 7 1 st_cert_144 _ cert_144 (rejected_cons 8 7 1 st_cert_145 _ cert_145 (rejected_cons 8 7 1 st_cert_146 _ cert_146 (rejected_cons 8 7 1 st_cert_147 _ cert_147 (rejected_cons 8 7 1 st_cert_148 _ cert_148 (rejected_nil 8 7 1)))))))))))))
    (rejected_nil 8 8 0) st_initial_1_751).symm.trans piece_initial_1_751


noncomputable def st_cert_150 : State := S [packed35,packed43,packed24,packed18,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_150 : scanFast 8 7 1 st_cert_150 = false := by decide +kernel
theorem cert_150 : scan 8 7 1 st_cert_150 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_150


noncomputable def st_cert_151 : State := S [packed30,packed43,packed34,packed54,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_151 : scanFast 8 7 1 st_cert_151 = false := by decide +kernel
theorem cert_151 : scan 8 7 1 st_cert_151 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_151


noncomputable def st_cert_152 : State := S [packed28,packed43,packed34,packed18,packed54,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_152 : scanFast 8 7 1 st_cert_152 = false := by decide +kernel
theorem cert_152 : scan 8 7 1 st_cert_152 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_152


noncomputable def st_cert_153 : State := S [packed22,packed43,packed34,packed24,packed54,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_153 : scanFast 8 7 1 st_cert_153 = false := by decide +kernel
theorem cert_153 : scan 8 7 1 st_cert_153 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_153


noncomputable def st_cert_154 : State := S [packed27,packed43,packed34,packed18,packed54,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_154 : scanFast 8 7 1 st_cert_154 = false := by decide +kernel
theorem cert_154 : scan 8 7 1 st_cert_154 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_154


noncomputable def st_cert_155 : State := S [packed21,packed43,packed34,packed24,packed54,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_155 : scanFast 8 7 1 st_cert_155 = false := by decide +kernel
theorem cert_155 : scan 8 7 1 st_cert_155 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_155


noncomputable def st_cert_156 : State := S [packed63,packed5,packed43,packed34,packed24,packed18,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_156 : scanFast 8 7 1 st_cert_156 = false := by decide +kernel
theorem cert_156 : scan 8 7 1 st_cert_156 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_156


noncomputable def st_cert_157 : State := S [packed33,packed34,packed43,packed24,packed18,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_157 : scanFast 8 7 1 st_cert_157 = false := by decide +kernel
theorem cert_157 : scan 8 7 1 st_cert_157 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_157


noncomputable def st_cert_158 : State := S [packed35,packed34,packed43,packed24,packed18,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_158 : scanFast 8 7 1 st_cert_158 = false := by decide +kernel
theorem cert_158 : scan 8 7 1 st_cert_158 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_158


noncomputable def st_cert_159 : State := S [packed65,packed8,packed43,packed34,packed24,packed18,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_159 : scanFast 8 7 1 st_cert_159 = false := by decide +kernel
theorem cert_159 : scan 8 7 1 st_cert_159 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_159


noncomputable def st_cert_160 : State := S [packed27,packed5,packed43,packed34,packed18,packed54,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_160 : scanFast 8 7 1 st_cert_160 = false := by decide +kernel
theorem cert_160 : scan 8 7 1 st_cert_160 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_160


noncomputable def st_cert_161 : State := S [packed21,packed5,packed43,packed34,packed24,packed54,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_161 : scanFast 8 7 1 st_cert_161 = false := by decide +kernel
theorem cert_161 : scan 8 7 1 st_cert_161 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_161


noncomputable def st_cert_162 : State := S [packed15,packed5,packed43,packed34,packed24,packed18,packed54,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_162 : scanFast 8 7 1 st_cert_162 = false := by decide +kernel
theorem cert_162 : scan 8 7 1 st_cert_162 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_162


noncomputable def st_cert_163 : State := S [3840#88,packed43,packed34,packed24,packed18,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_163 : scanFast 8 7 1 st_cert_163 = false := by decide +kernel
theorem cert_163 : scan 8 7 1 st_cert_163 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_163


noncomputable def st_cert_164 : State := S [packed28,packed8,packed43,packed34,packed18,packed54,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_164 : scanFast 8 7 1 st_cert_164 = false := by decide +kernel
theorem cert_164 : scan 8 7 1 st_cert_164 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_164


noncomputable def st_cert_165 : State := S [packed22,packed8,packed43,packed34,packed24,packed54,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_165 : scanFast 8 7 1 st_cert_165 = false := by decide +kernel
theorem cert_165 : scan 8 7 1 st_cert_165 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_165


noncomputable def st_cert_166 : State := S [packed9,packed8,packed43,packed34,packed24,packed18,packed54,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_166 : scanFast 8 7 1 st_cert_166 = false := by decide +kernel
theorem cert_166 : scan 8 7 1 st_cert_166 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_166


noncomputable def st_cert_167 : State := S [packed60,packed43,packed34,packed24,packed18,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_167 : scanFast 8 7 1 st_cert_167 = false := by decide +kernel
theorem cert_167 : scan 8 7 1 st_cert_167 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_167


noncomputable def st_cert_168 : State := S [packed15,packed8,packed43,packed34,packed24,packed18,packed54,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_168 : scanFast 8 7 1 st_cert_168 = false := by decide +kernel
theorem cert_168 : scan 8 7 1 st_cert_168 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_168


noncomputable def st_cert_169 : State := S [packed38,packed8,packed43,packed24,packed18,packed54,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_169 : scanFast 8 7 1 st_cert_169 = false := by decide +kernel
theorem cert_169 : scan 8 7 1 st_cert_169 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_169


noncomputable def st_initial_1_759 : State := S [packed43,packed34,packed24,packed18,packed54,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_759 : replayFastWith 8 8 1 [st_cert_150,st_cert_151,st_cert_152,st_cert_153,st_cert_154,st_cert_155,st_cert_156,st_cert_157,st_cert_158,st_cert_159,st_cert_160,st_cert_161,st_cert_162,st_cert_163,st_cert_164,st_cert_165,st_cert_166,st_cert_167,st_cert_168,st_cert_169] [] st_initial_1_759 = false := by decide +kernel
theorem initial_1_759 : scan 9 8 1 st_initial_1_759 = false :=
  (replayFastWith_eq 8 8 1 _ _
    (rejected_cons 8 7 1 st_cert_150 _ cert_150 (rejected_cons 8 7 1 st_cert_151 _ cert_151 (rejected_cons 8 7 1 st_cert_152 _ cert_152 (rejected_cons 8 7 1 st_cert_153 _ cert_153 (rejected_cons 8 7 1 st_cert_154 _ cert_154 (rejected_cons 8 7 1 st_cert_155 _ cert_155 (rejected_cons 8 7 1 st_cert_156 _ cert_156 (rejected_cons 8 7 1 st_cert_157 _ cert_157 (rejected_cons 8 7 1 st_cert_158 _ cert_158 (rejected_cons 8 7 1 st_cert_159 _ cert_159 (rejected_cons 8 7 1 st_cert_160 _ cert_160 (rejected_cons 8 7 1 st_cert_161 _ cert_161 (rejected_cons 8 7 1 st_cert_162 _ cert_162 (rejected_cons 8 7 1 st_cert_163 _ cert_163 (rejected_cons 8 7 1 st_cert_164 _ cert_164 (rejected_cons 8 7 1 st_cert_165 _ cert_165 (rejected_cons 8 7 1 st_cert_166 _ cert_166 (rejected_cons 8 7 1 st_cert_167 _ cert_167 (rejected_cons 8 7 1 st_cert_168 _ cert_168 (rejected_cons 8 7 1 st_cert_169 _ cert_169 (rejected_nil 8 7 1)))))))))))))))))))))
    (rejected_nil 8 8 0) st_initial_1_759).symm.trans piece_initial_1_759


noncomputable def st_cert_171 : State := S [packed44,packed34,packed24,packed18,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_171 : scanFast 8 7 1 st_cert_171 = false := by decide +kernel
theorem cert_171 : scan 8 7 1 st_cert_171 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_171


noncomputable def st_cert_172 : State := S [packed30,packed43,packed34,packed54,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_172 : scanFast 8 7 1 st_cert_172 = false := by decide +kernel
theorem cert_172 : scan 8 7 1 st_cert_172 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_172


noncomputable def st_cert_173 : State := S [packed27,packed43,packed34,packed18,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_173 : scanFast 8 7 1 st_cert_173 = false := by decide +kernel
theorem cert_173 : scan 8 7 1 st_cert_173 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_173


noncomputable def st_cert_174 : State := S [packed21,packed43,packed34,packed24,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_174 : scanFast 8 7 1 st_cert_174 = false := by decide +kernel
theorem cert_174 : scan 8 7 1 st_cert_174 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_174


noncomputable def st_initial_1_763 : State := S [packed43,packed34,packed24,packed18,packed54,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_763 : replayFastWith 8 8 1 [st_cert_171,st_cert_172,st_cert_173,st_cert_174] [] st_initial_1_763 = false := by decide +kernel
theorem initial_1_763 : scan 9 8 1 st_initial_1_763 = false :=
  (replayFastWith_eq 8 8 1 _ _
    (rejected_cons 8 7 1 st_cert_171 _ cert_171 (rejected_cons 8 7 1 st_cert_172 _ cert_172 (rejected_cons 8 7 1 st_cert_173 _ cert_173 (rejected_cons 8 7 1 st_cert_174 _ cert_174 (rejected_nil 8 7 1)))))
    (rejected_nil 8 8 0) st_initial_1_763).symm.trans piece_initial_1_763


noncomputable def st_cert_176 : State := S [packed44,packed34,packed24,packed18,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_176 : scanFast 8 7 1 st_cert_176 = false := by decide +kernel
theorem cert_176 : scan 8 7 1 st_cert_176 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_176


noncomputable def st_cert_177 : State := S [packed36,packed43,packed24,packed18,packed54,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_177 : scanFast 8 7 1 st_cert_177 = false := by decide +kernel
theorem cert_177 : scan 8 7 1 st_cert_177 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_177


noncomputable def st_cert_178 : State := S [packed30,packed43,packed34,packed54,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_178 : scanFast 8 7 1 st_cert_178 = false := by decide +kernel
theorem cert_178 : scan 8 7 1 st_cert_178 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_178


noncomputable def st_cert_179 : State := S [packed28,packed43,packed34,packed18,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_179 : scanFast 8 7 1 st_cert_179 = false := by decide +kernel
theorem cert_179 : scan 8 7 1 st_cert_179 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_179


noncomputable def st_cert_180 : State := S [packed22,packed43,packed34,packed24,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_180 : scanFast 8 7 1 st_cert_180 = false := by decide +kernel
theorem cert_180 : scan 8 7 1 st_cert_180 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_180


noncomputable def st_cert_181 : State := S [packed35,packed43,packed24,packed18,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_181 : scanFast 8 7 1 st_cert_181 = false := by decide +kernel
theorem cert_181 : scan 8 7 1 st_cert_181 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_181


noncomputable def st_cert_182 : State := S [packed58,packed24,packed43,packed34,packed18,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_182 : scanFast 8 7 1 st_cert_182 = false := by decide +kernel
theorem cert_182 : scan 8 7 1 st_cert_182 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_182


noncomputable def st_cert_183 : State := S [packed57,packed18,packed43,packed34,packed24,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_183 : scanFast 8 7 1 st_cert_183 = false := by decide +kernel
theorem cert_183 : scan 8 7 1 st_cert_183 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_183


noncomputable def st_cert_184 : State := S [packed30,packed24,packed43,packed34,packed54,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_184 : scanFast 8 7 1 st_cert_184 = false := by decide +kernel
theorem cert_184 : scan 8 7 1 st_cert_184 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_184


noncomputable def st_cert_185 : State := S [packed30,packed18,packed43,packed34,packed54,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_185 : scanFast 8 7 1 st_cert_185 = false := by decide +kernel
theorem cert_185 : scan 8 7 1 st_cert_185 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_185


noncomputable def st_cert_186 : State := S [packed65,packed8,packed43,packed34,packed24,packed18,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_186 : scanFast 8 7 1 st_cert_186 = false := by decide +kernel
theorem cert_186 : scan 8 7 1 st_cert_186 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_186


noncomputable def st_cert_187 : State := S [packed28,packed24,packed43,packed34,packed18,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_187 : scanFast 8 7 1 st_cert_187 = false := by decide +kernel
theorem cert_187 : scan 8 7 1 st_cert_187 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_187


noncomputable def st_cert_188 : State := S [packed28,packed8,packed43,packed34,packed18,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_188 : scanFast 8 7 1 st_cert_188 = false := by decide +kernel
theorem cert_188 : scan 8 7 1 st_cert_188 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_188


noncomputable def st_cert_189 : State := S [packed22,packed18,packed43,packed34,packed24,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_189 : scanFast 8 7 1 st_cert_189 = false := by decide +kernel
theorem cert_189 : scan 8 7 1 st_cert_189 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_189


noncomputable def st_cert_190 : State := S [packed22,packed8,packed43,packed34,packed24,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_190 : scanFast 8 7 1 st_cert_190 = false := by decide +kernel
theorem cert_190 : scan 8 7 1 st_cert_190 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_190


noncomputable def st_cert_191 : State := S [packed26,packed24,packed43,packed34,packed18,packed54,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_191 : scanFast 8 7 1 st_cert_191 = false := by decide +kernel
theorem cert_191 : scan 8 7 1 st_cert_191 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_191


noncomputable def st_cert_192 : State := S [packed20,packed18,packed43,packed34,packed24,packed54,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_192 : scanFast 8 7 1 st_cert_192 = false := by decide +kernel
theorem cert_192 : scan 8 7 1 st_cert_192 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_192


noncomputable def st_cert_193 : State := S [packed0,packed34,packed43,packed24,packed18,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_193 : scanFast 8 7 1 st_cert_193 = false := by decide +kernel
theorem cert_193 : scan 8 7 1 st_cert_193 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_193


noncomputable def st_cert_194 : State := S [packed41,packed24,packed43,packed18,packed54,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_194 : scanFast 8 7 1 st_cert_194 = false := by decide +kernel
theorem cert_194 : scan 8 7 1 st_cert_194 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_194


noncomputable def st_cert_195 : State := S [packed40,packed18,packed43,packed24,packed54,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_195 : scanFast 8 7 1 st_cert_195 = false := by decide +kernel
theorem cert_195 : scan 8 7 1 st_cert_195 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_195


noncomputable def st_initial_1_765 : State := S [packed43,packed34,packed24,packed18,packed54,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_765 : replayFastWith 8 8 1 [st_cert_176,st_cert_177,st_cert_178,st_cert_179,st_cert_180,st_cert_181,st_cert_182,st_cert_183,st_cert_184,st_cert_185,st_cert_186,st_cert_187,st_cert_188,st_cert_189,st_cert_190,st_cert_191,st_cert_192,st_cert_193,st_cert_194,st_cert_195] [] st_initial_1_765 = false := by decide +kernel
theorem initial_1_765 : scan 9 8 1 st_initial_1_765 = false :=
  (replayFastWith_eq 8 8 1 _ _
    (rejected_cons 8 7 1 st_cert_176 _ cert_176 (rejected_cons 8 7 1 st_cert_177 _ cert_177 (rejected_cons 8 7 1 st_cert_178 _ cert_178 (rejected_cons 8 7 1 st_cert_179 _ cert_179 (rejected_cons 8 7 1 st_cert_180 _ cert_180 (rejected_cons 8 7 1 st_cert_181 _ cert_181 (rejected_cons 8 7 1 st_cert_182 _ cert_182 (rejected_cons 8 7 1 st_cert_183 _ cert_183 (rejected_cons 8 7 1 st_cert_184 _ cert_184 (rejected_cons 8 7 1 st_cert_185 _ cert_185 (rejected_cons 8 7 1 st_cert_186 _ cert_186 (rejected_cons 8 7 1 st_cert_187 _ cert_187 (rejected_cons 8 7 1 st_cert_188 _ cert_188 (rejected_cons 8 7 1 st_cert_189 _ cert_189 (rejected_cons 8 7 1 st_cert_190 _ cert_190 (rejected_cons 8 7 1 st_cert_191 _ cert_191 (rejected_cons 8 7 1 st_cert_192 _ cert_192 (rejected_cons 8 7 1 st_cert_193 _ cert_193 (rejected_cons 8 7 1 st_cert_194 _ cert_194 (rejected_cons 8 7 1 st_cert_195 _ cert_195 (rejected_nil 8 7 1)))))))))))))))))))))
    (rejected_nil 8 8 0) st_initial_1_765).symm.trans piece_initial_1_765


noncomputable def st_cert_197 : State := S [packed36,packed43,packed24,packed18,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_197 : scanFast 8 7 1 st_cert_197 = false := by decide +kernel
theorem cert_197 : scan 8 7 1 st_cert_197 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_197


noncomputable def st_cert_198 : State := S [packed30,packed43,packed34,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_198 : scanFast 8 7 1 st_cert_198 = false := by decide +kernel
theorem cert_198 : scan 8 7 1 st_cert_198 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_198


noncomputable def st_cert_199 : State := S [packed28,packed43,packed34,packed18,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_199 : scanFast 8 7 1 st_cert_199 = false := by decide +kernel
theorem cert_199 : scan 8 7 1 st_cert_199 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_199


noncomputable def st_cert_200 : State := S [packed22,packed43,packed34,packed24,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_200 : scanFast 8 7 1 st_cert_200 = false := by decide +kernel
theorem cert_200 : scan 8 7 1 st_cert_200 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_200


noncomputable def st_cert_201 : State := S [packed27,packed43,packed34,packed18,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_201 : scanFast 8 7 1 st_cert_201 = false := by decide +kernel
theorem cert_201 : scan 8 7 1 st_cert_201 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_201


noncomputable def st_cert_202 : State := S [packed21,packed43,packed34,packed24,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_202 : scanFast 8 7 1 st_cert_202 = false := by decide +kernel
theorem cert_202 : scan 8 7 1 st_cert_202 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_202


noncomputable def st_cert_203 : State := S [packed65,packed8,packed43,packed34,packed24,packed18,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_203 : scanFast 8 7 1 st_cert_203 = false := by decide +kernel
theorem cert_203 : scan 8 7 1 st_cert_203 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_203


noncomputable def st_cert_204 : State := S [packed63,packed5,packed43,packed34,packed24,packed18,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_204 : scanFast 8 7 1 st_cert_204 = false := by decide +kernel
theorem cert_204 : scan 8 7 1 st_cert_204 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_204


noncomputable def st_cert_205 : State := S [packed28,packed8,packed43,packed34,packed18,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_205 : scanFast 8 7 1 st_cert_205 = false := by decide +kernel
theorem cert_205 : scan 8 7 1 st_cert_205 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_205


noncomputable def st_cert_206 : State := S [packed22,packed8,packed43,packed34,packed24,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_206 : scanFast 8 7 1 st_cert_206 = false := by decide +kernel
theorem cert_206 : scan 8 7 1 st_cert_206 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_206


noncomputable def st_cert_207 : State := S [packed10,packed8,packed43,packed34,packed24,packed18,packed54,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_207 : scanFast 8 7 1 st_cert_207 = false := by decide +kernel
theorem cert_207 : scan 8 7 1 st_cert_207 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_207


noncomputable def st_cert_208 : State := S [packed27,packed5,packed43,packed34,packed18,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_208 : scanFast 8 7 1 st_cert_208 = false := by decide +kernel
theorem cert_208 : scan 8 7 1 st_cert_208 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_208


noncomputable def st_cert_209 : State := S [packed21,packed5,packed43,packed34,packed24,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_209 : scanFast 8 7 1 st_cert_209 = false := by decide +kernel
theorem cert_209 : scan 8 7 1 st_cert_209 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_209


noncomputable def st_cert_210 : State := S [packed15,packed8,packed43,packed34,packed24,packed18,packed54,packed2]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_210 : scanFast 8 7 1 st_cert_210 = false := by decide +kernel
theorem cert_210 : scan 8 7 1 st_cert_210 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_210


noncomputable def st_cert_211 : State := S [packed15,packed5,packed43,packed34,packed24,packed18,packed54,packed2]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_211 : scanFast 8 7 1 st_cert_211 = false := by decide +kernel
theorem cert_211 : scan 8 7 1 st_cert_211 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_211


noncomputable def st_cert_212 : State := S [packed38,packed8,packed43,packed24,packed18,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_212 : scanFast 8 7 1 st_cert_212 = false := by decide +kernel
theorem cert_212 : scan 8 7 1 st_cert_212 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_212


noncomputable def st_cert_213 : State := S [packed1,packed43,packed34,packed24,packed18,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_213 : scanFast 8 7 1 st_cert_213 = false := by decide +kernel
theorem cert_213 : scan 8 7 1 st_cert_213 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_213


noncomputable def st_cert_214 : State := S [packed46,packed43,packed34,packed24,packed18,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_214 : scanFast 8 7 1 st_cert_214 = false := by decide +kernel
theorem cert_214 : scan 8 7 1 st_cert_214 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_214


noncomputable def st_initial_1_766 : State := S [packed43,packed34,packed24,packed18,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_766 : replayFastWith 8 8 1 [st_cert_197,st_cert_198,st_cert_199,st_cert_200,st_cert_201,st_cert_202,st_cert_203,st_cert_204,st_cert_205,st_cert_206,st_cert_207,st_cert_208,st_cert_209,st_cert_210,st_cert_211,st_cert_212,st_cert_213,st_cert_214] [] st_initial_1_766 = false := by decide +kernel
theorem initial_1_766 : scan 9 8 1 st_initial_1_766 = false :=
  (replayFastWith_eq 8 8 1 _ _
    (rejected_cons 8 7 1 st_cert_197 _ cert_197 (rejected_cons 8 7 1 st_cert_198 _ cert_198 (rejected_cons 8 7 1 st_cert_199 _ cert_199 (rejected_cons 8 7 1 st_cert_200 _ cert_200 (rejected_cons 8 7 1 st_cert_201 _ cert_201 (rejected_cons 8 7 1 st_cert_202 _ cert_202 (rejected_cons 8 7 1 st_cert_203 _ cert_203 (rejected_cons 8 7 1 st_cert_204 _ cert_204 (rejected_cons 8 7 1 st_cert_205 _ cert_205 (rejected_cons 8 7 1 st_cert_206 _ cert_206 (rejected_cons 8 7 1 st_cert_207 _ cert_207 (rejected_cons 8 7 1 st_cert_208 _ cert_208 (rejected_cons 8 7 1 st_cert_209 _ cert_209 (rejected_cons 8 7 1 st_cert_210 _ cert_210 (rejected_cons 8 7 1 st_cert_211 _ cert_211 (rejected_cons 8 7 1 st_cert_212 _ cert_212 (rejected_cons 8 7 1 st_cert_213 _ cert_213 (rejected_cons 8 7 1 st_cert_214 _ cert_214 (rejected_nil 8 7 1)))))))))))))))))))
    (rejected_nil 8 8 0) st_initial_1_766).symm.trans piece_initial_1_766


noncomputable def st_initial_1_767 : State := S [packed43,packed34,packed24,packed18,packed54,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_767 : scanFast 9 8 1 st_initial_1_767 = false := by decide +kernel
theorem initial_1_767 : scan 9 8 1 st_initial_1_767 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_1_767


noncomputable def st_cert_217 : State := S [packed30,packed43,packed11,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_217 : scanFast 8 7 1 st_cert_217 = false := by decide +kernel
theorem cert_217 : scan 8 7 1 st_cert_217 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_217


noncomputable def st_cert_218 : State := S [packed28,packed43,packed11,packed18,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_218 : scanFast 8 7 1 st_cert_218 = false := by decide +kernel
theorem cert_218 : scan 8 7 1 st_cert_218 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_218


noncomputable def st_cert_219 : State := S [packed22,packed43,packed11,packed24,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_219 : scanFast 8 7 1 st_cert_219 = false := by decide +kernel
theorem cert_219 : scan 8 7 1 st_cert_219 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_219


noncomputable def st_cert_220 : State := S [packed16,packed43,packed24,packed18,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_220 : scanFast 8 7 1 st_cert_220 = false := by decide +kernel
theorem cert_220 : scan 8 7 1 st_cert_220 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_220


noncomputable def st_cert_221 : State := S [packed12,packed43,packed24,packed18,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_221 : scanFast 8 7 1 st_cert_221 = false := by decide +kernel
theorem cert_221 : scan 8 7 1 st_cert_221 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_221


noncomputable def st_cert_222 : State := S [packed46,packed5,packed11,packed24,packed18,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_222 : scanFast 8 7 1 st_cert_222 = false := by decide +kernel
theorem cert_222 : scan 8 7 1 st_cert_222 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_222


noncomputable def st_cert_223 : State := S [packed44,14408000370380799#88,packed11,packed24,packed18,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_223 : scanFast 8 7 1 st_cert_223 = false := by decide +kernel
theorem cert_223 : scan 8 7 1 st_cert_223 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_223


noncomputable def st_cert_224 : State := S [packed6,packed5,packed43,packed11,packed24,packed18,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_224 : scanFast 8 7 1 st_cert_224 = false := by decide +kernel
theorem cert_224 : scan 8 7 1 st_cert_224 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_224


noncomputable def st_cert_225 : State := S [packed6,14408000370380799#88,packed43,packed11,packed24,packed18,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_225 : scanFast 8 7 1 st_cert_225 = false := by decide +kernel
theorem cert_225 : scan 8 7 1 st_cert_225 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_225


noncomputable def st_cert_226 : State := S [packed45,packed43,packed11,packed24,packed18,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_226 : scanFast 8 7 1 st_cert_226 = false := by decide +kernel
theorem cert_226 : scan 8 7 1 st_cert_226 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_226


noncomputable def st_cert_227 : State := S [packed30,packed24,packed43,packed11,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_227 : scanFast 8 7 1 st_cert_227 = false := by decide +kernel
theorem cert_227 : scan 8 7 1 st_cert_227 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_227


noncomputable def st_cert_228 : State := S [packed30,packed18,packed43,packed11,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_228 : scanFast 8 7 1 st_cert_228 = false := by decide +kernel
theorem cert_228 : scan 8 7 1 st_cert_228 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_228


noncomputable def st_initial_1_879 : State := S [packed43,packed11,packed24,packed18,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_879 : replayFastWith 8 8 1 [st_cert_217,st_cert_218,st_cert_219,st_cert_220,st_cert_221,st_cert_222,st_cert_223,st_cert_224,st_cert_225,st_cert_226,st_cert_227,st_cert_228] [] st_initial_1_879 = false := by decide +kernel
theorem initial_1_879 : scan 9 8 1 st_initial_1_879 = false :=
  (replayFastWith_eq 8 8 1 _ _
    (rejected_cons 8 7 1 st_cert_217 _ cert_217 (rejected_cons 8 7 1 st_cert_218 _ cert_218 (rejected_cons 8 7 1 st_cert_219 _ cert_219 (rejected_cons 8 7 1 st_cert_220 _ cert_220 (rejected_cons 8 7 1 st_cert_221 _ cert_221 (rejected_cons 8 7 1 st_cert_222 _ cert_222 (rejected_cons 8 7 1 st_cert_223 _ cert_223 (rejected_cons 8 7 1 st_cert_224 _ cert_224 (rejected_cons 8 7 1 st_cert_225 _ cert_225 (rejected_cons 8 7 1 st_cert_226 _ cert_226 (rejected_cons 8 7 1 st_cert_227 _ cert_227 (rejected_cons 8 7 1 st_cert_228 _ cert_228 (rejected_nil 8 7 1)))))))))))))
    (rejected_nil 8 8 0) st_initial_1_879).symm.trans piece_initial_1_879


noncomputable def st_cert_230 : State := S [packed60,packed12,packed24,packed18,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_230 : scanFast 7 6 1 st_cert_230 = false := by decide +kernel
theorem cert_230 : scan 7 6 1 st_cert_230 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_230


noncomputable def st_cert_231 : State := S [packed30,packed12,packed43,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_231 : scanFast 7 6 1 st_cert_231 = false := by decide +kernel
theorem cert_231 : scan 7 6 1 st_cert_231 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_231


noncomputable def st_cert_232 : State := S [packed12,packed43,packed24,packed18,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_232 : replayFastWith 7 7 1 [st_cert_230,st_cert_231] [] st_cert_232 = false := by decide +kernel
theorem cert_232 : scan 8 7 1 st_cert_232 = false :=
  (replayFastWith_eq 7 7 1 _ _
    (rejected_cons 7 6 1 st_cert_230 _ cert_230 (rejected_cons 7 6 1 st_cert_231 _ cert_231 (rejected_nil 7 6 1)))
    (rejected_nil 7 7 0) st_cert_232).symm.trans piece_cert_232


noncomputable def st_cert_233 : State := S [packed60,packed11,packed24,packed18,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_233 : scanFast 8 7 1 st_cert_233 = false := by decide +kernel
theorem cert_233 : scan 8 7 1 st_cert_233 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_233


noncomputable def st_cert_234 : State := S [packed30,packed43,packed11,packed54,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_234 : scanFast 8 7 1 st_cert_234 = false := by decide +kernel
theorem cert_234 : scan 8 7 1 st_cert_234 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_234


noncomputable def st_cert_235 : State := S [packed28,packed43,packed11,packed18,packed54,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_235 : scanFast 8 7 1 st_cert_235 = false := by decide +kernel
theorem cert_235 : scan 8 7 1 st_cert_235 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_235


noncomputable def st_cert_236 : State := S [packed22,packed43,packed11,packed24,packed54,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_236 : scanFast 8 7 1 st_cert_236 = false := by decide +kernel
theorem cert_236 : scan 8 7 1 st_cert_236 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_236


noncomputable def st_cert_237 : State := S [packed58,packed43,packed11,packed18,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_237 : scanFast 8 7 1 st_cert_237 = false := by decide +kernel
theorem cert_237 : scan 8 7 1 st_cert_237 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_237


noncomputable def st_cert_238 : State := S [packed57,packed43,packed11,packed24,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_238 : scanFast 8 7 1 st_cert_238 = false := by decide +kernel
theorem cert_238 : scan 8 7 1 st_cert_238 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_238


noncomputable def st_cert_239 : State := S [packed15,packed8,packed43,packed11,packed24,packed18,packed54,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_239 : scanFast 8 7 1 st_cert_239 = false := by decide +kernel
theorem cert_239 : scan 8 7 1 st_cert_239 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_239


noncomputable def st_cert_240 : State := S [3840#88,packed43,packed11,packed24,packed18,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_240 : scanFast 8 7 1 st_cert_240 = false := by decide +kernel
theorem cert_240 : scan 8 7 1 st_cert_240 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_240


noncomputable def st_cert_241 : State := S [packed46,packed5,packed11,packed24,packed18,packed54,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_241 : scanFast 8 7 1 st_cert_241 = false := by decide +kernel
theorem cert_241 : scan 8 7 1 st_cert_241 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_241


noncomputable def st_cert_242 : State := S [packed28,packed8,packed43,packed11,packed18,packed54,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_242 : scanFast 8 7 1 st_cert_242 = false := by decide +kernel
theorem cert_242 : scan 8 7 1 st_cert_242 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_242


noncomputable def st_cert_243 : State := S [packed22,packed8,packed43,packed11,packed24,packed54,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_243 : scanFast 8 7 1 st_cert_243 = false := by decide +kernel
theorem cert_243 : scan 8 7 1 st_cert_243 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_243


noncomputable def st_cert_244 : State := S [packed9,packed8,packed43,packed11,packed24,packed18,packed54,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_244 : scanFast 8 7 1 st_cert_244 = false := by decide +kernel
theorem cert_244 : scan 8 7 1 st_cert_244 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_244


noncomputable def st_cert_245 : State := S [packed44,14408000370380799#88,packed11,packed24,packed18,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_245 : scanFast 8 7 1 st_cert_245 = false := by decide +kernel
theorem cert_245 : scan 8 7 1 st_cert_245 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_245


noncomputable def st_cert_246 : State := S [packed14,packed8,packed43,packed24,packed18,packed54,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_246 : scanFast 8 7 1 st_cert_246 = false := by decide +kernel
theorem cert_246 : scan 8 7 1 st_cert_246 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_246


noncomputable def st_cert_247 : State := S [packed60,packed43,packed11,packed24,packed18,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_247 : scanFast 8 7 1 st_cert_247 = false := by decide +kernel
theorem cert_247 : scan 8 7 1 st_cert_247 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_247


noncomputable def st_cert_248 : State := S [packed30,packed24,packed43,packed11,packed54,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_248 : scanFast 8 7 1 st_cert_248 = false := by decide +kernel
theorem cert_248 : scan 8 7 1 st_cert_248 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_248


noncomputable def st_cert_249 : State := S [packed30,packed18,packed43,packed11,packed54,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_249 : scanFast 8 7 1 st_cert_249 = false := by decide +kernel
theorem cert_249 : scan 8 7 1 st_cert_249 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_249


noncomputable def st_cert_250 : State := S [packed28,packed24,packed43,packed11,packed18,packed54,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_250 : scanFast 8 7 1 st_cert_250 = false := by decide +kernel
theorem cert_250 : scan 8 7 1 st_cert_250 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_250


noncomputable def st_cert_251 : State := S [packed27,packed24,packed43,packed11,packed18,packed54,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_251 : scanFast 8 7 1 st_cert_251 = false := by decide +kernel
theorem cert_251 : scan 8 7 1 st_cert_251 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_251


noncomputable def st_cert_252 : State := S [packed22,packed18,packed43,packed11,packed24,packed54,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_252 : scanFast 8 7 1 st_cert_252 = false := by decide +kernel
theorem cert_252 : scan 8 7 1 st_cert_252 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_252


noncomputable def st_cert_253 : State := S [packed21,packed18,packed43,packed11,packed24,packed54,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_253 : scanFast 8 7 1 st_cert_253 = false := by decide +kernel
theorem cert_253 : scan 8 7 1 st_cert_253 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_253


noncomputable def st_cert_254 : State := S [packed63,packed5,packed43,packed11,packed24,packed18,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_254 : scanFast 8 7 1 st_cert_254 = false := by decide +kernel
theorem cert_254 : scan 8 7 1 st_cert_254 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_254


noncomputable def st_cert_255 : State := S [packed63,packed54,packed43,packed11,packed24,packed18,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_255 : scanFast 8 7 1 st_cert_255 = false := by decide +kernel
theorem cert_255 : scan 8 7 1 st_cert_255 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_255


noncomputable def st_cert_256 : State := S [packed15,packed5,packed43,packed11,packed24,packed18,packed54,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_256 : scanFast 8 7 1 st_cert_256 = false := by decide +kernel
theorem cert_256 : scan 8 7 1 st_cert_256 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_256


noncomputable def st_cert_257 : State := S [packed6,packed5,packed43,packed11,packed24,packed18,packed54,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_257 : scanFast 8 7 1 st_cert_257 = false := by decide +kernel
theorem cert_257 : scan 8 7 1 st_cert_257 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_257


noncomputable def st_cert_258 : State := S [packed6,14408000370380799#88,packed43,packed11,packed24,packed18,packed54,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_258 : scanFast 8 7 1 st_cert_258 = false := by decide +kernel
theorem cert_258 : scan 8 7 1 st_cert_258 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_258


noncomputable def st_cert_259 : State := S [packed55,14408000370380799#88,packed43,packed11,packed24,packed18,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_259 : scanFast 8 7 1 st_cert_259 = false := by decide +kernel
theorem cert_259 : scan 8 7 1 st_cert_259 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_259


noncomputable def st_cert_260 : State := S [packed12,packed11,packed43,packed24,packed18,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_260 : scanFast 8 7 1 st_cert_260 = false := by decide +kernel
theorem cert_260 : scan 8 7 1 st_cert_260 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_260


noncomputable def st_cert_261 : State := S [packed12,14408000370380799#88,packed43,packed24,packed18,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_261 : scanFast 8 7 1 st_cert_261 = false := by decide +kernel
theorem cert_261 : scan 8 7 1 st_cert_261 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_261


noncomputable def st_cert_262 : State := S [packed25,packed24,packed43,packed11,packed18,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_262 : scanFast 8 7 1 st_cert_262 = false := by decide +kernel
theorem cert_262 : scan 8 7 1 st_cert_262 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_262


noncomputable def st_cert_263 : State := S [packed19,packed18,packed43,packed11,packed24,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_263 : scanFast 8 7 1 st_cert_263 = false := by decide +kernel
theorem cert_263 : scan 8 7 1 st_cert_263 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_263


noncomputable def st_initial_1_887 : State := S [packed43,packed11,packed24,packed18,packed54,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_887 : replayFastWith 8 8 1 [st_cert_232,st_cert_233,st_cert_234,st_cert_235,st_cert_236,st_cert_237,st_cert_238,st_cert_239,st_cert_240,st_cert_241,st_cert_242,st_cert_243,st_cert_244,st_cert_245,st_cert_246,st_cert_247,st_cert_248,st_cert_249,st_cert_250,st_cert_251,st_cert_252,st_cert_253,st_cert_254,st_cert_255,st_cert_256,st_cert_257,st_cert_258,st_cert_259,st_cert_260,st_cert_261,st_cert_262,st_cert_263] [] st_initial_1_887 = false := by decide +kernel
theorem initial_1_887 : scan 9 8 1 st_initial_1_887 = false :=
  (replayFastWith_eq 8 8 1 _ _
    (rejected_cons 8 7 1 st_cert_232 _ cert_232 (rejected_cons 8 7 1 st_cert_233 _ cert_233 (rejected_cons 8 7 1 st_cert_234 _ cert_234 (rejected_cons 8 7 1 st_cert_235 _ cert_235 (rejected_cons 8 7 1 st_cert_236 _ cert_236 (rejected_cons 8 7 1 st_cert_237 _ cert_237 (rejected_cons 8 7 1 st_cert_238 _ cert_238 (rejected_cons 8 7 1 st_cert_239 _ cert_239 (rejected_cons 8 7 1 st_cert_240 _ cert_240 (rejected_cons 8 7 1 st_cert_241 _ cert_241 (rejected_cons 8 7 1 st_cert_242 _ cert_242 (rejected_cons 8 7 1 st_cert_243 _ cert_243 (rejected_cons 8 7 1 st_cert_244 _ cert_244 (rejected_cons 8 7 1 st_cert_245 _ cert_245 (rejected_cons 8 7 1 st_cert_246 _ cert_246 (rejected_cons 8 7 1 st_cert_247 _ cert_247 (rejected_cons 8 7 1 st_cert_248 _ cert_248 (rejected_cons 8 7 1 st_cert_249 _ cert_249 (rejected_cons 8 7 1 st_cert_250 _ cert_250 (rejected_cons 8 7 1 st_cert_251 _ cert_251 (rejected_cons 8 7 1 st_cert_252 _ cert_252 (rejected_cons 8 7 1 st_cert_253 _ cert_253 (rejected_cons 8 7 1 st_cert_254 _ cert_254 (rejected_cons 8 7 1 st_cert_255 _ cert_255 (rejected_cons 8 7 1 st_cert_256 _ cert_256 (rejected_cons 8 7 1 st_cert_257 _ cert_257 (rejected_cons 8 7 1 st_cert_258 _ cert_258 (rejected_cons 8 7 1 st_cert_259 _ cert_259 (rejected_cons 8 7 1 st_cert_260 _ cert_260 (rejected_cons 8 7 1 st_cert_261 _ cert_261 (rejected_cons 8 7 1 st_cert_262 _ cert_262 (rejected_cons 8 7 1 st_cert_263 _ cert_263 (rejected_nil 8 7 1)))))))))))))))))))))))))))))))))
    (rejected_nil 8 8 0) st_initial_1_887).symm.trans piece_initial_1_887


noncomputable def st_cert_265 : State := S [packed30,packed43,packed11,packed54,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_265 : scanFast 8 7 1 st_cert_265 = false := by decide +kernel
theorem cert_265 : scan 8 7 1 st_cert_265 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_265


noncomputable def st_cert_266 : State := S [packed58,packed43,packed11,packed18,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_266 : scanFast 8 7 1 st_cert_266 = false := by decide +kernel
theorem cert_266 : scan 8 7 1 st_cert_266 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_266


noncomputable def st_cert_267 : State := S [packed57,packed43,packed11,packed24,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_267 : scanFast 8 7 1 st_cert_267 = false := by decide +kernel
theorem cert_267 : scan 8 7 1 st_cert_267 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_267


noncomputable def st_cert_268 : State := S [packed46,packed11,packed24,packed18,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_268 : scanFast 8 7 1 st_cert_268 = false := by decide +kernel
theorem cert_268 : scan 8 7 1 st_cert_268 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_268


noncomputable def st_cert_269 : State := S [packed44,packed11,packed24,packed18,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_269 : scanFast 8 7 1 st_cert_269 = false := by decide +kernel
theorem cert_269 : scan 8 7 1 st_cert_269 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_269


noncomputable def st_cert_270 : State := S [packed16,packed2,packed43,packed24,packed18,packed54,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_270 : scanFast 8 7 1 st_cert_270 = false := by decide +kernel
theorem cert_270 : scan 8 7 1 st_cert_270 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_270


noncomputable def st_cert_271 : State := S [packed12,14408000370380799#88,packed43,packed24,packed18,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_271 : scanFast 8 7 1 st_cert_271 = false := by decide +kernel
theorem cert_271 : scan 8 7 1 st_cert_271 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_271


noncomputable def st_cert_272 : State := S [packed3,packed2,packed43,packed11,packed24,packed18,packed54,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_272 : scanFast 8 7 1 st_cert_272 = false := by decide +kernel
theorem cert_272 : scan 8 7 1 st_cert_272 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_272


noncomputable def st_cert_273 : State := S [packed3,14408000370380799#88,packed43,packed11,packed24,packed18,packed54,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_273 : scanFast 8 7 1 st_cert_273 = false := by decide +kernel
theorem cert_273 : scan 8 7 1 st_cert_273 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_273


noncomputable def st_cert_274 : State := S [packed13,packed11,packed43,packed24,packed18,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_274 : scanFast 8 7 1 st_cert_274 = false := by decide +kernel
theorem cert_274 : scan 8 7 1 st_cert_274 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_274


noncomputable def st_cert_275 : State := S [packed30,packed24,packed43,packed11,packed54,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_275 : scanFast 8 7 1 st_cert_275 = false := by decide +kernel
theorem cert_275 : scan 8 7 1 st_cert_275 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_275


noncomputable def st_cert_276 : State := S [packed30,packed18,packed43,packed11,packed54,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_276 : scanFast 8 7 1 st_cert_276 = false := by decide +kernel
theorem cert_276 : scan 8 7 1 st_cert_276 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_276


noncomputable def st_initial_1_891 : State := S [packed43,packed11,packed24,packed18,packed54,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_891 : replayFastWith 8 8 1 [st_cert_265,st_cert_266,st_cert_267,st_cert_268,st_cert_269,st_cert_270,st_cert_271,st_cert_272,st_cert_273,st_cert_274,st_cert_275,st_cert_276] [] st_initial_1_891 = false := by decide +kernel
theorem initial_1_891 : scan 9 8 1 st_initial_1_891 = false :=
  (replayFastWith_eq 8 8 1 _ _
    (rejected_cons 8 7 1 st_cert_265 _ cert_265 (rejected_cons 8 7 1 st_cert_266 _ cert_266 (rejected_cons 8 7 1 st_cert_267 _ cert_267 (rejected_cons 8 7 1 st_cert_268 _ cert_268 (rejected_cons 8 7 1 st_cert_269 _ cert_269 (rejected_cons 8 7 1 st_cert_270 _ cert_270 (rejected_cons 8 7 1 st_cert_271 _ cert_271 (rejected_cons 8 7 1 st_cert_272 _ cert_272 (rejected_cons 8 7 1 st_cert_273 _ cert_273 (rejected_cons 8 7 1 st_cert_274 _ cert_274 (rejected_cons 8 7 1 st_cert_275 _ cert_275 (rejected_cons 8 7 1 st_cert_276 _ cert_276 (rejected_nil 8 7 1)))))))))))))
    (rejected_nil 8 8 0) st_initial_1_891).symm.trans piece_initial_1_891


noncomputable def st_cert_278 : State := S [packed14,packed44,packed24,packed18,packed54,packed2]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_278 : scanFast 7 6 1 st_cert_278 = false := by decide +kernel
theorem cert_278 : scan 7 6 1 st_cert_278 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_278


noncomputable def st_cert_279 : State := S [packed30,packed44,packed11,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_279 : scanFast 7 6 1 st_cert_279 = false := by decide +kernel
theorem cert_279 : scan 7 6 1 st_cert_279 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_279


noncomputable def st_cert_280 : State := S [packed44,packed11,packed24,packed18,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_280 : replayFastWith 7 7 1 [st_cert_278,st_cert_279] [] st_cert_280 = false := by decide +kernel
theorem cert_280 : scan 8 7 1 st_cert_280 = false :=
  (replayFastWith_eq 7 7 1 _ _
    (rejected_cons 7 6 1 st_cert_278 _ cert_278 (rejected_cons 7 6 1 st_cert_279 _ cert_279 (rejected_nil 7 6 1)))
    (rejected_nil 7 7 0) st_cert_280).symm.trans piece_cert_280


noncomputable def st_cert_281 : State := S [packed14,packed43,packed24,packed18,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_281 : scanFast 8 7 1 st_cert_281 = false := by decide +kernel
theorem cert_281 : scan 8 7 1 st_cert_281 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_281


noncomputable def st_cert_282 : State := S [packed30,packed43,packed11,packed54,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_282 : scanFast 8 7 1 st_cert_282 = false := by decide +kernel
theorem cert_282 : scan 8 7 1 st_cert_282 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_282


noncomputable def st_cert_283 : State := S [packed58,packed43,packed11,packed18,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_283 : scanFast 8 7 1 st_cert_283 = false := by decide +kernel
theorem cert_283 : scan 8 7 1 st_cert_283 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_283


noncomputable def st_cert_284 : State := S [packed57,packed43,packed11,packed24,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_284 : scanFast 8 7 1 st_cert_284 = false := by decide +kernel
theorem cert_284 : scan 8 7 1 st_cert_284 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_284


noncomputable def st_cert_285 : State := S [packed28,packed43,packed11,packed18,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_285 : scanFast 8 7 1 st_cert_285 = false := by decide +kernel
theorem cert_285 : scan 8 7 1 st_cert_285 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_285


noncomputable def st_cert_286 : State := S [packed22,packed43,packed11,packed24,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_286 : scanFast 8 7 1 st_cert_286 = false := by decide +kernel
theorem cert_286 : scan 8 7 1 st_cert_286 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_286


noncomputable def st_cert_287 : State := S [packed61,packed54,packed43,packed11,packed24,packed18,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_287 : scanFast 8 7 1 st_cert_287 = false := by decide +kernel
theorem cert_287 : scan 8 7 1 st_cert_287 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_287


noncomputable def st_cert_288 : State := S [240#88,packed11,packed43,packed24,packed18,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_288 : scanFast 8 7 1 st_cert_288 = false := by decide +kernel
theorem cert_288 : scan 8 7 1 st_cert_288 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_288


noncomputable def st_cert_289 : State := S [packed16,packed2,packed43,packed24,packed18,packed54,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_289 : scanFast 8 7 1 st_cert_289 = false := by decide +kernel
theorem cert_289 : scan 8 7 1 st_cert_289 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_289


noncomputable def st_cert_290 : State := S [packed58,packed54,packed43,packed11,packed18,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_290 : scanFast 8 7 1 st_cert_290 = false := by decide +kernel
theorem cert_290 : scan 8 7 1 st_cert_290 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_290


noncomputable def st_cert_291 : State := S [packed57,packed54,packed43,packed11,packed24,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_291 : scanFast 8 7 1 st_cert_291 = false := by decide +kernel
theorem cert_291 : scan 8 7 1 st_cert_291 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_291


noncomputable def st_cert_292 : State := S [packed55,packed54,packed43,packed11,packed24,packed18,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_292 : scanFast 8 7 1 st_cert_292 = false := by decide +kernel
theorem cert_292 : scan 8 7 1 st_cert_292 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_292


noncomputable def st_cert_293 : State := S [packed12,14408000370380799#88,packed43,packed24,packed18,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_293 : scanFast 8 7 1 st_cert_293 = false := by decide +kernel
theorem cert_293 : scan 8 7 1 st_cert_293 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_293


noncomputable def st_cert_294 : State := S [packed60,packed54,packed11,packed24,packed18,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_294 : scanFast 8 7 1 st_cert_294 = false := by decide +kernel
theorem cert_294 : scan 8 7 1 st_cert_294 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_294


noncomputable def st_cert_295 : State := S [packed30,packed24,packed43,packed11,packed54,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_295 : scanFast 8 7 1 st_cert_295 = false := by decide +kernel
theorem cert_295 : scan 8 7 1 st_cert_295 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_295


noncomputable def st_cert_296 : State := S [packed30,packed18,packed43,packed11,packed54,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_296 : scanFast 8 7 1 st_cert_296 = false := by decide +kernel
theorem cert_296 : scan 8 7 1 st_cert_296 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_296


noncomputable def st_cert_297 : State := S [packed14,packed11,packed43,packed24,packed18,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_297 : scanFast 8 7 1 st_cert_297 = false := by decide +kernel
theorem cert_297 : scan 8 7 1 st_cert_297 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_297


noncomputable def st_cert_298 : State := S [packed58,packed24,packed43,packed11,packed18,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_298 : scanFast 8 7 1 st_cert_298 = false := by decide +kernel
theorem cert_298 : scan 8 7 1 st_cert_298 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_298


noncomputable def st_cert_299 : State := S [packed57,packed18,packed43,packed11,packed24,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_299 : scanFast 8 7 1 st_cert_299 = false := by decide +kernel
theorem cert_299 : scan 8 7 1 st_cert_299 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_299


noncomputable def st_cert_300 : State := S [packed26,packed24,packed43,packed11,packed18,packed54,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_300 : scanFast 8 7 1 st_cert_300 = false := by decide +kernel
theorem cert_300 : scan 8 7 1 st_cert_300 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_300


noncomputable def st_cert_301 : State := S [packed20,packed18,packed43,packed11,packed24,packed54,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_301 : scanFast 8 7 1 st_cert_301 = false := by decide +kernel
theorem cert_301 : scan 8 7 1 st_cert_301 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_301


noncomputable def st_cert_302 : State := S [packed10,packed2,packed43,packed11,packed24,packed18,packed54,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_302 : scanFast 8 7 1 st_cert_302 = false := by decide +kernel
theorem cert_302 : scan 8 7 1 st_cert_302 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_302


noncomputable def st_cert_303 : State := S [packed61,packed2,packed43,packed11,packed24,packed18,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_303 : scanFast 8 7 1 st_cert_303 = false := by decide +kernel
theorem cert_303 : scan 8 7 1 st_cert_303 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_303


noncomputable def st_cert_304 : State := S [packed10,packed8,packed43,packed11,packed24,packed18,packed54,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_304 : scanFast 8 7 1 st_cert_304 = false := by decide +kernel
theorem cert_304 : scan 8 7 1 st_cert_304 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_304


noncomputable def st_cert_305 : State := S [packed3,packed2,packed43,packed11,packed24,packed18,packed54,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_305 : scanFast 8 7 1 st_cert_305 = false := by decide +kernel
theorem cert_305 : scan 8 7 1 st_cert_305 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_305


noncomputable def st_cert_306 : State := S [packed3,14408000370380799#88,packed43,packed11,packed24,packed18,packed54,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_306 : scanFast 8 7 1 st_cert_306 = false := by decide +kernel
theorem cert_306 : scan 8 7 1 st_cert_306 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_306


noncomputable def st_cert_307 : State := S [packed9,14408000370380799#88,packed43,packed11,packed24,packed18,packed54,packed2]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_307 : scanFast 8 7 1 st_cert_307 = false := by decide +kernel
theorem cert_307 : scan 8 7 1 st_cert_307 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_307


noncomputable def st_cert_308 : State := S [packed44,packed43,packed11,packed24,packed18,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_308 : scanFast 8 7 1 st_cert_308 = false := by decide +kernel
theorem cert_308 : scan 8 7 1 st_cert_308 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_308


noncomputable def st_cert_309 : State := S [packed44,14408000370380799#88,packed11,packed24,packed18,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_309 : scanFast 8 7 1 st_cert_309 = false := by decide +kernel
theorem cert_309 : scan 8 7 1 st_cert_309 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_309


noncomputable def st_cert_310 : State := S [packed25,packed24,packed43,packed11,packed18,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_310 : scanFast 8 7 1 st_cert_310 = false := by decide +kernel
theorem cert_310 : scan 8 7 1 st_cert_310 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_310


noncomputable def st_cert_311 : State := S [packed19,packed18,packed43,packed11,packed24,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_311 : scanFast 8 7 1 st_cert_311 = false := by decide +kernel
theorem cert_311 : scan 8 7 1 st_cert_311 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_311


noncomputable def st_initial_1_893 : State := S [packed43,packed11,packed24,packed18,packed54,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_893 : replayFastWith 8 8 1 [st_cert_280,st_cert_281,st_cert_282,st_cert_283,st_cert_284,st_cert_285,st_cert_286,st_cert_287,st_cert_288,st_cert_289,st_cert_290,st_cert_291,st_cert_292,st_cert_293,st_cert_294,st_cert_295,st_cert_296,st_cert_297,st_cert_298,st_cert_299,st_cert_300,st_cert_301,st_cert_302,st_cert_303,st_cert_304,st_cert_305,st_cert_306,st_cert_307,st_cert_308,st_cert_309,st_cert_310,st_cert_311] [] st_initial_1_893 = false := by decide +kernel
theorem initial_1_893 : scan 9 8 1 st_initial_1_893 = false :=
  (replayFastWith_eq 8 8 1 _ _
    (rejected_cons 8 7 1 st_cert_280 _ cert_280 (rejected_cons 8 7 1 st_cert_281 _ cert_281 (rejected_cons 8 7 1 st_cert_282 _ cert_282 (rejected_cons 8 7 1 st_cert_283 _ cert_283 (rejected_cons 8 7 1 st_cert_284 _ cert_284 (rejected_cons 8 7 1 st_cert_285 _ cert_285 (rejected_cons 8 7 1 st_cert_286 _ cert_286 (rejected_cons 8 7 1 st_cert_287 _ cert_287 (rejected_cons 8 7 1 st_cert_288 _ cert_288 (rejected_cons 8 7 1 st_cert_289 _ cert_289 (rejected_cons 8 7 1 st_cert_290 _ cert_290 (rejected_cons 8 7 1 st_cert_291 _ cert_291 (rejected_cons 8 7 1 st_cert_292 _ cert_292 (rejected_cons 8 7 1 st_cert_293 _ cert_293 (rejected_cons 8 7 1 st_cert_294 _ cert_294 (rejected_cons 8 7 1 st_cert_295 _ cert_295 (rejected_cons 8 7 1 st_cert_296 _ cert_296 (rejected_cons 8 7 1 st_cert_297 _ cert_297 (rejected_cons 8 7 1 st_cert_298 _ cert_298 (rejected_cons 8 7 1 st_cert_299 _ cert_299 (rejected_cons 8 7 1 st_cert_300 _ cert_300 (rejected_cons 8 7 1 st_cert_301 _ cert_301 (rejected_cons 8 7 1 st_cert_302 _ cert_302 (rejected_cons 8 7 1 st_cert_303 _ cert_303 (rejected_cons 8 7 1 st_cert_304 _ cert_304 (rejected_cons 8 7 1 st_cert_305 _ cert_305 (rejected_cons 8 7 1 st_cert_306 _ cert_306 (rejected_cons 8 7 1 st_cert_307 _ cert_307 (rejected_cons 8 7 1 st_cert_308 _ cert_308 (rejected_cons 8 7 1 st_cert_309 _ cert_309 (rejected_cons 8 7 1 st_cert_310 _ cert_310 (rejected_cons 8 7 1 st_cert_311 _ cert_311 (rejected_nil 8 7 1)))))))))))))))))))))))))))))))))
    (rejected_nil 8 8 0) st_initial_1_893).symm.trans piece_initial_1_893


noncomputable def st_cert_313 : State := S [packed16,packed46,packed24,packed18,packed54,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_313 : scanFast 7 6 1 st_cert_313 = false := by decide +kernel
theorem cert_313 : scan 7 6 1 st_cert_313 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_313


noncomputable def st_cert_314 : State := S [packed30,packed46,packed11,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_314 : scanFast 7 6 1 st_cert_314 = false := by decide +kernel
theorem cert_314 : scan 7 6 1 st_cert_314 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_314


noncomputable def st_cert_315 : State := S [packed28,packed46,packed11,packed18,packed54,packed2]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_315 : scanFast 7 6 1 st_cert_315 = false := by decide +kernel
theorem cert_315 : scan 7 6 1 st_cert_315 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_315


noncomputable def st_cert_316 : State := S [packed22,packed46,packed11,packed24,packed54,packed2]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_316 : scanFast 7 6 1 st_cert_316 = false := by decide +kernel
theorem cert_316 : scan 7 6 1 st_cert_316 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_316


noncomputable def st_cert_317 : State := S [packed58,packed46,packed11,packed18,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_317 : scanFast 7 6 1 st_cert_317 = false := by decide +kernel
theorem cert_317 : scan 7 6 1 st_cert_317 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_317


noncomputable def st_cert_318 : State := S [packed57,packed46,packed11,packed24,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_318 : scanFast 7 6 1 st_cert_318 = false := by decide +kernel
theorem cert_318 : scan 7 6 1 st_cert_318 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_318


noncomputable def st_cert_319 : State := S [packed46,packed11,packed24,packed18,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_319 : replayFastWith 7 7 1 [st_cert_313,st_cert_314,st_cert_315,st_cert_316,st_cert_317,st_cert_318] [] st_cert_319 = false := by decide +kernel
theorem cert_319 : scan 8 7 1 st_cert_319 = false :=
  (replayFastWith_eq 7 7 1 _ _
    (rejected_cons 7 6 1 st_cert_313 _ cert_313 (rejected_cons 7 6 1 st_cert_314 _ cert_314 (rejected_cons 7 6 1 st_cert_315 _ cert_315 (rejected_cons 7 6 1 st_cert_316 _ cert_316 (rejected_cons 7 6 1 st_cert_317 _ cert_317 (rejected_cons 7 6 1 st_cert_318 _ cert_318 (rejected_nil 7 6 1)))))))
    (rejected_nil 7 7 0) st_cert_319).symm.trans piece_cert_319


noncomputable def st_cert_320 : State := S [packed46,packed16,packed24,packed18,packed54,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_320 : scanFast 7 6 1 st_cert_320 = false := by decide +kernel
theorem cert_320 : scan 7 6 1 st_cert_320 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_320


noncomputable def st_cert_321 : State := S [packed30,packed16,packed43,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_321 : scanFast 7 6 1 st_cert_321 = false := by decide +kernel
theorem cert_321 : scan 7 6 1 st_cert_321 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_321


noncomputable def st_cert_322 : State := S [packed58,packed16,packed43,packed18,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_322 : scanFast 7 6 1 st_cert_322 = false := by decide +kernel
theorem cert_322 : scan 7 6 1 st_cert_322 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_322


noncomputable def st_cert_323 : State := S [packed57,packed16,packed43,packed24,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_323 : scanFast 7 6 1 st_cert_323 = false := by decide +kernel
theorem cert_323 : scan 7 6 1 st_cert_323 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_323


noncomputable def st_cert_324 : State := S [packed28,packed16,packed43,packed18,packed54,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_324 : scanFast 7 6 1 st_cert_324 = false := by decide +kernel
theorem cert_324 : scan 7 6 1 st_cert_324 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_324


noncomputable def st_cert_325 : State := S [packed22,packed16,packed43,packed24,packed54,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_325 : scanFast 7 6 1 st_cert_325 = false := by decide +kernel
theorem cert_325 : scan 7 6 1 st_cert_325 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_325


noncomputable def st_cert_326 : State := S [packed16,packed43,packed24,packed18,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_326 : replayFastWith 7 7 1 [st_cert_320,st_cert_321,st_cert_322,st_cert_323,st_cert_324,st_cert_325] [] st_cert_326 = false := by decide +kernel
theorem cert_326 : scan 8 7 1 st_cert_326 = false :=
  (replayFastWith_eq 7 7 1 _ _
    (rejected_cons 7 6 1 st_cert_320 _ cert_320 (rejected_cons 7 6 1 st_cert_321 _ cert_321 (rejected_cons 7 6 1 st_cert_322 _ cert_322 (rejected_cons 7 6 1 st_cert_323 _ cert_323 (rejected_cons 7 6 1 st_cert_324 _ cert_324 (rejected_cons 7 6 1 st_cert_325 _ cert_325 (rejected_nil 7 6 1)))))))
    (rejected_nil 7 7 0) st_cert_326).symm.trans piece_cert_326


noncomputable def st_cert_327 : State := S [packed46,packed30,packed11,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_327 : scanFast 7 6 1 st_cert_327 = false := by decide +kernel
theorem cert_327 : scan 7 6 1 st_cert_327 = false := by
  rw [← scanFast_eq 7]
  exact piece_cert_327


noncomputable def st_cert_328 : State := S [packed30,packed43,packed11,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_328 : replayFastWith 7 7 1 [st_cert_327] [] st_cert_328 = false := by decide +kernel
theorem cert_328 : scan 8 7 1 st_cert_328 = false :=
  (replayFastWith_eq 7 7 1 _ _
    (rejected_cons 7 6 1 st_cert_327 _ cert_327 (rejected_nil 7 6 1))
    (rejected_nil 7 7 0) st_cert_328).symm.trans piece_cert_328


noncomputable def st_cert_329 : State := S [packed58,packed43,packed11,packed18,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_329 : scanFast 8 7 1 st_cert_329 = false := by decide +kernel
theorem cert_329 : scan 8 7 1 st_cert_329 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_329


noncomputable def st_cert_330 : State := S [packed57,packed43,packed11,packed24,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_330 : scanFast 8 7 1 st_cert_330 = false := by decide +kernel
theorem cert_330 : scan 8 7 1 st_cert_330 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_330


noncomputable def st_cert_331 : State := S [packed28,packed43,packed11,packed18,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_331 : scanFast 8 7 1 st_cert_331 = false := by decide +kernel
theorem cert_331 : scan 8 7 1 st_cert_331 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_331


noncomputable def st_cert_332 : State := S [packed22,packed43,packed11,packed24,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_332 : scanFast 8 7 1 st_cert_332 = false := by decide +kernel
theorem cert_332 : scan 8 7 1 st_cert_332 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_332


noncomputable def st_cert_333 : State := S [packed4,packed11,packed43,packed24,packed18,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_333 : scanFast 8 7 1 st_cert_333 = false := by decide +kernel
theorem cert_333 : scan 8 7 1 st_cert_333 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_333


noncomputable def st_cert_334 : State := S [packed1,packed43,packed11,packed24,packed18,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_334 : scanFast 8 7 1 st_cert_334 = false := by decide +kernel
theorem cert_334 : scan 8 7 1 st_cert_334 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_334


noncomputable def st_cert_335 : State := S [packed58,packed54,packed43,packed11,packed18,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_335 : scanFast 8 7 1 st_cert_335 = false := by decide +kernel
theorem cert_335 : scan 8 7 1 st_cert_335 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_335


noncomputable def st_cert_336 : State := S [packed57,packed54,packed43,packed11,packed24,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_336 : scanFast 8 7 1 st_cert_336 = false := by decide +kernel
theorem cert_336 : scan 8 7 1 st_cert_336 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_336


noncomputable def st_cert_337 : State := S [packed28,packed8,packed43,packed11,packed18,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_337 : scanFast 8 7 1 st_cert_337 = false := by decide +kernel
theorem cert_337 : scan 8 7 1 st_cert_337 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_337


noncomputable def st_cert_338 : State := S [packed22,packed8,packed43,packed11,packed24,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_338 : scanFast 8 7 1 st_cert_338 = false := by decide +kernel
theorem cert_338 : scan 8 7 1 st_cert_338 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_338


noncomputable def st_cert_339 : State := S [packed63,packed54,packed43,packed11,packed24,packed18,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_339 : scanFast 8 7 1 st_cert_339 = false := by decide +kernel
theorem cert_339 : scan 8 7 1 st_cert_339 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_339


noncomputable def st_cert_340 : State := S [packed10,packed8,packed43,packed11,packed24,packed18,packed54,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_340 : scanFast 8 7 1 st_cert_340 = false := by decide +kernel
theorem cert_340 : scan 8 7 1 st_cert_340 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_340


noncomputable def st_cert_341 : State := S [packed65,packed54,packed43,packed11,packed24,packed18,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_341 : scanFast 8 7 1 st_cert_341 = false := by decide +kernel
theorem cert_341 : scan 8 7 1 st_cert_341 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_341


noncomputable def st_cert_342 : State := S [packed65,packed8,packed43,packed11,packed24,packed18,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_342 : scanFast 8 7 1 st_cert_342 = false := by decide +kernel
theorem cert_342 : scan 8 7 1 st_cert_342 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_342


noncomputable def st_cert_343 : State := S [packed46,packed43,packed11,packed24,packed18,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_343 : scanFast 8 7 1 st_cert_343 = false := by decide +kernel
theorem cert_343 : scan 8 7 1 st_cert_343 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_343


noncomputable def st_cert_344 : State := S [packed16,packed11,packed43,packed24,packed18,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_344 : scanFast 8 7 1 st_cert_344 = false := by decide +kernel
theorem cert_344 : scan 8 7 1 st_cert_344 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_344


noncomputable def st_cert_345 : State := S [packed30,packed24,packed43,packed11,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_345 : scanFast 8 7 1 st_cert_345 = false := by decide +kernel
theorem cert_345 : scan 8 7 1 st_cert_345 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_345


noncomputable def st_cert_346 : State := S [packed30,packed18,packed43,packed11,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_346 : scanFast 8 7 1 st_cert_346 = false := by decide +kernel
theorem cert_346 : scan 8 7 1 st_cert_346 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_346


noncomputable def st_cert_347 : State := S [packed60,packed54,packed11,packed24,packed18,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_347 : scanFast 8 7 1 st_cert_347 = false := by decide +kernel
theorem cert_347 : scan 8 7 1 st_cert_347 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_347


noncomputable def st_cert_348 : State := S [packed58,packed24,packed43,packed11,packed18,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_348 : scanFast 8 7 1 st_cert_348 = false := by decide +kernel
theorem cert_348 : scan 8 7 1 st_cert_348 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_348


noncomputable def st_cert_349 : State := S [packed57,packed18,packed43,packed11,packed24,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_349 : scanFast 8 7 1 st_cert_349 = false := by decide +kernel
theorem cert_349 : scan 8 7 1 st_cert_349 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_349


noncomputable def st_cert_350 : State := S [packed28,packed24,packed43,packed11,packed18,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_350 : scanFast 8 7 1 st_cert_350 = false := by decide +kernel
theorem cert_350 : scan 8 7 1 st_cert_350 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_350


noncomputable def st_cert_351 : State := S [packed22,packed18,packed43,packed11,packed24,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_351 : scanFast 8 7 1 st_cert_351 = false := by decide +kernel
theorem cert_351 : scan 8 7 1 st_cert_351 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_351


noncomputable def st_cert_352 : State := S [packed14,packed8,packed43,packed24,packed18,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_352 : scanFast 8 7 1 st_cert_352 = false := by decide +kernel
theorem cert_352 : scan 8 7 1 st_cert_352 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_352


noncomputable def st_cert_353 : State := S [packed27,packed24,packed43,packed11,packed18,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_353 : scanFast 8 7 1 st_cert_353 = false := by decide +kernel
theorem cert_353 : scan 8 7 1 st_cert_353 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_353


noncomputable def st_cert_354 : State := S [packed26,packed24,packed43,packed11,packed18,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_354 : scanFast 8 7 1 st_cert_354 = false := by decide +kernel
theorem cert_354 : scan 8 7 1 st_cert_354 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_354


noncomputable def st_cert_355 : State := S [packed21,packed18,packed43,packed11,packed24,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_355 : scanFast 8 7 1 st_cert_355 = false := by decide +kernel
theorem cert_355 : scan 8 7 1 st_cert_355 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_355


noncomputable def st_cert_356 : State := S [packed20,packed18,packed43,packed11,packed24,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_356 : scanFast 8 7 1 st_cert_356 = false := by decide +kernel
theorem cert_356 : scan 8 7 1 st_cert_356 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_356


noncomputable def st_cert_357 : State := S [packed61,packed54,packed43,packed11,packed24,packed18,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_357 : scanFast 8 7 1 st_cert_357 = false := by decide +kernel
theorem cert_357 : scan 8 7 1 st_cert_357 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_357


noncomputable def st_cert_358 : State := S [packed15,packed8,packed43,packed11,packed24,packed18,packed54,packed2]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_358 : scanFast 8 7 1 st_cert_358 = false := by decide +kernel
theorem cert_358 : scan 8 7 1 st_cert_358 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_358


noncomputable def st_cert_359 : State := S [packed50,packed24,packed11,packed18,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_359 : scanFast 8 7 1 st_cert_359 = false := by decide +kernel
theorem cert_359 : scan 8 7 1 st_cert_359 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_359


noncomputable def st_initial_1_894 : State := S [packed43,packed11,packed24,packed18,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_894 : replayFastWith 8 8 1 [st_cert_319,st_cert_326,st_cert_328,st_cert_329,st_cert_330,st_cert_331,st_cert_332,st_cert_333,st_cert_334,st_cert_335,st_cert_336,st_cert_337,st_cert_338,st_cert_339,st_cert_340,st_cert_341,st_cert_342,st_cert_343,st_cert_344,st_cert_345,st_cert_346,st_cert_347,st_cert_348,st_cert_349,st_cert_350,st_cert_351,st_cert_352,st_cert_353,st_cert_354,st_cert_355,st_cert_356,st_cert_357,st_cert_358,st_cert_359] [] st_initial_1_894 = false := by decide +kernel
theorem initial_1_894 : scan 9 8 1 st_initial_1_894 = false :=
  (replayFastWith_eq 8 8 1 _ _
    (rejected_cons 8 7 1 st_cert_319 _ cert_319 (rejected_cons 8 7 1 st_cert_326 _ cert_326 (rejected_cons 8 7 1 st_cert_328 _ cert_328 (rejected_cons 8 7 1 st_cert_329 _ cert_329 (rejected_cons 8 7 1 st_cert_330 _ cert_330 (rejected_cons 8 7 1 st_cert_331 _ cert_331 (rejected_cons 8 7 1 st_cert_332 _ cert_332 (rejected_cons 8 7 1 st_cert_333 _ cert_333 (rejected_cons 8 7 1 st_cert_334 _ cert_334 (rejected_cons 8 7 1 st_cert_335 _ cert_335 (rejected_cons 8 7 1 st_cert_336 _ cert_336 (rejected_cons 8 7 1 st_cert_337 _ cert_337 (rejected_cons 8 7 1 st_cert_338 _ cert_338 (rejected_cons 8 7 1 st_cert_339 _ cert_339 (rejected_cons 8 7 1 st_cert_340 _ cert_340 (rejected_cons 8 7 1 st_cert_341 _ cert_341 (rejected_cons 8 7 1 st_cert_342 _ cert_342 (rejected_cons 8 7 1 st_cert_343 _ cert_343 (rejected_cons 8 7 1 st_cert_344 _ cert_344 (rejected_cons 8 7 1 st_cert_345 _ cert_345 (rejected_cons 8 7 1 st_cert_346 _ cert_346 (rejected_cons 8 7 1 st_cert_347 _ cert_347 (rejected_cons 8 7 1 st_cert_348 _ cert_348 (rejected_cons 8 7 1 st_cert_349 _ cert_349 (rejected_cons 8 7 1 st_cert_350 _ cert_350 (rejected_cons 8 7 1 st_cert_351 _ cert_351 (rejected_cons 8 7 1 st_cert_352 _ cert_352 (rejected_cons 8 7 1 st_cert_353 _ cert_353 (rejected_cons 8 7 1 st_cert_354 _ cert_354 (rejected_cons 8 7 1 st_cert_355 _ cert_355 (rejected_cons 8 7 1 st_cert_356 _ cert_356 (rejected_cons 8 7 1 st_cert_357 _ cert_357 (rejected_cons 8 7 1 st_cert_358 _ cert_358 (rejected_cons 8 7 1 st_cert_359 _ cert_359 (rejected_nil 8 7 1)))))))))))))))))))))))))))))))))))
    (rejected_nil 8 8 0) st_initial_1_894).symm.trans piece_initial_1_894


noncomputable def st_initial_1_895 : State := S [packed43,packed11,packed24,packed18,packed54,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_895 : scanFast 9 8 1 st_initial_1_895 = false := by decide +kernel
theorem initial_1_895 : scan 9 8 1 st_initial_1_895 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_1_895


noncomputable def st_cert_362 : State := S [packed45,packed11,packed34,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_362 : scanFast 8 7 1 st_cert_362 = false := by decide +kernel
theorem cert_362 : scan 8 7 1 st_cert_362 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_362


noncomputable def st_cert_363 : State := S [packed38,packed43,packed11,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_363 : scanFast 8 7 1 st_cert_363 = false := by decide +kernel
theorem cert_363 : scan 8 7 1 st_cert_363 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_363


noncomputable def st_cert_364 : State := S [8321499136#88,packed34,packed43,packed11,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_364 : scanFast 8 7 1 st_cert_364 = false := by decide +kernel
theorem cert_364 : scan 8 7 1 st_cert_364 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_364


noncomputable def st_cert_365 : State := S [packed48,packed11,packed34,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_365 : scanFast 8 7 1 st_cert_365 = false := by decide +kernel
theorem cert_365 : scan 8 7 1 st_cert_365 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_365


noncomputable def st_cert_366 : State := S [packed38,packed34,packed43,packed11,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_366 : scanFast 8 7 1 st_cert_366 = false := by decide +kernel
theorem cert_366 : scan 8 7 1 st_cert_366 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_366


noncomputable def st_cert_367 : State := S [packed12,packed11,packed43,packed34,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_367 : scanFast 8 7 1 st_cert_367 = false := by decide +kernel
theorem cert_367 : scan 8 7 1 st_cert_367 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_367


noncomputable def st_cert_368 : State := S [packed39,packed11,packed43,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_368 : scanFast 8 7 1 st_cert_368 = false := by decide +kernel
theorem cert_368 : scan 8 7 1 st_cert_368 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_368


noncomputable def st_cert_369 : State := S [packed6,14408000370380799#88,packed43,packed11,packed34,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_369 : scanFast 8 7 1 st_cert_369 = false := by decide +kernel
theorem cert_369 : scan 8 7 1 st_cert_369 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_369


noncomputable def st_cert_370 : State := S [packed15,packed8,packed43,packed11,packed34,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_370 : scanFast 8 7 1 st_cert_370 = false := by decide +kernel
theorem cert_370 : scan 8 7 1 st_cert_370 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_370


noncomputable def st_cert_371 : State := S [packed6,packed5,packed43,packed11,packed34,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_371 : scanFast 8 7 1 st_cert_371 = false := by decide +kernel
theorem cert_371 : scan 8 7 1 st_cert_371 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_371


noncomputable def st_cert_372 : State := S [packed15,packed5,packed43,packed11,packed34,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_372 : scanFast 8 7 1 st_cert_372 = false := by decide +kernel
theorem cert_372 : scan 8 7 1 st_cert_372 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_372


noncomputable def st_cert_373 : State := S [packed16,packed11,packed43,packed34,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_373 : scanFast 8 7 1 st_cert_373 = false := by decide +kernel
theorem cert_373 : scan 8 7 1 st_cert_373 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_373


noncomputable def st_cert_374 : State := S [packed39,packed34,packed43,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_374 : scanFast 8 7 1 st_cert_374 = false := by decide +kernel
theorem cert_374 : scan 8 7 1 st_cert_374 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_374


noncomputable def st_cert_375 : State := S [packed3,14408000370380799#88,packed43,packed11,packed34,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_375 : scanFast 8 7 1 st_cert_375 = false := by decide +kernel
theorem cert_375 : scan 8 7 1 st_cert_375 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_375


noncomputable def st_cert_376 : State := S [packed14,packed8,packed43,packed34,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_376 : scanFast 8 7 1 st_cert_376 = false := by decide +kernel
theorem cert_376 : scan 8 7 1 st_cert_376 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_376


noncomputable def st_cert_377 : State := S [packed7,packed5,packed43,packed11,packed34,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_377 : scanFast 8 7 1 st_cert_377 = false := by decide +kernel
theorem cert_377 : scan 8 7 1 st_cert_377 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_377


noncomputable def st_cert_378 : State := S [packed13,packed5,packed43,packed34,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_378 : scanFast 8 7 1 st_cert_378 = false := by decide +kernel
theorem cert_378 : scan 8 7 1 st_cert_378 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_378


noncomputable def st_cert_379 : State := S [packed45,packed43,packed11,packed34,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_379 : scanFast 8 7 1 st_cert_379 = false := by decide +kernel
theorem cert_379 : scan 8 7 1 st_cert_379 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_379


noncomputable def st_cert_380 : State := S [packed9,packed8,packed43,packed11,packed34,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_380 : scanFast 8 7 1 st_cert_380 = false := by decide +kernel
theorem cert_380 : scan 8 7 1 st_cert_380 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_380


noncomputable def st_cert_381 : State := S [packed9,14408000370380799#88,packed43,packed11,packed34,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_381 : scanFast 8 7 1 st_cert_381 = false := by decide +kernel
theorem cert_381 : scan 8 7 1 st_cert_381 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_381


noncomputable def st_cert_382 : State := S [packed38,packed8,packed43,packed11,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_382 : scanFast 8 7 1 st_cert_382 = false := by decide +kernel
theorem cert_382 : scan 8 7 1 st_cert_382 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_382


noncomputable def st_cert_383 : State := S [3840#88,packed43,14408000370380799#88,packed11,packed34,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_383 : scanFast 8 7 1 st_cert_383 = false := by decide +kernel
theorem cert_383 : scan 8 7 1 st_cert_383 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_383


noncomputable def st_cert_384 : State := S [packed3,packed2,packed43,packed11,packed34,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_384 : scanFast 8 7 1 st_cert_384 = false := by decide +kernel
theorem cert_384 : scan 8 7 1 st_cert_384 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_384


noncomputable def st_cert_385 : State := S [240#88,packed11,14408000370380799#88,packed43,packed34,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_385 : scanFast 8 7 1 st_cert_385 = false := by decide +kernel
theorem cert_385 : scan 8 7 1 st_cert_385 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_385


noncomputable def st_cert_386 : State := S [packed48,packed43,packed34,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_386 : scanFast 8 7 1 st_cert_386 = false := by decide +kernel
theorem cert_386 : scan 8 7 1 st_cert_386 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_386


noncomputable def st_cert_387 : State := S [packed7,packed2,packed43,packed11,packed34,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_387 : scanFast 8 7 1 st_cert_387 = false := by decide +kernel
theorem cert_387 : scan 8 7 1 st_cert_387 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_387


noncomputable def st_cert_388 : State := S [126976#88,packed34,packed5,packed43,packed11,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_388 : scanFast 8 7 1 st_cert_388 = false := by decide +kernel
theorem cert_388 : scan 8 7 1 st_cert_388 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_388


noncomputable def st_cert_389 : State := S [packed10,packed8,packed43,packed11,packed34,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_389 : scanFast 8 7 1 st_cert_389 = false := by decide +kernel
theorem cert_389 : scan 8 7 1 st_cert_389 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_389


noncomputable def st_cert_390 : State := S [packed53,packed34,packed11,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_390 : scanFast 8 7 1 st_cert_390 = false := by decide +kernel
theorem cert_390 : scan 8 7 1 st_cert_390 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_390


noncomputable def st_cert_391 : State := S [packed45,packed2,packed11,packed34,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_391 : scanFast 8 7 1 st_cert_391 = false := by decide +kernel
theorem cert_391 : scan 8 7 1 st_cert_391 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_391


noncomputable def st_cert_392 : State := S [packed4,packed11,packed5,packed43,packed34,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_392 : scanFast 8 7 1 st_cert_392 = false := by decide +kernel
theorem cert_392 : scan 8 7 1 st_cert_392 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_392


noncomputable def st_cert_393 : State := S [packed53,packed43,packed11,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_393 : scanFast 8 7 1 st_cert_393 = false := by decide +kernel
theorem cert_393 : scan 8 7 1 st_cert_393 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_393


noncomputable def st_cert_394 : State := S [packed10,packed2,packed43,packed11,packed34,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_394 : scanFast 8 7 1 st_cert_394 = false := by decide +kernel
theorem cert_394 : scan 8 7 1 st_cert_394 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_394


noncomputable def st_cert_395 : State := S [packed37,packed34,packed5,packed43,packed11,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_395 : scanFast 8 7 1 st_cert_395 = false := by decide +kernel
theorem cert_395 : scan 8 7 1 st_cert_395 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_395


noncomputable def st_cert_396 : State := S [packed14,packed11,packed8,packed43,packed34,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_396 : scanFast 8 7 1 st_cert_396 = false := by decide +kernel
theorem cert_396 : scan 8 7 1 st_cert_396 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_396


noncomputable def st_initial_1_911 : State := S [packed43,packed11,packed34,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_911 : replayFastWith 8 8 1 [st_cert_362,st_cert_363,st_cert_364,st_cert_365,st_cert_366,st_cert_367,st_cert_368,st_cert_369,st_cert_370,st_cert_371,st_cert_372,st_cert_373,st_cert_374,st_cert_375,st_cert_376,st_cert_377,st_cert_378,st_cert_379,st_cert_380,st_cert_381,st_cert_382,st_cert_383,st_cert_384,st_cert_385,st_cert_386,st_cert_387,st_cert_388,st_cert_389,st_cert_390,st_cert_391,st_cert_392,st_cert_393,st_cert_394,st_cert_395,st_cert_396] [] st_initial_1_911 = false := by decide +kernel
theorem initial_1_911 : scan 9 8 1 st_initial_1_911 = false :=
  (replayFastWith_eq 8 8 1 _ _
    (rejected_cons 8 7 1 st_cert_362 _ cert_362 (rejected_cons 8 7 1 st_cert_363 _ cert_363 (rejected_cons 8 7 1 st_cert_364 _ cert_364 (rejected_cons 8 7 1 st_cert_365 _ cert_365 (rejected_cons 8 7 1 st_cert_366 _ cert_366 (rejected_cons 8 7 1 st_cert_367 _ cert_367 (rejected_cons 8 7 1 st_cert_368 _ cert_368 (rejected_cons 8 7 1 st_cert_369 _ cert_369 (rejected_cons 8 7 1 st_cert_370 _ cert_370 (rejected_cons 8 7 1 st_cert_371 _ cert_371 (rejected_cons 8 7 1 st_cert_372 _ cert_372 (rejected_cons 8 7 1 st_cert_373 _ cert_373 (rejected_cons 8 7 1 st_cert_374 _ cert_374 (rejected_cons 8 7 1 st_cert_375 _ cert_375 (rejected_cons 8 7 1 st_cert_376 _ cert_376 (rejected_cons 8 7 1 st_cert_377 _ cert_377 (rejected_cons 8 7 1 st_cert_378 _ cert_378 (rejected_cons 8 7 1 st_cert_379 _ cert_379 (rejected_cons 8 7 1 st_cert_380 _ cert_380 (rejected_cons 8 7 1 st_cert_381 _ cert_381 (rejected_cons 8 7 1 st_cert_382 _ cert_382 (rejected_cons 8 7 1 st_cert_383 _ cert_383 (rejected_cons 8 7 1 st_cert_384 _ cert_384 (rejected_cons 8 7 1 st_cert_385 _ cert_385 (rejected_cons 8 7 1 st_cert_386 _ cert_386 (rejected_cons 8 7 1 st_cert_387 _ cert_387 (rejected_cons 8 7 1 st_cert_388 _ cert_388 (rejected_cons 8 7 1 st_cert_389 _ cert_389 (rejected_cons 8 7 1 st_cert_390 _ cert_390 (rejected_cons 8 7 1 st_cert_391 _ cert_391 (rejected_cons 8 7 1 st_cert_392 _ cert_392 (rejected_cons 8 7 1 st_cert_393 _ cert_393 (rejected_cons 8 7 1 st_cert_394 _ cert_394 (rejected_cons 8 7 1 st_cert_395 _ cert_395 (rejected_cons 8 7 1 st_cert_396 _ cert_396 (rejected_nil 8 7 1))))))))))))))))))))))))))))))))))))
    (rejected_nil 8 8 0) st_initial_1_911).symm.trans piece_initial_1_911


noncomputable def st_cert_398 : State := S [packed60,packed11,packed34,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_398 : scanFast 8 7 1 st_cert_398 = false := by decide +kernel
theorem cert_398 : scan 8 7 1 st_cert_398 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_398


noncomputable def st_cert_399 : State := S [3840#88,packed43,packed11,packed34,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_399 : scanFast 8 7 1 st_cert_399 = false := by decide +kernel
theorem cert_399 : scan 8 7 1 st_cert_399 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_399


noncomputable def st_cert_400 : State := S [packed15,packed8,packed43,packed11,packed34,packed54,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_400 : scanFast 8 7 1 st_cert_400 = false := by decide +kernel
theorem cert_400 : scan 8 7 1 st_cert_400 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_400


noncomputable def st_cert_401 : State := S [packed14,packed8,packed43,packed34,packed54,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_401 : scanFast 8 7 1 st_cert_401 = false := by decide +kernel
theorem cert_401 : scan 8 7 1 st_cert_401 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_401


noncomputable def st_cert_402 : State := S [packed60,packed43,packed11,packed34,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_402 : scanFast 8 7 1 st_cert_402 = false := by decide +kernel
theorem cert_402 : scan 8 7 1 st_cert_402 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_402


noncomputable def st_cert_403 : State := S [packed12,packed11,packed43,packed34,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_403 : scanFast 8 7 1 st_cert_403 = false := by decide +kernel
theorem cert_403 : scan 8 7 1 st_cert_403 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_403


noncomputable def st_cert_404 : State := S [packed15,packed5,packed43,packed11,packed34,packed54,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_404 : scanFast 8 7 1 st_cert_404 = false := by decide +kernel
theorem cert_404 : scan 8 7 1 st_cert_404 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_404


noncomputable def st_cert_405 : State := S [packed35,packed34,packed43,packed11,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_405 : scanFast 8 7 1 st_cert_405 = false := by decide +kernel
theorem cert_405 : scan 8 7 1 st_cert_405 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_405


noncomputable def st_cert_406 : State := S [packed38,packed8,packed43,packed11,packed54,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_406 : scanFast 8 7 1 st_cert_406 = false := by decide +kernel
theorem cert_406 : scan 8 7 1 st_cert_406 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_406


noncomputable def st_cert_407 : State := S [packed48,packed11,packed34,packed54,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_407 : scanFast 8 7 1 st_cert_407 = false := by decide +kernel
theorem cert_407 : scan 8 7 1 st_cert_407 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_407


noncomputable def st_cert_408 : State := S [packed37,packed34,packed43,packed11,packed54,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_408 : scanFast 8 7 1 st_cert_408 = false := by decide +kernel
theorem cert_408 : scan 8 7 1 st_cert_408 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_408


noncomputable def st_cert_409 : State := S [packed33,packed34,packed43,packed11,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_409 : scanFast 8 7 1 st_cert_409 = false := by decide +kernel
theorem cert_409 : scan 8 7 1 st_cert_409 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_409


noncomputable def st_cert_410 : State := S [packed39,packed11,packed43,packed54,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_410 : scanFast 8 7 1 st_cert_410 = false := by decide +kernel
theorem cert_410 : scan 8 7 1 st_cert_410 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_410


noncomputable def st_cert_411 : State := S [packed53,packed34,packed11,packed54,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_411 : scanFast 8 7 1 st_cert_411 = false := by decide +kernel
theorem cert_411 : scan 8 7 1 st_cert_411 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_411


noncomputable def st_cert_412 : State := S [packed9,packed8,packed43,packed11,packed34,packed54,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_412 : scanFast 8 7 1 st_cert_412 = false := by decide +kernel
theorem cert_412 : scan 8 7 1 st_cert_412 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_412


noncomputable def st_cert_413 : State := S [packed39,packed34,packed43,packed54,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_413 : scanFast 8 7 1 st_cert_413 = false := by decide +kernel
theorem cert_413 : scan 8 7 1 st_cert_413 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_413


noncomputable def st_cert_414 : State := S [packed13,packed5,packed43,packed34,packed54,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_414 : scanFast 8 7 1 st_cert_414 = false := by decide +kernel
theorem cert_414 : scan 8 7 1 st_cert_414 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_414


noncomputable def st_cert_415 : State := S [packed6,packed5,packed43,packed11,packed34,packed54,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_415 : scanFast 8 7 1 st_cert_415 = false := by decide +kernel
theorem cert_415 : scan 8 7 1 st_cert_415 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_415


noncomputable def st_cert_416 : State := S [packed53,packed43,packed11,packed54,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_416 : scanFast 8 7 1 st_cert_416 = false := by decide +kernel
theorem cert_416 : scan 8 7 1 st_cert_416 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_416


noncomputable def st_cert_417 : State := S [packed67,packed11,packed43,packed34,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_417 : scanFast 8 7 1 st_cert_417 = false := by decide +kernel
theorem cert_417 : scan 8 7 1 st_cert_417 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_417


noncomputable def st_cert_418 : State := S [packed65,packed8,packed43,packed11,packed34,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_418 : scanFast 8 7 1 st_cert_418 = false := by decide +kernel
theorem cert_418 : scan 8 7 1 st_cert_418 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_418


noncomputable def st_cert_419 : State := S [packed65,packed54,packed43,packed11,packed34,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_419 : scanFast 8 7 1 st_cert_419 = false := by decide +kernel
theorem cert_419 : scan 8 7 1 st_cert_419 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_419


noncomputable def st_cert_420 : State := S [packed6,14408000370380799#88,packed43,packed11,packed34,packed54,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_420 : scanFast 8 7 1 st_cert_420 = false := by decide +kernel
theorem cert_420 : scan 8 7 1 st_cert_420 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_420


noncomputable def st_cert_421 : State := S [packed56,packed54,packed43,packed11,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_421 : scanFast 8 7 1 st_cert_421 = false := by decide +kernel
theorem cert_421 : scan 8 7 1 st_cert_421 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_421


noncomputable def st_cert_422 : State := S [packed9,14408000370380799#88,packed43,packed11,packed34,packed54,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_422 : scanFast 8 7 1 st_cert_422 = false := by decide +kernel
theorem cert_422 : scan 8 7 1 st_cert_422 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_422


noncomputable def st_cert_423 : State := S [packed63,packed5,packed43,packed11,packed34,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_423 : scanFast 8 7 1 st_cert_423 = false := by decide +kernel
theorem cert_423 : scan 8 7 1 st_cert_423 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_423


noncomputable def st_cert_424 : State := S [packed63,packed54,packed43,packed11,packed34,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_424 : scanFast 8 7 1 st_cert_424 = false := by decide +kernel
theorem cert_424 : scan 8 7 1 st_cert_424 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_424


noncomputable def st_cert_425 : State := S [packed48,packed43,packed34,packed54,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_425 : scanFast 8 7 1 st_cert_425 = false := by decide +kernel
theorem cert_425 : scan 8 7 1 st_cert_425 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_425


noncomputable def st_cert_426 : State := S [packed55,packed54,packed43,packed11,packed34,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_426 : scanFast 8 7 1 st_cert_426 = false := by decide +kernel
theorem cert_426 : scan 8 7 1 st_cert_426 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_426


noncomputable def st_cert_427 : State := S [packed60,packed54,packed11,packed34,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_427 : scanFast 8 7 1 st_cert_427 = false := by decide +kernel
theorem cert_427 : scan 8 7 1 st_cert_427 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_427


noncomputable def st_cert_428 : State := S [packed55,14408000370380799#88,packed43,packed11,packed34,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_428 : scanFast 8 7 1 st_cert_428 = false := by decide +kernel
theorem cert_428 : scan 8 7 1 st_cert_428 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_428


noncomputable def st_initial_1_919 : State := S [packed43,packed11,packed34,packed54,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_919 : replayFastWith 8 8 1 [st_cert_398,st_cert_399,st_cert_400,st_cert_401,st_cert_402,st_cert_403,st_cert_404,st_cert_405,st_cert_406,st_cert_407,st_cert_408,st_cert_409,st_cert_410,st_cert_411,st_cert_412,st_cert_413,st_cert_414,st_cert_415,st_cert_416,st_cert_417,st_cert_418,st_cert_419,st_cert_420,st_cert_421,st_cert_422,st_cert_423,st_cert_424,st_cert_425,st_cert_426,st_cert_427,st_cert_428] [] st_initial_1_919 = false := by decide +kernel
theorem initial_1_919 : scan 9 8 1 st_initial_1_919 = false :=
  (replayFastWith_eq 8 8 1 _ _
    (rejected_cons 8 7 1 st_cert_398 _ cert_398 (rejected_cons 8 7 1 st_cert_399 _ cert_399 (rejected_cons 8 7 1 st_cert_400 _ cert_400 (rejected_cons 8 7 1 st_cert_401 _ cert_401 (rejected_cons 8 7 1 st_cert_402 _ cert_402 (rejected_cons 8 7 1 st_cert_403 _ cert_403 (rejected_cons 8 7 1 st_cert_404 _ cert_404 (rejected_cons 8 7 1 st_cert_405 _ cert_405 (rejected_cons 8 7 1 st_cert_406 _ cert_406 (rejected_cons 8 7 1 st_cert_407 _ cert_407 (rejected_cons 8 7 1 st_cert_408 _ cert_408 (rejected_cons 8 7 1 st_cert_409 _ cert_409 (rejected_cons 8 7 1 st_cert_410 _ cert_410 (rejected_cons 8 7 1 st_cert_411 _ cert_411 (rejected_cons 8 7 1 st_cert_412 _ cert_412 (rejected_cons 8 7 1 st_cert_413 _ cert_413 (rejected_cons 8 7 1 st_cert_414 _ cert_414 (rejected_cons 8 7 1 st_cert_415 _ cert_415 (rejected_cons 8 7 1 st_cert_416 _ cert_416 (rejected_cons 8 7 1 st_cert_417 _ cert_417 (rejected_cons 8 7 1 st_cert_418 _ cert_418 (rejected_cons 8 7 1 st_cert_419 _ cert_419 (rejected_cons 8 7 1 st_cert_420 _ cert_420 (rejected_cons 8 7 1 st_cert_421 _ cert_421 (rejected_cons 8 7 1 st_cert_422 _ cert_422 (rejected_cons 8 7 1 st_cert_423 _ cert_423 (rejected_cons 8 7 1 st_cert_424 _ cert_424 (rejected_cons 8 7 1 st_cert_425 _ cert_425 (rejected_cons 8 7 1 st_cert_426 _ cert_426 (rejected_cons 8 7 1 st_cert_427 _ cert_427 (rejected_cons 8 7 1 st_cert_428 _ cert_428 (rejected_nil 8 7 1))))))))))))))))))))))))))))))))
    (rejected_nil 8 8 0) st_initial_1_919).symm.trans piece_initial_1_919


noncomputable def st_cert_430 : State := S [packed13,packed43,packed34,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_430 : scanFast 8 7 1 st_cert_430 = false := by decide +kernel
theorem cert_430 : scan 8 7 1 st_cert_430 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_430


noncomputable def st_cert_431 : State := S [packed56,packed43,packed11,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_431 : scanFast 8 7 1 st_cert_431 = false := by decide +kernel
theorem cert_431 : scan 8 7 1 st_cert_431 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_431


noncomputable def st_cert_432 : State := S [126976#88,packed34,packed43,packed11,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_432 : scanFast 8 7 1 st_cert_432 = false := by decide +kernel
theorem cert_432 : scan 8 7 1 st_cert_432 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_432


noncomputable def st_cert_433 : State := S [packed48,packed43,packed34,packed54,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_433 : scanFast 8 7 1 st_cert_433 = false := by decide +kernel
theorem cert_433 : scan 8 7 1 st_cert_433 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_433


noncomputable def st_cert_434 : State := S [packed56,packed34,packed43,packed11,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_434 : scanFast 8 7 1 st_cert_434 = false := by decide +kernel
theorem cert_434 : scan 8 7 1 st_cert_434 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_434


noncomputable def st_cert_435 : State := S [packed44,packed43,packed11,packed34,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_435 : scanFast 8 7 1 st_cert_435 = false := by decide +kernel
theorem cert_435 : scan 8 7 1 st_cert_435 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_435


noncomputable def st_cert_436 : State := S [packed53,packed43,packed11,packed54,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_436 : scanFast 8 7 1 st_cert_436 = false := by decide +kernel
theorem cert_436 : scan 8 7 1 st_cert_436 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_436


noncomputable def st_cert_437 : State := S [packed3,14408000370380799#88,packed43,packed11,packed34,packed54,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_437 : scanFast 8 7 1 st_cert_437 = false := by decide +kernel
theorem cert_437 : scan 8 7 1 st_cert_437 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_437


noncomputable def st_cert_438 : State := S [packed61,packed54,packed43,packed11,packed34,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_438 : scanFast 8 7 1 st_cert_438 = false := by decide +kernel
theorem cert_438 : scan 8 7 1 st_cert_438 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_438


noncomputable def st_cert_439 : State := S [packed3,packed2,packed43,packed11,packed34,packed54,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_439 : scanFast 8 7 1 st_cert_439 = false := by decide +kernel
theorem cert_439 : scan 8 7 1 st_cert_439 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_439


noncomputable def st_cert_440 : State := S [packed61,packed2,packed43,packed11,packed34,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_440 : scanFast 8 7 1 st_cert_440 = false := by decide +kernel
theorem cert_440 : scan 8 7 1 st_cert_440 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_440


noncomputable def st_cert_441 : State := S [packed46,packed43,packed11,packed34,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_441 : scanFast 8 7 1 st_cert_441 = false := by decide +kernel
theorem cert_441 : scan 8 7 1 st_cert_441 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_441


noncomputable def st_cert_442 : State := S [packed53,packed34,packed11,packed54,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_442 : scanFast 8 7 1 st_cert_442 = false := by decide +kernel
theorem cert_442 : scan 8 7 1 st_cert_442 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_442


noncomputable def st_cert_443 : State := S [packed6,14408000370380799#88,packed43,packed11,packed34,packed54,packed2]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_443 : scanFast 8 7 1 st_cert_443 = false := by decide +kernel
theorem cert_443 : scan 8 7 1 st_cert_443 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_443


noncomputable def st_cert_444 : State := S [packed60,packed54,packed11,packed34,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_444 : scanFast 8 7 1 st_cert_444 = false := by decide +kernel
theorem cert_444 : scan 8 7 1 st_cert_444 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_444


noncomputable def st_cert_445 : State := S [packed7,packed2,packed43,packed11,packed34,packed54,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_445 : scanFast 8 7 1 st_cert_445 = false := by decide +kernel
theorem cert_445 : scan 8 7 1 st_cert_445 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_445


noncomputable def st_cert_446 : State := S [packed45,packed2,packed11,packed34,packed54,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_446 : scanFast 8 7 1 st_cert_446 = false := by decide +kernel
theorem cert_446 : scan 8 7 1 st_cert_446 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_446


noncomputable def st_cert_447 : State := S [packed13,packed11,packed43,packed34,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_447 : scanFast 8 7 1 st_cert_447 = false := by decide +kernel
theorem cert_447 : scan 8 7 1 st_cert_447 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_447


noncomputable def st_cert_448 : State := S [packed55,packed54,packed43,packed11,packed34,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_448 : scanFast 8 7 1 st_cert_448 = false := by decide +kernel
theorem cert_448 : scan 8 7 1 st_cert_448 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_448


noncomputable def st_cert_449 : State := S [packed55,14408000370380799#88,packed43,packed11,packed34,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_449 : scanFast 8 7 1 st_cert_449 = false := by decide +kernel
theorem cert_449 : scan 8 7 1 st_cert_449 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_449


noncomputable def st_cert_450 : State := S [packed56,packed54,packed43,packed11,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_450 : scanFast 8 7 1 st_cert_450 = false := by decide +kernel
theorem cert_450 : scan 8 7 1 st_cert_450 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_450


noncomputable def st_cert_451 : State := S [240#88,packed11,14408000370380799#88,packed43,packed34,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_451 : scanFast 8 7 1 st_cert_451 = false := by decide +kernel
theorem cert_451 : scan 8 7 1 st_cert_451 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_451


noncomputable def st_cert_452 : State := S [packed6,packed5,packed43,packed11,packed34,packed54,packed2]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_452 : scanFast 8 7 1 st_cert_452 = false := by decide +kernel
theorem cert_452 : scan 8 7 1 st_cert_452 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_452


noncomputable def st_cert_453 : State := S [3840#88,packed43,14408000370380799#88,packed11,packed34,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_453 : scanFast 8 7 1 st_cert_453 = false := by decide +kernel
theorem cert_453 : scan 8 7 1 st_cert_453 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_453


noncomputable def st_cert_454 : State := S [packed48,packed11,packed34,packed54,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_454 : scanFast 8 7 1 st_cert_454 = false := by decide +kernel
theorem cert_454 : scan 8 7 1 st_cert_454 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_454


noncomputable def st_cert_455 : State := S [packed7,packed5,packed43,packed11,packed34,packed54,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_455 : scanFast 8 7 1 st_cert_455 = false := by decide +kernel
theorem cert_455 : scan 8 7 1 st_cert_455 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_455


noncomputable def st_cert_456 : State := S [8321499136#88,packed34,packed2,packed43,packed11,packed54,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_456 : scanFast 8 7 1 st_cert_456 = false := by decide +kernel
theorem cert_456 : scan 8 7 1 st_cert_456 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_456


noncomputable def st_cert_457 : State := S [packed63,packed54,packed43,packed11,packed34,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_457 : scanFast 8 7 1 st_cert_457 = false := by decide +kernel
theorem cert_457 : scan 8 7 1 st_cert_457 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_457


noncomputable def st_cert_458 : State := S [packed39,packed34,packed43,packed54,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_458 : scanFast 8 7 1 st_cert_458 = false := by decide +kernel
theorem cert_458 : scan 8 7 1 st_cert_458 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_458


noncomputable def st_cert_459 : State := S [packed13,packed5,packed43,packed34,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_459 : scanFast 8 7 1 st_cert_459 = false := by decide +kernel
theorem cert_459 : scan 8 7 1 st_cert_459 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_459


noncomputable def st_cert_460 : State := S [packed1,packed43,packed2,packed11,packed34,packed54,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_460 : scanFast 8 7 1 st_cert_460 = false := by decide +kernel
theorem cert_460 : scan 8 7 1 st_cert_460 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_460


noncomputable def st_cert_461 : State := S [packed39,packed11,packed43,packed54,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_461 : scanFast 8 7 1 st_cert_461 = false := by decide +kernel
theorem cert_461 : scan 8 7 1 st_cert_461 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_461


noncomputable def st_cert_462 : State := S [packed63,packed5,packed43,packed11,packed34,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_462 : scanFast 8 7 1 st_cert_462 = false := by decide +kernel
theorem cert_462 : scan 8 7 1 st_cert_462 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_462


noncomputable def st_cert_463 : State := S [packed36,packed34,packed2,packed43,packed11,packed54,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_463 : scanFast 8 7 1 st_cert_463 = false := by decide +kernel
theorem cert_463 : scan 8 7 1 st_cert_463 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_463


noncomputable def st_cert_464 : State := S [packed60,packed43,packed54,packed11,packed34,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_464 : scanFast 8 7 1 st_cert_464 = false := by decide +kernel
theorem cert_464 : scan 8 7 1 st_cert_464 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_464


noncomputable def st_initial_1_923 : State := S [packed43,packed11,packed34,packed54,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_923 : replayFastWith 8 8 1 [st_cert_430,st_cert_431,st_cert_432,st_cert_433,st_cert_434,st_cert_435,st_cert_436,st_cert_437,st_cert_438,st_cert_439,st_cert_440,st_cert_441,st_cert_442,st_cert_443,st_cert_444,st_cert_445,st_cert_446,st_cert_447,st_cert_448,st_cert_449,st_cert_450,st_cert_451,st_cert_452,st_cert_453,st_cert_454,st_cert_455,st_cert_456,st_cert_457,st_cert_458,st_cert_459,st_cert_460,st_cert_461,st_cert_462,st_cert_463,st_cert_464] [] st_initial_1_923 = false := by decide +kernel
theorem initial_1_923 : scan 9 8 1 st_initial_1_923 = false :=
  (replayFastWith_eq 8 8 1 _ _
    (rejected_cons 8 7 1 st_cert_430 _ cert_430 (rejected_cons 8 7 1 st_cert_431 _ cert_431 (rejected_cons 8 7 1 st_cert_432 _ cert_432 (rejected_cons 8 7 1 st_cert_433 _ cert_433 (rejected_cons 8 7 1 st_cert_434 _ cert_434 (rejected_cons 8 7 1 st_cert_435 _ cert_435 (rejected_cons 8 7 1 st_cert_436 _ cert_436 (rejected_cons 8 7 1 st_cert_437 _ cert_437 (rejected_cons 8 7 1 st_cert_438 _ cert_438 (rejected_cons 8 7 1 st_cert_439 _ cert_439 (rejected_cons 8 7 1 st_cert_440 _ cert_440 (rejected_cons 8 7 1 st_cert_441 _ cert_441 (rejected_cons 8 7 1 st_cert_442 _ cert_442 (rejected_cons 8 7 1 st_cert_443 _ cert_443 (rejected_cons 8 7 1 st_cert_444 _ cert_444 (rejected_cons 8 7 1 st_cert_445 _ cert_445 (rejected_cons 8 7 1 st_cert_446 _ cert_446 (rejected_cons 8 7 1 st_cert_447 _ cert_447 (rejected_cons 8 7 1 st_cert_448 _ cert_448 (rejected_cons 8 7 1 st_cert_449 _ cert_449 (rejected_cons 8 7 1 st_cert_450 _ cert_450 (rejected_cons 8 7 1 st_cert_451 _ cert_451 (rejected_cons 8 7 1 st_cert_452 _ cert_452 (rejected_cons 8 7 1 st_cert_453 _ cert_453 (rejected_cons 8 7 1 st_cert_454 _ cert_454 (rejected_cons 8 7 1 st_cert_455 _ cert_455 (rejected_cons 8 7 1 st_cert_456 _ cert_456 (rejected_cons 8 7 1 st_cert_457 _ cert_457 (rejected_cons 8 7 1 st_cert_458 _ cert_458 (rejected_cons 8 7 1 st_cert_459 _ cert_459 (rejected_cons 8 7 1 st_cert_460 _ cert_460 (rejected_cons 8 7 1 st_cert_461 _ cert_461 (rejected_cons 8 7 1 st_cert_462 _ cert_462 (rejected_cons 8 7 1 st_cert_463 _ cert_463 (rejected_cons 8 7 1 st_cert_464 _ cert_464 (rejected_nil 8 7 1))))))))))))))))))))))))))))))))))))
    (rejected_nil 8 8 0) st_initial_1_923).symm.trans piece_initial_1_923


noncomputable def st_cert_466 : State := S [packed14,packed43,packed34,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_466 : scanFast 8 7 1 st_cert_466 = false := by decide +kernel
theorem cert_466 : scan 8 7 1 st_cert_466 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_466


noncomputable def st_cert_467 : State := S [240#88,packed11,packed43,packed34,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_467 : scanFast 8 7 1 st_cert_467 = false := by decide +kernel
theorem cert_467 : scan 8 7 1 st_cert_467 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_467


noncomputable def st_cert_468 : State := S [packed61,packed54,packed43,packed11,packed34,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_468 : scanFast 8 7 1 st_cert_468 = false := by decide +kernel
theorem cert_468 : scan 8 7 1 st_cert_468 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_468


noncomputable def st_cert_469 : State := S [packed60,packed54,packed11,packed34,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_469 : scanFast 8 7 1 st_cert_469 = false := by decide +kernel
theorem cert_469 : scan 8 7 1 st_cert_469 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_469


noncomputable def st_cert_470 : State := S [packed14,packed11,packed43,packed34,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_470 : scanFast 8 7 1 st_cert_470 = false := by decide +kernel
theorem cert_470 : scan 8 7 1 st_cert_470 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_470


noncomputable def st_cert_471 : State := S [packed44,packed43,packed11,packed34,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_471 : scanFast 8 7 1 st_cert_471 = false := by decide +kernel
theorem cert_471 : scan 8 7 1 st_cert_471 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_471


noncomputable def st_cert_472 : State := S [packed61,packed2,packed43,packed11,packed34,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_472 : scanFast 8 7 1 st_cert_472 = false := by decide +kernel
theorem cert_472 : scan 8 7 1 st_cert_472 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_472


noncomputable def st_cert_473 : State := S [packed35,packed34,packed43,packed11,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_473 : scanFast 8 7 1 st_cert_473 = false := by decide +kernel
theorem cert_473 : scan 8 7 1 st_cert_473 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_473


noncomputable def st_cert_474 : State := S [packed56,packed54,packed43,packed11,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_474 : scanFast 8 7 1 st_cert_474 = false := by decide +kernel
theorem cert_474 : scan 8 7 1 st_cert_474 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_474


noncomputable def st_cert_475 : State := S [packed48,packed43,packed34,packed54,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_475 : scanFast 8 7 1 st_cert_475 = false := by decide +kernel
theorem cert_475 : scan 8 7 1 st_cert_475 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_475


noncomputable def st_cert_476 : State := S [packed36,packed34,packed43,packed11,packed54,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_476 : scanFast 8 7 1 st_cert_476 = false := by decide +kernel
theorem cert_476 : scan 8 7 1 st_cert_476 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_476


noncomputable def st_cert_477 : State := S [packed0,packed34,packed43,packed11,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_477 : scanFast 8 7 1 st_cert_477 = false := by decide +kernel
theorem cert_477 : scan 8 7 1 st_cert_477 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_477


noncomputable def st_cert_478 : State := S [packed53,packed43,packed11,packed54,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_478 : scanFast 8 7 1 st_cert_478 = false := by decide +kernel
theorem cert_478 : scan 8 7 1 st_cert_478 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_478


noncomputable def st_cert_479 : State := S [packed39,packed34,packed43,packed54,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_479 : scanFast 8 7 1 st_cert_479 = false := by decide +kernel
theorem cert_479 : scan 8 7 1 st_cert_479 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_479


noncomputable def st_cert_480 : State := S [packed55,packed54,packed43,packed11,packed34,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_480 : scanFast 8 7 1 st_cert_480 = false := by decide +kernel
theorem cert_480 : scan 8 7 1 st_cert_480 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_480


noncomputable def st_cert_481 : State := S [packed53,packed34,packed11,packed54,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_481 : scanFast 8 7 1 st_cert_481 = false := by decide +kernel
theorem cert_481 : scan 8 7 1 st_cert_481 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_481


noncomputable def st_cert_482 : State := S [packed45,packed2,packed11,packed34,packed54,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_482 : scanFast 8 7 1 st_cert_482 = false := by decide +kernel
theorem cert_482 : scan 8 7 1 st_cert_482 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_482


noncomputable def st_cert_483 : State := S [packed3,packed2,packed43,packed11,packed34,packed54,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_483 : scanFast 8 7 1 st_cert_483 = false := by decide +kernel
theorem cert_483 : scan 8 7 1 st_cert_483 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_483


noncomputable def st_cert_484 : State := S [packed39,packed11,packed43,packed54,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_484 : scanFast 8 7 1 st_cert_484 = false := by decide +kernel
theorem cert_484 : scan 8 7 1 st_cert_484 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_484


noncomputable def st_cert_485 : State := S [packed47,packed43,packed11,packed34,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_485 : scanFast 8 7 1 st_cert_485 = false := by decide +kernel
theorem cert_485 : scan 8 7 1 st_cert_485 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_485


noncomputable def st_cert_486 : State := S [packed65,packed54,packed43,packed11,packed34,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_486 : scanFast 8 7 1 st_cert_486 = false := by decide +kernel
theorem cert_486 : scan 8 7 1 st_cert_486 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_486


noncomputable def st_cert_487 : State := S [packed65,packed8,packed43,packed11,packed34,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_487 : scanFast 8 7 1 st_cert_487 = false := by decide +kernel
theorem cert_487 : scan 8 7 1 st_cert_487 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_487


noncomputable def st_cert_488 : State := S [packed3,14408000370380799#88,packed43,packed11,packed34,packed54,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_488 : scanFast 8 7 1 st_cert_488 = false := by decide +kernel
theorem cert_488 : scan 8 7 1 st_cert_488 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_488


noncomputable def st_cert_489 : State := S [packed38,packed8,packed43,packed11,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_489 : scanFast 8 7 1 st_cert_489 = false := by decide +kernel
theorem cert_489 : scan 8 7 1 st_cert_489 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_489


noncomputable def st_cert_490 : State := S [packed55,14408000370380799#88,packed43,packed11,packed34,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_490 : scanFast 8 7 1 st_cert_490 = false := by decide +kernel
theorem cert_490 : scan 8 7 1 st_cert_490 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_490


noncomputable def st_cert_491 : State := S [packed10,packed2,packed43,packed11,packed34,packed54,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_491 : scanFast 8 7 1 st_cert_491 = false := by decide +kernel
theorem cert_491 : scan 8 7 1 st_cert_491 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_491


noncomputable def st_cert_492 : State := S [packed10,packed8,packed43,packed11,packed34,packed54,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_492 : scanFast 8 7 1 st_cert_492 = false := by decide +kernel
theorem cert_492 : scan 8 7 1 st_cert_492 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_492


noncomputable def st_cert_493 : State := S [packed48,packed11,packed34,packed54,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_493 : scanFast 8 7 1 st_cert_493 = false := by decide +kernel
theorem cert_493 : scan 8 7 1 st_cert_493 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_493


noncomputable def st_cert_494 : State := S [packed9,packed8,packed43,packed11,packed34,packed54,packed2]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_494 : scanFast 8 7 1 st_cert_494 = false := by decide +kernel
theorem cert_494 : scan 8 7 1 st_cert_494 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_494


noncomputable def st_cert_495 : State := S [packed14,packed8,packed43,packed34,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_495 : scanFast 8 7 1 st_cert_495 = false := by decide +kernel
theorem cert_495 : scan 8 7 1 st_cert_495 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_495


noncomputable def st_cert_496 : State := S [packed9,14408000370380799#88,packed43,packed11,packed34,packed54,packed2]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_496 : scanFast 8 7 1 st_cert_496 = false := by decide +kernel
theorem cert_496 : scan 8 7 1 st_cert_496 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_496


noncomputable def st_initial_1_925 : State := S [packed43,packed11,packed34,packed54,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_925 : replayFastWith 8 8 1 [st_cert_466,st_cert_467,st_cert_468,st_cert_469,st_cert_470,st_cert_471,st_cert_472,st_cert_473,st_cert_474,st_cert_475,st_cert_476,st_cert_477,st_cert_478,st_cert_479,st_cert_480,st_cert_481,st_cert_482,st_cert_483,st_cert_484,st_cert_485,st_cert_486,st_cert_487,st_cert_488,st_cert_489,st_cert_490,st_cert_491,st_cert_492,st_cert_493,st_cert_494,st_cert_495,st_cert_496] [] st_initial_1_925 = false := by decide +kernel
theorem initial_1_925 : scan 9 8 1 st_initial_1_925 = false :=
  (replayFastWith_eq 8 8 1 _ _
    (rejected_cons 8 7 1 st_cert_466 _ cert_466 (rejected_cons 8 7 1 st_cert_467 _ cert_467 (rejected_cons 8 7 1 st_cert_468 _ cert_468 (rejected_cons 8 7 1 st_cert_469 _ cert_469 (rejected_cons 8 7 1 st_cert_470 _ cert_470 (rejected_cons 8 7 1 st_cert_471 _ cert_471 (rejected_cons 8 7 1 st_cert_472 _ cert_472 (rejected_cons 8 7 1 st_cert_473 _ cert_473 (rejected_cons 8 7 1 st_cert_474 _ cert_474 (rejected_cons 8 7 1 st_cert_475 _ cert_475 (rejected_cons 8 7 1 st_cert_476 _ cert_476 (rejected_cons 8 7 1 st_cert_477 _ cert_477 (rejected_cons 8 7 1 st_cert_478 _ cert_478 (rejected_cons 8 7 1 st_cert_479 _ cert_479 (rejected_cons 8 7 1 st_cert_480 _ cert_480 (rejected_cons 8 7 1 st_cert_481 _ cert_481 (rejected_cons 8 7 1 st_cert_482 _ cert_482 (rejected_cons 8 7 1 st_cert_483 _ cert_483 (rejected_cons 8 7 1 st_cert_484 _ cert_484 (rejected_cons 8 7 1 st_cert_485 _ cert_485 (rejected_cons 8 7 1 st_cert_486 _ cert_486 (rejected_cons 8 7 1 st_cert_487 _ cert_487 (rejected_cons 8 7 1 st_cert_488 _ cert_488 (rejected_cons 8 7 1 st_cert_489 _ cert_489 (rejected_cons 8 7 1 st_cert_490 _ cert_490 (rejected_cons 8 7 1 st_cert_491 _ cert_491 (rejected_cons 8 7 1 st_cert_492 _ cert_492 (rejected_cons 8 7 1 st_cert_493 _ cert_493 (rejected_cons 8 7 1 st_cert_494 _ cert_494 (rejected_cons 8 7 1 st_cert_495 _ cert_495 (rejected_cons 8 7 1 st_cert_496 _ cert_496 (rejected_nil 8 7 1))))))))))))))))))))))))))))))))
    (rejected_nil 8 8 0) st_initial_1_925).symm.trans piece_initial_1_925


noncomputable def st_cert_498 : State := S [packed4,packed11,packed43,packed34,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_498 : scanFast 8 7 1 st_cert_498 = false := by decide +kernel
theorem cert_498 : scan 8 7 1 st_cert_498 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_498


noncomputable def st_cert_499 : State := S [packed1,packed43,packed11,packed34,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_499 : scanFast 8 7 1 st_cert_499 = false := by decide +kernel
theorem cert_499 : scan 8 7 1 st_cert_499 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_499


noncomputable def st_cert_500 : State := S [packed61,packed54,packed43,packed11,packed34,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_500 : scanFast 8 7 1 st_cert_500 = false := by decide +kernel
theorem cert_500 : scan 8 7 1 st_cert_500 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_500


noncomputable def st_cert_501 : State := S [packed15,packed8,packed43,packed11,packed34,packed54,packed2]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_501 : scanFast 8 7 1 st_cert_501 = false := by decide +kernel
theorem cert_501 : scan 8 7 1 st_cert_501 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_501


noncomputable def st_cert_502 : State := S [packed65,packed54,packed43,packed11,packed34,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_502 : scanFast 8 7 1 st_cert_502 = false := by decide +kernel
theorem cert_502 : scan 8 7 1 st_cert_502 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_502


noncomputable def st_cert_503 : State := S [packed65,packed8,packed43,packed11,packed34,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_503 : scanFast 8 7 1 st_cert_503 = false := by decide +kernel
theorem cert_503 : scan 8 7 1 st_cert_503 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_503


noncomputable def st_cert_504 : State := S [packed61,packed2,packed43,packed11,packed34,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_504 : scanFast 8 7 1 st_cert_504 = false := by decide +kernel
theorem cert_504 : scan 8 7 1 st_cert_504 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_504


noncomputable def st_cert_505 : State := S [packed15,packed5,packed43,packed11,packed34,packed54,packed2]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_505 : scanFast 8 7 1 st_cert_505 = false := by decide +kernel
theorem cert_505 : scan 8 7 1 st_cert_505 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_505


noncomputable def st_cert_506 : State := S [packed46,packed43,packed11,packed34,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_506 : scanFast 8 7 1 st_cert_506 = false := by decide +kernel
theorem cert_506 : scan 8 7 1 st_cert_506 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_506


noncomputable def st_cert_507 : State := S [packed16,packed11,packed43,packed34,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_507 : scanFast 8 7 1 st_cert_507 = false := by decide +kernel
theorem cert_507 : scan 8 7 1 st_cert_507 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_507


noncomputable def st_cert_508 : State := S [packed60,packed54,packed11,packed34,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_508 : scanFast 8 7 1 st_cert_508 = false := by decide +kernel
theorem cert_508 : scan 8 7 1 st_cert_508 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_508


noncomputable def st_cert_509 : State := S [packed14,packed8,packed43,packed34,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_509 : scanFast 8 7 1 st_cert_509 = false := by decide +kernel
theorem cert_509 : scan 8 7 1 st_cert_509 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_509


noncomputable def st_cert_510 : State := S [packed53,packed43,packed11,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_510 : scanFast 8 7 1 st_cert_510 = false := by decide +kernel
theorem cert_510 : scan 8 7 1 st_cert_510 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_510


noncomputable def st_cert_511 : State := S [packed39,packed11,packed43,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_511 : scanFast 8 7 1 st_cert_511 = false := by decide +kernel
theorem cert_511 : scan 8 7 1 st_cert_511 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_511


noncomputable def st_cert_512 : State := S [packed56,packed54,packed43,packed11,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_512 : scanFast 8 7 1 st_cert_512 = false := by decide +kernel
theorem cert_512 : scan 8 7 1 st_cert_512 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_512


noncomputable def st_cert_513 : State := S [packed38,packed8,packed43,packed11,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_513 : scanFast 8 7 1 st_cert_513 = false := by decide +kernel
theorem cert_513 : scan 8 7 1 st_cert_513 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_513


noncomputable def st_cert_514 : State := S [packed53,packed34,packed11,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_514 : scanFast 8 7 1 st_cert_514 = false := by decide +kernel
theorem cert_514 : scan 8 7 1 st_cert_514 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_514


noncomputable def st_cert_515 : State := S [packed39,packed34,packed43,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_515 : scanFast 8 7 1 st_cert_515 = false := by decide +kernel
theorem cert_515 : scan 8 7 1 st_cert_515 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_515


noncomputable def st_cert_516 : State := S [packed37,packed34,packed43,packed11,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_516 : scanFast 8 7 1 st_cert_516 = false := by decide +kernel
theorem cert_516 : scan 8 7 1 st_cert_516 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_516


noncomputable def st_cert_517 : State := S [packed36,packed34,packed43,packed11,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_517 : scanFast 8 7 1 st_cert_517 = false := by decide +kernel
theorem cert_517 : scan 8 7 1 st_cert_517 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_517


noncomputable def st_cert_518 : State := S [packed63,packed54,packed43,packed11,packed34,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_518 : scanFast 8 7 1 st_cert_518 = false := by decide +kernel
theorem cert_518 : scan 8 7 1 st_cert_518 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_518


noncomputable def st_cert_519 : State := S [packed10,packed8,packed43,packed11,packed34,packed54,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_519 : scanFast 8 7 1 st_cert_519 = false := by decide +kernel
theorem cert_519 : scan 8 7 1 st_cert_519 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_519


noncomputable def st_cert_520 : State := S [packed67,packed11,packed43,packed34,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_520 : scanFast 8 7 1 st_cert_520 = false := by decide +kernel
theorem cert_520 : scan 8 7 1 st_cert_520 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_520


noncomputable def st_cert_521 : State := S [packed47,packed43,packed11,packed34,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_521 : scanFast 8 7 1 st_cert_521 = false := by decide +kernel
theorem cert_521 : scan 8 7 1 st_cert_521 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_521


noncomputable def st_cert_522 : State := S [packed63,packed5,packed43,packed11,packed34,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_522 : scanFast 8 7 1 st_cert_522 = false := by decide +kernel
theorem cert_522 : scan 8 7 1 st_cert_522 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_522


noncomputable def st_cert_523 : State := S [packed10,packed2,packed43,packed11,packed34,packed54,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_523 : scanFast 8 7 1 st_cert_523 = false := by decide +kernel
theorem cert_523 : scan 8 7 1 st_cert_523 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_523


noncomputable def st_cert_524 : State := S [packed7,packed5,packed43,packed11,packed34,packed54,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_524 : scanFast 8 7 1 st_cert_524 = false := by decide +kernel
theorem cert_524 : scan 8 7 1 st_cert_524 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_524


noncomputable def st_cert_525 : State := S [packed7,packed2,packed43,packed11,packed34,packed54,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_525 : scanFast 8 7 1 st_cert_525 = false := by decide +kernel
theorem cert_525 : scan 8 7 1 st_cert_525 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_525


noncomputable def st_initial_1_926 : State := S [packed43,packed11,packed34,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_926 : replayFastWith 8 8 1 [st_cert_498,st_cert_499,st_cert_500,st_cert_501,st_cert_502,st_cert_503,st_cert_504,st_cert_505,st_cert_506,st_cert_507,st_cert_508,st_cert_509,st_cert_510,st_cert_511,st_cert_512,st_cert_513,st_cert_514,st_cert_515,st_cert_516,st_cert_517,st_cert_518,st_cert_519,st_cert_520,st_cert_521,st_cert_522,st_cert_523,st_cert_524,st_cert_525] [] st_initial_1_926 = false := by decide +kernel
theorem initial_1_926 : scan 9 8 1 st_initial_1_926 = false :=
  (replayFastWith_eq 8 8 1 _ _
    (rejected_cons 8 7 1 st_cert_498 _ cert_498 (rejected_cons 8 7 1 st_cert_499 _ cert_499 (rejected_cons 8 7 1 st_cert_500 _ cert_500 (rejected_cons 8 7 1 st_cert_501 _ cert_501 (rejected_cons 8 7 1 st_cert_502 _ cert_502 (rejected_cons 8 7 1 st_cert_503 _ cert_503 (rejected_cons 8 7 1 st_cert_504 _ cert_504 (rejected_cons 8 7 1 st_cert_505 _ cert_505 (rejected_cons 8 7 1 st_cert_506 _ cert_506 (rejected_cons 8 7 1 st_cert_507 _ cert_507 (rejected_cons 8 7 1 st_cert_508 _ cert_508 (rejected_cons 8 7 1 st_cert_509 _ cert_509 (rejected_cons 8 7 1 st_cert_510 _ cert_510 (rejected_cons 8 7 1 st_cert_511 _ cert_511 (rejected_cons 8 7 1 st_cert_512 _ cert_512 (rejected_cons 8 7 1 st_cert_513 _ cert_513 (rejected_cons 8 7 1 st_cert_514 _ cert_514 (rejected_cons 8 7 1 st_cert_515 _ cert_515 (rejected_cons 8 7 1 st_cert_516 _ cert_516 (rejected_cons 8 7 1 st_cert_517 _ cert_517 (rejected_cons 8 7 1 st_cert_518 _ cert_518 (rejected_cons 8 7 1 st_cert_519 _ cert_519 (rejected_cons 8 7 1 st_cert_520 _ cert_520 (rejected_cons 8 7 1 st_cert_521 _ cert_521 (rejected_cons 8 7 1 st_cert_522 _ cert_522 (rejected_cons 8 7 1 st_cert_523 _ cert_523 (rejected_cons 8 7 1 st_cert_524 _ cert_524 (rejected_cons 8 7 1 st_cert_525 _ cert_525 (rejected_nil 8 7 1)))))))))))))))))))))))))))))
    (rejected_nil 8 8 0) st_initial_1_926).symm.trans piece_initial_1_926


noncomputable def st_cert_527 : State := S [packed45,packed11,packed34,packed54,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_527 : scanFast 8 7 1 st_cert_527 = false := by decide +kernel
theorem cert_527 : scan 8 7 1 st_cert_527 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_527


noncomputable def st_cert_528 : State := S [packed13,packed43,packed34,packed54,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_528 : scanFast 8 7 1 st_cert_528 = false := by decide +kernel
theorem cert_528 : scan 8 7 1 st_cert_528 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_528


noncomputable def st_cert_529 : State := S [packed56,packed43,packed11,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_529 : scanFast 8 7 1 st_cert_529 = false := by decide +kernel
theorem cert_529 : scan 8 7 1 st_cert_529 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_529


noncomputable def st_cert_530 : State := S [packed38,packed43,packed11,packed54,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_530 : scanFast 8 7 1 st_cert_530 = false := by decide +kernel
theorem cert_530 : scan 8 7 1 st_cert_530 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_530


noncomputable def st_cert_531 : State := S [packed60,packed11,packed34,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_531 : scanFast 8 7 1 st_cert_531 = false := by decide +kernel
theorem cert_531 : scan 8 7 1 st_cert_531 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_531


noncomputable def st_cert_532 : State := S [packed14,packed43,packed34,packed54,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_532 : scanFast 8 7 1 st_cert_532 = false := by decide +kernel
theorem cert_532 : scan 8 7 1 st_cert_532 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_532


noncomputable def st_cert_533 : State := S [17317308137472#88,packed11,packed43,packed34,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_533 : scanFast 8 7 1 st_cert_533 = false := by decide +kernel
theorem cert_533 : scan 8 7 1 st_cert_533 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_533


noncomputable def st_cert_534 : State := S [264241152#88,packed43,packed11,packed34,packed54,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_534 : scanFast 8 7 1 st_cert_534 = false := by decide +kernel
theorem cert_534 : scan 8 7 1 st_cert_534 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_534


noncomputable def st_cert_535 : State := S [packed45,packed43,packed11,packed34,packed54,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_535 : scanFast 8 7 1 st_cert_535 = false := by decide +kernel
theorem cert_535 : scan 8 7 1 st_cert_535 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_535


noncomputable def st_cert_536 : State := S [packed13,packed11,packed43,packed34,packed54,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_536 : scanFast 8 7 1 st_cert_536 = false := by decide +kernel
theorem cert_536 : scan 8 7 1 st_cert_536 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_536


noncomputable def st_cert_537 : State := S [packed35,packed34,packed43,packed11,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_537 : scanFast 8 7 1 st_cert_537 = false := by decide +kernel
theorem cert_537 : scan 8 7 1 st_cert_537 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_537


noncomputable def st_cert_538 : State := S [packed37,packed34,packed43,packed11,packed54,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_538 : scanFast 8 7 1 st_cert_538 = false := by decide +kernel
theorem cert_538 : scan 8 7 1 st_cert_538 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_538


noncomputable def st_cert_539 : State := S [packed36,packed34,packed43,packed11,packed54,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_539 : scanFast 8 7 1 st_cert_539 = false := by decide +kernel
theorem cert_539 : scan 8 7 1 st_cert_539 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_539


noncomputable def st_cert_540 : State := S [packed44,packed43,packed11,packed34,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_540 : scanFast 8 7 1 st_cert_540 = false := by decide +kernel
theorem cert_540 : scan 8 7 1 st_cert_540 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_540


noncomputable def st_cert_541 : State := S [packed12,packed11,packed43,packed34,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_541 : scanFast 8 7 1 st_cert_541 = false := by decide +kernel
theorem cert_541 : scan 8 7 1 st_cert_541 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_541


noncomputable def st_cert_542 : State := S [packed56,packed34,packed43,packed11,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_542 : scanFast 8 7 1 st_cert_542 = false := by decide +kernel
theorem cert_542 : scan 8 7 1 st_cert_542 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_542


noncomputable def st_cert_543 : State := S [packed38,packed34,packed43,packed11,packed54,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_543 : scanFast 8 7 1 st_cert_543 = false := by decide +kernel
theorem cert_543 : scan 8 7 1 st_cert_543 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_543


noncomputable def st_cert_544 : State := S [packed6,packed5,packed43,packed11,packed34,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_544 : scanFast 8 7 1 st_cert_544 = false := by decide +kernel
theorem cert_544 : scan 8 7 1 st_cert_544 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_544


noncomputable def st_cert_545 : State := S [packed6,14408000370380799#88,packed43,packed11,packed34,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_545 : scanFast 8 7 1 st_cert_545 = false := by decide +kernel
theorem cert_545 : scan 8 7 1 st_cert_545 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_545


noncomputable def st_cert_546 : State := S [packed3,packed2,packed43,packed11,packed34,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_546 : scanFast 8 7 1 st_cert_546 = false := by decide +kernel
theorem cert_546 : scan 8 7 1 st_cert_546 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_546


noncomputable def st_cert_547 : State := S [packed3,14408000370380799#88,packed43,packed11,packed34,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_547 : scanFast 8 7 1 st_cert_547 = false := by decide +kernel
theorem cert_547 : scan 8 7 1 st_cert_547 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_547


noncomputable def st_cert_548 : State := S [266287972352#88,packed11,packed43,packed34,packed54,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_548 : scanFast 8 7 1 st_cert_548 = false := by decide +kernel
theorem cert_548 : scan 8 7 1 st_cert_548 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_548


noncomputable def st_cert_549 : State := S [4063232#88,packed43,packed11,packed34,packed54,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_549 : scanFast 8 7 1 st_cert_549 = false := by decide +kernel
theorem cert_549 : scan 8 7 1 st_cert_549 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_549


noncomputable def st_initial_1_927 : State := S [packed43,packed11,packed34,packed54,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_927 : replayFastWith 8 8 1 [st_cert_527,st_cert_528,st_cert_529,st_cert_530,st_cert_531,st_cert_532,st_cert_533,st_cert_534,st_cert_535,st_cert_536,st_cert_537,st_cert_538,st_cert_539,st_cert_540,st_cert_541,st_cert_542,st_cert_543,st_cert_544,st_cert_545,st_cert_546,st_cert_547,st_cert_548,st_cert_549] [] st_initial_1_927 = false := by decide +kernel
theorem initial_1_927 : scan 9 8 1 st_initial_1_927 = false :=
  (replayFastWith_eq 8 8 1 _ _
    (rejected_cons 8 7 1 st_cert_527 _ cert_527 (rejected_cons 8 7 1 st_cert_528 _ cert_528 (rejected_cons 8 7 1 st_cert_529 _ cert_529 (rejected_cons 8 7 1 st_cert_530 _ cert_530 (rejected_cons 8 7 1 st_cert_531 _ cert_531 (rejected_cons 8 7 1 st_cert_532 _ cert_532 (rejected_cons 8 7 1 st_cert_533 _ cert_533 (rejected_cons 8 7 1 st_cert_534 _ cert_534 (rejected_cons 8 7 1 st_cert_535 _ cert_535 (rejected_cons 8 7 1 st_cert_536 _ cert_536 (rejected_cons 8 7 1 st_cert_537 _ cert_537 (rejected_cons 8 7 1 st_cert_538 _ cert_538 (rejected_cons 8 7 1 st_cert_539 _ cert_539 (rejected_cons 8 7 1 st_cert_540 _ cert_540 (rejected_cons 8 7 1 st_cert_541 _ cert_541 (rejected_cons 8 7 1 st_cert_542 _ cert_542 (rejected_cons 8 7 1 st_cert_543 _ cert_543 (rejected_cons 8 7 1 st_cert_544 _ cert_544 (rejected_cons 8 7 1 st_cert_545 _ cert_545 (rejected_cons 8 7 1 st_cert_546 _ cert_546 (rejected_cons 8 7 1 st_cert_547 _ cert_547 (rejected_cons 8 7 1 st_cert_548 _ cert_548 (rejected_cons 8 7 1 st_cert_549 _ cert_549 (rejected_nil 8 7 1))))))))))))))))))))))))
    (rejected_nil 8 8 0) st_initial_1_927).symm.trans piece_initial_1_927


noncomputable def st_cert_551 : State := S [packed45,packed11,packed34,packed18,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_551 : scanFast 8 7 1 st_cert_551 = false := by decide +kernel
theorem cert_551 : scan 8 7 1 st_cert_551 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_551


noncomputable def st_cert_552 : State := S [packed38,packed43,packed11,packed18,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_552 : scanFast 8 7 1 st_cert_552 = false := by decide +kernel
theorem cert_552 : scan 8 7 1 st_cert_552 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_552


noncomputable def st_cert_553 : State := S [packed21,packed43,packed11,packed34,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_553 : scanFast 8 7 1 st_cert_553 = false := by decide +kernel
theorem cert_553 : scan 8 7 1 st_cert_553 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_553


noncomputable def st_cert_554 : State := S [packed19,packed43,packed11,packed34,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_554 : scanFast 8 7 1 st_cert_554 = false := by decide +kernel
theorem cert_554 : scan 8 7 1 st_cert_554 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_554


noncomputable def st_cert_555 : State := S [packed22,packed43,packed11,packed34,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_555 : scanFast 8 7 1 st_cert_555 = false := by decide +kernel
theorem cert_555 : scan 8 7 1 st_cert_555 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_555


noncomputable def st_cert_556 : State := S [packed12,packed11,packed43,packed34,packed18,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_556 : scanFast 8 7 1 st_cert_556 = false := by decide +kernel
theorem cert_556 : scan 8 7 1 st_cert_556 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_556


noncomputable def st_cert_557 : State := S [packed20,packed43,packed11,packed34,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_557 : scanFast 8 7 1 st_cert_557 = false := by decide +kernel
theorem cert_557 : scan 8 7 1 st_cert_557 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_557


noncomputable def st_cert_558 : State := S [packed48,packed11,packed34,packed18,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_558 : scanFast 8 7 1 st_cert_558 = false := by decide +kernel
theorem cert_558 : scan 8 7 1 st_cert_558 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_558


noncomputable def st_initial_1_943 : State := S [packed43,packed11,packed34,packed18,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_943 : replayFastWith 8 8 1 [st_cert_551,st_cert_552,st_cert_553,st_cert_554,st_cert_555,st_cert_556,st_cert_557,st_cert_558] [] st_initial_1_943 = false := by decide +kernel
theorem initial_1_943 : scan 9 8 1 st_initial_1_943 = false :=
  (replayFastWith_eq 8 8 1 _ _
    (rejected_cons 8 7 1 st_cert_551 _ cert_551 (rejected_cons 8 7 1 st_cert_552 _ cert_552 (rejected_cons 8 7 1 st_cert_553 _ cert_553 (rejected_cons 8 7 1 st_cert_554 _ cert_554 (rejected_cons 8 7 1 st_cert_555 _ cert_555 (rejected_cons 8 7 1 st_cert_556 _ cert_556 (rejected_cons 8 7 1 st_cert_557 _ cert_557 (rejected_cons 8 7 1 st_cert_558 _ cert_558 (rejected_nil 8 7 1)))))))))
    (rejected_nil 8 8 0) st_initial_1_943).symm.trans piece_initial_1_943


noncomputable def st_cert_560 : State := S [packed60,packed11,packed34,packed18,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_560 : scanFast 8 7 1 st_cert_560 = false := by decide +kernel
theorem cert_560 : scan 8 7 1 st_cert_560 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_560


noncomputable def st_cert_561 : State := S [packed22,packed43,packed11,packed34,packed54,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_561 : scanFast 8 7 1 st_cert_561 = false := by decide +kernel
theorem cert_561 : scan 8 7 1 st_cert_561 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_561


noncomputable def st_cert_562 : State := S [packed21,packed43,packed11,packed34,packed54,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_562 : scanFast 8 7 1 st_cert_562 = false := by decide +kernel
theorem cert_562 : scan 8 7 1 st_cert_562 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_562


noncomputable def st_initial_1_951 : State := S [packed43,packed11,packed34,packed18,packed54,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_951 : replayFastWith 8 8 1 [st_cert_560,st_cert_561,st_cert_562] [] st_initial_1_951 = false := by decide +kernel
theorem initial_1_951 : scan 9 8 1 st_initial_1_951 = false :=
  (replayFastWith_eq 8 8 1 _ _
    (rejected_cons 8 7 1 st_cert_560 _ cert_560 (rejected_cons 8 7 1 st_cert_561 _ cert_561 (rejected_cons 8 7 1 st_cert_562 _ cert_562 (rejected_nil 8 7 1))))
    (rejected_nil 8 8 0) st_initial_1_951).symm.trans piece_initial_1_951


noncomputable def st_cert_564 : State := S [packed13,packed43,packed34,packed18,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_564 : scanFast 8 7 1 st_cert_564 = false := by decide +kernel
theorem cert_564 : scan 8 7 1 st_cert_564 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_564


noncomputable def st_cert_565 : State := S [packed56,packed43,packed11,packed18,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_565 : scanFast 8 7 1 st_cert_565 = false := by decide +kernel
theorem cert_565 : scan 8 7 1 st_cert_565 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_565


noncomputable def st_cert_566 : State := S [packed20,packed43,packed11,packed34,packed54,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_566 : scanFast 8 7 1 st_cert_566 = false := by decide +kernel
theorem cert_566 : scan 8 7 1 st_cert_566 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_566


noncomputable def st_cert_567 : State := S [packed19,packed43,packed11,packed34,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_567 : scanFast 8 7 1 st_cert_567 = false := by decide +kernel
theorem cert_567 : scan 8 7 1 st_cert_567 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_567


noncomputable def st_cert_568 : State := S [packed57,packed43,packed11,packed34,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_568 : scanFast 8 7 1 st_cert_568 = false := by decide +kernel
theorem cert_568 : scan 8 7 1 st_cert_568 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_568


noncomputable def st_cert_569 : State := S [packed44,packed43,packed11,packed34,packed18,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_569 : scanFast 8 7 1 st_cert_569 = false := by decide +kernel
theorem cert_569 : scan 8 7 1 st_cert_569 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_569


noncomputable def st_cert_570 : State := S [packed21,packed43,packed11,packed34,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_570 : scanFast 8 7 1 st_cert_570 = false := by decide +kernel
theorem cert_570 : scan 8 7 1 st_cert_570 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_570


noncomputable def st_cert_571 : State := S [packed48,packed43,packed34,packed18,packed54,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_571 : scanFast 8 7 1 st_cert_571 = false := by decide +kernel
theorem cert_571 : scan 8 7 1 st_cert_571 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_571


noncomputable def st_initial_1_955 : State := S [packed43,packed11,packed34,packed18,packed54,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_955 : replayFastWith 8 8 1 [st_cert_564,st_cert_565,st_cert_566,st_cert_567,st_cert_568,st_cert_569,st_cert_570,st_cert_571] [] st_initial_1_955 = false := by decide +kernel
theorem initial_1_955 : scan 9 8 1 st_initial_1_955 = false :=
  (replayFastWith_eq 8 8 1 _ _
    (rejected_cons 8 7 1 st_cert_564 _ cert_564 (rejected_cons 8 7 1 st_cert_565 _ cert_565 (rejected_cons 8 7 1 st_cert_566 _ cert_566 (rejected_cons 8 7 1 st_cert_567 _ cert_567 (rejected_cons 8 7 1 st_cert_568 _ cert_568 (rejected_cons 8 7 1 st_cert_569 _ cert_569 (rejected_cons 8 7 1 st_cert_570 _ cert_570 (rejected_cons 8 7 1 st_cert_571 _ cert_571 (rejected_nil 8 7 1)))))))))
    (rejected_nil 8 8 0) st_initial_1_955).symm.trans piece_initial_1_955


noncomputable def st_cert_573 : State := S [packed14,packed43,packed34,packed18,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_573 : scanFast 8 7 1 st_cert_573 = false := by decide +kernel
theorem cert_573 : scan 8 7 1 st_cert_573 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_573


noncomputable def st_cert_574 : State := S [packed57,packed43,packed11,packed34,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_574 : scanFast 8 7 1 st_cert_574 = false := by decide +kernel
theorem cert_574 : scan 8 7 1 st_cert_574 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_574


noncomputable def st_cert_575 : State := S [packed20,packed43,packed11,packed34,packed54,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_575 : scanFast 8 7 1 st_cert_575 = false := by decide +kernel
theorem cert_575 : scan 8 7 1 st_cert_575 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_575


noncomputable def st_initial_1_957 : State := S [packed43,packed11,packed34,packed18,packed54,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_957 : replayFastWith 8 8 1 [st_cert_573,st_cert_574,st_cert_575] [] st_initial_1_957 = false := by decide +kernel
theorem initial_1_957 : scan 9 8 1 st_initial_1_957 = false :=
  (replayFastWith_eq 8 8 1 _ _
    (rejected_cons 8 7 1 st_cert_573 _ cert_573 (rejected_cons 8 7 1 st_cert_574 _ cert_574 (rejected_cons 8 7 1 st_cert_575 _ cert_575 (rejected_nil 8 7 1))))
    (rejected_nil 8 8 0) st_initial_1_957).symm.trans piece_initial_1_957


noncomputable def st_initial_1_958 : State := S [packed43,packed11,packed34,packed18,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_958 : scanFast 9 8 1 st_initial_1_958 = false := by decide +kernel
theorem initial_1_958 : scan 9 8 1 st_initial_1_958 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_1_958


noncomputable def st_initial_1_959 : State := S [packed43,packed11,packed34,packed18,packed54,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_959 : scanFast 9 8 1 st_initial_1_959 = false := by decide +kernel
theorem initial_1_959 : scan 9 8 1 st_initial_1_959 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_1_959


noncomputable def st_cert_579 : State := S [packed45,packed11,packed34,packed24,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_579 : scanFast 8 7 1 st_cert_579 = false := by decide +kernel
theorem cert_579 : scan 8 7 1 st_cert_579 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_579


noncomputable def st_cert_580 : State := S [packed38,packed43,packed11,packed24,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_580 : scanFast 8 7 1 st_cert_580 = false := by decide +kernel
theorem cert_580 : scan 8 7 1 st_cert_580 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_580


noncomputable def st_cert_581 : State := S [packed27,packed43,packed11,packed34,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_581 : scanFast 8 7 1 st_cert_581 = false := by decide +kernel
theorem cert_581 : scan 8 7 1 st_cert_581 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_581


noncomputable def st_cert_582 : State := S [packed25,packed43,packed11,packed34,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_582 : scanFast 8 7 1 st_cert_582 = false := by decide +kernel
theorem cert_582 : scan 8 7 1 st_cert_582 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_582


noncomputable def st_cert_583 : State := S [packed28,packed43,packed11,packed34,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_583 : scanFast 8 7 1 st_cert_583 = false := by decide +kernel
theorem cert_583 : scan 8 7 1 st_cert_583 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_583


noncomputable def st_cert_584 : State := S [packed12,packed11,packed43,packed34,packed24,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_584 : scanFast 8 7 1 st_cert_584 = false := by decide +kernel
theorem cert_584 : scan 8 7 1 st_cert_584 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_584


noncomputable def st_cert_585 : State := S [packed26,packed43,packed11,packed34,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_585 : scanFast 8 7 1 st_cert_585 = false := by decide +kernel
theorem cert_585 : scan 8 7 1 st_cert_585 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_585


noncomputable def st_cert_586 : State := S [packed48,packed11,packed34,packed24,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_586 : scanFast 8 7 1 st_cert_586 = false := by decide +kernel
theorem cert_586 : scan 8 7 1 st_cert_586 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_586


noncomputable def st_initial_1_975 : State := S [packed43,packed11,packed34,packed24,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_975 : replayFastWith 8 8 1 [st_cert_579,st_cert_580,st_cert_581,st_cert_582,st_cert_583,st_cert_584,st_cert_585,st_cert_586] [] st_initial_1_975 = false := by decide +kernel
theorem initial_1_975 : scan 9 8 1 st_initial_1_975 = false :=
  (replayFastWith_eq 8 8 1 _ _
    (rejected_cons 8 7 1 st_cert_579 _ cert_579 (rejected_cons 8 7 1 st_cert_580 _ cert_580 (rejected_cons 8 7 1 st_cert_581 _ cert_581 (rejected_cons 8 7 1 st_cert_582 _ cert_582 (rejected_cons 8 7 1 st_cert_583 _ cert_583 (rejected_cons 8 7 1 st_cert_584 _ cert_584 (rejected_cons 8 7 1 st_cert_585 _ cert_585 (rejected_cons 8 7 1 st_cert_586 _ cert_586 (rejected_nil 8 7 1)))))))))
    (rejected_nil 8 8 0) st_initial_1_975).symm.trans piece_initial_1_975


noncomputable def st_cert_588 : State := S [packed60,packed11,packed34,packed24,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_588 : scanFast 8 7 1 st_cert_588 = false := by decide +kernel
theorem cert_588 : scan 8 7 1 st_cert_588 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_588


noncomputable def st_cert_589 : State := S [packed28,packed43,packed11,packed34,packed54,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_589 : scanFast 8 7 1 st_cert_589 = false := by decide +kernel
theorem cert_589 : scan 8 7 1 st_cert_589 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_589


noncomputable def st_cert_590 : State := S [packed27,packed43,packed11,packed34,packed54,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_590 : scanFast 8 7 1 st_cert_590 = false := by decide +kernel
theorem cert_590 : scan 8 7 1 st_cert_590 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_590


noncomputable def st_initial_1_983 : State := S [packed43,packed11,packed34,packed24,packed54,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_983 : replayFastWith 8 8 1 [st_cert_588,st_cert_589,st_cert_590] [] st_initial_1_983 = false := by decide +kernel
theorem initial_1_983 : scan 9 8 1 st_initial_1_983 = false :=
  (replayFastWith_eq 8 8 1 _ _
    (rejected_cons 8 7 1 st_cert_588 _ cert_588 (rejected_cons 8 7 1 st_cert_589 _ cert_589 (rejected_cons 8 7 1 st_cert_590 _ cert_590 (rejected_nil 8 7 1))))
    (rejected_nil 8 8 0) st_initial_1_983).symm.trans piece_initial_1_983


noncomputable def st_cert_592 : State := S [packed13,packed43,packed34,packed24,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_592 : scanFast 8 7 1 st_cert_592 = false := by decide +kernel
theorem cert_592 : scan 8 7 1 st_cert_592 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_592


noncomputable def st_cert_593 : State := S [packed56,packed43,packed11,packed24,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_593 : scanFast 8 7 1 st_cert_593 = false := by decide +kernel
theorem cert_593 : scan 8 7 1 st_cert_593 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_593


noncomputable def st_cert_594 : State := S [packed26,packed43,packed11,packed34,packed54,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_594 : scanFast 8 7 1 st_cert_594 = false := by decide +kernel
theorem cert_594 : scan 8 7 1 st_cert_594 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_594


noncomputable def st_cert_595 : State := S [packed25,packed43,packed11,packed34,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_595 : scanFast 8 7 1 st_cert_595 = false := by decide +kernel
theorem cert_595 : scan 8 7 1 st_cert_595 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_595


noncomputable def st_cert_596 : State := S [packed58,packed43,packed11,packed34,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_596 : scanFast 8 7 1 st_cert_596 = false := by decide +kernel
theorem cert_596 : scan 8 7 1 st_cert_596 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_596


noncomputable def st_cert_597 : State := S [packed44,packed43,packed11,packed34,packed24,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_597 : scanFast 8 7 1 st_cert_597 = false := by decide +kernel
theorem cert_597 : scan 8 7 1 st_cert_597 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_597


noncomputable def st_cert_598 : State := S [packed27,packed43,packed11,packed34,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_598 : scanFast 8 7 1 st_cert_598 = false := by decide +kernel
theorem cert_598 : scan 8 7 1 st_cert_598 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_598


noncomputable def st_cert_599 : State := S [packed48,packed43,packed34,packed24,packed54,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_599 : scanFast 8 7 1 st_cert_599 = false := by decide +kernel
theorem cert_599 : scan 8 7 1 st_cert_599 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_599


noncomputable def st_initial_1_987 : State := S [packed43,packed11,packed34,packed24,packed54,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_987 : replayFastWith 8 8 1 [st_cert_592,st_cert_593,st_cert_594,st_cert_595,st_cert_596,st_cert_597,st_cert_598,st_cert_599] [] st_initial_1_987 = false := by decide +kernel
theorem initial_1_987 : scan 9 8 1 st_initial_1_987 = false :=
  (replayFastWith_eq 8 8 1 _ _
    (rejected_cons 8 7 1 st_cert_592 _ cert_592 (rejected_cons 8 7 1 st_cert_593 _ cert_593 (rejected_cons 8 7 1 st_cert_594 _ cert_594 (rejected_cons 8 7 1 st_cert_595 _ cert_595 (rejected_cons 8 7 1 st_cert_596 _ cert_596 (rejected_cons 8 7 1 st_cert_597 _ cert_597 (rejected_cons 8 7 1 st_cert_598 _ cert_598 (rejected_cons 8 7 1 st_cert_599 _ cert_599 (rejected_nil 8 7 1)))))))))
    (rejected_nil 8 8 0) st_initial_1_987).symm.trans piece_initial_1_987


noncomputable def st_cert_601 : State := S [packed14,packed43,packed34,packed24,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_601 : scanFast 8 7 1 st_cert_601 = false := by decide +kernel
theorem cert_601 : scan 8 7 1 st_cert_601 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_601


noncomputable def st_cert_602 : State := S [packed58,packed43,packed11,packed34,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_602 : scanFast 8 7 1 st_cert_602 = false := by decide +kernel
theorem cert_602 : scan 8 7 1 st_cert_602 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_602


noncomputable def st_cert_603 : State := S [packed26,packed43,packed11,packed34,packed54,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_603 : scanFast 8 7 1 st_cert_603 = false := by decide +kernel
theorem cert_603 : scan 8 7 1 st_cert_603 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_603


noncomputable def st_initial_1_989 : State := S [packed43,packed11,packed34,packed24,packed54,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_989 : replayFastWith 8 8 1 [st_cert_601,st_cert_602,st_cert_603] [] st_initial_1_989 = false := by decide +kernel
theorem initial_1_989 : scan 9 8 1 st_initial_1_989 = false :=
  (replayFastWith_eq 8 8 1 _ _
    (rejected_cons 8 7 1 st_cert_601 _ cert_601 (rejected_cons 8 7 1 st_cert_602 _ cert_602 (rejected_cons 8 7 1 st_cert_603 _ cert_603 (rejected_nil 8 7 1))))
    (rejected_nil 8 8 0) st_initial_1_989).symm.trans piece_initial_1_989


noncomputable def st_initial_1_990 : State := S [packed43,packed11,packed34,packed24,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_990 : scanFast 9 8 1 st_initial_1_990 = false := by decide +kernel
theorem initial_1_990 : scan 9 8 1 st_initial_1_990 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_1_990


noncomputable def st_initial_1_991 : State := S [packed43,packed11,packed34,packed24,packed54,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_991 : scanFast 9 8 1 st_initial_1_991 = false := by decide +kernel
theorem initial_1_991 : scan 9 8 1 st_initial_1_991 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_1_991


noncomputable def st_initial_1_1007 : State := S [packed43,packed11,packed34,packed24,packed18,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_1007 : scanFast 9 8 1 st_initial_1_1007 = false := by decide +kernel
theorem initial_1_1007 : scan 9 8 1 st_initial_1_1007 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_1_1007


noncomputable def st_cert_608 : State := S [packed37,packed43,packed11,packed24,packed18,packed54,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_608 : scanFast 8 7 1 st_cert_608 = false := by decide +kernel
theorem cert_608 : scan 8 7 1 st_cert_608 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_608


noncomputable def st_cert_609 : State := S [packed30,packed43,packed11,packed34,packed54,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_609 : scanFast 8 7 1 st_cert_609 = false := by decide +kernel
theorem cert_609 : scan 8 7 1 st_cert_609 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_609


noncomputable def st_cert_610 : State := S [3840#88,packed11,packed34,packed24,packed18,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_610 : scanFast 8 7 1 st_cert_610 = false := by decide +kernel
theorem cert_610 : scan 8 7 1 st_cert_610 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_610


noncomputable def st_initial_1_1015 : State := S [packed43,packed11,packed34,packed24,packed18,packed54,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_1015 : replayFastWith 8 8 1 [st_cert_608,st_cert_609,st_cert_610] [] st_initial_1_1015 = false := by decide +kernel
theorem initial_1_1015 : scan 9 8 1 st_initial_1_1015 = false :=
  (replayFastWith_eq 8 8 1 _ _
    (rejected_cons 8 7 1 st_cert_608 _ cert_608 (rejected_cons 8 7 1 st_cert_609 _ cert_609 (rejected_cons 8 7 1 st_cert_610 _ cert_610 (rejected_nil 8 7 1))))
    (rejected_nil 8 8 0) st_initial_1_1015).symm.trans piece_initial_1_1015


noncomputable def st_initial_1_1019 : State := S [packed43,packed11,packed34,packed24,packed18,packed54,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_1019 : scanFast 9 8 1 st_initial_1_1019 = false := by decide +kernel
theorem initial_1_1019 : scan 9 8 1 st_initial_1_1019 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_1_1019


noncomputable def st_cert_613 : State := S [packed36,packed43,packed11,packed24,packed18,packed54,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_613 : scanFast 8 7 1 st_cert_613 = false := by decide +kernel
theorem cert_613 : scan 8 7 1 st_cert_613 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_613


noncomputable def st_cert_614 : State := S [packed30,packed43,packed11,packed34,packed54,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_614 : scanFast 8 7 1 st_cert_614 = false := by decide +kernel
theorem cert_614 : scan 8 7 1 st_cert_614 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_614


noncomputable def st_cert_615 : State := S [240#88,packed43,packed34,packed24,packed18,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_615 : scanFast 8 7 1 st_cert_615 = false := by decide +kernel
theorem cert_615 : scan 8 7 1 st_cert_615 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_615


noncomputable def st_initial_1_1021 : State := S [packed43,packed11,packed34,packed24,packed18,packed54,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_1021 : replayFastWith 8 8 1 [st_cert_613,st_cert_614,st_cert_615] [] st_initial_1_1021 = false := by decide +kernel
theorem initial_1_1021 : scan 9 8 1 st_initial_1_1021 = false :=
  (replayFastWith_eq 8 8 1 _ _
    (rejected_cons 8 7 1 st_cert_613 _ cert_613 (rejected_cons 8 7 1 st_cert_614 _ cert_614 (rejected_cons 8 7 1 st_cert_615 _ cert_615 (rejected_nil 8 7 1))))
    (rejected_nil 8 8 0) st_initial_1_1021).symm.trans piece_initial_1_1021


noncomputable def st_cert_617 : State := S [packed30,packed43,packed11,packed34,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_617 : scanFast 8 7 1 st_cert_617 = false := by decide +kernel
theorem cert_617 : scan 8 7 1 st_cert_617 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_617


noncomputable def st_cert_618 : State := S [packed67,packed43,packed34,packed24,packed18,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_618 : scanFast 8 7 1 st_cert_618 = false := by decide +kernel
theorem cert_618 : scan 8 7 1 st_cert_618 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_618


noncomputable def st_cert_619 : State := S [packed47,packed11,packed34,packed24,packed18,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_619 : scanFast 8 7 1 st_cert_619 = false := by decide +kernel
theorem cert_619 : scan 8 7 1 st_cert_619 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_619


noncomputable def st_cert_620 : State := S [packed37,packed43,packed11,packed24,packed18,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_620 : scanFast 8 7 1 st_cert_620 = false := by decide +kernel
theorem cert_620 : scan 8 7 1 st_cert_620 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_620


noncomputable def st_cert_621 : State := S [packed36,packed43,packed11,packed24,packed18,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_621 : scanFast 8 7 1 st_cert_621 = false := by decide +kernel
theorem cert_621 : scan 8 7 1 st_cert_621 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_621


noncomputable def st_initial_1_1022 : State := S [packed43,packed11,packed34,packed24,packed18,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_1022 : replayFastWith 8 8 1 [st_cert_617,st_cert_618,st_cert_619,st_cert_620,st_cert_621] [] st_initial_1_1022 = false := by decide +kernel
theorem initial_1_1022 : scan 9 8 1 st_initial_1_1022 = false :=
  (replayFastWith_eq 8 8 1 _ _
    (rejected_cons 8 7 1 st_cert_617 _ cert_617 (rejected_cons 8 7 1 st_cert_618 _ cert_618 (rejected_cons 8 7 1 st_cert_619 _ cert_619 (rejected_cons 8 7 1 st_cert_620 _ cert_620 (rejected_cons 8 7 1 st_cert_621 _ cert_621 (rejected_nil 8 7 1))))))
    (rejected_nil 8 8 0) st_initial_1_1022).symm.trans piece_initial_1_1022


noncomputable def st_initial_2_495 : State := S [packed11,packed34,packed24,packed18,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_2_495 : scanFast 9 7 2 st_initial_2_495 = false := by decide +kernel
theorem initial_2_495 : scan 9 7 2 st_initial_2_495 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_2_495


noncomputable def st_initial_2_503 : State := S [packed11,packed34,packed24,packed18,packed54,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_2_503 : scanFast 9 7 2 st_initial_2_503 = false := by decide +kernel
theorem initial_2_503 : scan 9 7 2 st_initial_2_503 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_2_503


noncomputable def st_initial_2_507 : State := S [packed11,packed34,packed24,packed18,packed54,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_2_507 : scanFast 9 7 2 st_initial_2_507 = false := by decide +kernel
theorem initial_2_507 : scan 9 7 2 st_initial_2_507 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_2_507


noncomputable def st_initial_2_509 : State := S [packed11,packed34,packed24,packed18,packed54,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_2_509 : scanFast 9 7 2 st_initial_2_509 = false := by decide +kernel
theorem initial_2_509 : scan 9 7 2 st_initial_2_509 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_2_509


noncomputable def st_initial_2_510 : State := S [packed11,packed34,packed24,packed18,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_2_510 : scanFast 9 7 2 st_initial_2_510 = false := by decide +kernel
theorem initial_2_510 : scan 9 7 2 st_initial_2_510 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_2_510


noncomputable def st_initial_2_751 : State := S [packed43,packed34,packed24,packed18,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_2_751 : scanFast 9 7 2 st_initial_2_751 = false := by decide +kernel
theorem initial_2_751 : scan 9 7 2 st_initial_2_751 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_2_751


noncomputable def st_initial_2_759 : State := S [packed43,packed34,packed24,packed18,packed54,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_2_759 : scanFast 9 7 2 st_initial_2_759 = false := by decide +kernel
theorem initial_2_759 : scan 9 7 2 st_initial_2_759 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_2_759


noncomputable def st_initial_2_763 : State := S [packed43,packed34,packed24,packed18,packed54,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_2_763 : scanFast 9 7 2 st_initial_2_763 = false := by decide +kernel
theorem initial_2_763 : scan 9 7 2 st_initial_2_763 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_2_763


noncomputable def st_initial_2_765 : State := S [packed43,packed34,packed24,packed18,packed54,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_2_765 : scanFast 9 7 2 st_initial_2_765 = false := by decide +kernel
theorem initial_2_765 : scan 9 7 2 st_initial_2_765 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_2_765


noncomputable def st_initial_2_766 : State := S [packed43,packed34,packed24,packed18,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_2_766 : scanFast 9 7 2 st_initial_2_766 = false := by decide +kernel
theorem initial_2_766 : scan 9 7 2 st_initial_2_766 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_2_766


noncomputable def st_initial_2_879 : State := S [packed43,packed11,packed24,packed18,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_2_879 : scanFast 9 7 2 st_initial_2_879 = false := by decide +kernel
theorem initial_2_879 : scan 9 7 2 st_initial_2_879 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_2_879


noncomputable def st_cert_634 : State := S [packed12,packed43,packed24,packed18,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_634 : scanFast 8 6 2 st_cert_634 = false := by decide +kernel
theorem cert_634 : scan 8 6 2 st_cert_634 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_634


noncomputable def st_initial_2_887 : State := S [packed43,packed11,packed24,packed18,packed54,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_2_887 : replayFastWith 8 7 2 [st_cert_634] [] st_initial_2_887 = false := by decide +kernel
theorem initial_2_887 : scan 9 7 2 st_initial_2_887 = false :=
  (replayFastWith_eq 8 7 2 _ _
    (rejected_cons 8 6 2 st_cert_634 _ cert_634 (rejected_nil 8 6 2))
    (rejected_nil 8 7 1) st_initial_2_887).symm.trans piece_initial_2_887


noncomputable def st_initial_2_891 : State := S [packed43,packed11,packed24,packed18,packed54,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_2_891 : scanFast 9 7 2 st_initial_2_891 = false := by decide +kernel
theorem initial_2_891 : scan 9 7 2 st_initial_2_891 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_2_891


noncomputable def st_cert_637 : State := S [packed44,packed11,packed24,packed18,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_637 : scanFast 8 6 2 st_cert_637 = false := by decide +kernel
theorem cert_637 : scan 8 6 2 st_cert_637 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_637


noncomputable def st_initial_2_893 : State := S [packed43,packed11,packed24,packed18,packed54,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_2_893 : replayFastWith 8 7 2 [st_cert_637] [] st_initial_2_893 = false := by decide +kernel
theorem initial_2_893 : scan 9 7 2 st_initial_2_893 = false :=
  (replayFastWith_eq 8 7 2 _ _
    (rejected_cons 8 6 2 st_cert_637 _ cert_637 (rejected_nil 8 6 2))
    (rejected_nil 8 7 1) st_initial_2_893).symm.trans piece_initial_2_893


noncomputable def st_cert_639 : State := S [packed46,packed11,packed24,packed18,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_639 : scanFast 8 6 2 st_cert_639 = false := by decide +kernel
theorem cert_639 : scan 8 6 2 st_cert_639 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_639


noncomputable def st_cert_640 : State := S [packed16,packed43,packed24,packed18,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_640 : scanFast 8 6 2 st_cert_640 = false := by decide +kernel
theorem cert_640 : scan 8 6 2 st_cert_640 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_640


noncomputable def st_cert_641 : State := S [packed58,packed43,packed11,packed18,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_641 : scanFast 8 6 2 st_cert_641 = false := by decide +kernel
theorem cert_641 : scan 8 6 2 st_cert_641 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_641


noncomputable def st_initial_2_894 : State := S [packed43,packed11,packed24,packed18,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_2_894 : replayFastWith 8 7 2 [st_cert_639,st_cert_640,st_cert_641] [] st_initial_2_894 = false := by decide +kernel
theorem initial_2_894 : scan 9 7 2 st_initial_2_894 = false :=
  (replayFastWith_eq 8 7 2 _ _
    (rejected_cons 8 6 2 st_cert_639 _ cert_639 (rejected_cons 8 6 2 st_cert_640 _ cert_640 (rejected_cons 8 6 2 st_cert_641 _ cert_641 (rejected_nil 8 6 2))))
    (rejected_nil 8 7 1) st_initial_2_894).symm.trans piece_initial_2_894


noncomputable def st_cert_643 : State := S [packed38,packed43,packed11,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_643 : scanFast 8 6 2 st_cert_643 = false := by decide +kernel
theorem cert_643 : scan 8 6 2 st_cert_643 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_643


noncomputable def st_cert_644 : State := S [packed45,packed11,packed34,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_644 : scanFast 8 6 2 st_cert_644 = false := by decide +kernel
theorem cert_644 : scan 8 6 2 st_cert_644 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_644


noncomputable def st_cert_645 : State := S [packed12,packed11,packed43,packed34,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_645 : scanFast 8 6 2 st_cert_645 = false := by decide +kernel
theorem cert_645 : scan 8 6 2 st_cert_645 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_645


noncomputable def st_cert_646 : State := S [packed62,packed43,packed34,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_646 : scanFast 8 7 1 st_cert_646 = false := by decide +kernel
theorem cert_646 : scan 8 7 1 st_cert_646 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_646


noncomputable def st_cert_647 : State := S [packed48,packed11,packed34,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_647 : scanFast 8 6 2 st_cert_647 = false := by decide +kernel
theorem cert_647 : scan 8 6 2 st_cert_647 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_647


noncomputable def st_cert_648 : State := S [packed16,packed11,packed43,packed34,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_648 : scanFast 8 6 2 st_cert_648 = false := by decide +kernel
theorem cert_648 : scan 8 6 2 st_cert_648 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_648


noncomputable def st_cert_649 : State := S [packed66,packed43,packed11,packed34,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_649 : scanFast 8 7 1 st_cert_649 = false := by decide +kernel
theorem cert_649 : scan 8 7 1 st_cert_649 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_649


noncomputable def st_cert_650 : State := S [packed6,packed5,packed43,packed11,packed34,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_650 : scanFast 8 6 2 st_cert_650 = false := by decide +kernel
theorem cert_650 : scan 8 6 2 st_cert_650 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_650


noncomputable def st_cert_651 : State := S [8321499136#88,packed34,packed43,packed11,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_651 : scanFast 8 6 2 st_cert_651 = false := by decide +kernel
theorem cert_651 : scan 8 6 2 st_cert_651 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_651


noncomputable def st_cert_652 : State := S [packed69,packed43,packed11,packed34,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_652 : scanFast 8 7 1 st_cert_652 = false := by decide +kernel
theorem cert_652 : scan 8 7 1 st_cert_652 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_652


noncomputable def st_cert_653 : State := S [packed42,packed11,packed34,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_653 : scanFast 8 7 1 st_cert_653 = false := by decide +kernel
theorem cert_653 : scan 8 7 1 st_cert_653 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_653


noncomputable def st_cert_654 : State := S [packed38,packed34,packed43,packed11,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_654 : scanFast 8 6 2 st_cert_654 = false := by decide +kernel
theorem cert_654 : scan 8 6 2 st_cert_654 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_654


noncomputable def st_cert_655 : State := S [packed6,14408000370380799#88,packed43,packed11,packed34,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_655 : scanFast 8 6 2 st_cert_655 = false := by decide +kernel
theorem cert_655 : scan 8 6 2 st_cert_655 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_655


noncomputable def st_initial_2_911 : State := S [packed43,packed11,packed34,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_2_911 : replayFastWith 8 7 2 [st_cert_643,st_cert_644,st_cert_645,st_cert_647,st_cert_648,st_cert_650,st_cert_651,st_cert_654,st_cert_655] [st_cert_646,st_cert_649,st_cert_652,st_cert_653] st_initial_2_911 = false := by decide +kernel
theorem initial_2_911 : scan 9 7 2 st_initial_2_911 = false :=
  (replayFastWith_eq 8 7 2 _ _
    (rejected_cons 8 6 2 st_cert_643 _ cert_643 (rejected_cons 8 6 2 st_cert_644 _ cert_644 (rejected_cons 8 6 2 st_cert_645 _ cert_645 (rejected_cons 8 6 2 st_cert_647 _ cert_647 (rejected_cons 8 6 2 st_cert_648 _ cert_648 (rejected_cons 8 6 2 st_cert_650 _ cert_650 (rejected_cons 8 6 2 st_cert_651 _ cert_651 (rejected_cons 8 6 2 st_cert_654 _ cert_654 (rejected_cons 8 6 2 st_cert_655 _ cert_655 (rejected_nil 8 6 2))))))))))
    (rejected_cons 8 7 1 st_cert_646 _ cert_646 (rejected_cons 8 7 1 st_cert_649 _ cert_649 (rejected_cons 8 7 1 st_cert_652 _ cert_652 (rejected_cons 8 7 1 st_cert_653 _ cert_653 (rejected_nil 8 7 1))))) st_initial_2_911).symm.trans piece_initial_2_911


noncomputable def st_cert_657 : State := S [packed60,packed11,packed34,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_657 : scanFast 8 6 2 st_cert_657 = false := by decide +kernel
theorem cert_657 : scan 8 6 2 st_cert_657 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_657


noncomputable def st_cert_658 : State := S [packed52,packed43,packed11,packed54,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_658 : scanFast 8 7 1 st_cert_658 = false := by decide +kernel
theorem cert_658 : scan 8 7 1 st_cert_658 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_658


noncomputable def st_cert_659 : State := S [packed17,packed43,packed11,packed34,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_659 : scanFast 8 7 1 st_cert_659 = false := by decide +kernel
theorem cert_659 : scan 8 7 1 st_cert_659 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_659


noncomputable def st_cert_660 : State := S [3840#88,packed43,packed11,packed34,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_660 : scanFast 8 6 2 st_cert_660 = false := by decide +kernel
theorem cert_660 : scan 8 6 2 st_cert_660 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_660


noncomputable def st_cert_661 : State := S [packed62,packed43,packed34,packed54,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_661 : scanFast 8 7 1 st_cert_661 = false := by decide +kernel
theorem cert_661 : scan 8 7 1 st_cert_661 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_661


noncomputable def st_cert_662 : State := S [packed12,packed11,packed43,packed34,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_662 : scanFast 8 6 2 st_cert_662 = false := by decide +kernel
theorem cert_662 : scan 8 6 2 st_cert_662 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_662


noncomputable def st_cert_663 : State := S [packed15,packed8,packed43,packed11,packed34,packed54,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_663 : scanFast 8 6 2 st_cert_663 = false := by decide +kernel
theorem cert_663 : scan 8 6 2 st_cert_663 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_663


noncomputable def st_cert_664 : State := S [packed66,packed43,packed11,packed34,packed54,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_664 : scanFast 8 7 1 st_cert_664 = false := by decide +kernel
theorem cert_664 : scan 8 7 1 st_cert_664 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_664


noncomputable def st_cert_665 : State := S [packed35,packed34,packed43,packed11,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_665 : scanFast 8 6 2 st_cert_665 = false := by decide +kernel
theorem cert_665 : scan 8 6 2 st_cert_665 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_665


noncomputable def st_cert_666 : State := S [packed69,packed43,packed11,packed34,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_666 : scanFast 8 7 1 st_cert_666 = false := by decide +kernel
theorem cert_666 : scan 8 7 1 st_cert_666 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_666


noncomputable def st_initial_2_919 : State := S [packed43,packed11,packed34,packed54,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_2_919 : replayFastWith 8 7 2 [st_cert_657,st_cert_660,st_cert_662,st_cert_663,st_cert_665] [st_cert_658,st_cert_659,st_cert_661,st_cert_664,st_cert_666] st_initial_2_919 = false := by decide +kernel
theorem initial_2_919 : scan 9 7 2 st_initial_2_919 = false :=
  (replayFastWith_eq 8 7 2 _ _
    (rejected_cons 8 6 2 st_cert_657 _ cert_657 (rejected_cons 8 6 2 st_cert_660 _ cert_660 (rejected_cons 8 6 2 st_cert_662 _ cert_662 (rejected_cons 8 6 2 st_cert_663 _ cert_663 (rejected_cons 8 6 2 st_cert_665 _ cert_665 (rejected_nil 8 6 2))))))
    (rejected_cons 8 7 1 st_cert_658 _ cert_658 (rejected_cons 8 7 1 st_cert_659 _ cert_659 (rejected_cons 8 7 1 st_cert_661 _ cert_661 (rejected_cons 8 7 1 st_cert_664 _ cert_664 (rejected_cons 8 7 1 st_cert_666 _ cert_666 (rejected_nil 8 7 1)))))) st_initial_2_919).symm.trans piece_initial_2_919


noncomputable def st_cert_668 : State := S [packed56,packed43,packed11,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_668 : scanFast 8 6 2 st_cert_668 = false := by decide +kernel
theorem cert_668 : scan 8 6 2 st_cert_668 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_668


noncomputable def st_cert_669 : State := S [packed13,packed43,packed34,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_669 : scanFast 8 6 2 st_cert_669 = false := by decide +kernel
theorem cert_669 : scan 8 6 2 st_cert_669 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_669


noncomputable def st_cert_670 : State := S [packed44,packed43,packed11,packed34,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_670 : scanFast 8 6 2 st_cert_670 = false := by decide +kernel
theorem cert_670 : scan 8 6 2 st_cert_670 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_670


noncomputable def st_cert_671 : State := S [packed42,packed11,packed34,packed54,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_671 : scanFast 8 7 1 st_cert_671 = false := by decide +kernel
theorem cert_671 : scan 8 7 1 st_cert_671 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_671


noncomputable def st_cert_672 : State := S [packed48,packed43,packed34,packed54,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_672 : scanFast 8 6 2 st_cert_672 = false := by decide +kernel
theorem cert_672 : scan 8 6 2 st_cert_672 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_672


noncomputable def st_cert_673 : State := S [packed46,packed43,packed11,packed34,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_673 : scanFast 8 6 2 st_cert_673 = false := by decide +kernel
theorem cert_673 : scan 8 6 2 st_cert_673 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_673


noncomputable def st_cert_674 : State := S [packed68,packed43,packed11,packed34,packed54,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_674 : scanFast 8 7 1 st_cert_674 = false := by decide +kernel
theorem cert_674 : scan 8 7 1 st_cert_674 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_674


noncomputable def st_cert_675 : State := S [packed3,packed2,packed43,packed11,packed34,packed54,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_675 : scanFast 8 6 2 st_cert_675 = false := by decide +kernel
theorem cert_675 : scan 8 6 2 st_cert_675 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_675


noncomputable def st_cert_676 : State := S [126976#88,packed34,packed43,packed11,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_676 : scanFast 8 6 2 st_cert_676 = false := by decide +kernel
theorem cert_676 : scan 8 6 2 st_cert_676 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_676


noncomputable def st_cert_677 : State := S [packed69,packed43,packed11,packed34,packed54,packed2,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_677 : scanFast 8 7 1 st_cert_677 = false := by decide +kernel
theorem cert_677 : scan 8 7 1 st_cert_677 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_677


noncomputable def st_cert_678 : State := S [packed62,packed43,packed34,packed54,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_678 : scanFast 8 7 1 st_cert_678 = false := by decide +kernel
theorem cert_678 : scan 8 7 1 st_cert_678 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_678


noncomputable def st_cert_679 : State := S [packed56,packed34,packed43,packed11,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_679 : scanFast 8 6 2 st_cert_679 = false := by decide +kernel
theorem cert_679 : scan 8 6 2 st_cert_679 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_679


noncomputable def st_cert_680 : State := S [packed3,14408000370380799#88,packed43,packed11,packed34,packed54,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_680 : scanFast 8 6 2 st_cert_680 = false := by decide +kernel
theorem cert_680 : scan 8 6 2 st_cert_680 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_680


noncomputable def st_initial_2_923 : State := S [packed43,packed11,packed34,packed54,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_2_923 : replayFastWith 8 7 2 [st_cert_668,st_cert_669,st_cert_670,st_cert_672,st_cert_673,st_cert_675,st_cert_676,st_cert_679,st_cert_680] [st_cert_671,st_cert_674,st_cert_677,st_cert_678] st_initial_2_923 = false := by decide +kernel
theorem initial_2_923 : scan 9 7 2 st_initial_2_923 = false :=
  (replayFastWith_eq 8 7 2 _ _
    (rejected_cons 8 6 2 st_cert_668 _ cert_668 (rejected_cons 8 6 2 st_cert_669 _ cert_669 (rejected_cons 8 6 2 st_cert_670 _ cert_670 (rejected_cons 8 6 2 st_cert_672 _ cert_672 (rejected_cons 8 6 2 st_cert_673 _ cert_673 (rejected_cons 8 6 2 st_cert_675 _ cert_675 (rejected_cons 8 6 2 st_cert_676 _ cert_676 (rejected_cons 8 6 2 st_cert_679 _ cert_679 (rejected_cons 8 6 2 st_cert_680 _ cert_680 (rejected_nil 8 6 2))))))))))
    (rejected_cons 8 7 1 st_cert_671 _ cert_671 (rejected_cons 8 7 1 st_cert_674 _ cert_674 (rejected_cons 8 7 1 st_cert_677 _ cert_677 (rejected_cons 8 7 1 st_cert_678 _ cert_678 (rejected_nil 8 7 1))))) st_initial_2_923).symm.trans piece_initial_2_923


noncomputable def st_cert_682 : State := S [packed14,packed43,packed34,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_682 : scanFast 8 6 2 st_cert_682 = false := by decide +kernel
theorem cert_682 : scan 8 6 2 st_cert_682 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_682


noncomputable def st_cert_683 : State := S [packed52,packed43,packed11,packed54,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_683 : scanFast 8 7 1 st_cert_683 = false := by decide +kernel
theorem cert_683 : scan 8 7 1 st_cert_683 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_683


noncomputable def st_cert_684 : State := S [packed64,packed43,packed11,packed34,packed54,packed2,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_684 : scanFast 8 7 1 st_cert_684 = false := by decide +kernel
theorem cert_684 : scan 8 7 1 st_cert_684 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_684


noncomputable def st_cert_685 : State := S [240#88,packed11,packed43,packed34,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_685 : scanFast 8 6 2 st_cert_685 = false := by decide +kernel
theorem cert_685 : scan 8 6 2 st_cert_685 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_685


noncomputable def st_cert_686 : State := S [packed42,packed11,packed34,packed54,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_686 : scanFast 8 7 1 st_cert_686 = false := by decide +kernel
theorem cert_686 : scan 8 7 1 st_cert_686 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_686


noncomputable def st_cert_687 : State := S [packed44,packed43,packed11,packed34,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_687 : scanFast 8 6 2 st_cert_687 = false := by decide +kernel
theorem cert_687 : scan 8 6 2 st_cert_687 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_687


noncomputable def st_cert_688 : State := S [packed61,packed54,packed43,packed11,packed34,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_688 : scanFast 8 6 2 st_cert_688 = false := by decide +kernel
theorem cert_688 : scan 8 6 2 st_cert_688 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_688


noncomputable def st_cert_689 : State := S [packed68,packed43,packed11,packed34,packed54,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_689 : scanFast 8 7 1 st_cert_689 = false := by decide +kernel
theorem cert_689 : scan 8 7 1 st_cert_689 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_689


noncomputable def st_cert_690 : State := S [packed35,packed34,packed43,packed11,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_690 : scanFast 8 6 2 st_cert_690 = false := by decide +kernel
theorem cert_690 : scan 8 6 2 st_cert_690 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_690


noncomputable def st_cert_691 : State := S [packed69,packed43,packed11,packed34,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_691 : scanFast 8 7 1 st_cert_691 = false := by decide +kernel
theorem cert_691 : scan 8 7 1 st_cert_691 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_691


noncomputable def st_initial_2_925 : State := S [packed43,packed11,packed34,packed54,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_2_925 : replayFastWith 8 7 2 [st_cert_682,st_cert_685,st_cert_687,st_cert_688,st_cert_690] [st_cert_683,st_cert_684,st_cert_686,st_cert_689,st_cert_691] st_initial_2_925 = false := by decide +kernel
theorem initial_2_925 : scan 9 7 2 st_initial_2_925 = false :=
  (replayFastWith_eq 8 7 2 _ _
    (rejected_cons 8 6 2 st_cert_682 _ cert_682 (rejected_cons 8 6 2 st_cert_685 _ cert_685 (rejected_cons 8 6 2 st_cert_687 _ cert_687 (rejected_cons 8 6 2 st_cert_688 _ cert_688 (rejected_cons 8 6 2 st_cert_690 _ cert_690 (rejected_nil 8 6 2))))))
    (rejected_cons 8 7 1 st_cert_683 _ cert_683 (rejected_cons 8 7 1 st_cert_684 _ cert_684 (rejected_cons 8 7 1 st_cert_686 _ cert_686 (rejected_cons 8 7 1 st_cert_689 _ cert_689 (rejected_cons 8 7 1 st_cert_691 _ cert_691 (rejected_nil 8 7 1)))))) st_initial_2_925).symm.trans piece_initial_2_925


noncomputable def st_cert_693 : State := S [packed68,packed43,packed11,packed34,packed54,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_693 : scanFast 8 7 1 st_cert_693 = false := by decide +kernel
theorem cert_693 : scan 8 7 1 st_cert_693 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_693


noncomputable def st_cert_694 : State := S [packed66,packed43,packed11,packed34,packed54,packed2,packed8]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_694 : scanFast 8 7 1 st_cert_694 = false := by decide +kernel
theorem cert_694 : scan 8 7 1 st_cert_694 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_694


noncomputable def st_cert_695 : State := S [packed62,packed43,packed34,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_695 : scanFast 8 7 1 st_cert_695 = false := by decide +kernel
theorem cert_695 : scan 8 7 1 st_cert_695 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_695


noncomputable def st_initial_2_926 : State := S [packed43,packed11,packed34,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_2_926 : replayFastWith 8 7 2 [] [st_cert_693,st_cert_694,st_cert_695] st_initial_2_926 = false := by decide +kernel
theorem initial_2_926 : scan 9 7 2 st_initial_2_926 = false :=
  (replayFastWith_eq 8 7 2 _ _
    (rejected_nil 8 6 2)
    (rejected_cons 8 7 1 st_cert_693 _ cert_693 (rejected_cons 8 7 1 st_cert_694 _ cert_694 (rejected_cons 8 7 1 st_cert_695 _ cert_695 (rejected_nil 8 7 1)))) st_initial_2_926).symm.trans piece_initial_2_926


noncomputable def st_initial_2_927 : State := S [packed43,packed11,packed34,packed54,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_2_927 : scanFast 9 7 2 st_initial_2_927 = false := by decide +kernel
theorem initial_2_927 : scan 9 7 2 st_initial_2_927 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_2_927


noncomputable def st_initial_2_943 : State := S [packed43,packed11,packed34,packed18,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_2_943 : scanFast 9 7 2 st_initial_2_943 = false := by decide +kernel
theorem initial_2_943 : scan 9 7 2 st_initial_2_943 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_2_943


noncomputable def st_initial_2_951 : State := S [packed43,packed11,packed34,packed18,packed54,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_2_951 : scanFast 9 7 2 st_initial_2_951 = false := by decide +kernel
theorem initial_2_951 : scan 9 7 2 st_initial_2_951 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_2_951


noncomputable def st_initial_2_955 : State := S [packed43,packed11,packed34,packed18,packed54,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_2_955 : scanFast 9 7 2 st_initial_2_955 = false := by decide +kernel
theorem initial_2_955 : scan 9 7 2 st_initial_2_955 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_2_955


noncomputable def st_initial_2_957 : State := S [packed43,packed11,packed34,packed18,packed54,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_2_957 : scanFast 9 7 2 st_initial_2_957 = false := by decide +kernel
theorem initial_2_957 : scan 9 7 2 st_initial_2_957 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_2_957


noncomputable def st_initial_2_958 : State := S [packed43,packed11,packed34,packed18,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_2_958 : scanFast 9 7 2 st_initial_2_958 = false := by decide +kernel
theorem initial_2_958 : scan 9 7 2 st_initial_2_958 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_2_958


noncomputable def st_initial_2_975 : State := S [packed43,packed11,packed34,packed24,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_2_975 : scanFast 9 7 2 st_initial_2_975 = false := by decide +kernel
theorem initial_2_975 : scan 9 7 2 st_initial_2_975 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_2_975


noncomputable def st_initial_2_983 : State := S [packed43,packed11,packed34,packed24,packed54,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_2_983 : scanFast 9 7 2 st_initial_2_983 = false := by decide +kernel
theorem initial_2_983 : scan 9 7 2 st_initial_2_983 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_2_983


noncomputable def st_initial_2_987 : State := S [packed43,packed11,packed34,packed24,packed54,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_2_987 : scanFast 9 7 2 st_initial_2_987 = false := by decide +kernel
theorem initial_2_987 : scan 9 7 2 st_initial_2_987 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_2_987


noncomputable def st_initial_2_989 : State := S [packed43,packed11,packed34,packed24,packed54,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_2_989 : scanFast 9 7 2 st_initial_2_989 = false := by decide +kernel
theorem initial_2_989 : scan 9 7 2 st_initial_2_989 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_2_989


noncomputable def st_initial_2_990 : State := S [packed43,packed11,packed34,packed24,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_2_990 : scanFast 9 7 2 st_initial_2_990 = false := by decide +kernel
theorem initial_2_990 : scan 9 7 2 st_initial_2_990 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_2_990


noncomputable def st_initial_3_911 : State := S [packed43,packed11,packed34,packed2,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_3_911 : scanFast 9 6 3 st_initial_3_911 = false := by decide +kernel
theorem initial_3_911 : scan 9 6 3 st_initial_3_911 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_3_911


noncomputable def st_initial_3_919 : State := S [packed43,packed11,packed34,packed54,packed8,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_3_919 : scanFast 9 6 3 st_initial_3_919 = false := by decide +kernel
theorem initial_3_919 : scan 9 6 3 st_initial_3_919 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_3_919


noncomputable def st_initial_3_923 : State := S [packed43,packed11,packed34,packed54,packed2,packed5,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_3_923 : scanFast 9 6 3 st_initial_3_923 = false := by decide +kernel
theorem initial_3_923 : scan 9 6 3 st_initial_3_923 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_3_923


noncomputable def st_initial_3_925 : State := S [packed43,packed11,packed34,packed54,packed2,packed8,14408000370380799#88]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_3_925 : scanFast 9 6 3 st_initial_3_925 = false := by decide +kernel
theorem initial_3_925 : scan 9 6 3 st_initial_3_925 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_3_925


noncomputable def st_initial_3_926 : State := S [packed43,packed11,packed34,packed54,packed2,packed8,packed5]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_3_926 : scanFast 9 6 3 st_initial_3_926 = false := by decide +kernel
theorem initial_3_926 : scan 9 6 3 st_initial_3_926 = false := by
  rw [← scanFast_eq 9]
  exact piece_initial_3_926

end Physical73538

namespace Physical73538
open Prototype73538

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem allRoots_0 : roots 9 0 raw = [[packed5,packed8,packed2,packed54,packed18,packed24,packed34,packed11,packed43],[14408000370380799#88,packed5,packed8,packed2,packed54,packed18,packed24,packed34,packed11,packed43]] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject_0 : optSearch 9 0 raw = false := by
  unfold optSearch
  rw [allRoots_0]
  apply List.any_eq_false.mpr
  intro ws hw h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rw [closed_input] at h
  rcases hw with rfl | rfl
  · exact Bool.noConfusion (h.symm.trans initial_0_1022)
  · exact Bool.noConfusion (h.symm.trans initial_0_1023)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem allRoots_1 : roots 8 1 raw = [[14408000370380799#88,packed5,packed8,packed2,packed18,packed24,packed34,packed11],[14408000370380799#88,packed5,packed8,packed54,packed18,packed24,packed34,packed11],[14408000370380799#88,packed5,packed2,packed54,packed18,packed24,packed34,packed11],[14408000370380799#88,packed8,packed2,packed54,packed18,packed24,packed34,packed11],[packed5,packed8,packed2,packed54,packed18,packed24,packed34,packed11],[14408000370380799#88,packed5,packed8,packed2,packed54,packed18,packed24,packed34,packed11],[14408000370380799#88,packed5,packed8,packed2,packed18,packed24,packed34,packed43],[14408000370380799#88,packed5,packed8,packed54,packed18,packed24,packed34,packed43],[14408000370380799#88,packed5,packed2,packed54,packed18,packed24,packed34,packed43],[14408000370380799#88,packed8,packed2,packed54,packed18,packed24,packed34,packed43],[packed5,packed8,packed2,packed54,packed18,packed24,packed34,packed43],[14408000370380799#88,packed5,packed8,packed2,packed54,packed18,packed24,packed34,packed43],[14408000370380799#88,packed5,packed8,packed2,packed18,packed24,packed11,packed43],[14408000370380799#88,packed5,packed8,packed54,packed18,packed24,packed11,packed43],[14408000370380799#88,packed5,packed2,packed54,packed18,packed24,packed11,packed43],[14408000370380799#88,packed8,packed2,packed54,packed18,packed24,packed11,packed43],[packed5,packed8,packed2,packed54,packed18,packed24,packed11,packed43],[14408000370380799#88,packed5,packed8,packed2,packed54,packed18,packed24,packed11,packed43],[14408000370380799#88,packed5,packed8,packed2,packed34,packed11,packed43],[14408000370380799#88,packed5,packed8,packed54,packed34,packed11,packed43],[14408000370380799#88,packed5,packed2,packed54,packed34,packed11,packed43],[14408000370380799#88,packed8,packed2,packed54,packed34,packed11,packed43],[packed5,packed8,packed2,packed54,packed34,packed11,packed43],[14408000370380799#88,packed5,packed8,packed2,packed54,packed34,packed11,packed43],[14408000370380799#88,packed5,packed8,packed2,packed18,packed34,packed11,packed43],[14408000370380799#88,packed5,packed8,packed54,packed18,packed34,packed11,packed43],[14408000370380799#88,packed5,packed2,packed54,packed18,packed34,packed11,packed43],[14408000370380799#88,packed8,packed2,packed54,packed18,packed34,packed11,packed43],[packed5,packed8,packed2,packed54,packed18,packed34,packed11,packed43],[14408000370380799#88,packed5,packed8,packed2,packed54,packed18,packed34,packed11,packed43],[14408000370380799#88,packed5,packed8,packed2,packed24,packed34,packed11,packed43],[14408000370380799#88,packed5,packed8,packed54,packed24,packed34,packed11,packed43],[14408000370380799#88,packed5,packed2,packed54,packed24,packed34,packed11,packed43],[14408000370380799#88,packed8,packed2,packed54,packed24,packed34,packed11,packed43],[packed5,packed8,packed2,packed54,packed24,packed34,packed11,packed43],[14408000370380799#88,packed5,packed8,packed2,packed54,packed24,packed34,packed11,packed43],[14408000370380799#88,packed5,packed8,packed2,packed18,packed24,packed34,packed11,packed43],[14408000370380799#88,packed5,packed8,packed54,packed18,packed24,packed34,packed11,packed43],[14408000370380799#88,packed5,packed2,packed54,packed18,packed24,packed34,packed11,packed43],[14408000370380799#88,packed8,packed2,packed54,packed18,packed24,packed34,packed11,packed43],[packed5,packed8,packed2,packed54,packed18,packed24,packed34,packed11,packed43]] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject_1 : optSearch 8 1 raw = false := by
  unfold optSearch
  rw [allRoots_1]
  apply List.any_eq_false.mpr
  intro ws hw h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rw [closed_input] at h
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans initial_1_495)
  · exact Bool.noConfusion (h.symm.trans initial_1_503)
  · exact Bool.noConfusion (h.symm.trans initial_1_507)
  · exact Bool.noConfusion (h.symm.trans initial_1_509)
  · exact Bool.noConfusion (h.symm.trans initial_1_510)
  · exact Bool.noConfusion (h.symm.trans initial_1_511)
  · exact Bool.noConfusion (h.symm.trans initial_1_751)
  · exact Bool.noConfusion (h.symm.trans initial_1_759)
  · exact Bool.noConfusion (h.symm.trans initial_1_763)
  · exact Bool.noConfusion (h.symm.trans initial_1_765)
  · exact Bool.noConfusion (h.symm.trans initial_1_766)
  · exact Bool.noConfusion (h.symm.trans initial_1_767)
  · exact Bool.noConfusion (h.symm.trans initial_1_879)
  · exact Bool.noConfusion (h.symm.trans initial_1_887)
  · exact Bool.noConfusion (h.symm.trans initial_1_891)
  · exact Bool.noConfusion (h.symm.trans initial_1_893)
  · exact Bool.noConfusion (h.symm.trans initial_1_894)
  · exact Bool.noConfusion (h.symm.trans initial_1_895)
  · exact Bool.noConfusion (h.symm.trans initial_1_911)
  · exact Bool.noConfusion (h.symm.trans initial_1_919)
  · exact Bool.noConfusion (h.symm.trans initial_1_923)
  · exact Bool.noConfusion (h.symm.trans initial_1_925)
  · exact Bool.noConfusion (h.symm.trans initial_1_926)
  · exact Bool.noConfusion (h.symm.trans initial_1_927)
  · exact Bool.noConfusion (h.symm.trans initial_1_943)
  · exact Bool.noConfusion (h.symm.trans initial_1_951)
  · exact Bool.noConfusion (h.symm.trans initial_1_955)
  · exact Bool.noConfusion (h.symm.trans initial_1_957)
  · exact Bool.noConfusion (h.symm.trans initial_1_958)
  · exact Bool.noConfusion (h.symm.trans initial_1_959)
  · exact Bool.noConfusion (h.symm.trans initial_1_975)
  · exact Bool.noConfusion (h.symm.trans initial_1_983)
  · exact Bool.noConfusion (h.symm.trans initial_1_987)
  · exact Bool.noConfusion (h.symm.trans initial_1_989)
  · exact Bool.noConfusion (h.symm.trans initial_1_990)
  · exact Bool.noConfusion (h.symm.trans initial_1_991)
  · exact Bool.noConfusion (h.symm.trans initial_1_1007)
  · exact Bool.noConfusion (h.symm.trans initial_1_1015)
  · exact Bool.noConfusion (h.symm.trans initial_1_1019)
  · exact Bool.noConfusion (h.symm.trans initial_1_1021)
  · exact Bool.noConfusion (h.symm.trans initial_1_1022)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem allRoots_2 : roots 7 2 raw = [[14408000370380799#88,packed5,packed8,packed2,packed18,packed24,packed34,packed11],[14408000370380799#88,packed5,packed8,packed54,packed18,packed24,packed34,packed11],[14408000370380799#88,packed5,packed2,packed54,packed18,packed24,packed34,packed11],[14408000370380799#88,packed8,packed2,packed54,packed18,packed24,packed34,packed11],[packed5,packed8,packed2,packed54,packed18,packed24,packed34,packed11],[14408000370380799#88,packed5,packed8,packed2,packed18,packed24,packed34,packed43],[14408000370380799#88,packed5,packed8,packed54,packed18,packed24,packed34,packed43],[14408000370380799#88,packed5,packed2,packed54,packed18,packed24,packed34,packed43],[14408000370380799#88,packed8,packed2,packed54,packed18,packed24,packed34,packed43],[packed5,packed8,packed2,packed54,packed18,packed24,packed34,packed43],[14408000370380799#88,packed5,packed8,packed2,packed18,packed24,packed11,packed43],[14408000370380799#88,packed5,packed8,packed54,packed18,packed24,packed11,packed43],[14408000370380799#88,packed5,packed2,packed54,packed18,packed24,packed11,packed43],[14408000370380799#88,packed8,packed2,packed54,packed18,packed24,packed11,packed43],[packed5,packed8,packed2,packed54,packed18,packed24,packed11,packed43],[14408000370380799#88,packed5,packed8,packed2,packed34,packed11,packed43],[14408000370380799#88,packed5,packed8,packed54,packed34,packed11,packed43],[14408000370380799#88,packed5,packed2,packed54,packed34,packed11,packed43],[14408000370380799#88,packed8,packed2,packed54,packed34,packed11,packed43],[packed5,packed8,packed2,packed54,packed34,packed11,packed43],[14408000370380799#88,packed5,packed8,packed2,packed54,packed34,packed11,packed43],[14408000370380799#88,packed5,packed8,packed2,packed18,packed34,packed11,packed43],[14408000370380799#88,packed5,packed8,packed54,packed18,packed34,packed11,packed43],[14408000370380799#88,packed5,packed2,packed54,packed18,packed34,packed11,packed43],[14408000370380799#88,packed8,packed2,packed54,packed18,packed34,packed11,packed43],[packed5,packed8,packed2,packed54,packed18,packed34,packed11,packed43],[14408000370380799#88,packed5,packed8,packed2,packed24,packed34,packed11,packed43],[14408000370380799#88,packed5,packed8,packed54,packed24,packed34,packed11,packed43],[14408000370380799#88,packed5,packed2,packed54,packed24,packed34,packed11,packed43],[14408000370380799#88,packed8,packed2,packed54,packed24,packed34,packed11,packed43],[packed5,packed8,packed2,packed54,packed24,packed34,packed11,packed43]] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject_2 : optSearch 7 2 raw = false := by
  unfold optSearch
  rw [allRoots_2]
  apply List.any_eq_false.mpr
  intro ws hw h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rw [closed_input] at h
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans initial_2_495)
  · exact Bool.noConfusion (h.symm.trans initial_2_503)
  · exact Bool.noConfusion (h.symm.trans initial_2_507)
  · exact Bool.noConfusion (h.symm.trans initial_2_509)
  · exact Bool.noConfusion (h.symm.trans initial_2_510)
  · exact Bool.noConfusion (h.symm.trans initial_2_751)
  · exact Bool.noConfusion (h.symm.trans initial_2_759)
  · exact Bool.noConfusion (h.symm.trans initial_2_763)
  · exact Bool.noConfusion (h.symm.trans initial_2_765)
  · exact Bool.noConfusion (h.symm.trans initial_2_766)
  · exact Bool.noConfusion (h.symm.trans initial_2_879)
  · exact Bool.noConfusion (h.symm.trans initial_2_887)
  · exact Bool.noConfusion (h.symm.trans initial_2_891)
  · exact Bool.noConfusion (h.symm.trans initial_2_893)
  · exact Bool.noConfusion (h.symm.trans initial_2_894)
  · exact Bool.noConfusion (h.symm.trans initial_2_911)
  · exact Bool.noConfusion (h.symm.trans initial_2_919)
  · exact Bool.noConfusion (h.symm.trans initial_2_923)
  · exact Bool.noConfusion (h.symm.trans initial_2_925)
  · exact Bool.noConfusion (h.symm.trans initial_2_926)
  · exact Bool.noConfusion (h.symm.trans initial_2_927)
  · exact Bool.noConfusion (h.symm.trans initial_2_943)
  · exact Bool.noConfusion (h.symm.trans initial_2_951)
  · exact Bool.noConfusion (h.symm.trans initial_2_955)
  · exact Bool.noConfusion (h.symm.trans initial_2_957)
  · exact Bool.noConfusion (h.symm.trans initial_2_958)
  · exact Bool.noConfusion (h.symm.trans initial_2_975)
  · exact Bool.noConfusion (h.symm.trans initial_2_983)
  · exact Bool.noConfusion (h.symm.trans initial_2_987)
  · exact Bool.noConfusion (h.symm.trans initial_2_989)
  · exact Bool.noConfusion (h.symm.trans initial_2_990)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem allRoots_3 : roots 6 3 raw = [[14408000370380799#88,packed5,packed8,packed2,packed34,packed11,packed43],[14408000370380799#88,packed5,packed8,packed54,packed34,packed11,packed43],[14408000370380799#88,packed5,packed2,packed54,packed34,packed11,packed43],[14408000370380799#88,packed8,packed2,packed54,packed34,packed11,packed43],[packed5,packed8,packed2,packed54,packed34,packed11,packed43]] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject_3 : optSearch 6 3 raw = false := by
  unfold optSearch
  rw [allRoots_3]
  apply List.any_eq_false.mpr
  intro ws hw h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rw [closed_input] at h
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans initial_3_911)
  · exact Bool.noConfusion (h.symm.trans initial_3_919)
  · exact Bool.noConfusion (h.symm.trans initial_3_923)
  · exact Bool.noConfusion (h.symm.trans initial_3_925)
  · exact Bool.noConfusion (h.symm.trans initial_3_926)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem allRoots_4 : roots 5 4 raw = [] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject_4 : optSearch 5 4 raw = false := by
  unfold optSearch
  rw [allRoots_4]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem allRoots_5 : roots 4 5 raw = [] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject_5 : optSearch 4 5 raw = false := by
  unfold optSearch
  rw [allRoots_5]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem allRoots_6 : roots 3 6 raw = [] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject_6 : optSearch 3 6 raw = false := by
  unfold optSearch
  rw [allRoots_6]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem allRoots_7 : roots 2 7 raw = [] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject_7 : optSearch 2 7 raw = false := by
  unfold optSearch
  rw [allRoots_7]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem allRoots_8 : roots 1 8 raw = [] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject_8 : optSearch 1 8 raw = false := by
  unfold optSearch
  rw [allRoots_8]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem allRoots_9 : roots 0 9 raw = [] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject_9 : optSearch 0 9 raw = false := by
  unfold optSearch
  rw [allRoots_9]
  rfl

theorem rejectAll : ∀ u : Fin 10, optSearch (9-u.val) u.val raw = false := by
  intro u
  fin_cases u
  · exact reject_0
  · exact reject_1
  · exact reject_2
  · exact reject_3
  · exact reject_4
  · exact reject_5
  · exact reject_6
  · exact reject_7
  · exact reject_8
  · exact reject_9

end Physical73538

end PEqualNP.Outside.L_meta_73538_aux

theorem PEqualNP.Outside.L_meta_73538 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755555 (5 * i.val + j.val)) C)) :=
  PEqualNP.Outside.L_meta_73538_aux.Physical73538.conditional_opt
    PEqualNP.Outside.L_meta_73538_aux.Physical73538.rejectAll
