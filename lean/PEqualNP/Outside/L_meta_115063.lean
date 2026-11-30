import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115063_aux

section SearchFromLMeta114520AndLMeta73538

namespace Physical115063

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

abbrev W := BitVec 256
def goal : W := (-1 : BitVec 128) ++ (0 : BitVec 128)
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


end Physical115063

namespace Physical115063

def directed (i : Fin 128) (w : W) : Prop :=
  w.getLsbD (128+i.val) = true ∧ w.getLsbD i.val = false

def separates (i : Fin 128) (w : W) : Prop :=
  w.getLsbD (128+i.val) ≠ w.getLsbD i.val

def slot (u : Nat) (i : Fin 128) (w : W) : Prop :=
  if u = 0 then directed i w else separates i w

theorem binary_slot (u : Nat) (i : Fin 128) (a b z : W) (hz : z ∈ ops a b)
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

theorem unary_slot (u : Nat) (nonzero : u ≠ 0) (i : Fin 128) (a : W)
    (h : slot u i (~~~a)) : slot u i a := by
  have hi : i.val < 256 := by omega
  have hi' : 128+i.val < 256 := by omega
  simp only [slot,nonzero,ite_false,separates,BitVec.getLsbD_not,hi,hi',decide_true,
    Bool.true_and] at *
  intro eq
  exact h (congrArg Bool.not eq)

set_option maxRecDepth 16000 in
theorem goal_slot (u : Nat) (i : Fin 128) : slot u i goal := by
  have hd : ∀ j : Fin 128, directed j goal := by unfold directed; decide +kernel
  have hs : ∀ j : Fin 128, separates j goal := by unfold separates; decide +kernel
  by_cases hu : u = 0 <;> simp only [slot,hu,ite_true,ite_false,hd,hs]

theorem live_slot {b u budget : Nat} {s : Finset W} (h : Live b u s) (count : u ≤ budget)
    (i : Fin 128) : ∃ w ∈ s, slot budget i w := by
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

def mask (u : Nat) (w : W) : BitVec 128 :=
  if u = 0 then ((w >>> 128) &&& ~~~w).setWidth 128
  else ((w >>> 128) ^^^ w).setWidth 128

def combined (u : Nat) (ws : List W) : BitVec 128 :=
  ws.foldr (fun w r => mask u w ||| r) 0

theorem mask_slot (u : Nat) (i : Fin 128) (w : W) :
    (mask u w).getLsbD i.val = true ↔ slot u i w := by
  have hi : i.val < 256 := by omega
  have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
  by_cases hu : u = 0
  · simp [mask,slot,hu,directed,i.isLt,hi,Nat.add_comm]
  · simp [mask,slot,hu,separates,i.isLt,hi,Nat.add_comm,bx]

theorem combined_slot (u : Nat) (ws : List W) (i : Fin 128) :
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
  change (combined budget ws)[j] = (BitVec.allOnes 128)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hb

end Physical115063

namespace Physical115063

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

end Physical115063

namespace Physical115063

section PackedInputValues

def packed0 : W := (24969767550976#64 ++ 102208924270198784#64) ++ (55738856032436224#64 ++ 27872862429773824#64)
def packed1 : W := (24969769008347#64 ++ 11096869481840902144#64) ++ (55738856032832539#64 ++ 9799832789158199296#64)
def packed2 : W := (72159742255988736#64 ++ 4741864067827236864#64) ++ (46365057730215936#64 ++ 111596302755692544#64)
def packed3 : W := (72163147152130560#64 ++ 4611757503863062528#64) ++ (10144147054417412096#64 ++ 0#64)
def packed4 : W := (145524833019634824#64 ++ 11106178263575472463#64) ++ (0#64 ++ 0#64)
def packed5 : W := (585480424160749440#64 ++ 51123452550897664#64) ++ (8293449082547004288#64 ++ 477913088#64)
def packed6 : W := (585503102124196352#64 ++ 144010331954888704#64) ++ (18647682847342592#64 ++ 143974450587500544#64)
def packed7 : W := (657606128942744064#64 ++ 4653592281833029632#64) ++ (10097556135128072192#64 ++ 116242325109211136#64)
def packed8 : W := (657608399002829312#64 ++ 4662901063490748416#64) ++ (10097492577061175296#64 ++ 125101123043328#64)
def packed9 : W := (657631098710295040#64 ++ 4755801206103228416#64) ++ (10153294991160508416#64 ++ 144115187538984960#64)
def packed10 : W := (1441314630224052305#64 ++ 90085255456753168#64) ++ (18646650983481468#64 ++ 139626981669996288#64)
def packed11 : W := (1441316831394922585#64 ++ 99112520875249488#64) ++ (18583951975514136#64 ++ 27028194859156224#64)
def packed12 : W := (2328383685316057090#64 ++ 92886879803998240#64) ++ (18647682849381376#64 ++ 143974450646450176#64)
def packed13 : W := (2328385953058929794#64 ++ 102175554112299040#64) ++ (18584151691496448#64 ++ 27866022719619072#64)
def packed14 : W := (2913864109476806530#64 ++ 144010332354895904#64) ++ (8312096765396385664#64 ++ 143974451124363264#64)
def packed15 : W := (3131480550596984450#64 ++ 15712918568029904943#64) ++ (13802689499184037763#64 ++ 18306992022114787391#64)
def packed16 : W := (3769676325306243155#64 ++ 92900142663009840#64) ++ (37217120988696675#64 ++ 9334845164277072952#64)
def packed17 : W := (3769676325306243155#64 ++ 92900142663009840#64) ++ (55802414101372031#64 ++ 9943822875633092410#64)
def packed18 : W := (3769676325440469075#64 ++ 10469211315032755772#64) ++ (37154697865330691#64 ++ 9223372277372944440#64)
def packed19 : W := (3841813367855315059#64 ++ 17424000618888896060#64) ++ (8339814140278796387#64 ++ 17405418872362638396#64)
def packed20 : W := (3915201158325877979#64 ++ 11199078406238482303#64) ++ (55738856032832539#64 ++ 9827705651613238074#64)
def packed21 : W := (3915201158325877979#64 ++ 11199078406238482303#64) ++ (55802414101372031#64 ++ 9943822875633092410#64)
def packed22 : W := (4427284721044553715#64 ++ 17437934181081415228#64) ++ (8358399425841725411#64 ++ 17437929232205347900#64)
def packed23 : W := (4427284724309072467#64 ++ 4755801206153758256#64) ++ (10153294991162547327#64 ++ 9943947976756135738#64)
def packed24 : W := (4427284724309621363#64 ++ 17437937757164887612#64) ++ (18446744073709088867#64 ++ 17437937757145930812#64)
def packed25 : W := (4500644140115034112#64 ++ 144043702367547263#64) ++ (4625407923542032384#64 ++ 144115188075855871#64)
def packed26 : W := (4500679314743754715#64 ++ 11240913184481079167#64) ++ (8349251469737721755#64 ++ 9943814080017982266#64)
def packed27 : W := (4572807287268622043#64 ++ 15852670688071511935#64) ++ (10153294991160904731#64 ++ 9943947976722449210#64)
def packed28 : W := (13873948892888514860#64 ++ 2643740250222893504#64) ++ (4625407923542032384#64 ++ 125069924767936#64)
def packed29 : W := (13873970904865653117#64 ++ 2594144853893845120#64) ++ (18646650983481468#64 ++ 0#64)
def packed30 : W := (13946074963825509156#64 ++ 7205830889501102208#64) ++ (13765597294134686692#64 ++ 8502796096475496448#64)
def packed31 : W := (13946077233885734828#64 ++ 18302700371342004352#64) ++ (13765533736066147200#64 ++ 8502796096475496448#64)
def packed32 : W := (13946099933594517503#64 ++ 18302700371342004352#64) ++ (13821336150167519231#64 ++ 18302628885633695744#64)
def packed33 : W := (14531542915383673636#64 ++ 7247665667471069312#64) ++ (18390941659608179584#64 ++ 8502921198076459205#64)
def packed34 : W := (14531542915383673636#64 ++ 7247665667471069312#64) ++ (18391005217676719076#64 ++ 8619038422096313541#64)
def packed35 : W := (14531567885152681983#64 ++ 18446744073582170240#64) ++ (13830484086910615551#64 ++ 18446744073172680704#64)
def packed36 : W := (14604930705854236556#64 ++ 1022743454820655555#64) ++ (10106929933430755228#64 ++ 1041325201346913219#64)
def packed37 : W := (14677067748403308460#64 ++ 18353843931046541775#64) ++ (18390941659608179584#64 ++ 8502921198076459205#64)
def packed38 : W := (14677090448110774188#64 ++ 18446744073659021775#64) ++ (18446744073707512704#64 ++ 8646911284492400837#64)
def packed39 : W := (14677090448112091135#64 ++ 18353843931046541775#64) ++ (18446744073709551615#64 ++ 18302753987234658501#64)
def packed40 : W := (15315263523112567165#64 ++ 2733825505679646672#64) ++ (4644054574525513852#64 ++ 139752051594764224#64)
def packed41 : W := (15387392551841431551#64 ++ 18442381023127805904#64) ++ (18446744073709551615#64 ++ 18442380937228459968#64)
def packed42 : W := (15532879964232745085#64 ++ 18302733741354655711#64) ++ (10134647308313165951#64 ++ 18302769622585188351#64)
def packed43 : W := (15972860503399580541#64 ++ 7349874591868149712#64) ++ (14769554977961476220#64 ++ 144115188074815424#64)
def packed44 : W := (16118382378627360765#64 ++ 18443929186503294943#64) ++ (18409588310591661052#64 ++ 8642548179746455493#64)
def packed45 : W := (16859928892503228415#64 ++ 18446710703424270496#64) ++ (18437596136966455295#64 ++ 18446603336758059008#64)
def packed46 : W := (17005451433719365550#64 ++ 18446730810850540015#64) ++ (18409589342457560960#64 ++ 8646895648722909381#64)
def packed47 : W := (17715753456060332415#64 ++ 17725745917107052540#64) ++ (8358399192839745663#64 ++ 17436952591001853948#64)
def packed48 : W := (17715753559191977983#64 ++ 18395600514005014192#64) ++ (13821336150167519231#64 ++ 18446618972108588858#64)
def packed49 : W := (17715753559191977983#64 ++ 18432808034935709372#64) ++ (18446744073709551615#64 ++ 18414225188893629500#64)
def packed50 : W := (17789112974999256575#64 ++ 13690942867606323199#64) ++ (8293449082549043199#64 ++ 18302628886170566655#64)
def packed51 : W := (17789147850043522559#64 ++ 13833791391042879487#64) ++ (4681209478582832255#64 ++ 9940429508348846074#64)
def packed52 : W := (17861276122151387135#64 ++ 18404909295739584511#64) ++ (13821336150167519231#64 ++ 18330501748088734522#64)
def packed53 : W := (18229093547726864383#64 ++ 2738188514922332144#64) ++ (8321244735425478652#64 ++ 144114913734819776#64)
def packed54 : W := (18301219240824142711#64 ++ 17716876982503825084#64) ++ (18428159915542049767#64 ++ 17842410699469257981#64)
def packed55 : W := (18446744073709551615#64 ++ 18446744073709551615#64) ++ (18428158780596876259#64 ++ 17837766362353532157#64)
def packed56 : W := (18446744073709551615#64 ++ 18446744073709551615#64) ++ (18446680515641012123#64 ++ 18330626849689697279#64)

end PackedInputValues

end Physical115063

namespace NewGraph115063
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def targetTable : Nat := 16927600160639871624 * 2 ^ 64 + 16927562639235139720

def target (x : Fin 7 → Bool) : Bool :=
  Nat.testBit targetTable (∑ i : Fin 7, if x i then 2 ^ (i : Nat) else 0)

def witness : Circuit := ⟨[
  ⟨.and, [2,6]⟩, ⟨.or, [4,7]⟩, ⟨.and, [5,8]⟩,
  ⟨.and, [3,6]⟩, ⟨.or, [9,10]⟩, ⟨.and, [0,11]⟩,
  ⟨.or, [3,4]⟩, ⟨.and, [2,13]⟩, ⟨.or, [0,14]⟩,
  ⟨.and, [1,15]⟩, ⟨.or, [12,16]⟩
],17⟩

theorem witnessMono : Monotone2 witness := by simp [witness,Monotone2]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem witnessEval : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by
  decide +kernel

theorem witnessSize : witness.size = 11 := rfl

end NewGraph115063

namespace NewGraph115063
open Physical115063
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def bit (k : Fin 256) (z : W) : Bool := z[k.val]
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem read_bit (w : List W) (i : ℕ) (k : Fin 256) :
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
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 256) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#256)[k.val] = false; simp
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
    change holds av (~~~(0#256) &&& b)
    rw [BitVec.not_zero, BitVec.allOnes_and]
    exact hb
  rcases hb with rfl | rfl | lb
  · exact Or.inl (by simp [holds])
  · left
    change holds av (a &&& ~~~(0#256))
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
    change holds av (~~~(0#256) ||| b)
    rw [BitVec.not_zero, BitVec.allOnes_or]
    exact .inr (.inl BitVec.not_zero.symm)
  rcases hb with rfl | rfl | lb
  · exact Or.inl (by simpa using (show holds av a from .inr (.inr la)))
  · left
    change holds av (a ||| ~~~(0#256))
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
  · change outcome av (w.getD i 0 &&& ~~~(0#256))
    rw [BitVec.not_zero, BitVec.and_allOnes]
    exact .inl (read_available hw i)
  · change outcome av (w.getD i 0 ||| (0#256))
    rw [BitVec.or_zero]
    exact .inl (read_available hw i)
  · change outcome av (w.getD i 0 &&& (w.getD j 0 &&& ~~~(0#256)))
    rw [BitVec.not_zero, BitVec.and_allOnes]
    exact and_outcome (read_available hw i) (read_available hw j)
  · change outcome av (w.getD i 0 ||| (w.getD j 0 ||| (0#256)))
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
    have tailEval (k : Fin 256) :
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

def raw : List W := [packed37,
  packed20,
  packed19,
  packed40,
  packed14,
  packed9,
  packed32]
theorem raw_unique : raw.Nodup := by decide +kernel

def sample (k : Fin 256) (i : Fin 7) : Bool := bit k (raw.getD i.val 0)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem actualInputs : ∀ k : Fin 256, List.ofFn (sample k) = raw.map (bit k) := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem actualTarget : ∀ k : Fin 256, target (sample k) = bit k goal := by
  decide +kernel

theorem bridge (C : Circuit) (model : FanInTwo C)
    (spec : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = target x) :
    Build (binaryCost C.gates) (unaryCost C.gates) raw.toFinset := by
  apply compile C.gates C.output
  · intro g hg
    simpa only [legal,Set.mem_insert_iff,Set.mem_singleton_iff] using model g hg
  · exact fun w hw => .inr (.inr (List.mem_toFinset.mpr hw))
  · intro k
    change C.eval (raw.map (bit k)) = bit k goal
    rw [← actualInputs,spec,actualTarget]

end NewGraph115063

namespace PackedReplay115063

noncomputable section

section PackedCutsWithCreditToLMeta73898

abbrev State := List (Nat × Nat × Nat)
def lineMask : Nat := 2^128-1
def wordMask : Nat := 2^256-1
def outputMask : Nat := lineMask <<< 128

def force (w : Nat) (next : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (next 0) (fun x _ => next (x+1)) w

def orB (a b : Bool) : Bool := Bool.rec b true a

def mask0 (w : Nat) : Nat := Nat.land (w >>> 128) (lineMask-(w &&& lineMask))
def mask1 (w : Nat) : Nat := (Nat.xor (w >>> 128) w) &&& lineMask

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
end PackedReplay115063

namespace Physical115063
open PackedReplay115063

def ann (x : W) : Nat × Nat × Nat := (x.toNat, mask0 x.toNat, mask1 x.toNat)
def S (ws : List W) : State := ws.map ann

@[simp] theorem force_eq (x : Nat) (f : Nat → Bool) : force x f = f x := by
  cases x <;> rfl

@[simp] theorem annotate_eq (x : W) (f : (Nat × Nat × Nat) → Bool) :
    annotate x.toNat f = f (ann x) := by simp [annotate,ann]

@[simp] theorem orB_eq (a b : Bool) : orB a b = (a || b) := by
  cases a <;> rfl

@[simp] theorem tag_eq (u : Nat) (x : W) : tag u (ann x) = (mask u x).toNat := by
  have high : x.toNat >>> 128 < 2^128 := by
    simpa only [BitVec.toNat_ushiftRight] using x.toNat_ushiftRight_lt 128 (by decide)
  have modHigh := Nat.mod_eq_of_lt high
  by_cases h : u = 0
  · subst u
    change mask0 x.toNat = (((x >>> 128) &&& ~~~x).setWidth 128).toNat
    simp only [mask0,BitVec.toNat_setWidth,BitVec.toNat_and,
      BitVec.toNat_ushiftRight,BitVec.toNat_not]
    have low : (2^256-1-x.toNat) % (2^128) = 2^128-1-x.toNat % (2^128) := by
      have hx := x.isLt
      omega
    rw [Nat.and_mod_two_pow,modHigh,low]
    change (x.toNat >>> 128) &&& ((2^128-1) - (x.toNat &&& (2^128-1))) =
      (x.toNat >>> 128) &&& ((2^128-1) - x.toNat % (2^128))
    rw [Nat.and_two_pow_sub_one_eq_mod]
  · have hbeq : ((0 : Nat) == u) = false := by simp [Ne.symm h]
    change Nat.beq 0 u = false at hbeq
    simp only [tag,ann,hbeq,mask,if_neg h,mask1,BitVec.toNat_setWidth,
      BitVec.toNat_xor,BitVec.toNat_ushiftRight]
    change ((x.toNat >>> 128) ^^^ x.toNat) &&& (2^128-1) = _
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

end Physical115063

namespace Physical115063
open PackedReplay115063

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

end Physical115063

namespace Physical115063
open PackedReplay115063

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

end Physical115063

namespace Physical115063
open PackedReplay115063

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

end Physical115063

namespace NewGraph115063
open Physical115063 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem conditional
    (negative : ∀ u : Fin 11, u.val ≠ 0 → optSearch (10-u.val) u.val raw = false)
    (s : Nat) (haveCircuit : HasCircuitSize 7 target s) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧
      ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = target x := by
  obtain ⟨C,model,cap,heval⟩ := haveCircuit
  by_cases notUsed : ∃ g ∈ C.gates, g.op = .not
  · obtain ⟨g,mem,op⟩ := notUsed
    have count := size_sum C.gates
    let cnt := unaryCost C.gates
    have positive : 0 < cnt := by
      change 0 < C.gates.countP (fun g => !isBinary g)
      exact List.countP_pos_iff.mpr ⟨g,mem,by simp [isBinary,op]⟩
    have enough : 11 ≤ s := by
      by_contra! small
      have length : C.gates.length ≤ s := cap
      have hn : cnt < 11 := by dsimp [cnt]; omega
      have bin : binaryCost C.gates ≤ 10-cnt := by dsimp [cnt]; omega
      have yes := opt_search_complete raw raw_unique bin (le_refl cnt) (bridge C model heval)
      exact Bool.noConfusion ((negative ⟨cnt,hn⟩ (by simpa using (Nat.ne_of_gt positive))).symm.trans yes)
    exact ⟨witness,witnessMono,by simpa only [witnessSize] using enough,witnessEval⟩
  · refine ⟨C,?_,cap,heval⟩
    intro g hg
    obtain ⟨ops,len⟩ := model g hg
    refine ⟨?_,len⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ops ⊢
    rcases ops with h | h | h
    · exact .inl h
    · exact .inr h
    · exact False.elim (notUsed ⟨g,hg,h⟩)

end NewGraph115063

namespace Physical115063
open PackedReplay115063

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

end Physical115063

namespace Physical115063
open PackedReplay115063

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
end Physical115063

namespace Physical115063
open PackedReplay115063

noncomputable def st_cert_0 : State := S [packed23,packed37,packed32,packed14,packed40,packed19,packed20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_0 : scanFast 8 8 0 st_cert_0 = false := by decide +kernel
theorem cert_0 : scan 8 8 0 st_cert_0 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_0


noncomputable def st_cert_1 : State := S [packed48,packed37,packed9,packed14,packed40,packed19,packed20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_1 : scanFast 8 8 0 st_cert_1 = false := by decide +kernel
theorem cert_1 : scan 8 8 0 st_cert_1 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_1


noncomputable def st_cert_2 : State := S [packed23,packed9,packed37,packed32,packed14,packed40,packed19,packed20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_2 : scanFast 8 8 0 st_cert_2 = false := by decide +kernel
theorem cert_2 : scan 8 8 0 st_cert_2 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_2


noncomputable def st_cert_3 : State := S [packed48,packed32,packed37,packed9,packed14,packed40,packed19,packed20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_3 : scanFast 8 8 0 st_cert_3 = false := by decide +kernel
theorem cert_3 : scan 8 8 0 st_cert_3 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_3


noncomputable def st_cert_4 : State := S [packed52,packed20,packed17,packed37,packed9,packed14,packed40,packed19]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_4 : scanFast 8 8 0 st_cert_4 = false := by decide +kernel
theorem cert_4 : scan 8 8 0 st_cert_4 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_4


noncomputable def st_cert_5 : State := S [packed27,packed20,packed17,packed37,packed32,packed14,packed40,packed19]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_5 : scanFast 8 8 0 st_cert_5 = false := by decide +kernel
theorem cert_5 : scan 8 8 0 st_cert_5 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_5


noncomputable def st_cert_6 : State := S [packed10,packed40,packed37,packed32,packed9,packed14,packed19,packed20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_6 : scanFast 8 8 0 st_cert_6 = false := by decide +kernel
theorem cert_6 : scan 8 8 0 st_cert_6 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_6


noncomputable def st_cert_7 : State := S [packed12,packed14,packed37,packed32,packed9,packed40,packed19,packed20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_7 : scanFast 8 8 0 st_cert_7 = false := by decide +kernel
theorem cert_7 : scan 8 8 0 st_cert_7 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_7


noncomputable def st_cert_8 : State := S [packed16,packed19,packed37,packed32,packed9,packed14,packed40,packed20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_8 : scanFast 8 8 0 st_cert_8 = false := by decide +kernel
theorem cert_8 : scan 8 8 0 st_cert_8 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_8


noncomputable def st_cert_9 : State := S [packed21,packed20,packed37,packed32,packed9,packed14,packed40,packed19]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_9 : scanFast 8 8 0 st_cert_9 = false := by decide +kernel
theorem cert_9 : scan 8 8 0 st_cert_9 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_9


noncomputable def st_cert_10 : State := S [packed17,packed37,packed32,packed9,packed14,packed40,packed19,packed20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_10 : replayFastWith 8 9 0 [st_cert_0,st_cert_1,st_cert_2,st_cert_3,st_cert_4,st_cert_5,st_cert_6,st_cert_7,st_cert_8,st_cert_9] [] st_cert_10 = false := by decide +kernel
theorem cert_10 : scan 9 9 0 st_cert_10 = false :=
  (replayFastWith_eq 8 9 0 _ _
    (rejected_cons 8 8 0 st_cert_0 _ cert_0 (rejected_cons 8 8 0 st_cert_1 _ cert_1 (rejected_cons 8 8 0 st_cert_2 _ cert_2 (rejected_cons 8 8 0 st_cert_3 _ cert_3 (rejected_cons 8 8 0 st_cert_4 _ cert_4 (rejected_cons 8 8 0 st_cert_5 _ cert_5 (rejected_cons 8 8 0 st_cert_6 _ cert_6 (rejected_cons 8 8 0 st_cert_7 _ cert_7 (rejected_cons 8 8 0 st_cert_8 _ cert_8 (rejected_cons 8 8 0 st_cert_9 _ cert_9 (rejected_nil 8 8 0)))))))))))
    (rejected_nil 8 9 0) st_cert_10).symm.trans piece_cert_10


noncomputable def st_cert_11 : State := S [packed30,packed20,packed9,packed14,packed40,packed19,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_11 : scanFast 8 8 0 st_cert_11 = false := by decide +kernel
theorem cert_11 : scan 8 8 0 st_cert_11 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_11


noncomputable def st_cert_12 : State := S [packed7,packed20,packed32,packed14,packed40,packed19,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_12 : scanFast 8 8 0 st_cert_12 = false := by decide +kernel
theorem cert_12 : scan 8 8 0 st_cert_12 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_12


noncomputable def st_cert_13 : State := S [packed54,packed19,packed20,packed32,packed9,packed14,packed40,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_13 : scanFast 8 8 0 st_cert_13 = false := by decide +kernel
theorem cert_13 : scan 8 8 0 st_cert_13 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_13


noncomputable def st_cert_14 : State := S [packed52,packed20,packed34,packed9,packed14,packed40,packed19,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_14 : scanFast 8 8 0 st_cert_14 = false := by decide +kernel
theorem cert_14 : scan 8 8 0 st_cert_14 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_14


noncomputable def st_cert_15 : State := S [packed27,packed20,packed34,packed32,packed14,packed40,packed19,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_15 : scanFast 8 8 0 st_cert_15 = false := by decide +kernel
theorem cert_15 : scan 8 8 0 st_cert_15 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_15


noncomputable def st_cert_16 : State := S [packed30,packed32,packed20,packed9,packed14,packed40,packed19,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_16 : scanFast 8 8 0 st_cert_16 = false := by decide +kernel
theorem cert_16 : scan 8 8 0 st_cert_16 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_16


noncomputable def st_cert_17 : State := S [packed33,packed37,packed20,packed32,packed9,packed14,packed40,packed19]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_17 : scanFast 8 8 0 st_cert_17 = false := by decide +kernel
theorem cert_17 : scan 8 8 0 st_cert_17 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_17


noncomputable def st_cert_18 : State := S [packed7,packed9,packed20,packed32,packed14,packed40,packed19,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_18 : scanFast 8 8 0 st_cert_18 = false := by decide +kernel
theorem cert_18 : scan 8 8 0 st_cert_18 = false := by
  rw [← scanFast_eq 8]
  exact piece_cert_18


noncomputable def st_cert_19 : State := S [packed34,packed20,packed32,packed9,packed14,packed40,packed19,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_19 : replayFastWith 8 9 0 [st_cert_11,st_cert_12,st_cert_13,st_cert_14,st_cert_15,st_cert_16,st_cert_17,st_cert_18] [] st_cert_19 = false := by decide +kernel
theorem cert_19 : scan 9 9 0 st_cert_19 = false :=
  (replayFastWith_eq 8 9 0 _ _
    (rejected_cons 8 8 0 st_cert_11 _ cert_11 (rejected_cons 8 8 0 st_cert_12 _ cert_12 (rejected_cons 8 8 0 st_cert_13 _ cert_13 (rejected_cons 8 8 0 st_cert_14 _ cert_14 (rejected_cons 8 8 0 st_cert_15 _ cert_15 (rejected_cons 8 8 0 st_cert_16 _ cert_16 (rejected_cons 8 8 0 st_cert_17 _ cert_17 (rejected_cons 8 8 0 st_cert_18 _ cert_18 (rejected_nil 8 8 0)))))))))
    (rejected_nil 8 9 0) st_cert_19).symm.trans piece_cert_19


noncomputable def st_cert_20 : State := S [packed50,packed9,packed32,packed14,packed40,packed19,packed20,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_20 : scanFast 9 9 0 st_cert_20 = false := by decide +kernel
theorem cert_20 : scan 9 9 0 st_cert_20 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_20


noncomputable def st_cert_21 : State := S [packed25,packed32,packed9,packed14,packed40,packed19,packed20,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_21 : scanFast 9 9 0 st_cert_21 = false := by decide +kernel
theorem cert_21 : scan 9 9 0 st_cert_21 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_21


noncomputable def st_cert_22 : State := S [packed42,packed14,packed32,packed9,packed40,packed19,packed20,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_22 : scanFast 9 9 0 st_cert_22 = false := by decide +kernel
theorem cert_22 : scan 9 9 0 st_cert_22 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_22


noncomputable def st_cert_23 : State := S [packed15,packed40,packed32,packed9,packed14,packed19,packed20,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_23 : scanFast 9 9 0 st_cert_23 = false := by decide +kernel
theorem cert_23 : scan 9 9 0 st_cert_23 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_23


noncomputable def st_cert_24 : State := S [packed52,packed20,packed9,packed14,packed40,packed19,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_24 : scanFast 9 8 1 st_cert_24 = false := by decide +kernel
theorem cert_24 : scan 9 8 1 st_cert_24 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_24


noncomputable def st_cert_25 : State := S [packed27,packed20,packed32,packed14,packed40,packed19,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_25 : scanFast 9 8 1 st_cert_25 = false := by decide +kernel
theorem cert_25 : scan 9 8 1 st_cert_25 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_25


noncomputable def st_cert_26 : State := S [packed36,packed19,packed32,packed9,packed14,packed40,packed20,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_26 : scanFast 9 9 0 st_cert_26 = false := by decide +kernel
theorem cert_26 : scan 9 9 0 st_cert_26 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_26


noncomputable def st_cert_27 : State := S [packed55,packed19,packed37,packed32,packed9,packed14,packed40,packed20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_27 : scanFast 9 8 1 st_cert_27 = false := by decide +kernel
theorem cert_27 : scan 9 8 1 st_cert_27 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_27


noncomputable def st_cert_28 : State := S [packed31,packed37,packed9,packed14,packed40,packed19,packed20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_28 : scanFast 9 8 1 st_cert_28 = false := by decide +kernel
theorem cert_28 : scan 9 8 1 st_cert_28 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_28


noncomputable def st_cert_29 : State := S [packed8,packed37,packed32,packed14,packed40,packed19,packed20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_29 : scanFast 9 8 1 st_cert_29 = false := by decide +kernel
theorem cert_29 : scan 9 8 1 st_cert_29 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_29


noncomputable def st_cert_30 : State := S [packed4,packed20,packed37,packed32,packed9,packed14,packed40,packed19]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_30 : scanFast 9 8 1 st_cert_30 = false := by decide +kernel
theorem cert_30 : scan 9 8 1 st_cert_30 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_30


noncomputable def st_cert_31 : State := S [packed56,packed20,packed37,packed32,packed9,packed14,packed40,packed19]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_31 : scanFast 9 8 1 st_cert_31 = false := by decide +kernel
theorem cert_31 : scan 9 8 1 st_cert_31 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_31


noncomputable def st_cert_32 : State := S [packed52,packed32,packed20,packed9,packed14,packed40,packed19,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_32 : scanFast 9 8 1 st_cert_32 = false := by decide +kernel
theorem cert_32 : scan 9 8 1 st_cert_32 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_32


noncomputable def st_cert_33 : State := S [packed27,packed9,packed20,packed32,packed14,packed40,packed19,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_33 : scanFast 9 8 1 st_cert_33 = false := by decide +kernel
theorem cert_33 : scan 9 8 1 st_cert_33 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_33


noncomputable def st_cert_34 : State := S [packed29,packed32,packed40,packed9,packed14,packed19,packed20,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_34 : scanFast 9 8 1 st_cert_34 = false := by decide +kernel
theorem cert_34 : scan 9 8 1 st_cert_34 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_34


noncomputable def st_cert_35 : State := S [packed11,packed40,packed20,packed32,packed9,packed14,packed19,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_35 : scanFast 9 8 1 st_cert_35 = false := by decide +kernel
theorem cert_35 : scan 9 8 1 st_cert_35 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_35


noncomputable def st_cert_36 : State := S [packed13,packed14,packed20,packed32,packed9,packed40,packed19,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_36 : scanFast 9 8 1 st_cert_36 = false := by decide +kernel
theorem cert_36 : scan 9 8 1 st_cert_36 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_36


noncomputable def st_cert_37 : State := S [packed6,packed9,packed14,packed32,packed40,packed19,packed20,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_37 : scanFast 9 8 1 st_cert_37 = false := by decide +kernel
theorem cert_37 : scan 9 8 1 st_cert_37 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_37


noncomputable def st_cert_38 : State := S [packed18,packed19,packed20,packed32,packed9,packed14,packed40,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_38 : scanFast 9 8 1 st_cert_38 = false := by decide +kernel
theorem cert_38 : scan 9 8 1 st_cert_38 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_38


noncomputable def st_cert_39 : State := S [packed44,packed40,packed37,packed32,packed9,packed14,packed19,packed20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_39 : scanFast 9 8 1 st_cert_39 = false := by decide +kernel
theorem cert_39 : scan 9 8 1 st_cert_39 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_39


noncomputable def st_cert_40 : State := S [packed46,packed14,packed37,packed32,packed9,packed40,packed19,packed20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_40 : scanFast 9 8 1 st_cert_40 = false := by decide +kernel
theorem cert_40 : scan 9 8 1 st_cert_40 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_40


noncomputable def st_cert_41 : State := S [packed31,packed32,packed37,packed9,packed14,packed40,packed19,packed20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_41 : scanFast 9 8 1 st_cert_41 = false := by decide +kernel
theorem cert_41 : scan 9 8 1 st_cert_41 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_41


noncomputable def st_cert_42 : State := S [packed28,packed40,packed37,packed32,packed9,packed14,packed19,packed20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_42 : scanFast 9 8 1 st_cert_42 = false := by decide +kernel
theorem cert_42 : scan 9 8 1 st_cert_42 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_42


noncomputable def st_cert_43 : State := S [packed8,packed9,packed37,packed32,packed14,packed40,packed19,packed20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_43 : scanFast 9 8 1 st_cert_43 = false := by decide +kernel
theorem cert_43 : scan 9 8 1 st_cert_43 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_43


noncomputable def st_cert_44 : State := S [packed45,packed32,packed14,packed9,packed40,packed19,packed20,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_44 : scanFast 9 8 1 st_cert_44 = false := by decide +kernel
theorem cert_44 : scan 9 8 1 st_cert_44 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_44


noncomputable def st_cert_45 : State := S [packed43,packed9,packed40,packed32,packed14,packed19,packed20,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_45 : scanFast 9 8 1 st_cert_45 = false := by decide +kernel
theorem cert_45 : scan 9 8 1 st_cert_45 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_45


noncomputable def st_cert_46 : State := S [packed5,packed14,packed37,packed32,packed9,packed40,packed19,packed20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_46 : scanFast 9 8 1 st_cert_46 = false := by decide +kernel
theorem cert_46 : scan 9 8 1 st_cert_46 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_46


noncomputable def st_cert_47 : State := S [packed39,packed32,packed37,packed9,packed14,packed40,packed19,packed20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_47 : scanFast 9 8 1 st_cert_47 = false := by decide +kernel
theorem cert_47 : scan 9 8 1 st_cert_47 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_47


noncomputable def st_cert_48 : State := S [packed38,packed9,packed37,packed32,packed14,packed40,packed19,packed20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_48 : scanFast 9 8 1 st_cert_48 = false := by decide +kernel
theorem cert_48 : scan 9 8 1 st_cert_48 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_48


noncomputable def st_cert_49 : State := S [packed22,packed14,packed19,packed32,packed9,packed40,packed20,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_49 : scanFast 9 8 1 st_cert_49 = false := by decide +kernel
theorem cert_49 : scan 9 8 1 st_cert_49 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_49


noncomputable def st_cert_50 : State := S [packed47,packed40,packed19,packed32,packed9,packed14,packed20,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_50 : scanFast 9 8 1 st_cert_50 = false := by decide +kernel
theorem cert_50 : scan 9 8 1 st_cert_50 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_50


noncomputable def st_cert_51 : State := S [packed1,packed32,packed20,packed9,packed14,packed40,packed19,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_51 : scanFast 9 8 1 st_cert_51 = false := by decide +kernel
theorem cert_51 : scan 9 8 1 st_cert_51 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_51


noncomputable def st_cert_52 : State := S [packed0,packed9,packed20,packed32,packed14,packed40,packed19,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_52 : scanFast 9 8 1 st_cert_52 = false := by decide +kernel
theorem cert_52 : scan 9 8 1 st_cert_52 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_52


noncomputable def st_cert_53 : State := S [packed24,packed9,packed19,packed32,packed14,packed40,packed20,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_53 : scanFast 9 8 1 st_cert_53 = false := by decide +kernel
theorem cert_53 : scan 9 8 1 st_cert_53 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_53


noncomputable def st_cert_54 : State := S [packed53,packed14,packed40,packed32,packed9,packed19,packed20,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_54 : scanFast 9 8 1 st_cert_54 = false := by decide +kernel
theorem cert_54 : scan 9 8 1 st_cert_54 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_54


noncomputable def st_cert_55 : State := S [packed49,packed32,packed19,packed9,packed14,packed40,packed20,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_55 : scanFast 9 8 1 st_cert_55 = false := by decide +kernel
theorem cert_55 : scan 9 8 1 st_cert_55 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_55


noncomputable def st_cert_56 : State := S [packed35,packed32,packed9,packed14,packed40,packed19,packed20,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_56 : scanFast 9 8 1 st_cert_56 = false := by decide +kernel
theorem cert_56 : scan 9 8 1 st_cert_56 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_56


noncomputable def st_cert_57 : State := S [packed3,packed32,packed9,packed14,packed40,packed19,packed20,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_57 : scanFast 9 8 1 st_cert_57 = false := by decide +kernel
theorem cert_57 : scan 9 8 1 st_cert_57 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_57


noncomputable def st_cert_58 : State := S [packed41,packed32,packed40,packed9,packed14,packed19,packed20,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_58 : scanFast 9 8 1 st_cert_58 = false := by decide +kernel
theorem cert_58 : scan 9 8 1 st_cert_58 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_58


noncomputable def st_cert_59 : State := S [packed51,packed40,packed20,packed32,packed9,packed14,packed19,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_59 : scanFast 9 8 1 st_cert_59 = false := by decide +kernel
theorem cert_59 : scan 9 8 1 st_cert_59 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_59


noncomputable def st_cert_60 : State := S [packed26,packed14,packed20,packed32,packed9,packed40,packed19,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_60 : scanFast 9 8 1 st_cert_60 = false := by decide +kernel
theorem cert_60 : scan 9 8 1 st_cert_60 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_60


noncomputable def st_cert_61 : State := S [packed2,packed9,packed19,packed32,packed14,packed40,packed20,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_61 : scanFast 9 8 1 st_cert_61 = false := by decide +kernel
theorem cert_61 : scan 9 8 1 st_cert_61 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_61


noncomputable def st_initial_1_127 : State := S [packed32,packed9,packed14,packed40,packed19,packed20,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_1_127 : replayFastWith 9 9 1 [st_cert_24,st_cert_25,st_cert_27,st_cert_28,st_cert_29,st_cert_30,st_cert_31,st_cert_32,st_cert_33,st_cert_34,st_cert_35,st_cert_36,st_cert_37,st_cert_38,st_cert_39,st_cert_40,st_cert_41,st_cert_42,st_cert_43,st_cert_44,st_cert_45,st_cert_46,st_cert_47,st_cert_48,st_cert_49,st_cert_50,st_cert_51,st_cert_52,st_cert_53,st_cert_54,st_cert_55,st_cert_56,st_cert_57,st_cert_58,st_cert_59,st_cert_60,st_cert_61] [st_cert_10,st_cert_19,st_cert_20,st_cert_21,st_cert_22,st_cert_23,st_cert_26] st_initial_1_127 = false := by decide +kernel
theorem initial_1_127 : scan 10 9 1 st_initial_1_127 = false :=
  (replayFastWith_eq 9 9 1 _ _
    (rejected_cons 9 8 1 st_cert_24 _ cert_24 (rejected_cons 9 8 1 st_cert_25 _ cert_25 (rejected_cons 9 8 1 st_cert_27 _ cert_27 (rejected_cons 9 8 1 st_cert_28 _ cert_28 (rejected_cons 9 8 1 st_cert_29 _ cert_29 (rejected_cons 9 8 1 st_cert_30 _ cert_30 (rejected_cons 9 8 1 st_cert_31 _ cert_31 (rejected_cons 9 8 1 st_cert_32 _ cert_32 (rejected_cons 9 8 1 st_cert_33 _ cert_33 (rejected_cons 9 8 1 st_cert_34 _ cert_34 (rejected_cons 9 8 1 st_cert_35 _ cert_35 (rejected_cons 9 8 1 st_cert_36 _ cert_36 (rejected_cons 9 8 1 st_cert_37 _ cert_37 (rejected_cons 9 8 1 st_cert_38 _ cert_38 (rejected_cons 9 8 1 st_cert_39 _ cert_39 (rejected_cons 9 8 1 st_cert_40 _ cert_40 (rejected_cons 9 8 1 st_cert_41 _ cert_41 (rejected_cons 9 8 1 st_cert_42 _ cert_42 (rejected_cons 9 8 1 st_cert_43 _ cert_43 (rejected_cons 9 8 1 st_cert_44 _ cert_44 (rejected_cons 9 8 1 st_cert_45 _ cert_45 (rejected_cons 9 8 1 st_cert_46 _ cert_46 (rejected_cons 9 8 1 st_cert_47 _ cert_47 (rejected_cons 9 8 1 st_cert_48 _ cert_48 (rejected_cons 9 8 1 st_cert_49 _ cert_49 (rejected_cons 9 8 1 st_cert_50 _ cert_50 (rejected_cons 9 8 1 st_cert_51 _ cert_51 (rejected_cons 9 8 1 st_cert_52 _ cert_52 (rejected_cons 9 8 1 st_cert_53 _ cert_53 (rejected_cons 9 8 1 st_cert_54 _ cert_54 (rejected_cons 9 8 1 st_cert_55 _ cert_55 (rejected_cons 9 8 1 st_cert_56 _ cert_56 (rejected_cons 9 8 1 st_cert_57 _ cert_57 (rejected_cons 9 8 1 st_cert_58 _ cert_58 (rejected_cons 9 8 1 st_cert_59 _ cert_59 (rejected_cons 9 8 1 st_cert_60 _ cert_60 (rejected_cons 9 8 1 st_cert_61 _ cert_61 (rejected_nil 9 8 1))))))))))))))))))))))))))))))))))))))
    (rejected_cons 9 9 0 st_cert_10 _ cert_10 (rejected_cons 9 9 0 st_cert_19 _ cert_19 (rejected_cons 9 9 0 st_cert_20 _ cert_20 (rejected_cons 9 9 0 st_cert_21 _ cert_21 (rejected_cons 9 9 0 st_cert_22 _ cert_22 (rejected_cons 9 9 0 st_cert_23 _ cert_23 (rejected_cons 9 9 0 st_cert_26 _ cert_26 (rejected_nil 9 9 0)))))))) st_initial_1_127).symm.trans piece_initial_1_127


noncomputable def st_cert_63 : State := S [packed17,packed32,packed9,packed14,packed40,packed19,packed20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_63 : scanFast 9 8 1 st_cert_63 = false := by decide +kernel
theorem cert_63 : scan 9 8 1 st_cert_63 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_63


noncomputable def st_cert_64 : State := S [packed42,packed32,packed9,packed40,packed19,packed20,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_64 : scanFast 9 8 1 st_cert_64 = false := by decide +kernel
theorem cert_64 : scan 9 8 1 st_cert_64 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_64


noncomputable def st_cert_65 : State := S [packed15,packed32,packed9,packed14,packed19,packed20,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_65 : scanFast 9 8 1 st_cert_65 = false := by decide +kernel
theorem cert_65 : scan 9 8 1 st_cert_65 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_65


noncomputable def st_cert_66 : State := S [packed50,packed32,packed14,packed40,packed19,packed20,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_66 : scanFast 9 8 1 st_cert_66 = false := by decide +kernel
theorem cert_66 : scan 9 8 1 st_cert_66 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_66


noncomputable def st_cert_67 : State := S [packed25,packed9,packed14,packed40,packed19,packed20,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_67 : scanFast 9 8 1 st_cert_67 = false := by decide +kernel
theorem cert_67 : scan 9 8 1 st_cert_67 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_67


noncomputable def st_cert_68 : State := S [packed36,packed32,packed9,packed14,packed40,packed20,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_68 : scanFast 9 8 1 st_cert_68 = false := by decide +kernel
theorem cert_68 : scan 9 8 1 st_cert_68 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_68


noncomputable def st_cert_69 : State := S [packed34,packed32,packed9,packed14,packed40,packed19,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_69 : scanFast 9 8 1 st_cert_69 = false := by decide +kernel
theorem cert_69 : scan 9 8 1 st_cert_69 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_69


noncomputable def st_cert_70 : State := S [packed52,packed20,packed9,packed14,packed40,packed19,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_70 : scanFast 9 7 2 st_cert_70 = false := by decide +kernel
theorem cert_70 : scan 9 7 2 st_cert_70 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_70


noncomputable def st_cert_71 : State := S [packed27,packed20,packed32,packed14,packed40,packed19,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_71 : scanFast 9 7 2 st_cert_71 = false := by decide +kernel
theorem cert_71 : scan 9 7 2 st_cert_71 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_71


noncomputable def st_cert_72 : State := S [packed34,packed20,packed32,packed9,packed14,packed40,packed19,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_72 : scanFast 9 8 1 st_cert_72 = false := by decide +kernel
theorem cert_72 : scan 9 8 1 st_cert_72 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_72


noncomputable def st_cert_73 : State := S [packed17,packed37,packed32,packed9,packed14,packed40,packed19,packed20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_73 : scanFast 9 8 1 st_cert_73 = false := by decide +kernel
theorem cert_73 : scan 9 8 1 st_cert_73 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_73


noncomputable def st_cert_74 : State := S [packed56,packed20,packed37,packed32,packed9,packed14,packed40,packed19]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_74 : scanFast 9 7 2 st_cert_74 = false := by decide +kernel
theorem cert_74 : scan 9 7 2 st_cert_74 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_74


noncomputable def st_cert_75 : State := S [packed55,packed19,packed37,packed32,packed9,packed14,packed40,packed20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_75 : scanFast 9 7 2 st_cert_75 = false := by decide +kernel
theorem cert_75 : scan 9 7 2 st_cert_75 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_75


noncomputable def st_cert_76 : State := S [packed4,packed20,packed37,packed32,packed9,packed14,packed40,packed19]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_76 : scanFast 9 7 2 st_cert_76 = false := by decide +kernel
theorem cert_76 : scan 9 7 2 st_cert_76 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_76


noncomputable def st_cert_77 : State := S [packed31,packed37,packed9,packed14,packed40,packed19,packed20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_77 : scanFast 9 7 2 st_cert_77 = false := by decide +kernel
theorem cert_77 : scan 9 7 2 st_cert_77 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_77


noncomputable def st_cert_78 : State := S [packed8,packed37,packed32,packed14,packed40,packed19,packed20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_78 : scanFast 9 7 2 st_cert_78 = false := by decide +kernel
theorem cert_78 : scan 9 7 2 st_cert_78 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_78


noncomputable def st_cert_79 : State := S [packed13,packed14,packed20,packed32,packed9,packed40,packed19,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_79 : scanFast 9 7 2 st_cert_79 = false := by decide +kernel
theorem cert_79 : scan 9 7 2 st_cert_79 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_79


noncomputable def st_cert_80 : State := S [packed11,packed40,packed20,packed32,packed9,packed14,packed19,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_80 : scanFast 9 7 2 st_cert_80 = false := by decide +kernel
theorem cert_80 : scan 9 7 2 st_cert_80 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_80


noncomputable def st_cert_81 : State := S [packed15,packed40,packed32,packed9,packed14,packed19,packed20,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_81 : scanFast 9 8 1 st_cert_81 = false := by decide +kernel
theorem cert_81 : scan 9 8 1 st_cert_81 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_81


noncomputable def st_cert_82 : State := S [packed42,packed14,packed32,packed9,packed40,packed19,packed20,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_82 : scanFast 9 8 1 st_cert_82 = false := by decide +kernel
theorem cert_82 : scan 9 8 1 st_cert_82 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_82


noncomputable def st_cert_83 : State := S [packed36,packed19,packed32,packed9,packed14,packed40,packed20,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_83 : scanFast 9 8 1 st_cert_83 = false := by decide +kernel
theorem cert_83 : scan 9 8 1 st_cert_83 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_83


noncomputable def st_cert_84 : State := S [packed25,packed32,packed9,packed14,packed40,packed19,packed20,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_84 : scanFast 9 8 1 st_cert_84 = false := by decide +kernel
theorem cert_84 : scan 9 8 1 st_cert_84 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_84


noncomputable def st_cert_85 : State := S [packed50,packed9,packed32,packed14,packed40,packed19,packed20,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_85 : scanFast 9 8 1 st_cert_85 = false := by decide +kernel
theorem cert_85 : scan 9 8 1 st_cert_85 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_85


noncomputable def st_cert_86 : State := S [packed44,packed40,packed37,packed32,packed9,packed14,packed19,packed20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_86 : scanFast 9 7 2 st_cert_86 = false := by decide +kernel
theorem cert_86 : scan 9 7 2 st_cert_86 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_86


noncomputable def st_cert_87 : State := S [packed29,packed32,packed40,packed9,packed14,packed19,packed20,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_87 : scanFast 9 7 2 st_cert_87 = false := by decide +kernel
theorem cert_87 : scan 9 7 2 st_cert_87 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_87


noncomputable def st_cert_88 : State := S [packed52,packed32,packed20,packed9,packed14,packed40,packed19,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_88 : scanFast 9 7 2 st_cert_88 = false := by decide +kernel
theorem cert_88 : scan 9 7 2 st_cert_88 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_88


noncomputable def st_cert_89 : State := S [packed27,packed9,packed20,packed32,packed14,packed40,packed19,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_89 : scanFast 9 7 2 st_cert_89 = false := by decide +kernel
theorem cert_89 : scan 9 7 2 st_cert_89 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_89


noncomputable def st_cert_90 : State := S [packed46,packed14,packed37,packed32,packed9,packed40,packed19,packed20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_90 : scanFast 9 7 2 st_cert_90 = false := by decide +kernel
theorem cert_90 : scan 9 7 2 st_cert_90 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_90


noncomputable def st_cert_91 : State := S [packed18,packed19,packed20,packed32,packed9,packed14,packed40,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_91 : scanFast 9 7 2 st_cert_91 = false := by decide +kernel
theorem cert_91 : scan 9 7 2 st_cert_91 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_91


noncomputable def st_cert_92 : State := S [packed28,packed40,packed37,packed32,packed9,packed14,packed19,packed20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_92 : scanFast 9 7 2 st_cert_92 = false := by decide +kernel
theorem cert_92 : scan 9 7 2 st_cert_92 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_92


noncomputable def st_cert_93 : State := S [packed6,packed9,packed14,packed32,packed40,packed19,packed20,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_93 : scanFast 9 7 2 st_cert_93 = false := by decide +kernel
theorem cert_93 : scan 9 7 2 st_cert_93 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_93


noncomputable def st_cert_94 : State := S [packed39,packed32,packed37,packed9,packed14,packed40,packed19,packed20]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_cert_94 : scanFast 9 7 2 st_cert_94 = false := by decide +kernel
theorem cert_94 : scan 9 7 2 st_cert_94 = false := by
  rw [← scanFast_eq 9]
  exact piece_cert_94


noncomputable def st_initial_2_127 : State := S [packed32,packed9,packed14,packed40,packed19,packed20,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_2_127 : replayFastWith 9 8 2 [st_cert_70,st_cert_71,st_cert_74,st_cert_75,st_cert_76,st_cert_77,st_cert_78,st_cert_79,st_cert_80,st_cert_86,st_cert_87,st_cert_88,st_cert_89,st_cert_90,st_cert_91,st_cert_92,st_cert_93,st_cert_94] [st_cert_63,st_cert_64,st_cert_65,st_cert_66,st_cert_67,st_cert_68,st_cert_69,st_cert_72,st_cert_73,st_cert_81,st_cert_82,st_cert_83,st_cert_84,st_cert_85] st_initial_2_127 = false := by decide +kernel
theorem initial_2_127 : scan 10 8 2 st_initial_2_127 = false :=
  (replayFastWith_eq 9 8 2 _ _
    (rejected_cons 9 7 2 st_cert_70 _ cert_70 (rejected_cons 9 7 2 st_cert_71 _ cert_71 (rejected_cons 9 7 2 st_cert_74 _ cert_74 (rejected_cons 9 7 2 st_cert_75 _ cert_75 (rejected_cons 9 7 2 st_cert_76 _ cert_76 (rejected_cons 9 7 2 st_cert_77 _ cert_77 (rejected_cons 9 7 2 st_cert_78 _ cert_78 (rejected_cons 9 7 2 st_cert_79 _ cert_79 (rejected_cons 9 7 2 st_cert_80 _ cert_80 (rejected_cons 9 7 2 st_cert_86 _ cert_86 (rejected_cons 9 7 2 st_cert_87 _ cert_87 (rejected_cons 9 7 2 st_cert_88 _ cert_88 (rejected_cons 9 7 2 st_cert_89 _ cert_89 (rejected_cons 9 7 2 st_cert_90 _ cert_90 (rejected_cons 9 7 2 st_cert_91 _ cert_91 (rejected_cons 9 7 2 st_cert_92 _ cert_92 (rejected_cons 9 7 2 st_cert_93 _ cert_93 (rejected_cons 9 7 2 st_cert_94 _ cert_94 (rejected_nil 9 7 2)))))))))))))))))))
    (rejected_cons 9 8 1 st_cert_63 _ cert_63 (rejected_cons 9 8 1 st_cert_64 _ cert_64 (rejected_cons 9 8 1 st_cert_65 _ cert_65 (rejected_cons 9 8 1 st_cert_66 _ cert_66 (rejected_cons 9 8 1 st_cert_67 _ cert_67 (rejected_cons 9 8 1 st_cert_68 _ cert_68 (rejected_cons 9 8 1 st_cert_69 _ cert_69 (rejected_cons 9 8 1 st_cert_72 _ cert_72 (rejected_cons 9 8 1 st_cert_73 _ cert_73 (rejected_cons 9 8 1 st_cert_81 _ cert_81 (rejected_cons 9 8 1 st_cert_82 _ cert_82 (rejected_cons 9 8 1 st_cert_83 _ cert_83 (rejected_cons 9 8 1 st_cert_84 _ cert_84 (rejected_cons 9 8 1 st_cert_85 _ cert_85 (rejected_nil 9 8 1))))))))))))))) st_initial_2_127).symm.trans piece_initial_2_127


noncomputable def st_initial_3_127 : State := S [packed32,packed9,packed14,packed40,packed19,packed20,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_3_127 : scanFast 10 7 3 st_initial_3_127 = false := by decide +kernel
theorem initial_3_127 : scan 10 7 3 st_initial_3_127 = false := by
  rw [← scanFast_eq 10]
  exact piece_initial_3_127


noncomputable def st_initial_4_127 : State := S [packed32,packed9,packed14,packed40,packed19,packed20,packed37]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem piece_initial_4_127 : scanFast 10 6 4 st_initial_4_127 = false := by decide +kernel
theorem initial_4_127 : scan 10 6 4 st_initial_4_127 = false := by
  rw [← scanFast_eq 10]
  exact piece_initial_4_127

end Physical115063

namespace Physical115063
open PackedReplay115063

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem allRoots_1 : roots 9 1 NewGraph115063.raw = [[packed37,packed20,packed19,packed40,packed14,packed9,packed32]] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject_1 : optSearch 9 1 NewGraph115063.raw = false := by
  unfold optSearch
  rw [allRoots_1]
  apply List.any_eq_false.mpr
  intro ws hw h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rw [closed_input] at h
  subst ws
  · exact Bool.noConfusion (h.symm.trans initial_1_127)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem allRoots_2 : roots 8 2 NewGraph115063.raw = [[packed37,packed20,packed19,packed40,packed14,packed9,packed32]] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject_2 : optSearch 8 2 NewGraph115063.raw = false := by
  unfold optSearch
  rw [allRoots_2]
  apply List.any_eq_false.mpr
  intro ws hw h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rw [closed_input] at h
  subst ws
  · exact Bool.noConfusion (h.symm.trans initial_2_127)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem allRoots_3 : roots 7 3 NewGraph115063.raw = [[packed37,packed20,packed19,packed40,packed14,packed9,packed32]] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject_3 : optSearch 7 3 NewGraph115063.raw = false := by
  unfold optSearch
  rw [allRoots_3]
  apply List.any_eq_false.mpr
  intro ws hw h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rw [closed_input] at h
  subst ws
  · exact Bool.noConfusion (h.symm.trans initial_3_127)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem allRoots_4 : roots 6 4 NewGraph115063.raw = [[packed37,packed20,packed19,packed40,packed14,packed9,packed32]] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject_4 : optSearch 6 4 NewGraph115063.raw = false := by
  unfold optSearch
  rw [allRoots_4]
  apply List.any_eq_false.mpr
  intro ws hw h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rw [closed_input] at h
  subst ws
  · exact Bool.noConfusion (h.symm.trans initial_4_127)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem allRoots_5 : roots 5 5 NewGraph115063.raw = [] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject_5 : optSearch 5 5 NewGraph115063.raw = false := by
  unfold optSearch
  rw [allRoots_5]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem allRoots_6 : roots 4 6 NewGraph115063.raw = [] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject_6 : optSearch 4 6 NewGraph115063.raw = false := by
  unfold optSearch
  rw [allRoots_6]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem allRoots_7 : roots 3 7 NewGraph115063.raw = [] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject_7 : optSearch 3 7 NewGraph115063.raw = false := by
  unfold optSearch
  rw [allRoots_7]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem allRoots_8 : roots 2 8 NewGraph115063.raw = [] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject_8 : optSearch 2 8 NewGraph115063.raw = false := by
  unfold optSearch
  rw [allRoots_8]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem allRoots_9 : roots 1 9 NewGraph115063.raw = [] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject_9 : optSearch 1 9 NewGraph115063.raw = false := by
  unfold optSearch
  rw [allRoots_9]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem allRoots_10 : roots 0 10 NewGraph115063.raw = [] := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject_10 : optSearch 0 10 NewGraph115063.raw = false := by
  unfold optSearch
  rw [allRoots_10]
  rfl

theorem rejectAll : ∀ u : Fin 11, u.val ≠ 0 → optSearch (10-u.val) u.val NewGraph115063.raw = false := by
  intro u h
  fin_cases u
  · exact (h rfl).elim
  · exact reject_1
  · exact reject_2
  · exact reject_3
  · exact reject_4
  · exact reject_5
  · exact reject_6
  · exact reject_7
  · exact reject_8
  · exact reject_9
  · exact reject_10

end Physical115063

end SearchFromLMeta114520AndLMeta73538

end PEqualNP.Outside.L_meta_115063_aux

theorem PEqualNP.Outside.L_meta_115063 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit (16927600160639871624 * 2 ^ 64 + 16927562639235139720) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit (16927600160639871624 * 2 ^ 64 + 16927562639235139720) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) :=
  PEqualNP.Outside.L_meta_115063_aux.NewGraph115063.conditional PEqualNP.Outside.L_meta_115063_aux.Physical115063.rejectAll
