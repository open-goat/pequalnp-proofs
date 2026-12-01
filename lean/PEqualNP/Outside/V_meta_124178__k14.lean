import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_124178__k14_aux

abbrev W := BitVec 62

def band (tag : Bool) (a b : W) : W := if tag then a &&& b else a ||| b

def properWord (z : W) : Bool := !(z == 0) && !(z == ~~~0)

inductive Build (g : W) : Finset W → ℕ → Prop
  | done {s k} (h : g ∈ s) : Build g s k
  | skip {s k} (next : Build g s k) : Build g s (k + 1)
  | bin {s k a b} (t : Bool) (ha : a ∈ s) (hb : b ∈ s) (ne : a ≠ b)
      (proper : properWord (band t a b) = true) (next : Build g (insert (band t a b) s) k) : Build g s (k + 1)

inductive Live (g : W) : Finset W → ℕ → Prop
  | done {k} : Live g {g} k
  | skip {s k} (next : Live g s k) : Live g s (k + 1)
  | bin {r k a b} (t : Bool) (ne : a ≠ b) (proper : properWord (band t a b) = true)
      (fresh : band t a b ∉ insert a (insert b r))
      (next : Live g (insert (band t a b) r) k) : Live g (insert a (insert b r)) (k + 1)

private theorem liveChange {s u : Finset W} {z : W} (sub : u ⊆ insert z s)
    (new : ¬u ⊆ s) : z ∈ u ∧ z ∉ s ∧ u.erase z ⊆ s := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    exact new fun x hx => (Finset.mem_insert.mp (sub hx)).resolve_left (fun e => h (e ▸ hx))
  · intro h
    simpa [Finset.insert_eq_of_mem h, new] using sub
  · intro x hx
    have he := Finset.mem_erase.mp hx
    exact (Finset.mem_insert.mp (sub he.2)).resolve_left he.1

theorem compress {s : Finset W} {k : ℕ} {g : W} (p : Build g s k) :
    ∃ u ⊆ s, Live g u k := by
  induction p with
  | done h => exact ⟨{g}, Finset.singleton_subset_iff.mpr h, .done⟩
  | skip _ ih =>
    obtain ⟨u, hs, h⟩ := ih
    exact ⟨u, hs, .skip h⟩
  | @bin s k a b t ha hb ne hh _ ih =>
    obtain ⟨u, hs, h⟩ := ih
    by_cases old : u ⊆ s
    · exact ⟨u, old, .skip h⟩
    obtain ⟨mem, fresh, rest⟩ := liveChange hs old
    let r := u.erase (band t a b)
    have his : insert a (insert b r) ⊆ s := Finset.insert_subset ha (Finset.insert_subset hb rest)
    exact ⟨insert a (insert b r), his, .bin t ne hh (fun hn => fresh (his hn))
      (by simpa [r, Finset.insert_erase mem] using h)⟩

theorem liveCard {s : Finset W} {k : ℕ} {g : W} (p : Live g s k) : s.card ≤ k + 1 := by
  induction p with
  | done => simp
  | skip _ h => omega
  | @bin r k a b t _ _ fresh _ ih =>
    rw [Finset.card_insert_of_notMem (fun mem => fresh (by simp [mem]))] at ih
    have h₁ := Finset.card_insert_le a (insert b r)
    have h₂ := Finset.card_insert_le b r
    omega

def goal : W := 4611686016279904256
def sep (w : W) : BitVec 31 := (((w >>> 31) &&& ((w >>> 31) ^^^ w))).setWidth 31
def cuts (ws : List W) : BitVec 31 := ws.foldr (fun w z => sep w ||| z) 0
def differs (i : Fin 31) (w : W) : Prop := w.getLsbD i.val = false ∧ w.getLsbD (31 + i.val) = true

theorem binDiff {i : Fin 31} {t : Bool} {a b : W} (yes : differs i (band t a b)) :
    differs i a ∨ differs i b := by
  have pointAnd : ∀ p q r s : Bool, (p && q) = false ∧ (r && s) = true →
      (p = false ∧ r = true) ∨ (q = false ∧ s = true) := by decide +kernel
  have pointOr : ∀ p q r s : Bool, (p || q) = false ∧ (r || s) = true →
      (p = false ∧ r = true) ∨ (q = false ∧ s = true) := by decide +kernel
  unfold differs at *
  cases t with
  | false =>
    exact pointOr _ _ _ _ (by simpa [band, BitVec.getLsbD_or] using yes)
  | true =>
    exact pointAnd _ _ _ _ (by simpa [band, BitVec.getLsbD_and] using yes)

theorem liveSep {s : Finset W} {k : ℕ} (p : Live goal s k) (i : Fin 31) :
    ∃ w ∈ s, differs i w := by
  induction p with
  | done =>
    have h : ∀ j, differs j goal := by unfold differs; decide +kernel
    exact ⟨goal, by simp, h i⟩
  | skip _ ih => exact ih
  | @bin r k a b t _ _ _ _ ih =>
    obtain ⟨w,hw,hd⟩ := ih
    rcases Finset.mem_insert.mp hw with rfl | hm
    · rcases binDiff hd with hh | hh
      · exact ⟨a, by simp, hh⟩
      · exact ⟨b, by simp, hh⟩
    · exact ⟨w, by simp [hm], hd⟩

theorem cutsSpec (ws : List W) (i : Fin 31) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : (p && Bool.xor p q) = true ↔ q = false ∧ p = true := by
      cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

theorem fullCuts {ws : List W} {k : ℕ} (p : Live goal ws.toFinset k) : cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := liveSep p ⟨j, hj⟩
  have hbit := (cutsSpec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 31)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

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

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def orderedInsert {α : Type} (le : α → α → Bool) (a : α) : List α → List α
  | [] => [a]
  | b :: tail => if le a b then a :: b :: tail else b :: orderedInsert le a tail

def orderedList {α : Type} (le : α → α → Bool) : List α → List α
  | [] => []
  | a :: tail => orderedInsert le a (orderedList le tail)

theorem orderedInsert_perm {α : Type} (le : α → α → Bool) (a : α) (ws : List α) :
    (orderedInsert le a ws).Perm (a :: ws) := by
  induction ws with
  | nil => rfl
  | cons b rest ih =>
    unfold orderedInsert
    split
    · rfl
    · exact (ih.cons b).trans (.swap a b rest)

theorem orderedList_perm {α : Type} (le : α → α → Bool) (ws : List α) :
    (orderedList le ws).Perm ws := by
  induction ws with
  | nil => rfl
  | cons a rest ih =>
    exact (orderedInsert_perm le a (orderedList le rest)).trans (ih.cons a)

theorem orderedInsert_map {α β : Type} (leA : α → α → Bool) (leB : β → β → Bool)
    (f : α → β) (h : ∀ a b, leA a b = leB (f a) (f b)) (a : α) (ws : List α) :
    (orderedInsert leA a ws).map f = orderedInsert leB (f a) (ws.map f) := by
  induction ws with
  | nil => rfl
  | cons b tail ih =>
    simp only [orderedInsert, List.map_cons, h a b]
    split <;> simp [ih]

theorem orderedList_map {α β : Type} (leA : α → α → Bool) (leB : β → β → Bool)
    (f : α → β) (h : ∀ a b, leA a b = leB (f a) (f b)) (ws : List α) :
    (orderedList leA ws).map f = orderedList leB (ws.map f) := by
  induction ws with
  | nil => rfl
  | cons a tail ih =>
    simp only [orderedList, List.map_cons, orderedInsert_map leA leB f h, ih]

def orderWord (ws : List W) : List W := orderedList (fun a b => Nat.ble a.toNat b.toNat) ws

theorem orderWord_perm (ws : List W) : (orderWord ws).Perm ws :=
  orderedList_perm _ ws

theorem orderWord_finset (ws : List W) : (orderWord ws).toFinset = ws.toFinset := by
  ext w
  simp [(orderWord_perm ws).mem_iff]

theorem orderWord_nodup {ws : List W} (h : ws.Nodup) : (orderWord ws).Nodup :=
  (orderWord_perm ws).nodup_iff.mpr h

def nextOK (k : ℕ) (next : List W → Bool) (previous kept : List W) (z : W) : Bool :=
  properWord z && !(previous.contains z) && decide ((z :: kept).length ≤ k + 1) &&
    (cuts (z :: kept) == -1) && next (orderWord (z :: kept))

def tryBinary (k : ℕ) (next : List W → Bool) (a b : W) (r : List W) : Bool :=
  [true, false].any fun t =>
    (keepChoices a b r).any fun kept => nextOK k next (a :: b :: r) kept (band t a b)

def run : ℕ → List W → Bool
  | 0, ws => ws == [goal]
  | k + 1, ws => (ws == [goal]) ||
      (pairs ws).any (fun (a, b, r) => tryBinary k (run k) a b r)

theorem nextOK_yes {remaining budget : ℕ} {z : W} {previous kept : List W}
    {rest : Finset W} (eq : kept.toFinset = rest) (nd : kept.Nodup)
    (nz : properWord z = true) (fresh : z ∉ previous) (hOld : z ∉ rest) (h : Live goal (insert z rest) remaining)
    (le : remaining ≤ budget)
    (yes : run budget (orderWord (z :: kept)) = true) :
    nextOK budget (run budget) previous kept z = true := by
  have nd' : (z :: kept).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, nd⟩
    intro hm
    exact hOld (by simpa [← eq] using hm)
  have hh : Live goal (z :: kept).toFinset remaining := by simpa [eq] using h
  have len := liveCard hh
  rw [List.toFinset_card_of_nodup nd'] at len
  have len' : (z :: kept).length ≤ budget + 1 := len.trans (by omega)
  have shorter : kept.length ≤ budget := by simpa using len'
  simp [nextOK, nz, fresh, shorter, fullCuts hh, yes]

set_option maxHeartbeats 0 in
theorem run_complete {s : Finset W} {k : ℕ} (p : Live goal s k) :
    ∀ budget ≥ k, ∀ ws : List W, ws.Nodup → ws.toFinset = s → run budget ws = true := by
  induction p with
  | done =>
    intro budget _ ws nd eq
    have he := singleton_list nd eq
    subst ws
    cases budget <;> simp [run]
  | skip _ ih =>
    exact fun budget h ws nd eq => ih budget (by omega) ws nd eq
  | @bin rest k a b t ne prop fresh hTail ih =>
    intro budget hBudget ws nd eq
    cases budget with
    | zero => omega
    | succ bgt =>
      have ha : a ∈ ws := by simp [← List.mem_toFinset, eq]
      have hb : b ∈ ws := by simp [← List.mem_toFinset, eq]
      obtain ⟨r, both, hp⟩ := pick_two ha hb ne
      have aside {v : W} (h : v ∉ insert a (insert b rest)) : v ∉ ws := by
        intro m
        apply h
        simpa [← eq] using (List.mem_toFinset.mpr m)
      have nz : band t a b ∉ rest := fun hm => fresh (by simp [hm])
      have le : k ≤ bgt := by omega
      rw [run]
      apply Bool.or_eq_true_iff.mpr
      right
      apply List.any_eq_true.mpr
      rcases both with hm | hm
      · refine ⟨(a, b, r), hm, ?_⟩
        obtain ⟨kept, belongs, hn, ke⟩ := recover_kept hp nd eq
        have nz' : band t a b ∉ a :: b :: r := by
          intro hm
          exact aside fresh (hp.mem_iff.mpr hm)
        have nd' : (band t a b :: kept).Nodup := by
          simp [List.nodup_cons, hn, ← List.mem_toFinset, ke, nz]
        have eval := ih bgt le _ (orderWord_nodup nd') (by simp [orderWord_finset, ke])
        exact List.any_eq_true.mpr ⟨t, by cases t <;> simp, List.any_eq_true.mpr
          ⟨kept, belongs, nextOK_yes ke hn prop nz' nz hTail le eval⟩⟩
      · refine ⟨(b, a, r), hm, ?_⟩
        have hp' := hp
        have hs : ws.toFinset = insert b (insert a rest) := by
          simpa [Finset.insert_comm] using eq
        obtain ⟨kept, belongs, hn, ke⟩ := recover_kept
          ((hp').trans (List.Perm.swap _ _ _)) nd hs
        have same : band t a b = band t b a := by cases t <;> simp [band, BitVec.and_comm, BitVec.or_comm]
        have nz' : band t a b ∉ b :: a :: r := by
          intro hm
          exact aside fresh ((hp.trans (List.Perm.swap _ _ _)).mem_iff.mpr hm)
        have nd' : (band t a b :: kept).Nodup := by
          simp [List.nodup_cons, hn, ← List.mem_toFinset, ke, nz]
        have eval := ih bgt le _ (orderWord_nodup nd') (by simp [orderWord_finset, ke])
        exact List.any_eq_true.mpr ⟨t, by cases t <;> simp, List.any_eq_true.mpr
          ⟨kept, belongs, by rw [← same]; exact nextOK_yes ke hn prop nz' nz hTail le eval⟩⟩

def runRoots (k : ℕ) (roots : List W) : Bool :=
  roots.sublists.any fun ws => decide (ws.length ≤ k + 1) && (cuts ws == -1) && run k ws

theorem runRoots_complete {k : ℕ} {roots : List W} (nd : roots.Nodup)
    (p : Build goal roots.toFinset k) : runRoots k roots = true := by
  obtain ⟨stock, subset, live⟩ := compress p
  let ws := roots.filter (fun u => decide (u ∈ stock))
  have hz : ws.toFinset = stock := by
    ext u
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    intro h
    exact List.mem_toFinset.mp (subset h)
  have hn : ws.Nodup := nd.filter _
  have lp : Live goal ws.toFinset k := by simpa [hz] using live
  have lc := liveCard lp
  rw [List.toFinset_card_of_nodup hn] at lc
  exact List.any_eq_true.mpr ⟨ws, List.mem_sublists.mpr (List.filter_sublist), by
    simp [lc, fullCuts lp, run_complete live _ le_rfl ws hn hz]⟩

abbrev Wire (X : Type) := X → Bool

def Av {X : Type} (s : Set (Wire X)) (f : Wire X) : Prop :=
  (∃ b : Bool, f = fun _ => b) ∨ f ∈ s

def comb {X : Type} (tag : Bool) (a b : Wire X) : Wire X :=
  fun x => if tag then a x && b x else a x || b x

inductive Prog {X : Type} : Set (Wire X) → Wire X → Nat → Prop where
  | done {s f} (h : Av s f) : Prog s f 0
  | gate {s f a b k} (tag : Bool) (ha : Av s a) (hb : Av s b)
      (tail : Prog (insert (comb tag a b) s) f k) : Prog s f (k + 1)

def pull {X Y : Type} (ι : Y → X) (w : Wire X) : Wire Y := fun y => w (ι y)

private theorem avRebase {X : Type} {s t : Set (Wire X)} {f : Wire X}
    (h : Av s f) (hs : ∀ u ∈ s, Av t u) : Av t f := by
  rcases h with hc | h
  · exact Or.inl hc
  · exact hs _ h

theorem progRebase {X : Type} {s : Set (Wire X)} {f : Wire X} {k : Nat}
    (p : Prog s f k) : ∀ t, (∀ u ∈ s, Av t u) → Prog t f k := by
  induction p with
  | done h => exact fun _ hs => .done (avRebase h hs)
  | gate tag ha hb tail ih =>
    intro t hs
    apply Prog.gate tag (avRebase ha hs) (avRebase hb hs)
    apply ih
    intro u hu
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · exact Or.inr (Set.mem_insert _ _)
    · rcases hs _ hu with h | h
      · exact Or.inl h
      · exact Or.inr (Set.mem_insert_of_mem _ h)

private theorem pullAv {X Y : Type} (ι : Y → X) {s : Set (Wire X)} {f : Wire X}
    (h : Av s f) : Av (pull ι '' s) (pull ι f) := by
  rcases h with ⟨b, rfl⟩ | h
  · exact Or.inl ⟨b, rfl⟩
  · exact Or.inr ⟨f, h, rfl⟩

private theorem pullInsert {X Y : Type} (ι : Y → X) {s : Set (Wire X)} {g : Wire X}
    {w : Wire Y} (h : w ∈ pull ι '' insert g s) :
    Av (insert (pull ι g) (pull ι '' s)) w := by
  obtain ⟨u, hu, rfl⟩ := h
  rcases Set.mem_insert_iff.mp hu with rfl | hu
  · exact Or.inr (Set.mem_insert _ _)
  · exact Or.inr (Set.mem_insert_of_mem _ ⟨u, hu, rfl⟩)

theorem pullProg {X Y : Type} (ι : Y → X) {s : Set (Wire X)} {f : Wire X} {k : Nat}
    (p : Prog s f k) : Prog (pull ι '' s) (pull ι f) k := by
  induction p with
  | done h => exact .done (pullAv ι h)
  | gate tag ha hb tail ih =>
    exact .gate tag (pullAv ι ha) (pullAv ι hb) (progRebase ih _ (fun _ h => pullInsert ι h))

private theorem eraseAv {X : Type} {s : Set (Wire X)} {pin u : Wire X}
    (h : Av s u) (hne : u ≠ pin) : Av (s \ {pin}) u := by
  rcases h with hc | hu
  · exact Or.inl hc
  · exact Or.inr ⟨hu, by simpa using hne⟩

private theorem eraseInsert {X : Type} {s : Set (Wire X)} {pin g u : Wire X}
    (h : u ∈ (insert g s) \ {pin}) : Av (insert g (s \ {pin})) u := by
  rcases Set.mem_insert_iff.mp h.1 with rfl | hu
  · exact Or.inr (Set.mem_insert _ _)
  · exact Or.inr (Set.mem_insert_of_mem _ ⟨hu, h.2⟩)

private theorem collapseBin {X : Type} {s : Set (Wire X)} {a b : Wire X} (tag : Bool)
    (ha : Av s a) (hb : Av s b)
    (h : (∃ v : Bool, a = fun _ => v) ∨ ∃ v : Bool, b = fun _ => v) : Av s (comb tag a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases tag <;> cases v
    · rw [show comb false (fun _ => false) b = b by funext x; simp [comb]]
      exact hb
    · exact Or.inl ⟨true, by funext x; simp [comb]⟩
    · exact Or.inl ⟨false, by funext x; simp [comb]⟩
    · rw [show comb true (fun _ => true) b = b by funext x; simp [comb]]
      exact hb
  · cases tag <;> cases v
    · rw [show comb false a (fun _ => false) = a by funext x; simp [comb]]
      exact ha
    · exact Or.inl ⟨true, by funext x; simp [comb]⟩
    · exact Or.inl ⟨false, by funext x; simp [comb]⟩
    · rw [show comb true a (fun _ => true) = a by funext x; simp [comb]]
      exact ha

private theorem collapsePull {X Y : Type} (ι : Y → X) {s : Set (Wire X)} {g f : Wire X} {k : Nat}
    (tail : Prog (insert g s) f k) (hg : Av (pull ι '' s) (pull ι g)) :
    Prog (pull ι '' s) (pull ι f) k := by
  apply progRebase (pullProg ι tail)
  rintro w ⟨u, hu, rfl⟩
  rcases Set.mem_insert_iff.mp hu with rfl | hu
  · exact hg
  · exact Or.inr ⟨u, hu, rfl⟩

theorem pruneOrSave {X Y : Type} (ι : Y → X) (pin : Wire X) {s : Set (Wire X)} {f : Wire X} {k : Nat}
    (p : Prog s f k) (hp : ∃ b : Bool, pull ι pin = fun _ => b)
    (hf : ¬ ∃ b : Bool, pull ι f = fun _ => b) :
    Prog (s \ {pin}) f k ∨ ∃ j < k, Prog (pull ι '' s) (pull ι f) j := by
  classical
  induction p with
  | @done s f h =>
    by_cases hEq : f = pin
    · subst f
      exact (hf hp).elim
    · exact Or.inl (.done (eraseAv h hEq))
  | @gate s f a b k tag ha hb tail ih =>
    by_cases hit : a = pin ∨ b = pin
    · have constArg : (∃ v : Bool, pull ι a = fun _ => v) ∨ ∃ v : Bool, pull ι b = fun _ => v := by
        rcases hit with rfl | rfl
        · exact Or.inl hp
        · exact Or.inr hp
      exact Or.inr ⟨k, Nat.lt_succ_self _, collapsePull ι tail
        (collapseBin tag (pullAv ι ha) (pullAv ι hb) constArg)⟩
    · rcases ih hf with trimmed | ⟨j, small, restricted⟩
      · exact Or.inl (.gate tag (eraseAv ha (not_or.mp hit).1) (eraseAv hb (not_or.mp hit).2)
          (progRebase trimmed _ (fun _ h => eraseInsert h)))
      · exact Or.inr ⟨j + 1, Nat.succ_lt_succ small, .gate tag (pullAv ι ha) (pullAv ι hb)
          (progRebase restricted _ (fun _ h => pullInsert ι h))⟩

private theorem avMonoAt {X : Type} {s : Set (Wire X)} {f : Wire X} {x y : X}
    (av : Av s f) (roots : ∀ w ∈ s, w x = true → w y = true) :
    f x = true → f y = true := by
  rcases av with ⟨b, rfl⟩ | mem
  · exact id
  · exact roots _ mem

private theorem boolCombMono : ∀ (tag ax ay bx byv : Bool),
    (ax = true → ay = true) → (bx = true → byv = true) →
    (if tag then ax && bx else ax || bx) = true →
    (if tag then ay && byv else ay || byv) = true := by decide +kernel

theorem progMonoAt {X : Type} {s : Set (Wire X)} {f : Wire X} {k : Nat}
    (p : Prog s f k) (x y : X) (roots : ∀ w ∈ s, w x = true → w y = true) :
    f x = true → f y = true := by
  induction p with
  | done av => exact avMonoAt av roots
  | gate tag ha hb tail ih =>
    apply ih
    intro w mem
    rcases Set.mem_insert_iff.mp mem with rfl | old
    · exact boolCombMono _ _ _ _ _ (avMonoAt ha roots) (avMonoAt hb roots)
    · exact roots w old

theorem projectRead {X Y : Type} (ι : Y → X) (pin : Wire X) {s : Set (Wire X)}
    {f : Wire X} {k : Nat} (p : Prog s f k) (pinFixed : pull ι pin = fun _ => false)
    (nonconstant : ¬ ∃ b : Bool, pull ι f = fun _ => b) {positive negative : X}
    (pos : f positive = true) (neg : f negative = false)
    (restOrder : ∀ w ∈ s, w ≠ pin → w positive = true → w negative = true) :
    ∃ j < k, Prog (pull ι '' s) (pull ι f) j := by
  rcases pruneOrSave ι pin p ⟨false, pinFixed⟩ nonconstant with removed | saved
  · have roots : ∀ w ∈ s \ {pin}, w positive = true → w negative = true := by
      intro w mem
      exact restOrder w mem.1 (by simpa using mem.2)
    have impossible := progMonoAt removed positive negative roots pos
    rw [neg] at impossible
    contradiction
  · exact saved

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def rd {X : Type} (w : List (Wire X)) (i : ℕ) : Wire X :=
  fun x => (w.map fun f => f x).getD i false

def gateValue {X : Type} (w : List (Wire X)) (g : Gate) : Wire X :=
  fun x => g.op.eval (g.inputs.map fun i => rd w i x)

theorem readAvailable {X : Type} {s : Set (Wire X)} {w : List (Wire X)}
    (hw : ∀ u ∈ w, Av s u) (i : ℕ) : Av s (rd w i) := by
  by_cases h : i < w.length
  · have e : rd w i = w[i] := by funext x; simp [rd, h]
    rw [e]
    exact hw _ (List.getElem_mem h)
  · exact Or.inl ⟨false, by funext x; simp [rd, Nat.le_of_not_lt h]⟩

theorem gateKind {X : Type} {s : Set (Wire X)} {w : List (Wire X)}
    (hw : ∀ u ∈ w, Av s u) (g : Gate)
    (hop : g.op = .and ∨ g.op = .or) (hlen : g.inputs.length ≤ 2) :
    Av s (gateValue w g) ∨
      (∃ t a b, Av s a ∧ Av s b ∧ gateValue w g = comb t a b) := by
  obtain ⟨op, args⟩ := g
  simp only at hop hlen
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨k, r⟩⟩⟩
  · exact .inl (.inl ⟨op.eval [], by funext x; simp [gateValue]⟩)
  · rcases hop with rfl | rfl
    · rw [show gateValue w ⟨.and, [i]⟩ = rd w i by funext x; simp [gateValue, GateOp.eval]]
      exact .inl (readAvailable hw i)
    · rw [show gateValue w ⟨.or, [i]⟩ = rd w i by funext x; simp [gateValue, GateOp.eval]]
      exact .inl (readAvailable hw i)
  · rcases hop with rfl | rfl
    · exact .inr ⟨true, _, _, readAvailable hw i, readAvailable hw j,
        by funext x; simp [gateValue, GateOp.eval, comb]⟩
    · exact .inr ⟨false, _, _, readAvailable hw i, readAvailable hw j,
        by funext x; simp [gateValue, GateOp.eval, comb]⟩
  · simp at hlen

theorem appendKnown {X : Type} {s : Set (Wire X)} {w : List (Wire X)} {sig : Wire X}
    (hw : ∀ u ∈ w, Av s u) (known : Av s sig) :
    ∀ u ∈ w ++ [sig], Av s u := by
  intro same hm
  rcases List.mem_append.mp hm with hm | hm
  · exact hw _ hm
  · rw [List.mem_singleton.mp hm]
    exact known

theorem appendNew {X : Type} {s : Set (Wire X)} {w : List (Wire X)} {sig : Wire X}
    (hw : ∀ u ∈ w, Av s u) :
    ∀ u ∈ w ++ [sig], Av (insert sig s) u := by
  apply appendKnown
  · intro u hm
    exact (hw u hm).imp_right (Set.mem_insert_of_mem sig)
  · exact .inr (Set.mem_insert _ _)

theorem gatesProg {X : Type} (gs : List Gate)
    (hg : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2)
    (o : ℕ) : ∀ (w : List (Wire X)) (s : Set (Wire X)), (∀ u ∈ w, Av s u) →
      ∃ k ≤ gs.length, Prog s (rd (gs.foldl (fun w g => w ++ [gateValue w g]) w) o) k := by
  induction gs with
  | nil => exact fun w s hw => ⟨0, le_rfl, .done (readAvailable hw o)⟩
  | cons g gs ih =>
    intro w s hw
    have info := hg g (by simp)
    have ih := ih fun v m => hg v (by simp [m])
    rcases gateKind hw g info.1 info.2 with plain | ⟨t, a, b, ha, hb, eq⟩
    · obtain ⟨k, hk, p⟩ := ih (w ++ [gateValue w g]) s (appendKnown hw plain)
      exact ⟨k, by simp; omega, p⟩
    · obtain ⟨k, hk, p⟩ := ih (w ++ [gateValue w g]) (insert (comb t a b) s)
        (by rw [eq]; exact appendNew hw)
      exact ⟨k + 1, by simpa using hk, .gate t ha hb p⟩

theorem gateWires {X : Type} (gs : List Gate) (x : X) : ∀ w : List (Wire X),
    (gs.foldl (fun w g => w ++ [gateValue w g]) w).map (fun f => f x) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (w.map fun f => f x) := by
  induction gs with
  | nil => exact fun _ => rfl
  | cons g gs ih =>
    intro w
    simp only [List.foldl_cons, ih, List.map_append, List.map_cons, List.map_nil]
    rfl

def Rep {X : Type} (atRow : Fin 62 → X) (f : Wire X) (word : W) : Prop :=
  ∀ i, f (atRow i) = word[i.val]

def known (s : Finset W) (v : W) : Prop := v = 0 ∨ v = ~~~0 ∨ v ∈ s

theorem knownInsert {s : Finset W} {v : W} (z : W) (h : known s v) : known (insert z s) v := by
  rcases h with hz | ho | hm
  · exact .inl hz
  · exact .inr (.inl ho)
  · exact .inr (.inr (Finset.mem_insert_of_mem hm))

theorem knownBand {s : Finset W} {a b : W} (t : Bool) (ha : known s a) (hb : known s b) :
    known s (band t a b) ∨ a ∈ s ∧ b ∈ s ∧ a ≠ b := by
  rcases ha with rfl | rfl | ha'
  · cases t
    · exact .inl (by simpa [band] using hb)
    · exact .inl (by simp [band, known])
  · cases t
    · left
      change known s (BitVec.allOnes 62 ||| b)
      rw [BitVec.allOnes_or]
      exact .inr (.inl rfl)
    · left
      change known s (BitVec.allOnes 62 &&& b)
      rw [BitVec.allOnes_and]
      exact hb
  rcases hb with rfl | rfl | hb'
  · cases t
    · exact .inl (by simpa [band, known] using (Or.inr (Or.inr ha') : known s a))
    · exact .inl (by simp [band, known])
  · cases t
    · left
      change known s (a ||| BitVec.allOnes 62)
      rw [BitVec.or_allOnes]
      exact .inr (.inl rfl)
    · left
      change known s (a &&& BitVec.allOnes 62)
      rw [BitVec.and_allOnes]
      exact .inr (.inr ha')
  by_cases he : a = b
  · subst b
    cases t <;> simp [band, known, ha']
  · exact .inr ⟨ha', hb', he⟩

theorem repAvailable {X : Type} {atRow : Fin 62 → X} {s : Set (Wire X)} {arena : Finset W}
    {f : Wire X} (repr : ∀ u ∈ s, ∃ v, Rep atRow u v ∧ known arena v) (av : Av s f) :
    ∃ v, Rep atRow f v ∧ known arena v := by
  rcases av with ⟨b, rfl⟩ | hm
  · cases b
    · exact ⟨0, fun i => by simp, .inl rfl⟩
    · exact ⟨~~~0, fun i => (BitVec.getElem_allOnes i.val i.isLt).symm, .inr (.inl rfl)⟩
  · exact repr _ hm

theorem repBand {X : Type} {atRow : Fin 62 → X} {a b : Wire X} {wa wb : W}
    (t : Bool) (ha : Rep atRow a wa) (hb : Rep atRow b wb) :
    Rep atRow (comb t a b) (band t wa wb) := by
  intro i
  cases t <;> simp [comb, band, ha i, hb i]

theorem reprAddKeep {X : Type} {atRow : Fin 62 → X} {u : Wire X} {s : Set (Wire X)}
    {arena : Finset W} {v : W}
    (repr : ∀ u ∈ s, ∃ v, Rep atRow u v ∧ known arena v)
    (hu : Rep atRow u v) (old : known arena v) :
    ∀ f ∈ insert u s, ∃ w, Rep atRow f w ∧ known arena w := by
  intro f hm
  rcases Set.mem_insert_iff.mp hm with rfl | hm
  · exact ⟨v, hu, old⟩
  · exact repr _ hm

theorem reprAddNew {X : Type} {atRow : Fin 62 → X} {u : Wire X} {s : Set (Wire X)}
    {arena : Finset W} {v : W}
    (repr : ∀ u ∈ s, ∃ v, Rep atRow u v ∧ known arena v) (hu : Rep atRow u v) :
    ∀ f ∈ insert u s, ∃ w, Rep atRow f w ∧ known (insert v arena) w := by
  intro f hm
  rcases Set.mem_insert_iff.mp hm with rfl | hm
  · exact ⟨v, hu, .inr (.inr (Finset.mem_insert_self _ _))⟩
  · obtain ⟨w, hw, knownW⟩ := repr _ hm
    exact ⟨w, hw, knownInsert v knownW⟩

theorem invalid_known {z : W} {s : Finset W} (h : properWord z = false) :
    known s z := by
  by_cases hz : z = 0
  · exact .inl hz
  · by_cases ho : z = ~~~0
    · exact .inr (.inl ho)
    · have hz' : (z == (0 : W)) = false := Bool.eq_false_iff.mpr (fun e => hz (beq_iff_eq.mp e))
      have ho' : (z == ~~~(0 : W)) = false := Bool.eq_false_iff.mpr (fun e => ho (beq_iff_eq.mp e))
      simp only [properWord, hz', ho', Bool.not_false, Bool.true_and, Bool.true_eq_false] at h

theorem compileWord {X : Type} {atRow : Fin 62 → X}
    {s : Set (Wire X)} {f : Wire X} {k : ℕ}
    (p : Prog s f k) (target : Rep atRow f goal) :
    ∀ arena : Finset W, (∀ u ∈ s, ∃ v, Rep atRow u v ∧ known arena v) → Build goal arena k := by
  induction p with
  | done av =>
    intro arena repr
    obtain ⟨v, hv, ok⟩ := repAvailable repr av
    have e : v = goal := BitVec.eq_of_getElem_eq (fun i hi => (hv ⟨i, hi⟩).symm.trans (target ⟨i, hi⟩))
    subst v
    rcases ok with hz | ho | hm
    · exact ((by decide : goal ≠ 0) hz).elim
    · exact ((by decide : goal ≠ ~~~0) ho).elim
    · exact .done hm
  | gate t ha hb tail ih =>
    intro arena repr
    obtain ⟨a, hA, ka⟩ := repAvailable repr ha
    obtain ⟨b, hB, kb⟩ := repAvailable repr hb
    have h := repBand t hA hB
    rcases knownBand t ka kb with old | ⟨ma, mb, ne⟩
    · exact .skip (ih target _ (reprAddKeep repr h old))
    · by_cases proper : properWord (band t a b) = true
      · exact .bin t ma mb ne proper (ih target _ (reprAddNew repr h))
      · have empty : properWord (band t a b) = false := Bool.eq_false_iff.mpr proper
        exact .skip (ih target _ (reprAddKeep repr h (invalid_known empty)))

theorem padBuild {s : Finset W} {k b : ℕ} (e : k ≤ b) (h : Build goal s k) :
    Build goal s b := by
  induction e with
  | refl => exact h
  | step _ ih => exact .skip ih

theorem rejectProg {X : Type} {atRow : Fin 62 → X} {s : Set (Wire X)} {f : Wire X}
    {roots : List W} {k b : ℕ} (p : Prog s f k) (le : k ≤ b)
    (repr : ∀ u ∈ s, ∃ w, Rep atRow u w ∧ known roots.toFinset w) (tar : Rep atRow f goal)
    (nd : roots.Nodup) (reject : runRoots b roots = false) : False := by
  have yes := runRoots_complete nd (padBuild le (compileWord p tar roots.toFinset repr))
  rw [reject] at yes
  contradiction

private def natSep (w : Nat) : Nat := ((w >>> 31) &&& ((w >>> 31) ^^^ w)) % 2147483648

private def natCuts (ws : List Nat) : Nat := ws.foldr (fun w v => natSep w ||| v) 0

private theorem natSep_eq (w : W) : natSep w.toNat = (sep w).toNat := by
  simp only [natSep, sep, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_xor, BitVec.toNat_ushiftRight]

private theorem natCuts_eq (ws : List W) : natCuts (ws.map BitVec.toNat) = (cuts ws).toNat := by
  induction ws with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, natCuts, cuts, List.foldr_cons] at ih ⊢
    rw [natSep_eq, ih, BitVec.toNat_or]

private theorem beqNat {n : ℕ} (x y : BitVec n) : (x.toNat == y.toNat) = (x == y) :=
  Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, BitVec.toNat_inj])

private theorem beqSingle (ws : List W) (w : W) :
    (ws.map BitVec.toNat == [w.toNat]) = (ws == [w]) := by
  cases ws with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => simpa [List.beq] using beqNat a w
    | cons b other => simp [beqNat]

private theorem singles_map {α β : Type} (f : α → β) (ws : List α) :
    singles (ws.map f) = (singles ws).map (fun (a, r) => (f a, r.map f)) := by
  induction ws with
  | nil => rfl
  | cons a r ih => simp only [List.map_cons, singles, ih, List.map_map]; rfl

private theorem pairs_map {α β : Type} (f : α → β) (ws : List α) :
    pairs (ws.map f) = (pairs ws).map (fun (a, b, r) => (f a, f b, r.map f)) := by
  induction ws with
  | nil => rfl
  | cons a r ih =>
    simp only [List.map_cons, pairs, singles_map, ih, List.map_append, List.map_map]
    rfl

private def nband (t : Bool) (a b : Nat) : Nat := if t then a &&& b else a ||| b

private theorem nband_eq (t : Bool) (a b : W) :
    nband t a.toNat b.toNat = (band t a b).toNat := by
  cases t <;> simp [nband, band, BitVec.toNat_and, BitVec.toNat_or]

private theorem ncontains_eq (ws : List W) (z : W) :
    (ws.map BitVec.toNat).contains z.toNat = ws.contains z :=
  Bool.eq_iff_iff.mpr (by simp [List.contains_iff_mem, BitVec.toNat_inj])

private def nProper (z : Nat) : Bool := !(z == 0) && !(z == 4611686018427387903)

private theorem nProper_eq (z : W) : nProper z.toNat = properWord z := by
  have zero : 0 = (0 : W).toNat := rfl
  have ones : 4611686018427387903 = (~~~(0 : W)).toNat := rfl
  simp only [nProper, properWord, zero, ones, beqNat]

def orderNat (ws : List Nat) : List Nat := orderedList Nat.ble ws

theorem orderNat_eq (ws : List W) : (orderWord ws).map BitVec.toNat = orderNat (ws.map BitVec.toNat) := by
  unfold orderWord orderNat
  exact orderedList_map (fun a b : W => Nat.ble a.toNat b.toNat)
    Nat.ble BitVec.toNat (fun _ _ => rfl) ws

private def nnextOK (k : Nat) (next : List Nat → Bool) (previous kept : List Nat) (z : Nat) : Bool :=
  nProper z && !(previous.contains z) && decide (kept.length ≤ k) &&
    ((natSep z ||| natCuts kept) == 2147483647) && next (orderNat (z :: kept))

private theorem nnextOK_eq (k : Nat) (a : List Nat → Bool) (b : List W → Bool)
    (equiv : ∀ ws, a (ws.map BitVec.toNat) = b ws) (pv kp : List W) (z : W) :
    nnextOK k a (pv.map BitVec.toNat) (kp.map BitVec.toNat) z.toNat = nextOK k b pv kp z := by
  have exactly := equiv (orderWord (z :: kp))
  have mask : 2147483647 = (-1 : BitVec 31).toNat := rfl
  simp only [nnextOK, nextOK, nProper_eq, ncontains_eq, List.length_map, List.length_cons,
    Nat.add_le_add_iff_right, natSep_eq, natCuts_eq, ← BitVec.toNat_or,
    mask, beqNat, orderNat_eq, List.map_cons] at exactly ⊢
  simp only [cuts, List.foldr_cons]
  rw [exactly]

def ntryBinary (k : Nat) (next : List Nat → Bool) (a b : Nat) (r : List Nat) : Bool :=
  let base := natCuts r
  [true, false].any fun t =>
    let z := nband t a b
    let u := natSep z
    let first := nProper z && !(r.contains z) && !decide (z = a) && !decide (z = b)
    first &&
      ((decide (r.length ≤ k) && ((u ||| base) == 2147483647) && next (orderNat (z :: r))) ||
       (decide (r.length + 1 ≤ k) && ((u ||| (natSep a ||| base)) == 2147483647) && next (orderNat (z :: a :: r))) ||
       (decide (r.length + 1 ≤ k) && ((u ||| (natSep b ||| base)) == 2147483647) && next (orderNat (z :: b :: r))) ||
       (decide (r.length + 2 ≤ k) && ((u ||| (natSep a ||| (natSep b ||| base))) == 2147483647) &&
          next (orderNat (z :: a :: b :: r))))

private theorem ntryBinary_plain (k : Nat) (next : List Nat → Bool) (a b : Nat) (r : List Nat) :
    ntryBinary k next a b r =
      [true,false].any fun t =>
        [r,a::r,b::r,a::b::r].any fun kept => nnextOK k next (a::b::r) kept (nband t a b) := by
  simp only [ntryBinary]
  congr 1
  funext t
  rw [show (r.length + 1 + 1) = r.length + 2 by omega]
  simp [nnextOK, natCuts, Bool.and_assoc, Bool.and_or_distrib_left,
    Bool.and_comm, Bool.and_left_comm, Bool.or_assoc, Bool.not_or, Nat.add_assoc]

private theorem ntryBinary_eq (k : Nat) (a : List Nat → Bool) (b : List W → Bool)
    (equiv : ∀ ws, a (ws.map BitVec.toNat) = b ws) (x y : W) (r : List W) :
    ntryBinary k a x.toNat y.toNat (r.map BitVec.toNat) = tryBinary k b x y r := by
  rw [ntryBinary_plain]
  simp only [tryBinary]
  congr 1
  funext t
  rw [nband_eq]
  simp only [keepChoices, List.any_cons, List.any_nil, Bool.or_false]
  have h₁ := nnextOK_eq k a b equiv (x::y::r) r (band t x y)
  have h₂ := nnextOK_eq k a b equiv (x::y::r) (x::r) (band t x y)
  have h₃ := nnextOK_eq k a b equiv (x::y::r) (y::r) (band t x y)
  have h₄ := nnextOK_eq k a b equiv (x::y::r) (x::y::r) (band t x y)
  simp only [List.map_cons] at h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]

def nrun : Nat → List Nat → Bool
  | 0, ws => ws == [4611686016279904256]
  | k + 1, ws => (ws == [4611686016279904256]) ||
      (pairs ws).any (fun (a, b, r) => ntryBinary k (nrun k) a b r)

theorem nrun_eq (k : Nat) (ws : List W) : nrun k (ws.map BitVec.toNat) = run k ws := by
  have dest : 4611686016279904256 = goal.toNat := rfl
  induction k generalizing ws with
  | zero => simp only [nrun, run, dest, beqSingle]
  | succ k ih =>
    simp only [nrun, run, dest, beqSingle, pairs_map, List.any_map]
    congr 1
    congr 1
    funext q
    obtain ⟨a,b,r⟩ := q
    exact ntryBinary_eq k _ _ ih a b r

def nrunRoots (k : Nat) (roots : List Nat) : Bool :=
  roots.sublists.any fun ws => decide (ws.length ≤ k + 1) &&
    (natCuts ws == 2147483647) && nrun k ws

theorem nrunRoots_eq (k : Nat) (roots : List W) :
    nrunRoots k (roots.map BitVec.toNat) = runRoots k roots := by
  have mask : 2147483647 = (-1 : BitVec 31).toNat := rfl
  simp only [nrunRoots, runRoots, List.sublists_map, List.any_map]
  congr 1
  funext ws
  simp only [Function.comp_apply, List.length_map, natCuts_eq, mask, beqNat, nrun_eq]

private abbrev ReplayState := ℕ × List Nat

private theorem anyIfSingle {α : Type} (b : Bool) (x : α) (p : α → Bool) :
    ((if b then [x] else []).any p) = (b && p x) := by
  cases b <;> simp

private def nextStates (k : Nat) (previous kept : List Nat) (z : Nat) : List (List Nat) :=
  if nProper z && !(previous.contains z) && decide (kept.length ≤ k) &&
      ((natSep z ||| natCuts kept) == 2147483647) then [orderNat (z :: kept)] else []

private theorem nextStates_exact (k : Nat) (next : List Nat → Bool) (previous kept : List Nat) (z : Nat) :
    (nextStates k previous kept z).any next = nnextOK k next previous kept z := by
  simp only [nextStates, anyIfSingle, nnextOK]

private def binaryStates (k : Nat) (a b : Nat) (r : List Nat) : List (List Nat) :=
  [true, false].flatMap fun t =>
    [r, a :: r, b :: r, a :: b :: r].flatMap fun kept => nextStates k (a :: b :: r) kept (nband t a b)

private theorem binaryStates_exact (k : Nat) (next : List Nat → Bool) (a b : Nat) (r : List Nat) :
    (binaryStates k a b r).any next = ntryBinary k next a b r := by
  simp only [binaryStates, List.any_flatMap, nextStates_exact, ntryBinary_plain]

private def kids (k : Nat) (ws : List Nat) : List (List Nat) :=
  (pairs ws).flatMap (fun (a, b, r) => binaryStates k a b r)

private theorem kids_exact (k : Nat) (next : List Nat → Bool) (ws : List Nat) :
    (kids k ws).any next = (pairs ws).any (fun (a,b,r) => ntryBinary k next a b r) := by
  simp only [kids, List.any_flatMap]
  congr 1
  funext q
  obtain ⟨a,b,r⟩ := q
  exact binaryStates_exact k next a b r

private def replayDone (ws : List Nat) : Bool := ws == [4611686016279904256]

private def evalReplay (s : ReplayState) : Bool := nrun s.1 s.2

private def replayStep : ReplayState → List ReplayState
  | (0, ws) => [(0, ws)]
  | (k + 1, ws) =>
    if replayDone ws then [(0, ws)] else (kids k ws).map (fun child => (k, child))

private theorem replayStep_exact (s : ReplayState) : (replayStep s).any evalReplay = evalReplay s := by
  obtain ⟨k, ws⟩ := s
  cases k with
  | zero => simp [replayStep]
  | succ k =>
    change ((if replayDone ws then [(0, ws)] else (kids k ws).map (fun child => (k, child))).any evalReplay) =
      (replayDone ws || (pairs ws).any (fun (a, b, r) => ntryBinary k (nrun k) a b r))
    cases h : replayDone ws
    · simp only [h, Bool.false_eq_true, ite_false, Bool.false_or, List.any_map]
      exact kids_exact k (nrun k) ws
    · simp only [h, Bool.true_eq, ite_true, Bool.true_or, List.any_cons, List.any_nil, Bool.or_false]
      change replayDone ws = true
      exact h

private def replayRoots (k : Nat) (roots : List Nat) : List ReplayState :=
  roots.sublists.flatMap fun ws =>
    if decide (ws.length ≤ k + 1) && (natCuts ws == 2147483647) then [(k, ws)] else []

private theorem replayRoots_exact (k : Nat) (roots : List Nat) :
    (replayRoots k roots).any evalReplay = nrunRoots k roots := by
  simp only [replayRoots, nrunRoots, List.any_flatMap, anyIfSingle, evalReplay]

private def advanceReplay : Nat → List ReplayState → List ReplayState
  | 0, states => states
  | d + 1, states => advanceReplay d (states.flatMap replayStep)

private theorem advanceReplay_exact (d : Nat) (states : List ReplayState) :
    (advanceReplay d states).any evalReplay = states.any evalReplay := by
  induction d generalizing states with
  | zero => rfl
  | succ d ih => simp only [advanceReplay, ih, List.any_flatMap, replayStep_exact]

def replayQueue (k : Nat) (roots : List Nat) (d : Nat) : List ReplayState :=
  advanceReplay d (replayRoots k roots)

theorem queueToRoots {k d : Nat} {roots : List Nat}
    (h : (replayQueue k roots d).any evalReplay = false) : nrunRoots k roots = false := by
  simpa only [replayQueue, advanceReplay_exact, replayRoots_exact] using h

theorem queueReject {states : List ReplayState} {limit : Nat} (size : states.length ≤ limit)
    (every : ∀ i, i < limit → (states[i]?.any evalReplay) = false) : states.any evalReplay = false := by
  cases e : states.any evalReplay with
  | false => rfl
  | true =>
    obtain ⟨state, mem, yes⟩ := List.any_eq_true.mp e
    obtain ⟨i, bound, hit⟩ := List.mem_iff_getElem.mp mem
    have no := every i (bound.trans_le size)
    rw [List.getElem?_eq_getElem bound, hit] at no
    simp [yes] at no

theorem queueChunks (chunk : Nat) {n : Nat} {states : List ReplayState}
    (small : states.length ≤ chunk * n)
    (cert : ∀ i, i < n → ((states.drop (chunk * i)).take chunk).any evalReplay = false) :
    states.any evalReplay = false := by
  induction n generalizing states with
  | zero =>
    cases states with
    | nil => rfl
    | cons a as => simp at small
  | succ n ih =>
    have first : (states.take chunk).any evalReplay = false := by
      simpa using cert 0 (Nat.zero_lt_succ n)
    have tailLength : (states.drop chunk).length ≤ chunk * n := by
      rw [List.length_drop]
      rw [Nat.mul_succ] at small
      omega
    have tailCert (i : Nat) (hi : i < n) :
        (((states.drop chunk).drop (chunk * i)).take chunk).any evalReplay = false := by
      simpa only [List.drop_drop, Nat.mul_succ, Nat.add_comm]
        using cert (i + 1) (Nat.succ_lt_succ hi)
    have tail := ih tailLength tailCert
    have eq := congrArg (fun s : List ReplayState => s.any evalReplay) (List.take_append_drop chunk states)
    simpa only [List.any_append, first, tail, Bool.false_or] using eq.symm

abbrev CoreInput := Fin 4 × Fin 4
def queriesList : List Nat := [4, 2, 4, 4, 1, 10, 4, 1, 5, 4, 10, 13, 14, 15, 2, 2, 10, 5, 15, 10, 1, 5, 15, 13, 14, 15, 5, 10, 13, 14, 15, 0, 6, 8, 12, 0, 9, 6, 3, 6, 7, 11, 9, 6, 3, 0, 3, 6, 7, 7, 8, 9, 9, 11, 12, 12, 12, 0, 0, 0, 0, 0]
def queries (i : Fin 62) : CoreInput :=
  let k := queriesList.getD i.val 0
  (Fin.ofNat 4 (k / 4), Fin.ofNat 4 (k % 4))
def coreWords : List W := [4467694287040069778, 995749582209869, 16895173116625952, 126100808688482304, 4594832766473863757, 6759866554255760, 150225759622178, 9943159639646208]

def mask66 (i : Fin 6) (j : Fin 6) : Bool := (4055833707 : Nat).testBit (6 * i.val + j.val)

def witness : Circuit := ⟨[
    ⟨.or, [7, 11]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.and, [0, 13]⟩,
    ⟨.or, [6, 14]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [2, 16]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.and, [17, 18]⟩,
    ⟨.or, [15, 19]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.and, [3, 21]⟩,
    ⟨.or, [20, 22]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [23, 24]⟩], 25⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem correctUpper : ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack 12 C ∧
    C.size ≤ 14 ∧ Represents mask66 C :=
  ⟨witness, by simp [Monotone2, witness], by decide +kernel, by decide, by decide +kernel⟩

section Axes

def AxisInput {n m : Nat} (i : Fin (n + m)) (x : Fin n × Fin m) : Bool :=
  (PEqualNP.Represents.oneEach x.1 x.2).getD i.val false

def axisBank (n m : Nat) : Set (Wire (Fin n × Fin m)) := Set.range AxisInput

def gridTable {n m : Nat} (mask : Nat) (x : Fin n × Fin m) : Bool :=
  mask.testBit (m * x.1.val + x.2.val)

def goal66 : Wire (Fin 6 × Fin 6) := gridTable 4055833707
def goal65 : Wire (Fin 6 × Fin 5) := gridTable 59499285
def goal55 : Wire (Fin 5 × Fin 5) := gridTable 1827605
def goal45 : Wire (Fin 4 × Fin 5) := gridTable 57109
def goal44 : Wire (Fin 4 × Fin 4) := gridTable 7113

def dropColumn0 (x : Fin 6 × Fin 5) : Fin 6 × Fin 6 := (x.1, (0 : Fin 6).succAbove x.2)
def dropRow4 (x : Fin 5 × Fin 5) : Fin 6 × Fin 5 := ((4 : Fin 6).succAbove x.1, x.2)
def dropRow2 (x : Fin 4 × Fin 5) : Fin 5 × Fin 5 := ((2 : Fin 5).succAbove x.1, x.2)
def dropColumn2 (x : Fin 4 × Fin 4) : Fin 4 × Fin 5 := (x.1, (2 : Fin 5).succAbove x.2)

private def column0Roots (i : Fin 12) : Fin 11 :=
  ([0, 1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10] : List (Fin 11)).getD i.val 0

private def row4Roots (i : Fin 11) : Fin 10 :=
  ([0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9] : List (Fin 10)).getD i.val 0

private def row2Roots (i : Fin 10) : Fin 9 :=
  ([0, 1, 0, 2, 3, 4, 5, 6, 7, 8] : List (Fin 9)).getD i.val 0

private def column2Roots (i : Fin 9) : Fin 8 :=
  ([0, 1, 2, 3, 4, 5, 0, 6, 7] : List (Fin 8)).getD i.val 0

private theorem axisNonconstant {X : Type} {f : Wire X} (x y : X)
    (hx : f x = true) (hy : f y = false) : ¬ ∃ b : Bool, f = fun _ => b := by
  rintro ⟨b, hb⟩
  have e : true = false := hx.symm.trans ((congrFun hb x).trans ((congrFun hb y).symm.trans hy))
  cases e

private theorem projectAxis {n m n' m' k : Nat}
    {before : Wire (Fin n × Fin m)} {after : Wire (Fin n' × Fin m')}
    (p : Prog (axisBank n m) before k)
    (ι : (Fin n' × Fin m') → (Fin n × Fin m))
    (pin : Fin (n + m)) (remap : Fin (n + m) → Fin (n' + m'))
    (posPoint negPoint : Fin n × Fin m)
    (pos : before posPoint = true) (neg : before negPoint = false)
    (otherRoots : ∀ i : Fin (n + m), i ≠ pin →
      AxisInput i posPoint = true → AxisInput i negPoint = true)
    (pinOff : ∀ x : Fin n' × Fin m', AxisInput pin (ι x) = false)
    (rootMatches : ∀ i : Fin (n + m), i ≠ pin → ∀ x : Fin n' × Fin m',
      AxisInput i (ι x) = AxisInput (remap i) x)
    (targetMatches : ∀ x : Fin n' × Fin m', before (ι x) = after x)
    (nonconstant : ¬ ∃ b : Bool, after = fun _ => b) :
    ∃ j < k, Prog (axisBank n' m') after j := by
  have ht : pull ι before = after := funext targetMatches
  have hp : pull ι (AxisInput pin) = fun _ => false := funext pinOff
  have hn : ¬ ∃ b : Bool, pull ι before = fun _ => b := by
    rw [ht]
    exact nonconstant
  have horder : ∀ w ∈ axisBank n m, w ≠ AxisInput pin →
      w posPoint = true → w negPoint = true := by
    rintro w ⟨i, rfl⟩ hne htrue
    have hi : i ≠ pin := by
      intro he
      exact hne (congrArg AxisInput he)
    exact otherRoots i hi htrue
  obtain ⟨j, hj, projected⟩ := projectRead ι (AxisInput pin) p hp hn pos neg horder
  have rooted : Prog (axisBank n' m') (pull ι before) j := by
    refine progRebase projected (axisBank n' m') ?_
    rintro w ⟨_, ⟨i, rfl⟩, rfl⟩
    by_cases hi : i = pin
    · subst i
      exact Or.inl ⟨false, hp⟩
    · exact Or.inr ⟨remap i, (funext (rootMatches i hi)).symm⟩
  exact ⟨j, hj, ht ▸ rooted⟩

set_option maxRecDepth 16000 in
theorem cutColumn0 {k : Nat} (p : Prog (axisBank 6 6) goal66 k) :
    ∃ j < k, Prog (axisBank 6 5) goal65 j := by
  refine projectAxis p dropColumn0 6 column0Roots (1, 0) (1, 1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact axisNonconstant (0, 0) (0, 1) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
theorem cutRow4 {k : Nat} (p : Prog (axisBank 6 5) goal65 k) :
    ∃ j < k, Prog (axisBank 5 5) goal55 j := by
  refine projectAxis p dropRow4 4 row4Roots (4, 3) (5, 3)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact axisNonconstant (0, 0) (0, 1) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
theorem cutRow2 {k : Nat} (p : Prog (axisBank 5 5) goal55 k) :
    ∃ j < k, Prog (axisBank 4 5) goal45 j := by
  refine projectAxis p dropRow2 2 row2Roots (2, 3) (4, 3)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact axisNonconstant (0, 0) (0, 1) (by decide +kernel) (by decide +kernel)

theorem reduceAxes {k : Nat} (p : Prog (axisBank 6 6) goal66 k) :
    ∃ j, j + 3 ≤ k ∧ Prog (axisBank 4 5) goal45 j := by
  obtain ⟨a, ha, pa⟩ := cutColumn0 p
  obtain ⟨b, hb, pb⟩ := cutRow4 pa
  obtain ⟨c, hc, pc⟩ := cutRow2 pb
  exact ⟨c, by omega, pc⟩

set_option maxRecDepth 16000 in
theorem cutColumn2 {k : Nat} (p : Prog (axisBank 4 5) goal45 k) :
    ∃ j < k, Prog (axisBank 4 4) goal44 j := by
  refine projectAxis p dropColumn2 6 column2Roots (0, 2) (0, 1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact axisNonconstant (0, 0) (0, 1) (by decide +kernel) (by decide +kernel)

theorem reduceFour {k : Nat} (p : Prog (axisBank 6 6) goal66 k) :
    ∃ j, j + 4 ≤ k ∧ Prog (axisBank 4 4) goal44 j := by
  obtain ⟨a, ha, pa⟩ := reduceAxes p
  obtain ⟨b, hb, pb⟩ := cutColumn2 pa
  exact ⟨b, by omega, pb⟩

end Axes

theorem compileMono (C : Circuit) (basis : Monotone2 C) (correct : Represents mask66 C) :
    ∃ k ≤ C.size, Prog (axisBank 6 6) goal66 k := by
  obtain ⟨k, hk, prog⟩ := gatesProg C.gates basis C.output
    (List.ofFn (AxisInput (n := 6) (m := 6))) (axisBank 6 6) (by
      intro f member
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
      exact .inr ⟨i,rfl⟩)
  have inputs (x : Fin 6 × Fin 6) :
      (List.ofFn (AxisInput (n := 6) (m := 6))).map (fun f => f x) = oneEach x.1 x.2 := by
    have finite : ∀ y : Fin 6 × Fin 6,
        (List.ofFn (AxisInput (n := 6) (m := 6))).map (fun f => f y) = oneEach y.1 y.2 := by
      decide +kernel
    exact finite x
  have normalized : rd (C.gates.foldl (fun w g => w ++ [gateValue w g])
      (List.ofFn (AxisInput (n := 6) (m := 6)))) C.output = goal66 := by
    funext x
    rw [rd, gateWires, inputs]
    exact correct x.1 x.2
  exact ⟨k,hk,normalized ▸ prog⟩

theorem coreRep : Rep queries goal44 goal := by unfold Rep; decide +kernel

theorem coreInitial :
    ∀ u ∈ axisBank 4 4, ∃ w, Rep queries u w ∧ known coreWords.toFinset w := by
  rintro u ⟨i,rfl⟩
  have represented : ∀ (i : Fin 8) (j : Fin 62),
      AxisInput (n := 4) (m := 4) i (queries j) = (coreWords.getD i.val 0)[j.val] := by
    decide +kernel
  have names : ∀ i : Fin 8, coreWords.getD i.val 0 ∈ coreWords.toFinset := by decide +kernel
  exact ⟨coreWords.getD i.val 0, represented i, .inr (.inr (names i))⟩

set_option maxHeartbeats 0 in
theorem exactModel (exclude : nrunRoots 9 (coreWords.map BitVec.toNat) = false) :
    (∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack 12 C ∧
      C.size ≤ 14 ∧ Represents mask66 C) ∧
    (∀ C : Circuit, Monotone2 C → NestedCover.ReadsBack 12 C →
      Represents mask66 C → 14 ≤ C.size) := by
  refine ⟨correctUpper, ?_⟩
  intro C basis _ correct
  by_contra! small
  obtain ⟨k, hk, prog⟩ := compileMono C basis correct
  obtain ⟨j, hj, reduced⟩ := reduceFour prog
  have bound : j ≤ 9 := by omega
  have no : runRoots 9 coreWords = false := (nrunRoots_eq 9 coreWords).symm.trans exclude
  exact rejectProg (atRow := queries) (s := axisBank 4 4) (f := goal44)
    (roots := coreWords) (b := 9) reduced bound coreInitial coreRep (by decide +kernel) no

inductive LayerTable where
  | empty
  | bucket (tokens : List Nat)
  | split (pivot : Nat) (left right : LayerTable)

namespace LayerTable

def tokens : LayerTable → List Nat
  | .empty => []
  | .bucket items => items
  | .split _ left right => left.tokens ++ right.tokens

def check (test : Nat → Bool) : LayerTable → Bool
  | .empty => true
  | .bucket items => items.all test
  | .split _ left right => left.check test && right.check test

theorem check_sound {table : LayerTable} {test : Nat → Bool} (passes : table.check test = true)
    {token : Nat} (present : token ∈ table.tokens) : test token = true := by
  induction table with
  | empty => simp [tokens] at present
  | bucket entries => exact List.all_eq_true.mp passes token present
  | split pivot left right ihL ihR =>
    have halves : left.check test = true ∧ right.check test = true := Bool.and_eq_true_iff.mp passes
    rcases List.mem_append.mp present with mem | mem
    · exact ihL halves.1 mem
    · exact ihR halves.2 mem

theorem check_split {pivot : Nat} {left right : LayerTable} {test : Nat → Bool}
    (leftOk : left.check test = true) (rightOk : right.check test = true) :
    (.split pivot left right : LayerTable).check test = true := by
  simp [check, leftOk, rightOk]

def probe (decode : Nat → List Nat) (key : List Nat) (number : Nat) : LayerTable → Bool
  | .empty => false
  | .bucket items => items.any (fun token => (token == number) && (decode token == key))
  | .split pivot left right =>
      if Nat.ble number pivot then left.probe decode key number else right.probe decode key number

theorem probe_sound {decode : Nat → List Nat} {key : List Nat} {number : Nat} {table : LayerTable}
    (present : table.probe decode key number = true) :
    ∃ token ∈ table.tokens, decode token = key := by
  induction table with
  | empty => simp [probe] at present
  | bucket items =>
    obtain ⟨token, mem, both⟩ := List.any_eq_true.mp present
    exact ⟨token, mem, beq_iff_eq.mp (Bool.and_eq_true_iff.mp both).2⟩
  | split pivot left right ihL ihR =>
    cases turn : Nat.ble number pivot with
    | false =>
      obtain ⟨token, mem, eq⟩ := ihR (by simpa [probe, turn] using present)
      exact ⟨token, List.mem_append_right _ mem, eq⟩
    | true =>
      obtain ⟨token, mem, eq⟩ := ihL (by simpa [probe, turn] using present)
      exact ⟨token, List.mem_append_left _ mem, eq⟩

end LayerTable

def packLayerState (compress : Nat → Nat) (ws : List Nat) : Nat :=
  ws.foldl (fun packed w => (packed <<< 16) ||| compress w) 0

private def unpackLayerAux (expand : Nat → Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | fuel + 1, packed, acc =>
      if packed == 0 then acc
      else unpackLayerAux expand fuel (packed >>> 16) (expand (packed % 65536) :: acc)

def unpackLayerState (expand : Nat → Nat) (fuel packed : Nat) : List Nat :=
  unpackLayerAux expand fuel packed []

def checkLayerNode (encode : List Nat → Nat) (decode : Nat → List Nat)
    (tables : Nat → LayerTable) : Nat → Nat → Bool
  | 0, token => !replayDone (decode token)
  | k + 1, token =>
    let key := decode token
    !replayDone key &&
      (kids k key).all fun child => (tables k).probe decode child (encode child)

theorem excludeWithLayers (inLayer : Nat → List Nat → Prop)
    (noOutput : ∀ k ws, inLayer k ws → replayDone ws = false)
    (closed : ∀ k ws, inLayer (k + 1) ws → ∀ child ∈ kids k ws, inLayer k child)
    {k : Nat} {roots : List Nat}
    (initial : ∀ state ∈ replayRoots k roots, inLayer state.1 state.2) :
    nrunRoots k roots = false := by
  have blocked (k : Nat) (ws : List Nat) (present : inLayer k ws) : nrun k ws = false := by
    induction k generalizing ws with
    | zero => exact noOutput 0 ws present
    | succ k ih =>
      have every : (kids k ws).any (nrun k) = false := by
        apply List.any_eq_false.mpr
        intro child mem
        exact Bool.eq_false_iff.mp (ih child (closed k ws present child mem))
      change (replayDone ws || _) = false
      rw [noOutput (k + 1) ws present, Bool.false_or, ← kids_exact]
      exact every
  rw [← replayRoots_exact]
  apply List.any_eq_false.mpr
  intro state mem
  exact Bool.eq_false_iff.mp (blocked state.1 state.2 (initial state mem))

theorem layerCertificate {encode : List Nat → Nat} {decode : Nat → List Nat}
    {tables : Nat → LayerTable}
    (closed : ∀ k, (tables k).check (checkLayerNode encode decode tables k) = true)
    {k : Nat} {roots : List Nat}
    (initial : (replayRoots k roots).all
      (fun state => (tables state.1).probe decode state.2 (encode state.2)) = true) :
    nrunRoots k roots = false := by
  refine excludeWithLayers (fun level key => ∃ token ∈ (tables level).tokens, decode token = key)
    ?_ ?_ ?_
  · rintro level key ⟨token, mem, rfl⟩
    have reject : !replayDone (decode token) = true := by
      have yes := LayerTable.check_sound (closed level) mem
      cases level with
      | zero => exact yes
      | succ d =>
        change (!replayDone (decode token) && _) = true at yes
        exact (Bool.and_eq_true_iff.mp yes).1
    cases e : replayDone (decode token) <;> simp [e] at reject ⊢
  · rintro level key ⟨token, mem, rfl⟩ child childMem
    have yes := LayerTable.check_sound (closed (level + 1)) mem
    change (!replayDone (decode token) && (kids level (decode token)).all
        (fun next => (tables level).probe decode next (encode next))) = true at yes
    exact LayerTable.probe_sound (List.all_eq_true.mp (Bool.and_eq_true_iff.mp yes).2 child childMem)
  · intro state mem
    exact LayerTable.probe_sound (List.all_eq_true.mp initial state mem)

private theorem negateAnyChecks {α : Type} (items : List α) (ok : α → Bool) :
    (!(items.any (fun x => !(ok x)))) = items.all ok := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    simp only [List.any_cons, List.all_cons]
    cases bit : ok item <;> simp [bit, ih]

def checkLayerNodeFast (encode : List Nat → Nat) (decode : Nat → List Nat)
    (tables : Nat → LayerTable) : Nat → Nat → Bool
  | 0, token => !replayDone (decode token)
  | k + 1, token =>
    let key := decode token
    !replayDone key &&
      !((pairs key).any (fun (a, b, rest) =>
        ntryBinary k (fun child => !((tables k).probe decode child (encode child))) a b rest))

theorem checkLayerNodeFast_eq (encode : List Nat → Nat) (decode : Nat → List Nat)
    (tables : Nat → LayerTable) (level token : Nat) :
    checkLayerNodeFast encode decode tables level token = checkLayerNode encode decode tables level token := by
  cases level with
  | zero => rfl
  | succ k =>
    let key := decode token
    let ok (child : List Nat) := (tables k).probe decode child (encode child)
    change (!replayDone key && !((pairs key).any
        (fun (a, b, rest) => ntryBinary k (fun child => !(ok child)) a b rest))) =
      (!replayDone key && (kids k key).all ok)
    rw [← kids_exact k (fun child => !(ok child)) key, negateAnyChecks]

theorem layerCertificateFast {encode : List Nat → Nat} {decode : Nat → List Nat}
    {tables : Nat → LayerTable}
    (closed : ∀ k, (tables k).check (checkLayerNodeFast encode decode tables k) = true)
    {k : Nat} {roots : List Nat}
    (initial : (replayRoots k roots).all
      (fun state => (tables state.1).probe decode state.2 (encode state.2)) = true) :
    nrunRoots k roots = false := by
  refine layerCertificate (encode := encode) (decode := decode) (tables := tables) ?_ initial
  intro level
  have same := funext (checkLayerNodeFast_eq encode decode tables level)
  simpa only [same] using closed level

def encodeCellWord (w : Nat) : Nat := ((w &&& 274877906944) >>> 35) ||| ((w &&& 1099511627776) >>> 33) ||| ((w &&& 2147483648) >>> 31) ||| ((w &&& 2199023255552) >>> 30) ||| ((w &&& 68719476736) >>> 27) ||| ((w &&& 4294967296) >>> 26) ||| ((w &&& 8589934592) >>> 25) ||| ((w &&& 17179869184) >>> 22) ||| ((w &&& 272) >>> 3) ||| ((w &&& 2) <<< 1) ||| ((w &&& 14336) <<< 2) ||| ((w &&& 1) <<< 4) ||| ((w &&& 32) <<< 5)
def decodeCellWord (w : Nat) : Nat := ((w &&& 1024) >>> 5) ||| ((w &&& 16) >>> 4) ||| ((w &&& 57360) >>> 2) ||| ((w &&& 20) >>> 1) ||| (w &&& 1024) ||| ((w &&& 16) <<< 2) ||| ((w &&& 32802) <<< 3) ||| ((w &&& 16) <<< 5) ||| ((w &&& 1026) <<< 6) ||| ((w &&& 32768) <<< 7) ||| ((w &&& 1024) <<< 9) ||| ((w &&& 57344) <<< 10) ||| ((w &&& 36) <<< 12) ||| ((w &&& 4) <<< 13) ||| ((w &&& 57344) <<< 15) ||| ((w &&& 32) <<< 16) ||| ((w &&& 1024) <<< 17) ||| ((w &&& 2) <<< 19) ||| ((w &&& 32) <<< 21) ||| ((w &&& 4096) <<< 22) ||| ((w &&& 256) <<< 25) ||| ((w &&& 64) <<< 26) ||| ((w &&& 512) <<< 27) ||| ((w &&& 2048) <<< 30) ||| ((w &&& 65) <<< 31) ||| ((w &&& 704) <<< 33) ||| ((w &&& 9) <<< 35) ||| ((w &&& 64) <<< 37) ||| ((w &&& 200) <<< 41) ||| ((w &&& 7040) <<< 42) ||| ((w &&& 4616) <<< 43) ||| ((w &&& 4096) <<< 44) ||| ((w &&& 1) <<< 45) ||| ((w &&& 1) <<< 57) ||| ((w &&& 1) <<< 58) ||| ((w &&& 1) <<< 59) ||| ((w &&& 1) <<< 60) ||| ((w &&& 1) <<< 61)
def encodeLayerStock := packLayerState encodeCellWord
def decodeLayerStock := unpackLayerState decodeCellWord 10

private abbrev BucketReader := Nat × Nat × List Nat

private def appendSlot (slot : Nat) (state : BucketReader) : BucketReader :=
  match state with
  | (delta, prev, reversed) =>
    if slot == 0 then
      if delta == 0 then state else (0, prev + delta, (prev + delta) :: reversed)
    else (delta * 65535 + (slot - 1), prev, reversed)

private def appendLimb (state : BucketReader) (limb : Nat) : BucketReader :=
  appendSlot (limb >>> 48) (appendSlot ((limb >>> 32) &&& 65535)
    (appendSlot ((limb >>> 16) &&& 65535) (appendSlot (limb &&& 65535) state)))

private def bucketFromLimbs (limbs : List Nat) : LayerTable :=
  .bucket ((limbs.foldl appendLimb (0, 0, [])).2.2.reverse)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d0_0 : LayerTable := .empty

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def layer0 : LayerTable := d0_0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d1_0 : LayerTable := .empty

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def layer1 : LayerTable := d1_0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d2_0 : LayerTable := .split (240278980989425)
  (.split (167711213556721)
    (bucketFromLimbs [241657710644993, 246294144776585, 16140935553083260929, 4306567168, 246294395290112, 6439881389620871169, 1])
    (bucketFromLimbs [206473047152842, 70374175867329, 211109457887296, 106659099779265, 210009694601280, 4629981891930427137, 4431857322586816577, 7873]))
  (.split (275463353078257)
    (bucketFromLimbs [30558497470602, 4611967493404167169, 141733937121, 13852791253692844033, 270499381059303424, 4612037866443243521, 0])
    (bucketFromLimbs [103123312179851, 208910434631744, 54324671583174721, 18014398522130817, 1081145388750123327, 4630052539830632705, 198717485329940480, 0]))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def layer2 : LayerTable := d2_0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d3_0 : LayerTable := .split (162402850915160561)
  (.split (67827258740380657)
    (.split (67704113438069505)
      (.split (54059689044842905)
        (bucketFromLimbs [100924221814923, 4362142209, 13835265313202962496, 285877351809024, 5588428333927890944, 49088])
        (bucketFromLimbs [15819283399849345217, 4603136159529959424, 285877351809024, 14859439271851327488, 5934118427529576597, 17289385206461030364, 0]))
      (.split (67760188531085585)
        (bucketFromLimbs [18147581199979774193, 263815115440128, 17665670319617, 4362142209, 36289286054145])
        (bucketFromLimbs [4312767512499126513, 16141178137634406400, 70374112952320, 141733920801, 161])))
    (.split (144265306073800527)
      (.split (67829457763635697)
        (bucketFromLimbs [7195137245217226993, 13258808679798407168, 285602469707776, 70374112952320, 225])
        (bucketFromLimbs [6762796079069724913, 13691154244025974784, 70648995053568, 828953919681, 3307074487296, 6625044437194899728, 0]))
      (.split (144388452405679089)
        (bucketFromLimbs [18143077669091803649, 384137848487936, 13835269432101830656, 6918021339873869824, 70374112952320, 513])
        (bucketFromLimbs [2002420285743759873, 4756157177717129216, 18161889245500014592, 23925497574522372, 9288674233352277, 210972016836704, 1078018113]))))
  (.split (792906798562480625)
    (.split (211942720616206609)
      (.split (211836893699969297)
        (bucketFromLimbs [1975400607863538370, 70648995053568, 11542974680601067568, 263815115440128, 17665737428993])
        (bucketFromLimbs [2006926698617766642, 70374112952320, 1241245548769, 13852791253692842209, 48416]))
      (.split (234460444953088497)
        (bucketFromLimbs [6762802671945253618, 18172022499281207296, 54043474701385456, 1081145388750123391, 4630052539830632705, 0])
        (bucketFromLimbs [6690743978412475378, 1310848968305999872, 216180482990147313, 18144722454491233280, 504684633310494672, 4503603855229696, 274813250697519])))
    (.split (1081033820621181425)
      (.split (1080901496128796873)
        (bucketFromLimbs [1570088186700106562, 5634023771221262336, 1125355313579476483, 1342373336667193277, 105557411233890])
        (bucketFromLimbs [2291744604871986945, 6069163447839424512, 18014402263234766, 144396666206731327, 5026300587562500097, 17409]))
      (.split (1081137173606896113)
        (bucketFromLimbs [13531455002392530689, 7278245537332133888, 13547034657903607808, 13773121943431217152, 9213947371181178880, 4328587264])
        (bucketFromLimbs [2074507288072949506, 34639441887232, 576742227875799393, 274877940498432, 151062785]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d3_1 : LayerTable := .split (2518348405983351569)
  (.split (2459544839474092233)
    (.split (1081140473249075697)
      (.split (1081139372596597233)
        (bucketFromLimbs [2002446670382239490, 4328587264, 54324671042101281, 16203671908447682561, 57344])
        (bucketFromLimbs [6902441954949992194, 144396663086186496, 648809721217679361, 12754389028858494976, 4972332158837391360, 0]))
      (.split (1135180369670115793)
        (bucketFromLimbs [2074510861540265730, 18032410154921623552, 283678294998784, 283678328553472, 2279383811655467008, 8321])
        (bucketFromLimbs [4344358746261819330, 18410996472498618368, 7161064810480730112, 1646910234762952705, 6917810504230694611, 175921880367104])))
    (.split (2459801609753399793)
      (.split (2459563255992941049)
        (bucketFromLimbs [4317991513836954147, 250689772060672, 4571861121, 206711344267328, 24577])
        (bucketFromLimbs [2013132675982565923, 105557435023360, 175922113548417, 211090721482949, 105561123418113, 4294574088]))
      (.split (2504274657147818257)
        (bucketFromLimbs [8928006669350347300, 21475164160, 144396663086317571, 44473046320350209, 208352044515289, 1078018113])
        (bucketFromLimbs [8924631649729913586, 8018473044190298112, 11529215071838273543, 12197436642390245376, 844429224743095, 515]))))
  (.split (5332535223136489969)
    (.split (4919329956247311345)
      (.split (4756074470833066481)
        (bucketFromLimbs [9087324212038869748, 18428734073280200704, 13835269432101830656, 70648995053568, 2139025841012285199, 0])
        (bucketFromLimbs [18432654722689614918, 283678328553472, 309096146337792, 285877351809024, 2378254650844446720, 4540044045103202304, 0]))
      (.split (4919332156348502513)
        (bucketFromLimbs [7480141361289118790, 61852902031360, 210834638701056, 4485937351754777089, 0])
        (bucketFromLimbs [6975744800143721542, 18374960253839081472, 4462804992, 144674843772518912, 285877351809024, 5149031872268664832, 16893])))
    (.split (5711956457546519033)
      (.split (5711857937296593905)
        (bucketFromLimbs [6181985314581269314, 5691445542648020992, 2467728645951636999, 105557411233823, 140599425529434])
        (bucketFromLimbs [18144194682573836102, 283678328553472, 2378254650844446720, 18296427541233664, 2216120116419035136, 11539268658666340352, 0]))
      (.split (5711963490450608625)
        (bucketFromLimbs [6606462825342193478, 576742227282296832, 272678917242880, 18320643559021085185, 0])
        (bucketFromLimbs [6687530917169745734, 279177134080, 360569445279663809, 1225281468637382401, 4297129984]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d3_2 : LayerTable := .split (9838200587046485839)
  (.split (9838129947188597745)
    (.split (5711965964314022385)
      (.split (5711965689436115441)
        (bucketFromLimbs [11226947140110077766, 4677257199616, 378583843738813889, 13024130846402021185, 45248])
        (bucketFromLimbs [6759589610752855878, 4328587264, 3837348357714545921, 792927108316804417, 12754389028858494976, 0]))
      (.split (9838129878937973759)
        (bucketFromLimbs [6687534215754960710, 18296427541233664, 16734443903423610880, 70390219046591, 211080365149937])
        (bucketFromLimbs [13531566361781438602, 4322426880, 2522370242093523201, 12326563011468656640, 269384113061888])))
    (.split (9838169462414447089)
      (.split (9838133452330701297)
        (bucketFromLimbs [18143042377799731338, 13835269432101830656, 4612041989641273344, 9288953406488576, 13826261957967085568, 0])
        (bucketFromLimbs [18431293644924029066, 13547034657903607808, 4328587264, 35330765947632, 6845771402709057541, 220]))
      (.split (9838200539736642545)
        (bucketFromLimbs [15837189748450691210, 1104058318848, 1229482699350163521, 18295873532593859, 15835203868283961344, 0])
        (bucketFromLimbs [18144239927412426890, 18295874039906304, 3377700236492800, 18295876422992407, 0]))))
  (.split (9838379615164240881)
    (.split (9838377270112097265)
      (.split (9838206037278004209)
        (bucketFromLimbs [15841737466452936842, 4677290754048, 100817384309425, 141738180641, 215387308753444])
        (bucketFromLimbs [18144255449692670090, 4328587264, 175909558194366, 4611967493404167169, 141733937121]))
      (.split (9838379469135352817)
        (bucketFromLimbs [16414152710151899275, 13258808679798407168, 285602469707776, 70374112952320, 513])
        (bucketFromLimbs [15838822290195384459, 8163019139645440, 13835832064223608832, 281449207431168, 844426004217861, 515])))
    (.split (9838386650320671729)
      (.split (9838380842446950897)
        (bucketFromLimbs [11225940243639077003, 70648995053568, 828953919681, 210009694601280, 16846593])
        (bucketFromLimbs [15927771097275992203, 14034555399253000192, 4629981892047863808, 14104994756970952769, 4956495360273990080, 17029]))
      (.split (9838394053514697713)
        (bucketFromLimbs [16414174700552226955, 38563244344410112, 14124630140600451072, 4572624394713890816, 3303014465536, 203429805228100])
        (bucketFromLimbs [11803550020171630731, 7700960313344, 18014399587500097, 194324217721211, 4362142209, 2305913919698239936, 0]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d3_3 : LayerTable := .split (12288340156427997681)
  (.split (9982497147214304241)
    (.split (9982315778815234545)
      (.split (9982246441383301617)
        (bucketFromLimbs [18431282649639979658, 12326560812445401088, 269384146616320, 101092203495665, 211109457887296])
        (bucketFromLimbs [18431300242094459530, 13547034657903607808, 4613216578073591808, 17225144843744575488, 16005230125725581312, 61632]))
      (.split (9982492458187952625)
        (bucketFromLimbs [16147993511208979082, 2284772694311632896, 18158521394323849216, 11528424198988759040, 70374112952320])
        (bucketFromLimbs [15981813743094762123, 13691154244025974784, 4756157177717129216, 9851920539910144, 13970944511256428544, 33619968])))
    (.split (10000506856697434609)
      (.split (9982506527422878193)
        (bucketFromLimbs [16145078609867082379, 13961374069988261888, 4793313008522952704, 144401065427664896, 13980514952524595200, 0])
        (bucketFromLimbs [12274187245160401547, 4644689685299658752, 13836395366368673792, 70648995053568, 12735231932577284160, 70648995053568]))
      (.split (10342780428193045489)
        (bucketFromLimbs [15909759447642049419, 14124634538680516608, 16805178139771666432, 72355565984086780, 70648995053568, 198440137942696897, 0])
        (bucketFromLimbs [16135508168817020811, 13826824925134061568, 4462804992, 83182008206951, 1177475442976168705, 14124634538680516608, 0]))))
  (.split (17908601503753507313)
    (.split (14901560729337270769)
      (.split (12297922984379617777)
        (bucketFromLimbs [777799950009346699, 13836395366368673792, 70648995053568, 28992949109588003, 13836395366368673792, 0])
        (bucketFromLimbs [844793184919857837, 4612618194369052672, 307654498891862035, 950824966704595491, 144396666448565079, 144396663052633089, 2203418953217]))
      (.split (17438213220531638769)
        (bucketFromLimbs [16967438922203713488, 70648995053568, 2311292572678168629, 285877351809024, 144401065427664896, 288514054446645249, 513])
        (bucketFromLimbs [1139372166267860040, 285877351809024, 432633640602632192, 887493092649730561, 1081145386787885592, 1378101486227103233, 3507676721])))
    (.split (17908651119831375861)
      (.split (17908651119260799761)
        (bucketFromLimbs [8930494300128475276, 16422943432728707072, 70648995053568, 225137215474432, 65761])
        (bucketFromLimbs [7907083085503461516, 1241264488448, 63331870498300131, 45317472313999360, 0]))
      (.split (18052754213738320369)
        (bucketFromLimbs [6076250899320797324, 14124630140600451072, 5531556417128890368, 2162025793083949955, 3044491901391605505, 4630052539830695168, 0])
        (bucketFromLimbs [7844038325818030732, 12500968897429569536, 4764528180619051008, 13855043070686413087, 4630052539830681604, 13518962902012461056, 48286]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def layer3 : LayerTable := .split (5711963490985382353) (.split (1081137174898742257) (d3_0) (d3_1)) (.split (9982245067014738417) (d3_2) (d3_3))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d4_0 : LayerTable := .split (162402849837224209 ||| (240 <<< 64))
  (.split (9982492457110016497 ||| (64 <<< 64))
    (.split (9982497147214303729)
      (.split (4919332155270566385)
        (bucketFromLimbs [6618676492913803505, 285877351809024, 18387917109264973824, 202944493295566832, 869476203060331217, 4334044652593, 4362142209, 1520133307446597, 285877351809024, 0])
        (bucketFromLimbs [6615470024596934470, 4328587264, 4328587777, 9222780489419798853, 285877351809024, 14124630140600451072, 4447588018299142144, 14431508221036346365, 50180]))
      (.split (1081137173569147889 ||| (64 <<< 64))
        (bucketFromLimbs [1658087569898012681, 175922758092356592, 3194178040006443408, 105627241359320, 12190712820933525560, 288514054446661610, 85569565446111233, 67835473681252143, 73061696209, 18442263770591988753, 0])
        (bucketFromLimbs [2387795160198152257, 2288145411786939338, 4303421440, 246569263628800, 2288144866317697152, 5110005112735662080, 288514054446669889, 288514054446645249, 66049])))
    (.split (9838129878951604783 ||| (192 <<< 64))
      (.split (1081137174141669841 ||| (192 <<< 64))
        (bucketFromLimbs [658373320684732609, 4500799171254557546, 2459809824697772302, 7378866514470052389, 6917810506912689900, 144396664124317153, 2315167009551155201, 12648448])
        (bucketFromLimbs [4900807050839326913, 18428448475101281354, 16239700705466711936, 18296702414938016, 1324621240951971937, 175107191623068, 4563472385, 11548175683334319396, 14383584899598909440, 24508]))
      (.split (144388451331936529 ||| (240 <<< 64))
        (bucketFromLimbs [18215298093879525569, 10296021504642571145, 288514054446694369, 288514054446645249, 13510798882177537, 6949223786047371318, 263815115440128, 17665737428993, 35190814629889])
        (bucketFromLimbs [5342118170113212657, 966367665114, 13852791253692842273, 4882185399486692864, 18305725127557399041, 8162778586348555, 124559622229, 13826262095410233377, 0]))))
  (.split (1081139647470309649 ||| (240 <<< 64))
    (.split (1081137174714192689 ||| (240 <<< 64))
      (.split (1081031621597926161 ||| (240 <<< 64))
        (bucketFromLimbs [5396162190279573745, 148901022889171994, 4785074615681553, 73017655345, 504707727633745665, 18158516996210229248, 17654106136967643136, 6324465649758304768, 6069163451159384688, 3755850126])
        (bucketFromLimbs [9548136341443772657, 2711450379094121465, 4756118969658647521, 3891177152552378625, 283678294997760, 35601522950144, 9288674829214177, 0]))
      (.split (1081137449019576657 ||| (240 <<< 64))
        (bucketFromLimbs [7359773684346781937, 7838315339962, 648799825512366592, 12771927343123925249, 283678294978816, 35326645043200, 65])
        (bucketFromLimbs [4954851758208844017, 16239700705466661946, 4900272640641523616, 81346268284125184, 4328587264, 18014398660544769, 2969612607])))
    (.split (2459801610827403537 ||| (240 <<< 64))
      (.split (1099151847529058577 ||| (240 <<< 64))
        (bucketFromLimbs [7792122547109232881, 11366804259384352986, 6917810504683493535, 144396664124317153, 2315167009551155201, 18295873490452480, 18296152659066881, 1])
        (bucketFromLimbs [2784119486599528689, 18306006602534099930, 35184372628135469, 536895357301, 4567041316067807809, 8045495054273478656, 11529215071838273575, 12197436642390245376, 4294611127]))
      (.split (5710837591078539537 ||| (240 <<< 64))
        (bucketFromLimbs [12288463637120811249, 288514054446677500, 2666426752326172673, 1359805612522805249, 30645725903003, 14268754417003791429, 285877351809024, 5149031872268664832, 1134912882828395005, 3626033823])
        (bucketFromLimbs [2657391499737891057, 2458439971720141825, 105557411299326, 140599440209498, 1081708335499117057, 17293841389649408033, 72341272349704192, 16060082420090667008, 0]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d4_1 : LayerTable := .split (9838200539735733055 ||| (240 <<< 64))
  (.split (5711963491119599889 ||| (240 <<< 64))
    (.split (5711963490450608401 ||| (240 <<< 64))
      (.split (5711963490412860209 ||| (240 <<< 64))
        (bucketFromLimbs [9570056816218734833, 16419846064951016446, 6638619215853052128, 16275729777363533601, 13235823784352604128, 281505041522723, 9213947345411375104, 2162688])
        (bucketFromLimbs [16334533825273397489, 691489758238, 17870285520429385505, 81346268284125184, 279413394505728, 2162721]))
      (.split (5711963490985382169 ||| (240 <<< 64))
        (bucketFromLimbs [16550706607387181297, 504692334118591710, 7700960313344, 1224416149247164931, 8162898878722016, 21475164160, 9])
        (bucketFromLimbs [347036627379814641, 279172906046, 6601364734337, 18295877651136576, 36310826046455873, 7700993867776])))
    (.split (5711965690765709585 ||| (240 <<< 64))
      (.split (5711964590497009937 ||| (240 <<< 64))
        (bucketFromLimbs [2643872437338767601, 306528727834074078, 4127560105984, 1360368562564302145, 576751027668127969, 13276814557092773888, 54326324080214016, 0])
        (bucketFromLimbs [16622766400448364785, 966367665118, 283678294933793, 14298164297728, 2459246871841936161, 792927108316799521, 0]))
      (.split (9838129947188597521 ||| (240 <<< 64))
        (bucketFromLimbs [16658795472345235697, 108368694962314270, 18237326725396562113, 34058472704777273, 519714701673, 11494253173448718532, 16418223177449209856, 12326562049395982336, 269384127741952])
        (bucketFromLimbs [14766087648922173681, 4593390973869939705, 288514054446653409, 1081159683491758081, 16023526274085422081, 17636099366303357984, 6908821797492244486, 469237821471719644, 17489459725299876644, 64513]))))
  (.split (9838379469135352305 ||| (240 <<< 64))
    (.split (9838203547274907921 ||| (240 <<< 64))
      (.split (9838200539754132015 ||| (240 <<< 64))
        (bucketFromLimbs [5472698733085458673, 282587373304797, 63331870298931200, 2225059690899898368, 2533275329429504, 32777])
        (bucketFromLimbs [6779024099999613169, 10995837561682791406, 3999723075045687296, 1072984840309309440, 15924165332432912384, 306530926857351360, 6607168098102476800, 0]))
      (.split (9838377270112097041 ||| (240 <<< 64))
        (bucketFromLimbs [6121222576984948977, 504415257188433885, 283678294998016, 52918543908864, 9838394864994095390, 17821885678133051392, 70374112952320])
        (bucketFromLimbs [14748320378536001777, 141733977082, 7838315315361, 202313364865088, 4357947841, 63331870833721345, 0])))
    (.split (9838381960216384273 ||| (240 <<< 64))
      (.split (9838380568646979857 ||| (240 <<< 64))
        (bucketFromLimbs [15036552953710969073, 2251821288578522, 16044198226624004, 844437815033885, 144959625890889729, 13681583802757808128, 70648995053568, 828953919681])
        (bucketFromLimbs [9868674872384356593, 294673411252190, 54324670507319296, 1450440555109613568, 294673411217441, 35326645043200]))
      (.split (9838394053514697489 ||| (240 <<< 64))
        (bucketFromLimbs [11021598576014459121, 4956495360273981918, 211670801689100933, 76843257052594040, 14143275645861363849, 4154854557882565636, 216466356013383541, 13331975715428761600, 0])
        (bucketFromLimbs [11958357194112172273, 504690135095354334, 70648995053568, 17355714035956908096, 335484458958848, 13826489435824455680, 285877351809024, 1867028489811591168, 2142025672279729189, 1071409814]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d4_2 : LayerTable := .split (14973618470482022673 ||| (240 <<< 64))
  (.split (10000506855619498257 ||| (240 <<< 64))
    (.split (9982492731987923217 ||| (240 <<< 64))
      (.split (9982315778815234321 ||| (240 <<< 64))
        (bucketFromLimbs [15171136527058731249, 17654360394719865577, 6625178648291901440, 288532746396041216, 18159688286023778304, 17225143881671901184, 16068280520508768256, 61632])
        (bucketFromLimbs [3912208110844510449, 2641648106743062569, 504415257188376501, 3511278005206973440, 4612037866443284477, 81346268284125184, 13691154244025974784, 0]))
      (.split (9982499346237559057 ||| (240 <<< 64))
        (bucketFromLimbs [15468905115041857777, 19421923716947418, 14124135201416151075, 966367691234, 2171051821475299617, 35326645043200, 213033661956608])
        (bucketFromLimbs [16410164618347610353, 288514054446703714, 14143275645861364225, 288514054446694916, 4659255517124755969, 13855043070686412917, 4630052539830681604, 11671062469941395456, 45244])))
    (.split (12288352251055902993 ||| (240 <<< 64))
      (.split (10342785117320057105 ||| (240 <<< 64))
        (bucketFromLimbs [15234716560033251569, 162411890490792986, 307370674580685377, 1081145388817496391, 557606331205288193, 153966813317511353, 153685337286313029, 720857418575298563, 1])
        (bucketFromLimbs [13624700051472974065, 290275364749310, 3136530559571263488, 13191746549484355584, 14320903660589039738, 307370678055437466, 773774714266241095, 19140299674441145, 3221536839]))
      (.split (12297922985457553681 ||| (240 <<< 64))
        (bucketFromLimbs [5851869733720948977, 1161928849890478879, 1153202982224274652, 3478186287213645825, 1153202983811689544, 11548918294438285313, 19140300144218058, 4629981895135117383, 16449])
        (bucketFromLimbs [10569479112312488177, 307654498891865051, 2569306078495900195, 1153202981907866470, 15675341453016502273, 144396664124317682, 144396663052633089, 2203418953217, 81912813163053313, 70648995053568]))))
  (.split (9838200539753607727 ||| (248 <<< 64))
    (.split (17908668664474702097 ||| (240 <<< 64))
      (.split (17908563983993869073 ||| (240 <<< 64))
        (bucketFromLimbs [1452356118788702449, 288514054446664667, 288514054446645249, 144396663052632577, 163536961502512129, 213325699548364, 4362142209, 144403264518029825, 5915491652621041664, 18955])
        (bucketFromLimbs [6542321019607777521, 2753690729615223529, 291082651048087831, 4630052539830690794, 14754592553332375552, 50728431452160, 1073563110410829893, 45229]))
      (.split (18062530216434012433 ||| (240 <<< 64))
        (bucketFromLimbs [3584840882140741873, 14143275645861385315, 666816418850849796, 1081145386678308036, 3837348357748104705, 4629981896024009280, 3800117240217485377, 81909368546687550, 1092567583])
        (bucketFromLimbs [175065839075983601, 4630052539830639497, 13518962902012461056, 5943907091788905630, 109513186145648, 1516533813087567878, 3046734780558213121, 461056013462750371, 4126704636239717995, 105558621684360])))
    (.split (5063445144323166705 ||| (512 <<< 64))
      (.split (1081137174747746801 ||| (512 <<< 64))
        (bucketFromLimbs [635273600668402161, 12964456021035613438, 247236711881571, 11668924696206707728, 13547034657903607808, 6918021339873869824, 74772226572288, 283678294934017, 0])
        (bucketFromLimbs [8458659002883113473, 12771927343123950282, 5170415775638401280, 18356390881063355905, 1360931515516631167, 107904743454887, 18442243154182734033, 1842293927964639232, 5000991350309519889, 3789688870]))
      (.split (5711965689436115441 ||| (512 <<< 64))
        (bucketFromLimbs [2805340526017380865, 13835445087670172621, 2203318247425, 937030197469839873, 3837406910785522945, 12099107487744, 196540735881728])
        (bucketFromLimbs [14981704215662559745, 4900272640641514441, 12326560812445401088, 269384146616320, 101092203495665, 211109457887296, 74772474040001, 206711344267328, 70392098664453]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d4_3 : LayerTable := .split (1081137174898741521 ||| (752 <<< 64))
  (.split (17908651119246119409 ||| (512 <<< 64))
    (.split (9838384158161703409 ||| (512 <<< 64))
      (.split (9838377270112096753 ||| (512 <<< 64))
        (bucketFromLimbs [5921095427688104449, 279172934361, 306526253677075998, 2641648106743006273, 504415257188376501, 3511278005206973440, 4612037866443284477, 0])
        (bucketFromLimbs [15054572162655126017, 13852791253692898762, 4882185399486692864, 19421923716907521, 14124135201416151075, 2203318272482, 144115189120319553, 3250635711]))
      (.split (9982497147214303729 ||| (512 <<< 64))
        (bucketFromLimbs [16284064241135845889, 14431508221036389458, 4947488092299772932, 13855043070686413429, 4630052539830681604, 11671062469941395456, 378585772116193468, 307370675675415937, 3288647751])
        (bucketFromLimbs [7965015015756399105, 7610277655866304598, 307652151213402589, 215524890578124, 5479574630116164676, 1081178375441154048, 17654156994552070144, 70648995053568, 225137215474432])))
    (.split (1081137173569147377 ||| (576 <<< 64))
      (.split (9838394053766353393 ||| (514 <<< 64))
        (bucketFromLimbs [18034368303531360770, 1620451449513187415, 78574013202219, 4631107792005040897, 265001387213005, 4629981892165308161, 12845736480659750977, 19140299485722813, 3221536839])
        (bucketFromLimbs [17256849216711623171, 14322291248558304016, 123982678478210, 9222784887499864389, 11283072763849080832, 4631107794036890086, 277096199667917, 9222784887499864389, 14124634538680516608, 10982457557441839104, 2078051694]))
      (.split (9838377269034160401 ||| (704 <<< 64))
        (bucketFromLimbs [8212717313165886017, 4630052539830648284, 3870427126906945536, 11764872570090872306, 4629981892982974909, 9833047386165887041, 69683012607725, 4631319781755928645, 12231111680717029376, 16317])
        (bucketFromLimbs [15270749892621566657, 9742975050021133226, 39792237952268, 30792701009921, 63331870900831233, 63331869778837504, 280512937590784, 151062785]))))
  (.split (9838377543912067345 ||| (752 <<< 64))
    (.split (9838129943376166735 ||| (752 <<< 64))
      (.split (5711963490412860401 ||| (752 <<< 64))
        (bucketFromLimbs [3054345909732246257, 5170415775638363098, 18356390881063355905, 4613093396431550591, 246307785302029, 105560632549377, 1241245548769, 225])
        (bucketFromLimbs [17055122959926428401, 937044495415926238, 21032775778304, 792915009966514721, 13024130846402022145, 13853979842942382784, 4222127368317179, 2870000864]))
      (.split (9838200590810681617 ||| (752 <<< 64))
        (bucketFromLimbs [13243321013032846065, 6692631556336426985, 1369392258666748913, 3190853408902874113, 79094519995366404, 279172935436, 306526253677076222, 1089])
        (bucketFromLimbs [6697696523562124017, 504415257188433885, 3511278005206973440, 4612037866443284477, 81346268284125184, 18014398524227584, 3173040191])))
    (.split (9982497147214303505 ||| (752 <<< 64))
      (.split (9838384158161703185 ||| (752 <<< 64))
        (bucketFromLimbs [15613026900288144113, 19421923716947418, 14124135201416151075, 966367691234, 966367641889, 144115189105639489, 3250635711])
        (bucketFromLimbs [16554286403593896689, 14431508221036389474, 4947488092299772932, 13855043070686413429, 4630052539830681604, 11671062469941395456, 378585772116193468, 307370675675415937, 3288647751]))
      (.split (17908841871594950929 ||| (752 <<< 64))
        (bucketFromLimbs [8235237178214449905, 7610277655866304614, 307652151213402589, 215524890578124, 5479574630116164676, 1081178375441154048, 17654156994552070144, 70648995053568, 132208500979839])
        (bucketFromLimbs [7938499482277774067, 792927108316815324, 8182126610804441088, 1081161882515075332, 70648995053568, 4593030319866984773, 13836395366368673792, 70648995053568, 8873935136294305806, 30122]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d4_4 : LayerTable := .split (17447583014770512369 ||| (3840 <<< 64))
  (.split (3671269910405648657 ||| (3840 <<< 64))
    (.split (10342785117724807441 ||| (2288 <<< 64))
      (.split (9838377270112096753 ||| (832 <<< 64))
        (bucketFromLimbs [16929022582681109249, 11764872570090839246, 307370676715383293, 18014401798129735, 8934171816707590006, 13892972413286940672, 11764872570090831941, 1081145386598243005, 4630052539830632705, 0])
        (bucketFromLimbs [8224484604212544497, 13892831090604794074, 4126704637783080076, 140728529167173, 215524819010628, 6214170610814223377, 14085853290323525391, 180397981780793, 6629252616862253125, 16141712654436794368, 0]))
      (.split (10342785117152284945 ||| (2800 <<< 64))
        (bucketFromLimbs [9971921254774606337, 13892831090604795850, 4631107796048575628, 136330650433605, 211126705390660, 14911005265585635568, 13892831090604820492, 4631107796048575628, 136330650433605, 211126705390660])
        (bucketFromLimbs [9192834872193978113, 157908359582862074, 2405766625955480049, 251112884339750, 105560632549377, 6647591220551745600, 324928234590371840, 11596487909099742273, 6917810505292726511, 1610727425])))
    (.split (11009049354105197041 ||| (3840 <<< 64))
      (.split (10991109996977140723 ||| (3840 <<< 64))
        (bucketFromLimbs [1941122197024608001, 283678294960846, 283678328553472, 16428474230058057728, 14143277844884649469, 18193135394571206660, 270497456846600247, 90896084571627, 4713433769588230400, 0])
        (bucketFromLimbs [11541432736942853889, 828928700669, 8528973273306501182, 18014401067749080, 57627057473059, 54324670507319521, 261941737947136]))
      (.split (14973618469152428529 ||| (3840 <<< 64))
        (bucketFromLimbs [6614176573426437889, 2339224993981852922, 16763558622474045370, 63331873453605643, 828928688161, 13483908537415303232, 966382387200, 15977689984738727686, 0])
        (bucketFromLimbs [5173979658312552194, 11610300953420413048, 15445939347055219040, 144396665533524026, 144396663052633089, 4328588289, 2203385397761, 5342201458121703458, 4900347683455172608, 0]))))
  (.split (17908639024632902463 ||| (3840 <<< 64))
    (.split (17908564257827533811 ||| (3840 <<< 64))
      (.split (17506327965687812593 ||| (3840 <<< 64))
        (bucketFromLimbs [2581535367285378818, 7203881687040712749, 13564560877541134272, 13817430414282767360, 5692918269686603777, 12754389028858494976, 54325499438104576, 103864889176490049, 1150371185])
        (bucketFromLimbs [16553078296335159042, 2610634620345040879, 283678294953952, 283678328553472, 432633640602632192, 887493092649730561, 14073750144898584, 3940653366173251, 284421886]))
      (.split (17908601506933707249 ||| (3840 <<< 64))
        (bucketFromLimbs [4047684855462170370, 828928707837, 18295877483106366, 2837551168660439105, 856563680236545441, 5944818982065329825, 137995109859328])
        (bucketFromLimbs [6794917878409531138, 8217699422952239098, 16137241932748312566, 1225840029134282730, 63050395320254464, 966367698942, 8015])))
    (.split (17908639025203453713 ||| (3840 <<< 64))
      (.split (17908639024632953519 ||| (3840 <<< 64))
        (bucketFromLimbs [13847592411411058434, 55834612157, 279172908989, 1120986478133, 7408818585793])
        (bucketFromLimbs [13847873886387769090, 279172897158, 1086211935547293984, 18296152659070227, 281131388764160, 1221882873916489741, 7701]))
      (.split (17908651119260807987 ||| (3840 <<< 64))
        (bucketFromLimbs [16298113558654029570, 133766756474813, 13500702487740416097, 691500285952, 792633535268213947, 63331872232733793, 33])
        (bucketFromLimbs [15432871574873378562, 9859130804158897341, 13565686648599002006, 4900272640641514530, 12099107487744, 269728067027024, 210636997067218, 2315131683445211649, 8193]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d4_5 : LayerTable := .split (1081031620457075185 ||| (8738 <<< 64))
  (.split (17447781169386951153 ||| (3904 <<< 64))
    (.split (18062530216249463281 ||| (3840 <<< 64))
      (.split (17926615902594208017 ||| (3840 <<< 64))
        (bucketFromLimbs [4002649408948473602, 9289640599112925, 1170372953175556096, 18442241367435439676, 9289846773317632, 1221374088336965632, 18756423057408])
        (bucketFromLimbs [2000511981140709122, 36310551168554101, 748443887218982977, 4918212269326029768, 13438459813382280515, 9570152051663866, 245395595478503, 12164991405558620161, 1520]))
      (.split (18215972178366667161 ||| (3840 <<< 64))
        (bucketFromLimbs [3147252890401246978, 479354230390397817, 18295876674984140, 18295874555805696, 210694486228992, 2467447170974875745, 65470])
        (bucketFromLimbs [9852031666553425666, 11444166013478779272, 19421923716947663, 141733920771, 3837348357748100865, 13573568145515361601, 17750093781228633104, 267339637317391])))
    (.split (9838381959138447857 ||| (8704 <<< 64))
      (.split (17908601504084726033 ||| (3904 <<< 64))
        (bucketFromLimbs [4020664632104259394, 9289640599112925, 1170372953175556096, 18442241367435439676, 9289846773317632, 1221374088336965632, 18756423057408])
        (bucketFromLimbs [2018527204296494914, 6662250465218008181, 78162620951105, 13947016845778550833, 9288712886173813, 38656868401, 7310262914942435592, 13892831090604827588, 4126704637783080076, 140728529167173, 215524819010628]))
      (.split (1080882327389706649 ||| (8738 <<< 64))
        (bucketFromLimbs [7993437027264438786, 13855043070686399179, 4630052539830681604, 7585604309998501888, 869194730010731078, 103293793414068, 5998812785469841409, 13564560877541188607, 48032])
        (bucketFromLimbs [15499149725139608099, 105145094429675, 8719025572157587553, 279172932609, 279172898753, 175660119625846, 206693284201413]))))
  (.split (1081137174714194417 ||| (8738 <<< 64))
    (.split (1081137173572948465 ||| (8738 <<< 64))
      (.split (1081032721109553649 ||| (8738 <<< 64))
        (bucketFromLimbs [3092726478317167139, 792927108316798956, 5501937057792, 189118889787456, 90353467775848193, 3747333543848575297, 54326324080214016, 0])
        (bucketFromLimbs [16801122164174103075, 9349788115675438315, 13564560877541155585, 9493904403262913536, 8316766945328260097, 598701969862843393, 9239420800631571461, 18445055258209057788, 0]))
      (.split (1081137173850165745 ||| (8738 <<< 64))
        (bucketFromLimbs [12027973692136497699, 27303626791730156, 36310271997837312, 216457559920345217, 12099107487744, 36310272012517633, 129])
        (bucketFromLimbs [16637970860703621667, 1970354901777382, 4393818587136, 9288678524452866, 142144863239471104, 100728832])))
    (.split (1081138547958682097 ||| (8738 <<< 64))
      (.split (1081137175251063281 ||| (8738 <<< 64))
        (bucketFromLimbs [16963918883734561315, 36310826046488684, 1103823437824, 216454257191224833, 360574947019457281, 554059235328, 260116353])
        (bucketFromLimbs [12045988365523886627, 141733936076, 36028797023223873, 1090168257136099232, 58554182598656, 828953919681, 206711344267328]))
      (.split (1099151572330287601 ||| (8738 <<< 64))
        (bucketFromLimbs [17216122661890564643, 18305725127557415404, 1125904168582155, 70374041975752, 211126705390660, 6627324369387782200, 6918021614755971072, 279177134080, 247533249])
        (bucketFromLimbs [13162881622871777827, 3819392237398149932, 13547034657903607808, 18414092748778110976, 50947232777699268, 18295874635252981, 206573909508288, 18437737699088531489, 18410996472498618368, 0]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d4_6 : LayerTable := .split (9838147470856491505 ||| (8738 <<< 64))
  (.split (5711963490479968753 ||| (8738 <<< 64))
    (.split (5711859036808221169 ||| (8738 <<< 64))
      (.split (5711690292138211465 ||| (8738 <<< 64))
        (bucketFromLimbs [17923188696756658723, 13852791253692877788, 11726588743442808608, 629659523823805053, 68158169094709, 2533382166216713, 13575820323289890816, 545217047068457976, 6917810505302483194, 0])
        (bucketFromLimbs [10909630467796771363, 1158137630718696432, 1081161882515013633, 1103823437824, 792915010270606401, 12771927343123925761, 108368694962336000, 193]))
      (.split (5711963490412859897 ||| (8738 <<< 64))
        (bucketFromLimbs [12247350508046459427, 4431857322586807600, 4612002682071162561, 13218372189767606273, 9838404241176174593, 18439425750084911098, 2533274792558592, 0])
        (bucketFromLimbs [7455906162522661411, 6601364766192, 18295877651136576, 36310826046455873, 279177134080, 144396663065215169, 513])))
    (.split (9838113450716389189 ||| (8738 <<< 64))
      (.split (5711963765290766833 ||| (8738 <<< 64))
        (bucketFromLimbs [8032366914826084899, 576751027668157424, 554059235328, 2306124484450520961, 576751027668131841, 7975875969024, 194616531812416])
        (bucketFromLimbs [7600022450110145059, 36310551168580848, 108368694962290753, 18309102844457779393, 34058476443991063, 519714701673, 5724444360440873009, 8893115307876679680, 70390219018253]))
      (.split (9838129879475753457 ||| (8738 <<< 64))
        (bucketFromLimbs [5792884114823848484, 281539401276395, 554059235328, 45880421212291201, 70373039148545, 2017894111075369566, 7169])
        (bucketFromLimbs [10697022634053607972, 36310826046463980, 554059235328, 8931482486525992705, 290768113413159937, 281547991744512, 2015391821441007616, 298796844122112, 0]))))
  (.split (9838218131954294607 ||| (8738 <<< 64))
    (.split (9838200539740836337 ||| (8738 <<< 64))
      (.split (9838147746030231375 ||| (8738 <<< 64))
        (bucketFromLimbs [8220623381139300900, 16501244413993827052, 12099107487744, 18014398593434881, 1081145388431354943, 90354846208626433, 16496996843520])
        (bucketFromLimbs [11885990802743370276, 13530783622637821996, 4951989527263624132, 13564560877541147773, 6557562733322091520, 279172891522, 276815273265910, 4259905]))
      (.split (9838200540881687025 ||| (8738 <<< 64))
        (bucketFromLimbs [15076843932473369124, 36310826046463088, 279177134080, 4629981892144332963, 229523557580800, 306526250174849025, 1089])
        (bucketFromLimbs [12735253605512389156, 4785113258851320, 8333646901240922113, 13566812694534710260, 1081161882515061764, 1103823437824, 4629981892165304803, 0])))
    (.split (9838394036590678513 ||| (8738 <<< 64))
      (.split (9838377270112097265 ||| (8738 <<< 64))
        (bucketFromLimbs [2665222430898004516, 792927108316815408, 5501937057792, 189393776083072, 175360019566654, 4613093397605515272, 144959625890906117, 0])
        (bucketFromLimbs [6157925286665331236, 14141586796001164780, 146085542977651198, 285877351809024, 647693407824445440, 70374112952320, 211109457887296, 4259905]))
      (.split (9856408160218059249 ||| (8738 <<< 64))
        (bucketFromLimbs [3440017497256174116, 4630052539830684400, 19422361808076800, 13836395366368673792, 70648995053568, 15002580954314244160, 299071726223360, 17222274061296599040, 0])
        (bucketFromLimbs [6302044872821252644, 14431508221036396012, 773780212830749700, 307370675608042425, 576742230501672007, 5749131093714403329, 4716967555321842565, 4631107792432291054, 18014402737617992, 211366090096827]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d4_7 : LayerTable := .split (1081101990342103313 ||| (8946 <<< 64))
  (.split (1081137174714192369 ||| (8802 <<< 64))
    (.split (17908669213657993713 ||| (8738 <<< 64))
      (.split (17908598827733946865 ||| (8738 <<< 64))
        (bucketFromLimbs [17875407876002554404, 4630052539830635385, 5274139270879903744, 4613163783530016820, 1440081974859530240, 13547034657903607808, 4936302262298411008, 13547034657903607808, 0])
        (bucketFromLimbs [704244599984824868, 18296152659099629, 1932352863791546368, 4568057397051981824, 1150106754850291712, 36310274949451272, 8454401]))
      (.split (5711963490412859889 ||| (8742 <<< 64))
        (bucketFromLimbs [13796695469689545252, 13855043070686427885, 4630052539830681604, 19422361808076800, 13836395366368673792, 70648995053568, 3021137132334153732, 13892831090604770360, 4228152460])
        (bucketFromLimbs [16936897492130865707, 13892831090604802036, 4126423162806369420, 74757344903747, 65994257678405, 4201643890913509384, 13892831090604803076, 13510803110263948, 13847513543124172923, 74772226572288])))
    (.split (9838377270112096529 ||| (8944 <<< 64))
      (.split (1081137173569147345 ||| (8930 <<< 64))
        (bucketFromLimbs [12118047608846033507, 36310551168564268, 4613093393311006785, 70393441140749, 9544324651081728064, 13892831090604770365, 8444253529472140, 13761381616128081971, 13892972413286940672, 13853917024750682181, 211785906601983])
        (bucketFromLimbs [12280180219121902307, 4864243293866703948, 13547034657903607808, 126384467873955840, 13730700679385710721, 3940650739678861, 291471376719003635, 8974760145221648384, 11764872570090880004, 2147346941]))
      (.split (1081031621597925649 ||| (8946 <<< 64))
        (bucketFromLimbs [2086679023237014258, 6176980170780491742, 13855043070686415613, 4630052539830681604, 15598646655803588608, 6917810502965911364, 6629183960095784960, 74772226572288])
        (bucketFromLimbs [3326919019114144499, 729876713533612220, 5501937057792, 189118889787456, 5026299488050872545, 4467886394483688481, 13564560877541138177, 9493904403262913536, 25601]))))
  (.split (1081137448447054321 ||| (8946 <<< 64))
    (.split (1081137174714192177 ||| (8946 <<< 64))
      (.split (1081137173640450321 ||| (8946 <<< 64))
        (bucketFromLimbs [3017115937062658803, 281505041530848, 8934156803298820096, 45317471254675456, 281062668238848, 144396663077798273, 513])
        (bucketFromLimbs [13343030143502394099, 1225279269614144220, 554059235328, 287948901703556993, 844437815034879, 7036874418356224, 0]))
      (.split (1081137174848409873 ||| (8946 <<< 64))
        (bucketFromLimbs [17162082627512574707, 279172907036, 6601364734337, 36310276164812928, 72340172821233793, 6601465462784])
        (bucketFromLimbs [17954716161929782003, 966367677148, 1153202979652830465, 36310826046459905, 11205127117543047168, 45317471254675456, 0])))
    (.split (1099151572330287377 ||| (8946 <<< 64))
      (.split (1082263074621034769 ||| (8946 <<< 64))
        (bucketFromLimbs [12298195304830345971, 1063147209127640092, 21032775778304, 54324671077753377, 72339069027287425, 18014398526325249, 1125903061007423, 72590312734156])
        (bucketFromLimbs [3025560289443717875, 14143277844884668384, 11575940132720656388, 6917810504160836710, 18295875096920065, 18014398520033280, 1063147209127690080, 0]))
      (.split (1148691169309298961 ||| (8946 <<< 64))
        (bucketFromLimbs [13397074163668755187, 1360389320019561244, 37525701853184, 206711344267328, 18430136551863943172, 4968878541266288640, 54043474701337725, 13792277012987007, 87348088995985])
        (bucketFromLimbs [12550607724981461747, 7036913072521180, 16044073673097241, 206676987150504, 11530657717120204804, 10987375717511135232, 63331872444194801, 15535148433408, 16843009]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d4_8 : LayerTable := .split (9838147471997342193 ||| (8946 <<< 64))
  (.split (5711963491486601489 ||| (8946 <<< 64))
    (.split (5711963490412860177 ||| (8946 <<< 64))
      (.split (5711954112494375193 ||| (8946 <<< 64))
        (bucketFromLimbs [14760363085903373043, 2459284396650282496, 12099107487744, 195441190699264, 34090195689217, 35189740871681, 175929232660345, 65543])
        (bucketFromLimbs [7686158053645689587, 18445055258209057760, 30065229824, 107374182409, 279172874273, 385]))
      (.split (5711963490450608401 ||| (8946 <<< 64))
        (bucketFromLimbs [7690098703319638771, 6326486859296, 9288678394298400, 18296152659066913, 554059235328, 18295873503035649, 65])
        (bucketFromLimbs [7978329079471350515, 288516253469933536, 8663066542080, 1153202979585720577, 36310826046459905, 16084897955840, 283185377])))
    (.split (9838129878938882545 ||| (8946 <<< 64))
      (.split (5711964589924487441 ||| (8946 <<< 64))
        (bucketFromLimbs [12608029496408220403, 207451185299374336, 7975875969024, 1603588372821967073, 9900050677760, 159294181802048, 828953919681])
        (bucketFromLimbs [7978331278494606067, 36310551168581088, 18291088445948297281, 34058476439796631, 519714701673, 5724444360440873009, 8830064913093492736, 2098693858899546129, 966367690747]))
      (.split (9838129880079767961 ||| (8946 <<< 64))
        (bucketFromLimbs [6085904925753352948, 10999411253468, 1441433359241715518, 792927108316795889, 5570656534528, 149159919223009])
        (bucketFromLimbs [13237058184064279284, 9226046053428510684, 281547991744512, 2015391821441007616, 298796844122112, 104458180820992, 63331873601893182, 0]))))
  (.split (9838218131939614543 ||| (8946 <<< 64))
    (.split (9838200539753558575 ||| (8946 <<< 64))
      (.split (9838200539719864577 ||| (8946 <<< 64))
        (bucketFromLimbs [12084154271643476724, 9401276316763859044, 5501937057792, 189118889787456, 6566570482332598497, 353544622426833698, 1081161882515074035, 0])
        (bucketFromLimbs [15271067026577433332, 281539401227232, 9775344466199117824, 72620545458896896, 15397457764608, 4897]))
      (.split (9838200577854476561 ||| (8946 <<< 64))
        (bucketFromLimbs [15347628220242731764, 15042056831688010528, 34295838212096, 306526249651601601, 11223422939485439041, 38655688704, 4296081417])
        (bucketFromLimbs [2861134082804556532, 13566812694534709212, 966367689732, 9689511090962073513, 1103823437824, 4629981892165304579, 0])))
    (.split (9838393761712771345 ||| (8946 <<< 64))
      (.split (9838379469135352081 ||| (8946 <<< 64))
        (bucketFromLimbs [440449575150691060, 2459284396650282496, 12099107487744, 10429773787120600321, 844427274427512, 279172874755, 281200165913089])
        (bucketFromLimbs [1798446482422309620, 4630052539830681052, 13962484611092316160, 4528996352, 1970329131548680, 288514054446645767, 1277061577178087425, 2301]))
      (.split (9838394054844289521 ||| (8946 <<< 64))
        (bucketFromLimbs [8265911041076306676, 966367644381, 210147385212992, 1125899911102529, 63331874050998215, 69686922379264, 225])
        (bucketFromLimbs [8342472818857157364, 13855043070686399333, 4630052539830681604, 16133037292913688576, 1153220576064622643, 14916731214999060481, 17835099773951078145, 72057598148664775, 68158072946364, 215524819010628]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d4_9 : LayerTable := .split (67827258740380433 ||| (17476 <<< 64))
  (.split (1081137174714192145 ||| (9202 <<< 64))
    (.split (17908651119246122769 ||| (8946 <<< 64))
      (.split (10991139636261097745 ||| (8946 <<< 64))
        (bucketFromLimbs [1960581016847721204, 4630052539830681052, 234484328015396864, 14143277844884619713, 290275364749316, 5441843449525764096, 6696361671159447552, 4343792505695773816, 64516])
        (bucketFromLimbs [2323935573319426804, 1153220576064612456, 16323863102187634689, 4629981893574642450, 9347547289503154241, 2229844766310893878, 2688648977875481325, 792915013420520784, 454105105]))
      (.split (17908845171207770385 ||| (8946 <<< 64))
        (bucketFromLimbs [2672053621265670900, 1074126060364290865, 10284708337446596783, 13855043070686457597, 4630052539830681604, 19422361808076800, 13836395366368673792, 70648995053568])
        (bucketFromLimbs [17171090032927843067, 13892831090604802020, 4126423162806369420, 74757344903747, 65994257678405, 4237673512574582824, 13892831090604803332, 18295877714345100, 18296977318019329, 4797391311870099456, 61703604])))
    (.split (67704112964116241 ||| (17476 <<< 64))
      (.split (10342780428193042705 ||| (10994 <<< 64))
        (bucketFromLimbs [7978335676608226291, 15599068537556073696, 12153083159635, 18159776541436624965, 17581411127894802432, 14143277844884651005, 9418716564045217796, 219819889559433, 18159776541436624965, 17581411127894802432, 31741])
        (bucketFromLimbs [4827195314988722932, 2014260286533451744, 241817999363531, 9222784887499864389, 153971506695831552, 10639896459211964416, 8757530950433411056, 289074804568411872, 2306159664267530257, 0]))
      (.split (67760187201494801 ||| (17476 <<< 64))
        (bucketFromLimbs [6350960534510388294, 281547991162878, 14974714841191677952, 17665234239488, 4731112961, 35326460494081, 246157173260544, 35189522768129])
        (bucketFromLimbs [11097810616851907654, 7926683893653053662, 294673411227393, 54324670507319296, 1450440555109613568, 294673411217441, 35326645043200]))))
  (.split (792906797417435633 ||| (17476 <<< 64))
    (.split (153395650582483441 ||| (17476 <<< 64))
      (.split (67834953992182545 ||| (17476 <<< 64))
        (bucketFromLimbs [2964659338813391942, 17212477400344985598, 966367698912, 4485937351754776865, 13817240190197956608, 1104058318848, 280379642545152])
        (bucketFromLimbs [2090967608173282374, 10101293657446440926, 1153202982266871057, 6917810502617865503, 144396664663293953, 68449971798016, 213033661956608, 18311913574108168224, 0]))
      (.split (211942446816235793 ||| (17476 <<< 64))
        (bucketFromLimbs [4179950636244419654, 1157708791119146957, 314456299077632, 6918021614755971072, 81346268284125184, 4629981891928326144, 15713])
        (bucketFromLimbs [2163026301756392518, 18315858278258598366, 67835473664474159, 73061696209, 500201035582735889, 17870563692693684224, 275277923033808896, 18374412701276309521, 17955570308068997120, 4193317423])))
    (.split (1081137174139572721 ||| (17476 <<< 64))
      (.split (1081130140702806521 ||| (17476 <<< 64))
        (bucketFromLimbs [8224917253470241862, 2467728645951594449, 105557411233823, 140599425529434, 144396663052632577, 2378182078228398593, 3934738699991990785, 3206804917])
        (bucketFromLimbs [3401553789039428678, 8800388014030, 144396667213316608, 280375481860096, 360569445283858177, 1225281468637382401, 0]))
      (.split (1081140472104030705 ||| (17476 <<< 64))
        (bucketFromLimbs [5860519185583719494, 2612406783980896206, 13529024107714183168, 144396663086186496, 937044495415902209, 58554182598656, 207536003154176])
        (bucketFromLimbs [12322051818876847174, 4561604333229105136, 9570151890340915, 176068674983644, 2533276401074539, 1186979976788901897, 15639312658681827086, 1970326447309068, 288514054446645767, 1]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d4_10 : LayerTable := .split (10342782772100143601 ||| (17476 <<< 64))
  (.split (9838377269034163185 ||| (17476 <<< 64))
    (.split (5711963490446414321 ||| (17476 <<< 64))
      (.split (2518243951049121553 ||| (17476 <<< 64))
        (bucketFromLimbs [8792428307875644486, 1620169974536503262, 1688849860472575, 105557411274752, 4295163913, 175925937207681, 1225260573621551121, 69873])
        (bucketFromLimbs [7785310866974852166, 296812304957408, 281449207431168, 72057594071941127, 72339073276113663, 3193896560769437953, 33206304211703, 66049]))
      (.split (9838130978429539313 ||| (17476 <<< 64))
        (bucketFromLimbs [17582195827547915334, 12777056582047408146, 1076641788061543100, 135952417509210621, 36288178683905, 226568150384656, 67835473430633502, 535896289])
        (bucketFromLimbs [15977158728858027078, 18296015220178893, 774633296414900257, 283678294999008, 2315437626904018944, 63084209342906368, 13763416088400494592, 134283264])))
    (.split (9982245067010544113 ||| (17476 <<< 64))
      (.split (9838380567569043953 ||| (17476 <<< 64))
        (bucketFromLimbs [15708031280612262982, 14104994756970946575, 2203318271936, 9007200299204673, 562953172598783, 1970329131745277, 124975847437238791, 65246])
        (bucketFromLimbs [11692795427939042374, 615027518512096274, 211670801689084997, 76843257052594040, 18009618348320489609, 292474388021112, 7700960313344, 1225021971377291776, 0]))
      (.split (9982494656133272049 ||| (17476 <<< 64))
        (bucketFromLimbs [16193616348941468742, 17366124383571078877, 2301657035318558720, 297972197818368, 16141377165127188480, 4629981891947200512, 14104994756970954305, 49600])
        (bucketFromLimbs [11817774569649751110, 307654498891915760, 615027518512038435, 288514054446646341, 644301139428246017, 17581772569789334649, 288511855188567295, 280379709656064, 153685337284086273, 2357828]))))
  (.split (1220643209473888529 ||| (20292 <<< 64))
    (.split (17908580476209274865 ||| (17476 <<< 64))
      (.split (17438211020430447089 ||| (17476 <<< 64))
        (bucketFromLimbs [12394251814711477318, 1734176716017950704, 5068549596737703817, 1081145385819782061, 9851624436604417, 734463983855, 4636387662914340183, 285877351809024, 144401065427664896, 1])
        (bucketFromLimbs [16949132455600211015, 1809609806458147279, 1081145385781501604, 63331870045315075, 966367641601, 2369737828945953057, 966367652867]))
      (.split (1081137173602701809 ||| (17988 <<< 64))
        (bucketFromLimbs [5624333375912232007, 12736980581510840303, 830071905343035496, 1081145385671921932, 9851624470290435, 262348939522273, 1355334779440136704, 2607878926378205798, 144396667346490672, 1])
        (bucketFromLimbs [4266260310791571014, 4167821914552689102, 7320601194828875479, 105480633722941, 4362142209, 150328377379, 18437175831531815425, 7864362105774538752, 379428271860768563, 9813550511051953851, 0])))
    (.split (13296877964522238963 ||| (20292 <<< 64))
      (.split (10072564449405768177 ||| (20292 <<< 64))
        (bucketFromLimbs [9449685577365802822, 258430531547466750, 6917810505301262709, 36310273606402049, 554076012929, 11488754047363514448, 6918021614755971072, 17920668700933357568, 54324949678051567, 4260033])
        (bucketFromLimbs [16217889847063236422, 2333718927512759160, 63331870857311946, 828928688161, 2459246875517915198, 10987938666139300643, 2305843011486621686, 167580963349859]))
      (.split (17438211020178788849 ||| (20292 <<< 64))
        (bucketFromLimbs [8699834386794565446, 828928707841, 15995705207894513478, 4044100661962604544, 2610634620345045043, 283678294953952, 283678328553472, 144401065427664896, 1])
        (bucketFromLimbs [592412656767881031, 426434735745551823, 10987094243308442604, 6917810502886271097, 3837348359358762753, 792927108316804417, 12911541336767791104, 1745432472386056592, 3940650465575378, 3756974075]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d4_11 : LayerTable := .split (18216210200859185649 ||| (20292 <<< 64))
  (.split (17908580475638723379 ||| (20292 <<< 64))
    (.split (17908563982983173105 ||| (20292 <<< 64))
      (.split (17908563982964341691 ||| (20292 <<< 64))
        (bucketFromLimbs [4025590555867041607, 35197257018591, 63331873517863136, 50946971309899776, 9780973965719437312, 0])
        (bucketFromLimbs [4088922425626939207, 59601261172170, 828928688389, 1155346204349, 1807633537386414145, 0]))
      (.split (17908563983534889369 ||| (20292 <<< 64))
        (bucketFromLimbs [5255636204092608327, 18442241367435410417, 1017908101120, 63331870264594677, 45317472313999360, 967114752])
        (bucketFromLimbs [6539443572869910343, 13500702487740421578, 691500285952, 63613345587614907, 80501845344287043, 937030201511047453, 63331870548630017, 33])))
    (.split (17908639024632902451 ||| (20292 <<< 64))
      (.split (17908601503798655119 ||| (20292 <<< 64))
        (bucketFromLimbs [6250385264462483271, 2548495471593168065, 2595482972157177404, 244143121891328, 4631107792054452435, 6842938159790358528, 0])
        (bucketFromLimbs [9006890739549818695, 6176191412921464200, 6627235659776, 7458242458761769787, 72903131364616065, 7215439775319195648, 141748666368]))
      (.split (17908839526542807537 ||| (20292 <<< 64))
        (bucketFromLimbs [13924296107814309703, 17166613738103558657, 2010018181879496704, 141748666368, 4941200011070275777, 19421923716921174, 1081161882515013667, 0])
        (bucketFromLimbs [6941383921147858759, 792927108316829881, 12758892765925867520, 2389734728539308032, 28992072925059095, 6917810504910700871, 428102630451642368, 19422361808076800, 18167803763394543616, 64768]))))
  (.split (1080883840363205105 ||| (34952 <<< 64))
    (.split (1080863975266137075 ||| (34952 <<< 64))
      (.split (720856607903126001 ||| (34952 <<< 64))
        (bucketFromLimbs [16928030837089067556, 13892831090604818412, 2251804041837708, 289782423777165275, 17338119852610093056, 2190719743805987949, 2295683508318712916, 14124634538680516608, 4610923752106819584, 13548160592170450944, 0])
        (bucketFromLimbs [8234062299918731403, 14431508221036389338, 5384346636363285508, 13566812694534701053, 17360250732325944324, 307370675472770537, 18014401731019847, 277063914749051, 5044941489114514368, 0]))
      (.split (1080881777633858545 ||| (34952 <<< 64))
        (bucketFromLimbs [11783492800331810955, 9226081280750264273, 18167554023899529216, 126382264547344384, 16311474900476953473, 7773509760556531200, 13564560877541154801, 48128])
        (bucketFromLimbs [8192734325073414283, 1090152653519895497, 18400583139601690900, 54324670518067200, 17135370986358702080, 2612409532780969984, 9288953406488576, 0])))
    (.split (1080919032184377841 ||| (34952 <<< 64))
      (.split (1080901499858522609 ||| (34952 <<< 64))
        (bucketFromLimbs [8336851712172525707, 3463567111891237833, 4222189075177506, 260038822395904, 6122153672001454721, 47245361152, 2616433651])
        (bucketFromLimbs [9498797939500681355, 285701460753169401, 47245361152, 277356044288064, 5020902817937, 83649712164176, 131448814138622177, 3459248643]))
      (.split (1080919986807968241 ||| (34952 <<< 64))
        (bucketFromLimbs [17849896555585636491, 792927108316798956, 5501937057792, 206986226368576, 18295874358686721, 22799473117823105, 3940649933017249, 4042190875])
        (bucketFromLimbs [17994012843173120139, 13545420433095925996, 3607683536917674974, 18296152659084036, 281337566068736, 227633266701, 90194362285]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d4_12 : LayerTable := .split (1081130173917499889 ||| (34952 <<< 64))
  (.split (1081129992388022769 ||| (34952 <<< 64))
    (.split (1080991793521177395 ||| (34952 <<< 64))
      (.split (1080956561604416497 ||| (34952 <<< 64))
        (bucketFromLimbs [16839984323630631051, 227633324025, 17825491545562810445, 4677290754048, 279001639748096, 10037640628481, 22909221799157])
        (bucketFromLimbs [17994893698015856779, 1087900836526358477, 18382568741092208912, 54324670522261504, 3328281092881121280, 17361887952420798464, 141748666368]))
      (.split (1081127794505618417 ||| (34952 <<< 64))
        (bucketFromLimbs [5311103533391972491, 12539496718225396157, 1229773557752417840, 2786660917213923465, 283678294995798, 1103823437824, 2405203676521111457, 9089])
        (bucketFromLimbs [8319644093204891787, 18014400708505298890, 9900050677760, 194616531812416, 36310271995740673, 54324671050490145, 16131613764653940737, 57216])))
    (.split (1081130138685346289 ||| (34952 <<< 64))
      (.split (1081130138415993343 ||| (34952 <<< 64))
        (bucketFromLimbs [8607876668379859083, 2203318280138, 648799821318128129, 17654954972812413185, 792927108316853506, 17662824422347505664, 13547597290025385984, 0])
        (bucketFromLimbs [3725411868385708171, 1970354901785574, 416620281856, 36310826046455841, 3302880247808, 72339069199256321, 257]))
      (.split (1081130139566150129 ||| (34952 <<< 64))
        (bucketFromLimbs [8338786736673360011, 287953294926601196, 281346127822848, 38654705697, 6601364734457, 4169138304])
        (bucketFromLimbs [8699074706862999691, 72340172821291244, 6601465462784, 360569445216748289, 1153220576064570625, 16142273285072355328, 1407413538586624, 0]))))
  (.split (1081141863706989041 ||| (34952 <<< 64))
    (.split (1081132483716518897 ||| (34952 <<< 64))
      (.split (1081131239069389297 ||| (34952 <<< 64))
        (bucketFromLimbs [3725974947188148363, 37436322226412490, 4900272640641466467, 18296427541233664, 13538027458648866816, 4307615744, 75313387995167, 150328377379])
        (bucketFromLimbs [3870091234775632011, 146649583852756170, 8800387990277, 144396667213316608, 280375481860096, 360569445283858177, 1793]))
      (.split (1081137174714192881 ||| (34952 <<< 64))
        (bucketFromLimbs [6466417536646219915, 281616710680526, 39862164062208, 260566232268811, 17439910233794150593, 283678294986757, 5081545583697920000, 0])
        (bucketFromLimbs [9760806969079728267, 19421923716949962, 57702812607316003, 13565686648598954087, 4900272640641514530, 12099107487744, 198885792481826, 66049])))
    (.split (1099144390893310449 ||| (34952 <<< 64))
      (.split (1098878373803979311 ||| (34952 <<< 64))
        (bucketFromLimbs [7704916814381680779, 2776753071907194966, 13566812694534694517, 283678294981636, 35189203992576, 1523069937804509188, 3659230532141056, 1049901903648915461, 3154504225])
        (bucketFromLimbs [7130150340781312139, 2404958699647966217, 2495558036869881841, 18293866868882014737, 2306738308285399040, 13825905440210288640, 4328587264, 4328587777]))
      (.split (1100270436829041137 ||| (34952 <<< 64))
        (bucketFromLimbs [3763130339902851211, 18296152659106796, 16222339006464, 3819333958991151169, 13564560877541143809, 1193744485855575040, 17835098966497167433, 4152159995])
        (bucketFromLimbs [8735105153157793931, 18346820731855233132, 54324674193971803, 54325499433844737, 16186783006118117377, 141733978114, 54324674798026944, 13510798882177217, 87485502848976]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d4_13 : LayerTable := .split (5711777428434711087 ||| (34952 <<< 64))
  (.split (5711707884324205103 ||| (34952 <<< 64))
    (.split (5692816157985149425 ||| (34952 <<< 64))
      (.split (2251799878410777587 ||| (34952 <<< 64))
        (bucketFromLimbs [3867683106774747275, 1097486400372091902, 63331869841744680, 828928688161, 18014402506395710, 225281354873983, 54324670507319521, 0])
        (bucketFromLimbs [11687000484784539787, 3684826445248519160, 3852850247382339843, 4631107792943605127, 18014402737617992, 211366090096827, 4877756223076761745, 18159705878478258176, 13702455896881168384, 62477]))
      (.split (5711690292138212015 ||| (34952 <<< 64))
        (bucketFromLimbs [17598118031809611915, 1006273058920520684, 139893064497179606, 55834574881, 90194362337, 9350143803405])
        (bucketFromLimbs [8762095963965579, 2729746523163253725, 18302873106064081409, 1090218426867122176, 1212013653250867200, 4328587264, 53962222927888, 4280025312])))
    (.split (5711743068681614323 ||| (34952 <<< 64))
      (.split (5711727812939944433 ||| (34952 <<< 64))
        (bucketFromLimbs [4755855166080256139, 828928699649, 279537961271522, 1108120633378, 211170658942991, 16226115846369, 141738180641, 35193768448016])
        (bucketFromLimbs [7232291939828861067, 16753674163264166909, 18295873595310080, 264651020435456, 58546795228103759, 941252326357794143, 1343503137]))
      (.split (5711745623901802993 ||| (34952 <<< 64))
        (bucketFromLimbs [9367576368879732875, 828928707841, 226705323262483, 72339069266366209, 3765348217235964161, 12099107487744, 194616531812416])
        (bucketFromLimbs [8449970775186442379, 1198239323749620848, 2459247983917535089, 14902111107669688320, 9851920539910144, 8725986273067008, 9851920539910144, 220451798185279488, 792939203129311232, 0]))))
  (.split (5711956326407410161 ||| (34952 <<< 64))
    (.split (5711954110774710769 ||| (34952 <<< 64))
      (.split (5711954110204287985 ||| (34952 <<< 64))
        (bucketFromLimbs [12970493389746964619, 18296015220128718, 4613128590567931937, 9223723884870639619, 1229773557752414209, 7686858786769733769, 141733934903, 2049])
        (bucketFromLimbs [17438237951525685387, 2203318279118, 54324674770763840, 18296152659067073, 7426111766528, 1369375761814848769, 4353]))
      (.split (5711956309227541489 ||| (34952 <<< 64))
        (bucketFromLimbs [1306625565556246667, 2306159535418571726, 4677257199616, 4222124835277569, 54324674296791743, 14844411924341391360, 33619968])
        (bucketFromLimbs [17726470526700652683, 937044495415958990, 58554182598656, 562950138039041, 1081145388511178947, 4630052539830636289, 12736937047722426368, 0])))
    (.split (5711956455793299953 ||| (34952 <<< 64))
      (.split (5711956455260623345 ||| (34952 <<< 64))
        (bucketFromLimbs [17600369874573232267, 18445899657369410542, 18439425750084943868, 2533274792558592, 432627039237373952, 272953765789696])
        (bucketFromLimbs [17637524580088973451, 36310826046512240, 279177134080, 144396663065215169, 288516253469901313, 8800522272768, 268505089]))
      (.split (5711957005012242929 ||| (34952 <<< 64))
        (bucketFromLimbs [3767000682036234379, 144398866370796529, 14573046398976, 194358825910276, 21475426309, 98787196951, 150328377379, 279181328449])
        (bucketFromLimbs [17726471626212280459, 19421923716947150, 17170106723336227, 19421923716890655, 127509139407503395, 283678294934243, 307659335096664064, 4328587264, 280890876887417]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d4_14 : LayerTable := .split (17447595107408748305 ||| (34952 <<< 64))
  (.split (12297922401342001649 ||| (34952 <<< 64))
    (.split (6864611796730328051 ||| (34952 <<< 64))
      (.split (5711970602912256497 ||| (34952 <<< 64))
        (bucketFromLimbs [307963489332005003, 57702812607374320, 19421923716890727, 1081161882515013667, 58554182598656, 312437224333445889, 144396666124286315, 1])
        (bucketFromLimbs [3459644155090471051, 16034785290333719247, 283678294990916, 35189203992576, 15052934119614119944, 101614017083670528, 40814082076442745, 1103381910038597585, 1104000203739]))
      (.split (12297658225436594673 ||| (34952 <<< 64))
        (bucketFromLimbs [5908811855327627403, 828928699649, 2459246875517915198, 3118179792286069539, 60839750029217, 215524819010628, 4836666975522325761, 5485224101362663424, 63743])
        (bucketFromLimbs [10696966351657011339, 1153220576064612468, 13564560877541130241, 8073036605071342592, 1153220576064585733, 10284708337446551553, 13855043070686457597, 4630052539830681604, 0])))
    (.split (17293909770695286769 ||| (34952 <<< 64))
      (.split (17293860155691438577 ||| (34952 <<< 64))
        (bucketFromLimbs [8618915115472095371, 288514054446671959, 658373273356075009, 4629981891966208325, 7964369873738416193, 1081145386353130612, 1378101486227103233, 4613093396818617905, 16389])
        (bucketFromLimbs [9931641740889589900, 4630052539830689753, 14754592553332375552, 4309712896, 81347509514928353, 48391948271616, 225]))
      (.split (17438012864602247665 ||| (34952 <<< 64))
        (bucketFromLimbs [14175452059384055948, 691489757986, 123189875221171, 215524751901252, 5479576537039176192, 1081178375441154048, 17654156994552070144, 70648995053568])
        (bucketFromLimbs [12093951203712075916, 5470368277182082267, 733805410313610484, 4613093393480750124, 3669623296107757573, 13564560877541135356, 6417951694629420032, 18296152659080194, 1932352863791546368, 0]))))
  (.split (18393864363647786837 ||| (34952 <<< 64))
    (.split (17601459325737308657 ||| (34952 <<< 64))
      (.split (17601193308347896817 ||| (34952 <<< 64))
        (bucketFromLimbs [12185712484208642188, 69703024311261, 1011075665581047969, 10284708337446596623, 13855043070686457597, 4630052539830681604, 14391260503448092672, 50348])
        (bucketFromLimbs [3324253658973898892, 282441344397535, 81346268284125184, 3171414721928626465, 1378382960966828032, 14975313189698142542, 3487604658]))
      (.split (18393826843384029169 ||| (34952 <<< 64))
        (bucketFromLimbs [12886296528861956236, 2946799056313125626, 966367646693, 277218447919872, 54324670507319521, 9533471196776235008, 966367690276])
        (bucketFromLimbs [6054299249484400780, 691489741606, 211230704602880, 54324670507319521, 17166634766584315904, 17605119377408, 16453])))
    (.split (1081127793945678097 ||| (35016 <<< 64))
      (.split (1080902389467312687 ||| (35016 <<< 64))
        (bucketFromLimbs [12943718300288714892, 2018506677749287742, 9289640599097573, 18014398522130432, 9149222831885455544, 4786178426470400, 2301657581320536064, 148938341873614848, 0])
        (bucketFromLimbs [9669937267978176715, 3334087742136040425, 8916773082010492931, 283678294982623, 34914328182784, 18428730224955883585, 279177134080]))
      (.split (1081130138664374769 ||| (35016 <<< 64))
        (bucketFromLimbs [3762005118613424331, 19140448740219850, 279172939714, 18296152659066913, 280787786137600, 1027102190021443649, 3873])
        (bucketFromLimbs [8699076356147218635, 13564560877541187628, 1193744485855575040, 36310551168550985, 17867750321493639233, 18014402661379887, 34493396024990, 246302988501538, 2323609596676931648, 16141712654436794368, 0]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d4_15 : LayerTable := .split (17293897676526391793 ||| (35464 <<< 64))
  (.split (1081132483464860657 ||| (35464 <<< 64))
    (.split (5711956455256429041 ||| (35272 <<< 64))
      (.split (1135170989461541137 ||| (35064 <<< 64))
        (bucketFromLimbs [5064674549251410123, 3232754259439168252, 12762989503296053247, 13510799170961953, 13820492495115763835, 74772226572288, 282578808537217, 16141712654436794368, 17886042050340585472, 64508])
        (bucketFromLimbs [3997322056049330427, 13730700679385750524, 36028798093082381, 35180594986846, 246302988501538, 9526310664901689488, 13892831090604770541, 18014402737634444, 13834002744248352955, 13892972413286940672, 16453]))
      (.split (1081127794505617905 ||| (35464 <<< 64))
        (bucketFromLimbs [5445533948306688651, 8061742335731474393, 13564560877541154801, 6350414197188246528, 306530926857298961, 1996550014925864960, 11240201519602991104, 74772226572288])
        (bucketFromLimbs [8896118039782066827, 283678294991306, 9900050677760, 194616531812416, 76971312742849, 150328377379, 208781581681186, 513])))
    (.split (5711954110204285425 ||| (35464 <<< 64))
      (.split (1081144062696690161 ||| (35464 <<< 64))
        (bucketFromLimbs [4737048474009701003, 937044495415943630, 58554182598656, 208635548336640, 77538265727557, 2203385397761, 208927615025732, 2203385397761])
        (bucketFromLimbs [11057862353594321547, 13566812694534745802, 17400501860153998340, 2297680238932189751, 110104236482471, 211126705390660, 2012660417325703202, 2301673528244633600, 16141393658053263360, 0]))
      (.split (5711958800308572657 ||| (35464 <<< 64))
        (bucketFromLimbs [17870596710027004555, 283678294990286, 14298164297728, 792915010287383873, 13024130846402022145, 19421923716936384, 307654498891857955, 547])
        (bucketFromLimbs [653626194069850763, 288514054446703702, 644301139428246017, 38562368162104441, 8023021491866042437, 2392537304175832850, 124810742494121, 16497472769793, 269381057656129, 1078018113]))))
  (.split (5711963490664518129 ||| (43690 <<< 64))
    (.split (5711970602878702065 ||| (43656 <<< 64))
      (.split (5711963490412859889 ||| (41506 <<< 64))
        (bucketFromLimbs [12238072988958362252, 5182135702007114971, 1771326718544487156, 1081145385815057504, 18014398794899459, 16927625905879325626, 13892972413286940672, 2099829005870972997, 39444743508951, 18159776541436624965, 0])
        (bucketFromLimbs [17850318787378194571, 13892831090604834796, 144115192304008332, 277964443467499451, 13836399764482293760, 5691804155350155264, 13548160592170450944, 11692947210584260608, 2162025793083945217, 3841]))
      (.split (1081141863673434577 ||| (43690 <<< 64))
        (bucketFromLimbs [10848023938503322251, 13853635549773957907, 173047294384449, 206711344267328, 74790547833861, 30774375553981, 18014399834967809, 289637754004877631, 65341449])
        (bucketFromLimbs [15084008511982578349, 1081161882515064952, 58554182598656, 3010863891133, 206728524660804, 17941481337759924288, 3483309745438720, 14916308998239084548, 28417])))
    (.split (1081130138412716529 ||| (51400 <<< 64))
      (.split (14973606744143368689 ||| (43690 <<< 64))
        (bucketFromLimbs [14833703080384834221, 792927108316809401, 13043754135437180928, 197319975969292288, 19422361808076800, 17326949760309198848, 14431508221036363705, 13585460416036783108, 1006745669])
        (bucketFromLimbs [5288738269817711278, 4625478567164169145, 273759083218911, 4900198011293990929, 14143277844884636689, 13585460416036782084, 2129921149776279621, 1956230063907223028, 8974760145221648384, 13887694150805027844, 211090129764531]))
      (.split (1081139518621290961 ||| (52428 <<< 64))
        (bucketFromLimbs [17871300406058863244, 307654498891865039, 14468660718938882595, 152320366220626, 70229086256607, 2315131683445211649, 16275729777363525633, 19421923716947968, 3])
        (bucketFromLimbs [6168511458456489168, 1081161882515073144, 58554182598656, 18159776541436624965, 12356090822427738112, 9179497270888906651, 1153202980659568484, 16141464014449348609, 144115192085729026, 5971242111377828948, 0]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def layer4 : LayerTable := .split (5711857937565028625 ||| (8946 <<< 64)) (.split (1081137174714192369 ||| (768 <<< 64)) (.split (9982245068155588881 ||| (240 <<< 64)) (.split (5711860136319848721 ||| (240 <<< 64)) (d4_0) (d4_1)) (.split (9838200539736642033 ||| (512 <<< 64)) (d4_2) (d4_3))) (.split (1135180643975500049 ||| (8738 <<< 64)) (.split (17908841871915815377 ||| (3840 <<< 64)) (d4_4) (d4_5)) (.split (11009083648846533105 ||| (8738 <<< 64)) (d4_6) (d4_7)))) (.split (1080939016963093027 ||| (34952 <<< 64)) (.split (2459803808772854257 ||| (17476 <<< 64)) (.split (9982497147214303505 ||| (8946 <<< 64)) (d4_8) (d4_9)) (.split (17908563982697828849 ||| (20292 <<< 64)) (d4_10) (d4_11))) (.split (5711965105320563185 ||| (34952 <<< 64)) (.split (1148684134152868337 ||| (34952 <<< 64)) (d4_12) (d4_13)) (.split (1135173333941162257 ||| (35016 <<< 64)) (d4_14) (d4_15))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d5_0 : LayerTable := .split (9838394054844289297 ||| (8946 <<< 64))
  (.split (1081137173573341681 ||| (8738 <<< 64))
    (.split (9982497147214303505 ||| (240 <<< 64))
      (.split (5711963490412860177 ||| (240 <<< 64))
        (bucketFromLimbs [4846763855310880961, 17563757277926669194, 35532379904544, 288542642403347713, 15861922387206340608, 2585389034536763392, 15753590117861687296, 6921258592557390880, 6917810506376151052, 1071750625])
        (bucketFromLimbs [16478649013349253361, 144398866370812894, 38343565348175873, 1153202982806906437, 10429773787036725535, 144396666271518362, 163255486492247041, 144396666341213255, 65958848299453, 215524819010628]))
      (.split (17447781170531996145 ||| (3840 <<< 64))
        (bucketFromLimbs [7666025468465906177, 13892831090604793802, 4126704637783080076, 140728529167173, 215524819010628, 15343373919674826992, 13892831090604818444, 4126704637783080076, 140728529167173, 215524819010628, 12310740719602764817, 45071])
        (bucketFromLimbs [13784542016627871490, 9289640599130333, 1170372953175556096, 10293177458903543356, 922116718103419004, 1378664439150332043, 537057679848332985, 13547034657903607808, 6918021339873869824, 0])))
    (.split (1081031621597925649 ||| (8946 <<< 64))
      (.split (9838129878938882545 ||| (8738 <<< 64))
        (bucketFromLimbs [17720523621132804643, 12771927343123958508, 36310551168594176, 4613093393311006785, 246307785302029, 122053558624257, 792915010287383873, 13997813556041485057, 280795578])
        (bucketFromLimbs [10697022634053607972, 1153220576064577516, 13564560877541130241, 8073036605071342592, 1153220576064585733, 10284708337446551553, 13855043070686457597, 4630052539830681604, 3569254119481802752, 346865197]))
      (.split (5711963490985382161 ||| (8946 <<< 64))
        (bucketFromLimbs [12262166232933475059, 4963323035424668636, 11137034813440, 194616531812416, 281754158039105, 3483309745438720, 13835445087670165508, 1018111487731851489, 21032775778304])
        (bucketFromLimbs [12608029496408220403, 792927108316839968, 15977296217734643712, 1153220576064591036, 3190853408902873089, 1153220576064633860, 10284708337446551553, 13855043070686457597, 4630052539830681604, 0]))))
  (.split (5711956455508087281 ||| (34952 <<< 64))
    (.split (17908839526291149297 ||| (20292 <<< 64))
      (.split (9838377269034161137 ||| (17476 <<< 64))
        (bucketFromLimbs [1442441565250536518, 288514054446669790, 85569565446111233, 67835473681252143, 73061696209, 18442263770591988753, 4328587264, 4328587777, 9223766256368449930, 0])
        (bucketFromLimbs [11366281963873649734, 288514054446702542, 792915009393984001, 7792182695686673308, 3692981067832492032, 9289640599109873, 1170372953175556096, 3684826445248523836, 11526638327683879171, 51066]))
      (.split (1081132483498414577 ||| (34952 <<< 64))
        (bucketFromLimbs [9787028315652393099, 8062868244228259833, 17436831841754570739, 9926403838988828686, 288514054446710737, 13565686648598953985, 5692918269686627362, 13034179296088948736, 4328587264])
        (bucketFromLimbs [9856509191305791627, 17885764720003180660, 4612811921345260399, 70450042883575, 35189243781666, 35129341054963, 210966574710240, 144396663052632577, 9851624184939009, 253955909])))
    (.split (5711956455256429041 ||| (166024 <<< 64))
      (.split (1081141863673434609 ||| (43690 <<< 64))
        (bucketFromLimbs [4073245456697428107, 792927108316799025, 13351134190285357056, 4047540599518134272, 126382267620929315, 4890705772928763649, 13836399764482293760, 13278226374046580736, 4631143126516382721, 49096124336265, 211126705390660])
        (bucketFromLimbs [9915772287296252589, 5207606077843047545, 250692073623074, 17838495208466743298, 2392255829539073855, 283698309588075653, 8974760145221648384, 14049824355865656324, 4318702093331, 18159776541436624965, 11120889513350004736, 4631107793499000066, 277096199667917]))
      (.split (5711956457546518801 ||| (524528 <<< 64))
        (bucketFromLimbs [17014972324233150469, 2392255829144372452, 283698309588075653, 8974760145221648384, 14049824355865656324, 4318702093331, 18159776541436624965, 11120889513350004736, 4631107793499000066, 277096199667917, 12127266493615898628, 3252724833553491344, 105558562777672])
        (bucketFromLimbs [17026231495101579273, 4126704635635696888, 105558621684360, 15685755563487011123, 14143277844884677610, 13278089741468745732, 614741351216313341, 4126423160726259855, 74757344903747, 65994257678405, 8730013780143440080, 50152]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d5_1 : LayerTable := .split (9838147470852297201 ||| (4203042 <<< 64))
  (.split (1099151572651151633 ||| (4194544 <<< 64))
    (.split (5711956455256429041 ||| (1083528 <<< 64))
      (.split (2518091634614335631 ||| (541764 <<< 64))
        (bucketFromLimbs [17836676860761276425, 4631107793966132819, 136330650433605, 140774139168904, 4899297355611978052, 4324999671211950080, 18316434079313231872, 1378664439754585835, 175926096778817, 18442242192110059729, 0])
        (bucketFromLimbs [5956909321591914505, 4631107795577763809, 277096199667917, 15646034977622917128, 2392255829749665970, 283698309588075653, 8974760145221648384, 14049824355865656324, 4318702093331, 18159776541436624965, 11120889513350004736, 4631107793499000066, 277096199667917]))
      (.split (144388451327742225 ||| (4194544 <<< 64))
        (bucketFromLimbs [17093786520312152097, 2392255829146207600, 283698309588075653, 8974760145221648384, 14049824355865656324, 4318702093331, 18159776541436624965, 11120889513350004736, 4631107793499000066, 277096199667917, 1631605808021438496, 31525198993444509, 16163638552031130815, 0])
        (bucketFromLimbs [14819680892769861697, 6917810506308355393, 144396664124317153, 2315167009551155201, 18295873490452480, 18296152659066881, 16239700705466646529, 18356672356040105888, 543235809])))
    (.split (17908563983250428177 ||| (4198144 <<< 64))
      (.split (9838377269034160625 ||| (4194816 <<< 64))
        (bucketFromLimbs [17183859887259582529, 4126423160662656528, 105264407429698, 5119086593, 210975485776130, 4362142209, 283678362108417, 11262808558406729728, 8757812427521823670, 140743570777107])
        (bucketFromLimbs [4155728725531492417, 8757812425842633507, 140743570777107, 16908455965830286352, 12005437948947377952, 461056015089239161, 71404691135159, 54324670507319521, 261941737947136, 4293918928]))
      (.split (1081137173577535761 ||| (4203042 <<< 64))
        (bucketFromLimbs [5124593955241066561, 2391692878117686026, 1292251618362995011, 10234668184581968143, 7132878421574596204, 219317331776524, 105148315688961, 18296152659066977, 280787786137600])
        (bucketFromLimbs [17643020908557959233, 3837348358753400555, 13564560877541143873, 36310551168596992, 18295873486258241, 280787794526401, 1112688523037704305, 12609443427094167552, 13997813556041494837, 1153202981189773498, 69633]))))
  (.split (1081130139557761521 ||| (4229256 <<< 64))
    (.split (9838393761708577041 ||| (4203250 <<< 64))
      (.split (1081137173573341457 ||| (4203250 <<< 64))
        (bucketFromLimbs [7488381811675103297, 18014401913958517, 8160654975386355574, 108368969844457472, 22799477398044928, 11551804785759813952, 6918021614755971072, 45317471254675456, 280787786137600])
        (bucketFromLimbs [17994305252919279681, 1378382962208061995, 2459284396650271521, 13547034657903607808, 18296427541233664, 13838787620198416385, 4126423159652335629, 105264963043906, 4563472385, 262791047077890]))
      (.split (1081127793394127345 ||| (4229256 <<< 64))
        (bucketFromLimbs [14251119114745937985, 4870080049195144532, 2016501166879215186, 4786178426470400, 2301657581320536064, 148938341873614848, 279142255689728, 35198033268515, 210966574710240, 66049])
        (bucketFromLimbs [5960852376465899585, 36310275142079125, 16239700980344553473, 19140448740237376, 416611893186, 18014398513741889, 1108182930523488096, 58554182598656])))
    (.split (5711963490985382161 ||| (8388848 <<< 64))
      (.split (1081130138412716529 ||| (4229320 <<< 64))
        (bucketFromLimbs [6132552112259399745, 597008428223444281, 18014398648488081, 272373667330103, 2260559201893744704, 16141712654436794368, 1175722425131794432, 3232754259439128433, 12762989503296053247, 18014398798332449, 13834002744248352955, 0])
        (bucketFromLimbs [6825552301047611457, 2315694636012288117, 2930596072228487305, 16226038788160356352, 131300927721918, 562951098549313, 6188284569667231239, 9568215386252426208, 281416502396717, 234192545092010193, 10834646507056070640, 105628438518562, 11238209745126031420, 3767456386]))
      (.split (1081130139557761297 ||| (8423672 <<< 64))
        (bucketFromLimbs [17823167642452820097, 4631107793975045483, 277096199667917, 9706457948556558544, 13892831090604770285, 7320601198518893708, 7209432883320411671, 8974760145221648384, 13887694150805027844, 245304340201105, 246302988501538, 4972256704851935281, 17521])
        (bucketFromLimbs [6637522893431046273, 4631107795041541661, 65978084211849, 246302988501538, 1721679174968868928, 76842670260637501, 16064588493709378625, 7677058549612675072, 11202999846006980609, 54102338475127, 281466959176225, 104388069873243]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d5_2 : LayerTable := .split (1081137174747746577 ||| (15729152 <<< 64))
  (.split (1081128618566816017 ||| (12617864 <<< 64))
    (.split (1081137448447054097 ||| (12591650 <<< 64))
      (.split (1080881502755985817 ||| (12591650 <<< 64))
        (bucketFromLimbs [4034158357907636417, 17904904746437519194, 461056013444898802, 71542130088631, 18058590084835053854, 153966815892787992, 307652150153127525, 246303060069034, 12523031404339532578, 49971])
        (bucketFromLimbs [11085503873729888449, 6917810506301172329, 54324672115884033, 54043195530608640, 1027117862352912352, 21032775778304, 18014399082078753, 3154164799]))
      (.split (1080881503328473361 ||| (12617864 <<< 64))
        (bucketFromLimbs [18165444787566739649, 4577064597303635115, 69843660160653, 6898644618045438276, 299071726223360, 17222274061296599040, 10479183047872741376, 4785076512520822, 4785353783312449, 7569590392993611776, 1148980856530843240, 1072771328])
        (bucketFromLimbs [9936410440832319681, 16068280523687569491, 3451182225800887776, 8916773082010492915, 283678294982623, 35326645043200, 282303905398977, 282303918047232, 0])))
    (.split (5711954110776807697 ||| (12617864 <<< 64))
      (.split (1081130139557761297 ||| (12617864 <<< 64))
        (bucketFromLimbs [6465261032331477185, 9851626792302325, 54324670507450437, 54043195530608640, 1027117862352912352, 21032775778304, 572596769])
        (bucketFromLimbs [6528874377068085441, 99923619354523833, 307652150140544229, 153685337355651209, 153966816019014179, 159033362449901157, 54043195565474921, 265810765411135, 246302988501538, 6882587002243071877, 0]))
      (.split (1081137174141669649 ||| (12635340 <<< 64))
        (bucketFromLimbs [1920918198434857153, 18014402197387269, 16139315634202853563, 16141712654436794368, 18374124354355134464, 153685337823977117, 112871469419258403, 18405650909074753089, 14507643101081960448, 307652150227079577, 2459809821546055817, 4611582809432754313, 0])
        (bucketFromLimbs [18157750335044583617, 13510802780215642, 12710840105194829089, 12072243244658889894, 72057595162108741, 4601555179453123190, 2018030453386182656, 74772226572288, 1241245548769, 66049]))))
  (.split (9838379469135352081 ||| (15729152 <<< 64))
    (.split (5711965689436115217 ||| (15729152 <<< 64))
      (.split (5711857937296593169 ||| (15729152 <<< 64))
        (bucketFromLimbs [4245804154094682353, 18014400302184979, 126382267512697151, 18014399683971009, 204512258162367, 7071645267059479267, 2017936993505312768, 5000991350309519873, 648518350131040294, 169326065728255])
        (bucketFromLimbs [18138353765427773681, 63331871301233567, 144396663071506432, 937044495415902209, 21032775778304, 792915009966514721, 13024130846402022145, 45760]))
      (.split (9838200590739378449 ||| (15729152 <<< 64))
        (bucketFromLimbs [13689986197713125617, 4222128943077530, 16374525298035703008, 6692631556336448768, 1369392258666748913, 3190853408902874113, 79094519995366404, 279172935436, 4039171838])
        (bucketFromLimbs [18324190214277366001, 357191749206620474, 792915009925883049, 10429773791264507648, 4611967496088268986, 966367657985, 13852791253692842273, 4882185399486692864, 16897])))
    (.split (17601466506922627345 ||| (15729152 <<< 64))
      (.split (9838391339347022097 ||| (15729152 <<< 64))
        (bucketFromLimbs [11610449074069766385, 153685341008353760, 63331873012761603, 2315131683464085504, 2315167009551162913, 13961374069988261888, 4793313008522952704, 14124634538680516608, 0])
        (bucketFromLimbs [12537627647354667249, 19140302356542364, 4629981895135117383, 17400501860153966657, 126382267508236791, 72573228483905, 215524819010628, 5082821621850391109, 12240055485884334080, 922116718103389045, 3288648843]))
      (.split (5711963490664517905 ||| (15729154 <<< 64))
        (bucketFromLimbs [18378356563698122993, 1081145387087644090, 3837348357748104705, 4629981896024009280, 3511884665042518081, 1620451449513211966, 78574013202219, 4631107792005040897, 265001387213005, 251727617])
        (bucketFromLimbs [18142012974484881649, 4126704636425943784, 70084080808517, 211126638280772, 562951031439425, 8125328816748021443, 37525701853184, 6763781970121275717, 11283072763849080832, 4631107794036890086, 277096199667917]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d5_3 : LayerTable := .split (17908601506933707025 ||| (15732480 <<< 64))
  (.split (10991109996977140531 ||| (15732480 <<< 64))
    (.split (10342782773245186321 ||| (15730688 <<< 64))
      (.split (5711963490412859665 ||| (15729392 <<< 64))
        (bucketFromLimbs [11510807482072105201, 307370678258685468, 9007202543388743, 8925164067684452086, 13892972413286940672, 11764872570090831941, 4629981892982974909, 9887090787852763201, 145894069936141, 18159776541436624965, 0])
        (bucketFromLimbs [11862091826433425649, 307370678272317788, 4503602916018247, 13838666027930060470, 8974760145221648384, 11764872570090880004, 307370676715383293, 1081145388817496391, 15761196818471321857, 249728790656631, 6629252616862253125, 0]))
      (.split (5711857937869115665 ||| (15732480 <<< 64))
        (bucketFromLimbs [15871451356476801265, 144115191297007108, 12095737375291443062, 8974760145221648384, 13278089741468761092, 307370676648276989, 360287973411177543, 12329938575002538934, 14611094075716337664, 13835445087670166786, 17826686731882094593, 2600629573])
        (bucketFromLimbs [5312722155747737841, 144396664845508512, 144398866370789377, 12465687791142961153, 6917810505925029151, 3982589447089799169, 88913185971525, 211126705390660, 5667600966793757697, 8866009467825684480, 16777])))
    (.split (17447781170531996145 ||| (15732480 <<< 64))
      (.split (17294096107553362193 ||| (15732480 <<< 64))
        (bucketFromLimbs [8164144226233286897, 8528973269847094553, 2459809824032689880, 2305843009213899301, 167706089736066, 13437262852855895877, 16141712654436794368, 12033590712466407424, 8609496231003081984, 18014401048344985, 3693141599])
        (bucketFromLimbs [3310767388604104945, 18014399849253399, 242033664982719, 279181328449, 2567376010471342529, 144401065427664896, 15576906759713980416, 7221896085550173731, 8935528693091012608, 4963323035424660481, 0]))
      (.split (17601468705694224657 ||| (15732480 <<< 64))
        (bucketFromLimbs [3627710557432447217, 18014400036034429, 18295876455805247, 279185522881, 4940806617859948689, 11203880116756283392, 9680899002928754483, 11376479691125821440, 283678294949857, 283678328553472, 0])
        (bucketFromLimbs [4665231865663324401, 163255486792013987, 85810596023377, 260742318194752, 18295877495689502, 2837551168660439105, 793513285453358497, 5944819944138004129, 137995109859328]))))
  (.split (17926578381746278673 ||| (15732480 <<< 64))
    (.split (17908639025190870801 ||| (15732480 <<< 64))
      (.split (17908639024618271279 ||| (15732480 <<< 64))
        (bucketFromLimbs [8011690350562377969, 2456150647583171324, 2814751108657675, 1081708339255762931, 35386235556099, 149297358176437, 13941])
        (bucketFromLimbs [10470374272129958129, 539587531714249725, 63050394800816128, 828928702552, 3659178678685746, 18442241367435378925, 33213254008832]))
      (.split (17908839527436194289 ||| (15732480 <<< 64))
        (bucketFromLimbs [10470374272129958129, 2459528346927031839, 3691075218937265084, 10629757776739434496, 10986078372332503040, 2585389034536763392, 13556604824289673216, 74772226572288, 225])
        (bucketFromLimbs [5164570965429059825, 22517999806541555, 131167343262889375, 144396666266632035, 2315167009551155201, 178179093432958976, 38563244344410112, 17304238242756820992, 17220657895704629639, 0])))
    (.split (18216210201110843665 ||| (15732480 <<< 64))
      (.split (18062530507162194193 ||| (15732480 <<< 64))
        (bucketFromLimbs [5218614435835412721, 18295873830461555, 13792273863082113, 39802107134579, 2806636831715688848, 13438382009743245312, 11271460825843499008, 105557411290927, 6531197352763, 206728524660804])
        (bucketFromLimbs [6474560192849772785, 4611967497054799944, 211106805186560, 281466959176225, 11507216408261976065, 19421923716947663, 966367641635, 237047553]))
      (.split (1081137174714192145 ||| (15737344 <<< 64))
        (bucketFromLimbs [6086687679237456113, 2459246872505175711, 13573568145515356705, 17596408443944614928, 21045202966697, 16141714999560503843, 3692981067832492032, 17220657895704641809, 15599575313541824512, 12808625970672041984, 1800851041])
        (bucketFromLimbs [13527371439274000625, 4126704635633101728, 140728529167173, 215524819010628, 82451925371581, 211126638280772, 9570150286180417, 1504166837116045053, 6069163449445842944, 1543477168]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d5_4 : LayerTable := .split (5711857937565028625 ||| (15737378 <<< 64))
  (.split (1081137448447054097 ||| (15737378 <<< 64))
    (.split (1081137173824999697 ||| (15737378 <<< 64))
      (.split (1081066805970014481 ||| (15737378 <<< 64))
        (bucketFromLimbs [11220895399127744753, 63331870296518555, 11137034813440, 18014398593434881, 63331872645622847, 4909281764054204416, 2234135064688525312, 0])
        (bucketFromLimbs [15832581417555132657, 1998753811232763803, 1970326447946675, 9243361450305519617, 279172905980, 18419723025701142689, 3852644450304, 184617729]))
      (.split (1081137174714194193 ||| (15737378 <<< 64))
        (bucketFromLimbs [18138424426768826609, 287948903255174043, 844437815034879, 7036874418356224, 18295873488355328, 432627039229509632, 0])
        (bucketFromLimbs [18138424426768826609, 36310274151346203, 72340172821233793, 6601465462784, 63331869810295553, 4539864383488, 18014398777987073, 2617285695])))
    (.split (1099151572330287377 ||| (15737378 <<< 64))
      (.split (1081139373737447697 ||| (15737378 <<< 64))
        (bucketFromLimbs [18156438825278308593, 45317472261024731, 280787786137600, 1378382961199615681, 2459284396650271521, 54326324080214016, 72341272349704192, 0])
        (bucketFromLimbs [18141802143669223665, 1125902054387623, 70374041975752, 211126705390660, 6627324369387782200, 6918021614755971072, 45317471254675456, 280787786137600, 247533249]))
      (.split (5063445144323166481 ||| (15737378 <<< 64))
        (bucketFromLimbs [18192467897175179505, 1360368563704871771, 2459284396650271457, 13547034657903607808, 18414092748778110976, 50947232777699268, 18295874635252981, 206711348461760, 5724444360440873009, 7114740719760506880, 62996])
        (bucketFromLimbs [13527371731334004977, 2533278011404188, 38656344089, 13544783029895430201, 2313169677960085504, 105557411274757, 175918101403771, 1018111487731826913, 1103823437824]))))
  (.split (5711963492281422097 ||| (15737378 <<< 64))
    (.split (5711963490412861713 ||| (15737378 <<< 64))
      (.split (5711954112494375193 ||| (15737378 <<< 64))
        (bucketFromLimbs [6666982416022962417, 2459246872563338823, 792927108316799521, 12808433873666965504, 2234135064688525312, 2306194857766486016, 11529698191628369920, 4295426048])
        (bucketFromLimbs [13584792918640754929, 2251801894087706, 1970354901811194, 7036874418356224, 18295873488355328, 432627039229509632, 0]))
      (.split (5711963490681295121 ||| (15737378 <<< 64))
        (bucketFromLimbs [13584792918640754929, 9288676313951304, 18296152659066913, 554059235328, 144396663069409537, 288516253469901313, 8663066542080, 2162945])
        (bucketFromLimbs [13584792918640754929, 1090152587417652264, 1216271932920434465, 5639363428352, 522699031799989185, 966367643457, 648799821691426593, 2305])))
    (.split (9838129882764087577 ||| (15737378 <<< 64))
      (.split (9838129878938882545 ||| (15737378 <<< 64))
        (bucketFromLimbs [13602807317150236913, 54324672589753512, 72339069027287425, 2251799830528513, 279314542624279, 34060022688841849, 5751378821902303232, 12772552226505772913, 1076923262238292618, 63331872980802848, 0])
        (bucketFromLimbs [9135862405267718385, 720857415909397989, 251720302985216, 360569445350968065, 966367642897, 10914508881304520617, 140778290610176]))
      (.split (9838147472265777425 ||| (15737378 <<< 64))
        (bucketFromLimbs [9138395680058114289, 15762601917298996, 1135188581543320623, 1207809125065494465, 16501245376066510593, 9775344466199117824, 143452092235776, 83952897])
        (bucketFromLimbs [10306798308384047345, 63331873450583394, 4837529147663187968, 17001938412916572160, 16497221107712, 4222124668551411, 966367641601, 34729]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d5_5 : LayerTable := .split (17908844879149994257 ||| (15737378 <<< 64))
  (.split (9838393762786513393 ||| (15737378 <<< 64))
    (.split (9838218131905909009 ||| (15737378 <<< 64))
      (.split (9838200540810383633 ||| (15737378 <<< 64))
        (bucketFromLimbs [13766688722111430897, 72620548219262315, 15397457764608, 49619757175585, 2252081292164210430, 58829099061223217, 0])
        (bucketFromLimbs [13766970197088141553, 11219311098324851116, 2533339214945217, 281547991744512, 7202508865432453120, 13548160592170450944, 9775344466199117824, 147850205855744]))
      (.split (9838377270112097041 ||| (15737378 <<< 64))
        (bucketFromLimbs [14919610226718277873, 72902019706320235, 70647917055745, 2459246874790465822, 792927108316799521, 5501937057792, 153635752808638, 33751043])
        (bucketFromLimbs [7047036607392907505, 163255490753354277, 1005147145088841287, 18445055258209026049, 2229088485376, 4362142209, 9883017087165, 63331870833721345, 0])))
    (.split (10342785117152286993 ||| (15737378 <<< 64))
      (.split (9838394637881905425 ||| (15737378 <<< 64))
        (bucketFromLimbs [8001799728395452657, 18295876891718757, 18430700017216913473, 966367707076, 63331870823235649, 18402834561462763520, 13836395366368673792, 0])
        (bucketFromLimbs [8041206225134944497, 18014398707234238, 228921218174961, 4563472385, 262791047077890, 17655480290119975104, 5312557318884294656, 14431508221036346877, 773780212830749700, 307370675608042425, 3221537863]))
      (.split (17908563983993213201 ||| (15737378 <<< 64))
        (bucketFromLimbs [8723509265262969073, 307652152765983853, 648518347608379337, 40099373793654, 277095121436741, 8973717224288760901, 299071726223360, 14633007221663924224, 4630052539830657793, 9887232664190844928, 12345])
        (bucketFromLimbs [16054077532459499761, 2688648979955906852, 792915013420520784, 4631107792274528273, 12731411061462663168, 17221077482329735168, 13836395366368673792, 70648995053568, 296361721925]))))
  (.split (9838393762786513169 ||| (15737586 <<< 64))
    (.split (1081137174714192145 ||| (15737506 <<< 64))
      (.split (9838200543494738193 ||| (15737386 <<< 64))
        (bucketFromLimbs [13806499847719878897, 4629981892912448895, 1622703257916817473, 4639268092983, 18159776541436624965, 4560949926242287616, 4631107791887631236, 277096199667917, 4899297355611978052, 4324999671211950080, 0])
        (bucketFromLimbs [18165446299412005105, 4631107793968754651, 277096199667917, 4608097572185899056, 281754149634092, 74772226572288, 206711344267328, 281754158039105, 13838928393120579584, 13887694150804979717, 4662261727411]))
      (.split (5711963490412859889 ||| (15737586 <<< 64))
        (bucketFromLimbs [13800967899786182897, 22518000225644072, 11839053793009451258, 2018030453386182656, 75734299246592, 18014398679419649, 18295876455805247, 4299227265, 16142027017553788933, 6981072009539158016, 0])
        (bucketFromLimbs [13936077263002075377, 1378382963297779304, 2459284396650271521, 12099107487744, 6105998989000325444, 299071726223360, 18159688286023778304, 299071726223360, 17221077482329735168, 0])))
    (.split (1081137173602701585 ||| (15746628 <<< 64))
      (.split (10342785117152284945 ||| (15739426 <<< 64))
        (bucketFromLimbs [8354209972663615729, 4629981895333001133, 9742975050021093441, 128559036141001, 18159776541436624965, 11764993809388470272, 11706551977977594625, 219889376608681, 18159776541436624965, 17581411127894802432, 14143277844884651005, 49156])
        (bucketFromLimbs [758598363302330609, 1359805615360229960, 17347348274510908281, 16860812097653899264, 307654498891890685, 10486071823215624739, 108312601471587, 13947016845778550833, 13905708618033938549, 211158853435667, 16275734175477203201, 283678294991072, 0]))
      (.split (1081137174141669649 ||| (15748164 <<< 64))
        (bucketFromLimbs [15313981958463553777, 144115190256786948, 8757812429131407839, 140743503667731, 4362142209, 150328377379, 18437175831531815425, 6999662181192826880, 144396666846345555, 16132146611382913025, 5533737341396713472, 3827329635])
        (bucketFromLimbs [961332038667206897, 4503601975035092, 175991656783919, 105560632549377, 11529923428016857635, 6918021614755971072, 8905685156284792832, 6797936741320769523, 2027464257774509655, 265506845510623, 3362288076839257089, 0]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d5_6 : LayerTable := .split (17908639024905392401 ||| (15748932 <<< 64))
  (.split (17908563982964306739 ||| (15748932 <<< 64))
    (.split (17447675616270684433 ||| (15748932 <<< 64))
      (.split (17293860156652196113 ||| (15748932 <<< 64))
        (bucketFromLimbs [10251272465132421361, 648518350292968897, 72057585541219, 13446904066407665950, 2305843011771978520, 167718402303331, 18355062255450134342, 16141712654436794368, 4044100661962604544, 53299])
        (bucketFromLimbs [5587619653115904241, 6917810502819079431, 144396664124317153, 144398866370789377, 58829305219645441, 76842669196779761, 245126149374768, 2203385397761, 10242192619491491874, 1153106744809488384, 0]))
      (.split (17908563982697828625 ||| (15748932 <<< 64))
        (bucketFromLimbs [12966488512637894897, 1081145386835446094, 1378403993406934561, 37525701853184, 58828270317144833, 195235039609456, 2554427293941825875, 1998494612712587264, 16139493749741849533, 57326])
        (bucketFromLimbs [14891221434246824177, 2319072334946712717, 9784351665450975232, 73464969835118592, 75716768860798976, 61950622957568])))
    (.split (17908601503783924543 ||| (15748932 <<< 64))
      (.split (17908563984094933811 ||| (15748932 <<< 64))
        (bucketFromLimbs [14891221434246824177, 1166995255836360045, 66709625315061072, 281406270865408, 4631107792327217205, 2459528347475312640, 48060])
        (bucketFromLimbs [14891221434246824177, 67553994487027244, 1013591393155709279, 1378382961473555203, 144959617015489598, 906238099985, 22140556414241, 13]))
      (.split (17908601504084726033 ||| (15748932 <<< 64))
        (bucketFromLimbs [17350186830791114993, 720857418867900621, 6303069154459320320, 459648636987310080, 78531518519771136, 44324363304960])
        (bucketFromLimbs [17350186830791114993, 2315131686317039339, 1666638767605162017, 9900050677760, 2459246871942600993, 4999353344272114209, 7297068626666848256, 262766386348032]))))
  (.split (1080864250157724271 ||| (15763592 <<< 64))
    (.split (18062249320233695641 ||| (15748932 <<< 64))
      (.split (17908839527436194065 ||| (15748932 <<< 64))
        (bucketFromLimbs [2155323167314739441, 12225865617123695373, 112589993245303922, 9851627933589759, 63331869762191429, 15535148433408, 2459246871841936161, 8737])
        (bucketFromLimbs [14503348920634507505, 22518000884740100, 131448817094537567, 159033362444658117, 19421773430064233, 19421773397557385, 19421773397557385, 153685337288540297, 133934088914598, 24577]))
      (.split (720839824500527377 ||| (15763592 <<< 64))
        (bucketFromLimbs [15315125098520183025, 19421774928752870, 153966812265250953, 278180671848772, 13983014564894675678, 13892831090604795696, 2251804041837708, 289782423777165275, 15723562962180177920, 269371553288925085, 16257129129078951665, 16001065536962625536, 534505468])
        (bucketFromLimbs [5682757161117745393, 773774713793952877, 19140299489888953, 72057597192354887, 59361426273212, 211126705390660, 9665700935133365248, 140641389182976, 277214859952192, 65])))
    (.split (1080919033325228529 ||| (15763592 <<< 64))
      (.split (1080901497242194193 ||| (15763592 <<< 64))
        (bucketFromLimbs [7756670282785030385, 16374525297882130691, 7773509760556531200, 16023526274085445617, 2711450379094121504, 17086674780293178337, 2753074088112, 3096226169242420, 11])
        (bucketFromLimbs [10071801966230175985, 285697104516057218, 3096271988458487, 18014398524227584, 40813875840482431, 1090715534830404897, 4900197870011099717, 966367659009]))
      (.split (1080939016948412943 ||| (15763592 <<< 64))
        (bucketFromLimbs [11220782821163073777, 792633537244494951, 360574947019489912, 17356575799408197632, 9851920539910144, 18375229685948547072, 4312858624, 210973088546829])
        (bucketFromLimbs [12530485887797756145, 3659178455199107, 63050394925858816, 18374930700102072416, 4677290754048, 279001625068032, 80354843691254, 211157773647884]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d5_7 : LayerTable := .split (1081130689313575185 ||| (15763592 <<< 64))
  (.split (1081129993528873457 ||| (15763592 <<< 64))
    (.split (1081127793364767505 ||| (15763592 <<< 64))
      (.split (1080957661688566033 ||| (15763592 <<< 64))
        (bucketFromLimbs [13680311167660785905, 144396667345304682, 3468069693611311105, 263883077844992, 17219231747519056009, 1120986498947, 263818685448438])
        (bucketFromLimbs [14473226177054703857, 1359805613210481804, 153685338173163485, 3096228502102563, 4455185931662585592, 615022825437179621, 1845068472481550609, 615022828264755476, 1384012460629496081, 4082369672]))
      (.split (1081128068238480145 ||| (15763592 <<< 64))
        (bucketFromLimbs [6456255894676766961, 2315131686059914789, 2567370512829259873, 54324670507319296, 144115188195459072, 648809721217743360, 12754389028858494976, 0])
        (bucketFromLimbs [6474270293186248945, 2315131686059914853, 279172882465, 1125899906908225, 35184376379932615, 90071992555602169, 4900197873303478431, 966367659009])))
    (.split (1081130139557761361 ||| (15763592 <<< 64))
      (.split (1081130138416910833 ||| (15763592 <<< 64))
        (bucketFromLimbs [6600371082752622833, 144396666841758757, 648809721217679361, 17654942882479603712, 12099107487744, 269513312108574, 206719930269698, 691489734721])
        (bucketFromLimbs [6609941231960785137, 252483056734845161, 792927108316791681, 53881186877440, 844424997176319, 38654705667, 141733920793]))
      (.split (1081130139742310897 ||| (15763592 <<< 64))
        (bucketFromLimbs [6609941231960785137, 108367869799857257, 36028797119692800, 36310826046519424, 1103823437824, 216454257191224833, 966367642369])
        (bucketFromLimbs [6609941231960785137, 1153202983609863273, 16142871406512705537, 2533296265289732, 13540916799108808709, 19421923716938710, 281754149584995, 74772226572288, 279181328449]))))
  (.split (1081134682488115985 ||| (15763592 <<< 64))
    (.split (1081132484037120273 ||| (15763592 <<< 64))
      (.split (1081132483498414353 ||| (15763592 <<< 64))
        (bucketFromLimbs [6672428676790550769, 9851627957288485, 80501843341541445, 1125903648088091, 9288677987769831, 513691832509595648, 272678917242880])
        (bucketFromLimbs [6763626569244803313, 81346270966201965, 279413394505728, 504684633256952033, 504690135095314177, 36425651388416, 8162778349048062, 29]))
      (.split (1081132484054159633 ||| (15763592 <<< 64))
        (bucketFromLimbs [6763626569244803313, 2533278011514509, 18295873489928192, 432627039229509632, 272953765789696, 36310271999934529, 129])
        (bucketFromLimbs [6763626569244803313, 1882786122572916365, 2008919760988806177, 13835832124353150976, 1970380672008192, 1230871278379008000, 17250213773289324544, 36311375810723840, 16204197608166522880, 0])))
    (.split (1081144578092765969 ||| (15763592 <<< 64))
      (.split (1081139519766335761 ||| (15763592 <<< 64))
        (bucketFromLimbs [6907741757320659185, 2315131686160843373, 2785760339881369633, 16023526274085430885, 2634888601313270816, 19421923716899673, 57702812607316003, 13565686648598954087, 4900272640641514530, 0])
        (bucketFromLimbs [7224682581096857841, 792915013309599097, 15425674909610674721, 16064058979969455226, 283678294990952, 35326645043200, 42147160588853, 242033727832128, 246174068441092]))
      (.split (1098878373789299247 ||| (15763592 <<< 64))
        (bucketFromLimbs [7556260103662010609, 2306124487057101933, 9288815965380609, 38563244344410112, 493692136894758912, 16294870221808735355, 18296436453325987842, 153685337821093353, 15762602454082083, 241905562422385])
        (bucketFromLimbs [8815297945071714545, 1310547495255381698, 16068280524299309889, 3451182225800887776, 8916773082010492915, 283678294982623, 35326645043200, 281754149584961, 0]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d5_8 : LayerTable := .split (5711727812957830959 ||| (15763592 <<< 64))
  (.split (5710828210869965073 ||| (15763592 <<< 64))
    (.split (1100268092349419793 ||| (15763592 <<< 64))
      (.split (1099144537178050833 ||| (15763592 <<< 64))
        (bucketFromLimbs [6528313763592601841, 126100792724313925, 9851627936735583, 18295873488486469, 18014398520033280, 1063147209127690080, 279177134080])
        (bucketFromLimbs [6663984702367138033, 2459246874710530825, 13564560877541138977, 2730590823539325952, 615027518512047107, 16294870221808731205, 3084126091527380994, 36310551168558711, 17350962006554837057, 4039434635]))
      (.split (2233860521555211059 ||| (15763592 <<< 64))
        (bucketFromLimbs [6667362419267535089, 17169976196610293, 75304818507957, 246302988501538, 18157660716993806400, 16141712654436794368, 5751378821902303232, 17087515850853863281, 6930476945289306114, 1081145387157340206, 5570135855627])
        (bucketFromLimbs [15989549468781052145, 1942740289794420386, 1162773129244063211, 216601441911076, 211126705390660, 8069503535776662272, 18159705878478258176, 13878098962421841920, 16294870221808792573, 18193135394571214850, 4227659831])))
    (.split (5711707819885015599 ||| (15763592 <<< 64))
      (.split (5711690292123531951 ||| (15763592 <<< 64))
        (bucketFromLimbs [2052650531955605745, 1125903597631721, 70390954462711, 3659174697304337, 5910977730117632, 612771024299950080, 0])
        (bucketFromLimbs [3058923586581102833, 16005230129427850928, 2513572572818374400, 153405034833379601, 18302874068136755441, 1090217464794447872, 1212014615323541504, 4328587264, 807472899]))
      (.split (5711724312846602513 ||| (15763592 <<< 64))
        (bucketFromLimbs [4207622966537289969, 9838394861437212368, 9766037095961264128, 68116944381083648, 4785078629372672, 16217743736629686034, 1133782232687714849, 4332758614453316768, 12065])
        (bucketFromLimbs [5517888983125393649, 4222125120383232, 2459247983917531151, 306526252859195392, 153403862343024640, 9288674304917504, 0]))))
  (.split (5711954110204285713 ||| (15763592 <<< 64))
    (.split (5711745349596418321 ||| (15763592 <<< 64))
      (.split (5711742106608988719 ||| (15763592 <<< 64))
        (bucketFromLimbs [5517888983125393649, 9288674421139985, 264513596162048, 306526249653567503, 2189031787231970145, 18293866868882079408, 1031668882918604800, 0])
        (bucketFromLimbs [6513465975750983921, 4222125657200336, 149463212919942912, 63331873231729443, 1080863912844918784, 72340172821268088, 37525146238976, 4026536222]))
      (.split (5711782879020650769 ||| (15763592 <<< 64))
        (bucketFromLimbs [6667151313035002097, 792915011008773428, 12860874114369325825, 19421923716936094, 3701414833011294243, 1585560642733998927, 1333066254205848321, 16275729777363529905, 2785760339881418720, 9317])
        (bucketFromLimbs [9919313193949921521, 516506584063604056, 648799824928111928, 194499209058128385, 2152439147184518243, 615022825186483677, 1845068472481550609, 615022828264755476, 3843540807127208209, 928475821])))
    (.split (5711954110776807761 ||| (15763592 <<< 64))
      (.split (5711954110242033937 ||| (15763592 <<< 64))
        (bucketFromLimbs [1902342911571984625, 9288677922370737, 513691832507498496, 272678917242880, 1241245548769, 9288678494961696, 33])
        (bucketFromLimbs [1902342911571984625, 504684636947806129, 504690135095314177, 36425651388416, 8162778349048062, 1407396358389789, 16044073673097216, 0]))
      (.split (5711954111349330705 ||| (15763592 <<< 64))
        (bucketFromLimbs [1902624386548695281, 108367870269724370, 18014398610210816, 18296152659130432, 554059235328, 1720656532749747969, 306528727834040289, 0])
        (bucketFromLimbs [1902624386548695281, 1360368563166069747, 13835902488802234593, 1407387768504322, 2533296265232387, 17217261405502177285, 1242993574463672600, 18296015220174593, 36310551168548897, 65]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d5_9 : LayerTable := .split (5711970749480112401 ||| (15763592 <<< 64))
  (.split (5711956456047055121 ||| (15763592 <<< 64))
    (.split (5711956455256035601 ||| (15763592 <<< 64))
      (.split (5711956310372585745 ||| (15763592 <<< 64))
        (bucketFromLimbs [1974681980586623217, 72057598282438866, 63331873499176927, 144396663071506432, 937044495415902209, 21032775778304, 572596769])
        (bucketFromLimbs [2046739574624551153, 562950676891635, 1081145388511178947, 4630052539830636289, 12736937047722426368, 37525701853184, 244078127546396, 17179213826, 4294574088]))
      (.split (5711956455260623121 ||| (15763592 <<< 64))
        (bucketFromLimbs [2056028248856002801, 2533278481447157, 9288674233090048, 108367866037862400, 9007199355469824, 9288815965435936, 0])
        (bucketFromLimbs [2056028248856002801, 36310275695114613, 72340172821233793, 2203351842816, 504684633309381633, 9289778038048737, 17596749512704, 253824801])))
    (.split (5711958800342126865 ||| (15763592 <<< 64))
      (.split (5711956472436298001 ||| (15763592 <<< 64))
        (bucketFromLimbs [2056309723832713457, 144396663522408695, 225463934541365761, 11137034813440, 1603588372821967073, 9900050677760, 159036475899908])
        (bucketFromLimbs [2058280048669688049, 6473928155920645, 9851624186380333, 18295873488486469, 26740122791772289, 9851624191099069, 62768919808770117, 19140299003470813, 144396666813079143, 1]))
      (.split (5711965835465003505 ||| (15763592 <<< 64))
        (bucketFromLimbs [2363680398400749809, 115686215468262303, 38280596859585333, 144396666817535727, 67555613613228033, 19421923716956024, 57702812607316003, 19421923716890727, 966367641635])
        (bucketFromLimbs [2671051072968786161, 1378382965037865222, 2459284396650271521, 12099107487744, 234208176046626, 248579323527732, 2306124484190470657, 28429122971639809, 67]))))
  (.split (17293839127532213009 ||| (15763592 <<< 64))
    (.split (6864611797017497873 ||| (15763592 <<< 64))
      (.split (5714205910590492945 ||| (15763592 <<< 64))
        (bucketFromLimbs [3002628595533938929, 144396666997445434, 2306159672857460737, 141736083456, 150328377379, 150328377379, 296361721925, 17310957907802259464, 0])
        (bucketFromLimbs [2062783682656796913, 33777000896854285, 35695997878086, 246302988501538, 5724444360440873009, 16141724749249249280, 5505136703235424256, 9262004773761065996, 13963985689243566149, 1233423351113798007, 61180]))
      (.split (12297922400264065297 ||| (15763592 <<< 64))
        (bucketFromLimbs [14714304589754728689, 307370676252308927, 360569448454998087, 73801681145055, 4395671705276783394, 299071726223360, 18159688286023778304, 299071726223360, 17221077482329735168, 13836395366368673792, 0])
        (bucketFromLimbs [4314402484945354993, 2459528348977165486, 22807477909024, 5119086593, 210975485776130, 4362142209, 226034598409339649, 70648995053568, 3468190027564392500, 1081178375441154048, 0])))
    (.split (17447595107394068241 ||| (15763592 <<< 64))
      (.split (17294091142250304273 ||| (15763592 <<< 64))
        (bucketFromLimbs [3371819027905904881, 2459246875748829818, 4629981895737345034, 15546719483287584833, 3324538483648810178, 1150106755918004224, 10573888978076634854, 163255489711133338, 3288646727])
        (bucketFromLimbs [1345201394612437233, 1081145389235129412, 3837348357748104705, 4629981896024009280, 2570625161736765505, 733805410313597366, 2229844766745646128, 2688648977875481325, 792915013420520784, 454105105]))
      (.split (17601227329104711953 ||| (15763592 <<< 64))
        (bucketFromLimbs [7084476315771601137, 1150106755835014381, 11510637700569829096, 19140302425919162, 4629981895135117383, 517353352246345793, 1081145388845287352, 2459809821759840259, 1071311293417270819, 61677])
        (bucketFromLimbs [4293935741714301169, 14975313189158213378, 773493239488487346, 135427848687713, 22012380914209, 278180533177088, 13764271967816056900, 1080863911647182848, 1378382964185693149, 4009501758]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d5_10 : LayerTable := .split (3396540952927473937 ||| (15764104 <<< 64))
  (.split (1081141864245956881 ||| (15763704 <<< 64))
    (.split (1081130138412716305 ||| (15763656 <<< 64))
      (.split (1080901499855245585 ||| (15763656 <<< 64))
        (bucketFromLimbs [6671848439593828593, 4631107795495647762, 263858065113088, 18713642478881, 10498138589948805184, 3530839639915003832, 1387410157574569969, 18293866868882072112, 0])
        (bucketFromLimbs [11328870311735787761, 13681935671642274086, 144396666271660990, 2315167009551155201, 18295873490452480, 18296152659066881, 16239700705466646529, 19421923716947872, 35]))
      (.split (1081137174141669649 ||| (15763656 <<< 64))
        (bucketFromLimbs [6718028722533499121, 45317473871608105, 280787786137600, 1378382961199615681, 2459284396650271521, 13547034657903607808, 2594959475804930048, 307661534119919616, 0])
        (bucketFromLimbs [7197099132895035633, 135670942075611285, 18295877240283555, 294704300620316801, 18014399150631501, 265260984431039, 246302988501538, 6918617448554643461, 16141712654436794368, 5403686762431119360, 3971381095])))
    (.split (1081128068238479633 ||| (15764104 <<< 64))
      (.split (1080939020689543441 ||| (15764104 <<< 64))
        (bucketFromLimbs [2706518844187017457, 40532396729641379, 15854454951912522235, 16141712654436794368, 13278226374046580736, 16294870221808745473, 14103586282575814658, 214307380679454, 105490568777713, 246359665947729])
        (bucketFromLimbs [13395467287356178673, 1149825283690977474, 11222407321918712745, 4900197872172873658, 966367659009, 283678294933793, 9900050677760, 194616531812416]))
      (.split (1081132484609904913 ||| (15764104 <<< 64))
        (bucketFromLimbs [7465071007334334705, 9851627974067237, 153685337286312005, 63331872945651715, 144396663071506432, 937044495415902209, 21032775778304, 572596769])
        (bucketFromLimbs [7772441681902371057, 163536964184590445, 144396664235706569, 163255486525801473, 144396666240548935, 14918173799285761, 19140299564860585, 18014401663908935, 264968917741947, 7215791242115227619, 0]))))
  (.split (1081132483464859921 ||| (15772296 <<< 64))
    (.split (5711970602878701841 ||| (15764104 <<< 64))
      (.split (5711954110455943441 ||| (15764104 <<< 64))
        (bucketFromLimbs [14574601299493060849, 2315413161643123923, 30710760762416, 35120750858225, 246298121003010, 1241245548769, 937030197469839873, 3329])
        (bucketFromLimbs [2767324311130407153, 2459246875782291154, 792927108316799521, 12880493666744926208, 9851920539910144, 153971506695831552, 307661534119919616, 144401065427664896, 322298679588880384, 0]))
      (.split (1081127793360572689 ||| (15764168 <<< 64))
        (bucketFromLimbs [3867328520115650801, 9190157993547799354, 139936192950103, 8179596820094722356, 1081178375441154048, 17654156994552070144, 70648995053568, 122828006141943, 1157183624405386308, 4729654519351214080, 4226621973])
        (bucketFromLimbs [2875130326726410481, 1682938889446030769, 2585050710602620196, 8974760145221648384, 15659867364453841924, 4387581746993, 246302988501538, 4323939726907752517, 16141712654436794368, 5265209045379186688, 307370674632754992, 3221537863])))
    (.split (1081141864818479377 ||| (15772330 <<< 64))
      (.split (1081106679301345553 ||| (15772330 <<< 64))
        (bucketFromLimbs [3790837403673624817, 19140298665565735, 4631107794974850119, 53883087204745, 16497472769793, 296361721925, 11921398443056168994, 4920539131022450018, 14756119242222862341, 4920539131022475260, 5])
        (bucketFromLimbs [3381854846630822129, 4900197872852848061, 729876713533621473, 12754389028858494976, 289646585850429440, 1081145385560375296, 1378403993406934561, 37525701853184]))
      (.split (5711963491557904657 ||| (15772330 <<< 64))
        (bucketFromLimbs [3886539479873028337, 19140298676707263, 18014401663908935, 273765279201659, 16142289725527572484, 300246274539520, 6981072009539158016, 15535148433408, 2459246871841936161, 8737])
        (bucketFromLimbs [17274404462258946289, 307370675973774731, 197313961711155527, 19421773438977401, 4631107791824945289, 140436579922177, 215524819010628, 4323939726907752517, 70648995053568, 9288893993120235584, 63739]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d5_11 : LayerTable := .split (17908563983809319409 ||| (33558272 <<< 64))
  (.split (5711954110776807697 ||| (15894664 <<< 64))
    (.split (1081137173602701585 ||| (15781068 <<< 64))
      (.split (1081127793933095185 ||| (15780040 <<< 64))
        (bucketFromLimbs [3517245684823425265, 307370674716218111, 4631107795041961031, 65978084211849, 17068900016094190991, 16294870221808737061, 13585460416036790274, 153685338290763845, 18014402267767331, 16139315634202853563, 0])
        (bucketFromLimbs [15941963719005438193, 126382268233824554, 4603738240655771461, 153971506695831552, 7685050584101289984, 2459809823798502941, 7378866514470052389, 2459809825769320172, 4458282156120285733, 144396664124177341, 1]))
      (.split (9982492457110016273 ||| (15781068 <<< 64))
        (bucketFromLimbs [18283290236257566961, 9851628083894790, 63331869762191429, 15535148433408, 2459246871841936161, 13739145753320759841, 153685337754016361, 4270819825389068835, 69937829357347])
        (bucketFromLimbs [16515517066279649521, 1153202982411068916, 16141464014449348609, 144115192085729026, 5971242111377828948, 5576955372465422336, 164482443637265, 18159776541436624965, 11472173857711325184, 153685338961547330, 4631107795578708515, 65978084211849])))
    (.split (5711956455256429041 ||| (16812168 <<< 64))
      (.split (1081132484037382417 ||| (16287880 <<< 64))
        (bucketFromLimbs [2061657834290217203, 1688853551446271, 3638023568792197558, 14143277844884677630, 13278089741468745732, 614741351216313341, 4126423160726259855, 74757344903747, 65994257678405, 14338507576727266920, 16294870221808788476, 57346])
        (bucketFromLimbs [1925142728285552889, 153685341512275706, 2251803571970595, 17784116245049612736, 13892831090604811492, 58546799383968908, 283030460388590331, 8974760145221648384, 12072243244658916356, 7320601195414922053, 2381676042491993298, 8974760145221648384, 64516]))
      (.split (5711954110776807697 ||| (32540808 <<< 64))
        (bucketFromLimbs [18363607844137402689, 4631107792842566891, 70668331630797, 14700205705900025448, 13892831090604777405, 49539596979388621, 18020562441141722376, 13892831090604811212, 7379147993674710156, 7204932857187621207, 16141712654436794368, 13278226374046580736, 15361])
        (bucketFromLimbs [2776615184435446257, 4503603335200245, 8803733136223926965, 13892831090604803290, 4126704637783080076, 140728529167173, 215524819010628, 9078026323317427216, 16300955589171792112, 307652153386542711, 211126776958156, 5767809404314387524, 0]))))
  (.split (1081137174714192369 ||| (33589384 <<< 64))
    (.split (1080881777633858033 ||| (33589384 <<< 64))
      (.split (5711963490412859665 ||| (33563378 <<< 64))
        (bucketFromLimbs [11235997891183116801, 13294344626914445644, 1378664438738739194, 7608492533004067581, 8974760145221648384, 11764872570090880004, 307370676715383293, 58546798444464199, 13829662127285701046, 8974760145221648384, 64516])
        (bucketFromLimbs [8019829382731530753, 307370678827114165, 2545378217683109959, 11524177321818264512, 7677058549612675072, 10050355418330333185, 116554079040755, 2382749063538608264, 11168640679830355968, 1148699380811500470, 18014400119140321, 3154164799]))
      (.split (1081128068238479857 ||| (33589384 <<< 64))
        (bucketFromLimbs [13296390981827625473, 306526253393498578, 3146063359636407361, 4015693258100317109, 4900272640641506301, 144396663086186496, 648809721217679361, 12754389028858494976, 0])
        (bucketFromLimbs [7365994701805781505, 9851627973017973, 153685337286312005, 144396666238320643, 4328587264, 3837348357714545921, 13816764380819240257, 5244725736425700800, 18053])))
    (.split (5711963490412859889 ||| (33589384 <<< 64))
      (.split (5711954110204285425 ||| (33589384 <<< 64))
        (bucketFromLimbs [8143991537434034689, 159033364665750221, 19140299598416041, 18014401663908935, 264968917741947, 7215791242115227619, 13836399764482293760, 7492982833990991872, 3450056317304052718, 13835867304430149617, 57345])
        (bucketFromLimbs [2667966530625143297, 144396666773895681, 937044495415902209, 58554182598656, 144115188260473601, 9851627183846591, 153966812263022661, 307652149580596293, 71633033]))
      (.split (17294091142250303985 ||| (33589384 <<< 64))
        (bucketFromLimbs [3749111916170772993, 19421777332410370, 9046042801531584649, 137737069029719, 8323718605341008692, 1081178375441154048, 17654156994552070144, 70648995053568, 225137215474432, 179170062279927])
        (bucketFromLimbs [2600593964223169025, 1081145388227696672, 18014398794899459, 16927625905879325626, 756893913280741376, 307370675742526273, 4631107795041961031, 65978084211849, 6437285806813823557, 13529939189117749897, 17831477335685263105, 12099107487744]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d5_12 : LayerTable := .split (14757433962029584657 ||| (49318024 <<< 64))
  (.split (1081127794690167057 ||| (49318024 <<< 64))
    (.split (5711954110204285201 ||| (46172296 <<< 64))
      (.split (1081132483464860145 ||| (35686536 <<< 64))
        (bucketFromLimbs [7534879773732176387, 1081145388226855367, 13585460416036736769, 1081145386300713285, 4630052539830636289, 5911021755760640, 194350236106772, 4633008654160494621, 307370674636817408, 3221537863])
        (bucketFromLimbs [2758039897572573729, 9007202944613025, 13441529040391346952, 13892831090604794350, 4126704634633240781, 70083829146437, 7320601195368759361, 11362259153007156434, 13892972413286940672, 180144539145617477, 13788968397300810939, 13892972413286940672, 16453]))
      (.split (1080939020689543441 ||| (49318024 <<< 64))
        (bucketFromLimbs [6753896026906624753, 11582695293436438944, 251775923249720, 13836404454729712709, 6924306765278609408, 13059590916736569355, 17909197533289166974, 56598524421054, 4997795031420909893, 8061742335731454987, 1468231001019801585, 57360])
        (bucketFromLimbs [13971941233933353713, 1149825283690977986, 11222407321918712745, 4900197872172873658, 966367659009, 966367641889, 648799825598349824, 2305])))
    (.split (1099142191870054673 ||| (49318024 <<< 64))
      (.split (1081132483498414353 ||| (49318024 <<< 64))
        (bucketFromLimbs [7915444164345135857, 126382267157855845, 9851625359361985, 153685337286312005, 63331872945651715, 63331869778837504, 280512937590784])
        (bucketFromLimbs [8204800440403690225, 1378382963885888877, 2459284396650271521, 13673139295790039040, 5081547782721175552, 13836399764482293760, 5077044045653803008, 13548160592170450944, 16300762886878265344, 61692]))
      (.split (5711954110776807697 ||| (49318024 <<< 64))
        (bucketFromLimbs [4500378932716700401, 1148699383645933263, 16141464014985179105, 63331873518108674, 63331869778837504, 280512937590784, 1378382961170255105, 4897])
        (bucketFromLimbs [3343798257707582193, 792915009932837619, 13024130846402022145, 19421923716936384, 307654498891857955, 615027518512038435, 932533714603213893, 38562368162104953, 7590673728615219269, 2101700882]))))
  (.split (1081137173569147377 ||| (71311906 <<< 64))
    (.split (5711954110455943441 ||| (49449096 <<< 64))
      (.split (1081127794505617681 ||| (49318536 <<< 64))
        (bucketFromLimbs [2354027502520500977, 1081145389235130436, 3837348357748104705, 4629981896024009280, 2282392586561798209, 1771326718544474038, 18014398778909792, 18153203147691203514, 756893913280741376, 1174489921])
        (bucketFromLimbs [9069500364985402097, 4631107794536124013, 65978084211849, 6437285806813823557, 13529939189117749897, 17831477335685263105, 12099107487744, 199031892935748, 4631107792072150785, 49485158136969, 251727617]))
      (.split (5711954110204285201 ||| (66095240 <<< 64))
        (bucketFromLimbs [3349427843141796595, 4222125374262781, 3781123454951424070, 14143277844884665770, 13585460416036782084, 18295874492938309, 4644127881062711616, 13892831090604818428, 49821071956099277, 9719970946522743664, 14143277844884620237, 13585460416036782084, 1006745669])
        (bucketFromLimbs [1439598301244621825, 2392255829211224272, 283698309588075653, 8974760145221648384, 14049824355865656324, 4318702093331, 18159776541436624965, 11120889513350004736, 4631107793499000066, 277096199667917, 1910832283471118400, 2392255828675154173, 18442911901071279305, 0])))
    (.split (18216210200859185649 ||| (251719680 <<< 64))
      (.split (17908563983236796913 ||| (251678532 <<< 64))
        (bucketFromLimbs [2430190400799179841, 7320601195362172715, 6922465346752517724, 2702461871599976448, 79170591860097, 18159776541436624965, 274695096073453568, 130847040134506, 4679577838233781862, 141748666368, 17166613738103505089, 0])
        (bucketFromLimbs [9036978017939164929, 15599624686898497309, 11582976769966907382, 15885796489840721040, 8610986902589669376, 9289640599109873, 1170372953175556096, 10293177458903543356, 922116718103419004, 3221538955]))
      (.split (17908601503783916017 ||| (251720772 <<< 64))
        (bucketFromLimbs [3207784626276339458, 4918212269407224215, 13294344625306424643, 153966815070674938, 17832263093901918754, 3692981067832492032, 9289640599109873, 1170372953175556096, 3684826445248523836, 4355])
        (bucketFromLimbs [3741752041635778306, 307370674710313751, 9832426623700965523, 141748666368, 17166613738103505089, 6199092201163653120, 828928696839, 1233704823480852803, 3438936090]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d5_13 : LayerTable := .split (10991109996977132017 ||| (572657408 <<< 64))
  (.split (5711970894936478193 ||| (570460296 <<< 64))
    (.split (5711963490985382161 ||| (537395440 <<< 64))
      (.split (18216210200859185649 ||| (251721864 <<< 64))
        (bucketFromLimbs [6435207195025936130, 4918212269550363029, 153685337569449283, 246172457746981, 54324670507319521, 261941737947136, 18705440514593, 219329483692157])
        (bucketFromLimbs [8279450002922868482, 1224979099341700967, 7307856845461281056, 4937389069408694901, 4328892663392, 18159776541436624965, 4905478802442813440, 4631107791886321332, 277096199667917, 937481363753756056, 13892831090604794893, 2251804041837708, 1203262790008731789, 40982]))
      (.split (1081132484037382417 ||| (552634504 <<< 64))
        (bucketFromLimbs [4160162006880755777, 18295875027356460, 5008287013728747841, 13892831090604786817, 18295877714345100, 4409935340265734256, 234469553248190252, 897702757601, 18230851250451120177, 4631107792955064817, 277096199667917, 1171673904550733416, 16294870221808755709, 57346])
        (bucketFromLimbs [6514662255676432626, 153685337753761491, 76842672400294435, 9547710038955197776, 14143277844884620235, 6465210546932203524, 13566812694534704893, 12792826881619573764, 1081145386367820357, 19421773644766721, 4522121])))
    (.split (1153194768752120305 ||| (572657408 <<< 64))
      (.split (1081137174714192145 ||| (572655856 <<< 64))
        (bucketFromLimbs [10124778163576513059, 4631107794001205454, 277096199667917, 9222784887499864389, 14124634538680516608, 13117185496252940288, 4631107795141059950, 277096199667917, 8934565506816753733, 13836399764482293760, 9820524730425278464, 3356282606])
        (bucketFromLimbs [8164964954216866339, 4631107794035060058, 136330650433605, 211126705390660, 11524332980767426064, 148901022889183980, 4900197869556925009, 13564560877541147873, 11524430040183913248, 6917810506458760175, 1610727425]))
      (.split (5711857937296593393 ||| (572657408 <<< 64))
        (bucketFromLimbs [8710420831633416739, 6899796108070570252, 18295875092725633, 75321999163585, 13483984538006716481, 13510798896857088, 250209842995343, 105560632549377, 2239233045839683123, 6639713664253493248, 31714])
        (bucketFromLimbs [10786086600605180451, 3837348360079070362, 792927108316804417, 18428359131275460608, 13835445087670130112, 108368420084408321, 4234791024620274049, 139663554490445, 1190966858069903616, 1225917270971187200, 0]))))
  (.split (17908639024618222579 ||| (572657408 <<< 64))
    (.split (17601360953554702833 ||| (572657408 <<< 64))
      (.split (17293990553864573425 ||| (572657408 <<< 64))
        (bucketFromLimbs [6179266221778477603, 18014401604381167, 57747316286465, 2197058430916179718, 17897982360607260672, 9818203708608000117, 18296152659084289, 1135017028608458752, 13547034657903607808, 0])
        (bucketFromLimbs [8640016645385691683, 5692831404710012945, 12771927343123943169, 36310551168594176, 18295873486258241, 49821070882046081, 75528171225553, 86416764985344307, 6461554868374077440, 12139901920307334627, 4096]))
      (.split (17908563983993868785 ||| (572657408 <<< 64))
        (bucketFromLimbs [2662337255085777443, 6899796107601179931, 3837348359354568321, 1460015394302473537, 3940649870891964, 4222127804824589, 18194843361330855951, 78572976078848, 185273099])
        (bucketFromLimbs [11026089398875529763, 2846556439617248566, 5792473760476964737, 14761955213719916594, 6611019000094706896, 2027241335559310591, 67272583858415106, 15466413228032, 604307971])))
    (.split (17908639025662464497 ||| (572657408 <<< 64))
      (.split (17908639024632928665 ||| (572657408 <<< 64))
        (bucketFromLimbs [15944020191964111395, 59391222519392773, 14375255539937, 21178483736801, 37396280246465, 74332998991883])
        (bucketFromLimbs [15944020191964111395, 6339097950935214808, 75153818892828672, 204632308075003904, 41094519586816, 743375414076973777, 2641]))
      (.split (17908651119246119409 ||| (572657408 <<< 64))
        (bucketFromLimbs [15944020191964111395, 3096228321668667, 1229782937960972299, 37525701853184, 2540311665958798401, 72903131364598593, 3569172283392, 43715028650752])
        (bucketFromLimbs [10502264471511966243, 13792274738954729, 122441616017409185, 153685337312527205, 9288677415108611, 16497221107712, 159033362734986561, 19140298453353577, 3154426951]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d5_14 : LayerTable := .split (17908563982964318197 ||| (572673860 <<< 64))
  (.split (9838377269034160625 ||| (572671556 <<< 64))
    (.split (1081137174898741521 ||| (572662514 <<< 64))
      (.split (18215934657532393881 ||| (572657408 <<< 64))
        (bucketFromLimbs [10988934706244690467, 19140300554703786, 18014401663908935, 631397155073, 13792274143186963, 259402754620751, 11574571971135734740, 6890788904859926528, 0])
        (bucketFromLimbs [11947924637707215395, 18058590081797254947, 18014398521205590, 17389196784021664819, 2996056060689121280, 1221337597737963551, 5911648778170007552, 6917810506728339038, 4900197870025669633, 729876713533621473, 0]))
      (.split (9838129880079733009 ||| (572662514 <<< 64))
        (bucketFromLimbs [5534906495035908643, 18295875063141654, 4299227265, 16142027017553788933, 6981072009539158016, 15535148433408, 2459246871841936161, 792927108316799521, 15977296217734643712, 21692])
        (bucketFromLimbs [16113714174070039075, 3478186288320762462, 1153202983811689544, 11510637697605636097, 19140302425919162, 4629981895135117383, 17832860549801590849, 138332981663383, 11221784994051790627, 7211241061962798814, 2147576458])))
    (.split (17294095833247977969 ||| (572673860 <<< 64))
      (.split (1220748762017632529 ||| (572673860 <<< 64))
        (bucketFromLimbs [16983571861041127971, 307370677855365531, 14123376681616658635, 1499994380168134656, 4503599693500113, 175991656783919, 105560632549377, 36311925583315073, 4706157496307286016, 13835445087670149008, 24577])
        (bucketFromLimbs [1827021504990224931, 2266155040918259899, 34580364484183, 2315800630513836067, 4255376652688687104, 11405708305079738761, 2320479708518385088, 193745842759713, 17595012585594, 122053558624257, 893465921]))
      (.split (17908563982949626867 ||| (572673860 <<< 64))
        (bucketFromLimbs [17978794600591139363, 67835472527882274, 195372484854480, 86416764985344307, 461344526316011520, 1460015394302460451, 4222124847602620, 4222124651774207, 1013606857312305391, 39603927187456])
        (bucketFromLimbs [1918123284666393123, 59391222452576917, 14375255539937, 21178483736801, 37396280246465, 691489737057]))))
  (.split (1080863979091595761 ||| (572688520 <<< 64))
    (.split (17908651119246119409 ||| (572673860 <<< 64))
      (.split (17908563983809319409 ||| (572673860 <<< 64))
        (bucketFromLimbs [1918123284666393123, 27303073102357352, 477100087000498176, 27303072758431744, 44212665843712, 572596769])
        (bucketFromLimbs [1918404759643103779, 434315892474454214, 3691600648056342023, 113805484949504, 1080863910585893123, 1378382961740627455, 2459246871841941057, 792915009966523457, 184620545]))
      (.split (5711963490412859889 ||| (572679782 <<< 64))
        (bucketFromLimbs [1408090631161651747, 122441616830612314, 153966812289237861, 159033361877369925, 19421773430064233, 19421773397557385, 19421773397557385, 1666894812085026953, 7680561122510598909, 8974760145221648384, 64516])
        (bucketFromLimbs [13086201010248426020, 4222128340339245, 17041904264537964559, 4779445104588947456, 3096271988479222, 171470595751936, 285697101362298895, 1015])))
    (.split (1080881842343711217 ||| (572688520 <<< 64))
      (.split (1080881504085545457 ||| (572688520 <<< 64))
        (bucketFromLimbs [13086201010248426020, 18014401730440764, 18295877714115647, 387591803139784769, 4161904467526026417, 17654359432647153937, 932541857877000192, 74772226572288, 184617729])
        (bucketFromLimbs [14234900390204613156, 4503600431394334, 4785074605129759, 9007203282448417, 1081145388697697279, 90354846208626433, 57179772092416, 206453638365188, 18752114065420]))
      (.split (1080898270308274673 ||| (572688520 <<< 64))
        (bucketFromLimbs [14270929187223577124, 18014399053455134, 63331872899382335, 6021687227240742912, 17361640579448963072, 13547034657903607808, 216460858505625600, 5692930089616998400, 13547034657903607808, 0])
        (bucketFromLimbs [15545447881769427492, 995576996419023485, 18014400083487649, 135952416905411647, 1309703067811399685, 4222128373100555, 14355442855575567, 248416641810432, 1089]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d5_15 : LayerTable := .split (1081129993528873457 ||| (572688520 <<< 64))
  (.split (1081127793364767217 ||| (572688520 <<< 64))
    (.split (1080956561856074225 ||| (572688520 <<< 64))
      (.split (1080939020760846833 ||| (572688520 <<< 64))
        (bucketFromLimbs [18004131803337007652, 306526249780286559, 18295873524006912, 93459601817600, 18295876098431923, 292456963273392193, 0])
        (bucketFromLimbs [18053952874214793764, 739997713854920734, 3377700358402121, 18295877496734201, 264711150895104, 49821070949155905, 307370675921834337, 1081145388767167559, 3841]))
      (.split (1080991745976504817 ||| (572688520 <<< 64))
        (bucketFromLimbs [707494488762163748, 3765290764262748774, 1153220576064582721, 13604737680960847872, 17254398372810653696, 36311375810723840, 720879410051350528, 18116858252983336960, 1843422954635198464, 0])
        (bucketFromLimbs [5012091307598225956, 18014401192549919, 597008428757466175, 18014399793550545, 4286582423480745023, 615022825110861561, 1384012460629496081, 2251800140129947, 1970354901811194, 0])))
    (.split (1081127794690167281 ||| (572688520 <<< 64))
      (.split (1081127794505617873 ||| (572688520 <<< 64))
        (bucketFromLimbs [11929620335239307812, 9288677390604959, 554059235328, 792915009444315905, 72340172821236481, 52781658472448, 562950020465663, 65506])
        (bucketFromLimbs [11929901810216018468, 2533279084060192, 432627039237373952, 273228647890944, 72339069023092865, 432633640569012481, 3302880247808]))
      (.split (1081128068490138097 ||| (572688520 <<< 64))
        (bucketFromLimbs [11929901810216018468, 1153202979850759713, 16141745498015928321, 1407387768512514, 2533296265232387, 13792381233004549, 13546546341592694809, 18296152659114976, 16222339006464])
        (bucketFromLimbs [11947916208725500452, 1125899909799585, 17169976729582535, 18014399658542265, 9288677383519295, 281337550340096, 75459421339713, 206711344267328, 75871767560385]))))
  (.split (1081137448447054321 ||| (572688520 <<< 64))
    (.split (1081132483733295601 ||| (572688520 <<< 64))
      (.split (1081132483464860153 ||| (572688520 <<< 64))
        (bucketFromLimbs [12083305672523325988, 5692831407161663075, 17922921195045408513, 13564560877541193438, 562971428305920, 18439425750084943870, 2533274792558592, 0])
        (bucketFromLimbs [12236991009807344164, 432627042458067559, 272953765789696, 36310271999934529, 72340172821233793, 2203351842816, 576742227347309569, 2049]))
      (.split (1081132531009541631 ||| (572688520 <<< 64))
        (bucketFromLimbs [12236991009807344164, 1135188584566944423, 2306159672857464769, 16772103208960, 194350235713538, 30065623047, 18777883738116, 4900197869570556115, 0])
        (bucketFromLimbs [12240368709527872036, 32932572632463311, 36310274867047321, 72339069023092993, 9851624201716225, 115686216575435909, 38280596859585333, 5692831407136095503, 12771927343123943169, 45312])))
    (.split (1082258383371702769 ||| (572688520 <<< 64))
      (.split (1081144433208922609 ||| (572688520 <<< 64))
        (bucketFromLimbs [12698328496636109348, 115404740629050229, 38562074986200819, 9288674238333201, 16497221107712, 158751887758275905, 5692831407164145767, 17672969508760866561, 62754])
        (bucketFromLimbs [13028498644317708836, 1407378288080991, 1081145385545957385, 3837406910785523457, 12099107487744, 269676525846596, 206728524660804, 3781093725992648708, 13836399764482293760, 0]))
      (.split (1099142192125907441 ||| (572688520 <<< 64))
        (bucketFromLimbs [11936657244016812580, 307370678862224952, 15762601917334599, 277089953320050, 73045967089, 35051999923969, 246298121003010, 1063130987040407617, 18296152659070657, 0])
        (bucketFromLimbs [11983945280622371364, 18014398512439009, 135952416905411647, 153966812292383685, 307652149580596293, 466404036481190025, 18295873594789105, 1125899911102593, 264728388301003, 4935176585737470013, 0]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d5_16 : LayerTable := .split (5711954110237839857 ||| (572688520 <<< 64))
  (.split (5711707819599663601 ||| (572688520 <<< 64))
    (.split (2233785480746308081 ||| (572688520 <<< 64))
      (.split (1148686478127075825 ||| (572688520 <<< 64))
        (bucketFromLimbs [12345077950620049956, 18014401738105831, 276926475795579, 18437737699088531489, 282303918047232, 5643573076893368320, 13852791253692862353, 578998446615215904, 1253])
        (bucketFromLimbs [13213147259832050212, 4900197872961387247, 13566812694534702305, 2299650628445584388, 4631107793498964966, 18014402737617992, 211366090096827, 4886763834654654641, 18159705878478258176, 12683767100885434368, 62459]))
      (.split (5711690292138209839 ||| (572688520 <<< 64))
        (bucketFromLimbs [3016451314905719332, 1942740290078884734, 18014398676477161, 195770302570890, 5976736733011980226, 13836399764482293760, 17886042050340585472, 1159958396204547068, 4222125187870746, 16294307001272369167, 0])
        (bucketFromLimbs [8532288027143643684, 468655836298792107, 16001289476051632128, 310471636660842674, 18208332152816271360, 2094523480250777600, 264986028802048, 18627573121265])))
    (.split (5711765337604559345 ||| (572688520 <<< 64))
      (.split (5711708369355477489 ||| (572688520 <<< 64))
        (bucketFromLimbs [9680987407099830820, 72339069735070122, 3765348217235964161, 12099107487744, 213106644942863, 262851715334161, 141738180641, 279181328449])
        (bucketFromLimbs [9748541401510388260, 4503600365628554, 18295877528514591, 991073393002479745, 229683581226654593, 995576996705662559, 153966812760976289, 1310266016623952965, 306526249674544221, 1089]))
      (.split (5711954110204285393 ||| (572688520 <<< 64))
        (bucketFromLimbs [14243133829626143268, 16005230127239686956, 1252282931594981568, 615027518512042161, 1585560642733999173, 7023698682167954177, 1229773557752410301, 12604264159329126537, 18439425750084900723, 0])
        (bucketFromLimbs [7375988827111236132, 2533279017245356, 432627039237373952, 272953765789696, 36310271999934529, 18296152659067009, 828941336576]))))
  (.split (5711970748907590129 ||| (572688520 <<< 64))
    (.split (5711956309227540977 ||| (572688520 <<< 64))
      (.split (5711954127384154609 ||| (572688520 <<< 64))
        (bucketFromLimbs [7375988827111236132, 288511855422381740, 576751027668124673, 17596749512704, 1099159784592056321, 12737024179723833153, 1407387768500418, 3])
        (bucketFromLimbs [7378240626924921380, 2251804041059004, 59391220372738335, 17167440377574064353, 18296015220174369, 36310551168548897, 72339623065419841, 36310551168548993, 108368694962290753, 193]))
      (.split (5711962906297307633 ||| (572688520 <<< 64))
        (bucketFromLimbs [7529674164395254308, 3837348357715766769, 792927108316804417, 12870923225476759552, 1100302765051412480, 58554182598656, 153685337468635905, 115686218429281539, 26936117])
        (bucketFromLimbs [7990730176247308836, 3837348357823118013, 792927108316804417, 12890064108013092864, 153971506695831552, 1239918614139961344, 58554182598656, 9570149392780033, 2967646467])))
    (.split (14757204163847721457 ||| (572688520 <<< 64))
      (.split (5747982907223249393 ||| (572688520 <<< 64))
        (bucketFromLimbs [8475993036096479780, 1081145385733699893, 3837406910785523457, 12099107487744, 194487678861346, 150328377379, 296361721925, 17310957907802259464, 101614017083670528, 121])
        (bucketFromLimbs [7524608370728706596, 1100004210258340861, 310748377510104903, 39635239972010, 70667253399621, 13604657144984636160, 12605716924236955648, 14431508221036355189, 15169879757111215108, 1153202981076790850, 69633]))
      (.split (17293897675451732465 ||| (572688520 <<< 64))
        (bucketFromLimbs [17147249200303972900, 216172784655089735, 268284779821567, 2320479709080666177, 264107213811881, 2229844766575902725, 18014398844777197, 2670634582184868927, 18295874358761745, 65])
        (bucketFromLimbs [12097063874406654500, 63331870212771170, 45317472313999360, 12686374103116283904, 17221077482329735168, 13836395366368673792, 70648995053568, 14177558195304924228, 0]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d5_17 : LayerTable := .split (5711963490412859889 ||| (572697258 <<< 64))
  (.split (1081130138412716529 ||| (572688584 <<< 64))
    (.split (18393826842813472753 ||| (572688520 <<< 64))
      (.split (18374703038101131761 ||| (572688520 <<< 64))
        (bucketFromLimbs [8389198696301470244, 63331873501338028, 17298060087183671296, 18296427541233664, 17204259113027108864, 19422361808076800, 7063932286709530624, 2162025793083952071, 3841])
        (bucketFromLimbs [14547038564370620964, 208010008040595840, 966367645699, 792633535211978079, 12679603279320242113, 19140301334797802, 1163975983509, 63331870028530403, 0]))
      (.split (1081127793360572817 ||| (572688584 <<< 64))
        (bucketFromLimbs [9686247483612078628, 45317471708044461, 263170855665664, 229535396204288, 70650073006145, 8119956516015439936, 135390498884984762, 3314947297690779665, 13835867304430149601, 57249])
        (bucketFromLimbs [12037707825812021796, 9288677382216415, 279177134080, 18295877770674240, 1090168257136033857, 58554182598656, 206711344267328, 2074532446691])))
    (.split (1117161280483823889 ||| (572688632 <<< 64))
      (.split (1148681788022788369 ||| (572688584 <<< 64))
        (bucketFromLimbs [12345078500380058148, 307652152769176423, 18295873557825673, 448389637904334977, 18014398613884017, 265260984431039, 18401708902082216001, 54325499438104576, 40814082076442689, 254873489])
        (bucketFromLimbs [13321234750404764196, 4563553800815442863, 54106387230461, 4662140767714345008, 4900272640641515468, 13836399764482293760, 5252688416885506048, 13836399764482293760, 3182343665653645312, 14143277844884633365, 49156]))
      (.split (5711954110204285425 ||| (572688840 <<< 64))
        (bucketFromLimbs [12280903854960615972, 4577064599445888479, 70393424363149, 9797098342537, 17805245490518229120, 4689304371057393664, 307370674650711092, 4631107795041961031, 65978084211849, 4626112383016435776, 13892831090604818428, 1078313165])
        (bucketFromLimbs [12794601734797730340, 307370674600355361, 4631107795041961031, 65978084211849, 18119374602122305025, 14143277844884627965, 13585460416036782084, 153685338290763845, 1055985313925023811, 13836399764482293760, 13278226374046580736, 15361]))))
  (.split (1081128617994293521 ||| (585271432 <<< 64))
    (.split (1081127794505617905 ||| (573737096 <<< 64))
      (.split (1081137174714192369 ||| (572705996 <<< 64))
        (bucketFromLimbs [2707374212250083876, 307370675640540706, 4631107795041961031, 65978084211849, 4626112383016435776, 1157429523755614204, 189718924869791, 105423193595905, 3837348357750198017, 13633])
        (bucketFromLimbs [5320043706567107108, 4631107791998353478, 68323207921323, 11328997074177753092, 307370677641699686, 4631107795041961031, 65978084211849, 4565453628949921797, 307370674635244424, 4631107795041961031, 65978084211849, 4576712799818350601, 67470236]))
      (.split (1081127793360572913 ||| (576882888 <<< 64))
        (bucketFromLimbs [12282027693281059380, 4631107795041706679, 65978084211849, 4689304508502638641, 4900197872779935843, 13564560877541147649, 578998446615215104, 18193135394571158533, 4613093397538601015, 70393441140749, 4626112383016435776, 49148])
        (bucketFromLimbs [12290195278005740196, 307370674575188129, 4631107795041961031, 65978084211849, 4626112383016435776, 9761270992226795292, 8993108265658483943, 1138562541917110272, 54324672718966767, 4864243293866688513, 13583064554442588160, 0])))
    (.split (1099151572078629137 ||| (586288896 <<< 64))
      (.split (1081144287180034321 ||| (586188936 <<< 64))
        (bucketFromLimbs [12777431211491926756, 615022827330922023, 54043195671646481, 268233200891251, 4577274112288571269, 4662281948654206976, 4901605247660343347, 5516101551206371347, 17256030155433705472, 272138294877802, 211126705390660, 86850038991549])
        (bucketFromLimbs [13609471843948634866, 4631107795224034413, 53883087204745, 16497472769793, 296361721925, 3843467871988416514, 4631107793913017315, 277096199667917, 8934565506816753733, 13836399764482293760, 12495689847219945472, 2331812782]))
      (.split (5711963490985382161 ||| (586288896 <<< 64))
        (bucketFromLimbs [16128139482892083955, 4503602039902190, 175991656783919, 105560632549377, 2243739737890692899, 175924544812417024, 18299567097937658065, 6917810504682592693, 1081145387171037185, 1378403993406934561, 0])
        (bucketFromLimbs [11371844960740188915, 792915012868902379, 12609521504242109185, 6917810504056504254, 4270819823241510913, 140213335470541, 1190966858069903616, 10988349045092581376, 15944362850857058304, 12421526129951658753, 4101341347]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d5_18 : LayerTable := .split (5711963490412859665 ||| (586303488 <<< 64))
  (.split (17908639024618248601 ||| (586288896 <<< 64))
    (.split (17908563923679777041 ||| (586288896 <<< 64))
      (.split (17361649827658535185 ||| (586288896 <<< 64))
        (bucketFromLimbs [2307964502902907635, 6917810502883946529, 4900197870025669633, 729876713533621473, 12754389028858494976, 18296427541233664, 36310551168548865, 130886624379666497, 1152468433])
        (bucketFromLimbs [9686551887448187635, 58828272045127303, 897689125489, 5553878680880218450, 1153106744809488384, 6981072009539158016, 15535148433408, 2459246871841936161, 1460015394302468641, 196942780]))
      (.split (17908639024348598545 ||| (586288896 <<< 64))
        (bucketFromLimbs [11611284809057116915, 1207809126070736068, 5149359522376121473, 1009318035456, 9043509526906604289, 2846599874479160705, 7638238004884013056, 16640831616511442944, 0])
        (bucketFromLimbs [16529497077122409203, 144959615403781125, 906238099985, 22140556414241, 36709085479105, 75020193759243])))
    (.split (17908839527436194065 ||| (586288896 <<< 64))
      (.split (17908639025662464273 ||| (586288896 <<< 64))
        (bucketFromLimbs [16529497077122409203, 540150482202422792, 231653905850368000, 41094534266880, 2450239672279957713, 743386756501479937, 0])
        (bucketFromLimbs [16529497077122409203, 40813875486770021, 2418751381528641681, 75047108673536, 306526250229375809, 8408981890333148225, 4945234076282961977, 244603623072351345, 435]))
      (.split (17908844878965444881 ||| (586288896 <<< 64))
        (bucketFromLimbs [11246211768558363379, 131167341208080030, 63331872940408675, 15535148433408, 2459246871841936161, 317787675362861601, 13566812694534685237, 4956493161250733060, 17541])
        (bucketFromLimbs [11593270414842602227, 31525198388384769, 278661694488143, 11574571009063060436, 18058590082436235264, 22799473131578422, 18014398514790561, 17366678098684802099, 15930884216592662528, 1792151178849983826, 1792260550562243449, 0]))))
  (.split (17908563982949677465 ||| (586305348 <<< 64))
    (.split (17294095833432527121 ||| (586305348 <<< 64))
      (.split (8067909045481050385 ||| (586305348 <<< 64))
        (bucketFromLimbs [5520460467786556147, 216454259370163694, 284024542661250289, 4625091466057744384, 13835445087670149136, 6906023682133483521, 2306687434679869399, 35198868086791, 2266258766835425139, 121880524646055936, 145])
        (bucketFromLimbs [16156428462159176435, 4631107792011889545, 70668331630797, 12697327551100559412, 1153106744809488384, 6981072009539158016, 15535148433408, 2459246871841936161, 792927108316799521, 0]))
      (.split (17908563982949618161 ||| (586305348 <<< 64))
        (bucketFromLimbs [320471905335386867, 86412819675852738, 1318615188375, 58830954528047313, 285701460775337984, 1460015394302460243, 4222124847602620, 1013591391151784205, 148902474588098065, 13828096])
        (bucketFromLimbs [2503600169824690931, 1451003507542976151, 2405766625958625280, 4198762227760693248, 540150481775296512, 17498112])))
    (.split (1080863975279820623 ||| (586320008 <<< 64))
      (.split (17908839869888532753 ||| (586305348 <<< 64))
        (bucketFromLimbs [2503600169824690931, 58828272784373685, 2400736708141252817, 12099107487744, 7458242458862827841, 132003977301616513, 244603623072336106, 45317819142767027, 81])
        (bucketFromLimbs [2269412993496392435, 159033363866177298, 19421773430064233, 19421773397557385, 19421773397557385, 1707427208731361417, 7721095993114719549, 8974760145221648384, 5045194397805771780, 252431963852836, 641]))
      (.split (1080865009884401937 ||| (586320008 <<< 64))
        (bucketFromLimbs [13671677895406723828, 3096225278677570, 11241437673002369035, 4359458324480, 63331869760618507, 18095740650291986432, 279177134080, 5158345965745])
        (bucketFromLimbs [14752541805975642868, 16374525298821770510, 1000081627340141824, 4900272640641469681, 9775344466199117824, 143452092235776, 4503599711323393, 1048607]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d5_19 : LayerTable := .split (1081127795042488593 ||| (586320008 <<< 64))
  (.split (1080956562176938257 ||| (586320008 <<< 64))
    (.split (1080939016948416335 ||| (586320008 <<< 64))
      (.split (1080916962005946641 ||| (586320008 <<< 64))
        (bucketFromLimbs [14838391673872392948, 63331873448468077, 4909281764054204416, 1009118582363193344, 12912020650862837760, 58830061147586560, 6701754273249689600, 13547034657903607808, 0])
        (bucketFromLimbs [17279905621860623092, 1309703067741890162, 4222128373100555, 16294306039199694863, 153403862378676224, 162411061633417216, 4259840]))
      (.split (1080951111576321871 ||| (586320008 <<< 64))
        (bucketFromLimbs [143146094057431796, 11219311098390633164, 67272583858396083, 3715218079744, 99079952011362529, 3479323478589505488, 79094519995311621, 279172935436])
        (bucketFromLimbs [936061103451349748, 306526249821179022, 5863968950022308929, 14143277844884639921, 966367690756, 9689511090962073513, 1103823437824, 304157217])))
    (.split (1081127793616425233 ||| (586320008 <<< 64))
      (.split (1081031621597925649 ||| (586320008 <<< 64))
        (bucketFromLimbs [1292971373920461556, 1153202981263436470, 12519726588624900097, 1441444355146558656, 186907274390800897, 81346891039701868, 2758750836745044113, 8915187435919382789, 1229773557752422397, 2185])
        (bucketFromLimbs [10516624885751948020, 615022826795083383, 1384012460629496081, 18295873812637353, 36028797029515264, 108369519596076960, 2203351842816, 184617729]))
      (.split (1081127794505618193 ||| (586320008 <<< 64))
        (bucketFromLimbs [12515097220397605620, 2306124487879097903, 287953294926553089, 12885098496, 107374182409, 279172874273, 385])
        (bucketFromLimbs [12515378695374316276, 36028797150896689, 36310826046519424, 1103823437824, 216454257191224833, 966367642369, 1153202979652830465, 4097]))))
  (.split (1081132483469054225 ||| (586320008 <<< 64))
    (.split (1081128894017245457 ||| (586320008 <<< 64))
      (.split (1081128068242673937 ||| (586320008 <<< 64))
        (bucketFromLimbs [12515941645327737588, 844429222879796, 1407374883749893, 7036874418094089, 9007199256379441, 18295876638260223, 18014398520033280, 65376])
        (bucketFromLimbs [12533111618907087604, 1378382964355558767, 2459284396650271521, 13529582676767539200, 75047108673536, 206445048168450, 75304814575677, 206711344267328, 75321994969153]))
      (.split (1081132483464466705 ||| (586320008 <<< 64))
        (bucketFromLimbs [12659493883450172148, 9570149239432753, 4900197872712203331, 729876713533621473, 12744818587590328320, 5044391951915352064, 13547034657903607808, 1688824090722304, 281449207431168])
        (bucketFromLimbs [12822467894965641972, 2533278009583223, 9288674233090048, 108367866037862400, 9007199355469824, 9288815965435936, 0])))
    (.split (1081132530994861407 ||| (586320008 <<< 64))
      (.split (1081132484005925137 ||| (586320008 <<< 64))
        (bucketFromLimbs [12822467894965641972, 36310275223250679, 72340172821233793, 2203351842816, 504684633309381633, 9289778038048737, 17596749512704, 4259905])
        (bucketFromLimbs [12822749369942352628, 1216253378376504728, 369581321640480993, 11137034813440, 562950341465889, 1970327414544803, 1125899907301389, 4918212268351820041, 0]))
      (.split (1081137448447054097 ||| (586320008 <<< 64))
        (bucketFromLimbs [12858496691984605940, 36310275223250807, 72339069023092993, 9851624201716225, 115686216575435909, 38280596859585333, 4900197872718888207, 729876713533621473, 12754389028858494976, 0])
        (bucketFromLimbs [13283805381794407156, 115404740628002693, 38562074986200819, 63331869768876305, 15535148433408, 2459246871841936161, 13864052400244924961, 4963323035424702004, 0]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d5_20 : LayerTable := .split (5711727812957827631 ||| (586320008 <<< 64))
  (.split (1135170988889018641 ||| (586320008 <<< 64))
    (.split (1098895901265432849 ||| (586320008 <<< 64))
      (.split (1081144579237810449 ||| (586320008 <<< 64))
        (bucketFromLimbs [13596242605943235316, 9570149642095409, 8444253414028611, 1407378035489787, 63331869760225289, 15535148433408, 2459246871841936161, 8737])
        (bucketFromLimbs [13615382904359559924, 19140298854714297, 19140302531261831, 1125903061269575, 57694911590464, 211126705390660, 4612033214922883076, 13836399764482293760, 593644409652248576, 3450056317304110083, 8177]))
      (.split (1099142466747961617 ||| (586320008 <<< 64))
        (bucketFromLimbs [12569140690803958516, 18295876638006959, 18014398520033280, 1063147209127690080, 279177134080, 2459246871837741793, 13564560877541138977, 48128])
        (bucketFromLimbs [12722826028087976692, 153966815448326899, 307652149580596293, 466404036481190025, 18295873594789105, 1125899911102593, 264728388301003, 4935176585737470013, 13836399764482293760, 17886042050340585472, 64508])))
    (.split (5711690292123533135 ||| (586320008 <<< 64))
      (.split (2233890160839168273 ||| (586320008 <<< 64))
        (bucketFromLimbs [12718041709398139636, 307370674766032897, 773774714266241095, 19140299489888953, 4503602781797447, 110004915281898, 277095121436741, 17585345801348583168, 1942874615956504576, 0])
        (bucketFromLimbs [7904044524962783988, 307370675639542321, 18014401731019847, 277063914749051, 2307303272594604036, 64425492480, 459648640762315011, 18295873595310080, 0]))
      (.split (5711707819599698329 ||| (586320008 <<< 64))
        (bucketFromLimbs [9118046387278652148, 4222128876531403, 243480532074103023, 18208332152816271360, 2094522518178103296, 264986043482112, 18627573121265, 149159919223009])
        (bucketFromLimbs [10266464292258128628, 1080863914794737338, 72340172821245696, 19933247373312, 792915009966514721, 12880014558814538497, 2017909505496494528, 1684631240306593281, 62800]))))
  (.split (5711954110994911505 ||| (586320008 <<< 64))
    (.split (5711954110204285209 ||| (586320008 <<< 64))
      (.split (5711777432161161489 ||| (586320008 <<< 64))
        (bucketFromLimbs [11577011783822942964, 58828270636954394, 937030197483471265, 153966812747344385, 1310266016623952965, 306526249674544221, 3657497942006170689, 17348110947134215681, 0])
        (bucketFromLimbs [14878431785662227188, 307652151086177979, 792915009465550985, 3511963284603475457, 615022824930500985, 6303069153624920337, 2251801281277667, 1970354901811194, 589824]))
      (.split (5711954110212673809 ||| (586320008 <<< 64))
        (bucketFromLimbs [7961465712269533940, 9288678459350716, 108367866037862400, 414612640699056128, 272816324739072, 18295873488355361, 65])
        (bucketFromLimbs [7961465712269533940, 72339073257217980, 18296152659067137, 1928469741568, 504684633309381633, 9289778038048737, 17596749512704, 253824801])))
    (.split (5711956455828951313 ||| (586320008 <<< 64))
      (.split (5711954144564023569 ||| (586320008 <<< 64))
        (bucketFromLimbs [7961465712269533940, 306526250642562749, 729876713533605153, 1666613337118539776, 648809721217685057, 10422051517442949120, 844446405165056, 1407413538586624, 0])
        (bucketFromLimbs [7965687836920193780, 4785074822229981, 9288678241333023, 18295873488355393, 36310271999934593, 72339069023092993, 9851624201716225, 1081145385562603589, 1378403993406934561, 0]))
      (.split (5711958801638166801 ||| (586320008 <<< 64))
        (bucketFromLimbs [8115151049553552116, 792915010505664321, 12752786898678713089, 252484982549819614, 38562368162103745, 1018111487731826981, 21032775778304, 792915009966514721, 2817])
        (bucketFromLimbs [8422521724121588468, 115686215466331017, 38562071836295989, 1081145385569288465, 1378403993406934561, 37525701853184, 153685337468635905, 153966815261930755, 35849285]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d5_21 : LayerTable := .split (1081137174714192145 ||| (586320120 <<< 64))
  (.split (17294102945898369297 ||| (586320008 <<< 64))
    (.split (5747982907223249169 ||| (586320008 <<< 64))
      (.split (5711970894936478193 ||| (586320008 <<< 64))
        (bucketFromLimbs [9042329622838452980, 1081145385742875837, 1378403993406934561, 37525701853184, 9570149392780033, 9851627152519427, 63331869762191429, 0])
        (bucketFromLimbs [9061469921254777588, 1378382961390767173, 2459284396650271521, 12099107487744, 194487678861346, 150328377379, 296361721925, 17310957907802259464, 101614017083670528, 121]))
      (.split (14757450454704001297 ||| (586320008 <<< 64))
        (bucketFromLimbs [8110085255887004404, 1100004210257293325, 310748377510104903, 39635239972010, 70667253399621, 1964170356114340678, 14124634538680516608, 17168516203485069312, 1153220576064592128, 14916731214999060481, 61185])
        (bucketFromLimbs [17300383819769586420, 4629981894252506967, 8118055211022434369, 2229844766310891694, 2688648977875481325, 792915013420520784, 4631107792274528273, 12731411061462663168, 17221077482329735168, 0])))
    (.split (18393826843843039505 ||| (586320008 <<< 64))
      (.split (18374686545426714897 ||| (586320008 <<< 64))
        (bucketFromLimbs [6915399966035288820, 4629981895048932987, 978411709150543937, 1081145388846599696, 1148980855454113809, 16141464018491477728, 19421777402908418, 773493236005404809, 83319715275005])
        (bucketFromLimbs [11295448567009256180, 3837348357931285328, 144959617116416576, 3476565877657178115, 8842313934375944192, 171138525306290176, 1153768141445136655, 4485022279985856512, 61434]))
      (.split (1081127794505617681 ||| (586320072 <<< 64))
        (bucketFromLimbs [13779765385979437812, 1148699383108988684, 16141464014985179105, 18295877244403714, 18014398520033280, 1063147209127690080, 21032775778304, 572596769])
        (bucketFromLimbs [12641199109479801588, 135952416907255663, 153966812292383685, 307652149580596293, 18295873557825673, 448389637904334977, 18014398613884017, 265260984431039, 4613304558600142853, 5250001425147101184, 213226820]))))
  (.split (1081132483464859921 ||| (586844296 <<< 64))
    (.split (1081141863673434385 ||| (586328746 <<< 64))
      (.split (5711954110204285201 ||| (586320520 <<< 64))
        (bucketFromLimbs [13626362352603964148, 4631107795190085959, 65978084211849, 8404625151776981136, 14143277844884683780, 13585460416036782084, 72057595044673605, 359592478706484155, 13836399764482293760, 13278226374046580736, 15361])
        (bucketFromLimbs [13487884635552031476, 4631107795005794031, 70668331630797, 18047315358800158145, 14143277844884627901, 13585460416036782084, 18014399516227653, 13834002744248352955, 307661534119919616, 1121686067215532032, 307370675816322129, 3221537863]))
      (.split (1080881502755985817 ||| (586337484 <<< 64))
        (bucketFromLimbs [4887064668518621940, 22517998783510614, 310049859079225595, 13836399764482293760, 13278226374046580736, 3887764878345124865, 27504578193407, 211126705390660, 4323939726907752517, 4662281948654206976, 289637754256244787, 12433400693263831056, 0])
        (bucketFromLimbs [17280487346261467892, 6917810505443196944, 1081145387171037185, 1378403993406934561, 37525701853184, 208781581681186, 4477629754331840581, 12608033736161230848, 201452781477216, 211126705390660])))
    (.split (1081137174714192145 ||| (1074275058 <<< 64))
      (.split (5711963490985382161 ||| (1073742064 <<< 64))
        (bucketFromLimbs [7983984054006391548, 11540478271463140, 9528562121114845384, 14143277844884620549, 13585460416036782084, 18295874492938309, 90356220640166209, 202662606001930305, 265015580855354715, 13836399764482293760, 13278226374046580736, 336956397872757761, 13771621821902289448, 0])
        (bucketFromLimbs [8240768802047344642, 4631107795040348909, 277096199667917, 9706457948556558544, 13892831090604770285, 7320601198518893708, 7209432883320411671, 8974760145221648384, 2814762652072964, 288093479425785807, 7395079595105845248, 175949564911674, 234192545092010193, 65520]))
      (.split (144265306025431297 ||| (1145307376 <<< 64))
        (bucketFromLimbs [12515386018476867650, 2392255829143881028, 18442911901071279305, 351565823633063936, 7320601198584660800, 6922465346752517724, 5892125312535298048, 70247500075051, 2349418742307, 3282199707568898628, 13510800524073553, 14028397590082239, 1143794454306488320, 28624])
        (bucketFromLimbs [4528000463308080198, 1153202983876264248, 6917810502617865727, 63331871370625025, 2315131683464085504, 2315167009551162913, 13961374069988261888, 18185533504322797568, 65056]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d5_22 : LayerTable := .split (2459801609514721041 ||| (1145307376 <<< 64))
  (.split (1081137174141669649 ||| (1145307376 <<< 64))
    (.split (1081070103359852817 ||| (1145307376 <<< 64))
      (.split (1080901496114092169 ||| (1145307376 <<< 64))
        (bucketFromLimbs [12801395484556543046, 4785076228219400, 280448230948912, 504684633259052801, 7701228754177, 272683161814784, 18014667889763614976, 5634024595859177472, 2458439971720185379, 65534])
        (bucketFromLimbs [18409516179103695942, 8528128846526929798, 144396665197943728, 3468069693611311105, 263883077844992, 1103840215297, 245057409974528, 70512057327105, 247256500339456]))
      (.split (1081137173602701809 ||| (1145307376 <<< 64))
        (bucketFromLimbs [13103149922449376326, 1845068473948854616, 1970326984694159, 9532720071416217601, 141733953502, 7838315315393, 63331873920647680, 0])
        (bucketFromLimbs [15408992931663070278, 9007200896710968, 63332836127604256, 7700993867776, 144959613123495169, 17284834052955709729, 124555952128, 327685])))
    (.split (1081139372625957137 ||| (1145307376 <<< 64))
      (.split (1081137174158446865 ||| (1145307376 <<< 64))
        (bucketFromLimbs [15408992931663070278, 16044075820423512, 108367866037862400, 18014398610210816, 18296152659130432, 554059235328])
        (bucketFromLimbs [15408992931663070278, 1882786121499189592, 2008919760988806177, 13853284105489219584, 54326324080214016, 16060082420090667008, 81346268284125184, 4328587264]))
      (.split (1117165971160633617 ||| (1145307376 <<< 64))
        (bucketFromLimbs [15553108119738926150, 1378382962812160568, 2459284396650271521, 13601079502712078336, 2030557234995658752, 17989065778757902117, 461056013462624673, 16044076357297771, 244824211625, 18296702427529281, 0])
        (bucketFromLimbs [1069834088108016710, 9570151353466680, 151118616284, 6917810505302147078, 281487862202368, 11529482220842582016, 4296081408, 4579201281, 105560615771905]))))
  (.split (9838150971535990529 ||| (1145307376 <<< 64))
    (.split (9838129878951604783 ||| (1145307376 <<< 64))
      (.split (5692823192569057553 ||| (1145307376 <<< 64))
        (bucketFromLimbs [1098544681761391686, 2251801961217936, 146085542977667066, 18302896062681055232, 144415359062048768, 17293542193654464512, 2594368058776681984, 2296554334982317057, 70366625750939])
        (bucketFromLimbs [3937550920917206086, 6917810504232770084, 144396664124317153, 144398866370789377, 12777056582047367169, 1076641788063640060, 3940653968784047, 282587373297632, 539033600]))
      (.split (9838129947117294353 ||| (1145307376 <<< 64))
        (bucketFromLimbs [6406430910161962054, 9288674782880194, 2533275847426048, 3452027900566470665, 167783165919232, 61030930710536, 16389629739016, 4043365630])
        (bucketFromLimbs [6478488504199889990, 72339073307320767, 72057594576966945, 937030201225834207, 144396663052634881, 3468069693611311105, 263883077844992, 17671846963223496841, 30585])))
    (.split (9838379468057416465 ||| (1145307376 <<< 64))
      (.split (9838377269034160945 ||| (1145307376 <<< 64))
        (bucketFromLimbs [9000504295527367750, 1081145386080295104, 17384739132609134849, 5280220024764694306, 3501003064750391363, 38562368162168764, 169607081698000965, 294673411243933, 2162688])
        (bucketFromLimbs [4173208449234584646, 513691836267553217, 26530350694400, 2315131683445214209, 15338979955358834721, 17212477400345010144, 966367698912, 289]))
      (.split (9838380713346277137 ||| (1145307376 <<< 64))
        (bucketFromLimbs [4317605112287151174, 9007199793653251, 562953172598783, 1005147141834011140, 18445055258209026049, 2229088485376, 279133996908766, 9570149225008897, 4280480067])
        (bucketFromLimbs [4480579123802620998, 307652153372240457, 106116066291550345, 38562076095415024, 322007373365969169, 720857419642108399, 504690135095312385, 17879558797219856384, 16294870221808734497, 57346]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d5_23 : LayerTable := .split (9838379468057416177 ||| (1145307648 <<< 64))
  (.split (17438213219453702417 ||| (1145307376 <<< 64))
    (.split (10054550050896289553 ||| (1145307376 <<< 64))
      (.split (9982492457110016785 ||| (1145307376 <<< 64))
        (bucketFromLimbs [6838778673412785222, 4503603920053951, 16068280524515311905, 2369175914060771584, 1081161882515021809, 12754986901186805761, 966367698945, 289])
        (bucketFromLimbs [4605837687462118470, 2315131687739983842, 14104994756970946593, 19421923716940224, 307654498891857955, 615027518512038435, 288514054446646341, 644301139428246017, 17581772569789334649, 4043363839]))
      (.split (10991068976031666449 ||| (1145307376 <<< 64))
        (bucketFromLimbs [4821730094110819398, 288511854901127873, 280379709656064, 1738670931141790209, 290275364708385, 16141703858343772160, 4429250560, 17081488705673, 4645030676697188608, 0])
        (bucketFromLimbs [11523401899475289158, 1081145389838387138, 9570149459893761, 168955983695972, 4563472385, 113257483526282, 4636387662914340183, 285877351809024, 144401065427664896, 288514054446645249, 513])))
    (.split (1081137173569147377 ||| (1145307648 <<< 64))
      (.split (1081137174141669649 ||| (1145307378 <<< 64))
        (bucketFromLimbs [11095082746828637254, 1081145387155018207, 2459809821759840259, 1071311293417270819, 17523228175520297197, 12736980581510868993, 830071905343035496, 9851624311165196, 281049764134881, 4766838143219073026, 8312])
        (bucketFromLimbs [14961447856132604998, 461056015610213132, 1378664438613583467, 281450636529628, 6919555651768510056, 13328010060451282944, 67553997092458860, 81040650371985357, 15866168494951235584, 869194731855333615, 173655546905647, 105560632549377]))
      (.split (5711963490412859889 ||| (1145307648 <<< 64))
        (bucketFromLimbs [15868364766597104710, 144396664693488504, 937044495415902209, 58554182598656, 208635548336640, 2315769843500389155, 175643069835706368, 2634900661581447152, 2315694637661033872, 35336313331815])
        (bucketFromLimbs [6865802745095996486, 4503603919004927, 16005230129732125185, 2369175914060771584, 1081161882515021809, 12754986901186805761, 2203318280193, 144115189120319553, 3250635711]))))
  (.split (9838379468057415953 ||| (1145307888 <<< 64))
    (.split (1081137173569147665 ||| (1145307888 <<< 64))
      (.split (17908580475624034801 ||| (1145307648 <<< 64))
        (bucketFromLimbs [4786265621452637254, 153966816051391045, 307652149580596293, 466404036481190025, 144115188184452337, 267185217861375, 7926688812346074490, 2928502066278563840, 2306703931113213967, 4355])
        (bucketFromLimbs [15871742500677502022, 1081145387153128320, 8292104972531666689, 8444251448899978, 8151084242049271534, 7677058549612675072, 9923119722310696961, 35119288369356, 105560632549377, 1241245548769]))
      (.split (9838129943376166671 ||| (1145307888 <<< 64))
        (bucketFromLimbs [16273692856244782150, 144115189732507448, 937044495415967520, 21032775778304, 144115188648452641, 4631107795003948991, 68469241265869, 6898644618045438276, 17226269815938744320, 0])
        (bucketFromLimbs [7275634434371044422, 67835473144121567, 1081145386081525985, 15060600103880429313, 63331873518104834, 63331869778837504, 67487899123712, 213033661956608])))
    (.split (10342782772100141329 ||| (1145309424 <<< 64))
      (.split (1081137173820805393 ||| (1145307890 <<< 64))
        (bucketFromLimbs [5191593711100314694, 153966816052440581, 307652149580596293, 466404036481190025, 144115188184452337, 267185217861375, 7926688812346074490, 2928502066278563840, 1620732924489895951, 281419769265131, 251727617])
        (bucketFromLimbs [6122431493442323526, 3940653681608650, 8209630762320889518, 7677058549612675072, 9959148656768614401, 140808778326413, 9223770654448515466, 3423605709740244992, 67553998689933956, 12109811141235671862, 8109427203701866496, 16294870221808760833, 57346]))
      (.split (3648751911123751409 ||| (1145310976 <<< 64))
        (bucketFromLimbs [880701870486078534, 9262215585382439800, 131947578423571, 10607820511737413872, 8724458233340659728, 292733977792442506, 5773623132994507174, 6918021614755971072, 9328366146504818688, 13835445087670149106, 108368420084408321, 8454529])
        (bucketFromLimbs [3895078912981025862, 6917810503421025102, 6383852473408405505, 88991599886652, 1056975186884756481, 3948003633068507136, 9289640599109993, 1170372953175556096, 3684826445248523836, 4355]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d5_24 : LayerTable := .split (18062249320248351129 ||| (1145310976 <<< 64))
  (.split (17908563983249641745 ||| (1145310976 <<< 64))
    (.split (17908563982697828849 ||| (1145310976 <<< 64))
      (.split (17294098031126188529 ||| (1145310976 <<< 64))
        (bucketFromLimbs [9868652567949034566, 2305843012308619349, 167580963349859, 54324670507319521, 7008384466103631872, 2610634620345036335, 283678294953952, 283678328553472, 0])
        (bucketFromLimbs [15221560576281494598, 144396664391555196, 9570149241783297, 156283456718315, 17595012585594, 122053558624257, 58828271025993025, 207329852064368, 3400008614293341590, 16136080784045768704, 0]))
      (.split (17908563982964341755 ||| (1145310976 <<< 64))
        (bucketFromLimbs [17175004091543798854, 2306687436037524513, 246282029367296, 34424162877665, 55834575029, 279172908989])
        (bucketFromLimbs [17175004091543798854, 73464970263563522, 485544334838530048, 18295873503821824, 27582298849280, 58546795375169299, 65520])))
    (.split (17908601503798599441 ||| (1145310976 <<< 64))
      (.split (17908563985526886897 ||| (1145310976 <<< 64))
        (bucketFromLimbs [17175004091543798854, 1221882876061916687, 966367649301, 416611858857, 45317474393792866, 3655045734723485857, 0])
        (bucketFromLimbs [17238617436280407110, 80501845486706435, 937030201511047453, 63331870548630017, 828928688161, 261942058816289, 3940650278257155, 1005148048071908876, 0]))
      (.split (17908639024632902451 ||| (1145310976 <<< 64))
        (bucketFromLimbs [1187506893650216006, 6842938159241154882, 4856006298229735424, 3691600648056363964, 113805484949504, 2458965396561264899, 63331871439873087, 33])
        (bucketFromLimbs [3646753765171217478, 1170372956753302914, 5356106221369749052, 19421923716928538, 1081161882515013667, 58554182598656, 206780065841232, 1735892645832753664, 92042759768309760, 34987]))))
  (.split (1081137173845971441 ||| (1145315874 <<< 64))
    (.split (1081031895330787825 ||| (1145315874 <<< 64))
      (.split (9838393761708577265 ||| (1145315840 <<< 64))
        (bucketFromLimbs [17636062448447996998, 18409307903309288296, 153966812360404242, 278472738537864, 11256078857246151152, 9288712886174530, 38656868401, 16284741580892471561, 7211241061962801096, 1081145387693206154, 251731457])
        (bucketFromLimbs [8706643527045170246, 869194730263602896, 173659320626101, 1080881992381259777, 1158137630718730239, 1081161882515013633, 1103823437824, 18014399386170433, 3154164799]))
      (.split (1081137173569147889 ||| (1145315874 <<< 64))
        (bucketFromLimbs [4468769540548543558, 2234066890705092096, 2306124484710579713, 1691383135591284737, 614741351820539761, 1688852007389321, 141733986278, 2168958484489])
        (bucketFromLimbs [11314240974151697478, 18014400790199296, 18296152659130432, 554059235328, 144396663069409537, 288516253469901313, 8800522272768, 8454273])))
    (.split (9838113450716372737 ||| (1145315874 <<< 64))
      (.split (1083388973382832625 ||| (1145315874 <<< 64))
        (bucketFromLimbs [11314522449128408134, 2306124486873717761, 1099176555902410753, 12754389028858494976, 54326324080214016, 72341272349704192, 18161889245500014592, 17835380441473940996, 614741351283390333, 2148042895])
        (bucketFromLimbs [11368284444558050374, 18295875636886720, 279185522881, 1112688523037704305, 12552021655667408896, 11586354758398521361, 6917810505306620107, 3837348359358762753, 792927108316804417, 9041736363334172672, 4221]))
      (.split (9838129882692784633 ||| (1145315874 <<< 64))
        (bucketFromLimbs [2311960423332267078, 18295874022057352, 18296152659066945, 554059235328, 2170453545650815203, 2306159672857465089, 4677290754048, 2613681089])
        (bucketFromLimbs [2314493698122662982, 1150669709087638937, 1081145386081988591, 72340172821237505, 16497001037824, 18014399134511711, 18295876640357439, 3442157490198872193, 1069903753]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d5_25 : LayerTable := .split (1081137448447054097 ||| (1145316082 <<< 64))
  (.split (1081031620452880881 ||| (1145316082 <<< 64))
    (.split (17908580475638718449 ||| (1145315874 <<< 64))
      (.split (9838394054844289521 ||| (1145315874 <<< 64))
        (bucketFromLimbs [8076849421343212614, 19421775002613129, 10429773787041169545, 1970327516557428, 288514054446645767, 6503493634845835265, 13855043070686416193, 4630052539830681604, 0])
        (bucketFromLimbs [1198163944783168582, 144115188335478171, 266601084483191, 18302910356567098625, 4429250560, 17081488705673, 2339717786742688000, 17370666411881529344, 2373694975570366466, 966367649553]))
      (.split (1081137173569147377 ||| (1145315938 <<< 64))
        (bucketFromLimbs [9230175554819081286, 36310274410546570, 16105435217438769409, 38562075810844162, 1125899915821329, 34945182079850117, 7036947432538112, 8757530950398967825, 140744090813201, 8545436392314306568, 54324880958586888, 210466046241])
        (bucketFromLimbs [11530415955297125446, 18295875641081344, 18401709176972706049, 23925617834524672, 8757812425376333881, 140743570777107, 16497472769793, 10920266463314771970, 105557411238147, 175918101403771, 225])))
    (.split (1081137173569147665 ||| (1145316082 <<< 64))
      (.split (1081127795650269471 ||| (1145316082 <<< 64))
        (bucketFromLimbs [4747996290871936070, 72339069801090624, 1306345299857375489, 37525701853184, 207536003154176, 34090195689217, 35189740871681, 175929232660345])
        (bucketFromLimbs [11051065444353655878, 614741353428973233, 2251801961203841, 1970354901811194, 7036874418356224, 18295873488355328, 25231360]))
      (.split (1081137173820805617 ||| (1145316082 <<< 64))
        (bucketFromLimbs [11665525318513017926, 9007201534410560, 9288815965435936, 279177134080, 72339069023092865, 144398866370789633, 4402408652800, 132187905])
        (bucketFromLimbs [11665806793489728582, 1153202981997383489, 36310826046459905, 16084897955840, 306526249921089761, 729876713533605153, 25430889398272, 169189937446976]))))
  (.split (9838147470852297201 ||| (1145316082 <<< 64))
    (.split (9838129878666252545 ||| (1145316082 <<< 64))
      (.split (1148691168231362833 ||| (1145316082 <<< 64))
        (bucketFromLimbs [11737864387527656518, 72339071176802625, 1125899923685889, 279297361968651, 9222658994831884292, 9225773984573292544, 47569996917309440, 54324949678030905, 31806672372564161, 16978279465297])
        (bucketFromLimbs [7054472623078196294, 19140301635501889, 176215005307083, 106522705223681, 1378382961189129985, 2459284396650271521, 12099107487744, 1188242880570931524, 17289051650961571840, 0]))
      (.split (9838129878951604783 ||| (1145316082 <<< 64))
        (bucketFromLimbs [2663244767693587526, 68398419857680328, 281539401220369, 9775344466199117824, 72620545458896896, 15397457764608, 4897])
        (bucketFromLimbs [2663244767693587526, 2306124485262100680, 306530926857297921, 171255843192832, 2533274790985743, 141863388262236177, 1009087792044053487, 63331869759970305, 0])))
    (.split (9838393762786513169 ||| (1145316082 <<< 64))
      (.split (9838217839596474641 ||| (1145316082 <<< 64))
        (bucketFromLimbs [3816166272300434502, 6303069156307155144, 51677298163712, 72902018984902913, 225480281186897665, 37525701853184, 277094852997189, 281183178461117])
        (bucketFromLimbs [8447274064120857670, 10429773788649634129, 1005147144513725050, 18445055258209026049, 2229088485376, 279280030253312, 2203603501313, 15260455079169, 1063338049]))
      (.split (10991068975459143953 ||| (1145316082 <<< 64))
        (bucketFromLimbs [1530307990728164422, 4629981892167698515, 13855043070686412865, 17543491972956733444, 72339073049089263, 2203620279041, 18302910356567098625, 4429250560, 17081488705673, 2339717786742688000, 0])
        (bucketFromLimbs [7351615133678584902, 1081145387691137497, 1148980855454113809, 16141464018491477728, 38562075819233026, 2251799822663953, 36071150707742357, 9910596566082191360, 9734249291383341057, 141873357749727, 234192545092010193, 65520]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d5_26 : LayerTable := .split (1081127793612231665 ||| (1145342088 <<< 64))
  (.split (1080882533833454127 ||| (1145342088 <<< 64))
    (.split (792897417208861169 ||| (1145342088 <<< 64))
      (.split (17908563982964306931 ||| (1145327428 <<< 64))
        (bucketFromLimbs [14773322147455255622, 9262215585921506305, 131947578423571, 10571790890076340432, 8724458233340659696, 2617435810445750410, 10400441187801953253, 3692981067832492032, 9289640599109873, 12648448])
        (bucketFromLimbs [8067319452311372870, 2459246874746527312, 15599624684566688547, 1359524140859170806, 2825035258996810221, 14906233727161401344, 1081145386214590601, 67553994410626817, 77105001423, 4546694913, 17433682853088919568, 0]))
      (.split (1080866174317752847 ||| (1145342088 <<< 64))
        (bucketFromLimbs [788653112773723206, 139893063959032984, 55834574881, 90194362337, 9350143803405, 144115192226176542, 33629666])
        (bucketFromLimbs [933049775826289734, 936748726248904871, 67835469641104354, 144396663334760447, 1090152653519847425, 18382568741092208916, 54324670522261504, 18319799829890465792, 0])))
    (.split (1080919032448618993 ||| (1145342088 <<< 64))
      (.split (1080901496128798479 ||| (1145342088 <<< 64))
        (bucketFromLimbs [2014195161371919430, 4222125472733324, 63331872982106141, 9288674479042527, 1157425104236380225, 4222125187674129, 16753674163264159759, 109117440])
        (bucketFromLimbs [3247899984294724678, 310466903605762265, 18257312307736478799, 4260701084839902352, 9289640599113748, 149463212646006784, 1081145389004878403, 72340172821237505, 0]))
      (.split (1080989400924361201 ||| (1145342088 <<< 64))
        (bucketFromLimbs [4397162314204333126, 18014400190369037, 18295876640357439, 22799473117823105, 72902019227127969, 17228801909612093985, 19421923716943566, 3764465227794481187, 5315423848760345423, 15283])
        (bucketFromLimbs [13620815826035819590, 615022826796091598, 3843540807127208209, 576742228208609965, 272678917242880, 18374687579183251969, 7700993867776, 117507329]))))
  (.split (1081131237924344305 ||| (1145342088 <<< 64))
    (.split (1081130138412716537 ||| (1145342088 <<< 64))
      (.split (1081129992417382897 ||| (1145342088 <<< 64))
        (bucketFromLimbs [18078816507179189318, 9288678523184778, 2612406783980863489, 17077594532235640832, 139893063437844480, 144396666508800511, 4328587264])
        (bucketFromLimbs [18222931695255045190, 3837348361502889866, 13529657714141050177, 1081161882515061698, 17374589648149282816, 18445899635894648832, 281363307954176, 38654705697]))
      (.split (1081130138681151985 ||| (1145342088 <<< 64))
        (bucketFromLimbs [18232501844463207494, 432627042994915534, 272953765789696, 36310271999934529, 72340172821233793, 2203351842816, 576742227347309569, 2049])
        (bucketFromLimbs [18232501844463207494, 2306124488484366542, 1099176555902410753, 12737500014855847936, 1407413538586624, 16044559007547392, 18296427541233664, 26740934542557184, 9851920539910144, 0])))
    (.split (1148684133074932209 ||| (1145342088 <<< 64))
      (.split (1081139518872949233 ||| (1145342088 <<< 64))
        (bucketFromLimbs [18386187181747225670, 144396666878987538, 470912330436182017, 283678294934597, 18408464507693760512, 9851920539910144, 28992803076243456, 9851920539910144, 16497221107712])
        (bucketFromLimbs [400780599161406534, 312437224899206687, 144396666308838507, 2306159672857460737, 14145792329193357312, 3659196172128550, 16044073672835085, 244824211625, 18296702427529281, 1175722425131794432, 3953]))
      (.split (5692816156840104433 ||| (1145342088 <<< 64))
        (bucketFromLimbs [3437334773924774982, 1013591391940250233, 982929902399, 54324670507319521, 261941737947136, 18705440514593, 18370501765095756579, 175643069835706368, 2832513545684451312, 4027710064])
        (bucketFromLimbs [14681202728401847366, 2459528347038938966, 1149262330446553696, 13681935668487598053, 144396666271660990, 144398866370789377, 1100285834285809665, 3837406910785523491, 12099107487744]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d5_27 : LayerTable := .split (9838129878951653935 ||| (1145831664 <<< 64))
  (.split (1080863979020947953 ||| (1145342600 <<< 64))
    (.split (17437954314563817969 ||| (1145342088 <<< 64))
      (.split (17293839126487962609 ||| (1145342088 <<< 64))
        (bucketFromLimbs [14293330214789530694, 4270819822314281644, 69937829357347, 514275969811547393, 10097191594766761984, 1153220576064583936, 14916731214999060481, 15064335514247163649, 1081145386760262174, 285417475])
        (bucketFromLimbs [13616278154432955462, 63331873801074571, 1241264488448, 63331870498300131, 16153850348264554496, 14979147950973976576, 2457861542738132992, 2306703931113213967, 4355]))
      (.split (18374703037071569715 ||| (1145342088 <<< 64))
        (bucketFromLimbs [12996472600768234566, 1081145389302766849, 63331870281113841, 17298060087183671296, 17222274061296599040, 5591825485762789376, 966367657969, 145946971904, 2162913])
        (bucketFromLimbs [16858886378814129222, 1378382961501709452, 208010011786093406, 1224416423569264643, 212419402137968, 90073233805606961, 18401145677238304720, 153685337820831453, 40813875381330467, 67836298347479489, 1435526779287699456, 4276948953])))
    (.split (1081130138412716529 ||| (1145350280 <<< 64))
      (.split (1081132483464860145 ||| (1145342600 <<< 64))
        (bucketFromLimbs [2802052417311622214, 16141464018740956295, 144396666810777602, 4328587264, 3837348357714545921, 13816764380819240257, 19421923716939200, 307654498891857955, 547])
        (bucketFromLimbs [1111795186459100230, 144396666950557082, 322288848367322113, 2315694633473607921, 18843135594855, 2315800630513836067, 1248326423303487488, 2306703931113258955, 9035935652557885699, 16572086801427, 922428679187400295, 1]))
      (.split (10342780427299656177 ||| (1145350826 <<< 64))
        (bucketFromLimbs [14332252634925450310, 1081145389837323403, 9851624436604417, 11072719360065994888, 7998902017999306752, 58554182598656, 211126705390660, 3010863891133, 4126901230210203717, 13744344245375139840, 18109])
        (bucketFromLimbs [15139524822349268039, 2129921148916932452, 1668981056657651257, 2459265636304748544, 562950168191521, 17181855738723316778, 9568215386252399428, 281416502396717, 234192545092010193, 10834646507056070640, 105628438518562, 15640405392188702726, 8757530953084309672, 105559699915536]))))
  (.split (17908563982964306931 ||| (1329917952 <<< 64))
    (.split (1081127793933095185 ||| (1156876488 <<< 64))
      (.split (1081130138412716529 ||| (1153730696 <<< 64))
        (bucketFromLimbs [11336759315888555086, 8757530952545664040, 140744090813201, 8770621527696015568, 9444463522890153968, 7320601196438325641, 16145404689223064787, 7715963516694822912, 176439228540078, 234192545092010193, 10834646507056070640, 105628438518562])
        (bucketFromLimbs [181800489033286854, 153685341578898154, 13510802640396835, 13160256151486765592, 13892831090604827872, 58546799383968908, 283030460388590331, 8974760145221648384, 6203538715235646468, 110007215626837, 18159776541436624965, 4508596611370188800, 3743047183]))
      (.split (1081127793360573425 ||| (1178896520 <<< 64))
        (bucketFromLimbs [389530258808915190, 22518001894985022, 8341407161574005480, 234469553248182512, 281406311761121, 9911960033998693784, 9179744514976276497, 9290639513708721050, 7677058549612675072, 468409558503555073, 175930811046907, 9223770654448515466, 17648794204708012032, 3756923584])
        (bucketFromLimbs [1073527783900202566, 144396666840977546, 9851624184939009, 144396663054860357, 18437178030655735809, 3747307155670237184, 6747834364451, 4226240167620051713, 461056013261497112, 71404691135159, 54324670507319521, 0])))
    (.split (1081137173569147153 ||| (1690575602 <<< 64))
      (.split (18062249320233636337 ||| (1329920136 <<< 64))
        (bucketFromLimbs [11701426344618250055, 2459246873332832324, 15599624684566688547, 153966815607431158, 1767984263630620808, 5617713989441421312, 54324671596811022, 36572204564480, 225374115598623, 15599531864899386014, 0])
        (bucketFromLimbs [2707514962623554085, 307370675640557090, 4631107795041961031, 65978084211849, 3421247710400807458, 2392255828742528683, 18442911901071279305, 351565823633063936, 7320601198584660800, 6922465346752517724, 16278956350070325248, 176016629881121, 15041333057294106745, 5990465]))
      (.split (5711963490412859665 ||| (2147492594 <<< 64))
        (bucketFromLimbs [17814721486157997673, 4631107795683569195, 277096199667917, 937481363753756056, 13892831090604794893, 1844787001589791884, 10415938455621138536, 4937389069408713128, 4328892663392, 18159776541436624965, 4905478802442813440, 4631107791886321332, 277096199667917])
        (bucketFromLimbs [5936361345494777860, 4631107793429854140, 277096199667917, 10875655059531499656, 153685339633659833, 4631107795578708515, 65978084211849, 246302988501538, 9471144172258525456, 14143277844884620235, 13585460416036782084, 1006745669]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d5_28 : LayerTable := .split (6072034212566733073 ||| (2290618112 <<< 64))
  (.split (3458839620214666035 ||| (2290618112 <<< 64))
    (.split (1152996611000972083 ||| (2290618112 <<< 64))
      (.split (4490745091273715 ||| (2290618112 <<< 64))
        (bucketFromLimbs [12969399479900866699, 307370678457870270, 4631107795041961031, 65978084211849, 8880356216460084240, 7053237487249972266, 6854953630471036929, 9289640599154916, 12648448])
        (bucketFromLimbs [11806064840037927051, 1094937661821018475, 29566946454375, 2310100786390958257, 16141712379554693120, 75734299246592, 4616330554188365840, 18442242260802273280, 72883860137639936, 141748666368]))
      (.split (1170973488661467633 ||| (2290618112 <<< 64))
        (bucketFromLimbs [2569762482015996043, 1170372953997422908, 9063685380422823484, 27303214474907636, 9007199256903777, 277974191967818, 54324670507319521, 261941737947136, 18705440514593])
        (bucketFromLimbs [1332117284297148555, 13817606610688375871, 49539599118204802, 145207581360654, 211112675164162, 13838963074740719936, 2378504514379448320, 6178416064464158720, 6108289423080701445, 63331870864012212, 33])))
    (.split (4922421538179855347 ||| (2290618112 <<< 64))
      (.split (4922190503299117615 ||| (2290618112 <<< 64))
        (bucketFromLimbs [9487608169005877387, 18014399880827197, 205748116110463, 135952413765992673, 20062732092839, 54994468811492, 245190815846749, 13839228412747125294, 1233742468598398976, 0])
        (bucketFromLimbs [11418830313752660107, 306526249638553609, 13295696891179172929, 9289640599096485, 13708112840798306304, 4982115471626141696, 141748666368, 193]))
      (.split (5711956456586023409 ||| (2290618112 <<< 64))
        (bucketFromLimbs [11328207418635094155, 2459528350440220296, 1149262330446553696, 13681935668487598053, 144396666271660990, 144398866370789377, 1100285834285809665, 3837406910785523491, 12099107487744])
        (bucketFromLimbs [10940334905022777483, 360287974274419166, 67521898746979, 54324670507319521, 261941737947136, 17601342410978, 1108393136448, 280311290400756, 281406284497105]))))
  (.split (17293897675768533489 ||| (2290618112 <<< 64))
    (.split (17293860158460334577 ||| (2290618112 <<< 64))
      (.split (17293822848849089009 ||| (2290618112 <<< 64))
        (bucketFromLimbs [11406462964013762699, 2305843013239228366, 106590566510059, 54324670507319521, 7517708320682409984, 13892831090604776885, 2320479712230800524, 127963193699975, 241973596454962])
        (bucketFromLimbs [9200151861925087371, 63331873196984414, 828928688161, 18295877483106366, 2837551168660439105, 5278535564360951201, 9043647519740930337, 43435667030016]))
      (.split (17293897675496829759 ||| (2290618112 <<< 64))
        (bucketFromLimbs [12790646664846215307, 58828270399741764, 1248623000982389152, 2814753794883718, 1081708339255762931, 35197256995075, 63331873517863136, 525271040])
        (bucketFromLimbs [14100349731480897675, 3659174994923840, 18295875763503104, 73464969830924288, 81064793305317376, 942113321329369374, 0])))
    (.split (17294091141998646257 ||| (2290618112 <<< 64))
      (.split (17293897676637942771 ||| (2290618112 <<< 64))
        (bucketFromLimbs [14100349731480897675, 40532396649374130, 66709625315065776, 33075827638272, 133766756434145, 13500702487740416097, 691500285952])
        (bucketFromLimbs [14100349731480897675, 792633536706963966, 63331872232733793, 828928688161, 196874720158387, 206857373417506, 58546796481302273, 95138546252314271, 3205676643]))
      (.split (17311874553157325297 ||| (2290618112 <<< 64))
        (bucketFromLimbs [8333208937951234187, 461337489241514313, 18014399728406285, 268731142374946, 54324670507319521, 261941737947136, 67835473681187024, 2391692877112606993, 284373315])
        (bucketFromLimbs [11695427805342959755, 14984883338870333133, 18295876403625208, 49821070882046081, 75528171225553, 1080053605145968912, 1225917270971187200, 11597986108347449344, 6349523661491404800, 13550486913957252639, 48128]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d5_29 : LayerTable := .split (17601193309537383411 ||| (2290618112 <<< 64))
  (.split (17447583015915950577 ||| (2290618112 <<< 64))
    (.split (17447583012780847923 ||| (2290618112 <<< 64))
      (.split (17447524464816230897 ||| (2290618112 <<< 64))
        (bucketFromLimbs [9643195820319803531, 4897383122405670274, 795741901033587703, 137995109859328, 14073749498308481, 3940651019423843, 1063130990472383709, 1291803583])
        (bucketFromLimbs [14561408088385095819, 4222128408577701, 1013606857312305391, 39603927187456, 59391223811276814, 14375255539937, 21178483736801]))
      (.split (17447583012780897267 ||| (2290618112 <<< 64))
        (bucketFromLimbs [14561408088385095819, 2450802622553151398, 4871487421932044288, 6339097950507040768, 73464968925609984, 12648448])
        (bucketFromLimbs [14561408088385095819, 1170372956759283622, 2508824748465597376, 11343181709312, 3096224844940807, 1229782937960972299, 37525701853184, 1145128001])))
    (.split (17601193308396262385 ||| (2290618112 <<< 64))
      (.split (17447785859491238385 ||| (2290618112 <<< 64))
        (bucketFromLimbs [14561689563361806475, 72902022457472453, 233909274764378371, 2864908117655683072, 15484073187542892544, 249112952244076544, 153971506695831552, 153971506695831552, 13682709737058205696, 0])
        (bucketFromLimbs [9567760530856315019, 9851627925012327, 9570149210456133, 153685340436216835, 40678339774241, 246217052979214, 2306687434429239043, 246282029367296, 225]))
      (.split (17601193308415136753 ||| (2290618112 <<< 64))
        (bucketFromLimbs [10104254177224001675, 50946974291973514, 9780973965719437312, 3906028251818033152, 54324670522261504, 36412751609856])
        (bucketFromLimbs [10104254177224001675, 58546798376117692, 66709625315065840, 33075827638272, 133766756434145, 13500702487740416097, 691500285952]))))
  (.split (17908839527436194289 ||| (2290618112 <<< 64))
    (.split (17601230833028370929 ||| (2290618112 <<< 64))
      (.split (17601230829182194161 ||| (2290618112 <<< 64))
        (bucketFromLimbs [10104535652200712331, 63613345952853578, 80501845344287043, 937030201511047453, 63331870548630017, 828928688161, 263045607588322, 280371427938624])
        (bucketFromLimbs [12563501048745003147, 3940653750884587, 1005148048071908876, 4856006300268036096, 3691600648056388540, 113805484949504, 233905705663529219, 831]))
      (.split (17601459325485650417 ||| (2290618112 <<< 64))
        (bucketFromLimbs [12563501048745003147, 1149262332950805808, 18295873933748895, 40813871627305089, 1251437750745301280, 63331870921864125, 828928688161, 12516347793389654078, 2341615940])
        (bucketFromLimbs [9101640314475612299, 3837348360163014353, 13645626289309103425, 1112679074087615632, 6228201499780974521, 63331871922958614, 828928688161, 13140659291733889086, 3632041688])))
    (.split (17293822633813554163 ||| (2290618176 <<< 64))
      (.split (18374761586051068915 ||| (2290618112 <<< 64))
        (bucketFromLimbs [11487710722913306763, 4918212271966198555, 153685337569449283, 246172457746981, 54324670507319521, 261941737947136, 18705440514593, 219329483692157, 9141650724797481524, 0])
        (bucketFromLimbs [17342957955862071435, 54324671041928768, 261941737947136, 14765164824468586564, 141748666368, 17166613738103505089, 1225879749564366848, 12795836751755083776, 4041117427]))
      (.split (17447507970827948305 ||| (2290618176 <<< 64))
        (bucketFromLimbs [9290224953988319371, 54324673944340926, 261941737947136, 67835473681187024, 2391692877112606993, 1292251618362995011, 9005176106101248271, 1463953698924309988, 270476078])
        (bucketFromLimbs [9751283310892517515, 1937110792625049412, 6552971941158160484, 13836399764482293760, 13278226374046580736, 14049824355865607169, 4318702093331, 211126705390660, 4323939726907752517, 1964432283648720896, 2315694633519355141, 16284139559318991186, 0]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d5_30 : LayerTable := .split (17293860155692093937 ||| (2290634564 <<< 64))
  (.split (17293822633828225809 ||| (2290634564 <<< 64))
    (.split (1162194931705385457 ||| (2290634564 <<< 64))
      (.split (1152921569317696499 ||| (2290634564 <<< 64))
        (bucketFromLimbs [6003459373047056523, 16005230129985633850, 13601941665840430560, 9289640599097573, 13708112840798306304, 2442975985187028992, 1016406209621663700, 1090596106])
        (bucketFromLimbs [6990609644132862091, 54324671260207565, 261941737947136, 17601342410978, 1108393136448, 280311290400756, 281406284497105, 211181367377714, 9289090849636385, 0]))
      (.split (3612505866069020945 ||| (2290634564 <<< 64))
        (bucketFromLimbs [10801500384610584715, 13835621005973815009, 1242712025398870018, 38686976397994, 279141687353088, 4599100395119250897, 141748666368, 461339836175876289, 3667056000331941254, 553800901])
        (bucketFromLimbs [1366528460271749259, 2266155038233967600, 34580364484183, 2315800630513836067, 13892972413286940672, 7960429224064467013, 3940651019509368, 1081708339256025083, 35197256995075, 3757965536])))
    (.split (17293822634398801909 ||| (2290634564 <<< 64))
      (.split (17293822633828283187 ||| (2290634564 <<< 64))
        (bucketFromLimbs [74452824183179403, 2256021942324677071, 3659174709100544, 18295875763503104, 73464969830924288, 0])
        (bucketFromLimbs [74452824183179403, 81064796744763856, 942113321329369374, 281406270865408, 1221882873916489741, 966367649301, 691489750885]))
      (.split (17293839126502650675 ||| (2290634564 <<< 64))
        (bucketFromLimbs [74452824183179403, 27303075247746002, 206004371456000, 6105473719841390753, 8737828672691516089, 17374044165825918850, 1873793217909027040, 9289640599105283, 0])
        (bucketFromLimbs [1155316734752098443, 135670939257071568, 1242993501168014336, 144959617284116318, 16000163636270081029, 15337342042112, 64068027170885, 3048619358]))))
  (.split (17447507971112263669 ||| (2290634564 <<< 64))
    (.split (17294088798276096497 ||| (2290634564 <<< 64))
      (.split (17293897675496829747 ||| (2290634564 <<< 64))
        (bucketFromLimbs [2533699695704180875, 3691544320923685237, 7458356261650707259, 1112413503488, 34021222584307, 281406284497105, 76150638186846, 2162913])
        (bucketFromLimbs [4992665092248471691, 1170372954538791505, 352137294787964476, 9289640599100389, 11723714254988181504, 9851626043880322, 3837348357750329157, 792927108316804417, 0]))
      (.split (17447507971097572339 ||| (2290634564 <<< 64))
        (bucketFromLimbs [17576848351028480139, 556476032392207798, 67553994540126065, 273129616177735, 2305614354031771920, 17241750076370649088, 71776183485787922, 67272583858356241, 15466413228032, 604307971])
        (bucketFromLimbs [535511181087377547, 59391224063184739, 14375255539937, 21178483736801, 37396280246465, 691489737057])))
    (.split (17447775027583717873 ||| (2290634564 <<< 64))
      (.split (17447507972141814257 ||| (2290634564 <<< 64))
        (bucketFromLimbs [535511181087377547, 27303074712965174, 17732925008707584, 54324670522261504, 50835505414144, 792915009966514721, 2817])
        (bucketFromLimbs [535792656064088203, 3691544320386929563, 7458356261650707259, 1112413503488, 51678086631168, 21033096647457, 37526274384417, 12099292039937, 161225392956325]))
      (.split (17601193308396270387 ||| (2290634564 <<< 64))
        (bucketFromLimbs [18286730587344898187, 153966815789689604, 153966812296578117, 312718699161388101, 9851624257685677, 9851624187166789, 9851624187166789, 153685337286312005, 59163589216013, 2162913])
        (bucketFromLimbs [996569537991575691, 1170372953465345692, 3684826445248523836, 10297146249203159299, 1925012055828512498, 63331870921013670, 828928688161, 2459246875517915198, 285422371]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d5_31 : LayerTable := .split (17293860154647843313 ||| (2294812416 <<< 64))
  (.split (1081144578092765681 ||| (2290657962 <<< 64))
    (.split (1081132483464860145 ||| (2290649736 <<< 64))
      (.split (18393826842798797811 ||| (2290634564 <<< 64))
        (bucketFromLimbs [1530813738187655307, 153685340991899326, 26977263160265, 2763254153122874455, 141748666368, 17166613738103505089, 1225879749564366848, 13586479001895174144, 39])
        (bucketFromLimbs [3374482235871103115, 54324670979569564, 261941737947136, 18705440514593, 11828801448723560836, 54324880958556210, 75253279686945, 18159776541436624965, 5076055936876937216, 307370674625414512, 3221537863]))
      (.split (1081127794690167281 ||| (2290657962 <<< 64))
        (bucketFromLimbs [8241251718826526860, 2315694635082031789, 16442031014413156420, 6913429915416199168, 13547034657903607808, 2598955359600181248, 4677290754048, 30464935530485, 171511864007614, 1325485825])
        (bucketFromLimbs [8259055307995383948, 135952414899790569, 153685338460735493, 3837348360933789443, 615027518512051521, 307654498891859013, 13835904825264439843, 5235718468451483106, 13566812694534702709, 48132])))
    (.split (1080919032180183537 ||| (2290666700 <<< 64))
      (.split (5711963490412859889 ||| (2290657962 <<< 64))
        (bucketFromLimbs [8295084379892254860, 4612811919482774313, 70458135990298, 35120750858225, 262791047077890, 792915010287383873, 13043271290847234817, 307654498891903714, 615027518512038435, 1093])
        (bucketFromLimbs [4455836087777921164, 312718701526988938, 19421773465847981, 22517998141374601, 17656474674811355387, 13836399764482293760, 13278226374046580736, 5117252266721557505, 250405057010220, 35189243781666, 35129341054963]))
      (.split (5711956455256429041 ||| (2290666700 <<< 64))
        (bucketFromLimbs [4551898512303884428, 144396664803158769, 2306159810296414209, 16141149412423368704, 844721285169152, 16634660061184, 614741350029538625, 4631107795113528527, 61287836792901])
        (bucketFromLimbs [15108630949626153163, 153685340689406446, 16145967617834934819, 37257986551327, 54324670507319521, 261941737947136, 67835473681187024, 2391692877112606993, 284373315]))))
  (.split (17294095832102932977 ||| (2863288132 <<< 64))
    (.split (5711954110204285425 ||| (2720172168 <<< 64))
      (.split (5711954110204285425 ||| (2324172544 <<< 64))
        (bucketFromLimbs [11821531068831467723, 14984883338870333261, 153685340201450744, 17725920253009, 11217340772157427731, 10914636583240633225, 108368969844457472, 13792273863082241, 10141489876422959827, 5332545151770305589, 9360394435868514478, 0])
        (bucketFromLimbs [10623592809551202955, 4918212271820834077, 12679603276170351939, 307370677234847466, 36357793781909, 17601603151000911941, 2099662081967012865, 137955054340644, 5074381347082868635, 307370674930295090, 4631107795041961031, 65978084211849]))
      (.split (17601466506670969329 ||| (2863271680 <<< 64))
        (bucketFromLimbs [16935564264702061230, 4631107792147148870, 136330650433605, 211126705390660, 4323939726907752517, 1953635256027578368, 11156177392446213646, 14143277844884643568, 1156585369408421892, 17904904746243794226, 1592844050])
        (bucketFromLimbs [16019263168540682926, 307370677734565840, 83319539634189, 18706013045825, 184152628050047, 1767984263594837060, 3008567065134301184, 4631107794805753894, 70668331630797, 14541439963861950516, 6841213106546999296, 0])))
    (.split (17908563982964306931 ||| (3435925248 <<< 64))
      (.split (17293822634398816761 ||| (3435925248 <<< 64))
        (bucketFromLimbs [8067882419444951726, 1845068472699751731, 10099434219490521517, 9568215386252438133, 281416502396717, 234192545092010193, 10834646507056070640, 105628438518562, 3246057597192571016, 18295874452591940, 281063230406656, 97])
        (bucketFromLimbs [5492751130130304209, 15599624686857118293, 153685338340106006, 177094974770121, 16074183227203387489, 307654498891882128, 1771329063596589603, 63331870813662972, 828928688161]))
      (.split (1081127793612231153 ||| (3435965098 <<< 64))
        (bucketFromLimbs [4878019161202805969, 2459246871664019435, 15599624684566688547, 153685340630720502, 26977263160265, 18015262884576721802, 9261687968383397582, 35401547305178, 35120750858225, 246160682049538, 253824769])
        (bucketFromLimbs [2092689179656178897, 153685340718758910, 153966815446482947, 307652149580596293, 153966812332361865, 153966812296578117, 159033361877369925, 4631107791857452137, 54175153893837, 4644127193846972496, 49164]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def layer5 : LayerTable := .split (1117156591524581873 ||| (572688520 <<< 64)) (.split (1099142192446771473 ||| (15763592 <<< 64)) (.split (1081031620457074961 ||| (15737378 <<< 64)) (.split (17294095832675455249 ||| (12586752 <<< 64)) (.split (1081132485754949905 ||| (533234 <<< 64)) (d5_0) (d5_1)) (.split (5711963490412859665 ||| (15729184 <<< 64)) (d5_2) (d5_3))) (.split (10342789807829094673 ||| (15748932 <<< 64)) (.split (9838200539736676761 ||| (15737378 <<< 64)) (d5_4) (d5_5)) (.split (1080951111576318511 ||| (15763592 <<< 64)) (d5_6) (d5_7)))) (.split (1081127794690167281 ||| (33720456 <<< 64)) (.split (18393864363599401233 ||| (15763592 <<< 64)) (.split (5711954660532621585 ||| (15763592 <<< 64)) (d5_8) (d5_9)) (.split (1081137448447054097 ||| (15772394 <<< 64)) (d5_10) (d5_11))) (.split (17908844585762623985 ||| (572657408 <<< 64)) (.split (4922190503284380145 ||| (251721864 <<< 64)) (d5_12) (d5_13)) (.split (1080939016963094127 ||| (572688520 <<< 64)) (d5_14) (d5_15))))) (.split (10991072476142834161 ||| (1145310976 <<< 64)) (.split (1081144287180034545 ||| (586320008 <<< 64)) (.split (17293897677486493969 ||| (586288896 <<< 64)) (.split (17601193308346978801 ||| (572688520 <<< 64)) (d5_16) (d5_17)) (.split (1080881568593940753 ||| (586320008 <<< 64)) (d5_18) (d5_19))) (.split (153395650582483217 ||| (1145307376 <<< 64)) (.split (5711968180517146897 ||| (586320008 <<< 64)) (d5_20) (d5_21)) (.split (9910437207872577297 ||| (1145307376 <<< 64)) (d5_22) (d5_23)))) (.split (5711954110204285425 ||| (2290616832 <<< 64)) (.split (1081137173569147153 ||| (1145316338 <<< 64)) (.split (9838200539736642033 ||| (1145315874 <<< 64)) (d5_24) (d5_25)) (.split (5711956456586023409 ||| (1145342088 <<< 64)) (d5_26) (d5_27))) (.split (4240889663844911 ||| (2290634564 <<< 64)) (.split (17447507970815496689 ||| (2290618112 <<< 64)) (d5_28) (d5_29)) (.split (17908601503783916017 ||| (2290634564 <<< 64)) (d5_30) (d5_31)))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d6_0 : LayerTable := .split (1080939016948412975 ||| (15763592 <<< 64))
  (.split (1081031621597925649 ||| (15737378 <<< 64))
    (.split (1081127793933095185 ||| (12617864 <<< 64))
      (.split (1081130139557761521 ||| (34952 <<< 64))
        (bucketFromLimbs [347036627379814641, 4937389069408697342, 4328892663392, 18159776541436624965, 4905478802442813440, 4631107791886321332, 277096199667917, 937481363753756056, 25613])
        (bucketFromLimbs [17601495783070009483, 8765412524624501744, 6920432825410036694, 14352273586879922176, 58828274426602152, 18442244047576826689, 6566976530245222400, 36028798630726030, 8481022460922469400, 11068834581032509344, 140736056679904]))
      (.split (17447781170531995921 ||| (15732480 <<< 64))
        (bucketFromLimbs [6474831181539639489, 13510801491769145, 4024776684027411045, 13892831090604819534, 4126704637783080076, 140728529167173, 215524819010628, 11807213882319768832, 16762013946075999008, 3305048765])
        (bucketFromLimbs [4088768914336645361, 307370675373289667, 106719522478225, 13140659291746472222, 153685340916059864, 307652153303032355, 246303060069034, 224413902526026530, 1908])))
    (.split (9838200539736641809 ||| (15737378 <<< 64))
      (.split (5711963490412859889 ||| (15737378 <<< 64))
        (bucketFromLimbs [18138424426768826609, 4900197870562225051, 729876713533621473, 12754389028858494976, 18296427541233664, 6921258592557334529, 6917810506376151052, 1625407489])
        (bucketFromLimbs [13584792918640754929, 1378382963284146984, 2459284396650271521, 12099107487744, 6105998989000325444, 299071726223360, 18159688286023778304, 0]))
      (.split (17294095832675455249 ||| (15748932 <<< 64))
        (bucketFromLimbs [14919610226718277873, 11510637698075387243, 19140302425919162, 4629981895135117383, 9923119722310680641, 129246272852361, 18159776541436624965, 17016096962146205696, 4012881311])
        (bucketFromLimbs [12966488512637894897, 461056013127190862, 71542130088631, 18058590084835053854, 4126423162210276120, 7746591305400122245, 6913992882549620736, 13839263807822430208, 0]))))
  (.split (5711956456586023185 ||| (15763592 <<< 64))
    (.split (1099142192442577169 ||| (15763592 <<< 64))
      (.split (1081130139557761521 ||| (15763592 <<< 64))
        (bucketFromLimbs [13680592642637496561, 11222407321990602380, 18014401728436634, 126382268236226143, 9570149810120097, 4900197872712203331, 17633])
        (bucketFromLimbs [6609941231960785137, 153685341226436457, 144396666087322883, 5696216143144943617, 16294870221808748711, 356068564253335554, 17400501860153950841, 4043104823]))
      (.split (5711954110204285713 ||| (15763592 <<< 64))
        (bucketFromLimbs [6663984702367138033, 4612811920951228649, 70450028203511, 70305141755890, 248696109339184, 1149262334168981246, 13681935668487598053, 3219094462])
        (bucketFromLimbs [1902342911571984625, 144396666741388977, 9851624184939009, 1081145385562603589, 1378403993406934561, 37525701853184, 184617729])))
    (.split (1081137174141669649 ||| (15781068 <<< 64))
      (.split (1081130138412716305 ||| (15763656 <<< 64))
        (bucketFromLimbs [2209995061116731633, 307652149549145947, 153685337355651209, 312718702883824163, 19421774038379213, 18014398514004105, 12733964965542609083, 16141712654436794368, 0])
        (bucketFromLimbs [7320955819258478833, 307370678323675173, 4631107795041961031, 65978084211849, 1516878035075538979, 14143277844884630695, 13585460416036782084, 2459809822481168453, 288206032478423109, 0]))
      (.split (5711954110204285201 ||| (49318024 <<< 64))
        (bucketFromLimbs [18292860385465729265, 76561197566548554, 2534231764835877130, 14143277844884682562, 13585460416036782084, 67835470394013765, 9810045687891166384, 14143277844884620301, 13585460416036782084, 1006745669])
        (bucketFromLimbs [10786086600605180451, 11582695293974529434, 251775923249720, 13836404454729712709, 6924306765278609408, 6143829362627072011, 6916043033381179651, 7367066495551055740, 116027717695179]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d6_1 : LayerTable := .split (1081144287180034321 ||| (586320008 <<< 64))
  (.split (5711958800308572657 ||| (572688520 <<< 64))
    (.split (1081130139557761521 ||| (572688520 <<< 64))
      (.split (1080881777633858033 ||| (572688520 <<< 64))
        (bucketFromLimbs [962979117716677155, 3194178038363460963, 14839241474841072136, 4154044114876760064, 18124236714619707665, 56053814696702, 105490568777713, 206711344267328])
        (bucketFromLimbs [18004413278313718308, 306526253932573309, 3146063359636407361, 4015693258100317109, 5692918269686619133, 12754389028858494976, 5053962393183518720, 0]))
      (.split (1099142191870054897 ||| (572688520 <<< 64))
        (bucketFromLimbs [12236991009807344164, 3837348360968270183, 615027518512051521, 14143277844884620357, 5235718468451483652, 13566812694534702709, 17400501860153998340, 4043104823])
        (bucketFromLimbs [8532569502120354340, 1148699384184023753, 16141464014985179105, 3837348361506246402, 792927108316804417, 12890064108013092864, 153971506695831552, 0])))
    (.split (1080939020689543441 ||| (586320008 <<< 64))
      (.split (17294095833247977745 ||| (586288896 <<< 64))
        (bucketFromLimbs [7990730176247308836, 466404036484639677, 19421773501631729, 18014398514004105, 12733964965542609083, 11575113142203973632, 58546796440133922, 14819470737050322497, 16300955589171774056, 3841795703])
        (bucketFromLimbs [10147610244352385779, 307370675371358381, 88009787053137, 202854346063039, 16064731017672015941, 292233994341200761, 92407385013274, 105490568777713, 246359665947729]))
      (.split (1081130139557761297 ||| (586320008 <<< 64))
        (bucketFromLimbs [143427569034142452, 1149825279933053646, 11222407321918712745, 4900197872172873658, 729876713533621473, 12754389028858494976, 5053962393183518720, 0])
        (bucketFromLimbs [12822467894965641972, 1081145388779497079, 1378403993406934561, 37525701853184, 4694542451781, 211126705390660, 77469544153653]))))
  (.split (1081137173569147377 ||| (1145307648 <<< 64))
    (.split (5711970894936477969 ||| (586320008 <<< 64))
      (.split (5711954110776807697 ||| (586320008 <<< 64))
        (bucketFromLimbs [13615101429382849268, 18014401913224311, 264968917741947, 4617544400260186116, 2301673528244633600, 16204444052836450304, 15535148433408, 320934689])
        (bucketFromLimbs [7961465712269533940, 792915010469880573, 13043271290847234817, 307654498891903714, 615027518512038435, 932533714603213893, 38562368162104953, 69]))
      (.split (1081139372592402705 ||| (1145307376 <<< 64))
        (bucketFromLimbs [12623184710970319604, 4901605247591177967, 5516101551206371347, 1206923726706311168, 96165914173190, 13844199531438083328, 4603133885453238272, 4328587264, 4328587777])
        (bucketFromLimbs [10855361423534998598, 4126423161803790885, 105264407429698, 5119086593, 210975485776130, 4362142209, 283678362108417, 11262808558406729728, 2146472886])))
    (.split (5711963490412859889 ||| (1145315874 <<< 64))
      (.split (17908563982964306931 ||| (1145310976 <<< 64))
        (bucketFromLimbs [4632580284168619078, 67553998165435905, 9228044096399837750, 7677058549612675072, 11086749649833328641, 123228771093945, 4679577838233781862, 141748666368, 193])
        (bucketFromLimbs [17175004091543798854, 2459246873668328767, 15599624684566688547, 1378664439275495414, 14373180655306302205, 7998902017999306752, 58554182598656, 18159776541436624965, 0]))
      (.split (1081137174141669649 ||| (1145316082 <<< 64))
        (bucketFromLimbs [2311960423332267078, 1153202980119422344, 16141464014449348609, 58546799165689602, 1220680786404739510, 6981072009539158016, 15535148433408, 320934689])
        (bucketFromLimbs [11665806793489728582, 4631107795110871937, 277096199667917, 6898644618045438276, 299071726223360, 17222274061296599040, 17724229494171500544, 2459528350006062782, 536945248]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d6_2 : LayerTable := .split (1081130139557761297 ||| (17195632776 <<< 64))
  (.split (17293822633828234227 ||| (2290634564 <<< 64))
    (.split (17293897675496829747 ||| (2290618112 <<< 64))
      (.split (1081130139557761521 ||| (1145342088 <<< 64))
        (bucketFromLimbs [4397162314204333126, 13681935668487391437, 144396666271660990, 144398866370789377, 1100285834285809665, 3837406910785523491, 0])
        (bucketFromLimbs [400780599161406534, 4631107795720640990, 61287836792901, 4823154066651283968, 9261969443360128922, 44717347293525, 13767922170462946373, 11582695295443049131, 41706675319907, 2162913]))
      (.split (17601193308396270387 ||| (2290618112 <<< 64))
        (bucketFromLimbs [14100349731480897675, 1170372953460592960, 9063685380422823484, 1463953698924318708, 4918212268334719550, 153685337569449283, 246172457746981, 2162913])
        (bucketFromLimbs [10104254177224001675, 1170372956682048906, 3684826445248523836, 10297146249203159299, 18216286732880494322, 137375084675769, 54324670507319521, 0])))
    (.split (5711954110776807697 ||| (8605698184 <<< 64))
      (.split (5711954110204285425 ||| (2290657962 <<< 64))
        (bucketFromLimbs [74452824183179403, 2459246875748719117, 14984883335430615843, 153685340487585510, 36357757998161, 15515862722569263975, 14143277844884659060, 13585460416036782084, 1006745669])
        (bucketFromLimbs [4705583849587902604, 4919619644701667125, 14450322480468079414, 3759098322560753665, 4028996317590748219, 13892831090604832645, 7379147993674710156, 7204932857187621207, 16141712654436794368, 13278226374046580736, 15361]))
      (.split (5711954110204285201 ||| (9176254600 <<< 64))
        (bucketFromLimbs [8859861780352794627, 241905325644966, 9873873569949950259, 307370675170780459, 4631107795041961031, 65978084211849, 5139671343239790801, 307370674633934724, 4631107795041961031, 65978084211849])
        (bucketFromLimbs [13661201516907855875, 140740061877749, 7109151010119557427, 234469553248206834, 281406311761121, 9911960033998693784, 13598056133481750545, 7411234834430707982, 13892831090604810254, 7379147993674710156, 7204932857187621207, 0]))))
  (.split (1081132483464859921 ||| (34946058376 <<< 64))
    (.split (1081132485754949905 ||| (34375475746 <<< 64))
      (.split (1081127794505617681 ||| (17766189192 <<< 64))
        (bucketFromLimbs [4240013116450603013, 211116410363417, 4323939726907752517, 16141712654436794368, 842918582579036160, 39501437831431, 211126705390660, 4323939726907752517, 14401108700226977792, 4318715725651])
        (bucketFromLimbs [10298948959234424837, 210989841625646, 4323939726907752517, 17189147967480856576, 145268588373851, 7109151010119557427, 234469553248206834, 281406311761121, 9911960033998693784, 13601433841792213009, 11717797416851097900, 57356]))
      (.split (1081132484037382417 ||| (34375501960 <<< 64))
        (bucketFromLimbs [11640159389987438601, 140758691347504, 8934565506816753733, 9225773984573292544, 14770894471847739392, 8955759999099880445, 2311303630633843717, 250674809707692, 246302988501538])
        (bucketFromLimbs [8893639164107489289, 277103086017247, 246302988501538, 9873873569949950259, 307370675170780459, 4631107795041961031, 65978084211849, 5139671343239790801, 307370674633934724, 3221537863])))
    (.split (5711963490412859665 ||| (68735214114 <<< 64))
      (.split (1081137173569147377 ||| (35505054242 <<< 64))
        (bucketFromLimbs [14952575006891311113, 276976517279476, 6987034157494903123, 461056015678854192, 1378664438613583467, 281450636529628, 6919555651768510056, 4293631669102116864, 614741349671588272, 2148042895])
        (bucketFromLimbs [13574262638580727817, 281442860474510, 17376991035392458960, 9840093091036463080, 9444463522890153992, 7320601196438325641, 16145404689223064787, 5289685406836064256, 11534957786696435126, 8974760145221648384, 64516]))
      (.split (5711954110204285425 ||| (69292165256 <<< 64))
        (bucketFromLimbs [4307567883959992337, 246344237800619, 246302988501538, 4323939726907752517, 16141712654436794368, 842918582579036160, 39501437831431, 211126705390660, 4323939726907752517, 0])
        (bucketFromLimbs [10366503726743814161, 281389657271967, 211126705390660, 4323939726907752517, 17189147967480856576, 145268588373851, 7109151010119557427, 234469553248206834, 281406311761121, 9911960033998693784, 24593]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d6_3 : LayerTable := .split (1081130138412716305 ||| (274893670536 <<< 64))
  (.split (1081031620452880657 ||| (274893644322 <<< 64))
    (.split (1081137174141669649 ||| (138584260848 <<< 64))
      (.split (5711956455256428817 ||| (137454717064 <<< 64))
        (bucketFromLimbs [11775268925006217249, 140861780000152, 18159776541436624965, 11472173857711325184, 153685338961547330, 4631107795578708515, 65978084211849, 246302988501538])
        (bucketFromLimbs [9871104331751882785, 56352679791, 211126705390660, 4323939726907752517, 14401108700226977792, 4318715725651, 211126705390660, 4323939726907752517, 17189147967480856576, 145268588373851]))
      (.split (1081137173569147153 ||| (274893636096 <<< 64))
        (bucketFromLimbs [4951841223200866337, 140810448314084, 234192545092010193, 10834646507056070640, 105628438518562, 14066510341340790816, 100588689685554, 12297744951719781992, 16294870221808762879, 8909527918858788866, 9245596301701212730, 0])
        (bucketFromLimbs [11451257958008160321, 171363136217790, 10275680477712616705, 461058361199202337, 461056015610340421, 71542130088631, 18058590084835053854, 1378664439560852248, 14373180655306302205, 0])))
    (.split (1081137173569147153 ||| (274893644386 <<< 64))
      (.split (1081137174714192145 ||| (274893644322 <<< 64))
        (bucketFromLimbs [11955414971697922113, 65956417896312, 691489734721, 1063130991320629312, 1378403993406934721, 37525701853184])
        (bucketFromLimbs [11955414971697922113, 66231304191928, 281754158039105, 13838928393120579584, 13997813556041498629, 1153202981189773498, 16141464014449348609, 18014402519355138, 8160654975386355574, 0]))
      (.split (1081127793360573201 ||| (274893670536 <<< 64))
        (bucketFromLimbs [12189884520651096129, 66849825555545, 13143871015263888792, 3530839639914995518, 1387410157574569969, 18293866868882072112, 2302236495378055168, 13825905440210288640, 0])
        (bucketFromLimbs [4577786953997549633, 171361534565721, 18295874025234465, 4299227136, 4299227201, 245882068861376, 150328377379]))))
  (.split (1080865009813098769 ||| (275450595464 <<< 64))
    (.split (5711954110776807697 ||| (274893670536 <<< 64))
      (.split (1081130413290623249 ||| (274893670536 <<< 64))
        (bucketFromLimbs [4577786953997549633, 171782479372155, 18401708352313753761, 16222339006464, 2459246871841936161, 13564560877541138977, 48128])
        (bucketFromLimbs [4577786953997549633, 211374131995037, 4694542451781, 246302988501538, 42293261042775, 17384143875672571968, 16141712654436794368, 15990520770044690432, 24579]))
      (.split (1081127793360572689 ||| (274927224968 <<< 64))
        (bucketFromLimbs [9208894745817972801, 242171637997640, 6777704759940546624, 16294870221808787450, 504686561682579458, 281054115792991, 10491638176002154531, 16369741388792735915, 15512204401141580311, 675826577353801728, 73093155169])
        (bucketFromLimbs [11982035080771207233, 82446345231218, 16208912677474787347, 2996056060689121280, 1221337597737963551, 12937546771360514048, 7320601194576114464, 6773015160988472923, 4787140499144704, 0])))
    (.split (1117156590379536657 ||| (275450595464 <<< 64))
      (.split (1081127794505617905 ||| (275450595464 <<< 64))
        (bucketFromLimbs [10050968903466876993, 241802822928716, 245885804142594, 18296152659066977, 280787786137600, 3837348357754392193, 13633])
        (bucketFromLimbs [10051250378443587649, 206900853451150, 2074532446691, 2349418742307, 4694542451781, 7116977931897, 17384143875672571968, 54044024461393920, 65376]))
      (.split (17294095832102932753 ||| (275464195840 <<< 64))
        (bucketFromLimbs [10118804372854145089, 223187659893790, 4546694913, 3545916193535508309, 4662281948654206976, 18295876707172403, 18296977318019329, 90353746696994817, 18401709451867390593, 18302215495036698624, 123496676054392])
        (bucketFromLimbs [10636441321804660801, 206622010687867, 35120750858225, 246298121003010, 691489734721, 1063130991320629312, 3777]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d6_4 : LayerTable := .split (1081137173569147153 ||| (824649458210 <<< 64))
  (.split (17293860154948653329 ||| (277168525056 <<< 64))
    (.split (1081137173569147153 ||| (276023223026 <<< 64))
      (.split (1081137173569147153 ||| (275464226952 <<< 64))
        (bucketFromLimbs [10636722796781371457, 244074427756911, 18014399082078753, 135952416905411647, 153966812292383685, 307652149580596293, 71633033])
        (bucketFromLimbs [10636722796781371457, 223050493575278, 17384143875672571968, 13838928393120579584, 13887694150804979717, 211090129764531, 2785808224987783507, 2392255830354475624, 18442911901071279305, 351565823633063936, 4293919552]))
      (.split (17293822633813554163 ||| (277168525056 <<< 64))
        (bucketFromLimbs [16200821846630072385, 246499083419847, 12024168196585554096, 7379147992127796898, 9223278210574227868, 16141712654436794368, 13733964958743724032, 258361818860357, 246302988501538, 2441739406627823634, 0])
        (bucketFromLimbs [9682666019214786625, 225390391886637, 17166613738103505089, 281406270865408, 141751812337, 18636689580337, 286200303])))
    (.split (1081130139557761297 ||| (549771577480 <<< 64))
      (.split (1081137173569147153 ||| (292073513506 <<< 64))
        (bucketFromLimbs [9682947494191497281, 153852649502019, 1161685909701198370, 18636132777984, 10674917096565611436, 11129239112752600952, 8904526238312030727, 4918287314028885866, 17269859847046823936, 4315162263601812086, 0])
        (bucketFromLimbs [4600305209834012741, 206701066018197, 246302988501538, 5319960586845167923, 58828270668456375, 292742913742406673, 16096991225827098608, 1374813461262824208, 13892831090604819612, 7379147993674710156, 7204932857187621207, 0]))
      (.split (1081127793360572689 ||| (550328502472 <<< 64))
        (bucketFromLimbs [4938079047380959361, 211649035068765, 4323939726907752517, 16141712654436794368, 842918582579036160, 39501437831431, 211126705390660, 4323939726907752517, 4662281948654206976, 3206299699])
        (bucketFromLimbs [10537643742429708417, 281458381991855, 211126705390660, 4323939726907752517, 14275007429624266752, 4799722702003, 211126705390660, 4323939726907752517, 17531351698142920704, 4619582846514616072, 0]))))
  (.split (1081127793360572689 ||| (825218992264 <<< 64))
    (.split (1081127793612230929 ||| (825206409352 <<< 64))
      (.split (17908841871343292689 ||| (825206378240 <<< 64))
        (bucketFromLimbs [5298371140764369089, 207233690723545, 246302988501538, 612219761040883985, 2315694637675577612, 10280059006293976867, 16137233621986586932, 2151885581456531184, 214770209])
        (bucketFromLimbs [10771553090233696449, 206278395478235, 35120750858225, 246298121003010, 141733920961, 1027102194310054080, 3649]))
      (.split (1081141863673434385 ||| (825206409352 <<< 64))
        (bucketFromLimbs [10771834565210407105, 243730812547279, 54043196101042721, 99923619894836543, 153966812283994821, 307652149580596293, 307652149616380041, 71633033])
        (bucketFromLimbs [10771834565210407105, 222706878365646, 17420174321984143552, 13730840352787857408, 13887694150804979589, 211090129764531, 54325911763353649, 1104300920037965873, 83962859003779, 7304265121889124544, 3019170206])))
    (.split (5711954110776807697 ||| (1030808963208 <<< 64))
      (.split (1081130138412716305 ||| (826924387532 <<< 64))
        (bucketFromLimbs [11357306983548190913, 207107121985774, 15113784312432584088, 1233423348218915311, 13981691215180001020, 10208424143402094580, 202897600217307, 12297585440642900515, 16294870221808747587, 57346])
        (bucketFromLimbs [14463510270683709633, 149918991657034, 16974769846376923184, 273379924763167, 18159776541436624965, 11764993809388470272, 2311022155657134849, 36272827398059, 246302988501538, 4323939726907752517, 0]))
      (.split (1081137174714192145 ||| (1030825714210 <<< 64))
        (bucketFromLimbs [10244734342494486769, 242996346170168, 3977280851061113088, 11582695294023642026, 251775923249720, 13836404454729712709, 6924306765278609408, 13059590916736569355, 7132878421574596734, 116096382644715])
        (bucketFromLimbs [18342943798149054705, 138540463215926, 9222784887499864389, 14124634538680516608, 8103971343850209280, 8757812428057484663, 140743570777107, 6663767188013975809, 292233994341214721, 92407385013274]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d6_5 : LayerTable := .split (5711954110204285201 ||| (1030825740936 <<< 64))
  (.split (3396540952927473937 ||| (1030825740424 <<< 64))
    (.split (1081130139557761297 ||| (1030825740424 <<< 64))
      (.split (1081127794505617681 ||| (1030825740424 <<< 64))
        (bucketFromLimbs [6333926513651548401, 281310745760326, 246359665947729, 1149825279934399553, 11222407321918712745, 4900197872172873658, 17409])
        (bucketFromLimbs [6334207988628259057, 247091667759689, 283678294933793, 9900050677760, 194616531812416, 76971312742849, 150328377379]))
      (.split (1081132484609904913 ||| (1030825740424 <<< 64))
        (bucketFromLimbs [6334207988628259057, 175777028863629, 1241245548769, 937030197469839873, 1378403993406934273, 37525701853184])
        (bucketFromLimbs [6334207988628259057, 177976119228557, 77538265727557, 211126705390660, 77469544153653, 206728524660804, 17365002993136238656, 11810513719201562624, 25635])))
    (.split (5711958800308572433 ||| (1030825740424 <<< 64))
      (.split (5711954110237839633 ||| (1030825740424 <<< 64))
        (bucketFromLimbs [8649621147050115313, 211109047162611, 2012660417325703202, 2301673528244633600, 16141393658053263360, 81346268284125184, 4328587264])
        (bucketFromLimbs [10965315780448682225, 258239449150231, 2459246871841936161, 792927108316799521, 12880493666744926208, 9851920539910144, 153971506695831552, 0]))
      (.split (17293897675448455441 ||| (1030825740424 <<< 64))
        (bucketFromLimbs [10965315780448682225, 251127017913247, 7116977931897, 296361721925, 9026736555931696522, 14553515963194802176, 2162025793083962243, 3044491901391605505, 62720])
        (bucketFromLimbs [4101267002677592305, 35368413260187, 122828006141943, 1157183624405386308, 4729654519351214080, 126382268769706517, 5044395800352851713, 13836399764482293760, 13278226374046580736, 15361]))))
  (.split (17908563982949626675 ||| (1031043829572 <<< 64))
    (.split (1081127793360572689 ||| (1030829934728 <<< 64))
      (.split (5711954110455943441 ||| (1030825871496 <<< 64))
        (bucketFromLimbs [7564610174973968625, 255526411048044, 6769735980615467010, 792915013545632297, 13350644310467414785, 1081161882515059972, 12197362463477661696, 1081161882515025153, 0])
        (bucketFromLimbs [10970945322932699377, 47422058083115, 5629589729247235, 2459246874486550729, 39406621293552161, 16282872064242335955, 13836399764482293760, 13278226374046580736, 45036138007641089, 13824995132672557307, 0]))
      (.split (5711954110204285201 ||| (1030842517640 <<< 64))
        (bucketFromLimbs [11145461139937231089, 242021421954455, 5049597976292360369, 307370674646517476, 4631107795041961031, 65978084211849, 4599231141555208209, 307370674636030916, 4631107795041961031, 65978084211849])
        (bucketFromLimbs [10657696616353431793, 255072291893355, 246302988501538, 4323939726907752517, 16141712654436794368, 121009758789435392, 166023287461636, 16141714999560503843, 3692981067832492032, 16657])))
    (.split (17908563983236796689 ||| (1031043871812 <<< 64))
      (.split (17908839527436194065 ||| (1031043870720 <<< 64))
        (bucketFromLimbs [16023992566145941745, 152890527934809, 238030629173917, 12663470255529566399, 461058361199221877, 307370678326322245, 106719522478225, 13140659291746472222, 3632041688])
        (bucketFromLimbs [7014436783108784369, 44564950559368, 16141717344684213317, 388158683024130048, 18212275419309361860, 153966815356040508, 17832263093901918754, 3692981067832492032, 17220657895704641809, 0]))
      (.split (18216210200859185425 ||| (1031043872904 <<< 64))
        (bucketFromLimbs [8243924171485217009, 9388810584574, 14693972118129017924, 17220657895704660115, 9904730145432666112, 461058361199220860, 1233423351989850919, 15211183293660720892, 55420])
        (bucketFromLimbs [10946351413019672817, 281312356643403, 211126705390660, 86850038991549, 206728524660804, 3531282003050184773, 1081178375441154048, 19422361808076800, 0]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d6_6 : LayerTable := .split (17908639024618248601 ||| (1031364808448 <<< 64))
  (.split (17294096106980839697 ||| (1031364808448 <<< 64))
    (.split (5711963490985382161 ||| (1031364808448 <<< 64))
      (.split (1148691169124749585 ||| (1031364808448 <<< 64))
        (bucketFromLimbs [10887664013521649905, 149517251819762, 18159776541436624965, 17581411127894802432, 14143277844884651005, 11220163218221613060, 152817682525545, 4967829177707331761, 0])
        (bucketFromLimbs [12977341937202954481, 52761822332401, 105560632549377, 2243739737890692899, 6639713664253493248, 13835445087670139874, 1018111487731851489, 21032775778304]))
      (.split (10991277659330122001 ||| (1031364808448 <<< 64))
        (bucketFromLimbs [17536392134985449713, 227874044617664, 360287970374257409, 94287412768510, 105560632549377, 9189021153397390149, 3029834604090490880, 8447869713937076359, 39038])
        (bucketFromLimbs [8352145124188422385, 12684327462235, 17615126957989699636, 1153031701995847680, 2018030453386182656, 75734299246592, 18014398679419649, 2969612607])))
    (.split (17908563983808663825 ||| (1031364808448 <<< 64))
      (.split (17601466506670969329 ||| (1031364808448 <<< 64))
        (bucketFromLimbs [10690639230700552433, 48368549201591, 279181328449, 4949814229437841585, 258679450692157440, 1002897687072211251, 10987094242230491564, 6917810502886271097, 1625407489])
        (bucketFromLimbs [10979995506759106801, 69276903772867, 2459246871841936161, 1460015394302468641, 3940649870891964, 1207809128220507163, 5149359522376121473, 0]))
      (.split (17908639024584528145 ||| (1031364808448 <<< 64))
        (bucketFromLimbs [11287084706350432497, 141747247490836, 9043509526906604289, 2846599874479160705, 7638238004884013056, 16640831616511442944, 15466413228032])
        (bucketFromLimbs [11287084706350432497, 159547022371668, 14435385082067, 37533719204899, 75020193759243]))))
  (.split (18216210200859185425 ||| (1031364808448 <<< 64))
    (.split (17908837663420387601 ||| (1031364808448 <<< 64))
      (.split (17908639025662464273 ||| (1031364808448 <<< 64))
        (bucketFromLimbs [11287084706350432497, 124306815773524, 1146756269951, 2693171397714248503, 38281627631616, 173083217])
        (bucketFromLimbs [11287084706350432497, 253350540340052, 4918212268637889057, 2540350426893534273, 4677290754048, 211353003537530, 75253273395249]))
      (.split (17908844294849892625 ||| (1031364808448 <<< 64))
        (bucketFromLimbs [11287366181327143153, 134857939132850, 208781581681186, 1018111487731826913, 21032775778304, 159033362414117409, 37028969])
        (bucketFromLimbs [11287366181327143153, 64879046272587, 75339175362629, 206728524660804, 18262372809974939760, 2522594946256732160, 105557411274913, 1180649847453])))
    (.split (10342789807256572177 ||| (1031364824900 <<< 64))
      (.split (5711963490412859665 ||| (1031364823040 <<< 64))
        (bucketFromLimbs [10744682701106905329, 48368553396087, 17295462110285075378, 13892831090604799730, 878483406542109836, 878537009027690689, 14555383599456256000, 8757812428980263867, 140743570777107, 6715824872811594172, 49664])
        (bucketFromLimbs [12117784729185681649, 149537867846284, 1067657474761360129, 11542444438693348337, 6917810505303212079, 4608589795294298113, 70324718518237, 2266258766835425139, 6946626946279342080, 8227]))
      (.split (17294095833247977745 ||| (1031364824900 <<< 64))
        (bucketFromLimbs [8429058462222385393, 83345147340533, 12697327551100559412, 1153106744809488384, 6981072009539158016, 15535148433408, 2459246871841936161, 8737])
        (bucketFromLimbs [10749819645201744113, 205892104619922, 12803931167423201521, 258679450692157440, 461339836175876403, 307370674603886183, 12906842035267, 1095234289679, 235998737]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d6_7 : LayerTable := .split (1080939016948414063 ||| (1031364839560 <<< 64))
  (.split (1080863976407240977 ||| (1031364839560 <<< 64))
    (.split (17908563983993868561 ||| (1031364824900 <<< 64))
      (.split (17908563982949637973 ||| (1031364824900 <<< 64))
        (bucketFromLimbs [11364279519361106161, 155168178383022, 14435385082067, 37533719204899, 2561])
        (bucketFromLimbs [11364279519361106161, 23755064092846, 8242042263417, 2924543828570407179, 37525701853184, 184617729]))
      (.split (17908844585762623761 ||| (1031364824900 <<< 64))
        (bucketFromLimbs [11364279519361106161, 5018126592175, 17936429942669666177, 122441615018688980, 153966812289237861, 159033361877369925, 19421773430064233, 4522121])
        (bucketFromLimbs [11364560994337816817, 135831932774442, 296361721925, 15394929615784711970, 13892831090604796566, 2459809825702575244, 16583916053663598660, 4842495499372134400, 21750])))
    (.split (1080881503901030809 ||| (1031364839560 <<< 64))
      (.split (1080864253903048977 ||| (1031364839560 <<< 64))
        (bucketFromLimbs [11041772160271253745, 35233023706027, 285697103978667009, 3096271988458487, 18014398524227584, 18295877699435583, 65])
        (bucketFromLimbs [11041772160271253745, 212188392113307, 27561759477264, 67835473497744190, 4900197869772934625, 966367659009, 34729]))
      (.split (1080897996575412497 ||| (1031364839560 <<< 64))
        (bucketFromLimbs [11041772160271253745, 47263678124956, 4503599711323393, 13792273859870751, 63331872644639777, 4909281764054204416, 1009118582363193344, 0])
        (bucketFromLimbs [11041772160271253745, 248675252954572, 103154035264977, 2349418742307, 243953874702893, 72902018969042959, 4677219443233]))))
  (.split (1080991745976504593 ||| (1031364839560 <<< 64))
    (.split (1080951115317448977 ||| (1031364839560 <<< 64))
      (.split (1080939020689543665 ||| (1031364839560 <<< 64))
        (bucketFromLimbs [11042053635247964401, 9399957391340, 2478196130881, 6124969426790907969, 171195713650688, 15663119])
        (bucketFromLimbs [11042053635247964401, 4726550562797, 99079952011362529, 3479323478589505488, 79094519995311621, 279172935436, 4039171838]))
      (.split (1080956561872851217 ||| (1031364839560 <<< 64))
        (bucketFromLimbs [11042053635247964401, 16821547569901, 88722504745137, 211126705390660, 149159919223009, 72339071270653696, 257])
        (bucketFromLimbs [11042053635247964401, 72708597880801, 1153202980156154401, 12519726588624900097, 1441444355146558656, 186907274390800897, 2839816248513067884, 6549])))
    (.split (1081127794505617689 ||| (1031364839560 <<< 64))
      (.split (1081127793364767217 ||| (1031364839560 <<< 64))
        (bucketFromLimbs [11042053635247964401, 175906354058142, 9384789870729, 272112807328701, 9384789870729, 21393880716085, 691489734721])
        (bucketFromLimbs [11042053635247964401, 207244524237726, 792915009452704641, 3531157463199910657, 4393818587136, 2533274790592515, 0]))
      (.split (1081127794522394897 ||| (1031364839560 <<< 64))
        (bucketFromLimbs [11042053635247964401, 125153948575, 279172874273, 6601364734337, 36310276164812928, 129])
        (bucketFromLimbs [11042053635247964401, 2186771805087, 216454257191224833, 966367642369, 1153202979652830465, 16141745498015928321, 57346]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d6_8 : LayerTable := .split (1081137174714192369 ||| (1031364839560 <<< 64))
  (.split (1081132483464860049 ||| (1031364839560 <<< 64))
    (.split (1081128617994293521 ||| (1031364839560 <<< 64))
      (.split (1081128068238479857 ||| (1031364839560 <<< 64))
        (bucketFromLimbs [11042053635247964401, 4895388579, 21475426309, 107377393689, 206573901119520, 691489734721])
        (bucketFromLimbs [11042053635247964401, 206969646330846, 1378382961199615681, 2459284396650271521, 13530145643900960768, 4935176328031567872, 13547034657903607808, 0]))
      (.split (1081132466284990737 ||| (1031364839560 <<< 64))
        (bucketFromLimbs [11042053635247964401, 1087260177567, 1103840215297, 206857373417506, 792915010549531649, 17922921195045390881, 13564560877541193438, 48128])
        (bucketFromLimbs [11042053635247964401, 211110124435426, 1970329131548680, 38654705671, 141733920793, 65])))
    (.split (1081132484538601745 ||| (1031364839560 <<< 64))
      (.split (1081132483498414353 ||| (1031364839560 <<< 64))
        (bucketFromLimbs [11042053635247964401, 213309148608482, 17879290658099824129, 141736083456, 36310271999934529, 72340172821233793, 0])
        (bucketFromLimbs [11042053635247964401, 215508238972898, 504684633309381633, 9289778038048737, 17596749512704, 1216253374620569377, 4321]))
      (.split (1081132530994861407 ||| (1031364839560 <<< 64))
        (bucketFromLimbs [11042053635247964401, 5640035088355, 1666613337273731841, 11070692317596751649, 3659204762048930, 1227512390615040007, 75045963567380])
        (bucketFromLimbs [11042053635247964401, 211659897944162, 554067624065, 1103840215297, 75193142018083, 1765285364123, 207295473451144, 1155613697]))))
  (.split (1098878377530429713 ||| (1031364839560 <<< 64))
    (.split (1081144433208922385 ||| (1031364839560 <<< 64))
      (.split (1081141863673434609 ||| (1031364839560 <<< 64))
        (bucketFromLimbs [11042053635247964401, 21463022287911, 194616531812416, 77117346087395, 208197448303002, 588428411017, 225])
        (bucketFromLimbs [11042053635247964401, 236979251363947, 2459246871841936161, 13864052400244924961, 4963323035424702004, 11137034813440, 269530492502050]))
      (.split (1081144579422359825 ||| (1031364839560 <<< 64))
        (bucketFromLimbs [11042053635247964401, 223187941966558, 21475426309, 1018111487731826913, 21032775778304, 792915009966514721, 2817])
        (bucketFromLimbs [11042053635247964401, 17065026110247, 206728524660804, 3781093725992648708, 13836399764482293760, 4307125455062040576, 14143277844884635649, 896779516318367748, 4228057149])))
    (.split (1099158684544471313 ||| (1031364839560 <<< 64))
      (.split (1099142192125907217 ||| (1031364839560 <<< 64))
        (bucketFromLimbs [11059786558780735729, 241871624197212, 246298121003010, 691489734721, 1063130991320629312, 18296152659070657, 0])
        (bucketFromLimbs [11060068033757446385, 244211880342623, 18014399082078753, 135952416905411647, 153966812292383685, 307652149580596293, 466404036481190025, 108596465]))
      (.split (1148686478127075601 ||| (1031364839560 <<< 64))
        (bucketFromLimbs [11060068033757446385, 223462832456606, 17349239655694532612, 4968878541266288640, 14143277844884636797, 18193135394571206660, 13792278086481975, 87348088995985, 215524819010628])
        (bucketFromLimbs [11109607629658521841, 17511732069743, 206728524660804, 7209282127914467344, 18159705878478258176, 12886432176509288448, 8803234582158701579, 2359657514913503990, 83817915]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d6_9 : LayerTable := .split (5711954110455943665 ||| (1031364839560 <<< 64))
  (.split (5711727816698958097 ||| (1031364839560 <<< 64))
    (.split (5711706784797949711 ||| (1031364839560 <<< 64))
      (.split (5711690292123531407 ||| (1031364839560 <<< 64))
        (bucketFromLimbs [15654021128652062961, 7114160100, 18157660716993806400, 3466100562775506944, 4222189075177477, 248631378771968, 1633])
        (bucketFromLimbs [15672879952091676913, 12166860866680, 17344170237330718785, 1026498166784, 67553994467247169, 1013309920397819295, 487669026]))
      (.split (5711707819868098833 ||| (1031364839560 <<< 64))
        (bucketFromLimbs [15672879952091676913, 12166810473337, 18627573121265, 149159919223009, 3386723412457052025, 1103823437824])
        (bucketFromLimbs [15672879952091676913, 68307200480362, 792915009966514721, 12880014558814538497, 2017909505496494528, 1684631240306593281, 18293866868882077008, 0])))
    (.split (5711954110204285201 ||| (1031364839560 <<< 64))
      (.split (5711778188343841041 ||| (1031364839560 <<< 64))
        (bucketFromLimbs [15672879952091676913, 65971239498858, 2349418742307, 2401228362287, 792633534488577089, 16068280520873685698, 1252282931594981568, 4273])
        (bucketFromLimbs [15672879952091676913, 105846932756654, 12099292039937, 53589942284477, 9384789870729, 96180136793977, 1970329131548680, 7]))
      (.split (5711954110206382353 ||| (1031364839560 <<< 64))
        (bucketFromLimbs [15673161427068387569, 277113979303020, 141733920793, 1653562409025, 17879290658099824129, 0])
        (bucketFromLimbs [15673161427068387569, 277354501665900, 36310271999934529, 72340172821233793, 2203351842816, 504684633309381633, 2017]))))
  (.split (5711958801453617425 ||| (1031364839560 <<< 64))
    (.split (5711954247643238673 ||| (1031364839560 <<< 64))
      (.split (5711954111533879793 ||| (1031364839560 <<< 64))
        (bucketFromLimbs [15673161427068387569, 13201392366700, 1090152585068875777, 1216271932920434465, 5639363428352, 63331869929835265, 0])
        (bucketFromLimbs [15673161427068387569, 108168863446125, 562950104484097, 844427356704931, 1407374883749893, 2251799814012937, 4785074890871057, 4009881375]))
      (.split (5711956455828951313 ||| (1031364839560 <<< 64))
        (bucketFromLimbs [15673161427068387569, 277354505860268, 279181328449, 554067624065, 1103840215297, 1112401051683, 1378382961189129985, 4897])
        (bucketFromLimbs [15673161427068387569, 72996875237006, 134545039052311297, 19421776389780603, 1081145385564831881, 1378403993406934561, 37525701853184])))
    (.split (5711970604023746833 ||| (1031364839560 <<< 64))
      (.split (5711963491557904657 ||| (1031364839560 <<< 64))
        (bucketFromLimbs [15673161427068387569, 87436811401392, 196686769226274, 1765285364123, 1550501085321, 1378382961189129985, 2459284396650271521, 0])
        (bucketFromLimbs [15673161427068387569, 92122763918581, 196686769226274, 2349418742307, 3388803187253, 1378382961189129985, 2459284396650271521, 0]))
      (.split (5711970896081522961 ||| (1031364839560 <<< 64))
        (bucketFromLimbs [15673161427068387569, 99235446817645, 194487678861346, 150328377379, 1018111487731826913, 21032775778304, 572596769])
        (bucketFromLimbs [15673161427068387569, 99527513506737, 194487678861346, 150328377379, 296361721925, 17310957907802259464, 101614017083670528, 40814082076442745, 1332826065]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d6_10 : LayerTable := .split (1081127794505617681 ||| (1031364839816 <<< 64))
  (.split (18374761586017374481 ||| (1031364839560 <<< 64))
    (.split (17293897675447537937 ||| (1031364839560 <<< 64))
      (.split (14757186571930112273 ||| (1031364839560 <<< 64))
        (bucketFromLimbs [15722701022969463025, 13150131160512, 2597535086805648464, 4631249118797561856, 2488311964179496960, 14431508221036337986, 15169879757111215108, 1493233218])
        (bucketFromLimbs [6272460159180865777, 185304063679493, 262791047077890, 17582311330386215680, 70648995053568, 3474950074195845172, 1440081974859530240, 17294127478046982144, 0]))
      (.split (17601193308346978577 ||| (1031364839560 <<< 64))
        (bucketFromLimbs [8809112649297297649, 29748321498609, 1074126060364251205, 10284708337446596783, 13855043070686457597, 4630052539830681604, 14848382900818411520, 50368])
        (bucketFromLimbs [9116483323865334001, 245267839091324, 264909537415154, 262791047077890, 296361721925, 5460440860262730428, 1081178375441154048, 17654156994552070144, 0])))
    (.split (1081127793612230929 ||| (1031364839624 <<< 64))
      (.split (18393826843843039505 ||| (1031364839560 <<< 64))
        (bucketFromLimbs [9889976559866216689, 34146753894385, 13472236811111579199, 19140300475086252, 1163975983509, 4631107792089055747, 263858065113088])
        (bucketFromLimbs [11113830029187088625, 206759467468075, 35120750858225, 246298121003010, 691489734721, 1063130991320629312, 3777]))
      (.split (1081137448447054097 ||| (1031364839624 <<< 64))
        (bucketFromLimbs [11114111504163799281, 244211884537119, 18014399082078753, 135952416905411647, 153966812292383685, 307652149580596293, 18295873557825673, 4259969])
        (bucketFromLimbs [11114111504163799281, 223187950355486, 17384143875672571968, 13838928393120579584, 13869679683576020997, 13974032894171, 211126705390660, 4323939726907752517, 4182649962734026752, 4228150435]))))
  (.split (1081132483464859921 ||| (1031365363848 <<< 64))
    (.split (5711954110204285201 ||| (1031364855944 <<< 64))
      (.split (1081132483464859921 ||| (1031364847752 <<< 64))
        (bucketFromLimbs [11330285110911303921, 212209704091106, 4323939726907752517, 4986544420372348928, 307370674651760500, 4631107795041961031, 65978084211849, 18119374602122305025, 14143277844884627965, 49156])
        (bucketFromLimbs [6450387528834089201, 30791162541166, 11316512905832366626, 14143277844884623015, 13585460416036782084, 2152439147913132101, 1825059409040979764, 13836399764482293760, 13278226374046580736, 15361]))
      (.split (1081137174714192145 ||| (1031364857036 <<< 64))
        (bucketFromLimbs [11115026302133076209, 277063516828961, 5768609840118105093, 1230195774512475276, 13835445087670108161, 1018111487731851489, 21032775778304, 572596769])
        (bucketFromLimbs [12272455821593673969, 11729654667236, 4477629754331840581, 12596774651193196544, 201435600297272, 211126705390660, 4323939726907752517, 13826895366857228288, 4404548222811, 211126705390660])))
    (.split (1081132483464859921 ||| (1031373228168 <<< 64))
      (.split (1081127794505617681 ||| (1031369033864 <<< 64))
        (bucketFromLimbs [15695679597004456177, 277113981924540, 4576712799818350601, 307370674635506588, 4631107795041961031, 65978084211849, 4689304508502638641, 18295876710318115, 4900272640641466369, 0])
        (bucketFromLimbs [11222198994736513265, 206969663108702, 4419656156165, 18157660716993806400, 13838928393120579584, 13887694150804979717, 211090129764531, 72340722593890369, 307370675713164417, 3221537863]))
      (.split (17294095832102932753 ||| (1031378456388 <<< 64))
        (bucketFromLimbs [16033452146045485297, 277629417322860, 3635562670134263888, 11582695294047890558, 251775923249720, 13836404454729712709, 6924306765278609408, 13059590916736569355, 17909197533289166974, 56598524421054])
        (bucketFromLimbs [11627244578609037553, 212050989861835, 105490568777713, 246359665947729, 1149825279934399553, 11222407321918712745, 4900197872172873658, 17633]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d6_11 : LayerTable := .split (17908839526291149073 ||| (1032122068992 <<< 64))
  (.split (1081127794505617681 ||| (1031381616776 <<< 64))
    (.split (5711690295864660241 ||| (1031378471048 <<< 64))
      (.split (1081132484037382417 ||| (1031378471048 <<< 64))
        (bucketFromLimbs [11627526053585748209, 12975948807103, 194616531812416, 77117346087395, 209743654355490, 1378382961189129985, 4897])
        (bucketFromLimbs [11627526053585748209, 5571383771139, 4694542451781, 211126705390660, 77469544153653, 206728524660804, 17365002993136238656, 15000030320072589312, 16404]))
      (.split (5711956455256428817 ||| (1031378471048 <<< 64))
        (bucketFromLimbs [16258352370429460721, 31683509918857, 247260193677314, 1378382961189129985, 2459284396650271521, 12099107487744, 196686769226274])
        (bucketFromLimbs [16258633845406171377, 1192606662864, 4694542451781, 7116977931897, 296361721925, 2426087180313755712, 1158344321724887224, 84169030017187, 6899216445602398256, 4154729231])))
    (.split (1081137173569147153 ||| (1031954244130 <<< 64))
      (.split (1081130138412716305 ||| (1031945881736 <<< 64))
        (bucketFromLimbs [11762635073202159857, 212209720869346, 4323939726907752517, 3796422714162348032, 33945715946670, 2349418742307, 18075269430214656708, 7379147991099162681, 9223278210574227868, 16141712654436794368, 0])
        (bucketFromLimbs [6618190265290457329, 216536301285877, 18159776541436624965, 11472173857711325184, 153685338961547330, 4631107795578708515, 65978084211849, 246302988501538, 16307579603871334480, 1611445237]))
      (.split (1081130138412716305 ||| (1031971047560 <<< 64))
        (bucketFromLimbs [17912206541388644593, 1098191147765, 246302988501538, 567183077567168769, 144396663067181245, 2315167009551155201, 16132142213168627712, 9851920539910144, 0])
        (bucketFromLimbs [762788336231645425, 248346218998005, 3459103168166692353, 153685337923729441, 216454260848779811, 7140521696503166587, 1925014400880628738, 1233423349037740864, 15211183293660720892, 55420]))))
  (.split (3458839620199985971 ||| (1033082769152 <<< 64))
    (.split (4490745076642351 ||| (1033082769152 <<< 64))
      (.split (5711956455256428817 ||| (1032510146696 <<< 64))
        (bucketFromLimbs [1820440835251306737, 70357532947363, 211126705390660, 4323939726907752517, 16889366478162558976, 11422952877053, 246302988501538, 4323939726907752517, 16141712654436794368, 0])
        (bucketFromLimbs [11465252883653132529, 254924187155564, 211126705390660, 4323939726907752517, 7101548555084496896, 2458965400239111933, 12682699501165699330, 13762156040357699585, 0]))
      (.split (1152996611273462033 ||| (1033082769152 <<< 64))
        (bucketFromLimbs [12924424660479312113, 223175564516140, 246302988501538, 4967829177707331761, 16141712654436794368, 11387982829021298688, 17373781446971383822, 17220657895704625426, 0])
        (bucketFromLimbs [12978467856007758065, 52771844014510, 211103512436192, 246302988501538, 16148501186064552496, 8862566111006425088, 16294870221808754438, 5954604085796724738, 1642959248])))
    (.split (5711954110237839633 ||| (1033082769152 <<< 64))
      (.split (4922421538165175091 ||| (1033082769152 <<< 64))
        (bucketFromLimbs [15437996202505470193, 35234957513695, 16298042761018872366, 279142255689728, 14835138647606494273, 13762156036528388227, 4991123632953556992, 0])
        (bucketFromLimbs [17537236578813542641, 258445014510405, 70305141755890, 248696109339184, 1149262334168981246, 13681935668487598053, 144396666271660990, 1]))
      (.split (5711958800881094929 ||| (1033082769152 <<< 64))
        (bucketFromLimbs [17537518053790253297, 258242394103097, 1112401051683, 1378382961189129985, 2459284396650271521, 12099107487744, 234208176046626])
        (bucketFromLimbs [17537518053790253297, 21474523718593, 246302988501538, 42293261042775, 296361721925, 1643813267254543616, 262766386348032, 17541754204692]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d6_12 : LayerTable := .split (17447507971956609297 ||| (1033082769152 <<< 64))
  (.split (17293897675769319921 ||| (1033082769152 <<< 64))
    (.split (17293860157797634321 ||| (1033082769152 <<< 64))
      (.split (14973609088943853841 ||| (1033082769152 <<< 64))
        (bucketFromLimbs [17897806023979892977, 263886237248603, 6994526566057975808, 7580758715465596928, 16294870221808737909, 13585460416036790274, 153685338290763845, 3758285347])
        (bucketFromLimbs [10673469276019163377, 246191832796542, 260742318194752, 18295877495689502, 2837551168660439105, 5278535564360951201, 9043647519740930337, 0]))
      (.split (17293897675482149875 ||| (1033082769152 <<< 64))
        (bucketFromLimbs [10673469276019163377, 193561106493342, 105499158974451, 263895711617572, 246199872585738, 2319072333404507907, 11862016])
        (bucketFromLimbs [10673469276019163377, 168870967038398, 1120986478197, 54324671593578720, 260928124878848, 15532045])))
    (.split (17294091141998646033 ||| (1033082769152 <<< 64))
      (.split (17293915220710723857 ||| (1033082769152 <<< 64))
        (bucketFromLimbs [10673469276019163377, 938046575038, 8829588544943362101, 206416700899328, 792633535276602715, 357473222897466465, 4092664584])
        (bucketFromLimbs [10673750750995874033, 189097729686961, 39449905922497, 206857373417506, 792915010549531649, 17770923547980466721, 13718810341599671760, 48914]))
      (.split (17312103195455983889 ||| (1033082769152 <<< 64))
        (bucketFromLimbs [10673750750995874033, 158190740799925, 79883422991975, 246302988501538, 2718797202041, 1301524027294613568, 262766386348032, 228650134336021])
        (bucketFromLimbs [10691765149505356017, 154196337066131, 4949814229437841585, 2236056022669066240, 12118331413430800125, 729864760639664630, 3940650984626206, 4897383122943786011, 17399]))))
  (.split (17447778825479852305 ||| (1033082769152 <<< 64))
    (.split (17447583012766194073 ||| (1033082769152 <<< 64))
      (.split (17447583012732473617 ||| (1033082769152 <<< 64))
        (bucketFromLimbs [10827154613303181553, 247300041708516, 9043509526906604289, 2846599874479160705, 7638238004884013056, 16640831616511442944, 15466413228032])
        (bucketFromLimbs [10827154613303181553, 265099816589348, 14435385082067, 37533719204899, 75020193759243]))
      (.split (17447583013810409745 ||| (1033082769152 <<< 64))
        (bucketFromLimbs [10827154613303181553, 229859609991204, 1120986464543, 3152538559706039101, 38281627631616, 173083217])
        (bucketFromLimbs [10827154613303181553, 77432652879908, 4918212268637889057, 2540350426893534273, 4677290754048, 279978940214948, 3801161991029])))
    (.split (17601193308381639475 ||| (1033082769152 <<< 64))
      (.split (17601193248539218193 ||| (1033082769152 <<< 64))
        (bucketFromLimbs [10827436088279892209, 238069904542815, 2349418742307, 208781581681186, 77469544153653, 150328377379, 206582491316258, 2665895675444658722, 0])
        (bucketFromLimbs [10980839950587199729, 175843666598473, 2319072333404507907, 9784351665450975232, 73464969835118592, 0]))
      (.split (17601193308954270105 ||| (1033082769152 <<< 64))
        (bucketFromLimbs [10980839950587199729, 230836694325833, 17100185592060182721, 1017908101120, 1167839682666430672, 134728829115957])
        (bucketFromLimbs [10980839950587199729, 23459624163914, 67553995269952859, 1013591393155709279, 1378382961473555203, 144959617015489598, 906238099985]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d6_13 : LayerTable := .split (4259710195855919 ||| (1033082785604 <<< 64))
  (.split (17601462573053448465 ||| (1033082769152 <<< 64))
    (.split (17601230831220625681 ||| (1033082769152 <<< 64))
      (.split (17601230829215936785 ||| (1033082769152 <<< 64))
        (bucketFromLimbs [10980839950587199729, 245256029977706, 55834580003, 75063143440919, 22393])
        (bucketFromLimbs [10980839950587199729, 195911150779498, 1215475745575, 878483403061596654, 3981524297884634161, 37525701853184]))
      (.split (17601458157827068177 ||| (1033082769152 <<< 64))
        (bucketFromLimbs [10980839950587199729, 117298646662250, 306526250801907041, 3144937451139630145, 3845249645622074291, 17220657895704642898, 12439603272239742976, 0])
        (bucketFromLimbs [10981121425563910385, 158190845922365, 1112401051683, 1378382961189129985, 2459284396650271521, 13587568291509960704, 2603966949939675136, 0])))
    (.split (18216210200859185425 ||| (1033082769152 <<< 64))
      (.split (17908639024618222387 ||| (1033082769152 <<< 64))
        (bucketFromLimbs [10981121425563910385, 200548533506211, 2349418742307, 246302988501538, 39870825562659, 2426730512949, 296361721925, 6508692956123563076, 0])
        (bucketFromLimbs [11288210625155236081, 9425317718870, 238029484111453, 246302988501538, 2847734059539825186, 15215136901286789120, 17220657895704686854, 15599575313541824512, 0]))
      (.split (17293822634100723985 ||| (1033082769216 <<< 64))
        (bucketFromLimbs [11754333186588082417, 35246699511486, 13472236814311624990, 19140301553038828, 19876861247892, 18014402518978846, 144610066349420987, 262766386348032])
        (bucketFromLimbs [10745808619911708913, 153921454965011, 613329741738744546, 14143277844884651008, 13585460416036782084, 360569446173096005, 2819594357575848961, 16141712654436794368, 231989613900791808, 4078568451]))))
  (.split (17293822633828234035 ||| (1033082785604 <<< 64))
    (.split (8027367269198663953 ||| (1033082785604 <<< 64))
      (.split (1152921569604866321 ||| (1033082785604 <<< 64))
        (bucketFromLimbs [11906681814085533937, 277197759275361, 18716339457505, 3428664154649575165, 153685338354761891, 4503603385655843, 71610745359899, 4009496862])
        (bucketFromLimbs [13055381194041721073, 48380687524134, 246288958275040, 246302988501538, 6994526566057975808, 5827464202443685888, 16294870221808795362, 6644251404036792322, 1064401971]))
      (.split (17293822633561755921 ||| (1033082785604 <<< 64))
        (bucketFromLimbs [1483663430784909553, 82906288979805, 4621113520468336675, 16141712654436794368, 16044564790211051520, 16294870221808754755, 7960429224064507906, 3940651019509368, 3756974075])
        (bucketFromLimbs [10750664089029837041, 260514706820888, 777389088815, 59876139108297, 4674737375283249413, 0])))
    (.split (17293860154647843313 ||| (1033082785604 <<< 64))
      (.split (17293822634386233753 ||| (1033082785604 <<< 64))
        (bucketFromLimbs [10750664089029837041, 16161147195160, 3659178678685746, 18442241367435378925, 33213254008832, 64068027170885])
        (bucketFromLimbs [10750664089029837041, 89430124990233, 67553995269952859, 1013591393155709279, 1378382961473555203, 144959617015489598, 906238099985]))
      (.split (17293860154647900433 ||| (1033082785604 <<< 64))
        (bucketFromLimbs [10750664089029837041, 29755849126201, 55834580003, 10999411253783, 96177202674245])
        (bucketFromLimbs [10750664089029837041, 261881651605817, 878483403132899822, 2315167009551158321, 25430889398272, 1810728525330712833, 6433]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d6_14 : LayerTable := .split (18393826842798797619 ||| (1033082785604 <<< 64))
  (.split (17447507971097572147 ||| (1033082785604 <<< 64))
    (.split (17294088798276096273 ||| (1033082785604 <<< 64))
      (.split (17293909770110055219 ||| (1033082785604 <<< 64))
        (bucketFromLimbs [10750664089029837041, 183269147488569, 1149262331073611105, 1309984542147424229, 1233423349109110109, 352137294787964668, 7173])
        (bucketFromLimbs [10750664089029837041, 260514486878203, 245126131548432, 1112401051683, 1378382961189129985, 2459284396650271521, 12099107487744]))
      (.split (17361642791357059345 ||| (1033082785604 <<< 64))
        (bucketFromLimbs [10750945564006547697, 225200760553982, 38977445101907, 4694542451781, 246302988501538, 42293261042775, 296361721925, 15109231966860148976, 0])
        (bucketFromLimbs [10904349426313855217, 241900138730864, 1095234289679, 144959613241986577, 906238099985, 22140556414241])))
    (.split (17447781169386950929 ||| (1033082785604 <<< 64))
      (.split (17447507971384742161 ||| (1033082785604 <<< 64))
        (bucketFromLimbs [10904349426313855217, 54249009845630, 64068027156993, 1232655636345, 3385599840422461701, 0])
        (bucketFromLimbs [10904349426313855217, 35528107169151, 4125578733832702721, 7458356261650708801, 208561721888210944, 249112952244076544, 153971506695831552, 0]))
      (.split (17601193308668760337 ||| (1033082785604 <<< 64))
        (bucketFromLimbs [10904630901290565873, 236033034424348, 4771854222423, 150328377379, 150328377379, 150328377379, 3886352182115369506, 262766386348032])
        (bucketFromLimbs [11058316238574584049, 228997699079674, 4995962747212989508, 262766386348032, 238030629173917, 4539961791576999544, 262766386348032, 1245790302561370181, 0]))))
  (.split (1081144287180034321 ||| (1033082809002 <<< 64))
    (.split (1080939020760846609 ||| (1033082809002 <<< 64))
      (.split (5711956455256428817 ||| (1033082800376 <<< 64))
        (bucketFromLimbs [11850668298015080689, 12447041404133, 17664938791624456580, 16294870221808744754, 54324880958611458, 75253279686945, 246302988501538, 4323939726907752517, 16141712654436794368, 0])
        (bucketFromLimbs [11619642505379447025, 114775145168801, 211126705390660, 4323939726907752517, 1156651340645203968, 1148699383784395800, 3769794364695474145, 306526253397054560, 1089]))
      (.split (1081132483464860145 ||| (1033082809002 <<< 64))
        (bucketFromLimbs [2434867875029975281, 185302883755184, 171511864007614, 792915010549531649, 12771927343123925537, 5189556220083613952, 13835904825264457251, 48834])
        (bucketFromLimbs [2435149350006685937, 96248062379186, 2459246871841936161, 615027518512046625, 307654498891859013, 13835904825264439843, 5235718468451483106, 18037])))
    (.split (5711970602878701841 ||| (1033082809002 <<< 64))
      (.split (5711954110776807697 ||| (1033082809002 <<< 64))
        (bucketFromLimbs [2435149350006685937, 91850133311410, 17365002993136238656, 15000030320072589312, 3450056317304061972, 13835867304430149617, 1018111487731884257, 21032775778304])
        (bucketFromLimbs [7066257141827109105, 220767444156732, 153685337468635905, 153966815261930755, 307652149580596293, 153966812332361865, 312718699161388101, 72812717]))
      (.split (1080901496114115119 ||| (1033082817740 <<< 64))
        (bucketFromLimbs [7066257141827109105, 162509874942080, 7362032784232874064, 14143277844884681992, 13585460416036782084, 2437291824344315973, 16410544854149121796, 4607517770114007040, 16298548221652762624, 0])
        (bucketFromLimbs [12273300265421766897, 150178983018345, 35129341054963, 210966574710240, 144396663052632577, 9851624184939009, 1081145385562603589, 3617]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d6_15 : LayerTable := .split (1081127793612230929 ||| (1034228116138 <<< 64))
  (.split (14973606743891710225 ||| (1033655422720 <<< 64))
    (.split (1081127793360572689 ||| (1033087003306 <<< 64))
      (.split (1081141864245956881 ||| (1033082817740 <<< 64))
        (bucketFromLimbs [12273581740398477553, 152458839347038, 153685337856614945, 307652153303032355, 153685337355651209, 153966816019014179, 608380517])
        (bucketFromLimbs [12273581740398477553, 166606893374524, 3550422885586518085, 16141712654436794368, 12395669176998428672, 39862012837843, 17443848735698981150, 11217340775361987080, 13297097127841467819, 0]))
      (.split (1081127793360572689 ||| (1033116372684 <<< 64))
        (bucketFromLimbs [2687352578411069681, 75614682449006, 14784624236376031281, 153685338428254873, 112589994442547747, 14782321941535410689, 17457254789204181478, 17597534073084659346, 13821265784375518252, 15746928081736441396, 0])
        (bucketFromLimbs [11045009154715812081, 140727350965158, 211126705390660, 4323939726907752517, 8010972579735535616, 166611807274148, 8934565506816753733, 13836399764482293760, 13278226374046580736, 15361])))
    (.split (17293822634386233753 ||| (1034228076288 <<< 64))
      (.split (17908563983809319185 ||| (1033655422720 <<< 64))
        (bucketFromLimbs [16822759273523970289, 168869535360789, 104387497342011, 211126705390660, 11606097649585685572, 6841214068619673600, 307661534119919616, 6309560726038249472, 19399])
        (bucketFromLimbs [17437500622660042993, 212280809421099, 12427465247639552069, 13892831090604821112, 2320479709080961229, 221884750393513, 104388642404475, 15798438666363675171, 2459809824243829159, 1]))
      (.split (17908563982949626675 ||| (1034228076288 <<< 64))
        (bucketFromLimbs [4525305201614192881, 168879843531338, 104388069873243, 246302988501538, 11606095304461976098, 6841214068619673600, 153971506695831552, 3385608048212312064, 16111])
        (bucketFromLimbs [5140046550750265585, 9441639092674, 238030629173917, 2032000764990880650, 9261687968383403862, 35401547305178, 35120750858225, 247260193677314, 237047553]))))
  (.split (1081127794505617681 ||| (2199072573576 <<< 64))
    (.split (1081127794505617681 ||| (1065724577928 <<< 64))
      (.split (1081141863673434385 ||| (1034228116138 <<< 64))
        (bucketFromLimbs [14733729340721266929, 187646575782682, 153685337856614945, 153966815446482947, 307652149580596293, 153966812332361865, 153966812296578117, 35849285])
        (bucketFromLimbs [14733729340721266929, 166618346699290, 3550422885586518085, 4689303821297385472, 562953175449715, 9710829167717602654, 307370676567041326, 4631107795041961031, 65978084211849, 13849413665643888647, 4413139206029]))
      (.split (1081132483464859921 ||| (1100097947784 <<< 64))
        (bucketFromLimbs [11087090146920890617, 211144488237146, 4323939726907752517, 33777207659266048, 352832887284547675, 13836399764482293760, 13278226374046580736, 292734873427262465, 283031353796315099, 13836399764482293760, 0])
        (bucketFromLimbs [16348706868752023809, 278041766690172, 13590737427616497729, 211158789470931, 4631319781755928645, 743098478308163584, 274024223297752443, 13836399764482293760, 13278226374046580736, 16225625101205257217, 16706111809396237556, 58586])))
    (.split (17601193308381581809 ||| (2201313873664 <<< 64))
      (.split (1081132483464859921 ||| (2199609575560 <<< 64))
        (bucketFromLimbs [8540994483589808641, 177976237723613, 4323939726907752517, 17848218301108518912, 39647370508073, 211126705390660, 4323939726907752517, 14401108700226977792, 4318715725651, 211126705390660])
        (bucketFromLimbs [17789875242285662721, 279141378985084, 11558524670363575123, 4775222983720366029, 2738608887275835853, 17457254789204150529, 4918212272176449170, 12679603276170351939, 307370677234847466, 36357793781909]))
      (.split (17294091141998645521 ||| (3232106024704 <<< 64))
        (bucketFromLimbs [12281905485909328385, 260446094302984, 2450589471937363338, 11233948070376930168, 17617644428636832646, 13892831090604791174, 49821071956099277, 2953833042578926008, 11582413820638665198, 269428777480772, 193473851225143])
        (bucketFromLimbs [15155918487465755377, 114795828308795, 2204440839231635728, 30331244366974, 18159776541436624965, 11472173857711325184, 153685338961547330, 4631107795578708515, 65978084211849, 246302988501538]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d6_16 : LayerTable := .split (17294095833247977745 ||| (37530010521344 <<< 64))
  (.split (5711954110204285201 ||| (35184958408840 <<< 64))
    (.split (1081130138412716305 ||| (4672940181640 <<< 64))
      (.split (5711954110204285201 ||| (4398632831112 <<< 64))
        (bucketFromLimbs [15455631779194733569, 4317350322575, 211126705390660, 4323939726907752517, 14401108700226977792, 4318715725651, 211126705390660, 4323939726907752517, 0])
        (bucketFromLimbs [968434763663016961, 145129920270808, 7109151010119557427, 234469553248206834, 281406311761121, 9911960033998693784, 13702765091106086929, 2597735256397663408, 11068834581032492044, 140736056679904, 246302988501538]))
      (.split (5711954110776807697 ||| (35184387852424 <<< 64))
        (bucketFromLimbs [15815923872578143297, 211024416335182, 585758364430041297, 1999879713823130640, 17171166899771311231, 4631107795580663852, 277096199667917, 1171673904550733416, 16294870221808755709, 13585460416036790274, 1006745669])
        (bucketFromLimbs [18072783950248615937, 277080033393802, 9873873569949950259, 307370675170780459, 4631107795041961031, 65978084211849, 5139671343239790801, 307370674633934724, 4631107795041961031, 65978084211849])))
    (.split (5711954110204285201 ||| (37529473550472 <<< 64))
      (.split (1081127793360572689 ||| (35459836315784 <<< 64))
        (bucketFromLimbs [4427942563047612418, 175914769561050, 7109151010119557427, 234469553248206834, 281406311761121, 9911960033998693784, 13601433841792213009, 15408609906626113428, 4858539594477527058, 4243367453733210441, 16140056880083943428, 5037517112987280454, 15319])
        (bucketFromLimbs [1414722975134261313, 246430861661621, 405330842761625777, 70219423415788, 211126705390660, 4323939726907752517, 8499110503454474240, 16572383117380919213, 13836399764482293760, 13278226374046580736, 15361]))
      (.split (17908563983809319409 ||| (37529675952128 <<< 64))
        (bucketFromLimbs [3158343366195749411, 8716237905978, 211126705390660, 4323939726907752517, 121009758789435392, 130847004350758, 2382749063538608264, 12690720109937754112, 307370676781667866, 88009787053137])
        (bucketFromLimbs [17961264652412264995, 141829938766841, 184152628050047, 2924556726643459141, 1771045243567741065, 88011129910376, 13294183798661774528, 8341645273142001664, 109373840834076, 16500386906093691070, 0]))))
  (.split (5711954110455943441 ||| (37530010552456 <<< 64))
    (.split (1081128068238479633 ||| (37530010552456 <<< 64))
      (.split (1080881503900995857 ||| (37530010552456 <<< 64))
        (bucketFromLimbs [4066114674939208227, 90175077780692, 5767809404314387524, 13294262423587323904, 7187455327997329408, 4126704634418552561, 6056010384229925902, 6913429915416199168, 0])
        (bucketFromLimbs [4128172803428065827, 37444654924286, 1149825279934399553, 11222407321918712745, 4900197872172873658, 729876713533621473, 12754389028858494976, 0]))
      (.split (1081141863673434385 ||| (37530010552456 <<< 64))
        (bucketFromLimbs [4128172803428065827, 39728233689041, 209743654355490, 1378382961189129985, 2459284396650271521, 307661534119919616, 13836399764482293760, 0])
        (bucketFromLimbs [4128172803428065827, 53871992814768, 206728524660804, 17365002993136238656, 15000030320072589312, 3450056317304061972, 13835867304430149617, 1018111487731884257, 0])))
    (.split (1081127794505617905 ||| (37531142228104 <<< 64))
      (.split (5711970602878701841 ||| (37530010552456 <<< 64))
        (bucketFromLimbs [8759280595248488995, 70521444789885, 792915009966514721, 13043271290847234817, 307654498891903714, 615027518512038435, 932533714603213893, 1657])
        (bucketFromLimbs [8759280595248488995, 49785282395585, 2426087180313755712, 1158344321724887224, 84169030017187, 13768436603168432979, 432627042818100857, 2162075272113888769, 8537420821440759297, 8435975043996886383, 6910505558204416000, 256534845107672]))
      (.split (4297234842587633 ||| (37531714850560 <<< 64))
        (bucketFromLimbs [15841280371509961252, 42155180250240, 4323939726907752517, 1634009596687482880, 182133184042740, 211126705390660, 4323939726907752517, 10019885786562822144, 306526253866468157, 1089])
        (bucketFromLimbs [4330415221598986788, 193563574378393, 36293098669120, 18005413245317615410, 166916933238718464, 4963323035424653329, 13483984263120420864, 352696980633616384, 0]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d6_17 : LayerTable := .split (17293897675769319921 ||| (37531714850560 <<< 64))
  (.split (14973606743891710449 ||| (37531714850560 <<< 64))
    (.split (5711690295864660465 ||| (37531714850560 <<< 64))
      (.split (1153190077502788081 ||| (37531714850560 <<< 64))
        (bucketFromLimbs [5478833126578463268, 35163566759785, 17601342410978, 1108965667680, 280319880597494, 246279795547070, 211126705390660])
        (bucketFromLimbs [5496847525087945252, 260571193139240, 249816091915319, 6836350294643908323, 13836399764482293760, 5197219198009212928, 612775701518492155, 3215019231372379201, 4122154844]))
      (.split (5711963490412859889 ||| (37531714850560 <<< 64))
        (bucketFromLimbs [10037883324360958500, 47213524135207, 262791047077890, 792915010287383873, 13043271290847234817, 307654498891903714, 615027518512038435, 1093])
        (bucketFromLimbs [10038164799337669156, 28525551197226, 296361721925, 1643006367453742336, 18374423421797924864, 12984037018450657280, 14143277844884643702, 13585460416036782084, 1006745669])))
    (.split (17293897675212526065 ||| (37531714850560 <<< 64))
      (.split (17293822637626036721 ||| (37531714850560 <<< 64))
        (bucketFromLimbs [3174116021566579236, 281396724465504, 206711340990478, 4897383119789686799, 795741901033587703, 137995109859328, 662775681])
        (bucketFromLimbs [3174116021566579236, 200929083296, 225197162299406, 84659639619265, 195651650519345, 74840973312177, 263887679140704, 15663119]))
      (.split (17293897675496829747 ||| (37531714850560 <<< 64))
        (bucketFromLimbs [3174116021566579236, 16475950400431, 3940650278257155, 63332775998053900, 63331869979246592, 323158016])
        (bucketFromLimbs [3174116021566579236, 57037669909423, 47244648963, 416611845019, 3476233820850640889, 0]))))
  (.split (17601193308111966705 ||| (37531714850560 <<< 64))
    (.split (17294087483831554545 ||| (37531714850560 <<< 64))
      (.split (17293897678631932401 ||| (37531714850560 <<< 64))
        (bucketFromLimbs [3174116021566579236, 75781763744687, 434315889237625425, 3096271988459015, 18764998443008, 4918212268637889057, 17473])
        (bucketFromLimbs [3174116021566579236, 263869841523631, 233905705663529219, 3657216467029459775, 17935309491339798466, 4033707931487761395, 5017292220076694525, 17649]))
      (.split (17294103236626551281 ||| (37531714850560 <<< 64))
        (bucketFromLimbs [3174397496543289892, 266149125321092, 225274507756066, 307652150438212929, 307370674639669385, 159033365063058503, 19140299598416041, 3154426951])
        (bucketFromLimbs [3192130420076061220, 206757667897390, 135952414035611667, 58416804726183, 18706013045825, 12453135524843422242, 4786169821724672, 1026498166784])))
    (.split (17601193308668760561 ||| (37531714850560 <<< 64))
      (.split (17601193308396270387 ||| (37531714850560 <<< 64))
        (bucketFromLimbs [3481486696134615588, 227597287263290, 3940650278257155, 63332775998053900, 63331869979246592, 323158016])
        (bucketFromLimbs [3481486696134615588, 268159006772282, 74375948673539, 96726958473313, 3186877544792065029, 0]))
      (.split (17601193312211243505 ||| (37531714850560 <<< 64))
        (bucketFromLimbs [3481486696134615588, 4676493151290, 3691544319845929223, 7458356261650707259, 1112413503488, 74027918929363775, 263])
        (bucketFromLimbs [3481486696134615588, 246298111875898, 263882568303073, 38629799956800, 37526274384417, 171112709401763, 1318595133747, 3105356055251]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d6_18 : LayerTable := .split (17294087482686509553 ||| (37531714867012 <<< 64))
  (.split (17293822633543012625 ||| (37531714867012 <<< 64))
    (.split (18393826842798789105 ||| (37531714850560 <<< 64))
      (.split (17908563983809319409 ||| (37531714850560 <<< 64))
        (bucketFromLimbs [3481768171111326244, 200486878085780, 2349418742307, 4694542451781, 2426730512949, 296361721925, 5282531735304995908, 0])
        (bucketFromLimbs [3788857370702651940, 28064235248967, 184152628050047, 1767984263594837060, 4168933151478185984, 6143829362627065203, 7271830118362779907, 113997657625635316, 303108962]))
      (.split (1152940127586029841 ||| (37531714867012 <<< 64))
        (bucketFromLimbs [3246173890482414116, 206757672091886, 2297398760196739091, 6779725267381903051, 15220813598719934464, 1144477259097089032, 280169818566549, 2387243488832716816, 18374423421797924864, 0])
        (bucketFromLimbs [5556590885247525412, 13133013602551, 4608800752811196405, 6798005890821849088, 6946556284938231667, 4631107792359612519, 70668331630797, 3473824096978673716, 4786169821724672, 0])))
    (.split (17293822633828260345 ||| (37531714867012 <<< 64))
      (.split (17293822633828229105 ||| (37531714867012 <<< 64))
        (bucketFromLimbs [3251592305258930724, 278105669894409, 144959613241986577, 16000163636270081029, 966381469696, 966367644947])
        (bucketFromLimbs [3251592305258930724, 51834192199945, 37396280246465, 691489737057, 416611842469]))
      (.split (17293822637554733553 ||| (37531714867012 <<< 64))
        (bucketFromLimbs [3251592305258930724, 261557445263625, 2459246872330375230, 792927108316799521, 6627235659776, 7458242458761769787, 26497])
        (bucketFromLimbs [3251592305258930724, 260594821103882, 51678086631168, 263882568303073, 38629799956800, 37526274384417, 12099292039937, 159017712394659]))))
  (.split (5711954110204285425 ||| (37531714899148 <<< 64))
    (.split (5711954110204285425 ||| (37531714881784 <<< 64))
      (.split (17601193308381581809 ||| (37531714867012 <<< 64))
        (bucketFromLimbs [3251592305258930724, 261767131558686, 2349418742307, 4694542451781, 7116977931897, 296361721925, 1436394276885824034, 461344526316011520, 547])
        (bucketFromLimbs [3866333654395003428, 23685391260321, 466425378427700857, 57703250698502144, 17711313198663073861, 44190451136572, 4972256704851935281, 14143277844884636785, 13585460416036782084, 1006745669]))
      (.split (1081127793612231153 ||| (37531714899148 <<< 64))
        (bucketFromLimbs [13382258689991975460, 187567453925983, 211126705390660, 4323939726907752517, 2021351265226915840, 1148699383746648024, 16141464014985179105, 1081145389301743618, 3873])
        (bucketFromLimbs [4774228485945893412, 225099168759596, 208781581681186, 2349418742307, 4694542451781, 4694542451781, 2426730512949, 3550422885586518085, 0])))
    (.split (17294095832102932753 ||| (38423029108548 <<< 64))
      (.split (17294095832102932977 ||| (37532860157696 <<< 64))
        (bucketFromLimbs [5654756361416352292, 223186979049900, 17370314762780532754, 18636132777984, 13951615177313943601, 4887812973733356547, 3527697908115215705, 416611831970, 103976310863995])
        (bucketFromLimbs [16087155890735555108, 28080556622771, 9291727955432807340, 13851384428565139730, 4013601595821185034, 9211268681575751102, 12746420592854645243, 14143277844884651908, 13585460416036782084, 504403159272241221, 3546260513861003708, 30465]))
      (.split (5711954110204285201 ||| (38424504862856 <<< 64))
        (bucketFromLimbs [378662161879147251, 35058385950616, 5767809404314387524, 13294262423587323904, 15942121303230971904, 245705385913966, 789830842862803635, 307370676161071547, 4631107795041961031, 65978084211849])
        (bucketFromLimbs [5501364525095068404, 281450032463880, 12376454726038914113, 1094937662286026626, 29558924651908, 4967829177707331761, 13836399764482293760, 6630437715472023552, 20507]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d6_19 : LayerTable := .split (17294088798091546897 ||| (38425068048128 <<< 64))
  (.split (17293822634857795857 ||| (38425068048128 <<< 64))
    (.split (5711954111349330193 ||| (38425068048128 <<< 64))
      (.split (3455087748083290385 ||| (38425068048128 <<< 64))
        (bucketFromLimbs [6650063905051255540, 52641550909391, 246279795547070, 211126705390660, 6854365517799694115, 13836399764482293760, 4479390769342316544, 16589])
        (bucketFromLimbs [8952247739567710964, 263686040666024, 1954110942069399378, 2301673528244633600, 16204444052836450304, 15535148433408, 2459246871841936161, 8737]))
      (.split (10342780428193042705 ||| (38425068048128 <<< 64))
        (bucketFromLimbs [11209114102833750772, 99101361871194, 196686769226274, 2349418742307, 4694542451781, 7116977931897, 296361721925, 8449287837807362117, 0])
        (bucketFromLimbs [15840221894654173940, 87313724825196, 4323939726907752517, 14185336737872740352, 13554427563631211637, 4897457847924734990, 1009318035456, 169937665])))
    (.split (17293897675482198289 ||| (38425068048128 <<< 64))
      (.split (17293897675482141169 ||| (38425068048128 <<< 64))
        (bucketFromLimbs [4345065325062660852, 149998868859807, 1080863911231694721, 3837348359274789119, 1013591395009567792, 148902474588098065, 13828096])
        (bucketFromLimbs [4345065325062660852, 34008122380255, 828928693283, 47244648803, 96177202676795]))
      (.split (17293897677486887185 ||| (38425068048128 <<< 64))
        (bucketFromLimbs [4345065325062660852, 37435793461215, 2450239672279957713, 743386756501479937, 25430889398272, 2418714474884169873, 8593])
        (bucketFromLimbs [4345065325062660852, 225042827562975, 306526250229375809, 3146063359636407361, 4033707931487706037, 5017292220076694525, 172545479278609649, 307]))))
  (.split (17601193312194072849 ||| (38425068048128 <<< 64))
    (.split (17601193308381581599 ||| (38425068048128 <<< 64))
      (.split (17294100522207219985 ||| (38425068048128 <<< 64))
        (bucketFromLimbs [4345346800039371508, 266973868097156, 208850273894738, 1378382961189129985, 2459284396650271521, 307661534119919616, 13836399764482293760, 0])
        (bucketFromLimbs [4345346800039371508, 280228541663890, 206728524660804, 5128839362757198370, 13981713493211152384, 75716833159724500, 1013606857312305407, 2272071450624]))
      (.split (17601193308381638929 ||| (38425068048128 <<< 64))
        (bucketFromLimbs [4652435999630697204, 230698369128554, 22140556414241, 36709085479105, 96177202676805])
        (bucketFromLimbs [4652435999630697204, 199246323685482, 58828270885015838, 2400736708141252817, 75047108673536, 306526251374438273, 1089])))
    (.split (18374967147195470097 ||| (38425068048128 <<< 64))
      (.split (17601466506670969105 ||| (38425068048128 <<< 64))
        (bucketFromLimbs [4652717474607407860, 194413692881230, 1318595133747, 897675493585, 2211975594499, 1593481429363, 622789197969, 1730924577171])
        (bucketFromLimbs [4652717474607407860, 207453611529514, 2426730512949, 296361721925, 5282531735304995908, 13294262423587323904, 6785823653754306560, 13415378001718169083, 47862]))
      (.split (8067899665272475921 ||| (38425068064580 <<< 64))
        (bucketFromLimbs [2024620947460989684, 47291998231080, 14018301358591254563, 13792346873323726, 2302183834517569585, 35130145464279, 2306793018935943171, 6798005890821849088, 121879287685980019, 9503153])
        (bucketFromLimbs [15917135232688136948, 153284297284546, 4631319781755928645, 9267405944784158720, 75716833159688245, 1013606857312305407, 2272071450624, 211]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d6_20 : LayerTable := .split (1081132483464860145 ||| (70369316866184 <<< 64))
  (.split (5711954110204285201 ||| (38425068087978 <<< 64))
    (.split (17293822637554733329 ||| (38425068064580 <<< 64))
      (.split (17293822633813580185 ||| (38425068064580 <<< 64))
        (bucketFromLimbs [4422260138073334516, 29629278391609, 828928693283, 10999411253603, 14917])
        (bucketFromLimbs [4422260138073334516, 260526720224569, 58828270956581150, 2400736708141252817, 12099107487744, 7458242458862827841, 26497]))
      (.split (17294103236626551057 ||| (38425068064580 <<< 64))
        (bucketFromLimbs [4422260138073334516, 260384193773084, 1318595133747, 897675493585, 1456038281555, 4694542451781, 7116977931897, 296361721925])
        (bucketFromLimbs [4786833472012100340, 75203477353281, 4972256704851935281, 14143277844884636785, 13585460416036782084, 2428284625089574981, 2715400357594351237, 13836399764482293760, 13278226374046580736, 15361])))
    (.split (1081144286034989329 ||| (38425068096716 <<< 64))
      (.split (1081127793612230929 ||| (38425068096716 <<< 64))
        (bucketFromLimbs [14643280329632850676, 187842434596975, 211126705390660, 4323939726907752517, 1886241902011023360, 1148699383741404824, 16141464014985179105, 1081145389318520834, 3617])
        (bucketFromLimbs [5945177789441975028, 187509124254556, 153685337856614945, 153966815446482947, 307652149580596293, 307652149616380041, 159033361913153673, 37028969]))
      (.split (1081137174714192145 ||| (70368759915042 <<< 64))
        (bucketFromLimbs [10576285581262398196, 220647459064874, 4869451242397499505, 4887812973804667235, 3464647513332028761, 16137233621986578594, 10208142668425354992, 195862229154420, 90355533424427089, 16317980770813608017, 16497407415488032676, 5410])
        (bucketFromLimbs [16228975087665364994, 206712148163723, 1171673904550733416, 16294870221808755709, 13585460416036790274, 153685338290763845, 2392255830822150691, 2678385066755925500, 14143277844884628461, 49156]))))
  (.split (9838379613834649361 ||| (75058864193792 <<< 64))
    (.split (1081127793360572913 ||| (70644194773128 <<< 64))
      (.split (1081137173569147153 ||| (70369889493746 <<< 64))
        (bucketFromLimbs [14324810494411030530, 65906720843362, 5139671343239790801, 307370674633934724, 4631107795041961031, 65978084211849, 7447808694370246995, 2392255829280488091, 18442911901071279305, 351565823633063936, 4293919552])
        (bucketFromLimbs [15842711225118703618, 35120095542540, 6835249783971905538, 68512341714, 7411968351408488455, 175949565304920, 315537060982227001, 206676998161224, 12297744951719781992, 16294870221808762879, 11960471213316300802, 2301798693152771063, 0]))
      (.split (1081130138412716305 ||| (75058856888568 <<< 64))
        (bucketFromLimbs [10639467214311800898, 276923912647028, 15669158241829716996, 145833478307513, 7109151010119557427, 234469553248206834, 281406311761121, 9911960033998693784, 126382749874413585, 34699571167359, 246302988501538])
        (bucketFromLimbs [17609960648901280838, 140532471167450, 12297744951719781992, 16294870221808762879, 8747398057395544066, 11614239983272059834, 1677091026107564032, 3075226717426614018, 153685339431453764, 3758285347])))
    (.split (9838129943376166671 ||| (75058864194048 <<< 64))
      (.split (1081137174141669649 ||| (75058864194048 <<< 64))
        (bucketFromLimbs [8483100229452579910, 281324727032556, 105560632549377, 1241245548769, 937030197469839873, 1378403993406934273, 0])
        (bucketFromLimbs [8483381704429290566, 180448901544686, 208635548336640, 2315769843500389155, 1729425142376890368, 6946556284938288640, 4126423159117406311, 105264963043906, 262852017455120]))
      (.split (9838377269573128465 ||| (75058864194048 <<< 64))
        (bucketFromLimbs [17240631179851220038, 246210310159885, 35120499196145, 4546694913, 246297869340930, 1241245548769, 505487393])
        (bucketFromLimbs [17240912654827930694, 35319381991168, 213033661956608, 150328377379, 2349418742307, 4694542451781, 7116977931897, 17510250437763072512, 0]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d6_21 : LayerTable := .split (17908563982949675827 ||| (75058864197376 <<< 64))
  (.split (10342792152308715793 ||| (75058864197376 <<< 64))
    (.split (1081137174141669649 ||| (75058864195584 <<< 64))
      (.split (1081137173569147153 ||| (75058864194080 <<< 64))
        (bucketFromLimbs [6250440718478623814, 87821183409650, 1157188314652805256, 4317569398186573824, 1081145389839754593, 8292104972531666689, 8444251448899978, 8151084242049271534, 0])
        (bucketFromLimbs [17276941589285848134, 246282810990528, 11004159544165531856, 7211241061962776784, 4503601774946954, 9228040248021059254, 6596194639043756032, 72355565984055041, 13397534298177798144, 2803944342]))
      (.split (1153194768179597585 ||| (75058864197376 <<< 64))
        (bucketFromLimbs [1028242072635589702, 281468250544128, 246302988501538, 10606699276236358144, 8724458233340659678, 360287972202999946, 12686860493529125990, 4625091466057744384, 13835445087670149136, 24577])
        (bucketFromLimbs [14545804046474560582, 192554036619604, 9286465173692809984, 6918021614755971072, 8757064100827299840, 12413394214967066435, 288511851423957405, 51304444531849, 246302988501538])))
    (.split (17447675616270684433 ||| (75058864197376 <<< 64))
      (.split (17294095832102933265 ||| (75058864197376 <<< 64))
        (bucketFromLimbs [3694380748620317766, 53952122203405, 13446904066407665950, 2305843011771978520, 167718402303331, 12605401783566219129, 1153069223402668032, 4603133885453238272, 0])
        (bucketFromLimbs [9997731377078748230, 87821837675507, 4328587777, 2382721897328607473, 16217184287895650304, 288514054446702320, 426434735745532417, 10987094243308442604, 268478585]))
      (.split (17908563923107254545 ||| (75058864197376 <<< 64))
        (bucketFromLimbs [10151416714362766406, 88930013033049, 1378382961189129985, 2459284396650271521, 13704174871184998400, 285698557355277456, 307370675162785303, 12906842035267])
        (bucketFromLimbs [10612191251238110278, 105474835041551, 2319072333404507907, 9784351665450975232, 73464969835118592, 0]))))
  (.split (17908601504289198353 ||| (75058864197376 <<< 64))
    (.split (17908601503750230289 ||| (75058864197376 <<< 64))
      (.split (17908563983250428177 ||| (75058864197376 <<< 64))
        (bucketFromLimbs [10612191251238110278, 97370483608847, 4059996026147176717, 1166995253455028224, 66709625315061072, 281406270865408])
        (bucketFromLimbs [10612191251238110278, 174899510856975, 13527724910138391177, 56321338179584, 132424467939568, 34175239523857, 262766707217185]))
      (.split (17908601503783950745 ||| (75058864197376 <<< 64))
        (bucketFromLimbs [10612191251238110278, 159554165174064, 14435385082067, 55834580003, 75063143440919])
        (bucketFromLimbs [10612191251238110278, 124313958575920, 7013681594655, 1198295875851, 878483402990293486, 3121])))
    (.split (17908839869888532753 ||| (75058864197376 <<< 64))
      (.split (17908837662847865105 ||| (75058864197376 <<< 64))
        (bucketFromLimbs [10612191251238110278, 253357683142448, 2459246872093598241, 4999353344272114209, 7297068626666848256, 262766386348032, 198644004598955])
        (bucketFromLimbs [10612472726214820934, 97202509203339, 150328377379, 1018111487731826913, 21032775778304, 22517998709449249, 3155213407]))
      (.split (18216210200859185425 ||| (75058864197376 <<< 64))
        (bucketFromLimbs [10612472726214820934, 137215073077711, 2426730512949, 588428411017, 8796645333643428386, 18409307903417712640, 153966812360404466, 278472738537864])
        (bucketFromLimbs [17706788925656155206, 140592607525614, 9223770654448515466, 1081178375441154048, 10753899906417688576, 6917810502905337868, 11528968693597536256, 14745600]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d6_22 : LayerTable := .split (9838129878934688241 ||| (75058864202274 <<< 64))
  (.split (1081137173837582609 ||| (75058864202274 <<< 64))
    (.split (1081137173569147161 ||| (75058864202274 <<< 64))
      (.split (1081066804824969489 ||| (75058864202274 <<< 64))
        (bucketFromLimbs [17745069668517692486, 51679528786873, 1306325366930997505, 2459284396650271265, 13601079502712078336, 2234135064688525312, 0])
        (bucketFromLimbs [17745069668517692486, 105553199487930, 175929232660345, 614741349136138247, 2251801961203841, 1970354901811194, 589824]))
      (.split (1081137173573341457 ||| (75058864202274 <<< 64))
        (bucketFromLimbs [17745069668517692486, 140876084280250, 279172874273, 6601364734337, 9288678394298400, 33])
        (bucketFromLimbs [17745069668517692486, 141288409529274, 72339069023092865, 144398866370789633, 4402408652800, 72339069146826497, 33])))
    (.split (1117165970588111121 ||| (75058864202274 <<< 64))
      (.split (1081137448447054097 ||| (75058864202274 <<< 64))
        (bucketFromLimbs [17745069668517692486, 175923554286522, 1216253374620569377, 369581321640480993, 11137034813440, 18014398897526561, 2581633567])
        (bucketFromLimbs [17745069668517692486, 141838190509242, 1103840215297, 18304031913977511940, 8610310208910262272, 9840093091036430333, 47569515877269512, 18295873489928361, 279185522881]))
      (.split (5711963491557904657 ||| (75058864202274 <<< 64))
        (bucketFromLimbs [17812623662928249926, 158262410739338, 3463741117075373841, 4669002232442912768, 13835445087670149188, 1018111487731851489, 21032775778304, 572596769])
        (bucketFromLimbs [3929714865900241990, 17065331375240, 1188242880570931524, 17289051650961571840, 16497221107712, 4222124668551411, 966367641601]))))
  (.split (9838377269034160913 ||| (75058864202274 <<< 64))
    (.split (9838147470852297201 ||| (75058864202274 <<< 64))
      (.split (9838129880008429841 ||| (75058864202274 <<< 64))
        (bucketFromLimbs [8056138024478458950, 185306070154954, 2377901711353206649, 1378382961187028992, 279139034464256, 536944641])
        (bucketFromLimbs [8056138024478458950, 110226891964107, 4222127263816627, 4785113258786825, 1436368970817994753, 2017909505496457208, 966367641601]))
      (.split (9838147471997341969 ||| (75058864202274 <<< 64))
        (bucketFromLimbs [8056138024478458950, 185306338594506, 3386723412457052025, 1103823437824, 1233704823174529283, 2459284396650267425, 0])
        (bucketFromLimbs [8056138024478458950, 105847036690191, 281183178461117, 296361721925, 175634676093118, 2251799813754355, 146085542977667066, 0])))
    (.split (17908563982915014929 ||| (75058864202274 <<< 64))
      (.split (9838394345824129297 ||| (75058864202274 <<< 64))
        (bucketFromLimbs [8056419499455169606, 7021224141, 2203603501313, 15260455079169, 19140299479662657, 4629981895135117383, 13855043070686412865, 49156])
        (bucketFromLimbs [8128477093493097542, 7038001869, 144416458607231233, 18446479091491209216, 290275364765184, 1119452443814985728, 6408131295007735808, 76948230348218488, 1342370065]))
      (.split (9838129882692784401 ||| (75058864202282 <<< 64))
        (bucketFromLimbs [16126870031703098438, 174896430632668, 264909537415154, 262791047077890, 588428411017, 2771187645072867332, 4785096078917756, 21475950617, 9223804735533971849, 0])
        (bucketFromLimbs [17763084135746651206, 140807368997914, 54325911763353649, 72339348187512881, 279189717377, 4701654515168837713, 13835445087670149200, 1018111487731851489, 21032775778304]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d6_23 : LayerTable := .split (1080901499854328081 ||| (75058864228488 <<< 64))
  (.split (1080863975279819439 ||| (75058864228488 <<< 64))
    (.split (17908563982949626675 ||| (75058864213828 <<< 64))
      (.split (1081137173569147153 ||| (75058864202530 <<< 64))
        (bucketFromLimbs [17979539217470866502, 216674866626715, 18159776541436624965, 16769929752151851008, 1153220576064593852, 14916731214999060481, 9742975050021138177, 124452989210125])
        (bucketFromLimbs [8344650975118509126, 7054779853, 13868489726957586176, 8724458233340659712, 1932607192108724362, 14191437120569862847, 16205370121509797888, 153966816208735299, 246303024285286, 4688585037488522854, 0]))
      (.split (792897417208860945 ||| (75058864228488 <<< 64))
        (bucketFromLimbs [10689386059953751110, 211458004930217, 238030629173917, 9987209865894630110, 1229768867648120628, 42216092408217, 6150146076315296291, 1081161882515014011, 17581772569789333505, 4060144895])
        (bucketFromLimbs [10367160175840609350, 35192920893862, 3659174697304337, 5910977730117632, 612771024299950080, 0])))
    (.split (1080882602840101137 ||| (75058864228488 <<< 64))
      (.split (1080881502755951377 ||| (75058864228488 <<< 64))
        (bucketFromLimbs [10367160175840609350, 247312798214566, 67553998688804382, 76842668659909346, 16068280520520303137, 4251975291842395648, 17356592523996303137, 4305])
        (bucketFromLimbs [10367160175840609350, 281324912671128, 1233423348753567491, 150121991958528, 149017900023823, 1369095326102716677, 61421]))
      (.split (1080901496114065967 ||| (75058864228488 <<< 64))
        (bucketFromLimbs [10367160175840609350, 265107404716713, 67272520006492433, 937030201439686588, 229402106809891873, 4222128694096943, 2459247983917531151, 0])
        (bucketFromLimbs [10367160175840609350, 2397713632199, 2340757177409, 4814658339361, 17353177436585459745, 0]))))
  (.split (1081127793360573233 ||| (75058864228488 <<< 64))
    (.split (1080919032752705809 ||| (75058864228488 <<< 64))
      (.split (1080916751837901619 ||| (75058864228488 <<< 64))
        (bucketFromLimbs [10367160175840609350, 1022770383816, 58546795212506177, 16068280524777463393, 4134880808177565152, 1351080790154284625, 17221765039489298641, 4372])
        (bucketFromLimbs [10367160175840609350, 35185743731642, 149159919223009, 72339071270653696, 2459247983917531393, 263883077844992]))
      (.split (1080976537782710831 ||| (75058864228488 <<< 64))
        (bucketFromLimbs [10367160175840609350, 110228557372346, 207389969809630, 150328377379, 3638699102510, 65632074730418, 4694542451781, 248678928945708])
        (bucketFromLimbs [10367160175840609350, 105556635409338, 70366023982559, 9384789870729, 272103644600731, 9384789870729, 60848591418711, 33])))
    (.split (1081127793933095193 ||| (75058864228488 <<< 64))
      (.split (1081127793410904337 ||| (75058864228488 <<< 64))
        (bucketFromLimbs [10367441650817320006, 247110096017818, 17870285520429385505, 81346268284125184, 279413394505728, 14745825])
        (bucketFromLimbs [10367441650817320006, 254944284137882, 144959613123495169, 17284834052955709729, 124555952128, 2533274790723589, 0]))
      (.split (1081127793949872401 ||| (75058864228488 <<< 64))
        (bucketFromLimbs [10367441650817320006, 274603137434, 1653562409025, 17888297994793518593, 279177134080, 8454273])
        (bucketFromLimbs [10367441650817320006, 8795952470426, 2153002097331739169, 13835902488802237409, 1407387768504322, 2533296265232387, 17217261405502177285, 4376]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d6_24 : LayerTable := .split (1081139518621290769 ||| (75058864228488 <<< 64))
  (.split (1081130138429493521 ||| (75058864228488 <<< 64))
    (.split (1081130001225421073 ||| (75058864228488 <<< 64))
      (.split (1081129992383828465 ||| (75058864228488 <<< 64))
        (bucketFromLimbs [10367441650817320006, 137168378298, 141738180641, 279181328449, 554067624065, 245057409974528, 225])
        (bucketFromLimbs [10367441650817320006, 248347113708442, 937030197469839873, 1378403993406934273, 37525701853184, 206445048168450, 251727617]))
      (.split (1081130138412716369 ||| (75058864228488 <<< 64))
        (bucketFromLimbs [10367441650817320006, 246285533600698, 17179213826, 1970329131548680, 38654705671, 141733920793])
        (bucketFromLimbs [10367441650817320006, 246843879611324, 6601364734337, 9288678394298400, 18296152659066913, 554059235328])))
    (.split (1081130413290623249 ||| (75058864228488 <<< 64))
      (.split (1081130139203342609 ||| (75058864228488 <<< 64))
        (bucketFromLimbs [10367441650817320006, 248493180607420, 288511851162042881, 567742728901755905, 141750763520, 1090152585068875777, 3873])
        (bucketFromLimbs [10367441650817320006, 35188965137341, 792915009479967809, 1666638767605156385, 11071142726522372096, 1407413538586624, 16044559007547392, 0]))
      (.split (1081134829089526033 ||| (75058864228488 <<< 64))
        (bucketFromLimbs [10367441650817320006, 246843896388668, 408034279519, 150328377379, 38479213691103, 246448954736708, 153966812260794881, 574825573])
        (bucketFromLimbs [10367441650817320006, 8796086690202, 246741021425800, 106116066219983361, 9851628470927600, 28991922603491397, 9851624191623373, 2293829]))))
  (.split (5692813812360483089 ||| (75058864228488 <<< 64))
    (.split (1082256038319558929 ||| (75058864228488 <<< 64))
      (.split (1081144286034989841 ||| (75058864228488 <<< 64))
        (bucketFromLimbs [10367441650817320006, 256636691309636, 1378382961189129985, 2459284396650271521, 16141712654436794368, 16290894546713444352, 0])
        (bucketFromLimbs [10367441650817320006, 262641234634906, 9851624721817601, 9851624189263973, 19421773395329093, 1125899911364745, 264419141218435, 246302988501538]))
      (.split (1148684133074931985 ||| (75058864228488 <<< 64))
        (bucketFromLimbs [10369693450631005254, 34086541746, 246302988501538, 2321357693782458424, 16141712654436794368, 2206199347043893248, 16294870221808738367, 94857552482852866, 259067985])
        (bucketFromLimbs [10434995645227877446, 17519447403371, 2310417175693623312, 15996801334259023872, 17220657895704625428, 17161564901238636544, 4034665614705483764, 2080663028650501886, 17592634714014])))
    (.split (5711956456586023185 ||| (75058864228488 <<< 64))
      (.split (5711954110204285713 ||| (75058864228488 <<< 64))
        (bucketFromLimbs [14979409144221418566, 35191112604606, 23131143619936324, 4607517770114007040, 16298548221652762624, 279142255689728, 35129341054963, 210966574710240])
        (bucketFromLimbs [14998549442637743174, 35337116850792, 4328587777, 1112401051683, 1378382961189129985, 2459284396650271521, 12099107487744]))
      (.split (10342782772351799569 ||| (75058864228488 <<< 64))
        (bucketFromLimbs [14998549442637743174, 75349714280108, 4694542451781, 246302988501538, 42293261042775, 296361721925, 1792855025799215941, 1388534902219145216, 1827])
        (bucketFromLimbs [3138038353275798598, 185306070141849, 4563472385, 262791047077890, 5216806773176878422, 1225858721083621376, 50728431452160, 264900947349490]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d6_25 : LayerTable := .split (1081137173569147153 ||| (75058864333346 <<< 64))
  (.split (1081130138412716305 ||| (75058864229000 <<< 64))
    (.split (1081130138412716305 ||| (75058864228552 <<< 64))
      (.split (17447541991248171281 ||| (75058864228488 <<< 64))
        (bucketFromLimbs [8134500664866653254, 281474503749324, 228563658919891, 1157181133248332288, 25051715311173632, 2310644580787159061, 1071874243370688273, 61679])
        (bucketFromLimbs [8288467477127382086, 245198137856518, 4616555592883309790, 72616000167608320, 17220678924185436160, 17605104697344, 15978489234419679296, 16294870221808787759, 57346]))
      (.split (1081127793360572913 ||| (75058864229000 <<< 64))
        (bucketFromLimbs [10493542921420031046, 9856990864579, 17379385288408694929, 16294870221808793608, 288231479958364162, 280294126588908, 35120750858225, 246298121003010, 225])
        (bucketFromLimbs [10943904602143999046, 248347180819866, 937030197469839873, 1378403993406934273, 37525701853184, 208635548336640, 150328377379])))
    (.split (1081031620452880657 ||| (75058864237226 <<< 64))
      (.split (17293822633779859729 ||| (75058864229000 <<< 64))
        (bucketFromLimbs [10943904602143999046, 250838404983262, 4694542451781, 2203385397761, 4917887566969, 1234903734344425507, 6946626946279342080, 17457254789204156451, 3217756498])
        (bucketFromLimbs [17746617789479535686, 5452135359, 3074021056111511143, 16294870221808738303, 576744430598414338, 281329010477535, 16497472769793, 2487695403458756643, 1230195774512470442, 1]))
      (.split (5711963490412859665 ||| (75058864237226 <<< 64))
        (bucketFromLimbs [1759411446771237958, 10348305854192, 1378382961189129985, 2459284396650271521, 13836399764482293760, 197319975969292288, 12884158400174555136, 14661])
        (bucketFromLimbs [11021345555435373638, 157822442645506, 9346808492863127632, 8518872670165563728, 60642913003725, 246302988501538, 4610876773860705349, 16294870221808741579, 6151072674647957506, 5996069134556681573, 0]))))
  (.split (1081127793612231153 ||| (75058882054280 <<< 64))
    (.split (1081130138412716305 ||| (75058881005704 <<< 64))
      (.split (1081130138412716305 ||| (75058864752776 <<< 64))
        (bucketFromLimbs [10373071193301337158, 8315820462, 246302988501538, 10930912085541257222, 614741349672938177, 8757530952546683023, 140744090813201, 2387429860614301288, 16294870221808795646, 57346])
        (bucketFromLimbs [17790106008389829702, 141769442720858, 234192545092010193, 7211241061962809328, 7320601196421536650, 16217512857020865746, 8053736065735852032, 175992591264094, 12297744951719781992, 16294870221808762879, 57346]))
      (.split (1081137173569147153 ||| (75058882028274 <<< 64))
        (bucketFromLimbs [9519216490690004038, 107609558108973, 9223770654448515466, 9751304443509407744, 614741350980610234, 36357865349405, 8061635384116646690, 7211241061962748178, 58546797303392906, 9219036347376699830, 0])
        (bucketFromLimbs [9056225351257965638, 2068967288653, 3088630396012881304, 3450056317304102397, 13835867304430149617, 2203318280193, 937030197469839873, 3329])))
    (.split (1081127793360572913 ||| (75058884151432 <<< 64))
      (.split (3396540951782429169 ||| (75058882054280 <<< 64))
        (bucketFromLimbs [11133059428643652678, 39647230059579, 208635548336640, 150328377379, 2349418742307, 4694542451781, 7116977931897, 1234903734344425507, 0])
        (bucketFromLimbs [15764167220464075846, 35268452951304, 13820158929466073277, 1225858721083621376, 5327519756599689216, 562953995621855, 17873084962800139785, 1081161882515078658, 84724616532000768, 265115204387116]))
      (.split (1081127793360573425 ||| (75058897782920 <<< 64))
        (bucketFromLimbs [11438894252987139142, 87821971898355, 4768253953162967434, 3450056317304082447, 13835867304430149617, 966367698945, 966367641889])
        (bucketFromLimbs [11808604526725710918, 248347247930778, 1378382961170255105, 2459284396650271521, 13673139295790039040, 9851920539910144, 153971506695831552, 0]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d6_26 : LayerTable := .split (17908563982680003057 ||| (75059421122304 <<< 64))
  (.split (1081130138412716305 ||| (75059401099400 <<< 64))
    (.split (17908563982964306739 ||| (75059100184576 <<< 64))
      (.split (1081127793360572689 ||| (75058897913992 <<< 64))
        (bucketFromLimbs [11808604526725710918, 255528685958690, 7116977931897, 3550422885586518085, 1248326423303487488, 2809685416549072843, 2139797739759, 17587673734561988610, 4261607433])
        (bucketFromLimbs [11814234069209728070, 262649707785646, 39407102334533647, 67835473446236485, 338061759403328689, 1463955824933077009, 509778211769624737, 14342428224317882368, 96767611265702, 4679577838233781862, 141748666368]))
      (.split (4240889663796211 ||| (75059100186760 <<< 64))
        (bucketFromLimbs [11813006748147467334, 142672912850873, 2459246875517915198, 15599624684566688547, 153966815607431158, 1767984263630620808, 5617713989441421312, 54324671596811022, 0])
        (bucketFromLimbs [14813257900819956806, 215590652508795, 225374115598623, 15599531864899386014, 7851042875549679616, 60297550684909, 18410435038687592561, 7379147993735298799, 9223278210574227868, 16141712654436794368, 0])))
    (.split (1220748762017632529 ||| (75059421122304 <<< 64))
      (.split (1081137173569147153 ||| (75059421120752 <<< 64))
        (bucketFromLimbs [15745202853035066438, 281262154556476, 16497472769793, 15656459464587804706, 8757812427308064087, 140743570777107, 12229166680642028816, 8724458233340659184, 67553996423917706, 9804498251281171254, 0])
        (bucketFromLimbs [6772485451174396998, 8433772950, 12287700075465278992, 11542444438693384160, 6917810505303212079, 36310273606402049, 554076012929, 11497761658941407344, 6918021614755971072, 0]))
      (.split (17294095832354591217 ||| (75059421122304 <<< 64))
        (bucketFromLimbs [1573367822141113414, 192496119133514, 2315800630513836067, 13892972413286940672, 2487404264796733509, 6303350629021072142, 227536594404971, 17595012585594, 122053558624257])
        (bucketFromLimbs [15471476272206464070, 198124789004265, 13596576796468314353, 258679450692157440, 461339836175876403, 307370674603886183, 12906842035267, 73031155727, 15663119]))))
  (.split (17908844293704847857 ||| (75059421122304 <<< 64))
    (.split (17908563982964357529 ||| (75059421122304 <<< 64))
      (.split (17908563982964306739 ||| (75059421122304 <<< 64))
        (bucketFromLimbs [16085936146365826118, 157227898804485, 3940650278257155, 63332775998053900, 63331869979246592, 323158016])
        (bucketFromLimbs [16085936146365826118, 197789618313477, 74375948673539, 96726958473313, 1146756269727]))
      (.split (17908563986707714545 ||| (75059421122304 <<< 64))
        (bucketFromLimbs [16085936146365826118, 134048008739077, 2459246872195633214, 1226968145244201505, 56329355591680, 72902020704593793, 259])
        (bucketFromLimbs [16085936146365826118, 175928723417093, 21033096647457, 37526274384417, 179943431648427, 1868367724979, 2349418742307, 2426730512949])))
    (.split (1080863975261934065 ||| (75059421153416 <<< 64))
      (.split (5711963490412859665 ||| (75059421127410 <<< 64))
        (bucketFromLimbs [16086217621342536774, 140159429613697, 14207541870291915762, 13835445087670157961, 1018111487731851489, 21032775778304, 4631107792393019937, 277096199667917])
        (bucketFromLimbs [13764070993582638150, 72578902773664, 4563472385, 262791047077890, 14682361369832205396, 2386072757784837939, 1666894812635281830, 1518416627759805182, 15299159527423934464, 966502278]))
      (.split (1080865009813098993 ||| (75059421153416 <<< 64))
        (bucketFromLimbs [15840623600286647366, 35182821619100, 459648640762315235, 16001289476156489728, 310471636660842738, 18208332152816271360, 0])
        (bucketFromLimbs [15840623600286647366, 32988628305052, 67835473430634014, 1081145385829863905, 72340172821237505, 57454654193664, 225201457397775]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d6_27 : LayerTable := .split (1081144432063877617 ||| (75059421153416 <<< 64))
  (.split (1081127793494790641 ||| (75059421153416 <<< 64))
    (.split (1080956561604415985 ||| (75059421153416 <<< 64))
      (.split (1080897995430367729 ||| (75059421153416 <<< 64))
        (bucketFromLimbs [15840623600286647366, 35256106730925, 141738180641, 279181328449, 17115727855729, 264917611380752, 15397927587329])
        (bucketFromLimbs [15840623600286647366, 37524187109309, 32784217345489, 2349418742307, 2401228362287, 842454605366363201, 307652149938037537, 71633033]))
      (.split (1081127793360573425 ||| (75059421153416 <<< 64))
        (bucketFromLimbs [15840905075263358022, 175856151971215, 9384789870729, 96154367514489, 9288678524715014, 142144863239471104, 0])
        (bucketFromLimbs [15840905075263358022, 8733605930384, 18295877651136576, 36310826046455873, 1103823437824, 288511851162042881, 1025])))
    (.split (1081129992383828465 ||| (75059421153416 <<< 64))
      (.split (1081127827720311281 ||| (75059421153416 <<< 64))
        (bucketFromLimbs [15840905075263358022, 17529967388048, 2306124484458909697, 1099176555902410753, 12736937047722426368, 844446405165056, 1407413538586624, 0])
        (bucketFromLimbs [15840905075263358022, 18762642793887, 4785074618826963, 9288678226652735, 18295873488355393, 36310271999934593, 72339069023092993, 16843265]))
      (.split (1081136589453595121 ||| (75059421153416 <<< 64))
        (bucketFromLimbs [15840905075263358022, 18775562692530, 134545039761159489, 19421776574332795, 3837348357752557449, 13835904825264452929, 231092721111055842, 411])
        (bucketFromLimbs [15840905075263358022, 25810933820952, 153685338177484097, 153966815446482947, 159033361877369925, 3837348357785064297, 13547672250089485633, 48098]))))
  (.split (17294102944820433393 ||| (75059421153416 <<< 64))
    (.split (5711707819599663601 ||| (75059421153416 <<< 64))
      (.split (1148681788022788593 ||| (75059421153416 <<< 64))
        (bucketFromLimbs [15840905075263358022, 16722757334228, 296361721925, 17328972838891356164, 3659230532141056, 47569515877236741, 18295873489928361, 279185522881, 1112688523037704305, 0])
        (bucketFromLimbs [15908459069673915462, 17461529982816, 2310417175693623312, 202946554895597568, 810381924127211537, 3459327463790935376, 16429841940469, 23662495534809156, 2301673528244633600, 0]))
      (.split (5711970602878702065 ||| (75059421153416 <<< 64))
        (bucketFromLimbs [2025550272645907526, 87090180613726, 792915010287383873, 13043271290847234817, 307654498891903714, 615027518512038435, 932533714603213893, 1657])
        (bucketFromLimbs [2025550272645907526, 87382498964898, 4612162406293520453, 4717293523483295744, 2373694975570374777, 966367649553, 263947450060786, 262791047077890])))
    (.split (1081137173569147377 ||| (75059421170892 <<< 64))
      (.split (1081137173569147377 ||| (75059421153528 <<< 64))
        (bucketFromLimbs [14688827999881610310, 16494597080482, 63331870028530403, 9320702054301696, 1328017623232806912, 13792277620056542, 18433234649235914945, 642062636976504832, 0])
        (bucketFromLimbs [16003035142885033030, 6286911920, 54326736413851793, 288512954935017713, 1103873771009, 8647390677929369089, 615025173459901953, 11729985148245, 7379617126433758687, 1229768867648116055, 14075180425761]))
      (.split (1081127793360572689 ||| (75059434653832 <<< 64))
        (bucketFromLimbs [15852164160231392326, 281425375765944, 11540650140172293, 2533274790723605, 11540821942796329, 67835679840665609, 13793308977463777, 180426838760292352, 279193911937, 180428213166604353, 4222128935141696, 19985328946085959, 15])
        (bucketFromLimbs [16420747951117124678, 16353448737948, 17755157781737832450, 9262215585671082231, 131947578423571, 12557922237923329792, 11542444438693384176, 6917810505303212079, 2243637040971366401, 34236751371623]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d6_28 : LayerTable := .split (1080881503007609105 ||| (75059434784904 <<< 64))
  (.split (17908563983236796689 ||| (75059434753792 <<< 64))
    (.split (17601466506670969105 ||| (75059434753792 <<< 64))
      (.split (17294095832102932977 ||| (75059434753792 <<< 64))
        (bucketFromLimbs [2217387035634713670, 193316567007195, 2257251155257532243, 13892972413286940672, 2949682353758289989, 10987094244958255343, 6917810502886271097, 1625407489])
        (bucketFromLimbs [16056948690544247878, 139506250121225, 2459246871841936161, 202663018318799393, 86412821015871119, 1318615188375, 58830954528047313, 285701460775337984, 339]))
      (.split (17908563982949626675 ||| (75059434753792 <<< 64))
        (bucketFromLimbs [16671408564703609926, 140606190035223, 1095234289679, 144959613241986577, 906238099985, 22140556414241])
        (bucketFromLimbs [16671408564703609926, 197720952316197, 75063143440739, 8242042263417, 2924543828570407179, 0])))
    (.split (1080863975262851345 ||| (75059434784904 <<< 64))
      (.split (17908839869888532753 ||| (75059434753792 <<< 64))
        (bucketFromLimbs [16671408564703609926, 179081095061797, 4918212268624257361, 7458356261650711617, 642327911074562048, 122445347224223744, 22800164608606208, 0])
        (bucketFromLimbs [16671690039680320582, 137084209438181, 2426730512949, 588428411017, 15670663043799990341, 9062675878424621245, 60141282388775, 11909436000386425235, 4222189075183883, 0]))
      (.split (1080865009813098769 ||| (75059434784904 <<< 64))
        (bucketFromLimbs [16426096018624431174, 2270572363196, 7151120549473, 4222128693108464, 243480532074103023, 18208332152816271360, 0])
        (bucketFromLimbs [16426096018624431174, 32919962307772, 67835473430634238, 63331870044131809, 6303069155757719552, 51677298163712]))))
  (.split (1081127793368961297 ||| (75059434784904 <<< 64))
    (.split (1080956561604415761 ||| (75059434784904 <<< 64))
      (.split (1080901499855245585 ||| (75059434784904 <<< 64))
        (bucketFromLimbs [16426096018624431174, 52642466745773, 2459246871825158689, 13672648093231751713, 2017909505496497344, 1684631240306593281, 18293866868882077008, 0])
        (bucketFromLimbs [16426096018624431174, 38348916252845, 31890836884737, 2349418742307, 2401228362287, 842454605366363201, 307652149938037537, 71633033]))
      (.split (1081127793360572721 ||| (75059434784904 <<< 64))
        (bucketFromLimbs [16426377493601141830, 175787500653999, 9384789870729, 96180136793977, 1970329131548680, 38654705671, 25])
        (bucketFromLimbs [16426377493601141830, 143739497904, 1653562409025, 17879290658099824129, 141736083456, 4259905])))
    (.split (1081127810540441873 ||| (75059434784904 <<< 64))
      (.split (1081127793897443601 ||| (75059434784904 <<< 64))
        (bucketFromLimbs [16426377493601141830, 968389995952, 144396663069409537, 288516253469901313, 8663066542080, 1153202979585720577, 4097])
        (bucketFromLimbs [16426377493601141830, 51684137676208, 306526249921089761, 729876713533605153, 25430889398272, 168923641348098, 12885229571]))
      (.split (1081129992383828241 ||| (75059434784904 <<< 64))
        (bucketFromLimbs [16426377493601141830, 281373904055736, 18795063214088, 262791585792017, 141738180641, 279181328449, 554067624065, 1103840215297])
        (bucketFromLimbs [16426377493601141830, 3176057974738, 1378382961189129985, 2459284396650271521, 13663568854521872384, 82472756591263744, 15535148433408]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d6_29 : LayerTable := .split (1081127793360572913 ||| (75059437930632 <<< 64))
  (.split (5711707819599663377 ||| (75059434784904 <<< 64))
    (.split (1081144286607511825 ||| (75059434784904 <<< 64))
      (.split (1081137173820805393 ||| (75059434784904 <<< 64))
        (bucketFromLimbs [16426377493601141830, 42080515830260, 153685337856614945, 115686218613833731, 38562071836295989, 1081145385569288465, 3617])
        (bucketFromLimbs [16426377493601141830, 46770763249208, 153685337856614945, 153966815446482947, 159033361877369925, 1081145385597338729, 1378403993406934561, 0]))
      (.split (1099142191870054673 ||| (75059434784904 <<< 64))
        (bucketFromLimbs [16426377493601141830, 91404852968624, 206582491316258, 150328377379, 296361721925, 17328972838891356164, 3659230532141056, 47569515877236741, 3735721])
        (bucketFromLimbs [16462406290620105798, 418642571056, 1112688523037704305, 297972197818368, 4624669249297711104, 10233373531115102224, 19140298684915460, 361061028058, 35120750858225])))
    (.split (17293856653964153105 ||| (75059434784904 <<< 64))
      (.split (5711958800308572433 ||| (75059434784904 <<< 64))
        (bucketFromLimbs [2611022690983691334, 71490675895934, 1378382961189129985, 2459284396650271521, 12099107487744, 196686769226274, 2349418742307])
        (bucketFromLimbs [2611022690983691334, 79909098059526, 7116977931897, 296361721925, 4612162406293520453, 4717293523483295744, 2310644580787187833, 1071874243370688273, 61679]))
      (.split (1081127793360572689 ||| (75059434785416 <<< 64))
        (bucketFromLimbs [14193717982627185734, 280243521544118, 1157195427335704320, 17605104697344, 18437210681116590144, 54324880958611759, 9590960884137, 17379385288408694929, 288512954935080968, 1103873771009])
        (bucketFromLimbs [7203603595366843462, 35055381147057, 1844528977344528931, 90353815416474283, 347913388513, 7289543072281075087, 1229768867648115975, 14075180425761, 6786343261941399560, 11540477052247558, 56578192627007689, 265]))))
  (.split (1153187732450644465 ||| (75061139083008 <<< 64))
    (.split (4259713936986609 ||| (75061139083008 <<< 64))
      (.split (1081130138412716529 ||| (75060566460552 <<< 64))
        (bucketFromLimbs [17146958931555337286, 968457107376, 17020985880776810755, 58828273421130881, 18442244047576826689, 6566976530245222400, 2102899552617073038, 10206038203770573288, 12663000942363286285, 11985925834434712652, 6566976530245222400, 1611762062])
        (bucketFromLimbs [15957858376481326151, 8794335127549, 246302988501538, 18445341363231850769, 270498487706124238, 73077425569, 3994706733654017041, 2467146995710560561, 18293865906809344287, 0]))
      (.split (1152921569332376371 ||| (75061139083008 <<< 64))
        (bucketFromLimbs [16628619911772062791, 18629179842457, 54324670507319521, 1144477258497196032, 34995962327479, 4684074608651599888, 141748666368])
        (bucketFromLimbs [17777037816751539271, 54708258856809, 1216534853340368958, 1242993497422832067, 1149543804903231841, 58828274409737956, 13777074214373687712, 3222371938])))
    (.split (17293822573971182065 ||| (75061139083008 <<< 64))
      (.split (3458764578531390451 ||| (75061139083008 <<< 64))
        (bucketFromLimbs [17786326490982990919, 263954009674207, 4607325828872536272, 13835480279558520832, 9474538606467940352, 13627293238585991983, 2949027573109161440, 62487449091447293, 72358110171269])
        (bucketFromLimbs [1636699706504070215, 89065312894827, 461339836175876289, 3667056000331941254, 2099803326815294661, 243214699730585, 4631319781755928645, 6864945190603915264, 36983]))
      (.split (17293822633828234227 ||| (75061139083008 <<< 64))
        (bucketFromLimbs [15472320711739655239, 246141664264047, 2306687434429239043, 246282029367296, 34424162877665, 181])
        (bucketFromLimbs [15472320711739655239, 19578110967663, 279172908989, 1120986478133, 2386346089503523009, 0]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d6_30 : LayerTable := .split (17447507971112301363 ||| (75061139083008 <<< 64))
  (.split (17293878584067166481 ||| (75061139083008 <<< 64))
    (.split (17293839126487970803 ||| (75061139083008 <<< 64))
      (.split (17293822634398816665 ||| (75061139083008 <<< 64))
        (bucketFromLimbs [15472320711739655239, 281412473880431, 3659178991157456, 2167657440101794029, 8766538149668126720, 0])
        (bucketFromLimbs [15472320711739655239, 169095083032431, 45317474393792866, 3655045734723485857, 8611578766170390528, 17357138070760980480, 3387579936528203776, 0]))
      (.split (17293860154662526737 ||| (75061139083008 <<< 64))
        (bucketFromLimbs [15472320711739655239, 35195115376239, 1441153950932795585, 1107341524955361085, 2595482972157181695, 244143121891328, 234029267])
        (bucketFromLimbs [15472320711739655239, 168812189688207, 3691544322709930852, 7458356261650707259, 1112413503488, 34021222584307, 281406284497105])))
    (.split (17447507970827948529 ||| (75061139083008 <<< 64))
      (.split (17294088798091547121 ||| (75061139083008 <<< 64))
        (bucketFromLimbs [15472320711739655239, 93608442708911, 54324670507319521, 261941737947136, 153460142288307, 16643254452259, 893465921])
        (bucketFromLimbs [15472602186716365895, 229528257393237, 8491409409977, 17899822525824041200, 3461598071267262464, 24769948274401279, 4222128661655367, 4222124651774207, 239]))
      (.split (17447507971112252211 ||| (75061139083008 <<< 64))
        (bucketFromLimbs [15626006049023673415, 262780693022165, 3940650278257155, 63332775998053900, 63331869979246592, 323158016])
        (bucketFromLimbs [15626006049023673415, 21871730853333, 74375948673539, 96726958473313, 1120986464319]))))
  (.split (17908839526291149297 ||| (75061139083008 <<< 64))
    (.split (17447783514439094769 ||| (75061139083008 <<< 64))
      (.split (17447507974855660017 ||| (75061139083008 <<< 64))
        (bucketFromLimbs [15626006049023673415, 232977963386325, 2459246872296689726, 1226968145244201505, 56329355591680, 72902020704593793, 259])
        (bucketFromLimbs [15626006049023673415, 10835956949, 21033096647457, 37526274384417, 173320389963429, 3801161991029, 2349418742307, 2349418742307]))
      (.split (17601230829215879665 ||| (75061139083008 <<< 64))
        (bucketFromLimbs [15626287524000384071, 245128090453193, 150328377379, 3896485865396961826, 141748666368, 17166613738103505089, 1225879749564366848, 0])
        (bucketFromLimbs [15779972861284402247, 233325195918929, 4986955547958248516, 141748666368, 17166613738103505089, 1225879749564366848, 14373977043249201152, 0])))
    (.split (17294088796946502129 ||| (75061139099460 <<< 64))
      (.split (1081127793360572913 ||| (75061139089954 <<< 64))
        (bucketFromLimbs [16240747398159746119, 274368977870701, 2763254153122874455, 141748666368, 17166613738103505089, 1225879749564366848, 11572980582881296384, 3891341095])
        (bucketFromLimbs [7313799237977326663, 8667195798538, 7307808374124192852, 9289640599112006, 1170372953175556096, 3684826445248523836, 10297146249203159299, 48882]))
      (.split (1081127794505617905 ||| (75061139122858 <<< 64))
        (bucketFromLimbs [15703482332716024903, 54178478032752, 1193351530769430965, 450643159995660196, 280847944779583, 10423248024473444387, 3450056317304053810, 14916731214999068657, 3837406910785580801, 0])
        (bucketFromLimbs [7234000785727177799, 152398329246850, 2349418742307, 4694542451781, 2349418742307, 4771854222423, 3550422885586518085, 4689303821297385472, 3222028403]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d6_31 : LayerTable := .split (1081137173569147377 ||| (140738633671202 <<< 64))
  (.split (1081127794505617681 ||| (75815349029000 <<< 64))
    (.split (1081127793360572689 ||| (75068024719496 <<< 64))
      (.split (17294095832102932977 ||| (75061711736576 <<< 64))
        (bucketFromLimbs [17072433176118969415, 189930044080463, 5918008959963300352, 1700953285405696681, 9800978660413992844, 12762647774223175442, 1119643827376156597, 6010108091515338752, 16074183227203389970, 24304])
        (bucketFromLimbs [3789607988965950535, 28081129320029, 3364147665370096164, 562952959962013, 16054461147486303275, 7379147992454263720, 9223278210574227868, 16141712654436794368, 5474026374399459328, 35122660723156, 585758364430041297, 4293919760]))
      (.split (1081127793360572913 ||| (75609176967304 <<< 64))
        (bucketFromLimbs [17790106180190618702, 140773008210994, 9223804735533971849, 15766856088141955072, 153685341578862881, 2392255830822150691, 11652863737000863228, 293016348403965937, 18442244940984551457, 214204660602961920, 38842176673087808, 0])
        (bucketFromLimbs [16687590532632888518, 6312079280, 396605255927791825, 13792273865179729, 18064214769975361616, 307370675717357905, 4631107795041961031, 65978084211849, 4626112383016435776, 275001949894524700, 4958823078040766241, 0])))
    (.split (5711954110204285201 ||| (112588859017352 <<< 64))
      (.split (1081137173569147153 ||| (110243236291106 <<< 64))
        (bucketFromLimbs [17417180750405518582, 5315092462660, 4323939726907752517, 45037168805085184, 13843006438726942171, 585753897609527296, 281406325393441, 15269858009686016256, 247383236923114, 4617948938128596995, 2162009296651657227, 1156697582702989823, 2652930412])
        (bucketFromLimbs [1145441824875308103, 35183023634845, 246302988501538, 5319960586845167923, 58828270668456375, 292742913742406673, 922395848027996144, 5840359472562249727, 14143277844884637283, 13585460416036782084, 1006745669]))
      (.split (1081127794505617905 ||| (140738061043848 <<< 64))
        (bucketFromLimbs [11600330238398791684, 281461816982467, 18159776541436624965, 11472173857711325184, 153685338961547330, 4631107795578708515, 65978084211849, 246302988501538, 9873873569949950259, 602744107])
        (bucketFromLimbs [9696165645144457220, 70308118342109, 4323939726907752517, 14401108700226977792, 4318715725651, 211126705390660, 4323939726907752517, 17189147967480856576, 145268588373851, 7109151010119557427, 65522]))))
  (.split (4240889663796211 ||| (150117948650564 <<< 64))
    (.split (4922171682752377651 ||| (150117948649472 <<< 64))
      (.split (17293860154647843313 ||| (150117948608324 <<< 64))
        (bucketFromLimbs [5011090610569904132, 281341820346863, 9911960033998693784, 18296727291331371025, 1416316814637743198, 9289640599141361, 1170372953175556096, 3684826445248523836, 4355])
        (bucketFromLimbs [7911868323472377996, 240730494677962, 2382742028167479842, 3634845668708581376, 63331870110922040, 828928688161, 4918212272062206014, 37414903454083]))
      (.split (17601193308396270387 ||| (150117948649472 <<< 64))
        (bucketFromLimbs [4975979583602788492, 38273514411022, 1233704823480852803, 12525917942039838746, 209950760101724, 18706013045825, 16133158190906147362, 141748666368])
        (bucketFromLimbs [17655582859487709324, 213039724368623, 2459246875517915198, 14984883335430615843, 153685340487585510, 8150355613542650959, 15676195258190987264, 54324674548900587, 0])))
    (.split (17293822633813545457 ||| (150120560217924 <<< 64))
      (.split (4259710195798513 ||| (150119026847744 <<< 64))
        (bucketFromLimbs [1287254703913928844, 4491005681892, 225374115598623, 14984762374708195862, 9189099242588078080, 137514063864791, 2396795998337761473, 14770118039871356928, 0])
        (bucketFromLimbs [8471407691686905996, 243002390318900, 6003134595908655975, 11582413819728046914, 269428777480772, 18706013045825, 174772133212151, 2382744373291189316, 8416942716373762048, 1006761029]))
      (.split (17447507971097563633 ||| (150121132855040 <<< 64))
        (bucketFromLimbs [15474103423242963085, 168681894586909, 54324670507319521, 261941737947136, 18705440514593, 209948988854261, 2382742028167479842, 0])
        (bucketFromLimbs [7236064967912163469, 18704229342477, 10514775010643229629, 262780494438072, 12297744951719781992, 16294870221808762879, 11960471213316300802, 2301798693152771063, 585753897609527296, 281406325393441, 17490200910942111881, 28221287081741]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def layer6 : LayerTable := .split (5711956455256428817 ||| (4398062274696 <<< 64)) (.split (1081127803095552273 ||| (1031364839560 <<< 64)) (.split (1081127793612230929 ||| (275464226952 <<< 64)) (.split (1080901499855245809 ||| (1145342088 <<< 64)) (.split (1081137174714192145 ||| (572662514 <<< 64)) (d6_0) (d6_1)) (.split (1081130138412716529 ||| (69864818824 <<< 64)) (d6_2) (d6_3))) (.split (5711970894936477969 ||| (1031362611336 <<< 64)) (.split (1080863979092250897 ||| (1030825740424 <<< 64)) (d6_4) (d6_5)) (.split (17908563982915932433 ||| (1031364824900 <<< 64)) (d6_6) (d6_7)))) (.split (6072033319213535505 ||| (1033082769152 <<< 64)) (.split (5761493707434955025 ||| (1031364839560 <<< 64)) (.split (5692813812933005585 ||| (1031364839560 <<< 64)) (d6_8) (d6_9)) (.split (1081127794505617905 ||| (1031378471048 <<< 64)) (d6_10) (d6_11))) (.split (17293860156652589329 ||| (1033082785604 <<< 64)) (.split (17601230829215879665 ||| (1033082769152 <<< 64)) (d6_12) (d6_13)) (.split (1081130138664374545 ||| (1033082817740 <<< 64)) (d6_14) (d6_15))))) (.split (1081127858070434623 ||| (75058864228488 <<< 64)) (.split (17293822633813545457 ||| (38425068064580 <<< 64)) (.split (17601462572480926193 ||| (37531714850560 <<< 64)) (.split (1148686477875417585 ||| (37531714850560 <<< 64)) (d6_16) (d6_17)) (.split (1152921570177388817 ||| (38425068048128 <<< 64)) (d6_18) (d6_19))) (.split (1081031620452880881 ||| (75058864202274 <<< 64)) (.split (9982492457110016273 ||| (75058864194048 <<< 64)) (d6_20) (d6_21)) (.split (1081137174141669649 ||| (75058864202482 <<< 64)) (d6_22) (d6_23)))) (.split (3396550331991003409 ||| (75059434753792 <<< 64)) (.split (1081132483464859921 ||| (75058897782920 <<< 64)) (.split (17293856654536675601 ||| (75058864228488 <<< 64)) (d6_24) (d6_25)) (.split (1080881567465804273 ||| (75059421153416 <<< 64)) (d6_26) (d6_27))) (.split (17293822633847100401 ||| (75061139083008 <<< 64)) (.split (1081132483716518161 ||| (75059434784904 <<< 64)) (d6_28) (d6_29)) (.split (1081127793360572913 ||| (75061139122938 <<< 64)) (d6_30) (d6_31)))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d7_0 : LayerTable := .split (5711963490412859665 ||| (1031364839560 <<< 64))
  (.split (17908841871343292689 ||| (1031364808448 <<< 64))
    (.split (1081137173569147153 ||| (1145316082 <<< 64))
      (.split (1081127794505617905 ||| (572688520 <<< 64))
        (.split (1081130139557761297 ||| (15763592 <<< 64))
          (.split (1081137174714192145 ||| (15737378 <<< 64))
            (bucketFromLimbs [18138424426768826609, 2147282843])
            (bucketFromLimbs [13584792918640754929, 7379147991526960168, 7204932857187621207, 0]))
          (.split (5711954110776807697 ||| (15763592 <<< 64))
            (bucketFromLimbs [6763626569244803313, 4631107795041541773, 65978084211849])
            (bucketFromLimbs [2056028248856002801, 2392255830754916597, 2678385066755925500, 9197])))
        (.split (1081132483464859921 ||| (586320008 <<< 64))
          (.split (5711954110204285425 ||| (572688520 <<< 64))
            (bucketFromLimbs [12236991009807344164, 4631107795040658023, 65978084211849])
            (bucketFromLimbs [12515378695374316276, 307370678860653104, 3221537863]))
          (.split (1081137174141669649 ||| (1145307376 <<< 64))
            (bucketFromLimbs [7961465712269533940, 2401263030544408252, 18058140775413980929, 33822])
            (bucketFromLimbs [11314240974151697478, 58828272279026688, 18442244047576826689, 0]))))
      (.split (1081127793360572689 ||| (825206409352 <<< 64))
        (.split (1081127793933095185 ||| (274893670536 <<< 64))
          (.split (1081130138412716529 ||| (1145342088 <<< 64))
            (bucketFromLimbs [18232501844463207494, 3757082830])
            (bucketFromLimbs [11955414971697922113, 65956417896312, 12297744951719781992, 32767]))
          (.split (1081127793360572913 ||| (275450595464 <<< 64))
            (bucketFromLimbs [4577786953997549633, 171507601465211, 5319960586845167923, 535929271])
            (bucketFromLimbs [10636722796781371457, 206557315838318, 135111772724068481, 281135656468319])))
        (.split (5711963490412859665 ||| (1031364808448 <<< 64))
          (.split (1081132483464859921 ||| (1030825740424 <<< 64))
            (bucketFromLimbs [6334207988628259057, 246129595085385, 211126705390660])
            (bucketFromLimbs [10965315780448682225, 241750817977110, 8118120074275069987, 2938293144]))
          (.split (17601466506670969105 ||| (1031364808448 <<< 64))
            (bucketFromLimbs [10672624832191070449, 123136472352247, 13836404454729712709, 0])
            (bucketFromLimbs [11287084706350432497, 140785174816532, 202854346063039])))))
    (.split (1081132484609904913 ||| (1031364839560 <<< 64))
      (.split (1081127793364766993 ||| (1031364839560 <<< 64))
        (.split (1080881503900995857 ||| (1031364839560 <<< 64))
          (.split (17294095832102932753 ||| (1031364824900 <<< 64))
            (bucketFromLimbs [10749819645201744113, 118754478524306])
            (bucketFromLimbs [11041772160271253745, 211157568504747, 105490568777713]))
          (.split (1080939020760846609 ||| (1031364839560 <<< 64))
            (bucketFromLimbs [11042053635247964401, 53554841581, 71369793])
            (bucketFromLimbs [11042053635247964401, 35187191060449, 171511864007614])))
        (.split (1081130139557761297 ||| (1031364839560 <<< 64))
          (.split (1081127794690167057 ||| (1031364839560 <<< 64))
            (bucketFromLimbs [11042053635247964401, 949787669407, 169937665])
            (bucketFromLimbs [11042053635247964401, 206694764229598, 77117346087395]))
          (.split (1081132483716518161 ||| (1031364839560 <<< 64))
            (bucketFromLimbs [11042053635247964401, 212072198027234, 237047553])
            (bucketFromLimbs [11042053635247964401, 248627237271523, 572596769]))))
      (.split (5711707819599663377 ||| (1031364839560 <<< 64))
        (.split (1081144287180034321 ||| (1031364839560 <<< 64))
          (.split (1081137174714192145 ||| (1031364839560 <<< 64))
            (bucketFromLimbs [11042053635247964401, 9368209832999])
            (bucketFromLimbs [11042053635247964401, 220490620190826, 77469544153653]))
          (.split (1099142191870054673 ||| (1031364839560 <<< 64))
            (bucketFromLimbs [11042053635247964401, 223205122360034, 17365002993136238656, 0])
            (bucketFromLimbs [15672879952091676913, 277144314414201, 35120750858225])))
        (.split (5711954111349330193 ||| (1031364839560 <<< 64))
          (.split (5711954110455943441 ||| (1031364839560 <<< 64))
            (bucketFromLimbs [15673161427068387569, 278041692238956, 237047553])
            (bucketFromLimbs [15673161427068387569, 33130344707180, 572596769]))
          (.split (5711956455256428817 ||| (1031364839560 <<< 64))
            (bucketFromLimbs [15673161427068387569, 82746563982444, 196686769226274])
            (bucketFromLimbs [15673161427068387569, 299185305776, 4694542451781]))))))
  (.split (5711954110204285425 ||| (37531714850560 <<< 64))
    (.split (17601193308381590323 ||| (1033082769152 <<< 64))
      (.split (5711954110204285201 ||| (1031378471048 <<< 64))
        (.split (1081127793360572689 ||| (1031364839624 <<< 64))
          (.split (5711970602878701841 ||| (1031364839560 <<< 64))
            (bucketFromLimbs [15673161427068387569, 12102115623788])
            (bucketFromLimbs [15673161427068387569, 12394182312880, 2426087180313755712, 45240]))
          (.split (1081127794505617681 ||| (1031378471048 <<< 64))
            (bucketFromLimbs [12272455821593673969, 9384530957762, 7349583280339550416, 4165215791])
            (bucketFromLimbs [11627526053585748209, 212003546710018, 4323939726907752517, 0])))
        (.split (17293897675769319697 ||| (1033082769152 <<< 64))
          (.split (5711956455256428817 ||| (1033082769152 <<< 64))
            (bucketFromLimbs [17537518053790253297, 12094028880697, 246302988501538])
            (bucketFromLimbs [10673469276019163377, 18753270108606, 4009496862]))
          (.split (17294091142571168017 ||| (1033082769152 <<< 64))
            (bucketFromLimbs [10673750750995874033, 228689373921171, 246302988501538])
            (bucketFromLimbs [10827154613303181553, 246337969034212, 17367801177565430307, 0]))))
      (.split (1081132483464859921 ||| (1033082809002 <<< 64))
        (.split (17293822633813553971 ||| (1033082785604 <<< 64))
          (.split (17601193308668760337 ||| (1033082769152 <<< 64))
            (bucketFromLimbs [10980839950587199729, 211166016608841])
            (bucketFromLimbs [10981121425563910385, 158336879266911, 2386770062851522629, 32017]))
          (.split (17294088796946501905 ||| (1033082785604 <<< 64))
            (bucketFromLimbs [10750664089029837041, 277136517435160, 228650134336021])
            (bucketFromLimbs [2435149350006685937, 150107702526062, 211126705390660])))
        (.split (1081127793360572689 ||| (1034228116138 <<< 64))
          (.split (1081127793933095185 ||| (1033082817740 <<< 64))
            (bucketFromLimbs [7066257141827109105, 145724630516028, 16851357101065576995, 1023])
            (bucketFromLimbs [12273581740398477553, 114941727428445, 15833567928801182790, 536987785]))
          (.split (1081132483464859921 ||| (37530010552456 <<< 64))
            (bucketFromLimbs [4128172803428065827, 37383109979567, 211126705390660])
            (bucketFromLimbs [8759280595248488995, 33000037969533, 2210723985604896152, 3975026126])))))
    (.split (17908563982949626675 ||| (75058864197376 <<< 64))
      (.split (5711954110204285201 ||| (38425068048128 <<< 64))
        (.split (17294091141998645745 ||| (37531714850560 <<< 64))
          (.split (17293822634673246705 ||| (37531714850560 <<< 64))
            (bucketFromLimbs [3174116021566579236, 281456855842670])
            (bucketFromLimbs [3174116021566579236, 18683597276079, 174772133212151]))
          (.split (17293822633813545457 ||| (37531714867012 <<< 64))
            (bucketFromLimbs [3481486696134615588, 229804934138938, 17601603151000911941, 15361])
            (bucketFromLimbs [4774228485945893412, 150056355118892, 6435167096159600849, 143386652269102])))
        (.split (1081137173569147153 ||| (75058864194048 <<< 64))
          (.split (17294091141998645521 ||| (38425068048128 <<< 64))
            (bucketFromLimbs [4345065325062660852, 281388218157982, 193473851225143])
            (bucketFromLimbs [5945177789441975028, 149987717434204, 2538485389964026195, 236897642147729]))
          (.split (17294095832675455249 ||| (75058864197376 <<< 64))
            (bucketFromLimbs [17240912654827930694, 246145363648256, 10275680477712616705, 36897])
            (bucketFromLimbs [10151416714362766406, 87967940358745, 4688585037488522854, 0]))))
      (.split (5711963490412859665 ||| (75058864202274 <<< 64))
        (.split (1081137173569147377 ||| (75058864202274 <<< 64))
          (.split (17908839526291149073 ||| (75058864197376 <<< 64))
            (bucketFromLimbs [10612191251238110278, 140797185051919, 238030629173917])
            (bucketFromLimbs [17745069668517692486, 35186602711993, 106522705223681]))
          (.split (1081137174141669649 ||| (75058864202274 <<< 64))
            (bucketFromLimbs [17745069668517692486, 157231571401658, 320934689])
            (bucketFromLimbs [17745069668517692486, 215781458967482, 18159776541436624965, 0])))
        (.split (1081137173569147153 ||| (75058864202482 <<< 64))
          (.split (9838147470852296977 ||| (75058864202274 <<< 64))
            (bucketFromLimbs [8056138024478458950, 35188373225162, 4563472385])
            (bucketFromLimbs [8056419499455169606, 16500417064653, 8842415230353277136, 29136]))
          (.split (1080881503328473361 ||| (75058864228488 <<< 64))
            (bucketFromLimbs [10367160175840609350, 246350710860198, 70305141755890])
            (bucketFromLimbs [10367160175840609350, 2397713632199, 4259372798]))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d7_1 : LayerTable := .split (5711954110204285201 ||| (1126931271682184 <<< 64))
  (.split (5711954110204285425 ||| (75059421153416 <<< 64))
    (.split (1081127793360572689 ||| (75058864229000 <<< 64))
      (.split (1081130138985238801 ||| (75058864228488 <<< 64))
        (bucketFromLimbs [10367160175840609350, 35185743731642, 210966574710240, 144396663052632577, 9851624184939009, 1081145385562603589, 1378403993406934561, 0])
        (bucketFromLimbs [10367441650817320006, 39861960858557, 246302988501538, 4694542451781, 246302988501538, 42293261042775, 3550422885586518085, 16141712654436794368, 5265209045379186688, 3214557935]))
      (.split (1080863979020947953 ||| (75059421153416 <<< 64))
        (bucketFromLimbs [1759411446771237958, 9386233179888, 3840306146370715920, 67835472998984631, 338061759403328689, 2482362123515068433, 10381758028525286102, 4154044114876760064, 7367347970527731985, 18702219129739, 10765688941330523544, 24062])
        (bucketFromLimbs [15840623600286647366, 35118663583117, 262791047077890, 153685338177484097, 153966815446482947, 307652149580596293, 466404036481190025, 4631107791929019633, 54175153893837])))
    (.split (17293822633828234227 ||| (75061139083008 <<< 64))
      (.split (1081127794505617681 ||| (75059434784904 <<< 64))
        (bucketFromLimbs [16056948690544247878, 123013324046345, 4768253953162967434, 3450056317304082447, 13835867304430149617, 1018111487731884257, 21032775778304, 572596769])
        (bucketFromLimbs [16426377493601141830, 2213985300434, 2349418742307, 4694542451781, 7116977931897, 3550422885586518085, 12861579504322609152, 229510857494770, 54324670507319521, 0]))
      (.split (5711954110204285201 ||| (563981318260872 <<< 64))
        (bucketFromLimbs [15472320711739655239, 281464014274415, 18705440514593, 209948988854261, 2382742028167479842, 17044589162875584512, 562952494683172, 3828319348494482616, 131418077020522, 211126705390660, 4323939726907752517, 0])
        (bucketFromLimbs [2818860532991524867, 9224010870221502089, 6764575537322524672, 153685339431479978, 2392255830822150691, 11652863737000863228, 293016348403965937, 18442244940984551457, 7736547233352515584, 12413334655406508609, 14143277844884619295, 13585460416036782084, 1006745669]))))
  (.split (1081127793360572913 ||| (9082258675894408 <<< 64))
    (.split (1081127793360572689 ||| (2326859248470152 <<< 64))
      (.split (1081132483464859921 ||| (2252831178524808 <<< 64))
        (bucketFromLimbs [2838563961750814725, 9224573880307218127, 6764575537322524672, 153685339431479978, 2392255830822150691, 11652863737000863228, 293016348403965937, 18442244940984551457, 7748369242504036352, 12417275485473671815, 14143277844884619297, 49156])
        (bucketFromLimbs [4782585773631799305, 18160941988131953306, 16542129119347212288, 286290951436442818, 9225773984573292544, 9910596566082191360, 2311303630633861121, 281466942642895, 246302988501538, 5319960586845167923, 58828270668456375, 292742913742406673, 65520]))
      (.split (1081127793360572913 ||| (4578659048523912 <<< 64))
        (bucketFromLimbs [4861399488668958737, 3698970604837741, 13836399764482293760, 13278226374046580736, 8271497702265601025, 11864881987867305361, 11068834581032502272, 140736056679904, 246302988501538, 5319960586845167923, 535929271])
        (bucketFromLimbs [4142394532492083217, 18442372388348814886, 7819301297413160960, 12440920465876651051, 14143277844884619309, 13585460416036782084, 4852065649545033797, 9749761866704450250, 7379147991661192360, 9223278210574227868, 16141712654436794368, 5474026374399459328, 35122660723156])))
    (.split (1081130138412716305 ||| (18015429874321544 <<< 64))
      (.split (1081127793360572689 ||| (18015429874321544 <<< 64))
        (bucketFromLimbs [4300021962566402081, 413874596669526, 7724725705239429120, 7365076438307243979, 16320201105696930700, 7058764847217468900, 2820133126360064078, 10386266782270700598, 4446465848429379584, 1148699382373106220, 16141464014985179105, 3758211074])
        (bucketFromLimbs [5334281778891915329, 13563963841533878781, 18014398520033280, 1063147209127690080, 21032775778304, 18014399082078753, 135952416905411647, 31654853]))
      (.split (1081127793360572689 ||| (18015429887953032 <<< 64))
        (bucketFromLimbs [5334281778891915329, 13853329497872572925, 307661534119919616, 466418265744801792, 16339043775768690688, 13838787620198478144, 18014399583600653, 13834002744248352955, 108368969844457472, 4299227393, 405611630535180433, 9503441])
        (bucketFromLimbs [15024451919700623425, 14775693820129287391, 262766386348032, 228650134336021, 14367328179216685996, 7031844371112704136, 4806516464196572124, 9397435275971434874, 17077113904481309360, 13924760894854791168, 1221337597738021135, 0]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d7_2 : LayerTable := .split (5711963490412859665 ||| (67591526125408000 <<< 64))
  (.split (17908841871343292689 ||| (67591524086509568 <<< 64))
    (.split (5711954110204285201 ||| (67555094494873736 <<< 64))
      (.split (1081127793360572689 ||| (19141329781164168 <<< 64))
        (bucketFromLimbs [3429666824529510465, 9241464178583797508, 6764575537322524672, 153685339431479978, 2392255830822150691, 11652863737000863228, 293016348403965937, 18442244940984551457, 450645084152594432, 18437736943211054497, 7509677706339155968, 7494557212504949831, 48128])
        (bucketFromLimbs [5964791499189190785, 35227535404935869, 13836399764482293760, 13278226374046580736, 126382543715974145, 4932506447654159681, 2392537305261555955, 10055879374248095128, 13510802302425150, 6831346303381332012, 132647610382675, 211126705390660, 4323939726907752517, 0]))
      (.split (17294091141998645521 ||| (67556195724431104 <<< 64))
        (bucketFromLimbs [8216608424093352177, 143324303524351821, 13836399764482293760, 13278226374046580736, 13018820355563731969, 16419829424780224786, 17351755618838708224, 9900537249349, 17657284360979914941, 12679502313890971648, 0])
        (bucketFromLimbs [13137185088834961649, 7523260434931769444, 1949566350039121920, 11499503292368514112, 13836399764482293760, 13278226374046580736, 16842344403040222209, 8575189277131276717, 15076511388450881536, 307370677336379327, 88009787053137, 202854346063039])))
    (.split (1152921570177388817 ||| (67591526125408000 <<< 64))
      (.split (1081132483464859921 ||| (67591525552785544 <<< 64))
        (bucketFromLimbs [6348390417871143153, 2517500705906842138, 13836399764482293760, 13278226374046580736, 12726085486431452161, 16361278162722103538, 4323770106996916224, 6601868131329, 384500691599366691, 307370676151633643, 3221537863])
        (bucketFromLimbs [12205395903056707825, 7090850951723564269, 2304489657001508864, 173398290784974, 12376454726038914113, 1094937662286026626, 29558924651908, 4967829177707331761, 13836399764482293760, 6630437715472023552, 20507]))
      (.split (5711707819599663377 ||| (67591526125408000 <<< 64))
        (bucketFromLimbs [15745544214570860785, 3458925735204318425, 16140192680972779520, 13836399764482293760, 11033635619462119424, 14143277844884643615, 7795766285379354628, 1148699380424796156, 535900129])
        (bucketFromLimbs [15745544214570860785, 856114837377952798, 15535148433408, 2459246871841936161, 792927108316799521, 12890064108013092864, 153971506695831552, 307661534119919616, 0]))))
  (.split (17293897679223329041 ||| (67591526125408000 <<< 64))
    (.split (17293897675448455441 ||| (67591526125408000 <<< 64))
      (.split (17293822633532395793 ||| (67591526125408000 <<< 64))
        (bucketFromLimbs [15745544214570860785, 1873961338764176414, 19422361808076800, 16610878003672842240, 14143277844884649281, 13585460416036782084, 2320479709009393733, 128049162776731, 206771471450126])
        (bucketFromLimbs [15745825689547571441, 789932853316828, 1009318035456, 9043509526906604289, 2846599874479160705, 7638238004884013056, 16640831616511442944, 15466413228032]))
      (.split (17293897675482175897 ||| (67591526125408000 <<< 64))
        (bucketFromLimbs [15745825689547571441, 1232899696261811420, 946037396738342912, 2459809821812260864, 4916523418205749248, 0])
        (bucketFromLimbs [15745825689547571441, 17369860111083719900, 54005205958656, 743375414076973777, 1666638767605156433, 37525701853184, 2540311665958798401, 9025])))
    (.split (17601193247966695697 ||| (67591526125408000 <<< 64))
      (.split (17294091142250303761 ||| (67591526125408000 <<< 64))
        (bucketFromLimbs [15745825689547571441, 17603452726499364060, 1996550014925864960, 11240201794485092352, 4967828421770018816, 86415450685243392, 13745760131841392640, 15535148433408])
        (bucketFromLimbs [15745825689547571441, 15141547002591333597, 37525701853184, 4694542451781, 211126705390660, 77469544153653, 206728524660804, 5128839362757198370, 13981713493211152384, 48596]))
      (.split (17601193308381616537 ||| (67591526125408000 <<< 64))
        (bucketFromLimbs [15745825689547571441, 13907001255549096224, 15466413228032, 59391220120617475, 1451003505163698176, 4919338168544854016, 0])
        (bucketFromLimbs [15745825689547571441, 12759445449290174752, 1233423348017725440, 2459284396650278106, 75047108673536, 306526251374438273, 17114506387414582337, 64673]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d7_3 : LayerTable := .split (17293822633813580185 ||| (67591527270715136 <<< 64))
  (.split (17293822634100723985 ||| (67591526125424452 <<< 64))
    (.split (5761493706105360657 ||| (67591526125424452 <<< 64))
      (.split (17601473911194587409 ||| (67591526125408000 <<< 64))
        (bucketFromLimbs [15745825689547571441, 12836238802884251937, 203512614436929536, 104430398954733568, 153971506695831552, 307661534119919616, 159038210896625664, 19422361808076800, 0])
        (bucketFromLimbs [15745825689547571441, 618374215761286500, 13294262423587323904, 6785823653754306560, 13415378001718169083, 15044872835585587958, 106800045793873, 14018301358591254563, 13792346873323726, 4608589793684684849, 70324718518237]))
      (.split (17293822633813545247 ||| (67591526125424452 <<< 64))
        (bucketFromLimbs [1930189411953410289, 7739411081086094675, 6946626946279342080, 13892831090604777507, 2320479709080961229, 53006349136027, 1095234289679, 144959613241986577, 529])
        (bucketFromLimbs [1930470886930120945, 1005037521731145199, 1451003505163698176, 720857415928709120, 6303069154459320320, 54005205958656])))
    (.split (1081127794505617681 ||| (67591526125447850 <<< 64))
      (.split (17294091141998645521 ||| (67591526125424452 <<< 64))
        (bucketFromLimbs [1930470886930120945, 4634432212819332591, 12099107487744, 7458242458862827841, 17421032637052512129, 172545479278592226, 307654498891858227, 547])
        (bucketFromLimbs [1930470886930120945, 17620751627310157296, 466418265744801792, 19422361808076800, 12020394443376230400, 13792275087762566, 4931798937563627713, 13836399764482293760, 13278226374046580736, 5081504807240350721, 41433721276769]))
      (.split (1081127794505617681 ||| (67591526125456588 <<< 64))
        (bucketFromLimbs [8516422392006050033, 7686305696087005831, 13278226374046580736, 5207324602866351105, 248411644763149, 35120750858225, 247260193677314, 1378382961189129985, 2459284396650271521, 0])
        (bucketFromLimbs [10976232213480472817, 9992294131998548753, 153971506695831552, 307661534119919616, 307661534119919616, 159038210896625664, 11731228099474685952, 157626472289284421, 13847514848848757787, 10383213151525339136, 18288777422478]))))
  (.split (5711954110204285201 ||| (288231407516551304 <<< 64))
    (.split (4297231030104883 ||| (67704112359206912 <<< 64))
      (.split (1081127793360572689 ||| (67629603587524744 <<< 64))
        (bucketFromLimbs [3448821974450831601, 17909074655185401738, 18047205370676117504, 58546798144436887, 8957720312823988378, 11582413818296664493, 269428777480772, 193473851225143, 5451831125690596815, 7243514240793893000, 13392405345110243081, 30504])
        (bucketFromLimbs [6799823633390108913, 4967965627769686631, 13836399764482293760, 13278226374046580736, 135389811690191873, 4689166282581017776, 9258067426917007372, 2522170979198982166, 17220657895704632082, 14984815203845472256, 5098517888361168896, 907831415]))
      (.split (17293822634673246481 ||| (67704114970758912 <<< 64))
        (bucketFromLimbs [6620667406007927025, 7300501896569245, 8060477957255593984, 461058361199218676, 1233423351989850919, 13981691215180001020, 2978739370883862516, 1407536562723285924, 5085393305823150080, 62731])
        (bucketFromLimbs [9599688247573479665, 4074213642909688377, 6149289997504806912, 106729186550046, 17443848735698981150, 11217340775361987080, 13297097127841467819, 7496397521482153984, 5638180052349944248, 14143277844884681451, 13585460416036782084, 1006745669])))
    (.split (5711954110204285201 ||| (2459566771565760256 <<< 64))
      (.split (1081127794505617681 ||| (2305844040578533512 <<< 64))
        (bucketFromLimbs [12887594103965352961, 9511709019727430213, 6764575537322524672, 153685339431479978, 2392255830822150691, 11652863737000863228, 293016348403965937, 18442244940984551457, 8103029517049659392, 7617288119423275707, 13998062582540319772, 5099424183008839366, 1610679938])
        (bucketFromLimbs [11623728837437890561, 16141121002655906116, 13278226374046580736, 8271497702265601025, 11864881987867305361, 11068834581032502272, 140736056679904, 246302988501538, 5319960586845167923, 58828270668456375, 292742913742406673, 17121280753431281648, 1762317302436383347, 220405149]))
      (.split (1081127794505617681 ||| (4611687049792227464 <<< 64))
        (bucketFromLimbs [8111870286617780772, 2454105251690374905, 12679502313890971648, 14665433652357169152, 7320601197923552168, 17750686461325273089, 11582695293547175898, 17657272310485717762, 6062575607755571200, 15276981582750068726, 15602760697991127482, 11165630160699326464, 11847841128438974357, 42611])
        (bucketFromLimbs [97223021843398658, 466240039115083, 13278226374046580736, 8271497702265601025, 11864881987867305361, 11068834581032502272, 140736056679904, 246302988501538, 5319960586845167923, 58828270668456375, 292742913742406673, 13720779489615609840, 806071795910930547, 3155978678]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d7_4 : LayerTable := .split (17361649826513490193 ||| (4919057724360232704 <<< 64))
  (.split (5711954110204285201 ||| (4919057723821164680 <<< 64))
    (.split (1080863979020947729 ||| (4919057723821164680 <<< 64))
      (.split (1081127793360572689 ||| (4919057518201833608 <<< 64))
        (bucketFromLimbs [9489820623239857222, 9259555012945903686, 6764575537322524672, 153685339431479978, 2392255830822150691, 11652863737000863228, 126382749874397169, 280993969734305, 396605255927791825, 18295873492550225, 18131488663814471856, 4285594991])
        (bucketFromLimbs [9985219537195451462, 9295587039900862886, 6596194639043756032, 2311022155657150209, 1096544287181, 246302988501538, 15723760507174715648, 1378664437788954285, 3612636243286256517, 7677058549612675072, 2311022155657150465, 244010750642651]))
      (.split (1081127793933095185 ||| (4919057723821164680 <<< 64))
        (bucketFromLimbs [17724375121366565958, 18436994361244953921, 16141393658053263360, 81346268284125184, 4328587264, 1378382961170255105, 4897])
        (bucketFromLimbs [17724375121366565958, 2602905710931324226, 13673139295790039040, 9851920539910144, 153971506695831552, 307661534119919616, 466418265744801792, 4784882632467087360, 6946556284938228003, 539189351])))
    (.split (1081144286034989329 ||| (4919057724358035592 <<< 64))
      (.split (1081127793360572689 ||| (4919057723837941896 <<< 64))
        (bucketFromLimbs [17724656596343276614, 16135815624557694532, 6408383667168608256, 562949986072034, 17873084962800139785, 1081161882515078658, 84724616532000768, 265115204387116, 585758364430041297, 4785074617779217, 22800164613849169, 17])
        (bucketFromLimbs [1439646945136297030, 576281344135784770, 16141712654436794368, 14342428224317882368, 96767611265702, 4688585037488522854, 262766386348032, 238030629173917, 9936408157708751616, 1081145388621492014, 251731457]))
      (.split (5711963490412859665 ||| (4919057724360232704 <<< 64))
        (bucketFromLimbs [1593079540774814790, 9800057413037845619, 8109427203701866496, 11269702814122670081, 158263878792125, 11533789218990915600, 6918021614755971072, 6730450865613897728, 6946556284938231587, 539189351])
        (bucketFromLimbs [2097764174017020998, 1119542423205742845, 13325914830993424384, 12139901920307376249, 13835445087670112256, 1018111487731851489, 21032775778304, 67835469959864865, 207467297309392]))))
  (.split (1080863975279818895 ||| (4919057724360263816 <<< 64))
    (.split (17908563983236796689 ||| (4919057724360232704 <<< 64))
      (.split (17908563982949618161 ||| (4919057724360232704 <<< 64))
        (bucketFromLimbs [2097764174017020998, 8224577551720901529, 461344526316011520, 1460015394302460451, 4222124847602620, 1013591391151784205, 148902474588098065, 13828096])
        (bucketFromLimbs [2097764174017020998, 11462159079970959870, 2459809821812260864, 6303069154627092480, 75153818907508736, 44624997384192]))
      (.split (17908844293704847633 ||| (4919057724360232704 <<< 64))
        (bucketFromLimbs [2097764174017020998, 14145797849311343102, 75047108673536, 17936429942669666177, 122441615018688980, 153966812289237861, 159033361877369925, 37028969])
        (bucketFromLimbs [2097764174017020998, 9190073220910019071, 12974701463991353344, 3194178036306707757, 960485313127617101, 16701453554675744768, 2459809822382668165, 4151095679081613448, 64425492480, 459648640762315011, 0])))
    (.split (1080881503900995857 ||| (4919057724360263816 <<< 64))
      (.split (1080880471695364369 ||| (4919057724360263816 <<< 64))
        (bucketFromLimbs [10855295124415661126, 1085629728104574615, 264925913022464, 306526249653567503, 18275326843684914017, 4405098847404096688, 17366125345643699473, 0])
        (bucketFromLimbs [10855295124415661126, 2306121578329927319, 9775344466199117824, 1080863912036466688, 72340172821245696, 19933247373312, 572596769]))
      (.split (1080939020760846609 ||| (4919057724360263816 <<< 64))
        (bucketFromLimbs [10855295124415661126, 2378181371407888023, 1009118582363193344, 17676654242861940736, 279142255689728, 32784217345489, 2349418742307, 2401228362287, 71369793])
        (bucketFromLimbs [10855295124415661126, 6917666864637734551, 307661534119919616, 4304728181413052416, 615041588968095744, 6303261444930076672, 281449207431168, 7036874418749447, 0]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d7_5 : LayerTable := .split (5711690295864660241 ||| (4919057724360263816 <<< 64))
  (.split (1081130138664374545 ||| (4919057724360263816 <<< 64))
    (.split (1081127794151198993 ||| (4919057724360263816 <<< 64))
      (.split (1081127793368961297 ||| (4919057724360263816 <<< 64))
        (bucketFromLimbs [10855295124415661126, 18504086206475928, 108367866037862400, 9007199355469824, 9288815965435936, 279177134080])
        (bucketFromLimbs [10855295124415661126, 72548381246549656, 1103823437824, 288511851162042881, 567742728901755905, 141750763520, 1090152585068875777, 3873]))
      (.split (1081127827720311057 ||| (4919057724360263816 <<< 64))
        (bucketFromLimbs [10855295124415661126, 4612246074868559512, 5639363428352, 1666613337273731841, 11070692317596751649, 1407387768494498, 2533296265232387, 5])
        (bucketFromLimbs [10855295124415661126, 1234213339757407896, 17222309366465626112, 9288953406488576, 18296427541233664, 36311375810723840, 72341272349704192, 72902315323097088, 15535148433408])))
    (.split (1081141863673434385 ||| (4919057724360263816 <<< 64))
      (.split (1081132484609904913 ||| (4919057724360263816 <<< 64))
        (bucketFromLimbs [10855295124415661126, 2613182632499670680, 37525701853184, 208489514992094, 1258434396229, 1378382961189129985, 2459284396650271521, 0])
        (bucketFromLimbs [10855295124415661126, 461559769969258136, 115689741623164928, 101613639127597056, 15535148433408, 2459246871841936161, 13835904825264448033, 307654498891906530, 547]))
      (.split (1082253693267415313 ||| (4919057724360263816 <<< 64))
        (bucketFromLimbs [10855295124415661126, 1144436978649591448, 15535148433408, 2459246871841936161, 13547672250089480737, 19421923716938722, 38562368162103331, 17330695808231669829, 4034715899])
        (bucketFromLimbs [10855295124415661126, 2741590591467168, 47569996917309440, 54324949678030905, 31806672372564161, 16978279465297, 4546694913, 2310417175693623312, 6846753482398105600, 1214283341587550210, 5509354]))))
  (.split (1081127793360572689 ||| (4919057724364458120 <<< 64))
    (.split (17293856653964153105 ||| (4919057724360263816 <<< 64))
      (.split (5711956455256428817 ||| (4919057724360263816 <<< 64))
        (bucketFromLimbs [10855576599392371782, 6936878405837467357, 16204444052836450304, 15535148433408, 2459246871841936161, 792927108316799521, 12890064108013092864, 0])
        (bucketFromLimbs [10855576599392371782, 4938626570052710110, 307661534119919616, 466418265744801792, 19422361808076800, 12773811121153179648, 3564423702894362625, 1081145387432624503, 1148980855454113809, 4042198752]))
      (.split (1081127793360572689 ||| (4919057724360264328 <<< 64))
        (bucketFromLimbs [10855576599392371782, 18375123406682050459, 3394638852751622144, 1153768141445140495, 2408881533801725952, 13792277636841438, 628553212502802625, 18074918103385440256, 72339073175974191, 72343471456846849, 0])
        (bucketFromLimbs [13161419608606065734, 2306191962643656346, 1537144232356282368, 2152439147085371801, 1537810401791407993, 2459265636304748544, 1125900121612833, 15992948606325078990, 5910995985806136, 1407465080553513, 22799649207812096, 38657392721, 135391529692889137, 3211505])))
    (.split (1081137173569147153 ||| (4919057724944425506 <<< 64))
      (.split (1081127793933095185 ||| (4919057724373895304 <<< 64))
        (bucketFromLimbs [11035439659266294854, 36521233578914712, 18302215495036698624, 123496676054392, 4768253953162967434, 3450056317304082447, 13835867304430149617, 1018111487731884257, 21032775778304])
        (bucketFromLimbs [11148029993547940934, 4976765313830614712, 13682709737058205696, 153971506695831552, 307661534119919616, 466418265744801792, 11731228099474685952, 67554204863967557, 13829499075907797403, 13302017790821203968, 215453285872726]))
      (.split (4259713936986385 ||| (4919057726078193408 <<< 64))
        (bucketFromLimbs [4954773477263623238, 4968470505032010447, 16141712654436794368, 2580441537614643200, 29745024803244, 3074035126352806981, 153685337928185717, 2459809825232708131, 12413147625244732450, 364515596693447032, 28996876903258, 4259372798])
        (bucketFromLimbs [2098439725128107078, 1234473971156777350, 1144477258509778944, 70172260118421, 246302988501538, 4693081807906340880, 262766386348032, 17541754204692, 246288958275040]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d7_6 : LayerTable := .split (17447507970827948305 ||| (4919057726078193408 <<< 64))
  (.split (17293860154647843313 ||| (4919057726078193408 <<< 64))
    (.split (17293822633813602863 ||| (4919057726078193408 <<< 64))
      (.split (10342780427620520209 ||| (4919057726078193408 <<< 64))
        (bucketFromLimbs [2098721200104817734, 17294067208177650040, 8882043242538008576, 16294870221808746273, 1190358629992161282, 2253488664651706228, 279492024028609, 246302988501538, 6936632671710429253, 0])
        (bucketFromLimbs [2098721200104817734, 8037057380426746113, 6864945190603915264, 16139493749741883511, 1225840029134282734, 50946971324579840, 3924042652601352192, 0]))
      (.split (17293822634386202385 ||| (4919057726078193408 <<< 64))
        (bucketFromLimbs [2098721200104817734, 15065292120084048250, 71330831532032, 17100185592060182721, 1017908101120, 1167839682666430672, 7733])
        (bucketFromLimbs [2098721200104817734, 11068384980216965498, 206416700899328, 67553995269952859, 1013591393155709279, 1378382961473555203, 144959617015489598, 906238099985])))
    (.split (17293897675482149683 ||| (4919057726078193408 <<< 64))
      (.split (17293860154647900719 ||| (4919057726078193408 <<< 64))
        (bucketFromLimbs [2098721200104817734, 2238552473620572538, 3659175035076608, 4919338168544067584, 80783319783505920, 0])
        (bucketFromLimbs [2098721200104817734, 2521454543409703290, 13404797468672, 2459246872448022337, 2459284396650275361, 76284078129152, 35129341054963, 76219384926766]))
      (.split (17294088798091546897 ||| (4919057726078193408 <<< 64))
        (bucketFromLimbs [2098721200104817734, 4921947293686098298, 12439603272239742976, 16064586157158039552, 72902315323097088, 15535148433408, 2459246871841936161, 8737])
        (bucketFromLimbs [2098721200104817734, 15046948718269950331, 2554425842198577152, 307661534119919616, 16141712654436794368, 2771731155699302400, 14336072454302072832, 1257350035226546674, 4222124903440210, 16711949]))))
  (.split (17293822633813553971 ||| (4919057726078209860 <<< 64))
    (.split (17447775027583717649 ||| (4919057726078193408 <<< 64))
      (.split (17447507971097598361 ||| (4919057726078193408 <<< 64))
        (bucketFromLimbs [2098721200104817734, 17226180339647376284, 2272071450624, 14435385082067, 37533719204899, 17477])
        (bucketFromLimbs [2098721200104817734, 15065299155347827612, 73464968940290048, 51660153815040, 4918212268637889057, 7458356261650711617, 208561721888210944, 0]))
      (.split (17601193308668760337 ||| (4919057726078193408 <<< 64))
        (bucketFromLimbs [2098721200104817734, 15449472563790080925, 153971506695831552, 153971506695831552, 312728238320713728, 9851920539910144, 1819462293967208448, 17220657895704639027, 0])
        (bucketFromLimbs [2098721200104817734, 15295784881489702335, 4154037079648763904, 17220657895704642901, 15599575313541824512, 3400807928884101120, 17220657895704641281, 14031945979425587200, 2676264082741615177, 5284526294566925708, 0])))
    (.split (1081139518621290769 ||| (4919057726078233258 <<< 64))
      (.split (1080881502755950865 ||| (4919057726078233258 <<< 64))
        (bucketFromLimbs [6729828991925240902, 4634975378341096076, 14984815203845472256, 13047778933006991360, 153685339308974506, 112871469419258403, 18405650909074753089, 15049482426955005952, 1148699380496371878, 535900129])
        (bucketFromLimbs [13316061971977880646, 9901522114627401510, 15535148433408, 2459246871841936161, 13835904825264448033, 307654498891906530, 615027518512038435, 307654498891859013, 547]))
      (.split (17293822633813580185 ||| (4919057726650846976 <<< 64))
        (bucketFromLimbs [13316061971977880646, 10919368616013625126, 11731228099474685952, 13905708618033934661, 211158853435667, 12207511386490216915, 16294870221808747507, 4304906447323455490, 15218906333736201971, 17272906688399671296, 17084408987062, 725733234859008121, 0])
        (bucketFromLimbs [14396963411971032134, 17908904743035158226, 16357432665930203136, 233390221709259, 14766608971131125762, 56307594725539, 34058863026438151, 30067195995, 45317990944669705, 1000730591353, 585758364430041297, 67835473681187856, 428135126350759121, 4503599629533585, 14482108868826816813, 3772671077]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d7_7 : LayerTable := .split (17601193308381581809 ||| (4919094224710274816 <<< 64))
  (.split (17293822573398659569 ||| (4919094224710274816 <<< 64))
    (.split (1081130138412716305 ||| (4919094223005976712 <<< 64))
      (.split (17908563982949618161 ||| (4919094222671376384 <<< 64))
        (bucketFromLimbs [12004001513776301126, 140108285799433177, 585753897609527296, 281406325393441, 15113784312432584088, 2229563294534855150, 17740646374830658363, 86131343664270242, 15706549928613570553, 365073048585399089, 1824294991982303569, 9978577100245829105, 8724227411052252527, 0])
        (bucketFromLimbs [1377971077883839559, 10521348314193234308, 4446465848429379584, 1148699382373106220, 16141464014985179105, 1081145389318520834, 1378403993406934561, 37525701853184, 208781581681186]))
      (.split (4486072152166897 ||| (4919094224710274816 <<< 64))
        (bucketFromLimbs [10135502028282479687, 2758332877565300389, 307661534119919616, 466418265744801792, 11731228099474685952, 5857005489480544581, 293174303908586056, 6265117388507906048, 177754406934465, 18198473914522207761, 2321])
        (bucketFromLimbs [1086193230544323655, 1144373048272003412, 3552795010221998080, 1206983262983954721, 13700758284816940799, 6730382403312869361, 2315694633920978279, 35336313331815, 4631319781755928645, 4713352813679804416, 28793])))
    (.split (17293822634100724209 ||| (4919094224710274816 <<< 64))
      (.split (17293822633828228881 ||| (4919094224710274816 <<< 64))
        (bucketFromLimbs [1086474705521034311, 671157779595623, 1026498166784, 144959613241986577, 16000163636270081029, 966381469696, 3347])
        (bucketFromLimbs [1086474705521034311, 2297525659436220775, 54324670828314624, 4874302172269051904, 6339097950507040768, 53043118604288]))
      (.split (17293860154647843313 ||| (4919094224710274816 <<< 64))
        (bucketFromLimbs [1086474705521034311, 4918113071920742759, 18722048114688, 7458242458761769787, 72903131364616065, 3386775085460226048, 17293807996310192128, 2531642569968844800, 0])
        (bucketFromLimbs [1086474705521034311, 6143748863620186471, 11214042523353939968, 86415450685243392, 153971506695831552, 307661534119919616, 466418265744801792, 1838602738412421120, 461339836175881267, 35849831]))))
  (.split (17293822637554733329 ||| (4919095118063472384 <<< 64))
    (.split (17293822573398659345 ||| (4919095118063472384 <<< 64))
      (.split (1081127793360572689 ||| (4919095115907106952 <<< 64))
        (bucketFromLimbs [1086474705521034311, 1840437476240558575, 1398670501076336640, 17443074971856275065, 54175980410010, 1347041558193519029, 9712331124084062116, 37054944234029, 9838620044098609699, 9535528679380099619, 8152761342694212923, 15140])
        (bucketFromLimbs [17073377402645070919, 7410639724674959122, 7674747645278224384, 185794992568657, 4785285060689937, 6730450865613897728, 175922758092332835, 2257147838256448113, 34442919239159, 4631319781755928645, 4713352813679804416, 28793]))
      (.split (17293822633813554163 ||| (4919095118063472384 <<< 64))
        (bucketFromLimbs [1964681992991097927, 63164023062565287, 15466413228032, 59391220120617475, 1451003505163698176, 12648448])
        (bucketFromLimbs [1964681992991097927, 6140226439741084071, 6303069154627092480, 54005205958656, 2400700076378882257, 4918287314028863825, 113805484949504])))
    (.split (4240889663796211 ||| (4919206810944073728 <<< 64))
      (.split (1081127793360572689 ||| (4919095118063503608 <<< 64))
        (bucketFromLimbs [1964681992991097927, 17352730193422094760, 86415450685243392, 58830061147586560, 95422924819988480, 307661534119919616, 466418265744801792, 3012915720489664512, 2314741471])
        (bucketFromLimbs [13182022764864160839, 12288935748285701971, 135390842487635968, 2437291823342879041, 2437440574344496969, 13391846731172478976, 8662879472133117718, 585753897609527296, 281406325393441, 11307682912640311667, 36781171799472, 8226110329228960291, 206485621807515, 193]))
      (.split (1081127794505617681 ||| (9223373068219615368 <<< 64))
        (bucketFromLimbs [10407779016419263559, 4905952279102182951, 14770118039871356928, 10519480874634182656, 2979020845860573172, 13297018550464974469, 5333520289735245824, 4166356330381827365, 12103454063355513, 35748228294180991, 2303872684377178155, 6840790750853062603, 35158061850459, 14608347275003894717, 6916691639049177786, 0])
        (bucketFromLimbs [13937136575235129348, 4612081895091542362, 13278226374046580736, 8271497702265601025, 11864881987867305361, 11068834581032502272, 140736056679904, 246302988501538, 5319960586845167923, 58828270668456375, 292742913742406673, 11136913995972280304, 11496012691317327062, 2180565]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def layer7 : LayerTable := .split (1081127793360572689 ||| (4629701448301709448 <<< 64)) (.split (17293822633813545457 ||| (18051930224332544 <<< 64)) (.split (1080901499855245585 ||| (75058864228488 <<< 64)) (d7_0) (d7_1)) (.split (17601458157254545681 ||| (67591526125408000 <<< 64)) (d7_2) (d7_3))) (.split (1153185387971023121 ||| (4919057726078193408 <<< 64)) (.split (1081127793360572721 ||| (4919057724360263816 <<< 64)) (d7_4) (d7_5)) (.split (1081127793360572689 ||| (4919058892067997832 <<< 64)) (d7_6) (d7_7)))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d8_0 : LayerTable := .split (1081127793360572689 ||| (4919057724360263816 <<< 64) ||| (32 <<< 128))
  (.split (1081127793612230929 ||| (4919057724360263816 <<< 64))
    (.split (1081127793360572689 ||| (18015429874321544 <<< 64))
      (bucketFromLimbs [11042053635247964401, 281458396672927, 211126705390660, 4323939726907752517, 16542129119347212288, 9511783456737991874, 6764575537322524672, 153685339431479978, 2392255830822150691, 11652863737000863228, 293016348403965937, 18442244940984551457, 8103029517049659392, 7617288119423275707, 48156])
      (.split (1081127793360572689 ||| (4919057723821164680 <<< 64))
        (bucketFromLimbs [15745544214570860785, 793064442594765854, 5085393305823150080, 11830098838255891723, 1600112464379293686, 238079896505222, 6748424387157836630, 6293321320285882929, 0])
        (bucketFromLimbs [2097764174017020998, 8070885179173103991, 4446465848429379584, 1148699382373106220, 16141464014985179105, 1081145389318520834, 3617])))
    (.split (17293822633813553971 ||| (4919057726078193408 <<< 64))
      (bucketFromLimbs [10855295124415661126, 2459492605075582616, 37525701853184, 208781581681186, 2349418742307, 4694542451781, 7116977931897, 3550422885586518085, 14401108700226977792, 211708656437075, 15113784312432584088, 272820719])
      (.split (17293822633813545457 ||| (4919094224710274816 <<< 64))
        (bucketFromLimbs [2098721200104817734, 4147886796958074, 14984815203845472256, 61798788090298368, 2392255830159837027, 3261194922247348630, 7320601196865667764, 16856641073341104746, 61183])
        (bucketFromLimbs [13967596533820293123, 13649932676638480177, 4785087488983043, 31807277966098489, 12886016057, 63332355093364741, 9289159577501977, 18295912140898309, 126384674049163489, 38658965729, 252484982558228497, 36312200494777441, 17]))))
  (.split (17293822633813545247 ||| (67591526125408000 <<< 64) ||| (17476 <<< 128))
    (.split (1081127793360572689 ||| (67591524421109896 <<< 64) ||| (17476 <<< 128))
      (bucketFromLimbs [14944885109055422529, 13789551721377736741, 2162013423578120257, 15132383381880465665, 4127966980353, 2309801297781726209, 16141200149376051214, 1442567845583873, 3307399696908299, 35188667219973, 6899405841340433476, 5170950776813971131, 225461941676589184, 729882829839731089, 72339069023093617, 1081167380324877825, 2315694633415411201, 15900940719281907372, 1941895864427560483, 9708368222410475196, 6899])
      (.split (5711954110204285201 ||| (67591526125408000 <<< 64) ||| (17476 <<< 128))
        (bucketFromLimbs [3885093800117945415, 2645261586941170715, 3540429790785857127, 12216796122096693282, 13792484313333760, 6730382403312812049, 2315694633920978279, 35336313331815])
        (bucketFromLimbs [6344622146615657543, 7698860827450377533, 3560483053220433801, 4222126537654633, 1013591391151784205, 148902474588098065, 0])))
    (.split (17293822637554733329 ||| (67591526125408000 <<< 64) ||| (17476 <<< 128))
      (.split (17293822633813580185 ||| (67591526125408000 <<< 64) ||| (17476 <<< 128))
        (bucketFromLimbs [6344622146615657543, 13645355569934206270, 14435385086450, 37533719204899, 17477])
        (bucketFromLimbs [6344622146615657543, 13645355569934206270, 3539285177706541330, 37525701853184, 7458242459047380033, 26497]))
      (.split (17294102944568774929 ||| (67591526125408000 <<< 64) ||| (17476 <<< 128))
        (bucketFromLimbs [6344622146615657543, 10241462059343775038, 172545479278653681, 307654498891858227, 615027518512038435, 932533714603213893, 1657])
        (bucketFromLimbs [6344622146615657543, 15068819345259233079, 9712331124084082937, 37054944234029, 9838620044098609699, 7675860904533041699, 13824767402347775497, 2395699218309216296, 17682695432122276849, 64927508664899]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def layer8 : LayerTable := d8_0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def d9_0 : LayerTable := bucketFromLimbs [5414195215984099344, 506649822067689, 0]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def layer9 : LayerTable := d9_0

noncomputable def certTable : Nat → LayerTable
  | 0 => layer0
  | 1 => layer1
  | 2 => layer2
  | 3 => layer3
  | 4 => layer4
  | 5 => layer5
  | 6 => layer6
  | 7 => layer7
  | 8 => layer8
  | 9 => layer9
  | _ => .empty

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd0_0 :
    d0_0.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 0) = true := by
  unfold d0_0
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 16000 in
private theorem certLayer0 :
    layer0.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 0) = true := by
  exact vd0_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd1_0 :
    d1_0.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 1) = true := by
  unfold d1_0
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 16000 in
private theorem certLayer1 :
    layer1.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 1) = true := by
  exact vd1_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd2_0 :
    d2_0.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 2) = true := by
  unfold d2_0
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 16000 in
private theorem certLayer2 :
    layer2.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 2) = true := by
  exact vd2_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd3_0 :
    d3_0.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 3) = true := by
  unfold d3_0
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd3_1 :
    d3_1.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 3) = true := by
  unfold d3_1
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd3_2 :
    d3_2.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 3) = true := by
  unfold d3_2
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd3_3 :
    d3_3.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 3) = true := by
  unfold d3_3
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 16000 in
private theorem certLayer3 :
    layer3.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 3) = true := by
  exact LayerTable.check_split (LayerTable.check_split (vd3_0) (vd3_1)) (LayerTable.check_split (vd3_2) (vd3_3))

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd4_0 :
    d4_0.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 4) = true := by
  unfold d4_0
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd4_1 :
    d4_1.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 4) = true := by
  unfold d4_1
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd4_2 :
    d4_2.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 4) = true := by
  unfold d4_2
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd4_3 :
    d4_3.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 4) = true := by
  unfold d4_3
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd4_4 :
    d4_4.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 4) = true := by
  unfold d4_4
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd4_5 :
    d4_5.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 4) = true := by
  unfold d4_5
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd4_6 :
    d4_6.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 4) = true := by
  unfold d4_6
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd4_7 :
    d4_7.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 4) = true := by
  unfold d4_7
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd4_8 :
    d4_8.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 4) = true := by
  unfold d4_8
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd4_9 :
    d4_9.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 4) = true := by
  unfold d4_9
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd4_10 :
    d4_10.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 4) = true := by
  unfold d4_10
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd4_11 :
    d4_11.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 4) = true := by
  unfold d4_11
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd4_12 :
    d4_12.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 4) = true := by
  unfold d4_12
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd4_13 :
    d4_13.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 4) = true := by
  unfold d4_13
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd4_14 :
    d4_14.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 4) = true := by
  unfold d4_14
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd4_15 :
    d4_15.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 4) = true := by
  unfold d4_15
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 16000 in
private theorem certLayer4 :
    layer4.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 4) = true := by
  exact LayerTable.check_split (LayerTable.check_split (LayerTable.check_split (LayerTable.check_split (vd4_0) (vd4_1)) (LayerTable.check_split (vd4_2) (vd4_3))) (LayerTable.check_split (LayerTable.check_split (vd4_4) (vd4_5)) (LayerTable.check_split (vd4_6) (vd4_7)))) (LayerTable.check_split (LayerTable.check_split (LayerTable.check_split (vd4_8) (vd4_9)) (LayerTable.check_split (vd4_10) (vd4_11))) (LayerTable.check_split (LayerTable.check_split (vd4_12) (vd4_13)) (LayerTable.check_split (vd4_14) (vd4_15))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd5_0 :
    d5_0.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 5) = true := by
  unfold d5_0
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd5_1 :
    d5_1.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 5) = true := by
  unfold d5_1
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd5_2 :
    d5_2.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 5) = true := by
  unfold d5_2
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd5_3 :
    d5_3.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 5) = true := by
  unfold d5_3
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd5_4 :
    d5_4.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 5) = true := by
  unfold d5_4
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd5_5 :
    d5_5.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 5) = true := by
  unfold d5_5
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd5_6 :
    d5_6.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 5) = true := by
  unfold d5_6
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd5_7 :
    d5_7.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 5) = true := by
  unfold d5_7
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd5_8 :
    d5_8.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 5) = true := by
  unfold d5_8
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd5_9 :
    d5_9.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 5) = true := by
  unfold d5_9
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd5_10 :
    d5_10.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 5) = true := by
  unfold d5_10
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd5_11 :
    d5_11.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 5) = true := by
  unfold d5_11
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd5_12 :
    d5_12.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 5) = true := by
  unfold d5_12
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd5_13 :
    d5_13.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 5) = true := by
  unfold d5_13
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd5_14 :
    d5_14.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 5) = true := by
  unfold d5_14
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd5_15 :
    d5_15.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 5) = true := by
  unfold d5_15
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd5_16 :
    d5_16.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 5) = true := by
  unfold d5_16
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd5_17 :
    d5_17.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 5) = true := by
  unfold d5_17
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd5_18 :
    d5_18.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 5) = true := by
  unfold d5_18
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd5_19 :
    d5_19.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 5) = true := by
  unfold d5_19
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd5_20 :
    d5_20.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 5) = true := by
  unfold d5_20
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd5_21 :
    d5_21.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 5) = true := by
  unfold d5_21
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd5_22 :
    d5_22.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 5) = true := by
  unfold d5_22
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd5_23 :
    d5_23.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 5) = true := by
  unfold d5_23
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd5_24 :
    d5_24.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 5) = true := by
  unfold d5_24
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd5_25 :
    d5_25.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 5) = true := by
  unfold d5_25
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd5_26 :
    d5_26.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 5) = true := by
  unfold d5_26
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd5_27 :
    d5_27.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 5) = true := by
  unfold d5_27
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd5_28 :
    d5_28.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 5) = true := by
  unfold d5_28
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd5_29 :
    d5_29.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 5) = true := by
  unfold d5_29
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd5_30 :
    d5_30.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 5) = true := by
  unfold d5_30
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd5_31 :
    d5_31.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 5) = true := by
  unfold d5_31
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 16000 in
private theorem certLayer5 :
    layer5.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 5) = true := by
  exact LayerTable.check_split (LayerTable.check_split (LayerTable.check_split (LayerTable.check_split (LayerTable.check_split (vd5_0) (vd5_1)) (LayerTable.check_split (vd5_2) (vd5_3))) (LayerTable.check_split (LayerTable.check_split (vd5_4) (vd5_5)) (LayerTable.check_split (vd5_6) (vd5_7)))) (LayerTable.check_split (LayerTable.check_split (LayerTable.check_split (vd5_8) (vd5_9)) (LayerTable.check_split (vd5_10) (vd5_11))) (LayerTable.check_split (LayerTable.check_split (vd5_12) (vd5_13)) (LayerTable.check_split (vd5_14) (vd5_15))))) (LayerTable.check_split (LayerTable.check_split (LayerTable.check_split (LayerTable.check_split (vd5_16) (vd5_17)) (LayerTable.check_split (vd5_18) (vd5_19))) (LayerTable.check_split (LayerTable.check_split (vd5_20) (vd5_21)) (LayerTable.check_split (vd5_22) (vd5_23)))) (LayerTable.check_split (LayerTable.check_split (LayerTable.check_split (vd5_24) (vd5_25)) (LayerTable.check_split (vd5_26) (vd5_27))) (LayerTable.check_split (LayerTable.check_split (vd5_28) (vd5_29)) (LayerTable.check_split (vd5_30) (vd5_31)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd6_0 :
    d6_0.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 6) = true := by
  unfold d6_0
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd6_1 :
    d6_1.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 6) = true := by
  unfold d6_1
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd6_2 :
    d6_2.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 6) = true := by
  unfold d6_2
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd6_3 :
    d6_3.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 6) = true := by
  unfold d6_3
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd6_4 :
    d6_4.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 6) = true := by
  unfold d6_4
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd6_5 :
    d6_5.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 6) = true := by
  unfold d6_5
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd6_6 :
    d6_6.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 6) = true := by
  unfold d6_6
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd6_7 :
    d6_7.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 6) = true := by
  unfold d6_7
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd6_8 :
    d6_8.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 6) = true := by
  unfold d6_8
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd6_9 :
    d6_9.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 6) = true := by
  unfold d6_9
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd6_10 :
    d6_10.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 6) = true := by
  unfold d6_10
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd6_11 :
    d6_11.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 6) = true := by
  unfold d6_11
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd6_12 :
    d6_12.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 6) = true := by
  unfold d6_12
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd6_13 :
    d6_13.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 6) = true := by
  unfold d6_13
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd6_14 :
    d6_14.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 6) = true := by
  unfold d6_14
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd6_15 :
    d6_15.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 6) = true := by
  unfold d6_15
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd6_16 :
    d6_16.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 6) = true := by
  unfold d6_16
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd6_17 :
    d6_17.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 6) = true := by
  unfold d6_17
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd6_18 :
    d6_18.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 6) = true := by
  unfold d6_18
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd6_19 :
    d6_19.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 6) = true := by
  unfold d6_19
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd6_20 :
    d6_20.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 6) = true := by
  unfold d6_20
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd6_21 :
    d6_21.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 6) = true := by
  unfold d6_21
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd6_22 :
    d6_22.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 6) = true := by
  unfold d6_22
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd6_23 :
    d6_23.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 6) = true := by
  unfold d6_23
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd6_24 :
    d6_24.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 6) = true := by
  unfold d6_24
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd6_25 :
    d6_25.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 6) = true := by
  unfold d6_25
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd6_26 :
    d6_26.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 6) = true := by
  unfold d6_26
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd6_27 :
    d6_27.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 6) = true := by
  unfold d6_27
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd6_28 :
    d6_28.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 6) = true := by
  unfold d6_28
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd6_29 :
    d6_29.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 6) = true := by
  unfold d6_29
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd6_30 :
    d6_30.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 6) = true := by
  unfold d6_30
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd6_31 :
    d6_31.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 6) = true := by
  unfold d6_31
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 16000 in
private theorem certLayer6 :
    layer6.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 6) = true := by
  exact LayerTable.check_split (LayerTable.check_split (LayerTable.check_split (LayerTable.check_split (LayerTable.check_split (vd6_0) (vd6_1)) (LayerTable.check_split (vd6_2) (vd6_3))) (LayerTable.check_split (LayerTable.check_split (vd6_4) (vd6_5)) (LayerTable.check_split (vd6_6) (vd6_7)))) (LayerTable.check_split (LayerTable.check_split (LayerTable.check_split (vd6_8) (vd6_9)) (LayerTable.check_split (vd6_10) (vd6_11))) (LayerTable.check_split (LayerTable.check_split (vd6_12) (vd6_13)) (LayerTable.check_split (vd6_14) (vd6_15))))) (LayerTable.check_split (LayerTable.check_split (LayerTable.check_split (LayerTable.check_split (vd6_16) (vd6_17)) (LayerTable.check_split (vd6_18) (vd6_19))) (LayerTable.check_split (LayerTable.check_split (vd6_20) (vd6_21)) (LayerTable.check_split (vd6_22) (vd6_23)))) (LayerTable.check_split (LayerTable.check_split (LayerTable.check_split (vd6_24) (vd6_25)) (LayerTable.check_split (vd6_26) (vd6_27))) (LayerTable.check_split (LayerTable.check_split (vd6_28) (vd6_29)) (LayerTable.check_split (vd6_30) (vd6_31)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd7_0 :
    d7_0.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 7) = true := by
  unfold d7_0
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd7_1 :
    d7_1.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 7) = true := by
  unfold d7_1
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd7_2 :
    d7_2.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 7) = true := by
  unfold d7_2
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd7_3 :
    d7_3.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 7) = true := by
  unfold d7_3
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd7_4 :
    d7_4.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 7) = true := by
  unfold d7_4
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd7_5 :
    d7_5.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 7) = true := by
  unfold d7_5
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd7_6 :
    d7_6.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 7) = true := by
  unfold d7_6
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd7_7 :
    d7_7.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 7) = true := by
  unfold d7_7
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 16000 in
private theorem certLayer7 :
    layer7.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 7) = true := by
  exact LayerTable.check_split (LayerTable.check_split (LayerTable.check_split (vd7_0) (vd7_1)) (LayerTable.check_split (vd7_2) (vd7_3))) (LayerTable.check_split (LayerTable.check_split (vd7_4) (vd7_5)) (LayerTable.check_split (vd7_6) (vd7_7)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd8_0 :
    d8_0.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 8) = true := by
  unfold d8_0
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 16000 in
private theorem certLayer8 :
    layer8.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 8) = true := by
  exact vd8_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem vd9_0 :
    d9_0.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 9) = true := by
  unfold d9_0
  repeat' apply LayerTable.check_split
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 16000 in
private theorem certLayer9 :
    layer9.check (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable 9) = true := by
  exact vd9_0

private theorem allLayers (k : Nat) : (certTable k).check
    (checkLayerNodeFast encodeLayerStock decodeLayerStock certTable k) = true := by
  cases k with
  | zero => exact certLayer0
  | succ k =>
    cases k with
    | zero => exact certLayer1
    | succ k =>
      cases k with
      | zero => exact certLayer2
      | succ k =>
        cases k with
        | zero => exact certLayer3
        | succ k =>
          cases k with
          | zero => exact certLayer4
          | succ k =>
            cases k with
            | zero => exact certLayer5
            | succ k =>
              cases k with
              | zero => exact certLayer6
              | succ k =>
                cases k with
                | zero => exact certLayer7
                | succ k =>
                  cases k with
                  | zero => exact certLayer8
                  | succ k =>
                    cases k with
                    | zero => exact certLayer9
                    | succ k =>
                        rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem rejectCoreLayers : nrunRoots 9 (coreWords.map BitVec.toNat) = false := by
  apply layerCertificateFast allLayers
  decide +kernel

end PEqualNP.Outside.V_meta_124178__k14_aux

theorem PEqualNP.Outside.V_meta_124178__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4055833707 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4055833707 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  exact PEqualNP.Outside.V_meta_124178__k14_aux.exactModel PEqualNP.Outside.V_meta_124178__k14_aux.rejectCoreLayers
