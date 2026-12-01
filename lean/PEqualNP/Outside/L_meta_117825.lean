import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_117825

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev X := Fin 8 → Bool
abbrev F := X → Bool

def Cst (f : F) : Prop := ∃ b, f = fun _ => b

def Av (s : Set F) (f : F) : Prop := Cst f ∨ ∃ u ∈ s, f = u ∨ f = fun x => !u x

def comb (t : Bool) (a b : F) : F := fun x => if t then a x && b x else a x || b x

def rs (i : Fin 8) (c : Bool) (f : F) : F := fun x => f (Function.update x i c)

def Ind (i : Fin 8) (f : F) : Prop := ∀ x b, f (Function.update x i b) = f x

def Smp (i : Fin 8) (c : Bool) (f : F) : Prop := Ind i f ∨ Cst (rs i c f)

def LI (i : Fin 8) (f : F) : Prop := Ind i f ∨ ∃ e, f = fun x => xor (x i) e

inductive Prog : Set F → F → ℕ → Prop where
  | done {s f} (h : Av s f) : Prog s f 0
  | gate {s f a b k} (t : Bool) (ha : Av s a) (hb : Av s b)
      (tail : Prog (insert (comb t a b) s) f k) : Prog s f (k + 1)

theorem av_mem {s : Set F} {f} (h : f ∈ s) : Av s f := Or.inr ⟨f, h, Or.inl rfl⟩

theorem av_ins {s : Set F} {f} (g) (h : Av s f) : Av (insert g s) f := by
  rcases h with h | ⟨u, hu, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨u, Set.mem_insert_of_mem _ hu, h⟩

theorem av_not {s : Set F} {f} (h : Av s f) : Av s (fun x => !f x) := by
  rcases h with ⟨b, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · exact Or.inl ⟨!b, rfl⟩
  · exact Or.inr ⟨_, hu, Or.inr rfl⟩
  · exact Or.inr ⟨u, hu, Or.inl (by funext x; simp)⟩

theorem av_rs {s t : Set F} {i c} (hs : ∀ u ∈ s, Av t (rs i c u)) {f} (h : Av s f) :
    Av t (rs i c f) := by
  rcases h with ⟨b, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · exact Or.inl ⟨b, rfl⟩
  · exact hs _ hu
  · exact av_not (hs _ hu)

theorem av_cheap {s : Set F} (t) {a b : F} (ha : Av s a) (hb : Av s b) (h : Cst a ∨ Cst b) :
    Av s (comb t a b) := by
  rcases h with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · by_cases h : e = t
    · subst h
      rw [show comb e (fun _ => e) b = b by funext x; cases e <;> simp [comb]]
      exact hb
    · exact Or.inl ⟨e, by funext x; cases t <;> cases e <;> simp_all [comb]⟩
  · by_cases h : e = t
    · subst h
      rw [show comb e a (fun _ => e) = a by funext x; cases e <;> simp [comb]]
      exact ha
    · exact Or.inl ⟨e, by funext x; cases t <;> cases e <;> simp_all [comb]⟩

theorem smp_av {s : Set F} {i c} (hs : ∀ u ∈ s, Smp i c u) {f} (h : Av s f) : Smp i c f := by
  rcases h with ⟨b, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · exact Or.inl fun _ _ => rfl
  · exact hs _ hu
  · rcases hs _ hu with h | ⟨b, h⟩
    · exact Or.inl fun x b => congrArg not (h x b)
    · exact Or.inr ⟨!b, by funext x; exact congrArg not (congrFun h x)⟩

theorem li_av {s : Set F} {i} (hs : ∀ u ∈ s, LI i u) {f} (h : Av s f) : LI i f := by
  rcases h with ⟨b, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · exact Or.inl fun _ _ => rfl
  · exact hs _ hu
  · rcases hs _ hu with h | ⟨e, rfl⟩
    · exact Or.inl fun x b => congrArg not (h x b)
    · exact Or.inr ⟨!e, by funext x; cases e <;> simp⟩

theorem restrict {i : Fin 8} {c : Bool} {s : Set F} {f k} (p : Prog s f k) :
    ∀ t : Set F, (∀ u ∈ s, Av t (rs i c u)) →
    ∃ j ≤ k, Prog t (rs i c f) j ∧ (j = k → (∀ u ∈ s, Smp i c u) → Smp i c f) := by
  induction p with
  | done h => exact fun t hs => ⟨0, le_rfl, .done (av_rs hs h), fun _ h' => smp_av h' h⟩
  | @gate s f a b k tag ha hb tail ih =>
    intro t hs
    have pa := av_rs hs ha
    have pb := av_rs hs hb
    by_cases hc : Cst (rs i c a) ∨ Cst (rs i c b)
    · obtain ⟨j, hj, q, _⟩ := ih t (by
        intro v hv
        rcases Set.mem_insert_iff.mp hv with rfl | hu
        · exact av_cheap tag pa pb hc
        · exact hs _ hu)
      exact ⟨j, by omega, q, fun he => by omega⟩
    · obtain ⟨j, hj, q, act⟩ := ih (insert (comb tag (rs i c a) (rs i c b)) t) (by
        intro v hv
        rcases Set.mem_insert_iff.mp hv with rfl | hu
        · exact av_mem (Set.mem_insert _ _)
        · exact av_ins _ (hs _ hu))
      refine ⟨j + 1, by omega, .gate tag pa pb q, fun he ss => act (by omega) ?_⟩
      intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl | hu
      · have sa := (smp_av ss ha).resolve_right (fun h => hc (.inl h))
        have sb := (smp_av ss hb).resolve_right (fun h => hc (.inr h))
        exact Or.inl fun x e => by simp only [comb, sa x e, sb x e]
      · exact ss _ hu

theorem strict {i : Fin 8} {c : Bool} {s : Set F} {f k} (p : Prog s f k) (t : Set F)
    (hs : ∀ u ∈ s, Av t (rs i c u)) (hi : ∀ u ∈ s, Smp i c u) (hf : ¬ Smp i c f) :
    ∃ j, j + 1 ≤ k ∧ Prog t (rs i c f) j := by
  obtain ⟨j, hj, q, h⟩ := restrict p t hs
  exact ⟨j, lt_of_le_of_ne hj (fun he => hf (h he hi)), q⟩

theorem li_smp {i c f} (h : LI i f) : Smp i c f := by
  rcases h with h | ⟨e, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨xor c e, by funext x; simp [rs]⟩

theorem kill {i : Fin 8} {t : Bool} {a b : F} (h : (∃ e, a = fun x => xor (x i) e) ∨
    ∃ e, b = fun x => xor (x i) e) : ∃ c, Cst (rs i c (comb t a b)) := by
  rcases h with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · refine ⟨xor e (!t), !t, ?_⟩
    funext x
    cases t <;> cases e <;> simp [rs, comb]
  · refine ⟨xor e (!t), !t, ?_⟩
    funext x
    cases t <;> cases e <;> simp [rs, comb]

theorem double {i : Fin 8} {s : Set F} {f k} (p : Prog s f k) (hs : ∀ u ∈ s, LI i u)
    (hf : ∀ c, ¬ Smp i c f) :
    ∃ c, ∀ t : Set F, (∀ u ∈ s, Av t (rs i c u)) → ∃ j, j + 2 ≤ k ∧ Prog t (rs i c f) j := by
  induction p with
  | done h => exact absurd (li_smp (li_av hs h)) (hf true)
  | @gate s f a b k tag ha hb tail ih =>
    by_cases hl : (∃ e, a = fun x => xor (x i) e) ∨ ∃ e, b = fun x => xor (x i) e
    · obtain ⟨c, hc⟩ := kill (t := tag) hl
      refine ⟨c, fun t ht => ?_⟩
      obtain ⟨j, hj, q⟩ := strict tail t (by
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · exact Or.inl hc
        · exact ht _ hu) (by
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · exact Or.inr hc
        · exact li_smp (hs _ hu)) (hf c)
      exact ⟨j, by omega, q⟩
    · have ia := (li_av hs ha).resolve_right (fun h => hl (.inl h))
      have ib := (li_av hs hb).resolve_right (fun h => hl (.inr h))
      obtain ⟨c, hc⟩ := ih (by
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · exact Or.inl fun x e => by simp only [comb, ia x e, ib x e]
        · exact hs _ hu) hf
      refine ⟨c, fun t ht => ?_⟩
      obtain ⟨j, hj, q⟩ := hc (insert (comb tag (rs i c a) (rs i c b)) t) (by
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · exact av_mem (Set.mem_insert _ _)
        · exact av_ins _ (ht _ hu))
      exact ⟨j + 1, by omega, .gate tag (av_rs ht ha) (av_rs ht hb) q⟩

def stock : Set F := Set.range fun (i : Fin 8) (x : X) => x i

theorem stock_li (i) : ∀ u ∈ stock, LI i u := by
  rintro _ ⟨j, rfl⟩
  by_cases h : j = i
  · subst h
    exact Or.inr ⟨false, by simp⟩
  · exact Or.inl fun x b => by simp [Function.update_of_ne h]

theorem stock_rs (i c) : ∀ u ∈ stock, Av stock (rs i c u) := by
  rintro _ ⟨j, rfl⟩
  by_cases h : j = i
  · subst h
    exact Or.inl ⟨c, by funext x; simp [rs]⟩
  · exact Or.inr ⟨_, ⟨j, rfl⟩, Or.inl (by funext x; simp [rs, Function.update_of_ne h])⟩

def pt (n : ℕ) : X := fun i => n.testBit i

theorem good_at {i c f} (a b d : ℕ)
    (h : (f (Function.update (pt a) i true) != f (pt a)) &&
        (rs i c f (pt b) != rs i c f (pt d)) = true) : ¬ Smp i c f := by
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨ha, hb⟩ := h
  rintro (hi | ⟨v, e⟩)
  · exact ha (hi _ _)
  · rw [e] at hb
    simp at hb

def Low (n : ℕ) (f : F) : Prop := ∀ k, Prog stock f k → n ≤ k

theorem zero (f : F) : Low 0 f := fun _ _ => Nat.zero_le _

theorem one {n f} (i c) (h : ¬ Smp i c f) (t : Low n (rs i c f)) : Low (n + 1) f := by
  intro k p
  obtain ⟨j, hj, q⟩ := strict p stock (stock_rs i c) (fun u hu => li_smp (stock_li i u hu))
    h
  have := t j q
  omega

theorem two {n f} (i) (h0 : ¬ Smp i false f) (h1 : ¬ Smp i true f)
    (t0 : Low n (rs i false f)) (t1 : Low n (rs i true f)) : Low (n + 2) f := by
  intro k p
  obtain ⟨c, hc⟩ := double p (stock_li i) (by
    intro c
    cases c
    · exact h0
    · exact h1)
  obtain ⟨j, hj, q⟩ := hc stock (stock_rs i c)
  cases c
  · have := t0 j q
    omega
  · have := t1 j q
    omega

def rd (w : List F) (i : ℕ) : F := fun x => (w.map fun f => f x).getD i false

def gv (w : List F) (g : Gate) : F := fun x => g.op.eval (g.inputs.map fun i => rd w i x)

theorem rd_av {s : Set F} {w : List F} (hw : ∀ u ∈ w, Av s u) (i : ℕ) : Av s (rd w i) := by
  by_cases h : i < w.length
  · have e : rd w i = w[i] := by funext x; simp [rd, h]
    rw [e]
    exact hw _ (List.getElem_mem h)
  · exact Or.inl ⟨false, by funext x; simp [rd, Nat.le_of_not_lt h]⟩

theorem gv_av {s : Set F} {w : List F} (hw : ∀ u ∈ w, Av s u) (g : Gate)
    (hop : g.op = .and ∨ g.op = .or ∨ g.op = .not) (hl : g.inputs.length ≤ 2) :
    Av s (gv w g) ∨ (g.op ≠ .not ∧ ∃ t a b, Av s a ∧ Av s b ∧ gv w g = comb t a b) := by
  obtain ⟨op, args⟩ := g
  simp only at hop hl
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨k, r⟩⟩⟩
  · left
    exact Or.inl ⟨op.eval [], by funext x; simp [gv]⟩
  · left
    rcases hop with rfl | rfl | rfl
    · rw [show gv w ⟨.and, [i]⟩ = rd w i by funext x; simp [gv, GateOp.eval]]
      exact rd_av hw i
    · rw [show gv w ⟨.or, [i]⟩ = rd w i by funext x; simp [gv, GateOp.eval]]
      exact rd_av hw i
    · rw [show gv w ⟨.not, [i]⟩ = fun x => !rd w i x by funext x; simp [gv, GateOp.eval]]
      exact av_not (rd_av hw i)
  · rcases hop with rfl | rfl | rfl
    · exact Or.inr ⟨by simp, true, _, _, rd_av hw i, rd_av hw j,
        by funext x; simp [gv, GateOp.eval, comb]⟩
    · exact Or.inr ⟨by simp, false, _, _, rd_av hw i, rd_av hw j,
        by funext x; simp [gv, GateOp.eval, comb]⟩
    · left
      rw [show gv w ⟨.not, [i, j]⟩ = fun x => !rd w i x by funext x; simp [gv, GateOp.eval]]
      exact av_not (rd_av hw i)
  · simp at hl

def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false

theorem toProg (gs : List Gate)
    (hg : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) (o : ℕ) :
    ∀ (w : List F) (s : Set F), (∀ u ∈ w, Av s u) →
    ∃ k ≤ (gs.filter fun g => !isNot g).length,
      Prog s (rd (gs.foldl (fun w g => w ++ [gv w g]) w) o) k := by
  induction gs with
  | nil => exact fun w s hw => ⟨0, le_rfl, .done (rd_av hw o)⟩
  | cons g gs ih =>
    intro w s hw
    have hg' := hg g (by simp)
    have ih := ih fun v hv => hg v (by simp [hv])
    have hlen : (gs.filter fun g => !isNot g).length ≤
        ((g :: gs).filter fun g => !isNot g).length := by
      rw [List.filter_cons]
      split <;> simp
    rcases gv_av hw g hg'.1 hg'.2 with h | ⟨hn, t, a, b, ha, hb, e⟩
    · obtain ⟨k, hk, p⟩ := ih (w ++ [gv w g]) s (by
        intro u hu
        rcases List.mem_append.mp hu with h' | h'
        · exact hw _ h'
        · rw [List.mem_singleton.mp h']
          exact h)
      exact ⟨k, hk.trans hlen, p⟩
    · obtain ⟨k, hk, p⟩ := ih (w ++ [gv w g]) (insert (comb t a b) s) (by
        intro u hu
        rcases List.mem_append.mp hu with h' | h'
        · exact av_ins _ (hw _ h')
        · rw [List.mem_singleton.mp h', e]
          exact av_mem (Set.mem_insert _ _))
      refine ⟨k + 1, ?_, .gate t ha hb p⟩
      have : isNot g = false := by
        rcases hg'.1 with h | h | h
        · simp [isNot, h]
        · simp [isNot, h]
        · exact absurd h hn
      simp [this]
      simpa using hk

theorem fold_eval (gs : List Gate) (x : X) : ∀ w : List F,
    (gs.foldl (fun w g => w ++ [gv w g]) w).map (fun f => f x) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (w.map fun f => f x) := by
  induction gs with
  | nil => exact fun _ => rfl
  | cons g gs ih =>
    intro w
    simp only [List.foldl_cons, ih, List.map_append, List.map_cons, List.map_nil]
    rfl

theorem all_not_not {n : ℕ} {f : F} (hl : Low n f) (gs : List Gate) (o : ℕ)
    (hg : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (hn : gs.length ≤ n)
    (he : ∀ x : X, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = f x) :
    ∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  obtain ⟨k, hk, p⟩ := toProg gs hg o
    (List.ofFn fun (i : Fin 8) (x : X) => x i) stock (by
      intro u hu
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
      exact av_mem ⟨i, rfl⟩)
  have e : rd (gs.foldl (fun w g => w ++ [gv w g])
      (List.ofFn fun (i : Fin 8) (x : X) => x i)) o = f := by
    funext x
    rw [← he x, rd, fold_eval, List.map_ofFn]
    rfl
  rw [e] at p
  have h := hl k p
  have hle := List.length_filter_le (fun g => !isNot g) gs
  have hall : ∀ g ∈ gs, (!isNot g) = true := by
    rw [← List.length_filter_eq_length_iff]
    omega
  intro g hm
  have h2 := hall g hm
  refine ⟨?_, (hg g hm).2⟩
  rcases (hg g hm).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp [isNot, h] at h2

def target : F := fun x => (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 2 && x 5) || (x 1 && x 6) || (x 3 && x 6) || (x 4 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 6 && x 7)

namespace Core

section Live
variable {α : Type} [DecidableEq α]
def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)
end Live

abbrev W := BitVec 88
def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 5000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 88 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 88)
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
  · exact add _ (by simp [basicOps,ops] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps,ops] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

def columnBit (w : W) (i : Fin 88) : Bool := w[i.val]

def point (columns : List W) (i : Fin 88) : X :=
  fun j => columnBit (columns.getD j.val 0) i

def Rep (queries : Fin 88 → X) (f : F) (w : W) : Prop :=
  ∀ i, f (queries i) = columnBit w i

theorem rep_not {queries f w} (h : Rep queries f w) :
    Rep queries (fun x => !f x) (~~~w) := by
  intro i
  simpa only [columnBit, BitVec.getElem_not] using congrArg not (h i)

theorem rep_comb {queries a b wa wb} (ha : Rep queries a wa) (hb : Rep queries b wb) (t : Bool) :
    Rep queries (comb t a b) (if t then wa &&& wb else wa ||| wb) := by
  intro i
  cases t <;> simp [comb, columnBit, ha i, hb i]

theorem rep_av {queries : Fin 88 → X} {s : Set F} {f : F} {roots : Finset W}
    (inv : ∀ u ∈ s, ∃ w, Rep queries u w ∧ holds roots w) (h : Av s f) :
    ∃ w, Rep queries f w ∧ holds roots w := by
  rcases h with ⟨b, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · cases b
    · exact ⟨0, fun i => by simp [columnBit], .inl rfl⟩
    · refine ⟨~~~0, ?_, .inr (.inl rfl)⟩
      intro i
      exact (BitVec.getElem_allOnes i.val i.isLt).symm
  · exact inv _ hu
  · obtain ⟨w, hw, hav⟩ := inv _ hu
    exact ⟨~~~w, rep_not hw, holds_not hav⟩

theorem project_prog {queries : Fin 88 → X} {g : W}
    (nonzero : g ≠ 0) (nonone : g ≠ ~~~0)
    {s : Set F} {f : F} {k : ℕ} (p : Prog s f k) (target : Rep queries f g) :
    ∀ roots : Finset W, (∀ u ∈ s, ∃ w, Rep queries u w ∧ holds roots w) →
      build basicOps g k roots ∨ build basicOps (~~~g) k roots := by
  induction p with
  | done av =>
    intro roots inv
    obtain ⟨w, hw, hp⟩ := rep_av inv av
    have e : w = g := BitVec.eq_of_getElem_eq (fun i hi => (hw ⟨i, hi⟩).symm.trans (target ⟨i, hi⟩))
    subst w
    rcases hp with h | h | ⟨v, hv, h | h⟩
    · exact (nonzero h).elim
    · exact (nonone h).elim
    · exact .inl (h.symm ▸ hv)
    · right
      change ~~~g ∈ roots
      rw [h, BitVec.not_not]
      exact hv
  | @gate s f a b k t ha hb tail ih =>
    intro roots inv
    obtain ⟨wa, hwa, ava⟩ := rep_av inv ha
    obtain ⟨wb, hwb, avb⟩ := rep_av inv hb
    let z := if t then wa &&& wb else wa ||| wb
    have hz : Rep queries (comb t a b) z := rep_comb hwa hwb t
    have hreach : reachable roots z := by
      cases t
      · exact or_reach ava avb
      · exact and_reach ava avb
    rcases hreach with old | ⟨u, hu, v, hv, ne, w, hw, new⟩
    · have h : ∀ y ∈ insert (comb t a b) s, ∃ w, Rep queries y w ∧ holds roots w := by
        intro y hy
        rcases Set.mem_insert_iff.mp hy with rfl | hy
        · exact ⟨z, hz, old⟩
        · exact inv _ hy
      rcases ih target roots h with l | r
      · exact .inl (.inl l)
      · exact .inr (.inl r)
    · have h : ∀ y ∈ insert (comb t a b) s, ∃ v, Rep queries y v ∧ holds (insert w roots) v := by
        intro y hy
        rcases Set.mem_insert_iff.mp hy with rfl | hy
        · exact ⟨z, hz, new⟩
        · obtain ⟨v, hv, hav⟩ := inv _ hy
          exact ⟨v, hv, holds_insert hav⟩
      rcases ih target (insert w roots) h with l | r
      · exact .inl (.inr ⟨u, hu, v, hv, ne, w, hw, l⟩)
      · exact .inr (.inr ⟨u, hu, v, hv, ne, w, hw, r⟩)

theorem proj_extend {g : W} {k a : ℕ} {roots : Finset W}
    (h : build basicOps g k roots) (le : k ≤ a) : build basicOps g a roots := by
  induction le with
  | refl => exact h
  | step _ ih => exact .inl ih

end Core

namespace Core

def triA : W := 0xaaaaaaaaaaaaaaaaaaaaaa
def triB : W := 0xcccccccccccccccccccccc
def triC : W := 0xf0f0f0f0f0f0f0f0f0f0f0
def triGoal : W := 0xe8e8e8e8e8e8e8e8e8e8e8
def triRoots : List W := [triA, triB, triC]

def triSearch (goal : W) : ℕ → List W → Bool
  | 0, ws => ws.contains goal
  | k + 1, ws => triSearch goal k ws || ws.any (fun a => ws.any fun b =>
      (a != b) && (ops a b).any (fun z => triSearch goal k (z :: ws)))

theorem triSearch_complete {g : W} (k : ℕ) (ws : List W)
    (p : build basicOps g k ws.toFinset) : triSearch g k ws = true := by
  induction k generalizing ws with
  | zero =>
    exact List.contains_iff_mem.mpr (List.mem_toFinset.mp p)
  | succ k ih =>
    rcases p with p | ⟨a, ha, b, hb, ne, z, hz, rest⟩
    · exact Bool.or_eq_true_iff.mpr (.inl (ih ws p))
    · apply Bool.or_eq_true_iff.mpr
      right
      apply List.any_eq_true.mpr
      refine ⟨a, List.mem_toFinset.mp ha, List.any_eq_true.mpr ?_⟩
      refine ⟨b, List.mem_toFinset.mp hb, Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr ne, ?_⟩⟩
      exact List.any_eq_true.mpr ⟨z, List.mem_toFinset.mp hz, ih (z :: ws) (by simpa using rest)⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem tri_reject_pos : triSearch triGoal 3 triRoots = false := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem tri_reject_neg : triSearch (~~~triGoal) 3 triRoots = false := by
  decide +kernel

theorem tri_table : ∀ i : Fin 88,
    ((columnBit triA i && columnBit triB i) || (columnBit triA i && columnBit triC i) ||
      (columnBit triB i && columnBit triC i)) = columnBit triGoal i := by
  decide +kernel

end Core

theorem triangle_low {f : F} (a b c : Fin 8) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (he : ∀ x : X, f x = ((x a && x b) || (x a && x c) || (x b && x c))) : Low 4 f := by
  intro k p
  by_contra! deficit
  let col (i : Fin 8) : Core.W :=
    if i = a then Core.triA else if i = b then Core.triB else if i = c then Core.triC else 0
  let points (r : Fin 88) : X := fun i => Core.columnBit (col i) r
  have rep : Core.Rep points f Core.triGoal := by
    intro r
    simpa [points, col, hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc, he] using Core.tri_table r
  have avail : ∀ u ∈ stock, ∃ w, Core.Rep points u w ∧ Core.holds Core.triRoots.toFinset w := by
    rintro u ⟨i, rfl⟩
    refine ⟨col i, fun _ => rfl, ?_⟩
    by_cases ha : i = a
    · simp [col, ha, Core.holds, Core.triRoots]
    by_cases hb : i = b
    · simp [col, hb, Ne.symm hab, Core.holds, Core.triRoots]
    by_cases hc : i = c
    · simp [col, hc, Ne.symm hac, Ne.symm hbc, Core.holds, Core.triRoots]
    · simp [col, ha, hb, hc, Core.holds]
  have p' := Core.project_prog (g := Core.triGoal) (by decide) (by decide) p rep
    Core.triRoots.toFinset avail
  have bound : k ≤ 3 := by omega
  rcases p' with pos | neg
  · have bad := Core.triSearch_complete 3 Core.triRoots (Core.proj_extend pos bound)
    simp only [Core.tri_reject_pos, Bool.false_eq_true] at bad
  · have bad := Core.triSearch_complete 3 Core.triRoots (Core.proj_extend neg bound)
    simp only [Core.tri_reject_neg, Bool.false_eq_true] at bad

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem lower : Low 10 target :=
  one 0 false (good_at 16 34 0 (by decide +kernel))
    (one 1 false (good_at 32 36 0 (by decide +kernel))
      (one 3 false (good_at 64 36 0 (by decide +kernel))
        (two 5 (good_at 4 80 0 (by decide +kernel)) (good_at 4 4 0 (by decide +kernel))
          (one 2 false (good_at 128 80 0 (by decide +kernel))
            (triangle_low 4 6 7 (by decide) (by decide) (by decide) (by decide +kernel)))
          (one 2 false (good_at 0 80 0 (by decide +kernel))
            (triangle_low 4 6 7 (by decide) (by decide) (by decide) (by decide +kernel))))))

def IndAt (i j : Fin 8) (b : Bool) (f : F) : Prop :=
  ∀ x c, x j = b → f (Function.update x i c) = f x

def SmpAt (i j : Fin 8) (b c : Bool) (f : F) : Prop :=
  IndAt i j b f ∨ Cst (rs i c f)

theorem smpAt_av {s : Set F} {i j b c} (hs : ∀ u ∈ s, SmpAt i j b c u) {f} (h : Av s f) : SmpAt i j b c f := by
  rcases h with ⟨b, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · exact Or.inl fun _ _ _ => rfl
  · exact hs _ hu
  · rcases hs _ hu with h | ⟨b, h⟩
    · exact Or.inl fun x e hx => congrArg not (h x e hx)
    · exact Or.inr ⟨!b, by funext x; exact congrArg not (congrFun h x)⟩

theorem restrictAt {i partner : Fin 8} {slice c : Bool} {s : Set F} {f k} (p : Prog s f k) :
    ∀ t : Set F, (∀ u ∈ s, Av t (rs i c u)) →
    ∃ j ≤ k, Prog t (rs i c f) j ∧ (j = k → (∀ u ∈ s, SmpAt i partner slice c u) → SmpAt i partner slice c f) := by
  induction p with
  | done h => exact fun t hs => ⟨0, le_rfl, .done (av_rs hs h), fun _ h' => smpAt_av h' h⟩
  | @gate s f a b k tag ha hb tail ih =>
    intro t hs
    have pa := av_rs hs ha
    have pb := av_rs hs hb
    by_cases hc : Cst (rs i c a) ∨ Cst (rs i c b)
    · obtain ⟨j, hj, q, _⟩ := ih t (by
        intro v hv
        rcases Set.mem_insert_iff.mp hv with rfl | hu
        · exact av_cheap tag pa pb hc
        · exact hs _ hu)
      exact ⟨j, by omega, q, fun he => by omega⟩
    · obtain ⟨j, hj, q, act⟩ := ih (insert (comb tag (rs i c a) (rs i c b)) t) (by
        intro v hv
        rcases Set.mem_insert_iff.mp hv with rfl | hu
        · exact av_mem (Set.mem_insert _ _)
        · exact av_ins _ (hs _ hu))
      refine ⟨j + 1, by omega, .gate tag pa pb q, fun he ss => act (by omega) ?_⟩
      intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl | hu
      · have sa := (smpAt_av ss ha).resolve_right (fun h => hc (.inl h))
        have sb := (smpAt_av ss hb).resolve_right (fun h => hc (.inr h))
        exact Or.inl fun x e hx => by simp only [comb, sa x e hx, sb x e hx]
      · exact ss _ hu

def stockOn (I : Finset (Fin 8)) : Set F :=
  {f | ∃ i ∈ I, f = fun x : X => x i}

def LowOn (I : Finset (Fin 8)) (n : ℕ) (f : F) : Prop :=
  ∀ k, Prog (stockOn I) f k → n ≤ k

theorem stockOn_sub {I : Finset (Fin 8)} {f : F} (hf : f ∈ stockOn I) : f ∈ stock := by
  obtain ⟨i, _, rfl⟩ := hf
  exact ⟨i, rfl⟩

def signedLit (i : Fin 8) (e : Bool) : F := fun x => xor (x i) e

theorem signed_av (i : Fin 8) (e : Bool) : Av stock (signedLit i e) := by
  have hi : (fun x : X => x i) ∈ stock := ⟨i, rfl⟩
  cases e
  · exact Or.inr ⟨_, hi, Or.inl (by funext x; simp [signedLit])⟩
  · refine Or.inr ⟨(fun x : X => x i), hi, Or.inr ?_⟩
    funext x
    change xor (x i) true = !(x i)
    cases h : x i <;> rfl

theorem av_literal {I : Finset (Fin 8)} {f : F} (h : Av (stockOn I) f) :
    Cst f ∨ ∃ i ∈ I, ∃ e, f = signedLit i e := by
  rcases h with hc | ⟨u, ⟨i, hi, rfl⟩, rfl | rfl⟩
  · exact Or.inl hc
  · exact Or.inr ⟨i, hi, false, by funext x; simp [signedLit]⟩
  · exact Or.inr ⟨i, hi, true, by funext x; cases x i <;> rfl⟩

theorem av_rebase {s t : Set F} {f : F} (h : Av s f)
    (hst : ∀ u ∈ s, Av t u) : Av t f := by
  rcases h with c | ⟨u, hu, rfl | rfl⟩
  · exact .inl c
  · exact hst _ hu
  · exact av_not (hst _ hu)

theorem prog_rebase {s : Set F} {f k} (p : Prog s f k) :
    ∀ t : Set F, (∀ u ∈ s, Av t u) → Prog t f k := by
  induction p with
  | done h => exact fun _ hs => .done (av_rebase h hs)
  | @gate s f a b k tag ha hb tail ih =>
    intro t hs
    apply Prog.gate tag (av_rebase ha hs) (av_rebase hb hs)
    apply ih
    intro u hu
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · exact av_mem (Set.mem_insert _ _)
    · exact av_ins _ (hs _ hu)

def FirstCut (n : ℕ) (f : F) (i j : Fin 8) (c : Bool) : Prop :=
  (¬ IndAt i j c f ∧ Low n (rs i false f)) ∨ Low (n + 1) (rs i false f)

theorem firstCut_apply {I : Finset (Fin 8)} {f : F} {n k : ℕ} (hn : 0 < n)
    (i j : Fin 8) (hne : i ≠ j) (tag ei ej : Bool)
    (h : FirstCut n f i j (xor ej (!tag)))
    (tail : Prog (insert (comb tag (signedLit i ei) (signedLit j ej)) (stockOn I)) f k) :
    n + 2 ≤ k + 1 := by
  let first := comb tag (signedLit i ei) (signedLit j ej)
  have pinlit : Cst (rs i false (signedLit i ei)) :=
    ⟨xor false ei, by funext x; simp [rs, signedLit]⟩
  have keep : ∀ u ∈ insert first (stockOn I), Av stock (rs i false u) := by
    intro u hu
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · exact av_cheap tag
        (av_rs (stock_rs i false) (signed_av i ei))
        (av_rs (stock_rs i false) (signed_av j ej)) (.inl pinlit)
    · exact stock_rs i false u (stockOn_sub hu)
  rcases h with ⟨depends, cut⟩ | extra
  · have stable : ∀ u ∈ insert first (stockOn I), SmpAt i j (xor ej (!tag)) false u := by
      intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl | hu
      · left
        intro x c hx
        have pin : Function.update x i c j = x j := Function.update_of_ne (Ne.symm hne) c x
        cases tag <;> cases ej <;> simp_all [first, comb, signedLit]
      · obtain ⟨r, _, rfl⟩ := hu
        have h := stock_li i (fun x : X => x r) ⟨r, rfl⟩
        rcases li_smp (c := false) h with hi | hc
        · exact Or.inl (fun x c _ => hi x c)
        · exact Or.inr hc
    have tail' : Prog (insert first (stockOn I)) f k := tail
    obtain ⟨m, hm, q, act⟩ := restrictAt (i := i) (partner := j) (slice := xor ej (!tag))
      (c := false) tail' stock keep
    have hl := cut m q
    have hmne : m ≠ k := by
      intro he
      rcases act he stable with hi | hc
      · exact depends hi
      · have hzero := cut 0 (.done (Or.inl hc))
        omega
    omega
  · have tail' : Prog (insert first (stockOn I)) f k := tail
    obtain ⟨m, hm, q, _⟩ := restrict (i := i) (c := false) tail' stock keep
    have hl := extra m q
    omega

theorem firstGateLowerWithTail (I : Finset (Fin 8)) (f : F) (n : ℕ) (hn : 0 < n)
    (base : Low 1 f)
    (pair : ∀ a b, a ∈ I → b ∈ I → a ≠ b → ∀ tag ea eb : Bool,
      FirstCut n f a b (xor eb (!tag)) ∨ FirstCut n f b a (xor ea (!tag)) ∨
        (∀ k, Prog (insert (comb tag (signedLit a ea) (signedLit b eb)) (stockOn I)) f k → n + 1 ≤ k)) :
    LowOn I (n + 2) f := by
  classical
  intro k
  induction k with
  | zero =>
    intro p
    have q := prog_rebase p stock (fun u hu => av_mem (stockOn_sub hu))
    have h := base 0 q
    omega
  | succ k ih =>
    intro p
    cases p with
    | @gate s f a b k tag ha hb tail =>
      have skipFirst (h : Av (stockOn I) (comb tag a b)) : n + 2 ≤ k + 1 := by
        have q := prog_rebase tail (stockOn I) (by
          intro u hu
          rcases Set.mem_insert_iff.mp hu with rfl | hu
          · exact h
          · exact av_mem hu)
        have h' := ih q
        omega
      rcases av_literal ha with c | ⟨i, hi, ei, rfl⟩
      · exact skipFirst (av_cheap tag ha hb (.inl c))
      · rcases av_literal hb with c | ⟨j, hj, ej, rfl⟩
        · exact skipFirst (av_cheap tag ha hb (.inr c))
        · by_cases same : i = j
          · subst j
            apply skipFirst
            by_cases pol : ei = ej
            · subst ej
              have eq : comb tag (signedLit i ei) (signedLit i ei) = signedLit i ei := by
                funext x; unfold comb; cases tag <;> cases signedLit i ei x <;> rfl
              exact eq.symm ▸ ha
            · left
              refine ⟨!tag, ?_⟩
              funext x
              cases tag <;> cases ei <;> cases ej <;> cases x i <;> simp_all [comb, signedLit]
          · rcases pair i j hi hj same tag ei ej with cut | cut | bound
            · exact firstCut_apply hn i j same tag ei ej cut tail
            · have swap : comb tag (signedLit i ei) (signedLit j ej) =
                  comb tag (signedLit j ej) (signedLit i ei) := by
                funext x; cases tag <;> simp [comb, Bool.and_comm, Bool.or_comm]
              rw [swap] at tail
              exact firstCut_apply hn j i (Ne.symm same) tag ej ei cut tail
            · have h := bound k tail
              omega

theorem lowOn_full {n f} (h : LowOn Finset.univ n f) : Low n f := by
  intro k p
  apply h k
  apply prog_rebase p
  intro u hu
  obtain ⟨i, rfl⟩ := hu
  exact av_mem ⟨i, Finset.mem_univ i, rfl⟩

def seesAt (f : F) (i j : Fin 8) (b : Bool) : Bool :=
  (List.range 9).any fun k =>
    let x := Function.update (pt (2 ^ k)) j b
    f (Function.update x i true) != f (Function.update x i false)

theorem seesAt_sound {f : F} {i j : Fin 8} {b : Bool}
    (h : seesAt f i j b = true) : ¬ IndAt i j b f := by
  unfold seesAt at h
  obtain ⟨k, _, hk⟩ := List.any_eq_true.mp h
  dsimp only at hk
  intro hi
  let x := Function.update (pt (2 ^ k)) j b
  have at_j : x j = b := by simp [x]
  have ht := hi x true at_j
  have hf := hi x false at_j
  have e : f (Function.update x i true) = f (Function.update x i false) := ht.trans hf.symm
  exact (bne_iff_ne.mp hk) e

private def retainedAfter (i : Fin 8) (c : Bool) (s : Set F) : Set F :=
  {u | u ∈ s ∧ ¬ Cst (rs i c u)}

private theorem av_retained {i : Fin 8} {c : Bool} {s : Set F} {u : F}
    (h : Av s u) (n : ¬ Cst (rs i c u)) : Av (retainedAfter i c s) u := by
  rcases h with ⟨v, rfl⟩ | ⟨w, hw, rfl | rfl⟩
  · exact (n ⟨v, rfl⟩).elim
  · exact av_mem ⟨hw, n⟩
  · apply av_not
    apply av_mem
    refine ⟨hw, ?_⟩
    rintro ⟨v, he⟩
    apply n
    refine ⟨!v, ?_⟩
    funext x
    exact congrArg not (congrFun he x)

private theorem restrict_retained {i : Fin 8} {c : Bool} {s : Set F} {f : F} {k : Nat}
    (p : Prog s f k) : ∀ t : Set F, (∀ u ∈ s, Av t (rs i c u)) →
    ∃ j ≤ k, Prog t (rs i c f) j ∧ (j = k → ¬ Cst (rs i c f) → Prog (retainedAfter i c s) f k) := by
  induction p with
  | done h =>
    intro t hmap
    exact ⟨0, le_rfl, .done (av_rs hmap h), fun _ n => .done (av_retained h n)⟩
  | @gate s f a b k tag ha hb tail ih =>
    intro t hmap
    have pa := av_rs hmap ha
    have pb := av_rs hmap hb
    by_cases hc : Cst (rs i c a) ∨ Cst (rs i c b)
    · obtain ⟨j, hj, q, _⟩ := ih t (by
        intro v hv
        rcases Set.mem_insert_iff.mp hv with rfl | hv
        · exact av_cheap tag pa pb hc
        · exact hmap _ hv)
      exact ⟨j, by omega, q, fun h => by omega⟩
    · obtain ⟨j, hj, q, unchanged⟩ := ih (insert (comb tag (rs i c a) (rs i c b)) t) (by
        intro v hv
        rcases Set.mem_insert_iff.mp hv with rfl | hv
        · exact av_mem (Set.mem_insert _ _)
        · exact av_ins _ (hmap _ hv))
      refine ⟨j+1, by omega, .gate tag pa pb q, fun h n => ?_⟩
      have source := unchanged (by omega) n
      refine .gate tag (av_retained ha (fun bad => hc (.inl bad)))
        (av_retained hb (fun bad => hc (.inr bad))) (prog_rebase source _ ?_)
      intro v hv
      rcases Set.mem_insert_iff.mp hv.1 with rfl | hm
      · exact av_mem (Set.mem_insert _ _)
      · exact av_mem (Set.mem_insert_of_mem _ ⟨hm, hv.2⟩)

private theorem forcedHeadConstant {f head : F} (i : Fin 8) (c : Bool)
    (base : Low 10 f) (branch : Low 9 (rs i c f)) (pinned : Cst (rs i c head)) :
    ∀ k, Prog (insert head stock) f k → 10 ≤ k := by
  intro k p
  by_contra! bad
  obtain ⟨j, hj, q, unchanged⟩ := restrict_retained (i := i) (c := c) p stock (by
    intro u hu
    rcases Set.mem_insert_iff.mp hu with rfl | h
    · exact .inl pinned
    · exact stock_rs i c u h)
  have need := branch j q
  have nc : ¬ Cst (rs i c f) := fun h => by
    have zero := branch 0 (.done (.inl h))
    omega
  have source := unchanged (by omega) nc
  have shorter : Prog stock f k := prog_rebase source stock (by
    intro u hu
    rcases Set.mem_insert_iff.mp hu.1 with rfl | h
    · exact (hu.2 pinned).elim
    · exact av_mem h)
  have hn := base k shorter
  omega
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem delete0Low : Low 9 (rs 0 false target) :=
  one 1 false (good_at 32 36 0 (by decide +kernel))
    (one 3 false (good_at 64 36 0 (by decide +kernel))
    (two 5 (good_at 4 80 0 (by decide +kernel)) (good_at 4 4 0 (by decide +kernel))
    (one 2 false (good_at 128 80 0 (by decide +kernel))
    (triangle_low 4 6 7 (by decide) (by decide) (by decide) (by decide +kernel)))
    (one 2 false (good_at 0 80 0 (by decide +kernel))
    (triangle_low 4 6 7 (by decide) (by decide) (by decide) (by decide +kernel)))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem delete1Low : Low 9 (rs 1 false target) :=
  one 0 false (good_at 16 36 0 (by decide +kernel))
    (one 3 false (good_at 64 36 0 (by decide +kernel))
    (two 5 (good_at 4 80 0 (by decide +kernel)) (good_at 4 4 0 (by decide +kernel))
    (one 2 false (good_at 128 80 0 (by decide +kernel))
    (triangle_low 4 6 7 (by decide) (by decide) (by decide) (by decide +kernel)))
    (one 2 false (good_at 0 80 0 (by decide +kernel))
    (triangle_low 4 6 7 (by decide) (by decide) (by decide) (by decide +kernel)))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem delete2Low : Low 9 (rs 2 false target) :=
  one 0 false (good_at 16 34 0 (by decide +kernel))
    (one 3 false (good_at 64 34 0 (by decide +kernel))
    (two 5 (good_at 2 66 0 (by decide +kernel)) (good_at 2 2 0 (by decide +kernel))
    (one 1 false (good_at 64 80 0 (by decide +kernel))
    (triangle_low 4 6 7 (by decide) (by decide) (by decide) (by decide +kernel)))
    (one 1 false (good_at 0 80 0 (by decide +kernel))
    (triangle_low 4 6 7 (by decide) (by decide) (by decide) (by decide +kernel)))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem delete3Low : Low 9 (rs 3 false target) :=
  one 0 false (good_at 16 34 0 (by decide +kernel))
    (one 1 false (good_at 32 36 0 (by decide +kernel))
    (two 5 (good_at 4 80 0 (by decide +kernel)) (good_at 4 4 0 (by decide +kernel))
    (one 2 false (good_at 128 80 0 (by decide +kernel))
    (triangle_low 4 6 7 (by decide) (by decide) (by decide) (by decide +kernel)))
    (one 2 false (good_at 0 80 0 (by decide +kernel))
    (triangle_low 4 6 7 (by decide) (by decide) (by decide) (by decide +kernel)))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem delete5Low : Low 9 (rs 5 false target) :=
  one 1 false (good_at 64 17 0 (by decide +kernel))
    (one 2 false (good_at 128 17 0 (by decide +kernel))
    (two 3 (good_at 64 17 0 (by decide +kernel)) (good_at 64 17 0 (by decide +kernel))
    (one 0 false (good_at 16 80 0 (by decide +kernel))
    (triangle_low 4 6 7 (by decide) (by decide) (by decide) (by decide +kernel)))
    (one 6 false (good_at 0 17 0 (by decide +kernel))
    (triangle_low 0 4 7 (by decide) (by decide) (by decide) (by decide +kernel)))))

namespace FullTarget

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

end Live

abbrev W := BitVec 256

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 128 := ((x >>> 128) ^^^ x).setWidth 128
def cuts (ws : List W) : BitVec 128 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 128) ++ (0 : BitVec 128)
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

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 128) (w : W) : Prop :=
  w.getLsbD (128+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 128) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 128+i.val < 256 := by omega
  have hi' : i.val < 256 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 128) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

set_option maxRecDepth 16000 in
theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 128)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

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

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => (ws == [goal] || ws == [~~~goal])
  | k + 1, extra, ws => (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem optimized_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps g n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (optimized k) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live basicOps g k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hk (by omega) (by omega) (cuts_full hg hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n (n+1-ws.length) ws

theorem search_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps g n inputs.toFinset) : search n inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hg hl', optimized_complete hg n ws _ hnd (by omega : n+1-ws.length+ws.length=n+1) hl']⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 16000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 256 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 256)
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
  · exact add _ (by simp [basicOps,ops] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps,ops] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def cutMask : Nat := (((18446744073709551615) <<< 64) + 18446744073709551615)
private def cutMod : Nat := ((((((1) <<< 64) + 0)) <<< 64) + 0)
private def goalWord : Nat := (((((((((18446744073709551615) <<< 64) + 18446744073709551615)) <<< 64) + 0)) <<< 64) + 0)
private def wordMask : Nat := (((((((((18446744073709551615) <<< 64) + 18446744073709551615)) <<< 64) + 18446744073709551615)) <<< 64) + 18446744073709551615)

private def natSep (w : Nat) : Nat := ((w >>> 128) ^^^ w) % cutMod

private def natCuts (ws : List Nat) : Nat := ws.foldr (fun w v => natSep w ||| v) 0

private def natOps (x y : Nat) : List Nat :=
  [x &&& y, x ||| y, x &&& (wordMask - y), y &&& (wordMask - x)]

private def natDispatch (extra : Nat) (next : Nat → List Nat → Bool) (a b : Nat) (r : List Nat) : Bool :=
  let base := natCuts r
  (natOps a b).any fun w =>
    let v := natSep w ||| base
    ((v == cutMask) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| natSep a == cutMask) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| natSep b == cutMask) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| natSep a ||| natSep b == cutMask) && next (extra - 2) (w :: a :: b :: r))

private def natOptimized : Nat → Nat → List Nat → Bool
  | 0, _, ws => (ws == [goalWord] || ws == [cutMask])
  | k + 1, extra, ws => (ws == [goalWord] || ws == [cutMask]) ||
    (pairs ws).any (fun (a, b, r) => natDispatch extra (natOptimized k) a b r)

def replay (n : Nat) (roots : List Nat) : Bool :=
  roots.sublists.any fun ws =>
    decide (ws.length ≤ n + 1) && (natCuts ws == cutMask) && natOptimized n (n + 1 - ws.length) ws

private theorem natSep_eq (w : W) : natSep w.toNat = (sep w).toNat := by
  have h : cutMod = 2 ^ 128 := rfl
  simp only [natSep, h, sep, BitVec.toNat_setWidth, BitVec.toNat_xor, BitVec.toNat_ushiftRight]

private theorem natCuts_eq (ws : List W) : natCuts (ws.map BitVec.toNat) = (cuts ws).toNat := by
  induction ws with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, natCuts, cuts, List.foldr_cons] at ih ⊢
    rw [natSep_eq, ih, BitVec.toNat_or]

private theorem natOps_eq (a b : W) : natOps a.toNat b.toNat = (ops a b).map BitVec.toNat := by
  have h : wordMask = 2 ^ 256 - 1 := rfl
  simp only [natOps, h, ops, List.map_cons, List.map_nil, BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_not]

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

private theorem natDispatch_eq (extra : ℕ) (a b : W) (r : List W)
    (natNext : Nat → List Nat → Bool) (wordNext : Nat → List W → Bool)
    (next_eq : ∀ e ws, natNext e (ws.map BitVec.toNat) = wordNext e ws) :
    natDispatch extra natNext a.toNat b.toNat (r.map BitVec.toNat) =
      dispatch extra wordNext a b r := by
  simp only [natDispatch, dispatch, natOps_eq, List.any_map]
  congr 1
  funext w
  have hmask : cutMask = (-1 : BitVec 128).toNat := rfl
  have h0 := next_eq extra (w :: r)
  have ha := next_eq (extra - 1) (w :: a :: r)
  have hb := next_eq (extra - 1) (w :: b :: r)
  have hab := next_eq (extra - 2) (w :: a :: b :: r)
  simp only [List.map_cons] at h0 ha hb hab
  simp only [Function.comp_apply, natSep_eq, natCuts_eq, ← BitVec.toNat_or, hmask, beqNat, h0, ha, hb, hab]

set_option maxRecDepth 16000 in
private theorem natOptimized_eq (fuel extra : ℕ) (ws : List W) :
    natOptimized fuel extra (ws.map BitVec.toNat) = optimized fuel extra ws := by
  have h1 : goalWord = goal.toNat := rfl
  have h2 : cutMask = (~~~goal).toNat := rfl
  induction fuel generalizing extra ws with
  | zero => simp only [optimized, natOptimized, h1, h2, beqSingle]
  | succ n ih =>
    simp only [optimized, natOptimized, h1, h2, beqSingle, pairs_map, List.any_map]
    congr 1
    congr 1
    funext p
    obtain ⟨a, b, r⟩ := p
    exact natDispatch_eq extra a b r (natOptimized n) (optimized n) ih

theorem replay_eq (n : ℕ) (ws : List W) : replay n (ws.map BitVec.toNat) = search n ws := by
  have hmask : cutMask = (-1 : BitVec 128).toNat := rfl
  simp only [replay, search, List.sublists_map, List.any_map]
  congr 1
  funext ws
  simp only [Function.comp_apply, List.length_map, natCuts_eq, hmask, beqNat, natOptimized_eq]

private def viable (n : Nat) (ws : List Nat) : Bool :=
  decide (ws.length ≤ n + 1) && (natCuts ws == cutMask)

private def doneGoal (ws : List Nat) : Bool :=
  ws == [goalWord] || ws == [cutMask]

def replayDone (n : Nat) (roots : List Nat) : Bool :=
  roots.sublists.any fun ws => viable n ws && doneGoal ws

def replaySlice (n : Nat) (roots : List Nat) (i : Nat) : Bool :=
  roots.sublists.any fun ws =>
    viable n ws && match n with
    | 0 => false
    | k + 1 =>
      match (pairs ws)[i]? with
      | none => false
      | some (a, b, r) => natDispatch (k + 2 - ws.length) (natOptimized k) a b r

def sliceCount (roots : List Nat) (m : Nat) : Bool :=
  roots.sublists.all fun ws => decide ((pairs ws).length ≤ m)

theorem replay_split {n m : Nat} {roots : List Nat}
    (cover : sliceCount roots m = true) (done : replayDone n roots = false)
    (part : ∀ i : Nat, i < m → replaySlice n roots i = false) :
    replay n roots = false := by
  cases e : replay n roots
  · rfl
  · unfold replay at e
    obtain ⟨ws, hws, hw⟩ := List.any_eq_true.mp e
    have hvi : viable n ws = true := (Bool.and_eq_true_iff.mp hw).1
    have hopt := (Bool.and_eq_true_iff.mp hw).2
    have notDone : doneGoal ws ≠ true := by
      intro yes
      have htrue : replayDone n roots = true := List.any_eq_true.mpr
        ⟨ws, hws, Bool.and_eq_true_iff.mpr ⟨hvi, yes⟩⟩
      rw [done] at htrue
      contradiction
    cases n with
    | zero => exact (notDone hopt).elim
    | succ k =>
      obtain ⟨⟨a, b, r⟩, mem, hit⟩ := List.any_eq_true.mp
        ((Bool.or_eq_true_iff.mp hopt).resolve_left notDone)
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp mem
      have le : (pairs ws).length ≤ m :=
        of_decide_eq_true (List.all_eq_true.mp cover ws hws)
      have htrue : replaySlice (k + 1) roots i = true := List.any_eq_true.mpr
        ⟨ws, hws, Bool.and_eq_true_iff.mpr ⟨hvi, by
          rw [List.getElem?_eq_getElem hi, he]
          exact hit⟩⟩
      rw [part i (hi.trans_le le)] at htrue
      contradiction

def columnBit (w : W) (i : Fin 256) : Bool := w[i.val]

def point (columns : List W) (i : Fin 256) : X :=
  fun j => columnBit (columns.getD j.val 0) i

def Rep (queries : Fin 256 → X) (f : F) (w : W) : Prop :=
  ∀ i, f (queries i) = columnBit w i

theorem rep_not {queries f w} (h : Rep queries f w) :
    Rep queries (fun x => !f x) (~~~w) := by
  intro i
  simpa only [columnBit, BitVec.getElem_not] using congrArg not (h i)

theorem rep_comb {queries a b wa wb} (ha : Rep queries a wa) (hb : Rep queries b wb) (t : Bool) :
    Rep queries (comb t a b) (if t then wa &&& wb else wa ||| wb) := by
  intro i
  cases t <;> simp [comb, columnBit, ha i, hb i]

theorem rep_av {queries : Fin 256 → X} {s : Set F} {f : F} {roots : Finset W}
    (inv : ∀ u ∈ s, ∃ w, Rep queries u w ∧ holds roots w) (h : Av s f) :
    ∃ w, Rep queries f w ∧ holds roots w := by
  rcases h with ⟨b, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · cases b
    · exact ⟨0, fun i => by simp [columnBit], .inl rfl⟩
    · refine ⟨~~~0, ?_, .inr (.inl rfl)⟩
      intro i
      exact (BitVec.getElem_allOnes i.val i.isLt).symm
  · exact inv _ hu
  · obtain ⟨w, hw, hav⟩ := inv _ hu
    exact ⟨~~~w, rep_not hw, holds_not hav⟩

theorem project_prog {queries : Fin 256 → X} {g : W}
    (nonzero : g ≠ 0) (nonone : g ≠ ~~~0)
    {s : Set F} {f : F} {k : ℕ} (p : Prog s f k) (target : Rep queries f g) :
    ∀ roots : Finset W, (∀ u ∈ s, ∃ w, Rep queries u w ∧ holds roots w) →
      build basicOps g k roots ∨ build basicOps (~~~g) k roots := by
  induction p with
  | done av =>
    intro roots inv
    obtain ⟨w, hw, hp⟩ := rep_av inv av
    have e : w = g := BitVec.eq_of_getElem_eq (fun i hi => (hw ⟨i, hi⟩).symm.trans (target ⟨i, hi⟩))
    subst w
    rcases hp with h | h | ⟨v, hv, h | h⟩
    · exact (nonzero h).elim
    · exact (nonone h).elim
    · exact .inl (h.symm ▸ hv)
    · right
      change ~~~g ∈ roots
      rw [h, BitVec.not_not]
      exact hv
  | @gate s f a b k t ha hb tail ih =>
    intro roots inv
    obtain ⟨wa, hwa, ava⟩ := rep_av inv ha
    obtain ⟨wb, hwb, avb⟩ := rep_av inv hb
    let z := if t then wa &&& wb else wa ||| wb
    have hz : Rep queries (comb t a b) z := rep_comb hwa hwb t
    have hreach : reachable roots z := by
      cases t
      · exact or_reach ava avb
      · exact and_reach ava avb
    rcases hreach with old | ⟨u, hu, v, hv, ne, w, hw, new⟩
    · have h : ∀ y ∈ insert (comb t a b) s, ∃ w, Rep queries y w ∧ holds roots w := by
        intro y hy
        rcases Set.mem_insert_iff.mp hy with rfl | hy
        · exact ⟨z, hz, old⟩
        · exact inv _ hy
      rcases ih target roots h with l | r
      · exact .inl (.inl l)
      · exact .inr (.inl r)
    · have h : ∀ y ∈ insert (comb t a b) s, ∃ v, Rep queries y v ∧ holds (insert w roots) v := by
        intro y hy
        rcases Set.mem_insert_iff.mp hy with rfl | hy
        · exact ⟨z, hz, new⟩
        · obtain ⟨v, hv, hav⟩ := inv _ hy
          exact ⟨v, hv, holds_insert hav⟩
      rcases ih target (insert w roots) h with l | r
      · exact .inl (.inr ⟨u, hu, v, hv, ne, w, hw, l⟩)
      · exact .inr (.inr ⟨u, hu, v, hv, ne, w, hw, r⟩)

theorem root_at (columns roots : List W)
    (h : columns.all (fun w => w == 0 || w == ~~~0 || roots.contains w) = true)
    (i : ℕ) : holds roots.toFinset (columns.getD i 0) := by
  rw [List.getD_eq_getElem?_getD]
  cases e : columns[i]? with
  | none => exact .inl rfl
  | some w =>
    have ok := List.all_eq_true.mp h w (List.mem_of_getElem? e)
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at ok
    rcases ok with (h0 | h1) | hw
    · exact .inl h0
    · exact .inr (.inl h1)
    · exact .inr (.inr ⟨w, List.mem_toFinset.mpr hw, .inl rfl⟩)

theorem build_extend {g : W} {k a : ℕ} {roots : Finset W}
    (h : build basicOps g k roots) (le : k ≤ a) : build basicOps g a roots := by
  induction le with
  | refl => exact h
  | step _ ih => exact .inl ih

set_option maxRecDepth 16000 in
theorem lower {n : ℕ} {f : F} (columns roots : List W)
    (distinct : roots.Nodup)
    (valid : columns.all (fun w => w == 0 || w == ~~~0 || roots.contains w) = true)
    (sample : Rep (point columns) f goal)
    (reject : replay n (roots.map BitVec.toNat) = false) : Low (n + 1) f := by
  intro k p
  by_contra! small
  have repr : ∀ u ∈ stock, ∃ w, Rep (point columns) u w ∧ holds roots.toFinset w := by
    rintro u ⟨i, rfl⟩
    exact ⟨columns.getD i.val 0, fun _ => rfl, root_at columns roots valid i.val⟩
  have h := project_prog (queries := point columns) (g := goal)
    (by decide) (by decide) p sample roots.toFinset repr
  have bound : k ≤ n := by omega
  have yes : search n roots = true := by
    rcases h with h | h
    · exact search_complete (.inl rfl) n roots distinct (build_extend h bound)
    · exact search_complete (.inr rfl) n roots distinct (build_extend h bound)
  rw [← replay_eq, reject] at yes
  contradiction

def columns : List W := [BitVec.ofNat 256 ((((((((((720892609880654600) <<< 64) + 12444343260810641407)) <<< 64) + 720575950263419144)) <<< 64) + 12444342977309201717)), BitVec.ofNat 256 ((((((((((656015019738193) <<< 64) + 3513931056112153452)) <<< 64) + 22695784218705)) <<< 64) + 3513182254199550828)), BitVec.ofNat 256 ((((((((((865985011105405086) <<< 64) + 4540686369071578224)) <<< 64) + 864718369406847134)) <<< 64) + 4540686299814182000)), BitVec.ofNat 256 ((((((((((10405319583148957920) <<< 64) + 4610564250262323072)) <<< 64) + 10405319583148941536)) <<< 64) + 3878729310814617472)), BitVec.ofNat 256 ((((((((((33812147217858815) <<< 64) + 13835062444738756607)) <<< 64) + 11291881338208499)) <<< 64) + 4611690407883975370)), BitVec.ofNat 256 ((((((((((16176894677142994688) <<< 64) + 4398046494720)) <<< 64) + 16176894677142992384)) <<< 64) + 1486764539904)), BitVec.ofNat 256 ((((((((((18410715276690849791) <<< 64) + 18446739675663040512)) <<< 64) + 3350678122763738892)) <<< 64) + 9955954644209369088)), BitVec.ofNat 256 ((((((((((18446744073709289472) <<< 64) + 0)) <<< 64) + 15084774040357830656)) <<< 64) + 0))]

private def aigInput (i : Fin 8) (e : Bool) : W :=
  let w := columns.getD i.val 0
  if e then ~~~w else w

private def aigHead (a b : Fin 8) (ea eb : Bool) : F :=
  comb true (signedLit a ea) (signedLit b eb)

private def aigWord (a b : Fin 8) (ea eb : Bool) : W := aigInput a ea &&& aigInput b eb

private def aigRoots (a b : Fin 8) (ea eb : Bool) : List W := aigWord a b ea eb :: columns

private theorem repAigInput (i : Fin 8) (e : Bool) :
    Rep (point columns) (signedLit i e) (aigInput i e) := by
  have raw : Rep (point columns) (fun x => x i) (columns.getD i.val 0) := by intro j; rfl
  cases e
  · have e : signedLit i false = fun x => x i := by funext x; exact Bool.xor_false (x i)
    rw [e]
    exact raw
  · have e : signedLit i true = fun x => !x i := by funext x; exact Bool.xor_true (x i)
    rw [e]
    exact rep_not raw

private theorem repAigHead (a b : Fin 8) (ea eb : Bool) :
    Rep (point columns) (aigHead a b ea eb) (aigWord a b ea eb) :=
  rep_comb (repAigInput a ea) (repAigInput b eb) true

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem targetSample : Rep (point columns) target goal := by
  unfold Rep
  decide +kernel

private theorem aigTail (a b : Fin 8) (ea eb : Bool)
    (distinct : (aigRoots a b ea eb).Nodup)
    (valid : columns.all (fun w => w == 0 || w == ~~~0 || (aigRoots a b ea eb).contains w) = true)
    (no : replay 9 ((aigRoots a b ea eb).map BitVec.toNat) = false) :
    ∀ k, Prog (insert (aigHead a b ea eb) stock) target k → 10 ≤ k := by
  intro k p
  by_contra! small
  let roots := aigRoots a b ea eb
  have repr : ∀ u ∈ insert (aigHead a b ea eb) stock,
      ∃ w, Rep (point columns) u w ∧ holds roots.toFinset w := by
    intro u hu
    rcases Set.mem_insert_iff.mp hu with rfl | h
    · exact ⟨aigWord a b ea eb, repAigHead a b ea eb, .inr (.inr
        ⟨_, by simp [roots, aigRoots], .inl rfl⟩)⟩
    · obtain ⟨j, rfl⟩ := h
      exact ⟨columns.getD j.val 0, fun _ => rfl, root_at columns roots valid j.val⟩
  have h := project_prog (queries := point columns) (g := goal)
    (by decide) (by decide) p targetSample roots.toFinset repr
  have bound : k ≤ 9 := by omega
  have yes : search 9 roots = true := by
    rcases h with h | h
    · exact search_complete (.inl rfl) 9 roots distinct (build_extend h bound)
    · exact search_complete (.inr rfl) 9 roots distinct (build_extend h bound)
  rw [← replay_eq, no] at yes
  contradiction

end FullTarget

namespace FullTarget

def cycleRoots : List W := [BitVec.ofNat 256 (((((((((18376691866712727779) <<< 64) + 18442735220997355123)) <<< 64) + 85612665544122912)) <<< 64) + 10606060996929820209), BitVec.ofNat 256 (((((((((10374076925755719932) <<< 64) + 8105918578316167295)) <<< 64) + 1315703652151790660)) <<< 64) + 2612668958192584774), BitVec.ofNat 256 (((((((((1152890703244689663) <<< 64) + 9259398908671922076)) <<< 64) + 2635742680428056745)) <<< 64) + 654328322633073304), BitVec.ofNat 256 (((((((((1152917108707819264) <<< 64) + 36028522174091232)) <<< 64) + 5197717783573054976)) <<< 64) + 173697553125608800), BitVec.ofNat 256 (((((((((17293822571250188287) <<< 64) + 18410715276724137984)) <<< 64) + 55330802717989074)) <<< 64) + 5476412357587984384)]
def cycleColumns : List W := [BitVec.ofNat 256 (((((((((18376691866712727779) <<< 64) + 18442735220997355123)) <<< 64) + 85612665544122912)) <<< 64) + 10606060996929820209), BitVec.ofNat 256 (((((((((1152917108707819264) <<< 64) + 36028522174091232)) <<< 64) + 5197717783573054976)) <<< 64) + 173697553125608800), 0, 0, BitVec.ofNat 256 (((((((((10374076925755719932) <<< 64) + 8105918578316167295)) <<< 64) + 1315703652151790660)) <<< 64) + 2612668958192584774), BitVec.ofNat 256 (((((((((17293822571250188287) <<< 64) + 18410715276724137984)) <<< 64) + 55330802717989074)) <<< 64) + 5476412357587984384), BitVec.ofNat 256 (((((((((1152890703244689663) <<< 64) + 9259398908671922076)) <<< 64) + 2635742680428056745)) <<< 64) + 654328322633073304), 0]
def cycleRootWords : List Nat := cycleRoots.map BitVec.toNat

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cyclePart0 : replaySlice 6 cycleRootWords 0 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cyclePart1 : replaySlice 6 cycleRootWords 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cyclePart2 : replaySlice 6 cycleRootWords 2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cyclePart3 : replaySlice 6 cycleRootWords 3 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cyclePart4 : replaySlice 6 cycleRootWords 4 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cyclePart5 : replaySlice 6 cycleRootWords 5 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cyclePart6 : replaySlice 6 cycleRootWords 6 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cyclePart7 : replaySlice 6 cycleRootWords 7 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cyclePart8 : replaySlice 6 cycleRootWords 8 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cyclePart9 : replaySlice 6 cycleRootWords 9 = false := by
  decide +kernel

theorem cycleReject : replay 6 (cycleRoots.map BitVec.toNat) = false := by
  apply replay_split (m := 10) (by decide +kernel) (by decide +kernel)
  intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cyclePart0
  · exact cyclePart1
  · exact cyclePart2
  · exact cyclePart3
  · exact cyclePart4
  · exact cyclePart5
  · exact cyclePart6
  · exact cyclePart7
  · exact cyclePart8
  · exact cyclePart9

end FullTarget

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cycleLow : Low 7 (rs 3 false (rs 2 false (rs 7 false target))) := by
  refine FullTarget.lower FullTarget.cycleColumns FullTarget.cycleRoots
    (by decide +kernel) (by decide +kernel) ?_ FullTarget.cycleReject
  unfold FullTarget.Rep
  decide +kernel

theorem deleteSevenLow : Low 9 (rs 7 false target) :=
  one 2 false (good_at 32 17 0 (by decide +kernel))
    (one 3 false (good_at 64 17 0 (by decide +kernel)) cycleLow)

namespace FullTarget

theorem lowerHead0 : ∀ k, Prog (insert (aigHead 3 4 false true) stock) target k → 10 ≤ k := by
  apply forcedHeadConstant 3 false PEqualNP.Outside.L_meta_117825.lower delete3Low
  refine ⟨false, ?_⟩
  funext x
  simp [rs, aigHead, comb, signedLit]

theorem lowerHead2 : ∀ k, Prog (insert (aigHead 3 6 false false) stock) target k → 10 ≤ k := by
  apply forcedHeadConstant 3 false PEqualNP.Outside.L_meta_117825.lower delete3Low
  refine ⟨false, ?_⟩
  funext x
  simp [rs, aigHead, comb, signedLit]

end FullTarget

namespace FullTarget

private def strong (i : Fin 8) : Bool := i == 0 || i == 1 || i == 2 || i == 3 || i == 5 || i == 7

private theorem strongLow (i : Fin 8) (h : strong i = true) : Low 9 (rs i false target) := by
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 5 ∨ i = 7 := by
    simpa only [strong, Bool.or_eq_true, beq_iff_eq, or_assoc] using h
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact delete0Low
  · exact delete1Low
  · exact delete2Low
  · exact delete3Low
  · exact delete5Low
  · exact deleteSevenLow

private def weak (a b : Fin 8) (ea eb : Bool) : Bool :=
  ([(3,4,false,true),(3,4,true,true),(3,6,false,false),(3,6,true,false),
    (4,6,false,false),(4,6,false,true),(4,6,true,false),(4,6,true,true)] :
    List (Fin 8 × Fin 8 × Bool × Bool)).contains (a,b,ea,eb)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem pairCover : ∀ a b : Fin 8, a < b → ∀ ea eb : Bool,
    ((strong a && seesAt target a b eb) || (strong b && seesAt target b a ea) || weak a b ea eb) = true := by
  decide +kernel

private def WeakHeadLower : Prop := ∀ a b : Fin 8, ∀ ea eb : Bool, weak a b ea eb = true →
  ∀ k, Prog (insert (aigHead a b ea eb) stock) target k → 10 ≤ k

private theorem weakTail (bound : WeakHeadLower) (a b : Fin 8) (tag ea eb : Bool)
    (h : weak a b (xor ea (!tag)) (xor eb (!tag)) = true) :
    ∀ k, Prog (insert (comb tag (signedLit a ea) (signedLit b eb)) (stockOn Finset.univ)) target k → 10 ≤ k := by
  intro k p
  apply bound a b (xor ea (!tag)) (xor eb (!tag)) h k
  apply prog_rebase p
  intro u hu
  rcases Set.mem_insert_iff.mp hu with rfl | hs
  · let head := aigHead a b (xor ea (!tag)) (xor eb (!tag))
    have hav : Av (insert head stock) head := av_mem (Set.mem_insert _ _)
    cases tag
    · have eq : comb false (signedLit a ea) (signedLit b eb) = fun x => !head x := by
        funext x
        change (xor (x a) ea || xor (x b) eb) =
          !(xor (x a) (xor ea true) && xor (x b) (xor eb true))
        cases ea <;> cases eb <;> cases x a <;> cases x b <;> rfl
      exact eq.symm ▸ av_not hav
    · have eq : comb true (signedLit a ea) (signedLit b eb) = head := by
        simp [head, aigHead]
      exact eq.symm ▸ hav
  · exact av_mem (Set.mem_insert_of_mem _ (stockOn_sub hs))

private theorem orderedChoice (bound : WeakHeadLower) (a b : Fin 8) (lt : a < b) (tag ea eb : Bool) :
    FirstCut 9 target a b (xor eb (!tag)) ∨ FirstCut 9 target b a (xor ea (!tag)) ∨
      (∀ k, Prog (insert (comb tag (signedLit a ea) (signedLit b eb)) (stockOn Finset.univ)) target k → 10 ≤ k) := by
  have h := pairCover a b lt (xor ea (!tag)) (xor eb (!tag))
  rcases Bool.or_eq_true_iff.mp h with caseCut | hh
  · rcases Bool.or_eq_true_iff.mp caseCut with h | h
    · obtain ⟨hs, hd⟩ := Bool.and_eq_true_iff.mp h
      exact .inl (.inl ⟨seesAt_sound hd, strongLow a hs⟩)
    · obtain ⟨hs, hd⟩ := Bool.and_eq_true_iff.mp h
      exact .inr (.inl (.inl ⟨seesAt_sound hd, strongLow b hs⟩))
  · exact .inr (.inr (weakTail bound a b tag ea eb hh))

end FullTarget

namespace FullTarget

private theorem weakAig
    (lowerHead0 : ∀ k, Prog (insert (aigHead 3 4 false true) stock) target k → 10 ≤ k)
    (lowerHead1 : ∀ k, Prog (insert (aigHead 3 4 true true) stock) target k → 10 ≤ k)
    (lowerHead2 : ∀ k, Prog (insert (aigHead 3 6 false false) stock) target k → 10 ≤ k)
    (lowerHead3 : ∀ k, Prog (insert (aigHead 3 6 true false) stock) target k → 10 ≤ k)
    (lowerHead4 : ∀ k, Prog (insert (aigHead 4 6 false false) stock) target k → 10 ≤ k)
    (lowerHead5 : ∀ k, Prog (insert (aigHead 4 6 false true) stock) target k → 10 ≤ k)
    (lowerHead6 : ∀ k, Prog (insert (aigHead 4 6 true false) stock) target k → 10 ≤ k)
    (lowerHead7 : ∀ k, Prog (insert (aigHead 4 6 true true) stock) target k → 10 ≤ k)
    (a b : Fin 8) (ea eb : Bool) (h : weak a b ea eb = true) :
    ∀ k, Prog (insert (aigHead a b ea eb) stock) target k → 10 ≤ k := by
  have w := List.contains_iff_mem.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at w
  rcases w with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
                ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact lowerHead0
  · exact lowerHead1
  · exact lowerHead2
  · exact lowerHead3
  · exact lowerHead4
  · exact lowerHead5
  · exact lowerHead6
  · exact lowerHead7

end FullTarget

private theorem fullLowerOfCases (bound : FullTarget.WeakHeadLower) : Low 11 target := by
  apply lowOn_full
  have base : Low 1 target := fun k p => (by decide : 1 ≤ 10).trans (lower k p)
  apply firstGateLowerWithTail Finset.univ target 9 (by decide) base
  intro a b _ _ hab tag ea eb
  rcases lt_or_gt_of_ne hab with lt | gt
  · exact FullTarget.orderedChoice bound a b lt tag ea eb
  · rcases FullTarget.orderedChoice bound b a gt tag eb ea with ha | hb | tail
    · exact .inr (.inl ha)
    · exact .inl hb
    · right; right
      intro k p
      apply tail k
      have eq : comb tag (signedLit a ea) (signedLit b eb) =
          comb tag (signedLit b eb) (signedLit a ea) := by
        funext x
        cases tag <;> simp [comb, Bool.and_comm, Bool.or_comm]
      rw [eq] at p
      exact p

namespace FullTarget

private def rootWords1 : List Nat := (aigRoots 3 4 true true).map BitVec.toNat

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part1_0 : replaySlice 9 rootWords1 0 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part1_1 : replaySlice 9 rootWords1 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part1_2 : replaySlice 9 rootWords1 2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part1_3 : replaySlice 9 rootWords1 3 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part1_4 : replaySlice 9 rootWords1 4 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part1_5 : replaySlice 9 rootWords1 5 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part1_6 : replaySlice 9 rootWords1 6 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part1_7 : replaySlice 9 rootWords1 7 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part1_8 : replaySlice 9 rootWords1 8 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part1_9 : replaySlice 9 rootWords1 9 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part1_10 : replaySlice 9 rootWords1 10 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part1_11 : replaySlice 9 rootWords1 11 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part1_12 : replaySlice 9 rootWords1 12 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part1_13 : replaySlice 9 rootWords1 13 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part1_14 : replaySlice 9 rootWords1 14 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part1_15 : replaySlice 9 rootWords1 15 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part1_16 : replaySlice 9 rootWords1 16 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part1_17 : replaySlice 9 rootWords1 17 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part1_18 : replaySlice 9 rootWords1 18 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part1_19 : replaySlice 9 rootWords1 19 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part1_20 : replaySlice 9 rootWords1 20 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part1_21 : replaySlice 9 rootWords1 21 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part1_22 : replaySlice 9 rootWords1 22 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part1_23 : replaySlice 9 rootWords1 23 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part1_24 : replaySlice 9 rootWords1 24 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part1_25 : replaySlice 9 rootWords1 25 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part1_26 : replaySlice 9 rootWords1 26 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part1_27 : replaySlice 9 rootWords1 27 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part1_28 : replaySlice 9 rootWords1 28 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part1_29 : replaySlice 9 rootWords1 29 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part1_30 : replaySlice 9 rootWords1 30 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part1_31 : replaySlice 9 rootWords1 31 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part1_32 : replaySlice 9 rootWords1 32 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part1_33 : replaySlice 9 rootWords1 33 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part1_34 : replaySlice 9 rootWords1 34 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part1_35 : replaySlice 9 rootWords1 35 = false := by
  decide +kernel

private theorem reject1 : replay 9 rootWords1 = false := by
  apply replay_split (m := 36) (by decide +kernel) (by decide +kernel)
  intro i hi
  have parts : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 := by omega
  rcases parts with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact part1_0
  · exact part1_1
  · exact part1_2
  · exact part1_3
  · exact part1_4
  · exact part1_5
  · exact part1_6
  · exact part1_7
  · exact part1_8
  · exact part1_9
  · exact part1_10
  · exact part1_11
  · exact part1_12
  · exact part1_13
  · exact part1_14
  · exact part1_15
  · exact part1_16
  · exact part1_17
  · exact part1_18
  · exact part1_19
  · exact part1_20
  · exact part1_21
  · exact part1_22
  · exact part1_23
  · exact part1_24
  · exact part1_25
  · exact part1_26
  · exact part1_27
  · exact part1_28
  · exact part1_29
  · exact part1_30
  · exact part1_31
  · exact part1_32
  · exact part1_33
  · exact part1_34
  · exact part1_35

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem lowerHead1 : ∀ k, Prog (insert (aigHead 3 4 true true) stock) target k → 10 ≤ k :=
  aigTail 3 4 true true (by decide +kernel) (by decide +kernel) reject1

private def rootWords3 : List Nat := (aigRoots 3 6 true false).map BitVec.toNat

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part3_0 : replaySlice 9 rootWords3 0 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part3_1 : replaySlice 9 rootWords3 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part3_2 : replaySlice 9 rootWords3 2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part3_3 : replaySlice 9 rootWords3 3 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part3_4 : replaySlice 9 rootWords3 4 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part3_5 : replaySlice 9 rootWords3 5 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part3_6 : replaySlice 9 rootWords3 6 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part3_7 : replaySlice 9 rootWords3 7 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part3_8 : replaySlice 9 rootWords3 8 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part3_9 : replaySlice 9 rootWords3 9 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part3_10 : replaySlice 9 rootWords3 10 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part3_11 : replaySlice 9 rootWords3 11 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part3_12 : replaySlice 9 rootWords3 12 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part3_13 : replaySlice 9 rootWords3 13 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part3_14 : replaySlice 9 rootWords3 14 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part3_15 : replaySlice 9 rootWords3 15 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part3_16 : replaySlice 9 rootWords3 16 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part3_17 : replaySlice 9 rootWords3 17 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part3_18 : replaySlice 9 rootWords3 18 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part3_19 : replaySlice 9 rootWords3 19 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part3_20 : replaySlice 9 rootWords3 20 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part3_21 : replaySlice 9 rootWords3 21 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part3_22 : replaySlice 9 rootWords3 22 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part3_23 : replaySlice 9 rootWords3 23 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part3_24 : replaySlice 9 rootWords3 24 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part3_25 : replaySlice 9 rootWords3 25 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part3_26 : replaySlice 9 rootWords3 26 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part3_27 : replaySlice 9 rootWords3 27 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part3_28 : replaySlice 9 rootWords3 28 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part3_29 : replaySlice 9 rootWords3 29 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part3_30 : replaySlice 9 rootWords3 30 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part3_31 : replaySlice 9 rootWords3 31 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part3_32 : replaySlice 9 rootWords3 32 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part3_33 : replaySlice 9 rootWords3 33 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part3_34 : replaySlice 9 rootWords3 34 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part3_35 : replaySlice 9 rootWords3 35 = false := by
  decide +kernel

private theorem reject3 : replay 9 rootWords3 = false := by
  apply replay_split (m := 36) (by decide +kernel) (by decide +kernel)
  intro i hi
  have parts : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 := by omega
  rcases parts with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact part3_0
  · exact part3_1
  · exact part3_2
  · exact part3_3
  · exact part3_4
  · exact part3_5
  · exact part3_6
  · exact part3_7
  · exact part3_8
  · exact part3_9
  · exact part3_10
  · exact part3_11
  · exact part3_12
  · exact part3_13
  · exact part3_14
  · exact part3_15
  · exact part3_16
  · exact part3_17
  · exact part3_18
  · exact part3_19
  · exact part3_20
  · exact part3_21
  · exact part3_22
  · exact part3_23
  · exact part3_24
  · exact part3_25
  · exact part3_26
  · exact part3_27
  · exact part3_28
  · exact part3_29
  · exact part3_30
  · exact part3_31
  · exact part3_32
  · exact part3_33
  · exact part3_34
  · exact part3_35

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem lowerHead3 : ∀ k, Prog (insert (aigHead 3 6 true false) stock) target k → 10 ≤ k :=
  aigTail 3 6 true false (by decide +kernel) (by decide +kernel) reject3

private def rootWords4 : List Nat := (aigRoots 4 6 false false).map BitVec.toNat

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part4_0 : replaySlice 9 rootWords4 0 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part4_1 : replaySlice 9 rootWords4 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part4_2 : replaySlice 9 rootWords4 2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part4_3 : replaySlice 9 rootWords4 3 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part4_4 : replaySlice 9 rootWords4 4 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part4_5 : replaySlice 9 rootWords4 5 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part4_6 : replaySlice 9 rootWords4 6 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part4_7 : replaySlice 9 rootWords4 7 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part4_8 : replaySlice 9 rootWords4 8 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part4_9 : replaySlice 9 rootWords4 9 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part4_10 : replaySlice 9 rootWords4 10 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part4_11 : replaySlice 9 rootWords4 11 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part4_12 : replaySlice 9 rootWords4 12 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part4_13 : replaySlice 9 rootWords4 13 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part4_14 : replaySlice 9 rootWords4 14 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part4_15 : replaySlice 9 rootWords4 15 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part4_16 : replaySlice 9 rootWords4 16 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part4_17 : replaySlice 9 rootWords4 17 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part4_18 : replaySlice 9 rootWords4 18 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part4_19 : replaySlice 9 rootWords4 19 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part4_20 : replaySlice 9 rootWords4 20 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part4_21 : replaySlice 9 rootWords4 21 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part4_22 : replaySlice 9 rootWords4 22 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part4_23 : replaySlice 9 rootWords4 23 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part4_24 : replaySlice 9 rootWords4 24 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part4_25 : replaySlice 9 rootWords4 25 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part4_26 : replaySlice 9 rootWords4 26 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part4_27 : replaySlice 9 rootWords4 27 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part4_28 : replaySlice 9 rootWords4 28 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part4_29 : replaySlice 9 rootWords4 29 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part4_30 : replaySlice 9 rootWords4 30 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part4_31 : replaySlice 9 rootWords4 31 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part4_32 : replaySlice 9 rootWords4 32 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part4_33 : replaySlice 9 rootWords4 33 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part4_34 : replaySlice 9 rootWords4 34 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part4_35 : replaySlice 9 rootWords4 35 = false := by
  decide +kernel

private theorem reject4 : replay 9 rootWords4 = false := by
  apply replay_split (m := 36) (by decide +kernel) (by decide +kernel)
  intro i hi
  have parts : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 := by omega
  rcases parts with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact part4_0
  · exact part4_1
  · exact part4_2
  · exact part4_3
  · exact part4_4
  · exact part4_5
  · exact part4_6
  · exact part4_7
  · exact part4_8
  · exact part4_9
  · exact part4_10
  · exact part4_11
  · exact part4_12
  · exact part4_13
  · exact part4_14
  · exact part4_15
  · exact part4_16
  · exact part4_17
  · exact part4_18
  · exact part4_19
  · exact part4_20
  · exact part4_21
  · exact part4_22
  · exact part4_23
  · exact part4_24
  · exact part4_25
  · exact part4_26
  · exact part4_27
  · exact part4_28
  · exact part4_29
  · exact part4_30
  · exact part4_31
  · exact part4_32
  · exact part4_33
  · exact part4_34
  · exact part4_35

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem lowerHead4 : ∀ k, Prog (insert (aigHead 4 6 false false) stock) target k → 10 ≤ k :=
  aigTail 4 6 false false (by decide +kernel) (by decide +kernel) reject4

private def rootWords5 : List Nat := (aigRoots 4 6 false true).map BitVec.toNat

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part5_0 : replaySlice 9 rootWords5 0 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part5_1 : replaySlice 9 rootWords5 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part5_2 : replaySlice 9 rootWords5 2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part5_3 : replaySlice 9 rootWords5 3 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part5_4 : replaySlice 9 rootWords5 4 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part5_5 : replaySlice 9 rootWords5 5 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part5_6 : replaySlice 9 rootWords5 6 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part5_7 : replaySlice 9 rootWords5 7 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part5_8 : replaySlice 9 rootWords5 8 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part5_9 : replaySlice 9 rootWords5 9 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part5_10 : replaySlice 9 rootWords5 10 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part5_11 : replaySlice 9 rootWords5 11 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part5_12 : replaySlice 9 rootWords5 12 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part5_13 : replaySlice 9 rootWords5 13 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part5_14 : replaySlice 9 rootWords5 14 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part5_15 : replaySlice 9 rootWords5 15 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part5_16 : replaySlice 9 rootWords5 16 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part5_17 : replaySlice 9 rootWords5 17 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part5_18 : replaySlice 9 rootWords5 18 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part5_19 : replaySlice 9 rootWords5 19 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part5_20 : replaySlice 9 rootWords5 20 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part5_21 : replaySlice 9 rootWords5 21 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part5_22 : replaySlice 9 rootWords5 22 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part5_23 : replaySlice 9 rootWords5 23 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part5_24 : replaySlice 9 rootWords5 24 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part5_25 : replaySlice 9 rootWords5 25 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part5_26 : replaySlice 9 rootWords5 26 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part5_27 : replaySlice 9 rootWords5 27 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part5_28 : replaySlice 9 rootWords5 28 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part5_29 : replaySlice 9 rootWords5 29 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part5_30 : replaySlice 9 rootWords5 30 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part5_31 : replaySlice 9 rootWords5 31 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part5_32 : replaySlice 9 rootWords5 32 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part5_33 : replaySlice 9 rootWords5 33 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part5_34 : replaySlice 9 rootWords5 34 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part5_35 : replaySlice 9 rootWords5 35 = false := by
  decide +kernel

private theorem reject5 : replay 9 rootWords5 = false := by
  apply replay_split (m := 36) (by decide +kernel) (by decide +kernel)
  intro i hi
  have parts : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 := by omega
  rcases parts with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact part5_0
  · exact part5_1
  · exact part5_2
  · exact part5_3
  · exact part5_4
  · exact part5_5
  · exact part5_6
  · exact part5_7
  · exact part5_8
  · exact part5_9
  · exact part5_10
  · exact part5_11
  · exact part5_12
  · exact part5_13
  · exact part5_14
  · exact part5_15
  · exact part5_16
  · exact part5_17
  · exact part5_18
  · exact part5_19
  · exact part5_20
  · exact part5_21
  · exact part5_22
  · exact part5_23
  · exact part5_24
  · exact part5_25
  · exact part5_26
  · exact part5_27
  · exact part5_28
  · exact part5_29
  · exact part5_30
  · exact part5_31
  · exact part5_32
  · exact part5_33
  · exact part5_34
  · exact part5_35

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem lowerHead5 : ∀ k, Prog (insert (aigHead 4 6 false true) stock) target k → 10 ≤ k :=
  aigTail 4 6 false true (by decide +kernel) (by decide +kernel) reject5

private def rootWords6 : List Nat := (aigRoots 4 6 true false).map BitVec.toNat

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part6_0 : replaySlice 9 rootWords6 0 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part6_1 : replaySlice 9 rootWords6 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part6_2 : replaySlice 9 rootWords6 2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part6_3 : replaySlice 9 rootWords6 3 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part6_4 : replaySlice 9 rootWords6 4 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part6_5 : replaySlice 9 rootWords6 5 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part6_6 : replaySlice 9 rootWords6 6 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part6_7 : replaySlice 9 rootWords6 7 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part6_8 : replaySlice 9 rootWords6 8 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part6_9 : replaySlice 9 rootWords6 9 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part6_10 : replaySlice 9 rootWords6 10 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part6_11 : replaySlice 9 rootWords6 11 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part6_12 : replaySlice 9 rootWords6 12 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part6_13 : replaySlice 9 rootWords6 13 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part6_14 : replaySlice 9 rootWords6 14 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part6_15 : replaySlice 9 rootWords6 15 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part6_16 : replaySlice 9 rootWords6 16 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part6_17 : replaySlice 9 rootWords6 17 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part6_18 : replaySlice 9 rootWords6 18 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part6_19 : replaySlice 9 rootWords6 19 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part6_20 : replaySlice 9 rootWords6 20 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part6_21 : replaySlice 9 rootWords6 21 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part6_22 : replaySlice 9 rootWords6 22 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part6_23 : replaySlice 9 rootWords6 23 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part6_24 : replaySlice 9 rootWords6 24 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part6_25 : replaySlice 9 rootWords6 25 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part6_26 : replaySlice 9 rootWords6 26 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part6_27 : replaySlice 9 rootWords6 27 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part6_28 : replaySlice 9 rootWords6 28 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part6_29 : replaySlice 9 rootWords6 29 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part6_30 : replaySlice 9 rootWords6 30 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part6_31 : replaySlice 9 rootWords6 31 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part6_32 : replaySlice 9 rootWords6 32 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part6_33 : replaySlice 9 rootWords6 33 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part6_34 : replaySlice 9 rootWords6 34 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part6_35 : replaySlice 9 rootWords6 35 = false := by
  decide +kernel

private theorem reject6 : replay 9 rootWords6 = false := by
  apply replay_split (m := 36) (by decide +kernel) (by decide +kernel)
  intro i hi
  have parts : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 := by omega
  rcases parts with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact part6_0
  · exact part6_1
  · exact part6_2
  · exact part6_3
  · exact part6_4
  · exact part6_5
  · exact part6_6
  · exact part6_7
  · exact part6_8
  · exact part6_9
  · exact part6_10
  · exact part6_11
  · exact part6_12
  · exact part6_13
  · exact part6_14
  · exact part6_15
  · exact part6_16
  · exact part6_17
  · exact part6_18
  · exact part6_19
  · exact part6_20
  · exact part6_21
  · exact part6_22
  · exact part6_23
  · exact part6_24
  · exact part6_25
  · exact part6_26
  · exact part6_27
  · exact part6_28
  · exact part6_29
  · exact part6_30
  · exact part6_31
  · exact part6_32
  · exact part6_33
  · exact part6_34
  · exact part6_35

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem lowerHead6 : ∀ k, Prog (insert (aigHead 4 6 true false) stock) target k → 10 ≤ k :=
  aigTail 4 6 true false (by decide +kernel) (by decide +kernel) reject6

private def rootWords7 : List Nat := (aigRoots 4 6 true true).map BitVec.toNat

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part7_0 : replaySlice 9 rootWords7 0 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part7_1 : replaySlice 9 rootWords7 1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part7_2 : replaySlice 9 rootWords7 2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part7_3 : replaySlice 9 rootWords7 3 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part7_4 : replaySlice 9 rootWords7 4 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part7_5 : replaySlice 9 rootWords7 5 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part7_6 : replaySlice 9 rootWords7 6 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part7_7 : replaySlice 9 rootWords7 7 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part7_8 : replaySlice 9 rootWords7 8 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part7_9 : replaySlice 9 rootWords7 9 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part7_10 : replaySlice 9 rootWords7 10 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part7_11 : replaySlice 9 rootWords7 11 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part7_12 : replaySlice 9 rootWords7 12 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part7_13 : replaySlice 9 rootWords7 13 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part7_14 : replaySlice 9 rootWords7 14 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part7_15 : replaySlice 9 rootWords7 15 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part7_16 : replaySlice 9 rootWords7 16 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part7_17 : replaySlice 9 rootWords7 17 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part7_18 : replaySlice 9 rootWords7 18 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part7_19 : replaySlice 9 rootWords7 19 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part7_20 : replaySlice 9 rootWords7 20 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part7_21 : replaySlice 9 rootWords7 21 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part7_22 : replaySlice 9 rootWords7 22 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part7_23 : replaySlice 9 rootWords7 23 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part7_24 : replaySlice 9 rootWords7 24 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part7_25 : replaySlice 9 rootWords7 25 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part7_26 : replaySlice 9 rootWords7 26 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part7_27 : replaySlice 9 rootWords7 27 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part7_28 : replaySlice 9 rootWords7 28 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part7_29 : replaySlice 9 rootWords7 29 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part7_30 : replaySlice 9 rootWords7 30 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part7_31 : replaySlice 9 rootWords7 31 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part7_32 : replaySlice 9 rootWords7 32 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part7_33 : replaySlice 9 rootWords7 33 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part7_34 : replaySlice 9 rootWords7 34 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem part7_35 : replaySlice 9 rootWords7 35 = false := by
  decide +kernel

private theorem reject7 : replay 9 rootWords7 = false := by
  apply replay_split (m := 36) (by decide +kernel) (by decide +kernel)
  intro i hi
  have parts : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 := by omega
  rcases parts with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact part7_0
  · exact part7_1
  · exact part7_2
  · exact part7_3
  · exact part7_4
  · exact part7_5
  · exact part7_6
  · exact part7_7
  · exact part7_8
  · exact part7_9
  · exact part7_10
  · exact part7_11
  · exact part7_12
  · exact part7_13
  · exact part7_14
  · exact part7_15
  · exact part7_16
  · exact part7_17
  · exact part7_18
  · exact part7_19
  · exact part7_20
  · exact part7_21
  · exact part7_22
  · exact part7_23
  · exact part7_24
  · exact part7_25
  · exact part7_26
  · exact part7_27
  · exact part7_28
  · exact part7_29
  · exact part7_30
  · exact part7_31
  · exact part7_32
  · exact part7_33
  · exact part7_34
  · exact part7_35

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem lowerHead7 : ∀ k, Prog (insert (aigHead 4 6 true true) stock) target k → 10 ≤ k :=
  aigTail 4 6 true true (by decide +kernel) (by decide +kernel) reject7

end FullTarget

theorem fullLower : Low 11 target :=
  fullLowerOfCases (FullTarget.weakAig FullTarget.lowerHead0 FullTarget.lowerHead1
    FullTarget.lowerHead2 FullTarget.lowerHead3 FullTarget.lowerHead4 FullTarget.lowerHead5
    FullTarget.lowerHead6 FullTarget.lowerHead7)

def witness : List Gate := [
  ⟨.or, [0, 1]⟩,
  ⟨.or, [8, 2]⟩,
  ⟨.or, [5, 7]⟩,
  ⟨.and, [9, 10]⟩,
  ⟨.or, [0, 6]⟩,
  ⟨.or, [12, 7]⟩,
  ⟨.and, [4, 13]⟩,
  ⟨.or, [1, 3]⟩,
  ⟨.or, [15, 7]⟩,
  ⟨.and, [6, 16]⟩,
  ⟨.or, [11, 14]⟩,
  ⟨.or, [18, 17]⟩]

theorem legal : ∀ g ∈ witness, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  simp [witness]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem computes : ∀ x : X, Circuit.eval ⟨witness, 19⟩ (List.ofFn x) = target x := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem target_exact : ∀ x : X, target x = decide (∃ i < ([0, 4, 0, 5, 1, 5, 2, 5, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 0, 5, 1, 5, 2, 5, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 0, 5, 1, 5, 2, 5, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  decide +kernel

end PEqualNP.Outside.L_meta_117825

open PEqualNP.Outside.L_meta_117825 in
theorem PEqualNP.Outside.L_meta_117825 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 0, 5, 1, 5, 2, 5, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 0, 5, 1, 5, 2, 5, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 0, 5, 1, 5, 2, 5, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 0, 5, 1, 5, 2, 5, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 0, 5, 1, 5, 2, 5, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 0, 5, 1, 5, 2, 5, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gates o hg _ he
  by_cases hs : 12 ≤ gates.length
  · exact ⟨witness, 19, legal, hs, fun x => (computes x).trans (target_exact x)⟩
  · exact ⟨gates, o, all_not_not fullLower gates o hg (by omega)
      (fun x => (he x).trans (target_exact x).symm), le_rfl, he⟩
