import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_126149__k9

namespace GE

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev WVal := Bool ⊕ ℕ

def evalWVal (w : List Bool) : WVal → Bool
  | .inl b => b
  | .inr idx => w.getD idx false

def extractWires : List WVal → List ℕ
  | [] => []
  | .inr idx :: rest => idx :: extractWires rest
  | .inl _ :: rest => extractWires rest

def hasConst (b : Bool) : List WVal → Bool
  | [] => false
  | .inl c :: rest => (c == b) || hasConst b rest
  | .inr _ :: rest => hasConst b rest

def usedInputs (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def stepGate (n : ℕ) (acc : List Gate × List WVal) (g : Gate) : List Gate × List WVal :=
  let gs' := acc.1
  let m := acc.2
  let vs := g.inputs.map (fun u => m.getD u (.inl false))
  match g.op with
  | .not =>
    match vs.headD (.inl false) with
    | .inl b => (gs', m ++ [.inl (!b)])
    | .inr idx => (gs' ++ [⟨.not, [idx]⟩], m ++ [.inr (n + gs'.length)])
  | .and =>
    if hasConst false vs then (gs', m ++ [.inl false])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl true])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.and, ws⟩], m ++ [.inr (n + gs'.length)])
  | .or =>
    if hasConst true vs then (gs', m ++ [.inl true])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl false])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.or, ws⟩], m ++ [.inr (n + gs'.length)])
  | _ => (gs', m ++ [.inl false])

def initMap (n i : ℕ) (c : Bool) : List WVal :=
  (List.range (n + 1)).map fun k =>
    if k == i then .inl c else if k < i then .inr k else .inr (k - 1)

def insertBit {n : ℕ} (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun k =>
    if h1 : k.val = i.val then c
    else if h2 : k.val < i.val then x ⟨k.val, by omega⟩
    else x ⟨k.val - 1, by omega⟩

theorem extractWires_length_le (vs : List WVal) : (extractWires vs).length ≤ vs.length := by
  induction vs with
  | nil => simp [extractWires]
  | cons v rest ih =>
    cases v <;> simp only [extractWires, List.length_cons] <;> omega

theorem extractWires_mem {vs : List WVal} {a : ℕ} (h : a ∈ extractWires vs) :
    .inr a ∈ vs := by
  induction vs with
  | nil => simp [extractWires] at h
  | cons v r ih =>
    cases v with
    | inl _ => simp only [extractWires] at h; exact List.mem_cons_of_mem _ (ih h)
    | inr idx =>
      simp only [extractWires, List.mem_cons] at h
      rcases h with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr)

theorem extractWires_length_lt_of_const {vs : List WVal} {b : Bool} (hmem : .inl b ∈ vs) :
    (extractWires vs).length < vs.length := by
  induction vs with
  | nil => simp at hmem
  | cons v r ih =>
    rcases List.mem_cons.1 hmem with rfl | hr
    · simp only [extractWires, List.length_cons]
      have := extractWires_length_le r; omega
    · cases v <;> simp only [extractWires, List.length_cons] <;> have := ih hr <;> omega

theorem hasConst_false_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = true → (vs.map (evalWVal w)).all id = false := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro _; simp [evalWVal]
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, id_eq, ih h, Bool.and_false]

theorem extractWires_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = false →
    (vs.map (evalWVal w)).all id = ((extractWires vs).map fun idx => w.getD idx false).all id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro h; simp [hasConst] at h
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, evalWVal, id_eq, extractWires, ih h]

theorem hasConst_true_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = true → (vs.map (evalWVal w)).any id = true := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro _; simp [evalWVal]
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, id_eq, ih h, Bool.or_true]

theorem extractWires_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = false →
    (vs.map (evalWVal w)).any id = ((extractWires vs).map fun idx => w.getD idx false).any id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro h; simp [hasConst] at h
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, evalWVal, id_eq, extractWires, ih h]

theorem list_getD_append_right {α : Type} (l : List α) (a d : α) (k : ℕ) :
    (l ++ [a]).getD k d = if k < l.length then l.getD k d else if k = l.length then a else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp
  · have hge : 1 ≤ k - l.length := by omega
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem getD_of_lt_append {α : Type} (l : List α) (a d : α) (k : ℕ) (hk : k < l.length) :
    (l ++ [a]).getD k d = l.getD k d := by
  rw [list_getD_append_right]
  simp [hk]

theorem evalWVal_append (w : List Bool) (b : Bool) (v : WVal)
    (h : match v with | .inl _ => True | .inr idx => idx < w.length) :
    evalWVal (w ++ [b]) v = evalWVal w v := by
  cases v with
  | inl c => rfl
  | inr idx => exact getD_of_lt_append w b false idx h

def ValidMap (bound : ℕ) (m : List WVal) : Prop :=
  ∀ v ∈ m, match v with | .inl _ => True | .inr idx => idx < bound

def ValidGateOp (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def SimInv (n : ℕ) (x : List Bool) (w : List Bool) (gs' : List Gate) (m : List WVal) : Prop :=
  (∀ g' ∈ gs', ValidGateOp g') ∧
  w.length = m.length ∧
  ValidMap (n + gs'.length) m ∧
  (∀ k, w.getD k false = evalWVal (Circuit.wires ⟨gs', 0⟩ x) (m.getD k (.inl false)))

theorem wires_length (gs : List Gate) (x : List Bool) :
    (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := by
  unfold Circuit.wires
  dsimp
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton, ih]
    omega

theorem wires_append_singleton (gs : List Gate) (g : Gate) (x : List Bool) :
    Circuit.wires ⟨gs ++ [g], 0⟩ x =
      let w := Circuit.wires ⟨gs, 0⟩ x
      w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)] := by
  unfold Circuit.wires
  simp [List.foldl_append]

theorem validMap_mono {b1 b2 : ℕ} {m : List WVal} (hle : b1 ≤ b2) (h : ValidMap b1 m) : ValidMap b2 m := by
  intro v hv
  have := h v hv
  cases v with
  | inl _ => trivial
  | inr idx => omega

theorem getD_mem_or_const (m : List WVal) (k : ℕ) :
    m.getD k (.inl false) ∈ m ∨ m.getD k (.inl false) = .inl false := by
  by_cases hk : k < m.length
  · left
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  · right
    rw [List.getD_eq_default _ _ (by omega)]

theorem evalWVal_map_inputs (w w' : List Bool) (m : List WVal) (ins : List ℕ)
    (heq : ∀ k, w.getD k false = evalWVal w' (m.getD k (.inl false))) :
    ins.map (fun u => w.getD u false) = (ins.map fun u => m.getD u (.inl false)).map (evalWVal w') := by
  rw [List.map_map]
  apply List.map_congr_left
  intro u _
  exact heq u

theorem stepGate_len_le (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    (stepGate n acc g).1.length ≤ acc.1.length + 1 := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · cases List.headD _ _ <;> simp
  · simp
  · simp

theorem foldl_stepGate_len_le (n : ℕ) (gs : List Gate) (acc : List Gate × List WVal) :
    (gs.foldl (stepGate n) acc).1.length ≤ acc.1.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g r ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := stepGate_len_le n acc g
    have h2 := ih (stepGate n acc g)
    omega

theorem stepGate_simInv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (w : List Bool) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (hinv : SimInv n x w gs' m) :
    let res := stepGate n (gs', m) g
    SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) res.1 res.2 := by
  rcases hinv with ⟨hfan, hwlen, hvm, heq⟩
  set w' := Circuit.wires ⟨gs', 0⟩ x
  have hw'len : w'.length = n + gs'.length := by rw [wires_length, hx]
  set vs := g.inputs.map (fun u => m.getD u (.inl false))
  have hmap : g.inputs.map (fun u => w.getD u false) = vs.map (evalWVal w') :=
    evalWVal_map_inputs w w' m g.inputs heq
  have hvm_vs : ∀ v ∈ vs, match v with | .inl _ => True | .inr idx => idx < n + gs'.length := by
    intro v hv
    rcases List.mem_map.1 hv with ⟨u, _, rfl⟩
    rcases getD_mem_or_const m u with hm | hc
    · exact hvm _ hm
    · rw [hc]; trivial
  have hsame : ∀ (vnew : WVal),
      (match vnew with | .inl _ => True | .inr idx => idx < n + gs'.length) →
      (evalWVal w' vnew = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) gs' (m ++ [vnew]) := by
    intro vnew hvnew heval
    refine ⟨hfan, by simp [hwlen], ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact hvm v hm
      · rw [List.mem_singleton.1 hs]; exact hvnew
    · intro k
      rw [list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · exact heq k
      · exact heval.symm
      · rfl
  have hemit : ∀ (gnew : Gate),
      ValidGateOp gnew →
      (gnew.op.eval (gnew.inputs.map fun u => w'.getD u false) = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)])
        (gs' ++ [gnew]) (m ++ [.inr (n + gs'.length)]) := by
    intro gnew hgnew heval
    refine ⟨?_, by simp [hwlen], ?_, ?_⟩
    · intro g0 hg0
      rcases List.mem_append.1 hg0 with h0 | h0
      · exact hfan g0 h0
      · rw [List.mem_singleton.1 h0]; exact hgnew
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact validMap_mono (by simp) hvm v hm
      · rw [List.mem_singleton.1 hs]; simp
    · intro k
      rw [wires_append_singleton, list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · rw [heq k]
        have hvk : match m.getD k (.inl false) with | .inl _ => True | .inr idx => idx < w'.length := by
          rw [hw'len]
          rcases getD_mem_or_const m k with hm | hc
          · exact hvm _ hm
          · rw [hc]; trivial
        exact (evalWVal_append w' _ _ hvk).symm
      · simp only [evalWVal]
        rw [list_getD_append_right, hw'len]
        have hnot : ¬ (n + gs'.length < n + gs'.length) := by omega
        simp only [hnot, ite_false, ite_true]
        exact heval.symm
      · rfl
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [stepGate, hop]
    split_ifs with hcf
    · simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_false_and w' vs hcf).symm)
    · have hcf' : hasConst false vs = false := Bool.eq_false_iff.2 hcf
      have hev := extractWires_and w' vs hcf'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.and, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    split_ifs with hct
    · simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_true_or w' vs hct).symm)
    · have hct' : hasConst true vs = false := Bool.eq_false_iff.2 hct
      have hev := extractWires_or w' vs hct'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.or, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    cases hv : vs.headD (.inl false) with
    | inl b =>
      simpa [hop] using hsame (.inl (!b)) trivial (by
        rw [hop, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)
    | inr idx =>
      simpa [hop] using hemit ⟨.not, [idx]⟩ ⟨by simp, by simp⟩ (by
        rw [hop, GateOp.eval, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)

theorem stepGate_map_append (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    ∃ v, (stepGate n acc g).2 = acc.2 ++ [v] := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · cases List.headD _ _ <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem stepGate_drops_of_const_in (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (b : Bool) (hm : m.getD u (.inl false) = .inl b) :
    (stepGate n (gs', m) g).1.length = gs'.length := by
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]

theorem foldl_stepGate_inv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (w : List Bool) (gs' : List Gate) (m : List WVal)
    (hinv : SimInv n x w gs' m) :
    let res := gs.foldl (stepGate n) (gs', m)
    let wf := gs.foldl (fun w0 g => w0 ++ [g.op.eval (g.inputs.map fun u => w0.getD u false)]) w
    SimInv n x wf res.1 res.2 := by
  induction gs generalizing w gs' m with
  | nil => exact hinv
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    have h1 := stepGate_simInv n x hx w gs' m g hg hinv
    exact ih hrest _ (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 h1

theorem foldl_stepGate_drops (n : ℕ) (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (u : ℕ) (b : Bool) (gs' : List Gate) (m : List WVal)
    (hu : u < m.length) (hm : m.getD u (.inl false) = .inl b)
    (hused : ∃ g ∈ gs, u ∈ usedInputs g) :
    (gs.foldl (stepGate n) (gs', m)).1.length + 1 ≤ gs'.length + gs.length := by
  induction gs generalizing gs' m with
  | nil => rcases hused with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    obtain ⟨vnew, hvnew⟩ := stepGate_map_append n (gs', m) g
    have hstep_le : (stepGate n (gs', m) g).1.length ≤ gs'.length + 1 := stepGate_len_le n (gs', m) g
    rcases hused with ⟨g0, hg0, hu0⟩
    rcases List.mem_cons.1 hg0 with rfl | hmem
    · have hdrop := stepGate_drops_of_const_in n gs' m g0 hg u hu0 b hm
      have h2 := foldl_stepGate_len_le n rest (stepGate n (gs', m) g0)
      simp only [List.foldl_cons, List.length_cons]
      omega
    · have hu' : u < (stepGate n (gs', m) g).2.length := by rw [hvnew]; simp; omega
      have hm' : (stepGate n (gs', m) g).2.getD u (.inl false) = .inl b := by
        rw [hvnew, getD_of_lt_append _ _ _ u hu, hm]
      have h2 := ih hrest (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 hu' hm' ⟨g0, hmem, hu0⟩
      simp only [Prod.mk.eta] at h2
      simp only [List.foldl_cons, List.length_cons]
      omega

theorem wires_eq_of_unused (i : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, i ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length) (hi : i < w1.length)
    (heq : ∀ k, k ≠ i → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ i → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi : i ∉ usedInputs g := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, i ∉ usedInputs g0 := fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · simp; omega
    · intro k hk
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk
      · rfl
      · rfl

theorem initMap_simInv (n : ℕ) (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) :
    SimInv n (List.ofFn x) (List.ofFn (insertBit i c x)) [] (initMap n i.val c) := by
  refine ⟨by simp, by simp [initMap], ?_, ?_⟩
  · intro v hv
    rcases List.mem_map.1 hv with ⟨k, hk, rfl⟩
    have hkl : k < n + 1 := List.mem_range.1 hk
    dsimp
    split_ifs with h1 h2
    · trivial
    · simp; omega
    · simp at h1; simp; omega
  · intro k
    have hlen_x : (List.ofFn (insertBit i c x)).length = n + 1 := List.length_ofFn
    have hlen_m : (initMap n i.val c).length = n + 1 := by simp [initMap]
    by_cases hk : k < n + 1
    · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      simp only [List.getElem_ofFn, initMap, List.getElem_map, List.getElem_range, insertBit]
      by_cases h1 : k = i.val
      · simp [h1, evalWVal]
      · by_cases h2 : k < i.val
        · simp only [h1, h2, dite_false, dite_true, beq_iff_eq, ite_false, ite_true, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
        · simp only [h1, h2, dite_false, beq_iff_eq, ite_false, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      rfl

theorem size_ge_add_one_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1)) (c : Bool)
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2))
    (lb : ℕ)
    (hsub : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 1 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  set res := C.gates.foldl (stepGate n) ([], initMap n i.val c) with hres_def
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_def] using h
  cases hout : res.2.getD C.output (.inl false) with
  | inl b =>
    rcases hnc with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | inr out' =>
    have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
      by_contra hno
      push Not at hno
      have hout_ne : C.output ≠ i.val := by
        intro heq_out
        have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
          rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
          simp [initMap]
        have hpres : ∀ (l : List Gate) (a : List Gate × List WVal),
            i.val < a.2.length → a.2.getD i.val (.inl false) = .inl c →
            (l.foldl (stepGate n) a).2.getD i.val (.inl false) = .inl c := by
          intro l
          induction l with
          | nil => intro a _ h; exact h
          | cons g r ih =>
            intro a hlt hm
            obtain ⟨v, hv⟩ := stepGate_map_append n a g
            apply ih
            · rw [hv]; simp; omega
            · rw [hv, getD_of_lt_append _ _ _ i.val hlt, hm]
        have hfin : res.2.getD i.val (.inl false) = .inl c :=
          hpres C.gates ([], initMap n i.val c) (by simp [initMap]; omega) hmi
        rw [← heq_out] at hfin
        rw [hfin] at hout
        cases hout
      rcases hdep with ⟨x0, hne⟩
      have h01 := wires_eq_of_unused i.val C.gates hno
        (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
        (by simp) (by simp; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
            simp only [List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
      have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
        h01 C.output hout_ne
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
      rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
      simp [initMap]
    have hdrop : res.1.length + 1 ≤ C.gates.length := by
      have h := foldl_stepGate_drops n C.gates hgs i.val c [] (initMap n i.val c)
        (by simp [initMap]; omega) hmi hused
      simpa [hres_def] using h
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega

theorem hasConst_of_mem {b : Bool} {vs : List WVal} (h : .inl b ∈ vs) : hasConst b vs = true := by
  induction vs with
  | nil => simp at h
  | cons v r ih =>
    rcases List.mem_cons.1 h with rfl | hr
    · simp [hasConst]
    · cases v <;> simp [hasConst, ih hr]

theorem foldl_stepGate_map_len (n : ℕ) (gs : List Gate) (a : List Gate × List WVal) :
    (gs.foldl (stepGate n) a).2.length = a.2.length + gs.length := by
  induction gs generalizing a with
  | nil => simp
  | cons g r ih =>
    obtain ⟨v, hv⟩ := stepGate_map_append n a g
    rw [List.foldl_cons, ih, hv, List.length_append, List.length_singleton, List.length_cons]
    omega

theorem foldl_stepGate_preserves_const (n : ℕ) (gs : List Gate) (a : List Gate × List WVal)
    (u : ℕ) (b : Bool) (hlt : u < a.2.length) (hm : a.2.getD u (.inl false) = .inl b) :
    (gs.foldl (stepGate n) a).2.getD u (.inl false) = .inl b := by
  induction gs generalizing a with
  | nil => exact hm
  | cons g r ih =>
    obtain ⟨v, hv⟩ := stepGate_map_append n a g
    apply ih
    · rw [hv]; simp; omega
    · rw [hv, getD_of_lt_append _ _ _ u hlt, hm]

theorem stepGate_const_out (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (c : Bool)
    (hm : m.getD u (.inl false) = .inl c)
    (hc : (g.op = .and → c = false) ∧ (g.op = .or → c = true)) :
    ∃ b1 : Bool, (stepGate n (gs', m) g).1 = gs' ∧ (stepGate n (gs', m) g).2 = m ++ [.inl b1] := by
  rcases hg with ⟨hop, _⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · have hcf : c = false := hc.1 hop
    subst hcf
    simp only [usedInputs, hop] at hu
    have hmem : .inl false ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hhc : hasConst false (g.inputs.map fun v => m.getD v (.inl false)) = true :=
      hasConst_of_mem hmem
    exact ⟨false, by simp only [stepGate, hop, hhc, ↓reduceIte], by simp only [stepGate, hop, hhc, ↓reduceIte]⟩
  · have hct : c = true := hc.2 hop
    subst hct
    simp only [usedInputs, hop] at hu
    have hmem : .inl true ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hhc : hasConst true (g.inputs.map fun v => m.getD v (.inl false)) = true :=
      hasConst_of_mem hmem
    exact ⟨true, by simp only [stepGate, hop, hhc, ↓reduceIte], by simp only [stepGate, hop, hhc, ↓reduceIte]⟩
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      exact ⟨!c, by simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm], by simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]⟩

theorem list_split_first_used (u : ℕ) (gs : List Gate) (h : ∃ g ∈ gs, u ∈ usedInputs g) :
    ∃ pre g post, gs = pre ++ g :: post ∧ (∀ g0 ∈ pre, u ∉ usedInputs g0) ∧ u ∈ usedInputs g := by
  induction gs with
  | nil => rcases h with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    by_cases hgu : u ∈ usedInputs g
    · exact ⟨[], g, rest, rfl, by simp, hgu⟩
    · have hrest : ∃ g0 ∈ rest, u ∈ usedInputs g0 := by
        rcases h with ⟨g0, hg0, hu0⟩
        rcases List.mem_cons.1 hg0 with rfl | hr
        · exact absurd hu0 hgu
        · exact ⟨g0, hr, hu0⟩
      obtain ⟨pre, g1, post, hsplit, hpre, hg1⟩ := ih hrest
      refine ⟨g :: pre, g1, post, by simp [hsplit], ?_, hg1⟩
      intro g0 hg0
      rcases List.mem_cons.1 hg0 with rfl | hr
      · exact hgu
      · exact hpre g0 hr

theorem wires_eq_of_unused2 (u1 u2 : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, u1 ∉ usedInputs g ∧ u2 ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length)
    (heq : ∀ k, k ≠ u1 → k ≠ u2 → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ u1 → k ≠ u2 → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, u1 ∉ usedInputs g0 ∧ u2 ∉ usedInputs g0 :=
      fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi.1) (Ne.symm hgi.2)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · intro k hk1 hk2
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk1 hk2
      · rfl
      · rfl

theorem size_ge_add_two_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1))
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc0 : ∃ x1 x2 : Fin n → Bool, f (insertBit i false x1) ≠ f (insertBit i false x2))
    (hnc1 : ∃ x1 x2 : Fin n → Bool, f (insertBit i true x1) ≠ f (insertBit i true x2))
    (lb : ℕ)
    (hsub0 : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i false x)) t' → lb ≤ t')
    (hsub1 : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i true x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 2 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
    by_contra hno
    push Not at hno
    have hout_ne : C.output ≠ i.val := by
      intro heq_out
      rcases hnc0 with ⟨x1, x2, hne⟩
      have hsim0 := foldl_stepGate_inv n (List.ofFn x1) List.length_ofFn C.gates hgs
        (List.ofFn (insertBit i false x1)) [] (initMap n i.val false) (initMap_simInv n i false x1)
      have hsim1 := foldl_stepGate_inv n (List.ofFn x2) List.length_ofFn C.gates hgs
        (List.ofFn (insertBit i false x2)) [] (initMap n i.val false) (initMap_simInv n i false x2)
      have hmi : (initMap n i.val false).getD i.val (.inl false) = .inl false := by
        rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]; simp [initMap]
      have hfin := foldl_stepGate_preserves_const n C.gates ([], initMap n i.val false) i.val false (by simp [initMap]; omega) hmi
      have h1 : f (insertBit i false x1) = false := by
        rw [← hev (insertBit i false x1)]; unfold Circuit.eval Circuit.wires
        rw [hsim0.2.2.2 C.output, heq_out, hfin]; rfl
      have h2 : f (insertBit i false x2) = false := by
        rw [← hev (insertBit i false x2)]; unfold Circuit.eval Circuit.wires
        rw [hsim1.2.2.2 C.output, heq_out, hfin]; rfl
      exact hne (h1.trans h2.symm)
    rcases hdep with ⟨x0, hne⟩
    have h01 := wires_eq_of_unused i.val C.gates hno
      (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
      (by simp) (by simp; omega) (by
        intro k hk
        by_cases hkn : k < n + 1
        · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
          simp only [List.getElem_ofFn, insertBit, hk, dite_false]
        · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
    have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
      h01 C.output hout_ne
    rw [hev, hev] at hsame_ev
    exact hne hsame_ev
  obtain ⟨pre, g1, post, hsplit, hpre_un, hg1_u⟩ := list_split_first_used i.val C.gates hused
  let c : Bool := match g1.op with | .or => true | _ => false
  have hc_cond : (g1.op = .and → c = false) ∧ (g1.op = .or → c = true) := by
    cases hop : g1.op <;> simp [c, hop]
  have hnc_c : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2) := by
    cases c with
    | false => exact hnc0
    | true => exact hnc1
  have hsub_c : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t' := by
    cases c with
    | false => exact hsub0
    | true => exact hsub1
  set acc0 := pre.foldl (stepGate n) ([], initMap n i.val c) with hacc0_def
  set acc1 := stepGate n acc0 g1 with hacc1_def
  set res := post.foldl (stepGate n) acc1 with hres_def
  have hres_eq : C.gates.foldl (stepGate n) ([], initMap n i.val c) = res := by
    rw [hsplit, List.foldl_append, List.foldl_cons]
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_eq] using h
  have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
    rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]; simp [initMap]
  have hacc0_len : acc0.2.length = n + 1 + pre.length := by
    rw [hacc0_def, foldl_stepGate_map_len]; simp [initMap]
  have hacc0_i : acc0.2.getD i.val (.inl false) = .inl c :=
    foldl_stepGate_preserves_const n pre ([], initMap n i.val c) i.val c (by simp [initMap]; omega) hmi
  have hg1_v : ValidGateOp g1 := hgs g1 (by rw [hsplit]; simp)
  have hpost_v : ∀ g ∈ post, ValidGateOp g := fun g hg => hgs g (by rw [hsplit]; simp [hg])
  obtain ⟨b1, hacc1_g, hacc1_m⟩ := stepGate_const_out n acc0.1 acc0.2 g1 hg1_v i.val hg1_u c hacc0_i hc_cond
  have hacc1_len : acc1.2.length = n + 1 + pre.length + 1 := by
    rw [hacc1_def, hacc1_m, List.length_append, List.length_singleton, hacc0_len]
  have hacc1_i : acc1.2.getD i.val (.inl false) = .inl c := by
    rw [hacc1_def, hacc1_m, getD_of_lt_append _ _ _ i.val (by omega), hacc0_i]
  set w1 : ℕ := n + 1 + pre.length
  have hacc1_w1 : acc1.2.getD w1 (.inl false) = .inl b1 := by
    rw [hacc1_def, hacc1_m, list_getD_append_right]
    simp [hacc0_len, w1]
  cases hout : res.2.getD C.output (.inl false) with
  | inl b =>
    rcases hnc_c with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | inr out' =>
    have hout_ne_i : C.output ≠ i.val := by
      intro heq_o
      have hfin := foldl_stepGate_preserves_const n post acc1 i.val c (by omega) hacc1_i
      rw [← hres_def, ← heq_o] at hfin; rw [hfin] at hout; cases hout
    have hout_ne_w1 : C.output ≠ w1 := by
      intro heq_o
      have hfin := foldl_stepGate_preserves_const n post acc1 w1 b1 (by omega) hacc1_w1
      rw [← hres_def, ← heq_o] at hfin; rw [hfin] at hout; cases hout
    have hpost_used : ∃ g2 ∈ post, i.val ∈ usedInputs g2 ∨ w1 ∈ usedInputs g2 := by
      by_contra hno
      push Not at hno
      rcases hdep with ⟨x0, hne⟩
      let w0_init := List.ofFn (insertBit i false x0)
      let w1_init := List.ofFn (insertBit i true x0)
      have hpre_eq := wires_eq_of_unused i.val pre hpre_un w0_init w1_init
        (by simp [w0_init, w1_init]) (by simp [w0_init]; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp [w0_init]; omega), List.getD_eq_getElem _ _ (by simp [w1_init]; omega)]
            simp only [w0_init, w1_init, List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp [w0_init]; omega), List.getD_eq_default _ _ (by simp [w1_init]; omega)])
      let wf0 := pre.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w0_init
      let wf1 := pre.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1_init
      have hlen_wf0 : wf0.length = w1 := by
        have := wires_length pre w0_init; simpa [Circuit.wires, wf0, w0_init, w1] using this
      have hlen_wf1 : wf1.length = w1 := by
        have := wires_length pre w1_init; simpa [Circuit.wires, wf1, w1_init, w1] using this
      let wg0 := wf0 ++ [g1.op.eval (g1.inputs.map fun u => wf0.getD u false)]
      let wg1 := wf1 ++ [g1.op.eval (g1.inputs.map fun u => wf1.getD u false)]
      have hwg_eq : ∀ k, k ≠ i.val → k ≠ w1 → wg0.getD k false = wg1.getD k false := by
        intro k hki hkw1
        simp only [wg0, wg1, list_getD_append_right, hlen_wf0, hlen_wf1, hkw1, ite_false]
        split_ifs
        · exact hpre_eq k hki
        · rfl
      have hpost_eq := wires_eq_of_unused2 i.val w1 post hno wg0 wg1 (by simp [wg0, wg1, hlen_wf0, hlen_wf1]) hwg_eq
      have hsame_ev : C.eval w0_init = C.eval w1_init := by
        unfold Circuit.eval Circuit.wires
        rw [hsplit, List.foldl_append, List.foldl_cons, List.foldl_append, List.foldl_cons]
        exact hpost_eq C.output hout_ne_i hout_ne_w1
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hacc0_g_le : acc0.1.length ≤ pre.length := by
      have := foldl_stepGate_len_le n pre ([], initMap n i.val c)
      simpa [hacc0_def] using this
    have hacc1_g_le : acc1.1.length ≤ pre.length := by
      rw [hacc1_def, hacc1_g]; exact hacc0_g_le
    have hres_drop : res.1.length + 1 ≤ acc1.1.length + post.length := by
      rcases hpost_used with ⟨g2, hg2, hiu | hw1u⟩
      · exact foldl_stepGate_drops n post hpost_v i.val c acc1.1 acc1.2 (by omega) hacc1_i ⟨g2, hg2, hiu⟩
      · exact foldl_stepGate_drops n post hpost_v w1 b1 acc1.1 acc1.2 (by omega) hacc1_w1 ⟨g2, hg2, hw1u⟩
    have hlen_C : C.gates.length = pre.length + 1 + post.length := by
      rw [hsplit]; simp; omega
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub_c res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega

noncomputable def hb (r : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc)
    (fun j ih acc => ih (Bool.rec acc (Nat.add acc (Nat.shiftLeft 1 j))
      (Nat.ble (Nat.shiftLeft 1 (Nat.add acc (Nat.shiftLeft 1 j))) r))) 16 0

noncomputable def xh (x R : ℕ) (k : ℕ → List ℕ) (done : List ℕ) (F : ℕ) : List ℕ :=
  Bool.rec (x :: hb R :: k (PEqualNP.Library.LRAT.setBit F (PEqualNP.Library.LRAT.neg (hb R)))) (x :: done)
    (Nat.beq R 0)

noncomputable def xp (toks : List ℕ) : PEqualNP.Library.LRAT.Trie → ℕ → Bool → ℕ → ℕ → List ℕ :=
  List.rec (motive := fun _ => PEqualNP.Library.LRAT.Trie → ℕ → Bool → ℕ → ℕ → List ℕ) (fun _ _ _ _ _ => [])
    (fun x _ ih db id mode C F =>
      Bool.rec
        (Bool.rec
          (Bool.rec (x :: ih db id false (PEqualNP.Library.LRAT.setBit C x) F) (x :: ih db id true C C)
            (Nat.beq x 0))
          (x :: ih db (Nat.succ x) false C F) (Nat.beq id 0))
        (Option.rec (motive := fun _ => List ℕ) (x :: ih db id true C F)
          (fun D => xh x (Nat.xor D (Nat.land D F)) (ih db id true C)
            (ih (db.set 64 (Nat.sub id 1) (some C)) 0 false 0 0) F)
          (db.get x))
        mode) toks

def T1 : ℕ := 0xf4f0f3ff000033ff

def g0 (x : Fin 6 → Bool) : Bool := T1.testBit (tableIndex x)

def g1 (x : Fin 5 → Bool) : Bool := (3704553487 : ℕ).testBit (tableIndex x)

def g2 (x : Fin 4 → Bool) : Bool := (17155 : ℕ).testBit (tableIndex x)

def g3 (x : Fin 3 → Bool) : Bool := (67 : ℕ).testBit (tableIndex x)

theorem e0 : (fun x : Fin 5 → Bool => g0 (insertBit ⟨1, by omega⟩ true x)) = g1 := by
  funext x
  revert x
  decide +kernel

theorem e1 : (fun x : Fin 4 → Bool => g1 (insertBit ⟨1, by omega⟩ false x)) = g2 := by
  funext x
  revert x
  decide +kernel

theorem e2 : (fun x : Fin 3 → Bool => g2 (insertBit ⟨3, by omega⟩ true x)) = g3 := by
  funext x
  revert x
  decide +kernel

def F0 : List (List ℕ) := PEqualNP.Library.LRAT.LinkN.enc2 3 5 (PEqualNP.Library.LRAT.LinkN.rowFun 3 g3) (List.range 8)

def kw0 : List ℕ := [
0x11cd00034c17d20810212200020526209507210f00000000025824224e00021417b13c1f91a500000035535619e1590000002850c40b510b0003530001f11350ad0003521de19619515821c18d15014f30609b04513700030720e25e0002d219d22e32d1793701892d906d10504d00032a32912e0002d81cc2d71be0a802201a05b04803900700f01201901400500d034,
0x10001e610700000013409d0550b01381c411212100015f0000a419120a10d1a337205a0000673650990540da06c0f20cb07b37127834b0fe0fc1a23023010001da28404e16902a08513d0000002430002ee00015620c0000001811450470ce1141830000002880000000681a11090000001541b819213e0e00730002130001461e917a27007e00019b1150ed3391ce236,
0x10000000001d00ae1b906200031731b00000030e0000000430292150151fc25624502530c2f000022800015303a18f0b42e63110000000a600005d00028b00b17101f2f125c30f30b30d00036635006a0a10ca1231651642520001e100003708b0700b303302f17200000024b0000df2101f01e70002ed0000000e40b603206e0a304c07a0ab0000001e01e836d1ff340,
0x116225b26d00000000000013633a00034a00020b10c19c1ec27e00016e1fb0000002632650000003163440000003252cf0000003433150000002d50000000000000000000002352fb2fa0000002030242730213453190000000000000000d300013a00a1fe02d31d30a0000000000000000570c52162501fd3180000000000000000001c202025901d26630531c31008f,
0x11a90000b20e31ad2891301601ea00009707828d19315b13333f0002761942ef00000036a0000000870380ff1b70561201b50001ae14735e00024800014800018004f0d929426111f32100019a1b000021926f0003630000c80891980d80b70cc1700002cc20918707109200013b1101f71f634f00036100033b0000000002541a62d636427f00035a36f000000000000,
0x10002e72e823d2dd00024607c2e211b00032b0002f22bb2b92b600003c0cf1e426e26a35f2251c12c70000a00301aa0fd32e17f00022633000027d14934600000000000000000000002b0640e21182860000ba0901030001a01d127b0003540000002e10000000690ac1b126b0000000001d400000009610e2022440003480002e00000000c003621a08a2961fa0f30d7,
0x13280000000000000000000000000bb2792340000000002fd1cb0000f13312060000000000000002b52b42b300023c0833671a40000000000000000002e40001db0000000000000000000000000000000001671d71f30003260000000002e30660650000e80003360000000000000002df00000000005e2393380000000002f30000002de0000001271063372e90002e5,
0x12321f83602801190002870000000000ee35b36e0001f20862a425a1eb19f29336b1d913930836816834912800028326835108000008100000000021d0440e121b0bd00000014e16f00000006116b00000026431e0f700031225720f0000000000003143420002d302e0002d13240000002d02601c517800000000025d31334100016a0312202d400031a0000000e712d,
0x11b228a02328e0001440980cd1660bc1ee00012900000027720d0001ba19920105335d11d0630b929111e16c35712a2ea0001af0c20002f615c00005f2a20dd0b10d12921731110c62000001421e20d224c2972fc0ec0f900002812b15a2f426704911a17c0000002070500bf29533d0421133692fe1f40c327414032c30932000000033c24f3620002eb1b60520001f5,
0x10000003320000000001310eb12500000017500000000008d07f27c0d000021706b04608214112401300000032718609127203505100015e0001842121550003581ab33e0110001080580410dc0d414b00015d00036c27a09418e2370000000752a010a07d04a24d0fa1010602550002111160aa28c12609c0402470002381040e500004b01b11717e00028212f0270fb,
0x10000000000002af0000000000000002ae00000000000000000021e2a12a32a52a70000002ad0000000000000000002982ac00000000000029929a29b2a600027100000010016d1610000000be0000001a80000000000db0c700017400000033325f1dc00000000008e0000001ef0f41ed0000000001cf0000001521321570000000000a729e0000c10740e9000000079,
0x10000000002ec1c72db2290d617714c13f18816300000000000023123022f18a22d22c2241bf2230592220e62210a52c60002c51bc2c401700818202c01608414329d14a0010182ab2aa2a900000029c2be2bd2bc00000029f01e00200600000021f00c0040090000001bd00e0030100002da08c2a82b20000000000000000000000002b10000000000000002b0000000,
0x12810000000000002bf14d18b0000000000000000000000000000a91c01852c32c22c12c00001dd0000000000003340000000000000000000000000002ba2b80002b70000000000000000000000002f91d21ca1c92dc2271e51e32511d61c32331c81d52cb00023b2ca23a2c92c80000000000000000002f50d505c1c618c03f0c90f00ef20419712c1df24a2f8000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027522b00000000000000000000000000000000000000000022a0000000000000000000000002ce0000002cd00000001c0931a731f09a0a203b0ea0260760000001511d823e1d303e03d00025306f09f1760770f80003590af08809e0b8000323347000,
0x10000000000000000000000000000000000000000000000000000003220000000000000000000000000000000de0f50f60000000000000000000003002690000000000000000000000000000000003043030000000000000000000002ff26c00000000032f0000000000000000000001ac0000000000000000000002f733524900000000035c000000000000000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000028f24000000000000000000000000000000000000000000000000000000000000000000000000000000000023f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x111c34e34d2410000000000000000000002181b41b30000000000000000000000000000000000000000000000000002901bb190000000000]

noncomputable def kk0 : List ℕ := PEqualNP.Library.LRAT.unpack 12 kw0

def pw0 : List ℕ := [
0x122001700014929b0006574d82a22b12980003292982b02980003262a12af2980003252a02ae29800032329f2ad29800032129e21d29800031f21d2ac29800031c29d2ab29800031a29c2aa29700025129b2a929700017929a2a82970000972992a72970005202982a62a521f2a408b2a32a20171bc2a12a000021e29f21d14929e29d29c29b29a29929829700067b297,
0x11be04702403d03c0a601808c2ba1bd2a42a30ff2a22200a42210e50172220580002231be14929a21d29929c29b29800065714904708e03c08d01808c2b92b81be0580e50a40170001490ff2a22a329a29f29929c2972980006572452a40780a501804708c2b72b62b51be0580e50a40170001490ff2a229d29929a29c2972980006572432a31bd2b42b32b2223222221,
0x12a30131000a912005901b2270780420a60a81be21d1bd29729d0001771472a20382261c22ca2c92c82c714922000021f07429b0131850d322508f01b1c108d0d20bd0a81be2a11bd29729f0002211772230a72241c02c62c52c42c30170002210006334b42221bd1bf1842c22c12c02bf2be29b29714900024e1bd2bd14900022b2212bc1490001532202bb149000073,
0x10330112cf1892ce00f0020005ea2931b50de0082a701122c22b0020005ea1b30de00822b22b05a1c42cd2cc18801122a22900e22814b18700200d0030170005ea2911dc1d72a60192cb18607009100046c2991de2a50130901000321c301b0420a60d20bd0a81be2a11bd29721d00017714b2a401309014a02e07901b1c108d0d20bd0a81be2a11bd29729f000177149,
0x12282261512ad1030bf0130a71232321221c710208f1be2211490004af3052f62d329822614d0742ac00e1011210be00c2310d51c61862d500800300060e2bc2b61db02c2ab0210d405b1c518b18a01d00000060e24a22620217214e2aa2d42d305a0332a722b1c40e618804c00f00d2a80005ea29329128f0db2a923005a2d222f22e2d100d0005ea2930df2a82d022d,
0x112a1282b000e14b18700300060e1d71040fe22c0191c62da22800b00060e1dc10522823423305a0331891ca1cb00f00d22c2d92d810400028b0dd0081ca03314d1ca14f1cb2af00029828b0e00080062af01118c14e14d0331ca2ae00029828b0e00dc0080062af0112d72d60003630e00dc2ae14c2ad0006324af24c2282261742ad0a71c91c810208f2211490004af,
0x10e723810518d10012529a29929e1bd0004ad4a83d53d224c22817615009206f0512b101323701a1be0004a63ce2f70741c90a71d11c91c82db22114900022821e1511c80a71d11c91c814c2b129b15001b2230a81bf2211492971bd0006322d82d31772230132361031d00bf01b05c1241cf1ce0a81be29e1bd29729c0002d82d32291772b10061cd2351cc0003ab12c,
0x10004cd1730992b20470a40e501729a00060f17617416e16c16a2b10470a40e501700014c1d203d03c0920180c02e323c2e205d23b1261d607c1850a91070132b12e108c07b1c90aa10612005907a0381d51d423a23922508f2e01d32df0d61c829b29a29921d1bd1be29c2201490002d32282211760740512250470a40e501700014c1d203d03c0920181512de2dd2dc,
0x12b400c1d812710a0ac0002b32b00ff02c02a2b30280ab0e810905d1200181d21260a90592a21510e709310621d1bd29e2990002fb2291751470712b20040c10481082b000624018f23f23e06607a2e90010006322d82d322814705023c2e81501520472b32b20a51d203d07823c2e729a29d0004cd1760991d22e623d2e507829d0004cd1710992b32e41d718e07829d,
0x10181d21260a90592a21510e70931061da1542ec1bd2a029e29929d2a129c29700060e2b02291751721470710512b200e2b52b32b422800800300060e2ba2b92b32b002c2b722800e2b52b42b31531d92420e900800300060e3b63b53af2b012b0512b62282eb00060e10502c22800c0c21d80940c30002ba2b310302c02a2b500c0c22ea0712410002ba2b910102c02a,
0x108d0781240180730242ef07a0591202a21be1bd29a29f29d29c29921d0003f72b11741470922380180730ea0280920390c507d05e07229921d29d0001751230512b800e1dd19519415707f2b719304e0960c72ee0d81920d72ed1910ae04d0ec0062b605e06807c2b22aa2430951dc0010580031900eb00a07e0220090c607d0c50390ea0671290ad1561551280c41db,
0x100000060e2021fd1dd1280ff0502bd0040972f515a2470002de2d91ff05004e2bc0212f40d405b1c518b01d00063212b0502bb2f30040c71590210ec03e0c80ef0ee00501d0006322d22af28b1290502ba01309305f01a10605907a1be0002fc2f92f71472b900c0ed0431581570002b42af0ff02c02a23d0131002462382452f22f123d2442f00a904712608e18e1d2,
0x101205f0130d909801a0050010001270ac10b0801572b92201be00060e3ce3033002fc2f92f72af1dd0ff0700292bd0212be2bd01d2bf00000060e2dd2d92d228b2021fe1dd1280ff0500292bd00612b2492f70012bb0006321fb1280502bf00615506719815b00412a1972f60050012bb00000060e2dd2d92d228b2022011dd1280ff0500292be0062481961de0012bb,
0x12342fa2f900043b1b823401112d09a04412c06000029728d0e00092c101112d09a04412c0602af10c0c90380811e41e32be2201490003d13042bd29728b22714a1481460e007406f0062c00381e22322be22014900022514a1481460742321c82f829b1490001510742be00607d15506724b19815b0041e11992bd2bc2bb2ba15e1e024a1df09906603803202e15d15c,
0x12c80210d80b112f15f1e90b012e0002e02d62bd28f20404d2c71e82b02fb0480002d52d328c12c12a04b2c60381e61e71e51540932200003002fc2b515014c1460712c50932bd15c03f00060e3033002fc2f92f72af1dd0ff0750292c40381e61e51540930132be2201be0003002fc14e14c14607406e2c301304909b0af10c03a1be0002fa2f928f28c14d0092c205a,
0x11730ff02c2332332ae0331ca2fc00043a28b0e00080061ca00602908407d19a0220c50eb0252c82c706824c05d0e809c0141ea16103004c01109a04406000101d00208303504a07b08c10d12510513002f0340820da03b0810690f01600201bd21d2982a129d29c0006322bd2af29728c2291dd17314f09306f0290092c72c60042bb0050010006322d52d328c05004c,
0x122814f23d0a72c72c00f20d603823209b04a0f10ca0132bd2c52c205d0e80141ea16103004c01109a0442c10601ca2be29b2c42342b910f00d00200f2fd1da10b0830f00e708202c10507b1db0191601560da0c613008c24f19b1eb02001824e08004f13100c06104323d16212110e24d15700800b00012401e2212201be1bd21d2a029829e2a129d29c29900060e3f3,
0x11951940003871061040fe2c42321641632510a70450f20d60131c901a2c02bd29b2211be0003043032f92f72bd22814e0742bd0a71c71d40382320f10ca07a29b2be2211492200003cf22822614e0742c02c000200f06b0b20160380f10ca07a05009b01a01306a1e32be2201be0003043032f92f72bd22714e0742bd1e403f0a70981e22501d51c21492210002f72af,
0x12bb2ba1df1331e009906603803202e15c07403a01203f00500101d0001ca23400d00200f0830c207122000060e3032fc2fa2f72af28b1dd14e1461010750292ba02119709613212a0970002de2d22bb28b2041fe1fa04d2ca00607215506711019815b0002dd2d92d712c12a12804b2c903803202e03a2520122bd23d2200003043032f92f72bd2af2281460092c700e,
0x112c1351670b30ea1341ca23400d00200f0831be22029d1bd29c29e21d2982a100060e2af28b1dd17314e1010930292ba01304501a1640f11be0003042f714b0742cb1ec01c16623104025306d02d19c01106c0300af0490130500b20020830820da29f1bd1be2a10002fa2961dd17314d0da0930740290092310212fe0961651de08400607206711015b0042ca2bf2bc,
0x12332280031be1bd29e2982a129d29c29921d00060e3f317310102c2ba00602908407d19a0220c50eb0250002df2d52d32af12c0510092ce2cc0042bb0050010006322df2d329605004c2cd1682b01ed0480002df2d329612c12a04b2cc01304901a1110ca0382cb2312be2ba0820da0f016002004f10105d0e801419e0b42b90e71560610ed19d10513007b08c2c112d,
0x106909806a1be0004b53042f72bd2af14f2c703e0060211a11a01080b112f15f1e90260c112e2cd2bb2ce19f03b02f10d03518d08103412504a01304503f1e70690982ba2c72c11352b91670e70f00821050b307b1561600da1300ea08c01807302006101404f0ed19e10119d0b413400101d0001241ca23400d00200f08310b01919b1eb22c00b08000c04300801e2c4,
0x114b0920752ae0381e00322200003da2df14e14c1481461e02ae1cb0003630e01cb00630330200060e20212c12a1281261032d31ec01801c1d71ee29f2990004d32b724a1732d20063013000003b812c12a1281262d10212ff01d19600000060e2021fe1fa1dd12a1271030292d00380b20ca07a05001a0132cb2be2201be0003043032f729614e0740702cf01308103f,
0x10002f909912600e0b42570ac1f13081380750002b92b32b110602d0092d700e1f013410e3071120752b700300060e2ba2b92b32b00092d60111043061692561371ef1363050003d93d336f14d0092d501324c0491be0004ab3d32fa07424c01119c06c04c00202d0300a43042550730f329f21d0001710950092d40180c01d205d1260742542a41c31a229921d1bd000,
0x129900028d1710980092270111361042a816a1690021a513a25a0830191f61f51f42591f300c1d81621a410a00e2b52b42282d72d600800300b00060e2ba2b92b72b30091d81f21502580471c11d60a50780240a608e08d29a1bd29f21d29d0002fe1721700991c11a31501390470d223b0bd08e08d29a1bd29f2a100030317217016e16a0991d21d22271260781bd29d,
0x123022f22e00d0005ea0df00822e03331125c1361880002972900db0080062da0462c916b0002dd2db2d92d729212c12a04b2d92271ca31025b0ea07e00f00223400d0a429d29c0001710980932270180f307e30f30e29929f29c00016f0982d801813107e30d30c29929e29c00016b0982d701807307e30b30a29921d29c00016d09823b3090c62c10180022d40a42a1,
0x10a422f2990001710a403331d25f04419c0112a931c31b31a2440bd08d1ce0a601807e25b22e1ca00f00223400d0a422f2a129f29e21d29929c0001710080a416e16d03305a31918914f10401118822b22e3183173162552d416c25e13107300f00200d0a42982a029e21d00017109522f05a31531431331203325c25d18800f00d22b22e0005ea2942900db00818805a,
0x110602d00925500c1f704313b2c400e2332ba2280080030e51700002b62af17302c2440061530b708709d05e16f0cb0b60004832d62b212c1280512410130db04002a1660620b52d20861be1bd0002b724a22920317314f07404d23000e2410c30ac31f0851380750002b82b22b110602d00922f0380b21a205009b2200003032f929615014e14814606f22701822731e,
0x12f728a22822622214e0742d403806b1711a201a05009b11101324c2be07b08c1051300820da07c2201be1bd2a129d29c0004ab2fa28a14e09307422d01119c22d00036b0e00de19c0180c607302c0140410850940c31a62992a121d00017310302d25c0180c60f302c01c0410510711f81a62992a129f00017310102d25b00e0710c30ac0410851380750002bb2b22b1,
0x100063248e3b612910505002d2dc02103e32100604e26032007217211000101d2bb00000060e2d72b21dd12612410505004b2ba17200404e0cc0f40840052bb00000060e2de2d72b212510505022625b2ba00060e3f31731011c81c822614c14900063224c22817414c0180c60f300901f0220521130842992a129f0001751250980512db0a71f90d61c92c029b221000,
0x13251d72651c108d1660a429f1bd0004d20991d711226122800060e2ba29610526105a2622640004461b81b226205a2643242633230002962921b81b200526326326203305a25f2a700f00d22b19c22e0020005ea29629300825f04e0dc0f50720062dc0970042ba0290050013222282bb00000060e3b62de2d72b21241050502ba11209626102104d03e0ee01d13215a,
0x125c2441c801e00301407301c0f329f21d00060e3f31730950092dc05a16d1fa16e14e0110440f603326326222b25f22e00f00200d0005ea2982960082a701113632932816a32700029628c0e000923f0041ed2b813c0002df17512304e04c1ed0041ed2b813c0260062d123f23e18f0050010006322e02df22817515014712a23e0133260501be0004b23da303074264,
0x102100500101d0006322d62d32022001fc1fa04a2df06c19c03002d0af06d04904000201605d0c01661ee1bd29f21d00014d0950710092de03e0060211140eb1cd2351cc0880b60cb16f04826600101d0006322d32ae04b2351d81fd1fc2651fb0bd17308d0a62a12a029f21d00060e17309900926502f14c2641a30821bd0006324d73da2de1740742dd10a00e075085,
0x10f72e12e007c07b0f00e705d1740ff1510c001807e01e2652201bd29c29829e21d29900060e4ad4ab2ae29122622222021e1730510092e203805307a01a1110132cb24c2be07c2201be0004ab3042fa2f72ae14c0742e118d0131fe03a1be0004ad2fc29114d0700092e005e0722bf00618b0ee12b2490010006322d61fb24913d00605e0b709d0040272b005b0c80b6,
0x123b0a80c012605d11507c21d0a429a2992971bd0004ab4a92d71720712e50090471a70182d82d723b0a808c0821c107b0340d301a0a429a2a12992971bd29c0004b24ae3ce2de17206f2e40472d82d723b1c10d301310324532a1841dc0a429a1be1bd2970004ae4a72ae24b17207424503809917507606e0f722000022622222021e14c0750512e303809917507606e,
0x10dd05b00000060e2bc2bb2b62b42b22962021ff12702c19e01926817600b05b00000060e2021ff1da1d61271032e900c32b0ed10e1580002bb2b40ff02c02a2e826713400c00e19e0c310a00800300060e38b2b22b110402c2e72e303a00022622222021e0750510092e60532e42aa0132450891be00060e4b24ae4a72de2ae2021720740702450280e80470182d82d7,
0x112705100919e10a00e08525c25b19e06004401104c0300af2e124c07b02001c06105d01402c17416c0f31310c00731a732c17801808217707e1400342e201e2650132450030dd05b0000220292e60890f20d61a81bd29c29829f29e21d2a12991be00060e4b44b24ae4ad4ab4a72ae2021ff12707005100919e13f10f00c01919e13e0b400e2e922c2e82ab00800300b,
0x10280472d82d723b0a82992a121d0a429a2971bd0002de2d71720982652e90d500e22c2332550140e805d07c0132e60341a908202c0b30da0c60ea0182dc1c81702650030dd05b00021d1bd1be2a129d29900060e4b24ab2af22222021e2021ff17312705100924501807e0c001e12605d2e511507c19e29929c21d1bd00060e4b44b24ae4ad4ab4a94a72d72ae2021ff,
0x10082e31f90d909e03f2e301307c0341a905d08202c07b0e80da0c608c0180731a80d60f21be1bd21d2a129c2990004b24ab4a73f717309805124524519e1a80d60f22e602202900060e4b44b24ae4ad4ab4a94a72d72021ff12705100919e01b0130470d308e0240a51c109208d0a60782652e51be0a429a29f21d29d0004ae4ab4a92de2d71720512e60180c6073009,
0x100060e2292022001fc1fa05104a19e1ca23406b00d00221f01a0160af0132e124c07c07b0f005d1740ff0c01be1bd29c29821d0004ab3f22ae09507400821f2e90d500e22c2332ea0142451c81240030dd05b00029c00060e4b24ab4a73f32021ff17312705124510a00e08525c0002b217310610410002d2ea2a726932d09e0162e30004b44b222622222021e075051,
0x102d1a81382330ac00e0b31c80ea07e00329d29c00060e1731041020931a62b71fd1fc1fb18e1a60bd1730a60782a12a021d29d00060e17309918e2b71fd1fc1fb18e1a60bd1730a607801821f2e308917007e24519e2e60ce02f06319f0951160222001291ff0680f20d61a81a10290cd0671792df0bf0060f80b709d2b00c805b02101d0010002a12a021d29d29929c,
0x122c1c807606e0f701304a07b17401e2ab2441a807c26a02001c05d01416c0f30c00730181a618e00300b0f405b0001be1bd29c29829f21d29900060e4ab4a62df22021e2021ff1731251021fb1e01220122a50820be1a700c02c0ed2e812115800800b06113102016c0cf0f00ff1bd2a129829e00060e2df17314e1481460ff09507502c1c82ea25b0002b2173106104,
0x100060e4b54ab4a83da3d93d338e2b724a20217212a0ff25925f13a1a50830191f526c1f41f325916200c1121d80de03605400800b11810a10e00060e3da3d93d338e2b714f0ff10a00e1f81a400038f1061041022452aa03111700060e4af3d72b624a2021721fd01807e07300a0280472d82d723b0a829929c21d0a429a2971bd0002d72d21720981fc01913e26b00e,
0x101b1841850471d213908e0240a51c12700bd17308d0a60781fc1fb10d1410f426f0060720dc0ab00326e2602d303b12e12f0350270b62b00c805b00100032f09f09715a08f02a0620551be2970a429a2982a12a029f21d29d00060e4ab2292021ff12604d1fb01932e13e00c00800b26b05b00000060e2021ff1d612510102c02625b2b311920126a26d18a10a121008,
0x11d61bd0004d32fe1be0e71bd0004d02fd0e705d1bd0004ce2fb05d1051bd0004cd2f810507b1bd0004cb2f607b0a722100022822622422222021e0a704729a0a400017617417216e16c16a04703822000015014e14c14a1481460380182990000980940920180131be00007407006e0132aa0a026d11925b10100e22c2591182451fd27114a1001aa123013042056202,
0x14cf0950c007321d0003f70950730e821d0004cf3f70930e807829d0003f509907833129d0004cc3f40951fd13029d0004cc0931300ea29d0003f40930ea12429c0003f309912417429c0004ca3f209517408c29c0004ca09308c07e29c0003f209307e0f01bd0004d83050f03301bd0004d93041da0821bd0004d73020821da1bd0004d43011d61661bd0004d22ff166,
0x10da2a10004d60930da0c62a10003fe0930c61732a00003fc0991733322a00004d509522025e2a00003fd09521d1db2a00004d53fd0931db08d29f0003fa09908d1ee29f0004d30951ee0f329f0003fb0950f31ec29f0004d33fb0931ec1ce29e0003f80991ce15129e0004d109515113129e0003f909513115629e0004d13f90931560a621d0003f60990a60c021d000,
0x11511491e414900022714f0741e41e214900022514f1e225014900022314f2501d514900022114f1d51c214900021f14f1c21c714900022314d1c71d414900022114d1d423a14900022114b23a2391490002211490742392702980004000992210ff2980004d90950ff16c29800040109516c1602980004d94010931600bd2a10003ff0990bd1a72a10004d63fe0951a7,
0x10241520a512608d0a60781d20004aa4a92d92d52d217225901807e13100a0ad0472d82d723b0a80002d92d21720981d20f301801c1a618e00060e2b71731041021c11c10a40002fe1720990a41d20a400030317216e16a0991bd0a81bd2970001770980a81bf29700024d1771bf18429700024b1771841dc29700024b1751dc33329700024b1730981d11d1149000227,
0x117a0751421a604105125c24402c01e0c607e00060e2b617309325914c3350ad1511310006322d92280951fb0700be01900c2ab0ed02006116216c1310510181c11a618e25933412115809500e2450c10d11ab0f510807d0060df0d00681fb2d302720300419e00800300b0050b62b00c805b02101d00100000060e2292022001fc1fa04a19e0f901304201b04711508e,
0x115a2b00c805b00119e25b02101d00000060e2022001fc1fa12604a1d233614c1051521260780006322d522809925e1bf14c04713908e0240a518e0bd08d0a60781fc1fb0d00c102709700409d1a00df00500000060e48f4823aa2281fc12510410204a1fc2591c10181fc00060e2d72d21041020980941fc0060dd0f40f50010c805b00000060e2021ff10525b25f204,
0x103803a17500022215014e14814607500925b0740541e40002fa2b222714f1fc2d000c0192e90430d525c17614b19501e1a600800b07e00060e2021fa17312a1271040931d22e90d525c14b1a60182651fb25e12902205e1ff20302906713d1791d225b19e02101d00000060e2022001fc1fa04a19e2591c10181d225e1fb0d10c10270040b710807d0061fc2d30050b6,
0x10182d82d723b0030051bf2b003e0d400100000060e3b924d2011740980920502651e003a0122602271051300820da0090c60003042fe29620117515014e14814609304d0092600e805d0280490b00af0d803006c19c02d06d0380402cb01300202b07b08c0003042fe20117515014e14814609307406e04d0092600a71e22501c22aa00060e24a22822622020217225e,
0x111306717d0521290b700800300b00102b0d401407306113102016c1f21ee2050ff2493370c000000060e2d824d20117309505127004120422800060e2bb29710526d2d126503e0010d400026a1bf00060e24d20117412609205026b04708e0240a518e08d0a607800060e17617409926a17c17b1a824401e1741ac11a0fa04800402620502001c0140ff16c0f3073047,
0x12052052721502210004d817509915020226a22126b00060e3041741722700472d82d723b0a800017417209826b2c41570003871061041572d11a10003b812c12a1281a12652701fb0470182d82d723b26a1bf14c00000060e2282011740922651a126b26500060e24d20117409809205026500e2071010be00c2e81a826d02c1a71a302220604d2a525f0fb046025006,
0x100f10b20808301919b00046d45f1de1d81d619b01118c14f14e0e01ca23400d00200f10b20808301919b08013e00c0410430770881ab1432bb0271ed2b813c1cc00800b00500000a07e0090c619407118700060e46d1751231010931cc01913a1f627303603806f02e0320003da3932971de1d81d615014602729709e17e1e01a903602e0003da2df2bb296227146075,
0x113418704f1010c20710ed19d29923500a07e00008019400060e45e3042001d817510410109304d0291871e003602e0120132c520909b15e0003d03033002fc2f92df2d52bb2b528d14629a19e0880cb16f00060e4832ae20004a2991a11160ae0002e120012c12a0512982b03380003ab28a12c12a14f01114f14e0003700e00de14e01118c14f14e0e01ca23400d002,
0x103f0003032fe2f92f72d307502d29c0a71c00e102a0b906a0570003042fe2db2b722421e07129a2980e90002e120012c05102d19405702a2cf2bd19005f29a1d61661db2c11ec2b90c41e801f0e72761410b81562751af1440ad33b16702d1ae1ca33a33919c1ad23401927419e00d00200f20a0ef0ee01514f2b011402700b00107b08c0390ea1051300090c60820da,
0x10532a10003043032f92f72e12bd2ae29628b0742c50690450380130d901a2be2cb29d2510003ce3042f72bd28b0742a12772981160002e12bd20012c0512a014f1140003ab2ae28a12c29f19e0cb16f00060e48320220004a29e01304501a25107a0003042f714707425101304501a1630ca0003042f714907429d25f0a206f03a01603805903202e06601005f0120a1,
0x114d0092c501306a09b03b10c0382bd2c10532c52a125129d2cb2be1e81ca23419e00d00200f0ef0ee01514f2b002700429923504315722811933c00300529800100000060e3043032f92f72e12df2d52d32bd20012a0272a12c11e81681411431af0770a303603805903202e06603a05f01203f0020150003032f92f72df2d52d320312907504d0091e806a03b2cf2bd,
0x107502d0080062d103803202e0d90660120a103f2d00003043032fa2f92f72e12d72d32b32af28b14602d2d024c06809c23d2d00003043032fa2f92f72e12d72b32af28b1460742d00a71b003b07c06a2cf2c51ca23400d00200f1c71d401603829b2be23229d2cb0003043032fa2f92f72e12b328b14e1460742d004c01103009a0442c20602c10020160002fa2f9297,
0x10281ae0b01ad17f00a07e07b08c1051300820da0f01600230002e12b52b32af20317509304d02d22d0a71c71b00681d303823222d29d2cb2be29b2d107b08c1051300820da0ba1cb00208b2780003042fa2d72d32b328a14e14609302d22d01104c0440e60f603326313706f06d03833d03202e06607429c01203f00226222b22e00d08b0003032fa2f92f72d314e146,
0x11661ec01f06208600a07e07b08c1051300820da0003042b72af20317509304d02d29a0db02a0b523d0002fe2f72db2b72af14f06f2d025f20407514217a24500039238f10610202d2040210b60cb0e233e2661b10bb0002e12df2d32bc20420004b26619e0ef0ee2b002729e00100000060e2d320220012a04d04a29e24c06809c23d0a122d2d02b90e705d1560e80ad,
0x101203f00100000a07e0090c60820da2df0f016002310513007b08c00060e2e120017514e0930752e305f2510590003042f92f71472df03806f03202e06601203f29c0003043032f72d329929728a14e1462d101304501a0c906b03829d2cb2be0003042f729928a14e14607429c1ca2342c100d00200f10c06b0162cf0382d009b01a01329a23225129d2cb2be29b29c,
0x11ec1660080030390ea0020160880272b000100000a07e00060e2ff2bb22720317517214d12a1280da09307104d00922f05a3433423413401ef33f15d15c1d60e71db1560c40ad20c0c120b1080060df0d00280e805d0741370cd0e60b804c01f0111b21ec04429e2cd1660f62cc29801003311b0a226309f26225f17e22b22e00d00200f06f09e03a01603803202e066,
0x103b26404506a0b22cf00800300500101d00000a07e0390ea0090c60820da29b2321d41c700201603829d2df1051302be2cb2e307b08c0f016002300060e2e129620017514e0931af1f700c13b04300e0b41572e82e722827a22f2791b00e72e51562010ad1af0c10d01411a00df26f00627520b27620c0c41db1d615420f20e20d0112a80a21071170cd0860b806201f,
0x100f00223400d0005ea3043032f72d329714e14600822f06d04002d01319c09b09a10c0602c10020160002fe2f929714d0740091f71f700c13b04300e0b41572e82e72282551af1411790061081ad17f0df0c11ae0b00d00ad0281560e80e705d0930491fe0af17703017806c19c02d0e106d05704022f0880272b01b313629e00416a2980fc2663442a711b0a72bd0c9,
0x11560770c40ad14320c0c108813c20b1080270062b00cd17f0df1b30b80b00d029e00429824326611b0a72bd03b21006a01f0130281ec09b0e816610c05d1f72c12c522f1af0021c71d401603823229d2cb2be29b2e300800300500101d00000a07e0090c60820da2df0f016002310513007b08c00060e2e120017514e09310805a16d1fa16e03314d2d114e22b1ca22e,
0x107e01d00000060e2e12b720017509307402d19429a05129e2042cd2bb34604119426d2281c600300105301a07b08c08a0500820da26606908101306a03b0a71e41e22501c21d50f01600231080090c600a07e01d00000060e2e12001751050930741af01f0631ec0d31660002ff22917509306f15625700e24e2e800c34527a0b40432112792e71571d60e725526d1db,
0x116c02300800300100000060e2e120017509810805120409419404100c04f1010431571af06908a05308105001a01306a03b0a71e400800307b08c0820da0f01600231c21d52501e210800060e2e120017509307412100e20710112100039410610410129a29e0042bb19400500105301a07b08c26606908101306a03b0a71e41e22501c21d50f01600231080090c600a,
0x11020980930750290ed0060872db0041ed12e26e0b11991b22cc25e11b20109f34717e20906f09e1d40380a30050010001dc0090c606603f07b08c00a07e02e0320120820da05905f10513000060e2e02bd2b117517209809307512100e0ac0940711270c200c2a12bb2a00a30362280a005f0120a10cf1211080f008200910503907b00a1600da0c61300ea08c07e018,
0x109e0050010090c60120820da06603f07b08c23500a07e0006324822ae20017514d0980930751210060872db0042472cc1871ad1b211b27b19b1cc2aa09f0c92a520517e2a706f09e03a0160380360c20ed13e07119d00e3490ac34812700b0050010001dc0090c606603f07b08c00a07e02e0320120820da05905f1051301191010031211a610800060e2bd200175104,
0x116601003103812129923511804300c0ed11900800006603f07b08c00a07e02e0320120820da05905f10513015710124500300060e2bd2001751041020980930750ed0b129e12e00417e00500100010800a07e0090c600060e2bd20017512a09809304a1870290060222db2b80ae0002df20017512c12a09805117e0290060222db0ae0041ed11b02709f29f17e06f0d9,
0x12501d518107b08c0220090c619a0eb00a07e2120c50390ea2bb05829b00017517214f12b0930741210682e50004a92d72291720710ed0e802805d05e0741530540382b505903202e1210ed09905f0120082280e91051300820da1d90220090c629919a0eb00a07e0fa0b134a02105b18b1c501d17d2bb05810818100020017512b09809307505b0521802bb18701f1ec,
0x129910518816d16e05a03318914d01114e22b18822e00d00200f0c91fe20f2de01603804b09c1110451540400930490f01d61660e705d0ff2201ee1510c001818b2b221215318126b0003af3ac22917215012b0980710511541d62111db27c0c41282b60220090c61810003af2b022917512b09307105118b1d62111db27c0c41282b605e0ed0950130a701a1e40531e2,
0x102c00819d25f13a1a501927e1f61f51f41f300c11800800b0170005ea38e2ba2b702c00819d18b0251940260fd0006325ea2e02df2da2ba2991fa12919a0770bb02100403e00501d0ef0c80006322df2ba1fa12905004c19425f04604d0520220005ea2df2da12905100818b10111918800300060e2bd29902d11919b1eb27d00046d45f1de18911934b22800060e2bd,
0x11ca00d00200f06b0161f70382270f10ca17101a0500132be0003032fe2f92f714e0740701ad2da0112a622913a34e28000e09407104100f00200322e26d0170005ea2bb29702d00813a1310ad0181290920003b01750920511a503811b34d34c24000063222815014e12b11b25f1a513a27f27300c0190c20d517609422c2451a419d00800300b2280170005ea2ba2b7,
0x11660961990982d202c0b301e2590c60ea07e0181c50590050010001d118e00702e0320003da3d03ce2031730751c525f23f00204614504d01500607202908411c0d10dc0cc0042bb1720e315e0991331e00381af05401003707404e16601c05d0141ee0f30c007300500100000702e0320590003da3d02031730950751c525f06f0a203a0160003da3d714d0751af234,
0x103202e00300500018e0070003da2031730751c50ba1cb25f00204604d0ec01500607202908411c1590dc0cc00411d2bb1330e30660991e00381af05412001003707404e16601c05d0141ee0f30c007301813010505f1c500500100018e00702e0320003da3ce2031730751c525f23f00204614504d01500607d02908416b24b1650042bb0970e315e0991e00381af010,
0x10da0820121711c500800300b18e0070002031730751c50be00c10113a26d25f0e020614e2a52a80020fb04601500611313d07211c2810dc00411d2bb34f1330e309900800300b00500100000060e49048a4863dd3d73d32bc2bb1510751c60cc0042ba11d2261330e30991e00381a81af05424401003707401e16601c05d0141741ee0f30c007301808c07b03f07a1c5,
0x13d73d32b620317306f1c31fd0b31052822c213512c12d0111041691ca01906b07009101a0be07b00c17404f01e1012ab24422800800300b05d0c002016c01825918e00f00223400d01600060e2b628f17314d0de06f02c1c600c0be2061012a513a26d1220b203a0160381c60790540cf0e201003707404e02c0f002016601c05d0141a70ff16c1ee0f30c00732ae018,
0x120317314e14814606f02d1d32831a114302600048e2e02df2ba12c12804d1cc0261a10042bb24119a0bb02f03b06802a0a70fc0340820c71a707f02c0770811dd0410c91ca20417c07505117b25c1a81c62342a800d00200f1370a20161d303823224c1c300300500100029b2be1c50aa0790b903101407305d0c002016c0f00ff14714606113101825918e0070004ae,
0x12ab2442281d31c30f00200ff16c01803125900800300b18e0072be0aa0790131c50004ae3d72b62031730701c30060e909d0b70870041cc19a0bb02f03b02a0a70fc0340820811a723a16402c0770380412850af20417a28417c14205108517b25c1a800300500100029b2be1c50b905503702016c0f00ff11e04e01407314714606113101825918e0070004ae3d22b6,
0x11b40f308601c1c30db0130400010001d118e0071c50003d72fe20317319b2cd2c12ce2af2a500200f10b19b08313508001916700c0d51761f004322c1a615723322800800300b00100001e07e0b30ea00060e2df2d52d317309304c02c19b02c1a713f08210f2cf06004401104c0302af2a800206b0af0a20160bc0190382a50700912cb01a0be07b00c17404f01e101,
0x101e2622340da0c613008c07e1b622b22e00d00200f01821307514211f1b40f31c11b50b508601c00500100018e0072be1c504b19b25c0002fe2b720317302d1d30060e909d0b70870ae0002001fe1fc1fa12c05102d1c30060e909d0b70870ae2c80d73523511a613835025c19b10d03523002f23d0b60341ad12504a0c70821050b307b01e0da1300ea08c07e01811f,
0x13032fc1470741710fd0261cc03b02f0810341632c30382be00048e3043033002fc2ba29922914e14c14a14612c07404d1db2c303417102f2dd14c00a1a30480bb0820006324d748e3f33aa3002fc14e14c07404b1a303806b07a1c903504814f0042bb1c311104905d0e80140852840e604c06201102a0442d40f60e10b90330572630b61ad26d0c71ca08202c10507b,
0x113223417b28614602c07700d00200f0f00201d60e706104106d0fe0751420ff16c22015113120417a2450180550512590371d325c00300500100018e00729b1c504b19b0002fe20317302d18d0a72243530fc0811db18d0342391631e50042c30381a300500129b2be1710820006324d748e3f33aa3043002fc2ba29929114e14c14a07405018d013050093171106000,
0x116c1310c007305301e0880180552442590370a70b51e41e22501d500800b00500100018e29b1c519b10122818d0030070002fe20317314f07c19c06c02d0301441b72af1a129f1140260d00b80270bc0004822e02da2d62d32ae29812c0e004d19a1cc19a00403b02a0bb06a05702f0132640500a71e408a1e22501d518d17014f07f2bb1dd0821c31ca17c3541471a7,
0x107e01e00500100018e0072be1c504b19b07c0002fe2e02ae29822920317312a04c1d32af2de06b0131c904a00208b0bc0004a62f729814d0950741cc00609d0b70870001fe1fc1fa12c12a1280511a30060fb18017d05209d0b708700419a00208301903b06802a2a507009106a07c0572350be01303500c14711e01a1c92ab04f14604e07b0f002006105d0141740ff,
0x104c1461ea0141610e803005d06c23119c12d02d12c1f706d13503816729d2510f01050b307b2af1601300ea08c10b02001901808004f0d517614b1f00f300c1c101c04324400800b18e2be04b15710122800300208b0bc00060e3d62fe2af29817314e07402c10b0fb1a317d0042350351cc03805514711e29d25103714604e07b0f001c0610141740ff0f3131073018,
0x10891cc06d1c71d403829d25107b0f00610141740ff13107301807e01e10b00208b0bc00500018e00729b2be1c504b19b18d07c0002fe29822920317304c12901a01306b06a0ec03b1a31d300111e04e01407314714606113105503701c0f30eb0042350050000351cc03829d2510f00ff04b2be07b17401807e01e10b07c18d19b18e0071c50002fe29822920317312a,
0x123203829d2510e203707b0f002001c05d1740ff16c0f30c001807e00201e08808310b0bc0192a518607009114607c18d04b19b00b00100018e00729b2be1c50002fe20317307c00c08004301e07e01816c0200be18900800b18e15710122800300060e46d17302c14600c0be04f00046d3952bc02c02a0be17819c17702d2e221f19f06812905e287153146004235035,
0x10882350000070002df2da2d32b62ae2031dd0e009802700910b07714313f16810f06009a19c02d1442b01140b80270010000070880002df2da2d32ae2031dd0e004d02700910b2a706f03a08b0bc0003da29814d0750832590182d21ee16607c1d118e00700020317307c0af24c03006806c19a19c28111c02d0fb0462af2b029f1140270351290a70891cc06d1c71d4,
0x10070002bd20312a09809305004a1470521802bb0006322da2b612b12905a16d1fa16e03314d14e22b22e00200d08b0bc00029800805a1a318018b05200402729f2af10b23508801904307009100c15f1e90be2ab04f0e200800b00500100005503700208b0bc1571012280030070002df2da2d32bc2b629820309802c10b18017e05200410b1970ba00500126b07c1cb,
0x11a102610808814700400300500100a07e0090c626b07c1290000070520003b22da2b620309809304a08822d2860853550c30882450270260750512b01a110b05a03e1ac00300100a07e0090c626b07c0040050e21471290000070002da2b620320109809305004a08800c0800430881571890271191882a52b028803e1870b100800300b00100a07e26b07c004005000,
0x118b02500602b02917e02209d00410b0011ed0050006322df2da2d52d31fc17512a09804c1290460fe00617e0870040b811318208810b12905503700500100000700a07e0390ea0090c626b07c0002da2b62030980930881ca2342c100d00200f0152b014f2c62cc0480002df2d52d312c12a04b10b14307716804106009409a24519c07505102d10b05a0021440fd015,
0x12152581b821415228a0920030050010000071240780a61ce08d1730bd22100020317509914d16504d09625f19d0e014e1192a80020fb0e20150372891b12c92d911d0010000070002e12de2dd2db2d92d720312a04b14b05e1540ed01309515611b2be0c512105b2bb0d412906211f08608801f00903900a1ec0c60ea07e01826b00000707c1ee1660002ff203098143,
0x117304214c1bf0000072be01b04714d03d06507c03c0641660240a61430003b62ff2d72ba2b720312904d1531910dc0e604e04c1f10110b404400e0f610e13b0331121b526326219d25f22b22e00300f00200d0152610070002d72ba2b729620312904d00815303719d11c07f04615725f26123f00204d14501500602908409607d0c70cc0970d112a00414b2bb272139,
0x11430840290003b62ff2d72ba2b720312a04d1532130a200e0380b410e13b0a01f11121b511900300060e3dd3d72ba2b72b329915014a14814602d16d14e0e02a80021220a20160380de1d800060e3dd3d93d72ba2b72b315014a1481460091672d60540de0a30382d528b1aa1000131030950bf0d11591450ec16a23f0ba1531cb00204d0151262a22a32a405c124056,
0x11531b700613707d0380d105409510911501317f0f90d00b00ab0011262a22a32a404214c1bf0000072be01b04714d03d06507c03c0641660240a61430002ff2d620312a12612404d16d2b70de0a303801619d16d05a16728b1aa12314a01311504e0950dc0d107207d0061530011262702a22a32a405617314c1bf0000072be01b04714d03d06507c03c0641660240a6,
0x100200f0250150003052f622912c12a12907405116d28c1680ae00609d13213c00048e3b712c12a12605116814a0310130381152ac0951590d10ec1450e00ba23f14e1cb25f2a800204604d01500618211c11703715316d0290840960cc0970011262702a22a32a405c1242be01b02a14c1bf04703d06507c03c0641660240a600000714d1430002ff2de2db20312a04d,
0x119d22e00d00200f2702a22a32a414c1bf0000072be01b04714d03d0650901bd0240a603c06416614307c05a0005ea3d32ff2ba2b720307104b0080b70060cd09d0b72001b411f00048b2db12c12a12805109d3562231a00f80062b016d13c08728d00411d05500500100063248a3052f62de2db22917712a07404c13c1030130bf1400f80ce14f1161ca0fd23405a00d,
0x11bf05c12401b04703d06503c0641660240a627014d14307c0000070002ff2de2db20312a1281421481831b90de1932b707f0540a30980381570161420032a22a32a405617314c1bf0000072be01b0e405c04714d03d06507c03c0641660240a61240a91261430005eb3d32ff2ba20307104b13701104c0440e60f603326325f06f1370380a02160ce1b10e226211922b,
0x10003712ff2b720312907104b0091761481b91831931671d82a22a32a405617314c1bf0000072be01b04714d03d06507c03c0641660240a61430003dd3d72ff2ba2b72b320307104b00916e1481831b90de1932d60540a30380d90ba1cb0b70021371090a90e40130f90960ab16511002913d00611318216b00409d0050011262a22a32a40561730422be03713c15314c,
0x121307f1121b519d09809603816506f04d25f1760900e40030071bd2a22a32a405c1242be01b04714d03d06507c03c0641660240a614314e2a80020150002ff2de2b729320312907104b10e0ab10917205404e16e2160ce0360b52890380fb0d90e00ba2702a22a32a404214c1bf0000072be01b1cb0020150e405c04714d03d0651240901bd0240a603c06416614307c,
0x12be00060e4b33053023012ff2fb14a1481460741000e014e25f2a80020a212206f0160003dd3da3d714d1421a111616d0003052f62e122912c12a07405111214b1481d00ab0ce3572360f914001310e04616b00416d14203713c15300500127001b05c1240561730421cf1ce14c1bf04703d06507c03c0641660240a600000714d1430002ff2de2db20312a10e2c410e,
0x103c0641660240a614d1430010050000070003d22ff20314f14a16828308728d15a00048e2de2ba12c0511421162bb27710e0a00ce0631231400d309f10004205617301b2a42a32a22701bd14c1bf04703d06507c03c0641660240a600000714d1430002ff20314f06f11910a00e2452b42b511918805a1670de0540a00360310381422711aa10012314a013185008003,
0x114d0741191b10ce0e221606916e0b713705414a00406208603110706310e2bb14207703609001311900500109f10004205617301b2a42a32a22701bd14c1bf04703d06507c03c0641660240a600000714d1430002ff20314f0b717204e0ab09c10900406208603110706310e2bb14207703609001311909f10004205617301b2a42a32a22701bd14c1bf04703d06507c,
0x12280e92bb0d410e0631190380b709f1002be14c04205605c01b2a42a32a21bf04727014d1bd02403d03c1730a612414306506416600800300b00100000707c0002ff2030b708000c1890432a511405a0f80ba0bf0d91030e400800b1cb0020161572280e92bb00000300060e2f622914d12b0710d925f0ba0a206f0d91070900e40130d31cb0020160004ae3022ff2f6,
0x121d01826b0a40b707c0002df2da2d52d32030920510ad2122b600060e3b63b53af3ac12b0511140380e31750100002fe2da22214e14c14814607510e0f101a0380132be0002f714e14c1481460740700e91e01af0760f70100121ad08200910507b0da0c613008c01808f1020f302a01f26b0a40b707c0002db22920314e0700d90be2a52a01220ce1231400130d9101,
0x110e2e402f0ad03900a1fd17410501809b08c1a20f107b0380e90132be10e26b0a40b707c0b90630d900022920314e14c1481460700c106c19c03002d05a0021b71440fd0151a10260d00b800410b2bb0ad00500100000702807302316c01826b0a40b707c0002df2da2d52d32030920ad0ef0061291140c106712805e0c50221a52db2b80010000070280730ad1310c4,
0x10002fe2da22214e14c0751220121af0101ad08210507b0da13008c10e0b70d900022920314e14d07010e07b04a17403500a0ad1230131220ce02316c01826b0a40b707c10e0002da22920314d09207010e1051251fd10d0390002d422917509506f12326905a09e03a0004b414d0751220121af0100130340821a70180c602f00926b0a40b707c0002de22920314d070,
0x11510c00180d92be01004b0400c10a40b707c00022920314e0c115405e0c52bb1290ed06211f09508600903900a0880c60ea07e00000726b0a407c02a0572be0100400b70002292030930710d90c10ca07a13701312210e0b90630d90b700022920314e0700c12e402f0ad00a17412301808c07b01a26b0a40b707c0630003ce2da22920306f1370380e30790aa175010,
0x120314e1481460711061a11b302600417e0d70230c71600890f01c929c06b1ca05a00507b08c10b0390ea11b0c10090c600a07e0180ed2be01004b04026b0a40b707c00100000700f00223400d01600022720314e14d14607100810605a0c92de0381061110450930490f00e705d0ff1510c000015014e14a0950710ed05a0c92de0381061110450930490f00e705d0ff,
0x10ea08c07e0180ed11b2be01004b04000500100000726b0a40b707c0c100020314e0711061600f002325123e0000072be07b08c0090c626b0a40b707c00022820314712a09307410e1a11b302600417e1081920960fc2640b21f71060a71d42320380050b905729b1051300820da10b0390ea11b0c10090c600a07e0180ed2be01004b04026b0a40b707c001000007000,
0x115014e09207410e03806d18f0460060670521a52db2b800111b0c100000710b01f0f301826b0a40b707c04b0003d620315014e09205110e0062db2b800404802600a02317416c01808c07b01a0132b01a101028e1ba0790ca00500126b0a40b707c10611b0c100000700020315014e14910b2db0060041ed0260231600f01a129d28e1ba10610e10b00903907b00a0c6,
0x12b811113710e00126b0a40b707c11b0c10000070002e02d320315014e09207410e0a72171d423203828f0000070c110b29b0aa0b90db0131060b70003d720315014e1290741370040480262b01a10050010006322e02d312a1280501110040480262b01a12170a71c71d423203823c10e04b00500111b10b29b0131061fb0180a40b707c0c10000070003d62e02d3203,
0x104a01a07b17400a10e2490f00280ff07301800500126b0a40b707c11b0c100000710b0131060002e020315014e09207407522a20a19c27d02d28006d00e0db0940710e10411370030070b70751ca23400d00f0020160002bb28b22720314d06f02d07500c04f04310115722800800300060e2bc2af02c0430942450410750510002bb2b610602d0091370670061a52db,
0x10c100020315014e0750670061a52db00100000726b0a40b707c00020312a1281220920511421e01af0120820090da0c60aa0003d717514e14809307510602316c07501810e26b0a40b707c10600020315014e0740751ad08210507b0da13008c0002fe14e09307407010e1a70820090340bb0fc0770750430b10fa0041a31a112a0b60cb06b2170c70380892c02512cb,
0x100000726b0a407c0860310100b707500020312a1280750500c10a00b10cf0fa0f00230ff16c01807e00a04826b0a40b707c0750003b93aa20307504b0c12522be0750c100020314e0751010be26d13a0770b10bb0fa0041421ed0091a70260821a12a50b20121b205a1af09e03a01602303816c2ae0181060aa01007510b11b00800300b00500100000726b0a40b707c,
0x10c100500000726b0a407c06e0860310100b707500022820312a0750500b123d23507b00a08c07e00000726b0a40b707c07500022820309304b11b1e808200910503900a2460da0c61300ea07e05301804305a0f30b10fd01f12e02606200726b0a407c0a10860310100b70750002e020312907504d10b0cf0a00f01471600180f302301f0260620040c12b01a1005001,
0x10c102519d00603602b02901217e0220820090da0c60c12db2b80b100100000726b0a407c0a10310100b707500022820312a0750b10821a701200903618b19d01f0250150f31420180a10310100752b826b0a40b707c00020312a0920750510c106c19c03002d05a0fd0fa1b70b12910a014417f0cf2901fc0f001f05d0280ff0f30c007301811b00410b10800203e015,
0x12b720312a09308609808903f0bf07b00a08c07e0180f301f0630b105b0e103106e01026b0a40b707c07500020307505b10a00e2452b42b508a0c124215d1281fc0741d60c405d22021d0c001805b2bb0d400800300026b0a407c06e2280a10070310100b707500020312b07505b1a70820090120220361d90752bb01805b0d400000726b0a40b707c0002bb20312b075,
0x10a40b707c0000070002d22b620309507707b04a17403500a0ad0b112301808602a0db0130400b526b0a40b707c0a71e405b1e22501c21d50750002b720312a0860820341a702f00926b0a40b707c0a71e405b1e22501c21d50750002de20309506f0b112900903900a0c60ea07e00000726b0a407c11f06202a0db0130400b50b70a71e405b1e22501c21d5075086000,
0x105503705d0c002316c0f00ff24902807326b0a40b707c0000070770860002de20312a0950962040c30410850510002bb2b62b210602d0c10822641a702f0090bb0041c308a0771ac04117c20400e0c31f81a408505117b0430e206909c12a0cb0450490c701305304a1c907b17403500a0030050010a71e405b1e22501c21d507505503705d0c00f00ff24902807326b,
0x12501c21d507508600020312a09504e0460fe1a305217e00105503724902807300000711e04e09c0490131230ad09607708808601f0f30a71e41e22501c21d526b0a40b707c05b05d0c007500020312a09505104e0fb17d1a32a50040be2351010432280c109711e09604e08a06909c2640450490820131a70b102f00900800300b0050010a71e405b1e22501c21d5075,
0x107500020312a0370d70ec1a317e0eb00100000705503708600a07e0090c626b16f0cb0c705301a07b08c0130d901804e0a40b707c0a71e41e22501c21d505b07500020312a0510770430c123519400411104e1e119919006909c2100450491050131fd12310d0390ad0960770882490f002301f05d0280ff16c0f30c007300300500000726b0a40b707c0a71e405b1e2,
0x107316c00101d0070370006321fe17509505004d04e2bb00035818100700012b0371140220c50b112301312805e0930c40e70281e721d1510732870181a51212bb0370a71e405b1e22501d51c207526b0a40b707c00000700020300720409404105104314707708a05305001a11d01308207b0880d90da08c01804e0370860030070a40b707c0a71e405b1e22501c21d5,
0x11731020e002c07706c19c03002d05a2a50be1a81010f40060720d80dc00800300b00202b07503700700060e4862bc2b229220117312c12812604d07506c19c03002d05a2a50be1a81010f50060df0d80d00b000800300b00202b03700700060e2d62bc2b229220117312c12812604d07502103e0ef01d0070006321fe1fa12905005b03e0211a111e0260b0249023028,
0x135b2481621a810100e0f51ab0061de19e0752d305b00105500800300b03700700063260e48a2bc2b62b42b21fa17312605004d04a07517a0511a80772930750020fe02b0032d303700700060e48a2bc2b62b42b220117312c12812604d07535a35915817700e1780b419c29202d16100c05a01904f2a50700911012ab14622800800300b00060e2bc2b62b42b229228f,
0x11a81010210cc0dd19612b02907505505d0c00e71510f00ff00800300b01407306113101c0f302016c01d00400500000703700060e48a22922622021e17309507005004a06107502001c06101426b2b104e0cd0550b806200421e35c0a823b2d72d80731310f316c0002da09809505004a04e2bf0ee07500063260e48a2bc2b62b42b217312605004d04a0750700190be,
0x112c12d00e0110b41042921691610e715100202b00c04f0190700912ab05a2a50be10102016c00800b07b17401e2441a801407300301c0f300060e3ac2df28f2292262202011731041020de09507004d0751e00120f706e0760822e11a72e002c19f06813f1ae0b010f35d0d806017703009a17806c19c07b02d17405a01901e00c2a50700910022ab24404f0be0fe02b,
0x106020e04420d01104c03007513b35f07b25317435e05a01901e00c2a50700912ab24404f0be1a81010cc0dd0291790e71510f00ff00800300b01407301c0f324f21d02016c0022a802b03700700060e4b529322922622020117312709507004d0751e001209e0762cf0003043032f72df29622422014e1460700771c806e0760132b91251051fd0b310d282141135218,
0x100700009809505004a04e06625b03f0f707607701a0f20bf12a07b1971741700ba2dc0f00ff10208f0571661ee11701c0f31cb00202b00060e4af29322920117309504d00906606d0db03825129d0132cb2be0570004af3042fe2f729314e07407701a01305306e0002f72ae22614f07001a01a01305306e0772b91051fd0b32670821341a700e02c24d13f36110f360,
0x100223400d00301702b0070370004af3aa2fe2e122620117209809307004d0752d31a61d200100000703700060e1fa17312810409306614613a2a525f05a00b0170005ea2bb2931730080610060f40f51a81462a505a06607503b0261a103e1b619e11f1b406111705708f10202a00414c00100501c01400000b00326b2b101f1f204e1661ee0f30730a823b2d72d8037,
0x10f706e07601001304a0352ad00a11a29e00400500007e07b08c1051300820da10208f00703700060e4af2fe22620009307005004a0770060f40f50dd0660750262bf2b01a100403e00100500001702b01804e0370070004af2fe22620109807005004a07513708a0432d00501ca2c70130d70f001a06e03b06302716018a25e00a0231dc26b07e07b08c0820da08f00f,
0x10003893862fe2ae22722017509307002a0260880060f40f50dd00100003700700060e12810508621903501e14c26b00a11a29e07707e08c00400500007c01804e2d82d723b0a80370070004af2fe20009807005004a0771e00120f707600910e0162b11bb0170c60820da10208f00060f4af2fe17616e16c16a09307007c36219e1e113215e0970381e01af03201205f,
0x123b2d72d807e07b08c10513001804e0370004af2fe09807005004a07500e0940710c20ac00c08807f1570360120820da10607601001304a08907b08c0002fe2ae22722017510610409307002a02608807625b10e03f0f221907b08c1490002fe2af22722014609307000903f03f0981e40002f72af22714f03f0a310605f07601012701300c04a07f08907b08c105130,
0x103f03f0890d60760e10004ae2fe2df28b22714609307000903f1e003107901201009e01329504a07b08c0820da0004a62fe2df2b628b14609307007601920a0d518936327e24529427f1180880a01060cf07601001304a07f08903f2df1ca0f00d716002702300a26b0661570860262342b01a12bf11700d00200f03e07502b07700400100500000b00300807c08f0a8,
0x105004a03f10607901010e1bb29e00400500a05807e0370070002fe20017509307005004a07600e0710ac0411382d30430cd08a1902c70b805009b03b02a01323d01a06e18a03f2df1ca0f00d716002702300900a1dc26b0660260862b01a12bf00403e00100500000323401700d00200f02b07e0c607b08c1051300820da01804e0750070370002fe20109807005004a,
0x10a101205f06e1051300820da0005ea3042fa29814f1061041020df09307502a06e1e002e03a0122cf0820da2df10513007b08c0003042df29614e09307000907601c25926b2b10a823b2d72d80003fa1740980930751af12201206e01001304a03502a14c11a29e0040e100525900026b2b107603f0b90750a823b2d72d807b08c0820da01804e0370070002fe098070,
0x10751ec16603f07e01804e00703700009807005004a03f1560a70131e406e1e22501d51c207605d0e80280b00d80e006003018c09a06c19c02d0f01ca1600d70230272342d31110862b000d00200f0fe03e02b29e00300800a07e0090c60010620cd0b800400505801f1ec16600703700060e2ff17509307005004a06e29400c2080c227407100e2b30a00360a31fc0cf,
0x120117515014e14d14809307404d0090760660862bf0ec06b0380b50403640f10ca07a1662371ec25903507526b14c15900a11a07e07b08c00000060e2d209809307105004d06e0210b60cb0272b000401d0010052bf00a05802b0152b10170a823b2d72d807e01804e00703700060f09805004a0550cb0270212b02bf02b01501706e05506200401d00100501f00a058,
0x102908407d0cc0d11391520780bd03700017512c12809904d03b0e805d0280490b00af0d803006c19c02d0fe06201f1ec1660760381e425e03b1c03650cf16416306a0452df0f01601ca0231dc0d726b0270662342b01110862bf00d00200f03e02b29e06e00400100500005503f10507b13008c01804e03700700009805004a0271f72602df10513007b08c0003042fe,
0x11bd00100518e0001730a50780240a608e08d1be1d702700700060e05004a03b2bf0ee0006321fb05003f01113610416a16925f2a82931b60dc11c0ab0630f90d30131150950d118207207d00602908428c0cc09709f10004205601b2a42a32a226504727003b00203e02b17312607e12408e08d1be1d70010001bd18e0a50780240a603700060e20109905004d03e006,
0x100400703700060f0500272c90012151b821405803e1731ce0a601501703700060f09904b0270042ca2bc03f01d0051391b828a05803e27808b3680171bc03b0bd1ce12402700005004a0042be03801b2a42a32382b107e1240a50780240a608e08d1bb3671bc01601700060f17409903e10009f04205601b2a42a32a214c04727036603b0970ef13219e03f03e082004,
0x114814609505000904e0431370690b50450400530131c904a03525e1e41d503b0040030271dc1661ee0f00ff07b17400a0070003032d22bb20117517214a09507405000904e2960392181fd2c11052cf1ad0ed1661ee0f00ff00202b2be0003032f720117514e14a09507404b00903b02112f15f0fa02316c01807e00a0482b01a103f01d00105826b02702b0150e5017,
0x10091a708203b03804323225129d2be00402705d0c01661ee00202b05507b1740f00ff07e00a0002d220117510409507405000903b0c32450850510430690b509c0450400490530131c904a0350a71e42501d500329b00060e3042fe2fa2f72d222414f1040740432cb2ae0003042f714b0920550380360e303a01201004e01f0f31661ee0003032d22bb20117517214a,
0x105000a0060df0cd2912900d80fe03002d04c19c01109a0440601921ed0bb0091a708204e1670200310540a00380e30790aa15d0740cf03a01003b05505a0021ac02b02112f15f0fa02607b0f00231d616601f05d0281740ff16c2201ee0f30c007301807e00a0482b01a108600400500101d03f0000270370070001751280980500050391fd2961052181f72c11920bb,
0x13d914f09905003b0ac12700e00c2b407f1180a30de0360980311070a91830e40900380131190d314806319816b1551132450062d313d07200400800115708600a0031261be1d72a22a32a405c1240d20bd05617314c1bf0002be01b26a0050270370070003af0990500232c92151b82141731ce0a600500400100002700a03700017505000505b0c803f000027000129,
0x123f1170022191a920906f1190162aa03815708600318405c1242be1000561732a42a32a227018e1be1d70350482b000a0010900d20bd0a90130f90ab11002300414c1bf0000420a601b26a00502712600703700014e09905004a2b707f0de0540a303609815708600a0030900d20bd0e405c1240a91261090130f901b0420a60ab11002300414c1bf26a000027005000,
0x125f2a836e1b636d11d36c25a06336b0191070021d026c03102b15b29736a11802120306700c3690060c21b91ab13e07114800e22c2451832b32b507f03b0540a303609804a1090a90e40900130f90ab1100df0232be14c1cf0420560d205c01b2a21bf1be26a1d71260bd1731ce0a612400400800b00101d03f00015708600a00302700500703700009905000e19d07f,
0x122005a2a50be02016c10100800b05507b17401e2441a801407300301c0f30f00ff01806626b00e00503f00008600a02701d03700007505002101003104305d0c01661ee0f00ff07b29503514c11a17401e24401c0f30482b00010040ba1cb21b21a05a2a50be02016c1011a801407301806603f00008600a26b00e00500300800b02703700014f05001d01136f2a91c4,
0x101907009100c2ab0be04f1a802c02001c0140730f316c00800b10100300060e3ff2961731040950050381cc25129d2be02101d03514c05511a07b17401e2a52440be1a80f002001c0140ff16c0f307301806626b00e0050481012b008600a03f00100000b0030080270040370000500042c91331df24a0380790aa15d15c07403a01000400105d0c00e71511661ee1d6,
0x129917412809809501d2dc26b2b100e00122217408107b1640e903800a0252be0a823b2d72d80aa0790130f00ff0180040003d93d714e09809207407000900a0670061a52db2b803700400017512c12809809200e0670061a52db2b826b0051a70820500b206004401100125d0860002a82560170020a21ef0160180250370040003d93d714d09809206f00900a10f13f,
0x109207406f0080200be1011e313a26d0810fc0c90a703822528f02f0340821a725f28500904618b05201f29b2be0b90f30f00ff0080030002a500b0170f814f1ca23400d00f0020153700fd05a0040370004ae17617514e14814612909507406f00802000100e05801d01800029912809809201d0be1a81012a502001408600b00300826b2b10a823b2d72d807316c000,
0x12d823b0a81d71be0250040002fe17414e0920740090051a81c601c01403026b04c00e01100120d0860000032a820e0170a220f21b08b03821a0bc1e601d00a0250200f30730180db10e0130400790aa2be1d71be0040003d72fe14e07400a0820341a702f02c18b0c102a14601c01426526b0202a500b0030170ae01501d05a0a80730f30180040004ae14e148146098,
0x109801d0290220060010092db2b80580040370003ff1751280980200090220c602900e0060012db2b80580050251d71be0040370002fe14e0740090052d312b1a606600500108600026b2b10a823b2d72d81d71be0250070370040002fe17414e0740090050821a72cf00506009a19c02d06d0e925129d07b21b1740f021a2dc0ed0ff01d0182be04b00a26b0862b12d7,
0x103402208204d1a726102c0c11a801301c0140ed0f307326501802114626b2be04b00a0ae0032a500b01701501d1d71be05a0050040002fe17414e07402302a0522d40460b90610e105702c07b25910e0c608c0171ca23400d00f00201501d05a0051d71be0040002fe17314e0930740212d312b0011a606608600026b2b10200c601d0a823b2d72d8007037000299128,
0x126325f02a04d1450e118b0220c52aa05708200910503907b02110e0da0c61300ea08c0180271dc0231892622a51ca22b00000b00300823422e01700d00200f01501d05a00504b00a1d71be2be0040070002fe14e0740051ba02f0380341710821a706d00904618b05201301f0e70ed0f31512be04b00a00001701501d05a0051d71be0230040002fe14e09507402702f,
0x105c2a42a32a21bf00026a03e0922210bd1730a61242be02116600500403700014e09907402316d05c26527004702407e03d03c09218e0a612400a0010000170ae0150640650040370004d312907402118b00901f0751ec0c60181ee0150250040004d312909800a08015700c2280c11b02e505e1910e621c04c0fc0890112102641c904410c0b206b0f60380331ba18f,
0x126a01b1500181da1ee27b1660c90100170831af0160050260003da14e14d02700a16601d0100831af03802e05901205f0821051240da13007e09902400500400014e0930260820da0122ae03200014b0750242590182d21ee1d100060e4d31730980230750201ec0c60180230211ee16600500014e07400509d13c06309f0261191a110011203814c0010420560d2202,
0x11d50050002210241c200500021f0171bb00500060f0161ee01816612601025407937103801602b02602409900500400014e00500902226504d0ae1a701d01801b0bf0f814f1f90011ca0820002340b201205a01700d00200f02709e03a01600502600403700014e14d01626a01b09200400060e09907501b26a03e0920180c005d0742a212000502600400014e14702b,
0x110301201d0bc01508b0005eb09800e03119d01003616601200a0250820200da0c600e0a101b0050040160005ea17507500a01203608219d1a703100901018b16601f0251ee0f300e0180a101b0050040010160005ea17509207500e00100000012d00100001600063300000b0160001df00b00301600010700300801600002b0081e2005000225027250005000223026,
0x100400101703700700017310301901d18e2882e619e0630680950480c812f02220005e1ff0f808719612b0290cd13d1791cd0160040070120000001270170a70240270260170100002280121e400500a0002270100122d31c102503105a0190102a518607009116614602326b00a00e22801b0a100703701600100400500b00007500a0872680070370160040001dd127,
0x101200400500101601703700700010309302000c08021c01a05702a18b00907b0c608c01801b0690be1952070151661892a505a02526b0191d70212d300800501001200400a00101601703700700b00010302c01b0820341a701300902f04518b0f001f0ff0f301502526b0191d70212d300a0120040010160170370070003dd10309501b14625c2a505a0252d301600b,
0x12640340821a725f00902f04618b0520f001f0ff0f300e2a505a0250062b82db09200800300501600a01200400b0010370170001750950190821a703400902f01318b04901f05d0f30c001802009c08501b26b0191d70210250152d30c301200a00400500703701701600100010300705701302a05018b0820090da0c601502516626b0191d70212d308a04101b09400a,
0x107e02516626b1d702100500400a0160020005ea12909300808015700c2280c109c24c05d0e802806805e1910e604c01108a0442d021c0500f601a01303305726325f02a04d18b02208200907b0da0c608c01801926218922b2a516622e05a02102500d00200f00600e2db2b809200300801600500a01200401000b0170370010001750020be10106913a26d04508a013,
0x116605a1c11a602301d26b00824508601703700100401200501001600700200300012800101310314005c27026a18e1240ce1161a10bf0f82b000a00201601200400103700012809900802204d2dd1a726108a02c1a80c101c0140f307301800814626b2a51d705a02102500400000a00201600500300b0005ea1290002d00520130460400610b502c07b01e2590c608c,
0x10000020010000000150010005eb00200611318205202a05701a07b2441742dc051018]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ref0 : ¬ PEqualNP.Library.LRAT.FormulaSat F0 :=
  PEqualNP.Library.LRAT.check_sound F0 kk0
    (xp (PEqualNP.Library.LRAT.unpack 12 pw0) (PEqualNP.Library.LRAT.loadF F0 kk0 .nil) 0 false 0 0)
    (by decide +kernel)

theorem lo3 : ∀ t : ℕ, HasCircuitSize 3 g3 t → 6 ≤ t := fun t h => by
  have := PEqualNP.Library.LRAT.LinkN.size_of_unsat2 3 5 g3 (List.range 8) (by decide) ref0 t h
  omega

theorem lo2 : ∀ t : ℕ, HasCircuitSize 4 g2 t → 7 ≤ t := by
  intro t h
  have := size_ge_add_one_of_restrict g2 ⟨3, by omega⟩ true ⟨fun k : Fin 3 => (6 : ℕ).testBit k.val, by decide +kernel⟩ ⟨fun k : Fin 3 => (0 : ℕ).testBit k.val, fun k : Fin 3 => (2 : ℕ).testBit k.val, by decide +kernel⟩ 6 (by rw [e2]; exact lo3) t h
  omega

theorem lo1 : ∀ t : ℕ, HasCircuitSize 5 g1 t → 8 ≤ t := by
  intro t h
  have := size_ge_add_one_of_restrict g1 ⟨1, by omega⟩ false ⟨fun k : Fin 4 => (10 : ℕ).testBit k.val, by decide +kernel⟩ ⟨fun k : Fin 4 => (0 : ℕ).testBit k.val, fun k : Fin 4 => (2 : ℕ).testBit k.val, by decide +kernel⟩ 7 (by rw [e1]; exact lo2) t h
  omega

theorem lo0 : ∀ t : ℕ, HasCircuitSize 6 g0 t → 9 ≤ t := by
  intro t h
  have := size_ge_add_one_of_restrict g0 ⟨1, by omega⟩ true ⟨fun k : Fin 5 => (4 : ℕ).testBit k.val, by decide +kernel⟩ ⟨fun k : Fin 5 => (0 : ℕ).testBit k.val, fun k : Fin 5 => (4 : ℕ).testBit k.val, by decide +kernel⟩ 8 (by rw [e0]; exact lo1) t h
  omega

def witness : Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.not, [0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 13]⟩], 14⟩

theorem upper : HasCircuitSize 6 g0 9 :=
  ⟨witness, by simp [FanInTwo, witness], by decide, by decide +kernel⟩

end GE

end PEqualNP.Outside.V_meta_126149__k9

theorem PEqualNP.Outside.V_meta_126149__k9 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17649875216207197183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17649875216207197183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126149__k9.GE.upper, PEqualNP.Outside.V_meta_126149__k9.GE.lo0⟩
