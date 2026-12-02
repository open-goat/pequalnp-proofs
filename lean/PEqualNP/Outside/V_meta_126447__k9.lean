import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_126447__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (13889261306000749363 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (3432631475 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (51659 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (203 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 3 → Bool) : Bool := (201 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [12]⟩, ⟨.or, [11, 13]⟩], 14⟩

def okOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => true
  | _ => false

theorem okOpSound (g : Gate) (ok : okOp g = true) : g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  cases h : g.op <;> simp [okOp, h] at ok ⊢

theorem witnessFit : FanInTwo witness := by
  have legal : witness.gates.all (fun g => okOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using okOpSound g passed.1, passed.2⟩

theorem upperHalf : HasCircuitSize 6 f_0 9 :=
  ⟨witness, witnessFit, by decide, by decide +kernel⟩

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


noncomputable section

abbrev Cont2 := Trie → Nat → Bool → Nat → Nat → Bool

def findBit (R : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun lo => lo)
    (fun i ih lo =>
      ih (Bool.rec lo (Nat.add lo (Nat.shiftLeft 1 i))
        (Nat.ble (Nat.shiftLeft 1 (Nat.add lo (Nat.shiftLeft 1 i))) R)))
    12 0

def stepRead2 (k : Cont2) (db : Trie) (id C F x : Nat) : Bool :=
  Bool.rec
    (Bool.rec (k db id false (setBit C x) F) (k db id true C C) (Nat.beq x (nat_lit 0)))
    (k db (Nat.succ x) false C F)
    (Nat.beq id (nat_lit 0))

def stepR2 (k : Cont2) (db : Trie) (id C F R : Nat) : Bool :=
  Bool.rec
    (Bool.rec false (k db id true C (setBit F (neg (findBit R))))
      (Nat.beq R (Nat.shiftLeft (nat_lit 1) (findBit R))))
    (Bool.rec (k (db.set 64 (Nat.sub id 1) (some C)) 0 false 0 0) true (Nat.beq C (nat_lit 0)))
    (Nat.beq R (nat_lit 0))

def stepHint2 (k : Cont2) (db : Trie) (id C F x : Nat) : Bool :=
  Option.rec false (fun D => stepR2 k db id C F (Nat.xor D (Nat.land D F))) (db.get x)

def tokenStep2 (k : Cont2) (x : Nat) : Cont2 := fun db id mode C F =>
  Bool.rec (stepRead2 k db id C F x) (stepHint2 k db id C F x) mode

def stop2 : Cont2 := fun _ _ _ _ _ => false

def runWord2 (W M fuel w : Nat) (k : Cont2) : Cont2 :=
  Nat.rec (motive := fun _ => Nat → Cont2) (fun _ => k)
    (fun _ ih w =>
      Bool.rec (tokenStep2 (ih (Nat.shiftRight w W)) (Nat.land w M)) k (Nat.beq w (nat_lit 1)))
    fuel w

def runW2 (e : Cont2) (W : Nat) (words : List Nat) : Cont2 :=
  List.rec (motive := fun _ => Cont2) e
    (fun w _ k => runWord2 W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) fuelW w k) words

def checkW2 (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat) : Bool :=
  runW2 stop2 W words (loadF F fk .nil) 0 false 0 0

end

section Soundness

variable (a : Nat → Bool)

def HintInv2 (C F : Nat) : Prop :=
  (∀ x, bit C x = true → litVal a x = false) → BitsFalse a F

def Good2 (Q : Prop) (k : Cont2) : Prop :=
  ∀ db id mode C F, db.All (MaskSat a) → (mode = true → HintInv2 a C F) →
    k db id mode C F = true → Q

theorem stop2_good (Q : Prop) : Good2 a Q stop2 := by
  intro _ _ _ _ _ _ _ h
  exact absurd h (by simp [stop2])

theorem tokenStep2_good {Q : Prop} {k : Cont2} (hk : Good2 a Q k) (x : Nat) :
    Good2 a Q (tokenStep2 k x) := by
  intro db id mode C F hdb hinv h
  change Bool.rec (stepRead2 k db id C F x) (stepHint2 k db id C F x) mode = true at h
  cases mode with
  | false =>
    change Bool.rec
      (Bool.rec (k db id false (setBit C x) F) (k db id true C C) (Nat.beq x 0))
      (k db (Nat.succ x) false C F) (Nat.beq id 0) = true at h
    cases hi : Nat.beq id 0
    · rw [hi] at h
      cases hx : Nat.beq x 0
      · rw [hx] at h
        exact hk db id false _ F hdb (by simp) h
      · rw [hx] at h
        exact hk db id true C C hdb (fun _ hC => hC) h
    · rw [hi] at h
      exact hk db _ false C F hdb (by simp) h
  | true =>
    have hinv := hinv rfl
    change Option.rec false (fun D => stepR2 k db id C F (Nat.xor D (Nat.land D F)))
      (db.get x) = true at h
    cases hg : db.get x with
    | none => rw [hg] at h; exact absurd h (by simp)
    | some D =>
      rw [hg] at h
      have hD : MaskSat a D := Trie.All.get hdb hg
      change Bool.rec
        (Bool.rec false (k db id true C (setBit F (neg (findBit (Nat.xor D (Nat.land D F))))))
          (Nat.beq (Nat.xor D (Nat.land D F))
            (Nat.shiftLeft 1 (findBit (Nat.xor D (Nat.land D F))))))
        (Bool.rec (k (db.set 64 (Nat.sub id 1) (some C)) 0 false 0 0) true (Nat.beq C 0))
        (Nat.beq (Nat.xor D (Nat.land D F)) 0) = true at h
      cases hU : Nat.beq (Nat.xor D (Nat.land D F)) 0
      · rw [hU] at h
        cases hu : Nat.beq (Nat.xor D (Nat.land D F))
            (Nat.shiftLeft 1 (findBit (Nat.xor D (Nat.land D F))))
        · rw [hu] at h; exact absurd h (by simp)
        · rw [hu] at h
          refine hk db id true C _ hdb (fun _ hC => ?_) h
          have hF := hinv hC
          obtain ⟨w, hw, hwv⟩ := witness_U a hF hD
          rw [Nat.eq_of_beq_eq_true hu, bit_pow, decide_eq_true_eq] at hw
          intro l hl
          rw [bit_setBit, Bool.or_eq_true, decide_eq_true_eq] at hl
          rcases hl with hl | hl
          · exact hF l hl
          · rw [← hl, hw, litVal_neg, hwv]; rfl
      · rw [hU] at h
        have hCsat : MaskSat a C := by
          apply Classical.byContradiction
          intro hn
          have hC : ∀ y, bit C y = true → litVal a y = false := by
            intro y hy
            cases hv : litVal a y
            · rfl
            · exact absurd ⟨y, hy, hv⟩ hn
          obtain ⟨w, hw, _⟩ := witness_U a (hinv hC) hD
          rw [Nat.eq_of_beq_eq_true hU, bit_zero] at hw
          exact absurd hw (by simp)
        cases hC0 : Nat.beq C 0
        · rw [hC0] at h
          exact hk _ _ false 0 0
            (Trie.All.set 64 _ hdb (fun c hc => by cases hc; exact hCsat)) (by simp) h
        · obtain ⟨w, hw, _⟩ := hCsat
          rw [Nat.eq_of_beq_eq_true hC0, bit_zero] at hw
          exact absurd hw (by simp)

theorem runWord2_good {Q : Prop} (W M : Nat) {k : Cont2} (hk : Good2 a Q k) :
    ∀ fuel w, Good2 a Q (runWord2 W M fuel w k)
  | 0, _ => hk
  | fuel + 1, w => by
    change Good2 a Q (Bool.rec (tokenStep2 (runWord2 W M fuel (Nat.shiftRight w W) k)
      (Nat.land w M)) k (Nat.beq w 1))
    cases Nat.beq w 1
    · exact tokenStep2_good a (runWord2_good W M hk fuel _) _
    · exact hk

theorem runW2_good {Q : Prop} {e : Cont2} (he : Good2 a Q e) (W : Nat) :
    ∀ words : List Nat, Good2 a Q (runW2 e W words)
  | [] => he
  | w :: ws => by
    have h := runWord2_good a W (Nat.sub (Nat.shiftLeft 1 W) 1) (runW2_good he W ws) fuelW w
    exact h

end Soundness

theorem checkW2_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (h : checkW2 F fk W words = true) : ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runW2_good a (stop2_good a False) W words _ _ false 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

def F_3 : List (List Nat) := LinkN.enc2 3 4 (LinkN.rowFun 3 f_3) (List.range (2 ^ 3))

def c_Kw_3 : List Nat := [
0x1000007153d710000000070cfb7093c4ec00705c02253a2b1bf3e9396f8ab4e1376f43e6f000220002a9bb000000000000000001ba6e4006e00033800000004d857000004d40000000000000000000000158000000000000001b70002a000000000000000001b60000d0000000000001b5000000000009c00000000000000000000076d1346cc00000004cc00000006c80000000001b16c000000870180021800000003e4000004b6bc00000852a484001ae6b4006b00000000000cd3e000001ab00132000a829daa6a5316a1a7000f7331a6001a5000000004a0bd304bda420da3000003d80000000000f500066194004b8cb298a5001a20012d685a00000067c0000000000f44b19e00000000ca4ad9d4a800000f33c92967000000821259b0019a000004a00000199001980f4813259700196655940019300192000f1644000012749800640803c18f000a40018e00000634000007f63000000c80018b154ef0018a6258800125001874900019000000000000028c54000ee00000000a20000018c2648c203b47e284c7000a00009f0a49e0e00031800000001f43c1f05331452188c40018600000000000000000122001210007b06c000b9853b18400000000eb0012000183000ea00000608c347c0000000000003a4e80003b0000039d811e9801e4e6000e50009d2711e3911d0000026c9a1845138cc20000000000000000011c000995fcc146c5013c485f8785f4c05f17b00000000985e97900000001780011a07d775d8191dd7500174000e21d9735c9711d474181195c000001185bd6e001174584717d15000bf2f8bd0016d000bc0016c000bb001145ace15a897258735a568119670000059800000ba1149544c4401413048040dc0c004030080b,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021986000000000000000217858000000000000000b90000000000000000021500214000000000010cb8444e059564000002dc00001635880037c722505e1c40000161581100000057d0f84e12000000000000000000000695e8461083e0e438000020d830000020b8280057609002080000000000000000009357092244904360781a0556d5a56400000000000000000000360d4340cc1809424430b61c000000000010b378dd1bc5d42a04426030b2020585c42158070dc1ba0155c17801ff7f800001fd7f1fb7e800001f90204202400079070540f0c8007e08f7dc007d80000000001f500000000007d0007cc0000000559f2001f1000007c00000000001ef0000000000001ee0000000000001ed7b000000007adea7a5e816c000015500000000001b5060000036c00000002d4b4000b3000000e82b36800000000e5e700014038b200000074000004e000000008e10400044000000a08c8d00000414000000000000001040005a00000088000000008410798000000055153549e50008c000000000054400791e3001e2001e136440781df77800135dd770b154000360d716400001db768d676503354000b4007606c2c10222d4f75c0000000001d6000000006b40400400ff001d553828161d4000000006a534000014c0000074c002bc000000074800744000006952dd00014a2b80052548131cf738d41a1cd731cb51cd372946724d2228fe514ad3454450cd000000001c80000000000509410c4000fc000000071c303f4005000019d3f3f000001c6000000000000000000cf4f800,
0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000087e1e874000000000000000008700000000000000000000000000000021b8680000000000000000000000000000000000000000000000000112]

noncomputable def c_K_3 : List Nat := unpack 10 c_Kw_3

def c_Sw_3 : List Nat := [
0x10146dc2219732c0c46d88708a204cc9b82ca49ccc00015e5fcbc94e006558ab8831082a0ca0500f0358310383d8304a707c0207a80104203287cd81082a60008e8f624800cab15708420c420a8328308a812420a7b4718d513e070f591b3aa614821e903287cd800023a3d824953006558ab883108650410603ae3088f150248414f69822a431c2d1ee0041088408a0f8040f501943e6c00011d408e70a88360820910a8b8066002654a82b62bcbf17b27a2e01b04106408c5a8009952a05797e2f247c021a1258680cf80030083dc2112016038b593d2bc4380503115228c0918d0f264c741dd1442c8aa86636a050890ea0c0538019562ae698d188a0f8040f51a71ae47ca88781ca358310383d8008211082a631c2d1ee03287cd800023ae9cca04526c02c070dd21c028189c024a00254205412010ab15931a4f45d00b01c3702e00a0622a4c6800950815058042ae64c0919532864c0015c6c46d42196112456cd7800098668cf19c1f255c491af086584ab8032ac06c0004c1e03d0cd19e1e4672549120065588381b02c47ca88781ca358310383d8008211082a64486385a3dc0650f9b0000476659b40865842d95702c2105408300132dd311222479caea1041e83906a1f4246bc001c63607ecd780034a584fd1af0003ecab1f935e000259080a2040f50113cc420158152c4584001dc0266d0f6103360448f3a034048040b15636a740f48009da6bc6281c3d6044f3108418828ae21f2c2740001dc0124c8f510335e7a4004ed37e6d4821210227988420b41282103a1f3d2000ee03936a5545a1b63da002769bd3a07d4e80004e87b8fa1d00009c8f69f33a0001389552aa7400026f3d87bce80004d87acf71d00009acf51ed3a0001341e93d6740002663d07fd0f80039279cff21f00047cf31fd43e000369dc3ec87c0040a3a07c07d08e02c79cf61553cc7f0f89dc3f07c8e81062ac800f51e93d000287a1f,
0x123281835a4b346e75d20030985acab8de11e244481af4220008d4ca388688a80032ac37c3892d1263282e8a50e0290328840d61240002b44e88d02248400914d18a8006558491af23413c2704704e00884000400914d18480982100580e17c2f45e0fb014440331b5028238559041dc168f70113cc4d8288c50387ac9e8c30008a51511a62a20c011083b23d84f81c3d635c530432c2430211af248210540833281881c1ec0008a51506f23a4d8ec0f6086584861af1082a041994004108840d51384904f81c3d6540002290de81c8207e19a028188560880480a06e26c1146205c2d24101b8403d618c599ed02a044f301943e6c0a98eb01e7a0001dc0447a890800234c543713d176338050880162589e83101c5a00020140e836540ae2d2714b600b0e40289b80040e834030b215c0115813d0240503f9be1ba3700580e0e44f40020140f2a0570052d00480a07e3163344a10911002cb489600080503ca815c0155893d0002dcee0220767a8360543dc00015a2746046c8f8003b80881d8890e67a85992329625c0b836082858050311541fc5c03400801c9e8120281b8440950b847c159733ee5a0229ed0001b88da2940e2bcb014a1e6710781190a60a8aa80121e0d8b015f3040205608110e1141d8223d4000ee16b27c2f4b28410565381e0cd0fc110940f22523249d9260140c45507f0240503708812a1706d8000dc46d14a0715e5fcb98672e60d4004ca45281cbf8d52c0004b01c81c2000142292f80986995f00257c561430be0001437b2f4898689820ee15c2a06c3dc0d8209602be43c008080560f81781a01e7a00011b41eb30bc3762f85e83496b06c4542305e2280006b20059a594001dc01a1f4f600f3087a00006e22e54c001dc054284aa80f3067a00006e226484089e605a1447580f3d0000ee0223d430c0011c4001b88d315208044f309e13a144081ea18a070f59212087a40011c40e8a437950,
0x10009312284c1ea394019561bc1802802c0f039426000408921261a209a44c391bd0143e87c8ef0163743717301c002542064105648480b01c3702e1090012a0041571ec0489313b1de6387c8002b88190400513a02c0711327407c069ec08a21c5d13c1da0a8aa800038274f59dc01e0b4999e81ec1488301500034c8ca0722e5a41680f3d018c599ed000770111ea2c00a09e81c13a7ac004a823281d8a9060240503f8aa0dc1700589626e5a80516801c0f44184800801c0b96704808c0b01500034c8ca070088107b0032ac3a4570971161546d06319c2ecf687135029c499a41ec5187905d1040b8380f41ea71c8b94b00a190a80250960607608507c0f02311a2546fc701273726300918f0fe2a88481500801c0b96704808c830fd00c024f51b00420000e09d3d67700782d0ac250f40001a6465038080068985696a0065584d02c0e269465893260298e685d1040b8380f41ea5048b94b00a6c03215005057cce10610a0bc230012ce3f4000d340ec5d132006fcde1dda4804c468019561246bc8d04f09c11c7f884000801229a3730130a580800259ca20732840740f01800034dbd22710602c5c8441281580516801c0f49981506e5a8a58972d60740f03008c148089e603287cd81530c248408083398384a481823e2243985717e7a8000d305659c0596737825439088000810592070125a0228872d0001024a840e8040293315001802821360540998093d4000ee00f05a7a0004ca05689d1191a0dc465022002d602c8993a08a21c391380145cc0701503e034f603d2d62741304d3606b0b60a41944b8248a50ca540998093d4000ee0403d60026502b44e8b91191a0dc465023162d402c4b1392d4380e1000164819040092e600cab0df0e224c2e8700000accd19e3406702696c0160380a8b90881581682100a09c238032ac248d789b23a350711013d02ec670631b4154f18022101ac030093d46c0f6800,
0x126e00069a050d4c644b10c0a00b06006a1bc00069a45490804d104d0e6260350032ac1c4d59ad1263282e8a50e0290328730923606600040a8ad14a2f44e8b511a454989212720c346248019561246bc4c9011ca1381383a3be0088400040a9152624849c68dceba30901303988a05c33c398010105187900400e05cb38240460740f0182082583e0020844206a89c24827c0e1eb022798288103d4498938a018c00069b1940e4688b84a0d22fc0080822e650089e61403184b0510207a8931271c24387880400e05cb3824046058470ab00034d0286a6328189b8113cc0650f9b02a628090800230c648d06e24c424c68120e464c95905248288591550041088408a05c33c3987c00805cb3824046198da81422401c0b08e1565305f84a328044f31271403184b0510207a8000d340ac650311a04a1bc8b9e01ee73c740f30005fc129a31ee93c24b8020a004b39cb15c25cc31053da33c3987b0207a8001dc0800a0f58001a61a91411b1c202000967394384a281d03c060000d36f88a48715003a0780c15d43e044f3127140318000d3632458d111a12c2589c80b01c578c80f021c644c911715228c004a840a818ad872016038850950e44e0050ab0012a10315b0040208b8a31520281881231a3b01c1ec0cc6d40a0ee0b47b87b015220000ee0220a4498f504006e45cf58001a64649387e26a49c0503d13a0480a1091ec5cc0701503e034f6000020310f51dc0800dc8b9eb00034c8ca0424c00cab09a0f207c0684c0a00b02e88205c20c2411c0b00982683722e7aca58642260f00200702e59c1202302c05493006012030099ec00a084000101887a8ee00f05a7a0d80001a64650220024e0200096707c118e301d03c060000d36ec88c8995711e244481af2183948d11300034d02248498914d11260065590d21903a0780c0001a66887a0f61f04302196121881902a0435e000d104c1ee4680110829e5fc1384f,
0x13600088409701a094258182be0200b9670b67b08681c13c1cc739eb43e0006984c23668c7a8bf0a239c3989600c024f50e12be0200b96703a0780c06917e628089e624849cc498830e6c0000d30983d87c31e1403140e1eb27a044f315c43e318618a00004608e11a1bc030580a7162094258182be020708172ce0acf600016c770d80001a668c351c409246c4b80101012c0c02501a7b017846034084000100f620c2409300801c0b96704808c2d9ea3b80800282709c008840af1c400cab0972187a0631272484c8d99b000034c260f61f03d1240510227982896227a30c50000230470df11a18c044f31530c2484081ea0004608e11a6282800110816029c060b104e11c028203d00000e09e3d677006825096060af8080e60e80b9670567b0d80001a6130d18f123625c0110807e0a41c95520432c1304d0507ac709b000034c261a35f246d14073006558ab89915e3940601309c3fc32005042068178460027a01d03f0520e40109200c024988f70a6208980a604a4bc1710820432c1304d05057c040ac102010038172ce0901185b12c0ec089e60320410f9270fa034f60610447a85082a2aa7ac399b000034d028931340b0019560e224c2e8700009211319a338678d004d124738648790980300990c0a00b0030091bc2480200702e090118012ce0200e81e096060128113cc0640821f36049c3e80d3d8184111ea1420a8aa8001a61acd10962ae23c4889035e4307280c0260141081a05e118009670100740f04b030094089e624849c3e80d3d8184111ea1420a8aa9e8360468000d30d668826092096094af808050100f58113cc0650f9b024e1f47580f3d0000ee121070258f60172ce0740f01800034d0286a0e655c478911206bc860e52341cc4912215c25c028200182c4f60061180ec560813d40a46c8530d05dcaf8082aa6c0b483c226068079e80007706d80400e05cb38240460740f0182c041070917,
0x10145a00703d2660541b84d04c160720d200237c041071a63982600c0267b0d81eb0007700c00009a46569ad45b23e4372044020902b0442d218c599ed0145a00703d2660541b8403d60008ca044021a40c06a130068078050407a0000180480d82082b0a27700b9b00003386a0f609a46c0f0862005f84287a0b27a05b1b00001348d8f90de060019560460600f0170003d82691b1a23e01207a10a2188004f16c164f40003b82d02a88b1846c0f680009a46c350f50460041805e0ca290040d00be124d11412dc3d47a0702220ac0004d236344350f81e20783d08510c400270b60b27a0001dc1681544591e3607b40004d2361a8798180065584d03b0441403c04c01804cf60c1058018049ea3600007b04d2361ac0b8032ac2682805d1040b84b0c1058018048000201ec41848126010038172ce0901181d03c0606f127248118f51dc0966c04b8001a614401956130068078de24e490350050407a0230c21161545a1ed1c61601308d3d646ceb1b12067a4d809700034c3484b04c1604e0f121c384469eb0002d8d9083090010038172ce090118160363789395125c1c4ee00900c0b03009312e7a8d80001a63dc2300b1721104a0560145a00703d26624c0d89b3b400884102196098268282be05cf58510e652c028210347a03202f08c004b380803a0782581804a044f301902087cd81270fa034f60610447a85082a2aa258500001a61304b9812d2210028203d006cb00f121c384f10551687b4001dc3600088409721a0403d9ea43e3789395105c20c2409300801c0b96704808c0e81e0304682887300034c2606a14055c478911206bc0004c1f21cd0d95f0103844b0de24e490219612b4564ac1af00801c0b96704808c0e81e030430398001a61307b0f80a200884097012018d81ea21a168501ee43e2281708309024c0200702e59c120230b61445f8de24e490000d30983d87c1a30e609c278050407a0001dc,
0x11fa7a0000100f67a8ee03d0bc1d46805f3600007b8d12368982b0450362645798029e0088414d2961908d0001ee9212622248a130280022100fc1d02907255413847006558398e501804c230060120141081a05e0045687604a034f60083d0000081ea3b80f42f0751a017c1d8700a00d82082b0a23782b124360000670d41ec15400867050100f58080560bc0d00f3d00008dacc5a60983483d1921144703d0ba0f0a3825162030728032ac1cc2305500a0800308c3607b0020071000f80080805e1780d00f3d0000318750ec770111ea2163442f87b16a0ac000f609846c68b150e00040402b1a42780e1eb1a64881c1ec00046d69ad40541bc318432c21249786b0044201384f2b4564ac1af006558398460aa014101e800c230f51b00003d8264ca1a2c5513a050d2174358492221cc0110804e11c0004c99434513a454903c42a84006e418f5800048770110520aa1401b04102c054289ea0003386a0f62321581f83a0520e4aa884222058019560e63940601308c018049ea00a0841684502a07c069ec3d0000121dc03c6c0000f609846468a040aa008840af1c409c27000098921228f308c1f89a80a1f4274090142123d8b980e030002542044108042280b1721184a0560145a00703d2660025420440281c0c02d03003cf40002328103481e05a0602913d01e7a0001dc0961141b04102c054288241bc4900f00019c3507b04d0a000cab0500f0130060133d8304160060127a8d80001ec1347c06b096634760383d8198da8ee0b47b8090140e4310830103d43d80a910000464378240145a01893c1743b41515519c2ec0580e4304a80f80d2901180a83709a0982c0e41a47ac318da0aa22c748ae00237c041071a63982600c0267b0d81ed0007700782d0481d43b1790a44f4f40001a81348d1191a23e4370450fe2a80503d10e114090140dc2204a85c0012a10220715e1182b0442d218c6d0551163a4571ed,
0x11bc0d8d80001aa3dc8d0412925d83c8d614c35c310383d8008841521d45f0e984a32831c2d1ee03287cd811a0840d4020070680cc191b40003547b91a23a0d8180560020203484a3284682102e0ea2d4081ea0c40e0f60a21645546f0240c21782f8762f61741b04102c06c2a8510003386a04d31a1e4ed8120e42706a89f0387acc984d256414011081ae2980212c3367249b0d327a198da814036448039b4298128ca11a0840007bad35a8b6cbc11a62a47526a4f04a0b817142090544001a323a094bfa0409a0bc280060127a80601309a468210050221140d81f01a7b0001dc03c0ac6f01943e6c0000f7598b456a2db2341b83080900c0b0301ea0007700f0de03287cd802b05a0007b91a09a1086f0240840008d04d0de0b4008d105c2281680803a5f43484a3283781201100a6c0601d40044207f06509a06c8d0001eeb456a2db23488c1204c0ac1f0081ea1bc0900011a0de9201682d042000ee0203d03780ca1f3600008d3ba4001b8088003b8024030113d40786f01943e6c01583d000b456a2db234090264a8346914269200b27a06f0240004692286f07a4802c9e818c0901583d1f0218d8000950b456a2db234090261a348a920088113cc0650f9b00a454c3093d2420008d2050dc0ac4204503e034580a715a0040405b1a0030099ec000090ee01e18c5441702b1f0218d8000950b456a2db234090261a348a9210203d09a0986a09b0aa4603a0022100dc0c0840d6124f58000487700f0c6328128348011a20202d8f810c6c0004a85a2b6c8d02409868d22a4840889c158180362648089b1a8098469eb004420358492341a86003c00801c4003e03403c1e85e2162d4158050407a00308c00018c3a8761a217cee022076158f51b00003dc6891b0ba3e47798d0f2130090140e42702c02609a0a0a292800801c4086005850c858b50567ac7b01b2c81400300901804c028210340bc008ad0ec094069ec,
0x13d46c02281503e034f60003b8078158241bc490038004443d87c0f30881180b8060127a80282100018c19033060088ee00f0347a0d80004443d87991b00e01c160003020200402c0000a40e81d0880026582c2de0b0000d70885e80b0005b4104bc016000b641a91902c0016b0342e8058002d50665c80b0005a40c88c016000b441896d02c0016702c228058002cd0441341b00019c0580503119a1f8221652e20c02d04906a010038340660c80b0a91460480a06e1f80881605c016038368560aa1d0208001aa0d80195643c8750e07302e0d8000b73b81b02a0570ee0b01a80400e0d0198320a27b80b06d000354d10490740fc148392aa00cab07306c394060133d8118030093d4000ee06c0a87b8d80fe0045b0520ca25a458a00a50ca420248590f4144f40570ee0b01a80400e0d0198320b60006aa23346168850fc17c0b0090141ba370368001aa2c42b0ad2ea7049281202828cdd8f61c00287e0bc0626e8b3074082094069ec0002dcee06c0a815c3b82c3dc1441a80400e0d01983202c1b4000d515a154120de2480d8158740820006a91a0a20c08a96b08a07c069ec000090ee01e2e03789203623e2242b8770580d4020070680cc190160da0006aad008258c0513f27c3ecda8140440381a80400e0d01983202c1b4000d541c0b0058be17a2f0000b257008854116280068078050407a08d02c0c00184600016e7701103b1121d02a83500801c1a0330640580d8413d46c0000d51ee0d81b11a004794751342a84205789900c024f51b00002dcee06c0a8104f70570ee1441a80400e0d01983202c06c000d51ee8142a80b01c2f85e8bc1f6028b183500801c1a0330640589f86636a050368001aa815070510d8150f70003b80d80011b0dc68c23a300924d0f21ae2a8150f71b000046cd18470d68c01b0051081ac248890e80d4020070680cc19016234018049ea0840442281b03e034f60003b807815824,
0x10041a86003c008020400c807c0883782c02c014101081a826c0c82611a7ac000590f4068f41dc05414c3403400219c19028030074038102aa6c0000f7036748cf16907806cb00040102006403e0441bc1601606a48c599ed0001643d01a3d0770150530d00d0aa8010ce0c814018020074038001ee81c0c91f1120c42b8410020746903213c01c0011b62c0602901820c0025411940281c0780115a0cc538b001804c0e8680683306c029072554420050221140d81f01a7b0001dc03c0ac6f01943e03cd811a08401c000f7234040e88341ee778510b22aa008840fe0ca0681e80103a1a42084a32837812007000468261a30de03c17822034000128070020743484a3284682102e0880c8198410de0c01102c02c040f50620707b0510b22aa3781200f00e0011101a00a140030093d4030098420221140d84403e034f60003b8078158de03287c039b00008883700f0240510a213008020ce86f05802c072171703cc741e10520e4a500103a1a01a0530545541b0161ec06cb2050088018049ea01804cf6005042000318320660c0111dc01e068f41b00008888d80705a01c002221ec110240440008887b11b05a0546f12405a001110f623401c0110807e0e8148392aa09c238032ac1cc7280c0267b003805042000318320660c0111dc01e068f41b00008887b04c2361200f845056044069ec000090ee02010a540160493d0378920004443da5411a05a01004048334510949480663982600c0267b00081d19e0c4490060127a8001dc03c3789202b05a110d808f120244ad9af0e6134378300440b00b0004443d8d184900018c19033060088ee01701e068f40004443d82691b0880e81f8290725540110829a00cab0e501804cf60050426c00b8000c60c8198300447700781a092190f40440008887b1a31f01340294b0960442281503e034f60003b8078158241bc490d80001ec68dcc0f82341240880508c12c03009,
0x8040100000280200600000080002000be8051900040017b0040f81101a00a001bb0010020080e8070000980286f0040b00b0002f200c33832006000158021b60080017f0000a00000b0008a0018170160025400203002c0031600000cab0e501804cf604609606c030093d4000ee01e05611c1380a0040140880f02a064120de0206c00011a0161a84c01a0e6001228f90040e81f829072554011080065587280c0267b02304b036018049ea0007700f02b00a044078150320906f0103600008d0461f00280090f29c0741f03c08a0ac5c03602c02c850ba3863c0091091ec3b4151550145cc0709d02807c069ec000090ee04006e7ac6f01002e2385582203401c002060322c4060b035210cb08cc3542947f9311b0094a38c908a2045603b118018230032ac2600d91d0740fc148d90041600c82611a4201382100a080f41b03d40f0020081003201f0220341bc160163d80000e1eb3b80a829868068004338320500600e8072aa0025411b02e234130580326c00001c0307acee0170e600cab01b09e13823800236bbc108020464201f8e70523641384f0065587201b1c6470028203d00000e1eb3b80a829868068004338320500600e8072aa6c00011b5e80649201b000474080d8198468148d9]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW2_sound F_3 c_K_3 11 c_Sw_3 (by decide +kernel)
def F_4 : List (List Nat) := LinkN.enc2 3 4 (LinkN.rowFun 3 f_4) (List.range (2 ^ 3))

def c_Kw_4 : List Nat := [
0x100000000000000018dc662c0000000000000000031400006240000006212187c3000000084e170800c1e080181002e8000034e02fe0000002fd7d00000577c00000010883c18000082800000000000017b00410000000000000000000000d000000000005e80000005e5720000002f17700000002200000000000002ec00000580000000000000005d400680c40d70000023cce8e000e20400ba235188b000000000000000000005cc0000000000000002dd150100402e57100000000000000000000224cd70b7bfd6d6e005b56a00003f800fd001946eb4322210e63005b000fc59bec016bb55a400000000001680000000fa7c802ce000059801657c3dc00b2b23d800000058ec561b00000000afac56000003d6bd5d002bc015c0056eb400000000000000000000003d00159003ceb0000055ead55002180154202b90a00000000084003c9e200a9800000000002a43f0000000000000000003106c0036000a80000000000151a83c15a0000000000030885deee00000522000001064976a080025120a000ac00204c000558d468330053c005f763ac00ea0053800aa00201d200000000000a6d30000000001d14b73b98bc5d0052a9348000028f4600001cb453fd1152a80000090e42e1f94ee30050dc47d3e385c0df0029800a53d96c000000378014200000000000374014100168b2a400500013f6e36c000000160f457004f9464723368013d9e11544a1004ee74d900001b139004e00000004de6c000000001350035e68560000266d6992813ed56a07c1844008080e15018183412,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b7d800000000000f58000000000000000007a80000000000000007a401e8000000000194c0f2784e4bc00002af9c863e1e800009b1e1dca8000000000000079a5cd3f294c0000000000000000001431f278fc5e10000001e0ef80001deee803b9db007680000000000000004b7b21e0e87076763a9d3b12ceb80000000000000000026a572a949cce471694a24e00000000126eb757a925e9f49a3d129740a2231814032d09273e463ae773798000072f95c9e400001c7070245e00007182e04028000099e280388000000001c3000000000e100000000000245c1007000000df8000000006f80000000037a00de00001bbdd0000000dcee36fb62100000700000000cf4c13c00000000000006733401b500002423900000000037ed0000f0448000006600001b30000000cb6500022000009c291f00000000b00000261000000002e00000dc00000005a266480000008f47590c78e46c0000000012e000000000000000365b1000036000276bf5c966300234c5626b400000000000000000186000025584008cb04002c006b356c0002fd29185f000da6c8bea89a4c8b0000000d4ea12600000000000d3e9b4ba4000000000d180001a2d080001a08a802299f5ee78019d00000000089c48019ccde68d711ccc421f98cbaf32c92cac380000ca64d230d86001760000000004b35003240085928820000647200000428018f000031c00,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f98000000000000000000000000000000000000000000000000000f97c7e000000000000004c7dfee00000000000000000000000009e4e8000000000000000000000000000000000000000000]

noncomputable def c_K_4 : List Nat := unpack 9 c_Kw_4

def c_Sw_4 : List Nat := [
0x115c2a4009222f422c4608a2661fc4b08309c6e8540e9238214209bb00a0c4680c0172180081b70127ccbb0004884765415b18804469803008424570a92103cc3f0012445e84588c1144cca18e812c20c271ba00a0c468093188208051b60127ccbb0a70009108eca82b6bcc5c81424a4c8c085530a3cc3f0111a600c020b91e416c009222f40c4049f32ec22c4608a2661f4530a70009108eca82b6bcd788c400a26c681160f81a04f8c41cc6309b01425a564ad0d22b62b83086e372024f99760009108e8b22b63dc048d302800c9b98d2986bca89b42424b4690110082e4790432b05703f0c00c0040db90a2580586985e0b624c009222f45c47e8be104028db1702323a86385d0b83103086e372014188d023a214209bb0127ccbb00023ae9c9993330e050019d51a45700880417255c004a8406814021592b060c6a81400675092011008420ac00095080d028042ae570218f42ba5700015c6c44b00f174258760ba800098670cf19a1f25e89617503c5d0278012440600004c1e43d0ce19e1e066a548d3002488178180723a86385d0b83103086e372014188d023a34c42841376024f99760004766597903c5d01104f0722304588a00132dd30d31a66cc181e33c4784f01f33c85d4001c62ec724ba80034a5d0e41750003ec911c72ea000258d0048028db00035c3402885007a0f00119401c5e4dc8ca2ec34cd99d13a073c1c9222e8628dc0009da5d41180a36c000d70d03be774ed9f30786280119404c5d4db82c0cc6d4004ed37e5d00801f0006b8681de3b8768ec9f336e008ca0122e86d86697a374002769bd31470cc50004e86ece118a0009c8dd1c1314001389212426280026f3726f8c50004d86e0de98a0009acdb9bc314001349b63726280026636a734f98003926cce61f300047cd71cb3e6000369943887cc0040a3146fcc50980726d4dd121366728e01ae38c6ecca1c5244738dc1b736c002879f3,
0x12500bc000f91aa39c0580d1f00d4038f42261607384d018038dc96021a1142382b02a048db1760320b8708d10ee5e80e01d0365d49382f0003e4358d11c802c068f806a01c7a0f5330158720c2042098db96622628c7384d018038dc9760320b8709260ee5e80e01d0365d4178001f21ac678d300c020528f30f41684908c01a0bc4209729c320150ce376008658ef1a66e0ca0ea1e85d8bd01c03a06cba8001f20947084808e0ac0a8122f40700e81b2ea000d70091e47ccbb02900e6e41401336e09c079b61c20007c9181e845ca10dd02e0b0da8021e4650bb17a0380740d9750003e48c06a1c219c5e8e116e200169b50a8000d70312f40700e81b2ea0901180a36c07c081b72ec0007c9180de3c8088783121242012c02c2280185015a104dd8023283a8648ac3700007c82540c464698d30100bc2382b02a0484080f36c3906102104c6dcbb17a0380740d9750003e4129190d63a8011e62ee5e0d61483344f8ca0c91583a87908d0cc2385b86717a3842504402405415847120118bd01c03a06cba97636c6e0000f904a34c7980035c0c42a04207a0f06e80009a888de1be380710351181e4000d70093e65d82f8340660c8129b5004650002220d4460370dd29a68cb515219802c06872216128220710e00bc6e91a208334dd0021963bcdc19402405415847120118db1762f40700e81b2ea0007c8251a681c8c8ea0e402c069651ee3d8890060104fc6d8da2220026522805481c138d800c2882b8451201585d8001ac8950122704a34c009222f43806f8de0d80146804c000668ce19e7309147b04c1a41b03d80513434026000400681cc2451ee31c0104e1e26906e9ba32801c0d0bc0b26e4000d32361a0138b90225f8be80000caa9aa0084022b80596b1f62c87d00030083dc208c07e0dc6386f0545d8dd8005fa68c2386b236948458142744e46c000164ae04501424a35cc70d80803d02f0111a600c02109,
0x1018038bb0f933a1640d007372008ca0250be128221b513a2700d8009941b86997f04a6888d88509a3981d175000685262081ee20c6912b2ea0ec00922036000780f233c66922b981ec1dc0f1740e81ccba80124406c270003443c07919e3400bc1783b000688cf1a01ea138009220ea5d4f689d13806c004ca1a65fcd119f082078ba1d7256758ba800344680260f505e2b0380711482ec2b8410320b8178009940a837831086058620ab05a6d4ac15c0b66ac009220fe2584184e3741742e1ad1126702c0610dc6e4028311a02f85a0822c61244500319e02c7a99611803449037266148181f30006b80e02404607c081b71d8240228060ac2ec560470ee2640401d0146d80d81905c0bc004ca0541bc690410287946209e0d01f08b0ab05a6d49c18f1520049107f1d02584184e3743a48e0850826ec028311a0460328600221242012c02c228018983222300689206e4cc290303e6000d701c04808c051b603e3b8081b70360026506f04a5e0bd2db44c2b00307a0b40006b0d41a4b684c8371242c82d006010074689330a40c0f980035c0701202303e040db8ec32457c0c82e05e028db01b0013281506f1a45ec3b80601007493926001328150d22f211c0580d1324a894928001328150d503a2640580d1f62c87d1a800c0205207a0b469c1b9330a40c0f980035c070120230146d80f81036e0740d8009940a83782705e2640580d2d06947884e3743dc7b11200c0205c82505a6d46d8da222540659b80013281506f04e46c0e8110f001024840258058450030a02b4209bb0001bc8c81c0221e0020490804b00b08a00614056841376008ca0ea08e3d0000f9036360a48c3170328bb0ac1926e07a0190ee5e80e01d0365d41702f1c20007c86908e5844080f1e843423047056054091b62ec064170e1016034390772f40700e81b2ea1c4380060100bc738e41a60007c86b1d42643b97a0380740d97501603495129,
0x10dc2a8001ae1560b4da8540380901180a36c07c081b7000914e206f1320049101b0f818c2811707621c3b0860a6188002457321344c06911400c7591b054338dd89e0f60100c0bb09605c161b52ec014680000d2e642404c1040049101b1340ec4387610c14c31000732680268500d22280188412e6ec4f0aa04a6d4020500001a48c8490221a0428490804b00b08a006260bf8821122944c8080ae1a88a83f1921444401a07c0018fb99346c618d02473846c620dc3423100401d032688004ca0488991522c054324030591781e4870001ac899150d419c09c6200124406c700df1bc0007b2ef1760049101b0742585989e00813cba8e518a030071b91503041082636e3885f8150246d8bb000342804358491720049101b1361f45302b0a6188003990129182689615852862803030258a20c11c62fc0289a1a027800246490930032013401187b8b70ee14c3b0d20003d92299e338e60cd0b20fa0ac0a81236c0049101b0ec2d47f0531f83f4028d012a3fc0600e3725d80006b1ec118cf89f1520584c0ae10a0010080800c2780a13113e2786a0005562140a09f13c2b8548161580d4039b90061404b0851da04cdb98210203cdb00035c024f99760680cc1906d004650161b50001b9dd11a15a0506b08f26a62c002044102c85600915810cab1552a8000ae35515204447855300354be0d40008050220200c2b44b006142280000d61a83496689200c4f0860360ae1a8440581464505b000402359ccb9c7400acd18820006b84100a36c0702103d03e040db800380918df11a0de240001ae0127ccbb0aa0680cc1906d004650161b5000ee88d2000dc2140e90c00c020508a0094002650d204a88c17805076340358b315419c9800124420c178410180381a807372000d70093e65d81a0330641b4011940582dc250440a4214da89d13806c004ca0dc34cbf8253442300283b1a06c0a59032404849800124420c17841,
0x13280dc1786b0c2000d1b990d00f04c8300127ccbb00048a474178060102884080035c0a40382802609c0784608a244b61aa02a048db0560d43243002206c2204a02104c6dc5b095018038dc97236240c901210040bc201942ec184001a37321a08d11c06e000d701c0842381e866078234003bb2344703782f0006b8181f31322001b02d36a1e02108e07a1981e08d0ce1504106911400c4f07b0080605d84b0940a8630050a02986817606e0bc001a37321203080035c024f997607e210379bb05201cdc8280266dc1380f36c2a80006841cf211806e0a8194100c40704843002206c000d71331081bcdd82900e6e41401336e09c079b6004264bd90105446c7586911400c4f07b0080605d84b09401468176328208280a600068dcc84874e0bc328200266dc6215320201cdc8382420082a1940c00882013305e0b0da9a900a140530d02040d80b97600068dcc848488128538040d02143e08a0064b00b0180bc22c0b97618c1f41b80034612034047488bb8e23a605e1102502f001329118250c0000d701c04808c051b603e040db8ad000ee88e11a0800180413d0b624c2c99f1124643086e3721e4cc865230180081b70006b80e04207a0f0828d932a2d05f09020e418151760620885684000068c340477747107bafd4a422c0105432822c001a30d011ce22fd4a446c2001121410000006010ae5b1a0e14e0e84d9750fa4080b8cb1560d81b9730d22280189e0c60102797600068dcc9a114c1bc1f9bb0041506910520c41c150c600a2f45d8d03280b00b97636a001d3230090910e20f60fa29c600600206dc001ae0381081e83c0024880d87d14c24c480ad000ee87b0473786f8e011a1a42ec1d1750960144c0d0000e64d084848a32c001ae0607cc4c88005a6d43c09e00813c2108e07a1981e08d0ce1acbb0aa17218c0039944668518049156000d70093e65d81f8973761241a033064094da8023280011806a,
0x10ea1d039975018038bb02900e6e41401336e09c079b60001ac7b8081a4044a3988268044021840aa050019ec0445002c0c31706c8a799b2c802c068b10fc3081082632e1e4688c90720601001a07c0e09089108a120001ae012028f98351060300702900e6e41401336e09c079b63705d81d01e2e81003a8740e65d40006b1ee020bc0d106c10c0b1ea3a6490004a8010350128d12fc5f45782218e2dc0a8120420980201809820c0600e06a000d70093e60a4039b905004cdb82701e6d82206407a05c568310440f01b176094000d18400024880d83b13e1d85a8400b81340600e372110320051a01b01e84b17605c568310440f01b17600068c7b04a092008ca0dd0008883506e0881dc2985d09a030070fe2da268b70ed0006b8049f305201cdc82802609c079b600a3404a02104c6dc2603d02e2b4188220780d8bb000346e74358400082789d92e246018040220882845010b0c80f4001a30560f01885125e008ca0130400f0db8250be1901e9b500068c8d83616e0540902104c0100c0c706c0300704c16405c369761fe2240d0073722d4328fc168120079b6004040771b73280942f86407a6d4001a32368981e083200001263a01ee6841b0060b028c000d61a43516a82f0182545b11f0342f02c8421e0330dd01906e0201f897376440200600440d8001ae05e1ac308490680cc1902536a6e41e17600068dcc83d13c5781e98616243c0580d1602bc5d0920100740c9100c011c004ca4468bc152261a41081011e0422504417636e000d702f0d6184248340660c8129b5078000d1b9944e100c80d702800c678d60aa23c5890f2d2698a08060f2438000d645e350138d22fe0251303d14e0109708a0064b00b12314a0185207a0b4454000d64620ac1b8a21c60049101b1ca3140600e150304108261c42fc0a8122ec0180404608a2442400f36c158350c90c00881001336e068039b907c0e09080205a2001b1b5,
0x137203c000d273200c54803000d540c92c006001b1016114010002b8024058090002ba00c018120002cc0200402400003818016020678b015e2e84901501a024050470220380c00002e0025481203a0000b8001aa0340c817024034000260140dc0a80a0000ac0b8600000240002501a034000003020200400000035c0a82e000000148121e00480a00045c01c2881400132c0000035c01c0a82203e0700011a0280a80a176000948099040265d8002500202e0081760009280301700c5d8002440040d00100022e088198020004540f8320040008981c09203c0011902a338dd80f000f200a0cd37403c003c6026330dd00f000c70090ca37003c003c00200b0da80f000ee80302536a03c003100040080719400c0003400f154018070004600282200601c00111009012038f99760004740380035c5e4288070380901180a36c07c081b70001bc070303e61482001b0006b8978310380901180a36c07c081b70001be6500701c0e84b09e00805409175028080099b703401cdc83e0704845680a01e6d80b8cb17218cbb03909e078ba04010e218310260001ac0300e00c0501001336e068039b907c0e09085115a028079b602e088bb0000d6e60130012447c4f81ef08006c178080ae1a88a0c90c00007b22344c8a9164ca01c0049101b07627c2e85c09a030071b92ec0146806c176018260000d6e612282215a0b42f86d36a00035a22774050f701905c23027041016034390710e00049109d1381000d8000dc3da6502a1a60440580d1183241001a07c0e0908721221182400035c024051f306a20c0600e2ec0a4039b905004cdb82701e6d8388700720600886810a2cc0f1740801d43a0732ea00035b981ee018219e83ce02c06967340370e90143d67a4b105b056054091931b2120648200340f81c12100c0741b04706e7c80d83907e1bc150c80bc29c0208a0064b00b0180746ec001ae012028f9835106078ba040,
0x10bc00001004000000538180020480b00041c000640130000017e802136010000000120041d1750060100004c000078ba0400040040000034000c3a975008000cf8020e85d40200033a00439975008000cd8000024880d87f234040a3145186018028d00d800c0880e00005c258bb0040007b00423e0304a9000346787c8ac0081544796f1280848f02008401cdb976104260010ae0302140c86303c5d02008710c188058081602bc5d09202a0340484700005c05014]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_4 : ¬ FormulaSat F_4 :=
  checkW2_sound F_4 c_K_4 11 c_Sw_4 (by decide +kernel)

theorem f_3_eq : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨3, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem f_4_eq : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨3, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel
theorem f_2_eq : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨2, by omega⟩ true x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨2, by omega⟩ true x)) = f_1 := by
  funext x
  revert x
  decide +kernel

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 3 f_3 t → 5 ≤ t :=
  LinkN.size_of_unsat2 3 4 f_3 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_3
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 3 f_4 t → 5 ≤ t :=
  LinkN.size_of_unsat2 3 4 f_4 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_4
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 7 ≤ t := by
  exact size_ge_add_two_of_restrict f_2 ⟨3, by omega⟩
    ⟨(fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (2 : ℕ).testBit k.val), (fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (1 : ℕ).testBit k.val), (fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    5
    (by rw [f_3_eq]; intro t ht; have := lower_3 t ht; omega)
    (by rw [f_4_eq]; intro t ht; have := lower_4 t ht; omega)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨2, by omega⟩ true
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (2 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    7 (by rw [f_2_eq]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 9 ≤ t := by
  exact size_ge_add_one_of_restrict f_0 ⟨2, by omega⟩ true
    ⟨(fun k : Fin 5 => (7 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (2 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    8 (by rw [f_1_eq]; exact lower_1)

end PEqualNP.Outside.V_meta_126447__k9.Helpers

theorem PEqualNP.Outside.V_meta_126447__k9 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889261306000749363 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889261306000749363 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126447__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_126447__k9.Helpers.lower_0⟩
