import PEqualNP.Defs
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_124458__k16_aux
namespace Projected

def Av (mask : Nat) (bank : List Nat) (x : Nat) : Prop :=
  x = 0 ∨ x = mask ∨ x ∈ bank

def op (isOr : Bool) (a b : Nat) : Nat :=
  if isOr then a ||| b else a &&& b

def Gate (mask : Nat) (bank : List Nat) (z : Nat) : Prop :=
  ∃ a b, Av mask bank a ∧ Av mask bank b ∧ (z = a &&& b ∨ z = a ||| b)

def Builds (mask : Nat) (bank : List Nat) : List Nat → Prop
  | [] => True
  | z :: zs => Gate mask bank z ∧ Builds mask (z :: bank) zs

def keep (b : Bool) (x : Nat) := if b then [x] else []

def zeros (s : List Nat) := s.count 0

inductive Run (goal : Nat) : Nat → List Nat → Prop
  | stop : Run goal 0 [goal]
  | step {k a b R isOr ka kb} :
      Run goal k (op isOr a b :: (keep ka a ++ keep kb b ++ R)) →
      Run goal (k+1) (a :: b :: R)
  | perm {k S S'} : S.Perm S' → Run goal k S → Run goal k S'

theorem keepMem {b : Bool} {v x : Nat} (h : v ∈ keep b x) : v = x := by
  cases b <;> simp_all [keep]

theorem avCons {mask x z : Nat} {s : List Nat} (h : Av mask s x) : Av mask (z :: s) x := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h))

def skip (mask : Nat) (bank : List Nat) (z : Nat) : Bool :=
  z == 0 || z == mask || bank.contains z

theorem skipSpec {mask z : Nat} {bank : List Nat} : skip mask bank z = true ↔ Av mask bank z := by
  simp [skip, Av, or_assoc]

theorem accounting {mask a b : Nat} {bank R : List Nat} (isOr ka kb : Bool)
    (ha : Av mask bank a) (hb : Av mask bank b) :
    (if skip mask bank (op isOr a b) then 0 else 1) + zeros (a :: b :: R) ≤
      1 + zeros (op isOr a b :: (keep ka a ++ keep kb b ++ R)) := by
  have za : skip mask bank a = true := skipSpec.mpr ha
  have zb : skip mask bank b = true := skipSpec.mpr hb
  by_cases ea : a = 0 <;> by_cases eb : b = 0
  · subst a; subst b
    cases ka <;> cases kb <;> cases isOr <;> simp [zeros, keep, op, skip] <;> omega
  · subst a
    cases ka <;> cases kb <;> cases isOr <;> simp [zeros, keep, op, eb, skip] <;> simp_all [skip] <;> omega
  · subst b
    cases ka <;> cases kb <;> cases isOr <;> simp [zeros, keep, op, ea, skip] <;> simp_all [skip] <;> omega
  · cases h : skip mask bank (op isOr a b) <;>
      simp [zeros, List.count_cons, ea, eb, List.count_append] <;> omega

theorem finish {goal k mask : Nat} {S : List Nat} (hp : goal ≠ 0) (run : Run goal k S)
    (bank : List Nat) (sup : ∀ v ∈ S, Av mask bank v) :
    ∃ ys, Builds mask bank ys ∧ Av mask (ys.reverse ++ bank) goal ∧ ys.length + zeros S ≤ k := by
  induction run generalizing bank with
  | stop =>
    exact ⟨[], trivial, by simpa using sup goal (by simp), by simp [zeros, hp]⟩
  | perm p _ ih =>
    obtain ⟨ys,build,hit,cap⟩ := ih bank (fun v h => sup v (p.mem_iff.mp h))
    exact ⟨ys,build,hit,by simpa only [zeros, p.count_eq] using cap⟩
  | @step k a b R t ka kb _ ih =>
    let z := op t a b
    have ha := sup a (by simp)
    have hb := sup b (by simp)
    have transfer := accounting (R := R) t ka kb ha hb
    have old {v : Nat} (hv : v ∈ keep ka a ++ keep kb b ++ R) : Av mask bank v := by
      rcases List.mem_append.mp hv with h | h
      · rcases List.mem_append.mp h with h | h
        · exact keepMem h ▸ ha
        · exact keepMem h ▸ hb
      · exact sup v (by simp [h])
    by_cases h : skip mask bank z = true
    · obtain ⟨ys, build, hit, cap⟩ := ih bank (by
        intro v hv
        rcases List.mem_cons.mp hv with e | e
        · exact e ▸ skipSpec.mp h
        · exact old e)
      refine ⟨ys,build,hit,?_⟩
      change (if skip mask bank z then 0 else 1) + _ ≤ _ at transfer
      simp only [h, ite_true, Nat.zero_add] at transfer
      omega
    · obtain ⟨ys, build, hit, cap⟩ := ih (z :: bank) (by
        intro v hv
        rcases List.mem_cons.mp hv with e | e
        · exact e ▸ Or.inr (Or.inr List.mem_cons_self)
        · exact avCons (old e))
      refine ⟨z :: ys, ⟨⟨a,b,ha,hb,?_⟩,build⟩,?_,?_⟩
      · cases t <;> simp [z, op]
      · simpa [List.reverse_cons, List.append_assoc] using hit
      · change (if skip mask bank z then 0 else 1) + _ ≤ _ at transfer
        have hf : skip mask bank z = false := Bool.eq_false_iff.mpr h
        simp [hf] at transfer
        simp only [List.append_assoc] at cap
        simp only [List.length_cons]
        omega

theorem buildsAppend {mask : Nat} {bank xs ys : List Nat} (hx : Builds mask bank xs)
    (hy : Builds mask (xs.reverse ++ bank) ys) : Builds mask bank (xs ++ ys) := by
  induction xs generalizing bank with
  | nil => simpa using hy
  | cons x xs ih =>
    exact ⟨hx.1, ih hx.2 (by simpa [List.reverse_cons, List.append_assoc] using hy)⟩

def Floor (mask goal lower : Nat) (bank : List Nat) : Prop :=
  ∀ xs, Builds mask bank xs → Av mask (xs.reverse ++ bank) goal → lower ≤ xs.length

theorem prefixInequality {goal k mask lower : Nat} {bank pref S : List Nat}
    (hp : goal ≠ 0) (run : Run goal k S) (floor : Floor mask goal lower bank)
    (build : Builds mask bank pref) (sup : ∀ v ∈ S, Av mask (pref.reverse ++ bank) v) :
    lower + zeros S ≤ pref.length + k := by
  obtain ⟨ys,hy,hit,len⟩ := finish hp run _ sup
  have hit' : Av mask ((pref ++ ys).reverse ++ bank) goal := by
    simpa [List.reverse_append, List.append_assoc] using hit
  have lo := floor _ (buildsAppend build hy) hit'
  simp only [List.length_append] at lo
  omega

theorem runMap {goal k : Nat} {S : List Nat} (run : Run goal k S) (p : Nat → Nat)
    (hom : ∀ t a b, p (op t a b) = op t (p a) (p b)) :
    Run (p goal) k (S.map p) := by
  have kept (v : Nat) (save : Bool) : (keep save v).map p = keep save (p v) := by
    cases save <;> rfl
  induction run with
  | stop => exact Run.stop
  | perm perm _ ih => exact Run.perm (perm.map _) ih
  | @step k a b R t ka kb _ ih =>
    apply Run.step (isOr := t) (ka := ka) (kb := kb)
    simpa only [List.map_cons, List.map_append, kept, hom] using ih

theorem runCut {goal k : Nat} {S : List Nat} (run : Run goal k S) (d : Nat) :
    Run (goal &&& d) k (S.map (· &&& d)) := by
  apply runMap run
  intro t a b
  apply Nat.eq_of_testBit_eq
  intro i
  cases t <;> simp only [op, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or]
    <;> cases a.testBit i <;> cases b.testBit i <;> cases d.testBit i <;> rfl

theorem cutFloor {goal k d lower : Nat} {S raws : List Nat} (run : Run goal k S)
    (hp : goal &&& d ≠ 0) (floor : Floor d (goal &&& d) lower raws)
    (rawSupply : ∀ w ∈ S, Av d raws (w &&& d)) :
    lower + zeros (S.map (· &&& d)) ≤ k := by
  have bound := prefixInequality (pref := []) hp (runCut run d) floor trivial (by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    simpa using rawSupply w hw)
  simpa using bound

theorem mapAv {m n w : Nat} {s : List Nat} (p : Nat → Nat) (pz : p 0 = 0)
    (pm : p m = n) (av : Av m s w) : Av n (s.map p) (p w) := by
  rcases av with rfl | rfl | h
  · exact Or.inl pz
  · exact Or.inr (Or.inl pm)
  · exact Or.inr (Or.inr (List.mem_map_of_mem h))

theorem mapBuilds {m n : Nat} {s xs : List Nat} (p : Nat → Nat) (pz : p 0 = 0)
    (pm : p m = n) (hom : ∀ t a b, p (op t a b) = op t (p a) (p b))
    (run : Builds m s xs) : Builds n (s.map p) (xs.map p) := by
  induction xs generalizing s with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨a,b,ha,hb,e⟩ := run.1
    refine ⟨⟨p a,p b,mapAv p pz pm ha,mapAv p pz pm hb,?_⟩,ih run.2⟩
    rcases e with rfl | rfl
    · exact Or.inl (hom false a b)
    · exact Or.inr (hom true a b)

theorem pullFloor {m n goal lower : Nat} {s : List Nat} (p : Nat → Nat) (pz : p 0 = 0)
    (pm : p m = n) (hom : ∀ t a b, p (op t a b) = op t (p a) (p b))
    (h : Floor n (p goal) lower (s.map p)) : Floor m goal lower s := by
  intro xs build hit
  have hit' := mapAv p pz pm hit
  rw [List.map_append, List.map_reverse] at hit'
  simpa using h _ (mapBuilds p pz pm hom build) hit'

def Preserves (i j w : Nat) : Prop := w.testBit i = true → w.testBit j = true

theorem runPreserves {goal k i j : Nat} {S : List Nat} (run : Run goal k S)
    (h : ∀ w ∈ S, Preserves i j w) : Preserves i j goal := by
  induction run with
  | stop => exact h _ (by simp)
  | perm p _ ih => exact ih fun w hw => h w (p.mem_iff.mp hw)
  | @step k a b R t ka kb _ ih =>
    apply ih
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · have ha := h a (by simp)
      have hb := h b (by simp)
      cases t <;> simp only [Preserves, op, Bool.false_eq_true, ite_false, ite_true,
        Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true] at *
      · exact fun ⟨a,b⟩ => ⟨ha a,hb b⟩
      · exact fun z => z.imp ha hb
    · rcases List.mem_append.mp hw with hw | hw
      · rcases List.mem_append.mp hw with hw | hw
        · exact keepMem hw ▸ h a (by simp)
        · exact keepMem hw ▸ h b (by simp)
      · exact h w (by simp [hw])

theorem forcedInput {goal k i j raw : Nat} {S : List Nat} (run : Run goal k S)
    (different : ¬Preserves i j goal) (only : ∀ w ∈ S, w ≠ raw → Preserves i j w) :
    raw ∈ S := by
  apply Classical.byContradiction
  intro absent
  exact different (runPreserves run (fun w hw => only w hw (fun e => absent (e ▸ hw))))

theorem forcedEquality {b f lower e zOld zNew : Nat}
    (pre : b + (f+1) ≤ lower + zOld)
    (post : lower + zNew ≤ b + e + f)
    (charge : e + zOld ≤ 1 + zNew) : e + zOld = 1 + zNew := by omega

def allowed (mask a b z : Nat) (bank : List Nat) (ka kb : Bool) : Bool :=
  if a == 0 then (!ka && (if b == 0 then !kb else z != 0))
  else if b == 0 then !kb && z != 0 else !skip mask bank z

theorem saturationRule {mask a b : Nat} {bank R : List Nat} (t ka kb : Bool)
    (ha : Av mask bank a) (hb : Av mask bank b)
    (tight : (if skip mask bank (op t a b) then 0 else 1) + zeros (a :: b :: R) =
      1 + zeros (op t a b :: (keep ka a ++ keep kb b ++ R))) :
    allowed mask a b (op t a b) bank ka kb = true := by
  have za := skipSpec.mpr ha
  have zb := skipSpec.mpr hb
  by_cases ea : a = 0 <;> by_cases eb : b = 0
  · subst a; subst b
    cases t <;> cases ka <;> cases kb <;> simp_all [allowed, keep, zeros, op, skip] <;> omega
  · subst a
    cases t <;> cases ka <;> cases kb <;> simp_all [allowed, keep, zeros, op, skip] <;> omega
  · subst b
    cases t <;> cases ka <;> cases kb <;> simp_all [allowed, keep, zeros, op, skip] <;> omega
  · cases e : skip mask bank (op t a b) <;>
      simp_all [allowed, zeros, List.count_cons, List.count_append] <;> omega

end Projected
namespace KW
def unpack (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)

def treeBlock (start count : Nat) (check : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ next i => check i && next (i + 1)) count) start

theorem treeBlock_at {start count i : Nat} {check : Nat → Bool}
    (h : treeBlock start count check = true) (lo : start ≤ i) (hi : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (check start && treeBlock (start + 1) count check) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨here, rest⟩
    by_cases eq : i = start
    · simpa [eq] using here
    · exact ih rest (by omega) (by omega)

theorem treeBlock_merge {start left right : Nat} {check : Nat → Bool}
    (a : treeBlock start left check = true)
    (b : treeBlock (start + left) right check = true) :
    treeBlock start (left + right) check = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    rw [Nat.succ_add]
    change (check start && treeBlock (start + 1) (left + right) check) = true
    change (check start && treeBlock (start + 1) left check) = true at a
    rcases Bool.and_eq_true_iff.mp a with ⟨here, rest⟩
    exact Bool.and_eq_true_iff.mpr ⟨here, ih rest (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩

def rootWords (base : List Nat) (token : Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token

def rootState (base : List Nat) (fuel token : Nat) : (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (fuel, rootWords base token, [])

def insertWord (w : Nat) (ws : List Nat) : List Nat :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws

def childState (mask token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, history) := state
  let keep := token % 4
  let op := (token / 4) % 3
  let a := token / (4 * 3 * 64)
  let b := (token / (4 * 3)) % 64
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let w := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
    if w == 0 || w == mask || ws.contains w then none
    else
      let rest := if keep.testBit 0 then ws else ws.erase x
      let rest := if op == 2 || keep.testBit 1 then rest else rest.erase y
      some (fuel - 1, insertWord w rest, (w, x, y) :: history)

def gateToken (a b op keep : Nat) : Nat := ((a * 64 + b) * 3 + op) * 4 + keep

def AvailableWord (mask : Nat) (bank : List Nat) (word : Nat) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank

def GateWord (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  (∃ a, AvailableWord mask bank a ∧ out = mask ^^^ a) ∨
  (∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))

theorem projectGate {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots : List Nat} {out : Nat} (gate : GateWord mask roots out) :
    GateWord cut (roots.map (· &&& cut)) (out &&& cut) := by
  have av {word : Nat} (ha : AvailableWord mask roots word) :
      AvailableWord cut (roots.map (· &&& cut)) (word &&& cut) := by
    rcases ha with rfl | rfl | hm
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl submask)
    · exact Or.inr (Or.inr (List.mem_map_of_mem hm))
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq | eq⟩
  · refine Or.inl ⟨a &&& cut, av ha, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    have cutAt := congrArg (fun n : Nat => n.testBit i) submask
    simp only [Nat.testBit_and, Nat.testBit_xor] at cutAt ⊢
    cases h : cut.testBit i
    · simp
    · simp [h] at cutAt
      simp [cutAt]
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inl ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    cases cut.testBit i <;> simp
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inr ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases cut.testBit i <;> simp

theorem availableWeaken {mask : Nat} {small big : List Nat} {w : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (av : AvailableWord mask small w) : AvailableWord mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h

def properWord (mask word : Nat) : Prop := word ≠ 0 ∧ word ≠ mask

def binWord (isOr : Bool) (a b : Nat) : Nat :=
  if isOr then a ||| b else a &&& b

theorem binWord_comm (d : Bool) (a b : Nat) : binWord d a b = binWord d b a := by
  cases d <;> simp [binWord, Nat.land_comm, Nat.lor_comm]

variable {mask : Nat} {target : Nat}

def LiveWord (mask : Nat) (target : Nat) : Nat → Nat → Finset (Nat) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ properWord mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Nat)) (a : Nat), t=u+1 ∧ S=insert a U ∧ properWord mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Nat)) (a b : Nat) (d : Bool), S=insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (binWord d a b) U))
theorem LiveWord.stop {target : Nat} (hp : properWord mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
    (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Nat} {motive : ∀ (k t : Nat) (S : Finset (Nat)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
      (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
      (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)),
      motive k t (insert (binWord d a b) U) tail →
      motive (k+1) t (insert a (insert b U)) (LiveWord.binary ha hb hab hfresh tail))
    {k t : Nat} {S : Finset (Nat)} (h : LiveWord mask target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨u,U,a,rfl,rfl,ha,hf,tail⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary ha hb hab hf tail (ih tail)

theorem liveWordProper {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, properWord mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

theorem liveWordSize {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @unary k t U a ha hf _ ih =>
    have hu : (mask ^^^ a) ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : binWord d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩

def wordRep (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  w ∈ ws ∨ ¬properWord mask w

def Masked (mask word : Nat) : Prop := word &&& mask = word

theorem maskedAvailable {bank : List Nat} {word : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (aw : AvailableWord mask bank word) :
    Masked mask word := by
  rcases aw with rfl | rfl | hw
  · simp [Masked]
  · simp [Masked]
  · exact all _ hw

theorem maskedGate {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (g : GateWord mask bank out) :
    Masked mask out := by
  rcases g with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, ea | ea⟩
  · have h := projectGate (mask := mask) (cut := mask) (by simp)
      (roots := bank) (out := mask ^^^ a) (Or.inl ⟨a, ha, rfl⟩)
    have ma := maskedAvailable all ha
    unfold Masked at ma ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bit := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
    cases hm : mask.testBit i <;> simp_all
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    simp only [Masked] at ma mb ⊢
    rw [Nat.land_assoc, mb]
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    unfold Masked at ma mb ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bitA := congrArg (fun n : Nat => n.testBit i) ma
    have bitB := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at bitA bitB ⊢
    cases hm : mask.testBit i <;> simp_all

def binaryWitness (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ out = binWord d a b

theorem classifyBinary {bank : List Nat}
    (all : ∀ w ∈ bank, Masked mask w) (d : Bool) {a b : Nat}
    (ha : AvailableWord mask bank a) (hb : AvailableWord mask bank b) :
    wordRep mask bank (binWord d a b) ∨ binaryWitness mask bank (binWord d a b) := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  have ma : a &&& mask = a := maskedAvailable all ha
  have mb : b &&& mask = b := maskedAvailable all hb
  have absorbA : a ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  have absorbB : b ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  rcases classify ha with rfl | hma | ⟨ha', pa⟩
  · rw [binWord_comm]
    cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, wordRep] using
          (Or.inl hv : wordRep mask bank b))
  · rw [hma, binWord_comm]
    cases d
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, mb, wordRep] using
          (Or.inl hv : wordRep mask bank b))
    · exact Or.inl (by simpa [binWord, absorbB] using cm)
  rcases classify hb with rfl | hmb | ⟨hb', pb⟩
  · cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · exact Or.inl (by simpa [binWord, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
  · rw [hmb]
    cases d
    · exact Or.inl (by simpa [binWord, ma, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
    · exact Or.inl (by simpa [binWord, absorbA] using cm)
  by_cases eq : a = b
  · subst b
    cases d <;> exact Or.inl (by simpa [binWord, wordRep] using
      (Or.inl ha' : wordRep mask bank a))
  exact Or.inr ⟨d, a, b, ha', hb', pa, pb, eq, rfl⟩

theorem insertWordMem {x w : Nat} {ws : List Nat} :
    x ∈ insertWord w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: insertWord w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]

theorem insertWordNodup {w : Nat} {ws : List Nat} (nd : ws.Nodup) (fresh : w ∉ ws) :
    (insertWord w ws).Nodup := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change (if w ≤ a then w :: a :: tail else a :: insertWord w tail).Nodup
    split
    · exact List.nodup_cons.mpr ⟨fresh, nd⟩
    have hn := List.nodup_cons.mp nd
    have hnot : w ≠ a ∧ w ∉ tail := by simpa using fresh
    exact List.nodup_cons.mpr ⟨by simp [insertWordMem, hnot.1.symm, hn.1], ih hn.2 hnot.2⟩

theorem insertWordSet (w : Nat) (ws : List Nat) :
    (insertWord w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [insertWordMem]

theorem eraseWordSet {ws : List Nat} (nd : ws.Nodup) (w : Nat) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]

theorem gateTokenFields {a b op keep : Nat} (hb : b < 64) (ho : op < 3) (hk : keep < 4) :
    gateToken a b op keep % 4 = keep ∧
    gateToken a b op keep / 4 % 3 = op ∧
    gateToken a b op keep / (4 * 3 * 64) = a ∧
    gateToken a b op keep / (4 * 3) % 64 = b := by
  unfold gateToken
  omega

def keepWord (save : Bool) (w : Nat) (ws : List Nat) : List Nat :=
  if save then ws else ws.erase w

theorem keepNodup {ws : List Nat} (nd : ws.Nodup) (save : Bool) (w : Nat) :
    (keepWord save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd

theorem keepSubset (save : Bool) (w : Nat) (ws : List Nat) :
    ∀ v ∈ keepWord save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h

theorem keepSet {ws : List Nat} (nd : ws.Nodup) {w : Nat} {U : Finset Nat}
    (eq : ws.toFinset = insert w U) :
    (keepWord (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [keepWord, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [keepWord, hw, eraseWordSet nd, eq]

theorem keepPairSet {ws : List Nat} (nd : ws.Nodup) {a b : Nat} {U : Finset Nat}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (keepWord (decide (b ∈ U)) b (keepWord (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := keepSet nd eq
  rw [x] at h
  exact keepSet (keepNodup nd _ _) h

theorem getWord {ws : List Nat} {x : Nat} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb

theorem binaryChild {mask fuel a b : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x y : Nat} {keep : Nat}
    (d : Bool) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : properWord mask (binWord d x y)) (fresh : binWord d x y ∉ ws) :
    childState mask (gateToken a b (if d then 1 else 0) keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (binWord d x y)
        (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)),
        (binWord d x y, x, y) :: history) := by
  have oh : (if d then 1 else 0) < 3 := by cases d <;> decide
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) hb64 oh hk
  simp only [childState, ke, op, aa, bb, hx, hy]
  cases d <;>
    simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, keepWord, binWord, properWord]

theorem rootWordSublist (base : List Nat) (token : Nat) : (rootWords base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then rootWords ws (token >>> 1)
      else w :: rootWords ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _

theorem rootToken (base : List Nat) (S : Finset Nat) :
    ∃ token < 2 ^ base.length, (rootWords base token).toFinset = base.toFinset ∩ S := by
  induction base with
  | nil => exact ⟨0, by simp, by simp [rootWords]⟩
  | cons w ws ih =>
    obtain ⟨token, htoken, ih⟩ := ih
    let bit : Nat := if w ∈ S then 1 else 0
    have hbit : bit < 2 := by dsimp [bit]; split <;> decide
    let code := 2 * token + bit
    have low : code &&& 1 = bit := by
      rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      dsimp [code]
      omega
    have high : code >>> 1 = token := by
      rw [Nat.shiftRight_eq_div_pow]
      change code / 2 = token
      dsimp [code]
      omega
    refine ⟨code, ?_, ?_⟩
    · simp only [List.length_cons, pow_succ]
      dsimp [code]
      omega
    · change (if code &&& 1 == 0 then rootWords ws (code >>> 1)
        else w :: rootWords ws (code >>> 1)).toFinset = _
      rw [low, high]
      by_cases hw : w ∈ S
      · simp [bit, hw, ih]
      · simp [bit, hw, ih]

variable {rows : Nat}

def fullMask (rows : Nat) : Nat := 2 ^ rows - 1

theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))

def encodePoint (f : (Fin rows → Bool)) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

theorem encodeBit (f : (Fin rows → Bool)) (i : Fin rows) :
    (encodePoint f).getLsbD i.val = f i := by
  simp only [encodePoint, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

theorem encodeAnd (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i && b i) = encodePoint a &&& encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

theorem encodeOr (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i || b i) = encodePoint a ||| encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

def pointWord (f : (Fin rows → Bool)) : Nat := (encodePoint f).toNat

def relabel (sourceIndex : Fin rows → Fin rows) (word : Nat) : Nat :=
  pointWord fun i => word.testBit (sourceIndex i).val

theorem maskBit {i : Nat} (hi : i < rows) : (fullMask rows).testBit i = true := by
  simp [fullMask, Nat.testBit_two_pow_sub_one, hi]

theorem pointZero : pointWord (fun _ : Fin rows => false) = 0 := by
  have eq : encodePoint (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp
  simp [pointWord, eq]

theorem relabelZero (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex 0 = 0 := by
  simpa [relabel] using (pointZero (rows := rows))

theorem relabelMask (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex (fullMask rows) = fullMask rows := by
  have all : (fun i => (fullMask rows).testBit (sourceIndex i).val) = fun _ => true := by
    funext i
    exact maskBit (sourceIndex i).isLt
  have bits : encodePoint (fun _ : Fin rows => true) = BitVec.allOnes rows := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp [hi]
  simp [relabel, all, pointWord, bits, fullMask]

theorem relabelAnd (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a &&& b) = relabel sourceIndex a &&& relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_and, pointWord, encodeAnd, BitVec.toNat_and]

theorem relabelOr (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ||| b) = relabel sourceIndex a ||| relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_or, pointWord, encodeOr, BitVec.toNat_or]

theorem relabelBit (sourceIndex : Fin rows → Fin rows) (word : Nat) (i : Fin rows) :
    (relabel sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  encodeBit _ i

theorem relabelInj (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Nat} (ba : Masked (fullMask rows) a) (bb : Masked (fullMask rows) b)
    (eq : relabel sourceIndex a = relabel sourceIndex b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · obtain ⟨j, h⟩ := onto ⟨i, inside⟩
    have bit := congrArg (fun w : Nat => w.testBit j.val) eq
    simpa only [relabelBit, h] using bit
  · have ea := congrArg (fun w : Nat => w.testBit i) ba
    have eb := congrArg (fun w : Nat => w.testBit i) bb
    simp only [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, inside, decide_false,
      Bool.and_false] at ea eb
    rw [← ea, ← eb]

def Dominates (mask target better worse : Nat) : Prop :=
  ∀ i, mask.testBit i = true →
    worse.testBit i = target.testBit i → better.testBit i = target.testBit i

def dominanceB (mask target better worse : Nat) : Bool :=
  (((worse ^^^ target) ^^^ mask) &&& (better ^^^ target) &&& mask) == 0

theorem dominanceB_spec {mask target better worse : Nat} :
    dominanceB mask target better worse = true ↔ Dominates mask target better worse := by
  rw [show dominanceB mask target better worse = true ↔
       (((worse ^^^ target) ^^^ mask) &&& (better ^^^ target) &&& mask) = 0 by simp [dominanceB]]
  constructor
  · intro hz i mi wi
    have bit := congrArg (fun n : Nat => n.testBit i) hz
    simp only [Nat.testBit_xor, Nat.testBit_and, Nat.zero_testBit] at bit
    cases ti : target.testBit i <;> cases bi : better.testBit i <;> simp_all
  · intro dom
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_xor, Nat.testBit_and, Nat.zero_testBit]
    cases mi : mask.testBit i
    · simp
    cases wi : worse.testBit i <;> cases ti : target.testBit i <;>
      cases bi : better.testBit i <;> simp_all [Dominates]

def MonoGate (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b)

def MonoBuilds (mask : Nat) (bank : List Nat) : List Nat → Prop
  | [] => True
  | w :: ws => MonoGate mask bank w ∧ MonoBuilds mask (w :: bank) ws

def MonoLower (mask : Nat) (bank : List Nat) (target : Nat) (minimum : Nat) : Prop :=
  ∀ values, MonoBuilds mask bank values →
    AvailableWord mask (values ++ bank) target → minimum ≤ values.length

def DominanceRule (enabled : Bool) (mask target : Nat) (stock : List Nat)
    (S : Finset Nat) (w : Nat) : Prop :=
  enabled = true → ∀ x, (x ∈ S ∨ AvailableWord mask stock x) → ¬ Dominates mask target x w

def MonoPlan (enabled : Bool) (mask target : Nat) (stock : List Nat) :
    Nat → Finset Nat → Prop
  | 0, S => S = {target} ∧ properWord mask target
  | k + 1, S => ∃ (U : Finset Nat) (a b : Nat) (op : Bool),
      S = insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord op a b ∉ S ∧ binWord op a b ∉ stock ∧ DominanceRule enabled mask target stock S (binWord op a b) ∧
      MonoPlan enabled mask target stock k (insert (binWord op a b) U)

theorem monoPlanLive {enabled : Bool} {stock : List Nat} {k : Nat} {S : Finset Nat}
    (run : MonoPlan enabled mask target stock k S) : LiveWord mask target k 0 S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := run
    exact LiveWord.stop hp
  | succ k ih =>
    obtain ⟨U, a, b, op, rfl, pa, pb, ab, fresh, _, _, tail⟩ := run
    exact LiveWord.binary pa pb ab fresh (ih tail)

def AdmissibleBuilds (enabled : Bool) (mask target : Nat) (bank : List Nat) : List Nat → Prop
  | [] => True
  | w :: ws => MonoGate mask bank w ∧
    (enabled = true → ∀ d, AvailableWord mask bank d → ¬ Dominates mask target d w) ∧
    AdmissibleBuilds enabled mask target (w :: bank) ws

theorem monoAdmissible {mask : Nat} {bank values : List Nat}
    (build : MonoBuilds mask bank values) : AdmissibleBuilds false mask target bank values := by
  induction values generalizing bank with
  | nil => trivial
  | cons w ws ih => exact ⟨build.1, by simp, ih build.2⟩

theorem extractMonoPlan {enabled : Bool} {stock bank values : List Nat}
    (stockSub : ∀ w ∈ stock, w ∈ bank)
    (masked : ∀ w ∈ bank, Masked mask w)
    (build : AdmissibleBuilds enabled mask target bank values)
    (hit : AvailableWord mask (values ++ bank) target) (goal : properWord mask target) :
    ∃ k S, k ≤ values.length ∧ MonoPlan enabled mask target stock k S ∧ ∀ w ∈ S, w ∈ bank := by
  have mem := (hit.resolve_left goal.1).resolve_left goal.2
  induction values generalizing bank with
  | nil => exact ⟨0, {target}, Nat.zero_le _, ⟨rfl, goal⟩, by simpa using mem⟩
  | cons w ws ih =>
    have sub : ∀ v ∈ stock, v ∈ w :: bank := fun v hv => List.mem_cons_of_mem _ (stockSub v hv)
    have masked' : ∀ v ∈ w :: bank, Masked mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact maskedGate masked (Or.inr build.1)
      · exact masked _ hv
    have mem' : target ∈ ws ++ w :: bank := by
      simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using mem
    obtain ⟨k, S, hk, plan, hs⟩ := ih sub masked' build.2.2 (Or.inr (Or.inr mem')) mem'
    have dropped (h : w ∉ S ∨ w ∈ bank) : ∀ v ∈ S, v ∈ bank := by
      intro v hv
      rcases List.mem_cons.mp (hs v hv) with rfl | hv'
      · exact h.resolve_left (fun hn => hn hv)
      · exact hv'
    by_cases used : w ∈ S
    swap
    · exact ⟨k, S, by simp only [List.length_cons]; omega, plan, dropped (Or.inl used)⟩
    by_cases old : w ∈ bank
    · exact ⟨k, S, by simp only [List.length_cons]; omega, plan, dropped (Or.inr old)⟩
    have proper := liveWordProper (monoPlanLive plan) w used
    have binary : binaryWitness mask bank w := by
      obtain ⟨a, b, ha, hb, h | h⟩ := build.1
      · rw [h]
        refine (classifyBinary masked false ha hb).resolve_left ?_
        intro hr
        exact ((hr.resolve_left (by simpa only [binWord, Bool.false_eq_true, ite_false, ite_true, ← h] using old)) (by simpa only [binWord, Bool.false_eq_true, ite_false, ite_true, ← h] using proper))
      · rw [h]
        refine (classifyBinary masked true ha hb).resolve_left ?_
        intro hr
        exact ((hr.resolve_left (by simpa only [binWord, Bool.false_eq_true, ite_false, ite_true, ← h] using old)) (by simpa only [binWord, Bool.false_eq_true, ite_false, ite_true, ← h] using proper))
    obtain ⟨op, a, b, ha, hb, pa, pb, ab, rfl⟩ := binary
    let v := binWord op a b
    let U := S.erase v
    have bankU : ∀ x ∈ U, x ∈ bank := by
      intro x hx
      obtain ⟨ne, hx⟩ := Finset.mem_erase.mp hx
      exact (List.mem_cons.mp (hs x hx)).resolve_left ne
    have bankNew : ∀ x ∈ insert a (insert b U), x ∈ bank := by simpa using And.intro ha (And.intro hb bankU)
    have rule : DominanceRule enabled mask target stock (insert a (insert b U)) v := by
      intro on d hd
      apply build.2.1 on d
      rcases hd with hd | hd
      · exact Or.inr (Or.inr (bankNew d hd))
      · exact availableWeaken (fun y hy => Or.inr (Or.inr (stockSub y hy))) hd
    refine ⟨k+1, _, by simp only [List.length_cons]; omega,
      ⟨U,a,b,op,rfl,pa,pb,ab,fun h => old (bankNew _ h),fun h => old (stockSub _ h),rule,?_⟩, bankNew⟩
    simpa [U, v, Finset.insert_erase used] using plan

theorem keepFilterEq {S U : Finset Nat} {a b : Nat} (ab : a ≠ b)
    (eq : S = insert a (insert b U)) :
    S.filter (fun x => (decide (a ∈ U) = true ∨ x ≠ a) ∧
      (decide (b ∈ U) = true ∨ x ≠ b)) = U := by
  ext x
  rw [Finset.mem_filter, eq]
  by_cases ha : x = a
  · subst x; simp [ab]
  by_cases hb : x = b
  · subst x; simp [ab.symm]
  simp [ha, hb]

theorem monoLowerWeaken {mask target minimum : Nat} {old new : List Nat}
    (lower : MonoLower mask old target minimum) (supply : ∀ w ∈ new, AvailableWord mask old w) :
    MonoLower mask new target minimum := by
  intro values build hit
  apply lower values
  · clear hit lower
    induction values generalizing new old with
    | nil => trivial
    | cons v vs ih =>
      obtain ⟨a,b,ha,hb,g⟩ := build.1
      refine ⟨⟨a,b,availableWeaken supply ha,availableWeaken supply hb,g⟩, ih ?_ build.2⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inr List.mem_cons_self)
      · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)
  · apply availableWeaken _ hit
    intro w hw
    rcases List.mem_append.mp hw with hv | hn
    · exact Or.inr (Or.inr (List.mem_append_left _ hv))
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_append_right _ hx))) (supply _ hn)

namespace PackedRect

def domN (w d : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.land w 16777215) (Nat.sub 281474976710655 d)) 0 &&
  Nat.beq (Nat.land (Nat.land d (Nat.sub 281474976710655 w)) 281474959933440) 0

def blk (m : Bool) (w d : ℕ) : Bool := cond m (domN w d) (Nat.beq w d)

theorem land_compl (w : ℕ) : w &&& (281474976710655 - w) = 0 := by
  rcases lt_or_ge w (2 ^ 48) with h | h
  · apply Nat.eq_of_testBit_eq
    intro i
    have e : 281474976710655 - w = 2 ^ 48 - (w + 1) := by omega
    rw [e, Nat.testBit_and, Nat.testBit_two_pow_sub_succ h]
    cases w.testBit i <;> simp
  · have e : 281474976710655 - w = 0 := by omega
    simp [e]

theorem domN_refl (w : ℕ) : domN w w = true := by
  have h := land_compl w
  have h1 : Nat.land (Nat.land w 16777215) (Nat.sub 281474976710655 w) = 0 := by
    show (w &&& 16777215) &&& (281474976710655 - w) = 0
    rw [Nat.and_right_comm, h]; simp
  have h2 : Nat.land (Nat.land w (Nat.sub 281474976710655 w)) 281474959933440 = 0 := by
    show (w &&& (281474976710655 - w)) &&& 281474959933440 = 0
    rw [h]; simp
  unfold domN
  rw [h1, h2]
  rfl

theorem blk_refl (m : Bool) (w : ℕ) : blk m w w = true := by
  cases m
  · simp [blk]
  · simp [blk, domN_refl]

def Reach (m : Bool) : Finset Nat → Nat → Prop
  | D, 0 => D = {16777215}
  | D, k + 1 => D = {16777215} ∨ ∃ (u v w : Nat) (ka kb : Bool),
    u ∈ D ∧ v ∈ D ∧ (w = u &&& v ∨ w = u ||| v) ∧
    (∀ d ∈ D, blk m w d = false) ∧ True ∧
    Reach m (insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) k

theorem Reach.ind {m : Bool} {P : ∀ D k, Reach m D k → Prop}
    (done : ∀ k, P {16777215} k (by cases k <;> first | rfl | exact Or.inl rfl))
    (step : ∀ D k u v w (ka kb : Bool) (hu : u ∈ D) (hv : v ∈ D)
      (hw : w = u &&& v ∨ w = u ||| v) (hd : ∀ d ∈ D, blk m w d = false), True →
      (tail : Reach m (insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) k) →
      P (insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) k tail →
      P D (k + 1) (Or.inr ⟨u,v,w,ka,kb,hu,hv,hw,hd,trivial,tail⟩))
    {D k} (h : Reach m D k) : P D k h := by
  induction k generalizing D with
  | zero =>
    change D = {16777215} at h
    subst D
    exact done 0
  | succ k ih =>
    rcases h with he | ⟨u, v, w, ka, kb, hu, hv, gate, hd, hb, tail⟩
    · subst D
      exact done (k + 1)
    · exact step D k u v w ka kb hu hv gate hd hb tail (ih tail)

theorem Reach.card {m : Bool} {D : Finset ℕ} {k : ℕ} (h : Reach m D k) : D.card ≤ k + 1 := by
  induction h using Reach.ind with
  | done k => simp
  | step D k u v w ka kb hu hv hw hd hb _ ih =>
    have hwD : w ∉ D := fun hm => by
      have := hd w hm
      rw [blk_refl] at this
      exact Bool.noConfusion this
    have hwF : w ∉ D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)) :=
      fun hm => hwD (Finset.mem_of_mem_filter _ hm)
    rw [Finset.card_insert_of_notMem hwF] at ih
    have hsub : D ⊆ insert u (insert v
        (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) := by
      intro x hx
      by_cases h1 : x = u
      · simp [h1]
      by_cases h2 : x = v
      · simp [h2]
      simp [hx, h1, h2]
    have h2 := Finset.card_le_card hsub
    have h3 := Finset.card_insert_le u (insert v
        (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))))
    have h4 := Finset.card_insert_le v
        (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))
    omega

theorem tb4095 (i : ℕ) : (16777215 : ℕ).testBit i = decide (i < 24) := by
  have e : (16777215 : ℕ) = 2 ^ 24 - 1 := by norm_num
  rw [e, Nat.testBit_two_pow_sub_one]

theorem Reach.sep {m : Bool} {D : Finset ℕ} {k : ℕ} (h : Reach m D k) (e i : ℕ) (he : e < 24)
    (hi : 24 ≤ i) : ∃ w ∈ D, w.testBit e = true ∧ w.testBit i = false := by
  induction h using Reach.ind with
  | done k =>
    refine ⟨16777215, by simp, ?_, ?_⟩
    · rw [tb4095]; simpa using he
    · rw [tb4095]; simpa using hi
  | step D k u v w ka kb hu hv hw hd hb _ ih =>
    obtain ⟨x, hx, h1, h2⟩ := ih
    rcases Finset.mem_insert.mp hx with hxw | hx
    · subst hxw
      rcases hw with hw | hw
      · subst hw
        rw [Nat.testBit_and] at h1 h2
        cases hum : u.testBit i
        · exact ⟨u, hu, by simp_all, hum⟩
        · exact ⟨v, hv, by simp_all, by simp_all⟩
      · subst hw
        rw [Nat.testBit_or] at h1 h2
        cases hue : u.testBit e
        · exact ⟨v, hv, by simp_all, by simp_all⟩
        · exact ⟨u, hu, hue, by simp_all⟩
    · exact ⟨x, Finset.mem_of_mem_filter _ hx, h1, h2⟩

def tb (w e : ℕ) : Bool := !(Nat.beq (Nat.land (Nat.shiftRight w e) 1) 0)

theorem tb_eq (w e : ℕ) : tb w e = w.testBit e := by
  have h : Nat.land (Nat.shiftRight w e) 1 = 1 &&& (w >>> e) := Nat.and_comm _ _
  unfold tb Nat.testBit
  rw [h]
  generalize (1 &&& w >>> e) = X
  cases X <;> rfl

def rect (x J : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => Nat.lor (cond (tb x e) (Nat.shiftLeft J (Nat.mul 24 e)) 0) (rect x J e)

def rectW (x : ℕ) : ℕ := rect x (Nat.xor (Nat.shiftRight x 24) 16777215) 24

theorem rect_tb (x J i : ℕ) (hJ : J.testBit i = true) : ∀ n e : ℕ, e < n → x.testBit e = true →
    (rect x J n).testBit (24 * e + i) = true := by
  intro n
  induction n with
  | zero => intro e he; omega
  | succ n ih =>
    intro e he hx
    show ((cond (tb x n) (J <<< (24 * n)) 0) ||| rect x J n).testBit (24 * e + i) = true
    rw [Nat.testBit_or]
    by_cases hen : e = n
    · subst hen
      rw [tb_eq, hx]
      simp [Nat.testBit_shiftLeft, hJ]
    · rw [ih e (by omega) hx]
      simp

theorem rectW_tb (x e i : ℕ) (he : e < 24) (hi : i < 24) (h1 : x.testBit e = true)
    (h2 : x.testBit (24 + i) = false) : (rectW x).testBit (24 * e + i) = true := by
  apply rect_tb _ _ _ _ 24 e he h1
  show ((x >>> 24) ^^^ 16777215).testBit i = true
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, h2, tb4095]
  simp [hi]

theorem sep_bit {m : Bool} {D : Finset ℕ} {k : ℕ} (hR : Reach m D k) (p : ℕ) (hp : p < 576) :
    ∃ x ∈ D, (rectW x).testBit p = true := by
  obtain ⟨x, hx, h1, h2⟩ := hR.sep (p / 24) (24 + p % 24) (by omega) (by omega)
  refine ⟨x, hx, ?_⟩
  have := rectW_tb x (p / 24) (p % 24) (by omega) (Nat.mod_lt _ (by norm_num)) h1 h2
  rwa [Nat.div_add_mod] at this

def full : ℕ := ((((((((((((((((((((((((((((((((((4294967295 <<< 32) ||| 4294967295) <<< 32) ||| 4294967295) <<< 32) ||| 4294967295) <<< 32) ||| 4294967295) <<< 32) ||| 4294967295) <<< 32) ||| 4294967295) <<< 32) ||| 4294967295) <<< 32) ||| 4294967295) <<< 32) ||| 4294967295) <<< 32) ||| 4294967295) <<< 32) ||| 4294967295) <<< 32) ||| 4294967295) <<< 32) ||| 4294967295) <<< 32) ||| 4294967295) <<< 32) ||| 4294967295) <<< 32) ||| 4294967295) <<< 32) ||| 4294967295)

theorem full_eq : full = 2 ^ 576 - 1 := by decide +kernel

def covR (c : ℕ) : Bool := Nat.beq (Nat.land c full) full

theorem covR_of (c : ℕ) (h : ∀ p, p < 576 → c.testBit p = true) : covR c = true := by
  have e : Nat.land c full = full := by
    show c &&& full = full
    rw [full_eq]
    apply Nat.eq_of_testBit_eq
    intro p
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    by_cases hp : p < 576
    · simp [hp, h p hp]
    · simp [hp]
  unfold covR
  rw [e]
  exact Nat.beq_refl _

def orR : List ℕ → ℕ
  | [] => 0
  | x :: l => Nat.lor (rectW x) (orR l)

theorem orR_tb (p : ℕ) : ∀ l : List ℕ, ∀ x ∈ l, (rectW x).testBit p = true →
    (orR l).testBit p = true := by
  intro l
  induction l with
  | nil => intro x hx; simp at hx
  | cons a l ih =>
    intro x hx h
    show (rectW a ||| orR l).testBit p = true
    rw [Nat.testBit_or]
    rcases List.mem_cons.mp hx with hxa | hx
    · rw [← hxa, h]; rfl
    · rw [ih x hx h]; simp

theorem cover_sound {m : Bool} {l : List ℕ} {k : ℕ} (h : covR (orR l) = false) :
    ¬ Reach m l.toFinset k := by
  intro hR
  have : covR (orR l) = true := by
    apply covR_of
    intro p hp
    obtain ⟨x, hx, hb⟩ := sep_bit hR p hp
    exact orR_tb p l x (List.mem_toFinset.mp hx) hb
  rw [h] at this
  exact Bool.noConfusion this
def bor (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) b true a
def band (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) false b a
def bnot (a : Bool) : Bool := @Bool.rec (fun _ => Bool) true false a

theorem bor_eq (a b : Bool) : bor a b = (a || b) := by cases a <;> rfl
theorem band_eq (a b : Bool) : band a b = (a && b) := by cases a <;> rfl
theorem bnot_eq (a : Bool) : bnot a = !a := by cases a <;> rfl
def tb' (w e : ℕ) : Bool := bnot (Nat.beq (Nat.land (Nat.shiftRight w e) 1) 0)

theorem tb'_eq (w e : ℕ) : tb' w e = tb w e := by
  unfold tb' tb; rw [bnot_eq]

def rect' (x J n : ℕ) : ℕ :=
  @Nat.rec (fun _ => ℕ) 0
    (fun e ih => Nat.lor (@Bool.rec (fun _ => ℕ) 0 (Nat.shiftLeft J (Nat.mul 24 e)) (tb' x e)) ih) n

theorem rect'_eq (x J n : ℕ) : rect' x J n = rect x J n := by
  induction n with
  | zero => rfl
  | succ e ih =>
    show Nat.lor (@Bool.rec (fun _ => ℕ) 0 (Nat.shiftLeft J (Nat.mul 24 e)) (tb' x e)) (rect' x J e) =
      Nat.lor (cond (tb x e) (Nat.shiftLeft J (Nat.mul 24 e)) 0) (rect x J e)
    rw [ih, tb'_eq]
    cases tb x e <;> rfl

def rectW' (x : Nat) : Nat := rect' x ((x >>> 24) ^^^ 16777215) 24

theorem rectW'_eq (x : Nat) : rectW' x = rectW x := rect'_eq ..

theorem ite_p {c : Prop} [Decidable c] (a b : ℕ) (h : c) : (if c then a else b) = a := by
  split
  · rfl
  · contradiction

theorem ite_n {c : Prop} [Decidable c] (a b : ℕ) (h : ¬ c) : (if c then a else b) = b := by
  split
  · contradiction
  · rfl

theorem pw_forall {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ l : List α, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons x l ih =>
    intro h a ha b hb hab
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with ha' | ha'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact h.1 b hb'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · rw [hb']; exact hs _ _ (h.1 a ha')
      · exact ih h.2 a ha' b hb' hab

theorem kw_step (D D' : Finset ℕ) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D)
    (hf : ∀ e i, e < 24 → 24 ≤ i →
      f e i ∈ D' ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false)
    (hr : ∀ e i e' i', e < 24 → e' < 24 → 24 ≤ i → 24 ≤ i' → f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = true →
      u.testBit e = true ∧ u.testBit i = false)
    (hcv : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = false →
      v.testBit e = true ∧ v.testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    ∃ g : ℕ → ℕ → ℕ,
      (∀ e i, e < 24 → 24 ≤ i →
        g e i ∈ D ∧ (g e i).testBit e = true ∧ (g e i).testBit i = false) ∧
      (∀ e i e' i', e < 24 → e' < 24 → 24 ≤ i → 24 ≤ i' → g e i = g e' i' → g e i' = g e i) := by
  have hg : ∀ e i, e < 24 → 24 ≤ i → f e i = w →
      ((if f e i = w then (cond (c e i) u v) else f e i) = u ∧ c e i = true) ∨
      ((if f e i = w then (cond (c e i) u v) else f e i) = v ∧ c e i = false) := by
    intro e i _ _ h
    rw [ite_p _ _ (h)]
    cases c e i
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  refine ⟨fun e i => if f e i = w then (cond (c e i) u v) else f e i, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2, h3⟩ := hf e i he hi
    show (if f e i = w then (cond (c e i) u v) else f e i) ∈ D ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit e = true ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit i = false
    by_cases hw : f e i = w
    · rw [hw] at h2 h3
      rcases hg e i he hi hw with ⟨hx, hcc⟩ | ⟨hx, hcc⟩
      · rw [hx]; exact ⟨hu, hcu e i h2 h3 hcc⟩
      · rw [hx]; exact ⟨hv, hcv e i h2 h3 hcc⟩
    · rw [ite_n _ _ (hw)]; exact ⟨hsub _ h1 hw, h2, h3⟩
  · intro e i e' i' he he' hi hi' heq
    show (if f e i' = w then (cond (c e i') u v) else f e i') =
      (if f e i = w then (cond (c e i) u v) else f e i)
    have heq' : (if f e i = w then (cond (c e i) u v) else f e i) =
      (if f e' i' = w then (cond (c e' i') u v) else f e' i') := heq
    by_cases h1 : f e i = w
    · by_cases h2 : f e' i' = w
      · have h3 : f e i' = w := (hr e i e' i' he he' hi hi' (h1.trans h2.symm)).trans h1
        have hcc : c e i = c e' i' := by
          rcases hg e i he hi h1 with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
            rcases hg e' i' he' hi' h2 with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
          · rw [hx', hy']
          · exact absurd (hx.symm.trans (heq'.trans hy)) huv
          · exact absurd (hy.symm.trans (heq'.symm.trans hx)) huv
          · rw [hx', hy']
        rw [ite_p _ _ (h3), ite_p _ _ (h1), hc e i e' i' hcc]
      · exfalso
        rw [ite_n _ _ (h2)] at heq'
        have hm := (hf e' i' he' hi').1
        rcases hg e i he hi h1 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, heq']; exact hm)
        · exact hvD (by rw [← hx, heq']; exact hm)
    · by_cases h2 : f e' i' = w
      · exfalso
        rw [ite_n _ _ (h1)] at heq'
        have hm := (hf e i he hi).1
        rcases hg e' i' he' hi' h2 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, ← heq']; exact hm)
        · exact hvD (by rw [← hx, ← heq']; exact hm)
      · have h1n : (if f e i = w then (cond (c e i) u v) else f e i) = f e i := ite_n _ _ h1
        have h2n : (if f e' i' = w then (cond (c e' i') u v) else f e' i') = f e' i' := ite_n _ _ h2
        rw [h1n, h2n] at heq'
        have h3 := hr e i e' i' he he' hi hi' heq'
        have h3n : ¬ f e i' = w := by rw [h3]; exact h1
        rw [h1n, ite_n _ _ (h3n)]
        exact h3

theorem size_lb2 (D : Finset ℕ) (u v : ℕ) (ka kb : Bool) :
    D.card ≤ (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))).card +
      (cond ka 0 1 + cond kb 0 1) := by
  have hsub : D ⊆ (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))) ∪
      ((cond ka ∅ {u}) ∪ (cond kb ∅ {v})) := by
    intro x hx
    by_cases h1 : x = u <;> by_cases h2 : x = v <;> cases ka <;> cases kb <;> simp_all
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))
    ((cond ka ∅ {u}) ∪ (cond kb ∅ {v}))
  have h3 := Finset.card_union_le (cond ka (∅ : Finset ℕ) {u}) (cond kb ∅ {v})
  have h4 : (cond ka (∅ : Finset ℕ) {u}).card = cond ka 0 1 := by cases ka <;> simp
  have h5 : (cond kb (∅ : Finset ℕ) {v}).card = cond kb 0 1 := by cases kb <;> simp
  omega

theorem and_cu (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem and_cv (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cu (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cv (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem Reach.kw {m : Bool} {D : Finset ℕ} {k : ℕ} (h : Reach m D k) (ht : D.card = k + 1) :
    ∃ f : ℕ → ℕ → ℕ,
      (∀ e i, e < 24 → 24 ≤ i →
        f e i ∈ D ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
      (∀ e i e' i', e < 24 → e' < 24 → 24 ≤ i → 24 ≤ i' → f e i = f e' i' → f e i' = f e i) := by
  induction h using Reach.ind with
  | done k =>
    refine ⟨fun _ _ => 16777215, ?_, ?_⟩
    · intro e i he hi
      refine ⟨by simp, ?_, ?_⟩
      · rw [tb4095]; simpa using he
      · rw [tb4095]; simpa using hi
    · intros; rfl
  | step D k u v w ka kb hu hv hw hd hb hR ih =>
    have hwD : w ∉ D := fun hm => by
      have := hd w hm
      rw [blk_refl] at this
      exact Bool.noConfusion this
    have hwu : w ≠ u := fun h => hwD (h ▸ hu)
    have hwv : w ≠ v := fun h => hwD (h ▸ hv)
    have huv : u ≠ v := by
      rintro rfl
      rcases hw with hw | hw
      · rw [Nat.and_self] at hw; exact hwu hw
      · rw [Nat.or_self] at hw; exact hwu hw
    have hwF : w ∉ D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)) :=
      fun hm => hwD (Finset.mem_of_mem_filter _ hm)
    have hkk : ka = false ∧ kb = false := by
      have h1 := hR.card
      rw [Finset.card_insert_of_notMem hwF] at h1
      have h2 := size_lb2 D u v ka kb
      generalize (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))).card = c at h1 h2
      cases ka <;> cases kb
      · exact ⟨rfl, rfl⟩
      · exfalso
        have h2' : D.card ≤ c + (1 + 0) := h2
        omega
      · exfalso
        have h2' : D.card ≤ c + (0 + 1) := h2
        omega
      · exfalso
        have h2' : D.card ≤ c + (0 + 0) := h2
        omega
    obtain ⟨rfl, rfl⟩ := hkk
    have h1 := hR.card
    rw [Finset.card_insert_of_notMem hwF] at h1
    have h2 : D.card ≤ (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v))).card + (1 + 1) :=
      size_lb2 D u v false false
    have hc : (insert w (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v)))).card = k + 1 := by
      rw [Finset.card_insert_of_notMem hwF]; omega
    obtain ⟨f, hf, hr⟩ := ih hc
    have huD : u ∉ insert w (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v))) := by
      intro hm
      rcases Finset.mem_insert.mp hm with h | h
      · exact hwu h.symm
      · have := (Finset.mem_filter.mp h).2.1
        simp at this
    have hvD : v ∉ insert w (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v))) := by
      intro hm
      rcases Finset.mem_insert.mp hm with h | h
      · exact hwv h.symm
      · have := (Finset.mem_filter.mp h).2.2
        simp at this
    have hsub : ∀ x ∈ insert w (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v))), x ≠ w → x ∈ D := by
      intro x hx hxw
      rcases Finset.mem_insert.mp hx with h | h
      · exact absurd h hxw
      · exact Finset.mem_of_mem_filter _ h
    rcases hw with rfl | rfl
    · exact kw_step D _ u v (u &&& v) (fun _ i => !(u.testBit i)) f hu hv huv huD hvD hsub hf hr
        (fun e i h1 h2 h3 => and_cu u v e i h1 h2 h3) (fun e i h1 h2 h3 => and_cv u v e i h1 h2 h3)
        (fun e i e' i' h => h.symm)
    · exact kw_step D _ u v (u ||| v) (fun e _ => u.testBit e) f hu hv huv huD hvD hsub hf hr
        (fun e i h1 h2 h3 => or_cu u v e i h1 h2 h3) (fun e i h1 h2 h3 => or_cv u v e i h1 h2 h3)
        (fun e i e' i' _ => rfl)

theorem tb_land (a b q : ℕ) : (Nat.land a b).testBit q = (a.testBit q && b.testBit q) :=
  Nat.testBit_and a b q

theorem tb_lor (a b q : ℕ) : (Nat.lor a b).testBit q = (a.testBit q || b.testBit q) :=
  Nat.testBit_or a b q

theorem tb_xor (a b q : ℕ) : (Nat.xor a b).testBit q = Bool.xor (a.testBit q) (b.testBit q) :=
  Nat.testBit_xor a b q

theorem full_tb (q : ℕ) : full.testBit q = decide (q < 576) := by
  rw [full_eq, Nat.testBit_two_pow_sub_one]

theorem land_sub (h a : ℕ) (H : ∀ q, h.testBit q = true → a.testBit q = true) :
    Nat.land h a = h := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land]
  cases hh : h.testBit q
  · rfl
  · rw [H q hh]; rfl

theorem land_disj (a h : ℕ) (H : ∀ q, a.testBit q = true → h.testBit q = true → False) :
    Nat.land a h = 0 := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land, Nat.zero_testBit]
  cases ha : a.testBit q
  · rfl
  · cases hh : h.testBit q
    · rfl
    · exact (H q ha hh).elim

def orS (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftRight x s)

def orSL (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft x s)

theorem orS_tb (x s q : ℕ) : (orS x s).testBit q = (x.testBit q || x.testBit (s + q)) := by
  show (x ||| x >>> s).testBit q = _
  rw [Nat.testBit_or, Nat.testBit_shiftRight]

theorem orSL_tb (x s q : ℕ) :
    (orSL x s).testBit q = (x.testBit q || (decide (s ≤ q) && x.testBit (q - s))) := by
  show (x ||| x <<< s).testBit q = _
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]

theorem orS_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ p.testBit (k * j + q) = true) (q : ℕ)
    (h : (orS x (k * s)).testBit q = true) : ∃ j, j < n + s ∧ p.testBit (k * j + q) = true := by
  rw [orS_tb, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨j, hj, hp⟩ := hx q h
    exact ⟨j, by omega, hp⟩
  · obtain ⟨j, hj, hp⟩ := hx _ h
    refine ⟨j + s, by omega, ?_⟩
    rw [Nat.mul_add, Nat.add_assoc]; exact hp

theorem orSL_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true)
    (q : ℕ) (h : (orSL x (k * s)).testBit q = true) :
    ∃ j, j < n + s ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true := by
  rw [orSL_tb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨hs, h⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx q h
    exact ⟨j, by omega, hq, hp⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx _ h
    have e : q - k * (j + s) = q - k * s - k * j := by rw [Nat.mul_add]; omega
    refine ⟨j + s, by omega, ?_, ?_⟩
    · rw [Nat.mul_add]; omega
    · rw [e]; exact hp

def rowM : ℕ := ((((((((((((((((((((((((((((((((((256 <<< 32) ||| 65536) <<< 32) ||| 16777217) <<< 32) ||| 256) <<< 32) ||| 65536) <<< 32) ||| 16777217) <<< 32) ||| 256) <<< 32) ||| 65536) <<< 32) ||| 16777217) <<< 32) ||| 256) <<< 32) ||| 65536) <<< 32) ||| 16777217) <<< 32) ||| 256) <<< 32) ||| 65536) <<< 32) ||| 16777217) <<< 32) ||| 256) <<< 32) ||| 65536) <<< 32) ||| 16777217)

theorem rowM_tb (q : ℕ) (h : rowM.testBit q = true) : q < 576 ∧ q % 24 = 0 := by
  have hlt : q < 576 := by
    by_contra hq
    have h0 : rowM.testBit q = false := by
      apply Nat.testBit_lt_two_pow
      have h1 : rowM < 2 ^ 576 := by decide +kernel
      have h2 : (2 : ℕ) ^ 576 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [h0] at h
    exact Bool.noConfusion h
  have hall : ∀ q : ℕ, q < 576 → rowM.testBit q = true → q % 24 = 0 := by decide +kernel
  exact ⟨hlt, hall q hlt h⟩

def rowsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS (orS p 12) 6) 3) 1) 1) rowM

def colsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS (orS p 288) 144) 72) 24) 24) 16777215

def hullC (p : ℕ) : ℕ :=
  Nat.land (orSL (orSL (orSL (orSL (orSL (rowsOf p) 12) 6) 3) 1) 1)
    (orSL (orSL (orSL (orSL (orSL (colsOf p) 288) 144) 72) 24) 24)

def hull (p : ℕ) : ℕ := hullC (Nat.land p full)

theorem rowsOf_tb (p q : ℕ) (h : (rowsOf p).testBit q = true) :
    (q < 576 ∧ q % 24 = 0) ∧ ∃ j, j < 24 ∧ p.testBit (j + q) = true := by
  unfold rowsOf at h
  rw [tb_land, Bool.and_eq_true] at h
  refine ⟨rowM_tb q h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (1 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 1 p _ 1 12 h0
  have h2 := orS_ex 1 p _ _ 6 h1
  have h3 := orS_ex 1 p _ _ 3 h2
  have h4 := orS_ex 1 p _ _ 1 h3
  have h5 := orS_ex 1 p _ _ 1 h4
  obtain ⟨j, hj, hp⟩ := h5 q h.1
  exact ⟨j, by omega, by simpa using hp⟩

theorem colsOf_tb (p q : ℕ) (h : (colsOf p).testBit q = true) :
    q < 24 ∧ ∃ j, j < 24 ∧ p.testBit (24 * j + q) = true := by
  unfold colsOf at h
  rw [tb_land, Bool.and_eq_true, tb4095, decide_eq_true_eq] at h
  refine ⟨h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (24 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 24 p _ 1 12 h0
  have h2 := orS_ex 24 p _ _ 6 h1
  have h3 := orS_ex 24 p _ _ 3 h2
  have h4 := orS_ex 24 p _ _ 1 h3
  have h5 := orS_ex 24 p _ _ 1 h4
  obtain ⟨j, hj, hp⟩ := h5 q h.1
  exact ⟨j, by omega, hp⟩

theorem hullC_spec (p : ℕ) (hp : ∀ q, p.testBit q = true → q < 576) (q : ℕ)
    (h : (hullC p).testBit q = true) :
    q < 576 ∧ ∃ i e', i < 24 ∧ e' < 24 ∧ p.testBit (24 * (q / 24) + i) = true ∧
      p.testBit (24 * e' + q % 24) = true := by
  unfold hullC at h
  rw [tb_land, Bool.and_eq_true] at h
  obtain ⟨hR, hC⟩ := h
  have r0 : ∀ q, (rowsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 1 * j ≤ q ∧ (rowsOf p).testBit (q - 1 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have r1 := orSL_ex 1 (rowsOf p) _ 1 12 r0
  have r2 := orSL_ex 1 (rowsOf p) _ _ 6 r1
  have r3 := orSL_ex 1 (rowsOf p) _ _ 3 r2
  have r4 := orSL_ex 1 (rowsOf p) _ _ 1 r3
  have r5 := orSL_ex 1 (rowsOf p) _ _ 1 r4
  obtain ⟨j, hj, hjq, hr⟩ := r5 q hR
  obtain ⟨⟨hb, hm⟩, i, hi, hpi⟩ := rowsOf_tb p _ hr
  have c0 : ∀ q, (colsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 24 * j ≤ q ∧ (colsOf p).testBit (q - 24 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have c1 := orSL_ex 24 (colsOf p) _ 1 12 c0
  have c2 := orSL_ex 24 (colsOf p) _ _ 6 c1
  have c3 := orSL_ex 24 (colsOf p) _ _ 3 c2
  have c4 := orSL_ex 24 (colsOf p) _ _ 1 c3
  have c5 := orSL_ex 24 (colsOf p) _ _ 1 c4
  obtain ⟨j', hj', hjq', hc⟩ := c5 q hC
  obtain ⟨hlt, e', he', hpe⟩ := colsOf_tb p _ hc
  have e1 : i + (q - 1 * j) = 24 * (q / 24) + i := by omega
  have e2 : q - 24 * j' = q % 24 := by omega
  rw [e1] at hpi
  rw [e2] at hpe
  have hb' := hp _ hpe
  exact ⟨by omega, i, e', hi, by omega, hpi, hpe⟩

theorem hull_spec (p q : ℕ) (h : (hull p).testBit q = true) :
    q < 576 ∧ ∃ i e', i < 24 ∧ e' < 24 ∧ p.testBit (24 * (q / 24) + i) = true ∧
      p.testBit (24 * e' + q % 24) = true := by
  have hp : ∀ q, (Nat.land p full).testBit q = true → q < 576 := by
    intro q hq
    rw [tb_land, full_tb, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.2
  obtain ⟨h1, i, e', hi, he, ha, hb⟩ := hullC_spec _ hp q h
  rw [tb_land, Bool.and_eq_true] at ha hb
  exact ⟨h1, i, e', hi, he, ha.1, hb.1⟩

def tw : List ℕ → ℕ → ℕ → ℕ
  | [], _, t => t
  | a :: l, o, t => tw l (Nat.lor o a) (Nat.lor t (Nat.land o a))

def priv (t a : ℕ) : ℕ := hull (Nat.land a (Nat.xor t full))

def hullsOK (t : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: l, acc => Nat.beq (Nat.land (priv t a) a) (priv t a) &&
      (Nat.beq (Nat.land acc (priv t a)) 0 && hullsOK t l (Nat.lor acc (priv t a)))

def avOK1 (as : List ℕ) : Bool := hullsOK (tw as 0 0) as 0

def orL : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.lor a (orL l)

def rectOK1 (l : List ℕ) : Bool := avOK1 (l.map rectW)

def IsRect (R : ℕ → Prop) : Prop :=
  ∀ e i e' i' : ℕ, e < 24 → i < 24 → e' < 24 → i' < 24 →
    R (24 * e + i) → R (24 * e' + i') → R (24 * e + i')

def Part (zs : List ((ℕ → Prop) × ℕ)) : Prop :=
  (∀ z ∈ zs, IsRect z.1) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → q < 576) ∧
  (zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False)) ∧
  (∀ q, q < 576 → ∃ z ∈ zs, z.1 q) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true)

theorem Part.rect {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, IsRect z.1 := h.1

theorem Part.disj {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) := h.2.2.1

theorem Part.cov {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ q, q < 576 → ∃ z ∈ zs, z.1 q := h.2.2.2.1

theorem Part.sub {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true := h.2.2.2.2

theorem tw_spec (q : ℕ) : ∀ (as : List ℕ) (o t : ℕ), (tw as o t).testBit q = false →
    t.testBit q = false ∧ (o.testBit q = true → ∀ a ∈ as, a.testBit q = false) ∧
    as.Pairwise (fun a b => ¬ (a.testBit q = true ∧ b.testBit q = true)) := by
  intro as
  induction as with
  | nil => intro o t h; exact ⟨h, fun _ a ha => by simp at ha, List.Pairwise.nil⟩
  | cons a l ih =>
    intro o t h
    obtain ⟨h1, h2, h3⟩ := ih (Nat.lor o a) (Nat.lor t (Nat.land o a)) h
    rw [tb_lor, Bool.or_eq_false_iff, tb_land] at h1
    refine ⟨h1.1, ?_, ?_⟩
    · intro ho b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · have h4 := h1.2
        rw [ho] at h4
        simpa using h4
      · exact h2 (by rw [tb_lor, ho]; rfl) b hb
    · refine List.pairwise_cons.mpr ⟨?_, h3⟩
      intro b hb hab
      have h4 := h2 (by rw [tb_lor, hab.1]; simp) b hb
      rw [h4] at hab
      exact Bool.noConfusion hab.2

theorem priv_in {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) : ∀ z ∈ zs, ∀ q,
    (priv (tw (zs.map Prod.snd) 0 0) z.2).testBit q = true → z.1 q := by
  intro z hz q hq
  obtain ⟨hq144, i, e', hi, he', ha, hb⟩ := hull_spec _ q hq
  have key : ∀ x, x < 576 →
      (Nat.land z.2 (Nat.xor (tw (zs.map Prod.snd) 0 0) full)).testBit x = true → z.1 x := by
    intro x hx hbit
    rw [tb_land, tb_xor, full_tb, Bool.and_eq_true] at hbit
    obtain ⟨hzx, ht⟩ := hbit
    have ht' : (tw (zs.map Prod.snd) 0 0).testBit x = false := by simpa [hx] using ht
    obtain ⟨_, _, hpw⟩ := tw_spec x _ 0 0 ht'
    rw [List.pairwise_map] at hpw
    obtain ⟨z', hz', hzq⟩ := hP.cov x hx
    by_cases hzz : z' = z
    · rw [← hzz]; exact hzq
    · exfalso
      exact pw_forall (fun a b h h' => h ⟨h'.2, h'.1⟩) zs hpw z' hz' z hz hzz
        ⟨hP.sub z' hz' x hzq, hzx⟩
  have h1 := key _ (by omega) ha
  have h2 := key _ (by omega) hb
  have h3 := hP.rect z hz (q / 24) i e' (q % 24) (by omega) hi he' (Nat.mod_lt _ (by norm_num))
    h1 h2
  rwa [Nat.div_add_mod] at h3

theorem hullsOK_sound (t : ℕ) : ∀ (zs : List ((ℕ → Prop) × ℕ)) (acc : ℕ),
    (∀ z ∈ zs, ∀ q, (priv t z.2).testBit q = true → z.1 q) →
    (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true) →
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) →
    (∀ q, acc.testBit q = true → ∀ z ∈ zs, ¬ z.1 q) →
    hullsOK t (zs.map Prod.snd) acc = true := by
  intro zs
  induction zs with
  | nil => intros; rfl
  | cons z zs ih =>
    intro acc hh hs hd ha
    rw [List.pairwise_cons] at hd
    have hz := hh z List.mem_cons_self
    have e1 := land_sub _ _ (fun q hq => hs z List.mem_cons_self q (hz q hq))
    have e2 := land_disj acc (priv t z.2) (fun q h1 h2 => ha q h1 z List.mem_cons_self (hz q h2))
    have e3 := ih (Nat.lor acc (priv t z.2)) (fun z' hz' => hh z' (List.mem_cons_of_mem _ hz'))
      (fun z' hz' => hs z' (List.mem_cons_of_mem _ hz')) hd.2 (fun q hq z' hz' hz'q => by
        rw [tb_lor, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact ha q hq z' (List.mem_cons_of_mem _ hz') hz'q
        · exact hd.1 z' hz' q (hz q hq) hz'q)
    show (Nat.beq (Nat.land (priv t z.2) z.2) (priv t z.2) &&
      (Nat.beq (Nat.land acc (priv t z.2)) 0 &&
        hullsOK t (zs.map Prod.snd) (Nat.lor acc (priv t z.2)))) = true
    rw [e1, e2, e3, Nat.beq_refl]
    rfl

theorem avOK1_sound {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    avOK1 (zs.map Prod.snd) = true :=
  hullsOK_sound _ zs 0 (priv_in hP) hP.sub hP.disj (fun q hq => by simp at hq)

theorem orL_tb' (q : ℕ) : ∀ as : List ℕ, ∀ a ∈ as, a.testBit q = true →
    (orL as).testBit q = true := by
  intro as
  induction as with
  | nil => intro a ha; simp at ha
  | cons b l ih =>
    intro a ha h
    show (Nat.lor b (orL l)).testBit q = true
    rw [tb_lor]
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [h]; rfl
    · rw [ih a ha h]; simp

theorem Part.covR {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    covR (orL (zs.map Prod.snd)) = true := by
  apply covR_of
  intro q hq
  obtain ⟨z, hz, hzq⟩ := hP.cov q hq
  exact orL_tb' q _ z.2 (List.mem_map.mpr ⟨z, hz, rfl⟩) (hP.sub z hz q hzq)

theorem part_of_reach {m : Bool} {l : List ℕ} {k : ℕ} (hnd : l.Nodup) (hlen : l.length = k + 1)
    (hR : Reach m l.toFinset k) :
    ∃ zs : List ((ℕ → Prop) × ℕ), zs.map Prod.snd = l.map rectW ∧ Part zs := by
  have hc : l.toFinset.card = k + 1 := by rw [List.toFinset_card_of_nodup hnd, hlen]
  obtain ⟨f, hf, hr⟩ := hR.kw hc
  refine ⟨l.map (fun w => ((fun q => q < 576 ∧ f (q / 24) (24 + q % 24) = w), rectW w)), ?_, ?_⟩
  · rw [List.map_map]
    rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      intro e i e' i' he hi he' hi' h1 h2
      have h1' : f ((24 * e + i) / 24) (24 + (24 * e + i) % 24) = w := h1.2
      have h2' : f ((24 * e' + i') / 24) (24 + (24 * e' + i') % 24) = w := h2.2
      have e1 : (24 * e + i) / 24 = e := by omega
      have e2 : (24 * e + i) % 24 = i := by omega
      have e3 : (24 * e' + i') / 24 = e' := by omega
      have e4 : (24 * e' + i') % 24 = i' := by omega
      have e5 : (24 * e + i') / 24 = e := by omega
      have e6 : (24 * e + i') % 24 = i' := by omega
      rw [e1, e2] at h1'
      rw [e3, e4] at h2'
      show 24 * e + i' < 576 ∧ f ((24 * e + i') / 24) (24 + (24 * e + i') % 24) = w
      rw [e5, e6]
      exact ⟨by omega, (hr e (24 + i) e' (24 + i') he he' (by omega) (by omega)
        (h1'.trans h2'.symm)).trans h1'⟩
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) hnd
    · intro q hq
      have h := (hf (q / 24) (24 + q % 24) (by omega) (by omega)).1
      exact ⟨_, List.mem_map.mpr ⟨_, List.mem_toFinset.mp h, rfl⟩, hq, rfl⟩
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      have hq1 : q < 576 := hq.1
      have hq2 : f (q / 24) (24 + q % 24) = w := hq.2
      have h := hf (q / 24) (24 + q % 24) (by omega) (by omega)
      rw [hq2] at h
      have h3 := rectW_tb w (q / 24) (q % 24) (by omega) (Nat.mod_lt _ (by norm_num)) h.2.1 h.2.2
      rwa [Nat.div_add_mod] at h3

theorem rectOK1_sound {m : Bool} {l : List ℕ} {k : ℕ} (hnd : l.Nodup) (hlen : l.length = k + 1)
    (hR : Reach m l.toFinset k) : rectOK1 l = true := by
  obtain ⟨zs, he, hP⟩ := part_of_reach hnd hlen hR
  unfold rectOK1
  rw [← he]
  exact avOK1_sound hP

def tw' (l : List ℕ) : ℕ → ℕ → ℕ :=
  @List.rec ℕ (fun _ => ℕ → ℕ → ℕ) (fun _ t => t)
    (fun a _ ih o t => ih (Nat.lor o a) (Nat.lor t (Nat.land o a))) l

theorem tw'_eq (l : List ℕ) : ∀ o t : ℕ, tw' l o t = tw l o t := by
  induction l with
  | nil => intro o t; rfl
  | cons a l ih =>
    intro o t
    show tw' l (Nat.lor o a) (Nat.lor t (Nat.land o a)) = tw l (Nat.lor o a) (Nat.lor t (Nat.land o a))
    exact ih _ _

def hullsOK' (t : ℕ) (l : List ℕ) : ℕ → Bool :=
  @List.rec ℕ (fun _ => ℕ → Bool) (fun _ => true)
    (fun a _ ih acc => (fun h => band (Nat.beq (Nat.land h a) h)
      (band (Nat.beq (Nat.land acc h) 0) (ih (Nat.lor acc h)))) (priv t a)) l

theorem hullsOK'_eq (t : ℕ) (l : List ℕ) : ∀ acc : ℕ, hullsOK' t l acc = hullsOK t l acc := by
  induction l with
  | nil => intro acc; rfl
  | cons a l ih =>
    intro acc
    show band (Nat.beq (Nat.land (priv t a) a) (priv t a))
      (band (Nat.beq (Nat.land acc (priv t a)) 0) (hullsOK' t l (Nat.lor acc (priv t a)))) =
      (Nat.beq (Nat.land (priv t a) a) (priv t a) &&
        (Nat.beq (Nat.land acc (priv t a)) 0 && hullsOK t l (Nat.lor acc (priv t a))))
    rw [ih, band_eq, band_eq]

def mapW' (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) [] (fun x _ ih => rectW' x :: ih) l

theorem mapW'_eq (l : List ℕ) : mapW' l = l.map rectW := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show rectW' x :: mapW' l = rectW x :: l.map rectW
    rw [ih, rectW'_eq]
def Pc (x e i : ℕ) : Prop := x.testBit e = true ∧ x.testBit i = false

def IsRect2 (S : ℕ → ℕ → Prop) : Prop := ∀ e i e' i' : ℕ, S e i → S e' i' → S e i'

theorem pc_rect (x : ℕ) : IsRect2 (Pc x) := fun _ _ _ _ h1 h2 => ⟨h1.1, h2.2⟩

def KS (D : Finset ℕ) (j : ℕ) (f : ℕ → ℕ → ℕ) (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ)
    (Pi : ℕ → ℕ → ℕ → Prop) : Prop :=
  (∀ e i, e < 24 → 24 ≤ i → f e i ∈ D ∧ env (f e i) e i) ∧
  (∀ x ∈ D, IsRect2 (env x)) ∧
  (∀ x ∈ D, ∀ e i, env x e i → Pc x e i) ∧
  (∀ x ∈ D, ∀ y ∈ D, x ≠ y → c x = c y → ∀ e i, env x e i → env y e i → False) ∧
  (∀ x ∈ D, 1 ≤ c x → ∀ e i, env x e i → Pi (c x) e i) ∧
  (∀ n, IsRect2 (Pi n)) ∧
  (∀ n e i, 1 ≤ n → Pi n e i → ∃ y ∈ D, 1 ≤ c y ∧ c y ≤ n ∧ Pc y e i) ∧
  (∀ x ∈ D, c x ≤ j)

theorem KS.own {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ e i, e < 24 → 24 ≤ i → f e i ∈ D ∧ env (f e i) e i := h.1

theorem KS.envR {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ x ∈ D, IsRect2 (env x) := h.2.1

theorem KS.envP {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ x ∈ D, ∀ e i, env x e i → Pc x e i := h.2.2.1

theorem KS.s1 {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ x ∈ D, ∀ y ∈ D, x ≠ y → c x = c y → ∀ e i, env x e i → env y e i → False := h.2.2.2.1

theorem KS.s2 {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ x ∈ D, 1 ≤ c x → ∀ e i, env x e i → Pi (c x) e i := h.2.2.2.2.1

theorem KS.piR {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ n, IsRect2 (Pi n) := h.2.2.2.2.2.1

theorem KS.s3 {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ n e i, 1 ≤ n → Pi n e i → ∃ y ∈ D, 1 ≤ c y ∧ c y ≤ n ∧ Pc y e i := h.2.2.2.2.2.2.1

theorem KS.lab {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ x ∈ D, c x ≤ j := h.2.2.2.2.2.2.2

theorem ks_done : KS {16777215} 0 (fun _ _ => 16777215) (fun _ e i => Pc 16777215 e i) (fun _ => 0)
    (fun _ _ _ => False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e i he hi
    refine ⟨by simp, ?_, ?_⟩
    · rw [tb4095]; simpa using he
    · rw [tb4095]; simpa using hi
  · intro x _; exact pc_rect 16777215
  · intro x hx e i h
    rw [Finset.mem_singleton.mp hx]; exact h
  · intro x hx y hy hxy
    exact absurd ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) hxy
  · intro x _ h; simp at h
  · intro n e i e' i' h; exact h.elim
  · intro n e i _ h; exact h.elim
  · intro x _; exact le_rfl

def shiftL (c : ℕ → ℕ) (x y : ℕ) : ℕ := if y = x then 1 else if c y = 0 then 0 else c y + 1

theorem shiftL_self (c : ℕ → ℕ) (x : ℕ) : shiftL c x x = 1 := by
  unfold shiftL; exact ite_p _ _ rfl

theorem shiftL_ne (c : ℕ → ℕ) (x y : ℕ) (h : y ≠ x) :
    (c y = 0 ∧ shiftL c x y = 0) ∨ (1 ≤ c y ∧ shiftL c x y = c y + 1) := by
  unfold shiftL
  rw [ite_n _ _ h]
  by_cases h0 : c y = 0
  · rw [ite_p _ _ h0]; exact Or.inl ⟨h0, rfl⟩
  · rw [ite_n _ _ h0]; exact Or.inr ⟨by omega, rfl⟩

theorem KS.promote {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) (x : ℕ) (hxD : x ∈ D) :
    KS D (j + 1) f (fun y e i => (y = x ∧ Pc x e i) ∨ (y ≠ x ∧ env y e i)) (shiftL c x)
      (fun n e i => (n = 1 ∧ Pc x e i) ∨ (2 ≤ n ∧ Pi (n - 1) e i)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2⟩ := h.own e i he hi
    refine ⟨h1, ?_⟩
    by_cases hx : f e i = x
    · exact Or.inl ⟨hx, hx ▸ h.envP _ h1 e i h2⟩
    · exact Or.inr ⟨hx, h2⟩
  · intro y hy e i e' i' h1 h2
    rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1⟩ <;> rcases h2 with ⟨hx', h2⟩ | ⟨hx', h2⟩
    · exact Or.inl ⟨hx, pc_rect x e i e' i' h1 h2⟩
    · exact absurd hx hx'
    · exact absurd hx' hx
    · exact Or.inr ⟨hx, h.envR y hy e i e' i' h1 h2⟩
  · intro y hy e i h1
    rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1⟩
    · rw [hx]; exact h1
    · exact h.envP y hy e i h1
  · intro y hy z hz hyz hc e i h1 h2
    by_cases hyx : y = x
    · have hzx : z ≠ x := fun hh => hyz (hyx.trans hh.symm)
      rw [hyx, shiftL_self] at hc
      rcases shiftL_ne c x z hzx with ⟨_, h3⟩ | ⟨_, h3⟩ <;> omega
    · by_cases hzx : z = x
      · rw [hzx, shiftL_self] at hc
        rcases shiftL_ne c x y hyx with ⟨_, h3⟩ | ⟨_, h3⟩ <;> omega
      · have hcc : c y = c z := by
          rcases shiftL_ne c x y hyx with ⟨_, h3⟩ | ⟨_, h3⟩ <;>
            rcases shiftL_ne c x z hzx with ⟨_, h4⟩ | ⟨_, h4⟩ <;> omega
        rcases h1 with ⟨hx, _⟩ | ⟨_, h1⟩
        · exact hyx hx
        · rcases h2 with ⟨hx, _⟩ | ⟨_, h2⟩
          · exact hzx hx
          · exact h.s1 y hy z hz hyz hcc e i h1 h2
  · intro y hy hc e i h1
    rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1⟩
    · rw [hx, shiftL_self]; exact Or.inl ⟨rfl, h1⟩
    · rcases shiftL_ne c x y hx with ⟨_, h3⟩ | ⟨h4, h3⟩
      · omega
      · rw [h3]
        refine Or.inr ⟨by omega, ?_⟩
        rw [Nat.add_sub_cancel]
        exact h.s2 y hy h4 e i h1
  · intro n e i e' i' h1 h2
    rcases h1 with ⟨hn, h1⟩ | ⟨hn, h1⟩ <;> rcases h2 with ⟨hn', h2⟩ | ⟨hn', h2⟩
    · exact Or.inl ⟨hn, pc_rect x e i e' i' h1 h2⟩
    · omega
    · omega
    · exact Or.inr ⟨hn, h.piR _ e i e' i' h1 h2⟩
  · intro n e i hn h1
    rcases h1 with ⟨hn1, h1⟩ | ⟨hn2, h1⟩
    · exact ⟨x, hxD, by rw [shiftL_self], by rw [shiftL_self]; omega, h1⟩
    · obtain ⟨y, hy, h3, h4, h5⟩ := h.s3 (n - 1) e i (by omega) h1
      by_cases hyx : y = x
      · exact ⟨y, hy, by rw [hyx, shiftL_self], by rw [hyx, shiftL_self]; omega, h5⟩
      · rcases shiftL_ne c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩
        · omega
        · exact ⟨y, hy, by omega, by omega, h5⟩
  · intro y hy
    have := h.lab y hy
    by_cases hyx : y = x
    · rw [hyx, shiftL_self]; omega
    · rcases shiftL_ne c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩ <;> omega

def Prom (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ) (w x : ℕ) : Prop :=
  (∀ e i, Pc x e i → env x e i) ∧ 1 ≤ c x ∧ (1 ≤ c w → c x ≤ c w)

theorem prom_self (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ) (w x : ℕ) :
    Prom (fun y e i => (y = x ∧ Pc x e i) ∨ (y ≠ x ∧ env y e i)) (shiftL c x) w x := by
  refine ⟨fun e i h => Or.inl ⟨rfl, h⟩, by rw [shiftL_self], fun h => by rw [shiftL_self]; exact h⟩

theorem prom_other (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ) (w x y : ℕ) (hyx : y ≠ x) (hwx : w ≠ x)
    (h : Prom env c w y) :
    Prom (fun y e i => (y = x ∧ Pc x e i) ∨ (y ≠ x ∧ env y e i)) (shiftL c x) w y := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun e i hp => Or.inr ⟨hyx, h1 e i hp⟩, ?_, ?_⟩
  · rcases shiftL_ne c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩ <;> omega
  · intro hw
    rcases shiftL_ne c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩ <;>
      rcases shiftL_ne c x w hwx with ⟨_, h7⟩ | ⟨_, h7⟩ <;> omega

theorem ks_prom {D' : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (hK : KS D' j f env c Pi) (u v w : ℕ) (_huw : u ≠ w) (hvw : v ≠ w)
    (huv : u ≠ v) (ka kb : Bool) (hua : u ∈ D' ↔ ka = true) (hvb : v ∈ D' ↔ kb = true) :
    ∃ (j2 : ℕ) (env2 : ℕ → ℕ → ℕ → Prop) (c2 : ℕ → ℕ) (Pi2 : ℕ → ℕ → ℕ → Prop),
      KS D' j2 f env2 c2 Pi2 ∧ j2 = j + (cond ka 1 0 + cond kb 1 0) ∧
      (u ∈ D' → Prom env2 c2 w u) ∧ (v ∈ D' → Prom env2 c2 w v) := by
  cases ka <;> cases kb
  · exact ⟨j, env, c, Pi, hK, rfl, fun h => Bool.noConfusion (hua.mp h),
      fun h => Bool.noConfusion (hvb.mp h)⟩
  · exact ⟨_, _, _, _, hK.promote v (hvb.mpr rfl), rfl, fun h => Bool.noConfusion (hua.mp h),
      fun _ => prom_self env c w v⟩
  · exact ⟨_, _, _, _, hK.promote u (hua.mpr rfl), rfl, fun _ => prom_self env c w u,
      fun h => Bool.noConfusion (hvb.mp h)⟩
  · exact ⟨_, _, _, _, (hK.promote u (hua.mpr rfl)).promote v (hvb.mpr rfl), rfl,
      fun _ => prom_other _ _ w v u huv (Ne.symm hvw) (prom_self env c w u),
      fun _ => prom_self _ _ w v⟩

theorem KS.step {D D' : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D' j f env c Pi) (u v w : ℕ) (hu : u ∈ D) (hv : v ∈ D)
    (huv : u ≠ v) (hwD : w ∉ D) (hw : w ∈ D') (hD' : ∀ x ∈ D', x ≠ w → x ∈ D)
    (cc : ℕ → ℕ → Bool)
    (hcu : ∀ e i, Pc w e i → cc e i = true → Pc u e i)
    (hcv : ∀ e i, Pc w e i → cc e i = false → Pc v e i)
    (hcr : ∀ (b : Bool) (e i e' i' : ℕ), cc e i = b → cc e' i' = b → cc e i' = b)
    (hku : u ∈ D' → Prom env c w u) (hkv : v ∈ D' → Prom env c w v) :
    ∃ (f2 : ℕ → ℕ → ℕ) (env2 : ℕ → ℕ → ℕ → Prop) (c2 : ℕ → ℕ), KS D j f2 env2 c2 Pi := by
  have hc2a : ∀ x, x ∈ D' → (if x ∈ D' then c x else c w) = c x := fun x hx => ite_p _ _ hx
  have hc2b : ∀ x, x ∉ D' → (if x ∈ D' then c x else c w) = c w := fun x hx => ite_n _ _ hx
  refine ⟨fun e i => if f e i = w then cond (cc e i) u v else f e i,
    fun x e i => (x ∈ D' ∧ env x e i) ∨
      (x ∉ D' ∧ env w e i ∧ ((x = u ∧ cc e i = true) ∨ (x = v ∧ cc e i = false))),
    fun x => if x ∈ D' then c x else c w, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2⟩ := h.own e i he hi
    show (if f e i = w then cond (cc e i) u v else f e i) ∈ D ∧
      (((if f e i = w then cond (cc e i) u v else f e i) ∈ D' ∧
        env (if f e i = w then cond (cc e i) u v else f e i) e i) ∨
      ((if f e i = w then cond (cc e i) u v else f e i) ∉ D' ∧ env w e i ∧
        (((if f e i = w then cond (cc e i) u v else f e i) = u ∧ cc e i = true) ∨
         ((if f e i = w then cond (cc e i) u v else f e i) = v ∧ cc e i = false))))
    by_cases hfw : f e i = w
    · rw [ite_p _ _ hfw]
      rw [hfw] at h2
      have hpw := h.envP w hw e i h2
      cases hcc : cc e i
      · refine ⟨hv, ?_⟩
        by_cases hvD : v ∈ D'
        · exact Or.inl ⟨hvD, (hkv hvD).1 e i (hcv e i hpw hcc)⟩
        · exact Or.inr ⟨hvD, h2, Or.inr ⟨rfl, rfl⟩⟩
      · refine ⟨hu, ?_⟩
        by_cases huD : u ∈ D'
        · exact Or.inl ⟨huD, (hku huD).1 e i (hcu e i hpw hcc)⟩
        · exact Or.inr ⟨huD, h2, Or.inl ⟨rfl, rfl⟩⟩
    · rw [ite_n _ _ hfw]
      exact ⟨hD' _ h1 hfw, Or.inl ⟨h1, h2⟩⟩
  · intro x _ e i e' i' h1 h2
    rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1, h1c⟩ <;> rcases h2 with ⟨hx', h2⟩ | ⟨hx', h2, h2c⟩
    · exact Or.inl ⟨hx, h.envR x hx e i e' i' h1 h2⟩
    · exact absurd hx hx'
    · exact absurd hx' hx
    · refine Or.inr ⟨hx, h.envR w hw e i e' i' h1 h2, ?_⟩
      rcases h1c with ⟨hxu, hc1⟩ | ⟨hxv, hc1⟩ <;> rcases h2c with ⟨hxu', hc2⟩ | ⟨hxv', hc2⟩
      · exact Or.inl ⟨hxu, hcr true e i e' i' hc1 hc2⟩
      · exact absurd (hxu.symm.trans hxv') huv
      · exact absurd (hxu'.symm.trans hxv) huv
      · exact Or.inr ⟨hxv, hcr false e i e' i' hc1 hc2⟩
  · intro x _ e i h1
    rcases h1 with ⟨hx, h1⟩ | ⟨_, h1, h1c⟩
    · exact h.envP x hx e i h1
    · have hpw := h.envP w hw e i h1
      rcases h1c with ⟨hxu, hc1⟩ | ⟨hxv, hc1⟩
      · rw [hxu]; exact hcu e i hpw hc1
      · rw [hxv]; exact hcv e i hpw hc1
  · intro x hx y hy hxy hc e i h1 h2
    have hxw : x ≠ w := fun hh => hwD (hh ▸ hx)
    have hyw : y ≠ w := fun hh => hwD (hh ▸ hy)
    have hc' : (if x ∈ D' then c x else c w) = (if y ∈ D' then c y else c w) := hc
    rcases h1 with ⟨hx', h1⟩ | ⟨hx', h1, h1c⟩ <;> rcases h2 with ⟨hy', h2⟩ | ⟨hy', h2, h2c⟩
    · rw [hc2a x hx', hc2a y hy'] at hc'
      exact h.s1 x hx' y hy' hxy hc' e i h1 h2
    · rw [hc2a x hx', hc2b y hy'] at hc'
      exact h.s1 x hx' w hw hxw hc' e i h1 h2
    · rw [hc2b x hx', hc2a y hy'] at hc'
      exact h.s1 w hw y hy' (Ne.symm hyw) hc' e i h1 h2
    · rcases h1c with ⟨hxu, hc1⟩ | ⟨hxv, hc1⟩ <;> rcases h2c with ⟨hyu, hc2⟩ | ⟨hyv, hc2⟩
      · exact hxy (hxu.trans hyu.symm)
      · rw [hc1] at hc2; exact Bool.noConfusion hc2
      · rw [hc1] at hc2; exact Bool.noConfusion hc2
      · exact hxy (hxv.trans hyv.symm)
  · intro x _ hc e i h1
    have hc' : 1 ≤ (if x ∈ D' then c x else c w) := hc
    show Pi (if x ∈ D' then c x else c w) e i
    rcases h1 with ⟨hx', h1⟩ | ⟨hx', h1, _⟩
    · rw [hc2a x hx'] at hc' ⊢
      exact h.s2 x hx' hc' e i h1
    · rw [hc2b x hx'] at hc' ⊢
      exact h.s2 w hw hc' e i h1
  · exact h.piR
  · intro n e i hn h1
    obtain ⟨y, hy, h3, h4, h5⟩ := h.s3 n e i hn h1
    show ∃ y ∈ D, 1 ≤ (if y ∈ D' then c y else c w) ∧ (if y ∈ D' then c y else c w) ≤ n ∧ Pc y e i
    by_cases hyw : y = w
    · rw [hyw] at h3 h4 h5
      cases hcc : cc e i
      · refine ⟨v, hv, ?_, ?_, hcv e i h5 hcc⟩
        · by_cases hvD : v ∈ D'
          · rw [hc2a v hvD]; exact (hkv hvD).2.1
          · rw [hc2b v hvD]; exact h3
        · by_cases hvD : v ∈ D'
          · rw [hc2a v hvD]; exact le_trans ((hkv hvD).2.2 h3) h4
          · rw [hc2b v hvD]; exact h4
      · refine ⟨u, hu, ?_, ?_, hcu e i h5 hcc⟩
        · by_cases huD : u ∈ D'
          · rw [hc2a u huD]; exact (hku huD).2.1
          · rw [hc2b u huD]; exact h3
        · by_cases huD : u ∈ D'
          · rw [hc2a u huD]; exact le_trans ((hku huD).2.2 h3) h4
          · rw [hc2b u huD]; exact h4
    · exact ⟨y, hD' y hy hyw, by rw [hc2a y hy]; exact h3, by rw [hc2a y hy]; exact h4, h5⟩
  · intro x _
    show (if x ∈ D' then c x else c w) ≤ j
    by_cases hx' : x ∈ D'
    · rw [hc2a x hx']; exact h.lab x hx'
    · rw [hc2b x hx']; exact h.lab w hw

theorem cond_sum (b : Bool) : (cond b 1 0 : ℕ) + cond b 0 1 = 1 := by cases b <;> rfl

theorem Reach.ks {m : Bool} {D : Finset ℕ} {k : ℕ} (h : Reach m D k) :
    ∃ (j : ℕ) (f : ℕ → ℕ → ℕ) (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ) (Pi : ℕ → ℕ → ℕ → Prop),
      KS D j f env c Pi ∧ j + D.card ≤ k + 1 := by
  induction h using Reach.ind with
  | done k => exact ⟨0, _, _, _, _, ks_done, by simp⟩
  | step D k u v w ka kb hu hv hw hd hb hR ih =>
    obtain ⟨j, f, env, c, Pi, hK, hj⟩ := ih
    have hwD : w ∉ D := fun hm => by
      have := hd w hm
      rw [blk_refl] at this
      exact Bool.noConfusion this
    have hwu : w ≠ u := fun h => hwD (h ▸ hu)
    have hwv : w ≠ v := fun h => hwD (h ▸ hv)
    have huv : u ≠ v := by
      rintro rfl
      rcases hw with hw | hw
      · rw [Nat.and_self] at hw; exact hwu hw
      · rw [Nat.or_self] at hw; exact hwu hw
    have hwF : w ∉ D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)) :=
      fun hm => hwD (Finset.mem_of_mem_filter _ hm)
    rw [Finset.card_insert_of_notMem hwF] at hj
    have hsz := size_lb2 D u v ka kb
    generalize (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))).card = size at hj hsz
    have hua : u ∈ insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))) ↔
        ka = true := by
      rw [Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro (h | ⟨_, h, _⟩)
        · exact absurd h.symm hwu
        · exact h.resolve_right (fun hh => hh rfl)
      · intro h
        exact Or.inr ⟨hu, Or.inl h, Or.inr huv⟩
    have hvb : v ∈ insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))) ↔
        kb = true := by
      rw [Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro (h | ⟨_, _, h⟩)
        · exact absurd h.symm hwv
        · exact h.resolve_right (fun hh => hh rfl)
      · intro h
        exact Or.inr ⟨hv, Or.inr (Ne.symm huv), Or.inl h⟩
    obtain ⟨j2, env2, c2, Pi2, hK2, hj2, hpu, hpv⟩ :=
      ks_prom hK u v w (Ne.symm hwu) (Ne.symm hwv) huv ka kb hua hvb
    have hD' : ∀ x ∈ insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))),
        x ≠ w → x ∈ D := by
      intro x hx hxw
      rcases Finset.mem_insert.mp hx with h | h
      · exact absurd h hxw
      · exact Finset.mem_of_mem_filter _ h
    have hfin : ∃ (f2 : ℕ → ℕ → ℕ) (env3 : ℕ → ℕ → ℕ → Prop) (c3 : ℕ → ℕ),
        KS D j2 f2 env3 c3 Pi2 := by
      rcases hw with rfl | rfl
      · exact hK2.step u v (u &&& v) hu hv huv hwD (Finset.mem_insert_self _ _) hD'
          (fun _ i => !(u.testBit i))
          (fun e i h1 h3 => and_cu u v e i h1.1 h1.2 h3)
          (fun e i h1 h3 => and_cv u v e i h1.1 h1.2 h3)
          (fun b e i e' i' _ h2 => h2) hpu hpv
      · exact hK2.step u v (u ||| v) hu hv huv hwD (Finset.mem_insert_self _ _) hD'
          (fun e _ => u.testBit e)
          (fun e i h1 h3 => or_cu u v e i h1.1 h1.2 h3)
          (fun e i h1 h3 => or_cv u v e i h1.1 h1.2 h3)
          (fun b e i e' i' h1 _ => h1) hpu hpv
    obtain ⟨f2, env3, c3, hK3⟩ := hfin
    refine ⟨j2, f2, env3, c3, Pi2, hK3, ?_⟩
    have e1 := cond_sum ka
    have e2 := cond_sum kb
    omega

def MS (l : List ℕ) (j : ℕ) (Env : ℕ → ℕ → Prop) (c : ℕ → ℕ) (PiM : ℕ → ℕ → Prop) : Prop :=
  (∀ q, q < 576 → ∃ x ∈ l, Env x q) ∧
  (∀ x ∈ l, IsRect (Env x)) ∧
  (∀ x ∈ l, ∀ q, Env x q → q < 576 ∧ (rectW x).testBit q = true) ∧
  (∀ x ∈ l, ∀ y ∈ l, x ≠ y → c x = c y → ∀ q, Env x q → Env y q → False) ∧
  (∀ x ∈ l, 1 ≤ c x → ∀ q, Env x q → PiM (c x) q) ∧
  (∀ n, IsRect (PiM n)) ∧
  (∀ n q, 1 ≤ n → PiM n q → ∃ y ∈ l, 1 ≤ c y ∧ c y ≤ n ∧ (rectW y).testBit q = true) ∧
  (∀ x ∈ l, c x ≤ j)

theorem MS.own {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ q, q < 576 → ∃ x ∈ l, Env x q := h.1

theorem MS.envR {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ x ∈ l, IsRect (Env x) := h.2.1

theorem MS.envB {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ x ∈ l, ∀ q, Env x q → q < 576 ∧ (rectW x).testBit q = true := h.2.2.1

theorem MS.s1 {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ x ∈ l, ∀ y ∈ l, x ≠ y → c x = c y → ∀ q, Env x q → Env y q → False := h.2.2.2.1

theorem MS.s2 {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ x ∈ l, 1 ≤ c x → ∀ q, Env x q → PiM (c x) q := h.2.2.2.2.1

theorem MS.piR {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ n, IsRect (PiM n) := h.2.2.2.2.2.1

theorem MS.s3 {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ n q, 1 ≤ n → PiM n q → ∃ y ∈ l, 1 ≤ c y ∧ c y ≤ n ∧ (rectW y).testBit q = true := h.2.2.2.2.2.2.1

theorem MS.lab {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ x ∈ l, c x ≤ j := h.2.2.2.2.2.2.2

theorem rect_conv (S : ℕ → ℕ → Prop) (hS : IsRect2 S) :
    IsRect (fun q => q < 576 ∧ S (q / 24) (24 + q % 24)) := by
  intro e i e' i' he hi he' hi' h1 h2
  have h1' : S ((24 * e + i) / 24) (24 + (24 * e + i) % 24) := h1.2
  have h2' : S ((24 * e' + i') / 24) (24 + (24 * e' + i') % 24) := h2.2
  have e1 : (24 * e + i) / 24 = e := by omega
  have e2 : (24 * e + i) % 24 = i := by omega
  have e3 : (24 * e' + i') / 24 = e' := by omega
  have e4 : (24 * e' + i') % 24 = i' := by omega
  have e5 : (24 * e + i') / 24 = e := by omega
  have e6 : (24 * e + i') % 24 = i' := by omega
  rw [e1, e2] at h1'
  rw [e3, e4] at h2'
  show 24 * e + i' < 576 ∧ S ((24 * e + i') / 24) (24 + (24 * e + i') % 24)
  rw [e5, e6]
  exact ⟨by omega, hS _ _ _ _ h1' h2'⟩

theorem pc_bit (x q : ℕ) (hq : q < 576) (h : Pc x (q / 24) (24 + q % 24)) :
    (rectW x).testBit q = true := by
  have h3 := rectW_tb x (q / 24) (q % 24) (by omega) (Nat.mod_lt _ (by norm_num)) h.1 h.2
  rwa [Nat.div_add_mod] at h3

theorem KS.toMS {l : List ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS l.toFinset j f env c Pi) :
    MS l j (fun x q => q < 576 ∧ env x (q / 24) (24 + q % 24)) c
      (fun n q => q < 576 ∧ Pi n (q / 24) (24 + q % 24)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨h1, h2⟩ := h.own (q / 24) (24 + q % 24) (by omega) (by omega)
    exact ⟨_, List.mem_toFinset.mp h1, hq, h2⟩
  · intro x hx
    exact rect_conv _ (h.envR x (List.mem_toFinset.mpr hx))
  · intro x hx q hq
    exact ⟨hq.1, pc_bit x q hq.1 (h.envP x (List.mem_toFinset.mpr hx) _ _ hq.2)⟩
  · intro x hx y hy hxy hc q h1 h2
    exact h.s1 x (List.mem_toFinset.mpr hx) y (List.mem_toFinset.mpr hy) hxy hc _ _ h1.2 h2.2
  · intro x hx hc q h1
    exact ⟨h1.1, h.s2 x (List.mem_toFinset.mpr hx) hc _ _ h1.2⟩
  · intro n
    exact rect_conv _ (h.piR n)
  · intro n q hn h1
    obtain ⟨y, hy, h3, h4, h5⟩ := h.s3 n _ _ hn h1.2
    exact ⟨y, List.mem_toFinset.mp hy, h3, h4, pc_bit y q h1.1 h5⟩
  · intro x hx
    exact h.lab x (List.mem_toFinset.mpr hx)

theorem MS.priv_env {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop}
    (hM : MS l j Env c PiM) : ∀ y ∈ l, ∀ q,
    (priv (tw (l.map rectW) 0 0) (rectW y)).testBit q = true → Env y q := by
  intro y hy q hq
  obtain ⟨hq144, i, e', hi, he', ha, hb⟩ := hull_spec _ q hq
  have key : ∀ x, x < 576 →
      (Nat.land (rectW y) (Nat.xor (tw (l.map rectW) 0 0) full)).testBit x = true → Env y x := by
    intro x hx hbit
    rw [tb_land, tb_xor, full_tb, Bool.and_eq_true] at hbit
    obtain ⟨hzx, ht⟩ := hbit
    have ht' : (tw (l.map rectW) 0 0).testBit x = false := by simpa [hx] using ht
    obtain ⟨_, _, hpw⟩ := tw_spec x _ 0 0 ht'
    rw [List.pairwise_map] at hpw
    obtain ⟨z, hz, hzq⟩ := hM.own x hx
    by_cases hzz : z = y
    · rw [← hzz]; exact hzq
    · exfalso
      exact pw_forall (fun a b h h' => h ⟨h'.2, h'.1⟩) l hpw z hz y hy hzz
        ⟨(hM.envB z hz x hzq).2, hzx⟩
  have h1 := key _ (by omega) ha
  have h2 := key _ (by omega) hb
  have h3 := hM.envR y hy (q / 24) i e' (q % 24) (by omega) hi he' (Nat.mod_lt _ (by norm_num))
    h1 h2
  rwa [Nat.div_add_mod] at h3

def ValidLab (l : List ℕ) (K : ℕ) (c : ℕ → ℕ) : Prop :=
  (∀ x ∈ l, c x ≤ K) ∧
  (∀ x ∈ l, ∀ y ∈ l, x ≠ y → c x = c y →
    Nat.land (priv (tw (l.map rectW) 0 0) (rectW x)) (priv (tw (l.map rectW) 0 0) (rectW y)) = 0) ∧
  (∀ i U : ℕ, 1 ≤ i →
    (∀ q, U.testBit q = true →
      ∃ x ∈ l, c x = i ∧ (priv (tw (l.map rectW) 0 0) (rectW x)).testBit q = true) →
    ∀ q, (hull U).testBit q = true → ∃ y ∈ l, 1 ≤ c y ∧ c y ≤ i ∧ (rectW y).testBit q = true) ∧
  (∀ x ∈ l, ∀ q, (priv (tw (l.map rectW) 0 0) (rectW x)).testBit q = true →
    (rectW x).testBit q = true)

theorem MS.validLab {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop}
    (hM : MS l j Env c PiM) (K : ℕ) (hK : j ≤ K) : ValidLab l K c := by
  refine ⟨fun x hx => le_trans (hM.lab x hx) hK, ?_, ?_, ?_⟩
  · intro x hx y hy hxy hc
    exact land_disj _ _ (fun q h1 h2 =>
      hM.s1 x hx y hy hxy hc q (hM.priv_env x hx q h1) (hM.priv_env y hy q h2))
  · intro i U hi hU q hq
    obtain ⟨_, a, e', ha, he', h1, h2⟩ := hull_spec _ q hq
    obtain ⟨x1, hx1, hc1, hb1⟩ := hU _ h1
    obtain ⟨x2, hx2, hc2, hb2⟩ := hU _ h2
    have hp1 := hM.s2 x1 hx1 (by omega) _ (hM.priv_env x1 hx1 _ hb1)
    have hp2 := hM.s2 x2 hx2 (by omega) _ (hM.priv_env x2 hx2 _ hb2)
    rw [hc1] at hp1
    rw [hc2] at hp2
    have h3 := hM.piR i (q / 24) a e' (q % 24) (by omega) ha he' (Nat.mod_lt _ (by norm_num))
      hp1 hp2
    rw [Nat.div_add_mod] at h3
    exact hM.s3 i q hi h3
  · intro x hx q hq
    exact (hM.envB x hx q (hM.priv_env x hx q hq)).2

theorem reach_validLab {m : Bool} {l : List ℕ} {k : ℕ} (hnd : l.Nodup) (hR : Reach m l.toFinset k) :
    ∃ c : ℕ → ℕ, ValidLab l (Nat.sub (Nat.succ k) l.length) c := by
  obtain ⟨j, f, env, c, Pi, hK, hj⟩ := hR.ks
  rw [List.toFinset_card_of_nodup hnd] at hj
  exact ⟨c, hK.toMS.validLab _ (by
    show j ≤ (k + 1) - l.length
    omega)⟩

def fld (x i : ℕ) : ℕ := Nat.land (Nat.shiftRight x (Nat.mul 576 i)) full

def put (x i v : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft v (Nat.mul 576 i))

def subM (h c : ℕ) : Bool := Nat.beq (Nat.land h c) h

def chkA (bc hs cs K : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, pre =>
    subM (fld hs (Nat.sub K n)) (Nat.lor bc (Nat.lor pre (fld cs (Nat.sub K n)))) &&
    chkA bc hs cs K n (Nat.lor pre (fld cs (Nat.sub K n)))

def tryL (K bc a h : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs : ℕ) : ℕ → Bool
  | 0 => false
  | n + 1 =>
    (Nat.beq (Nat.land (fld us (Nat.sub K n)) h) 0 &&
      (chkA bc (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
          (put cs (Nat.sub K n) a) K K 0 &&
        cont (put us (Nat.sub K n) h)
          (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
          (put cs (Nat.sub K n) a))) ||
    tryL K bc a h cont us hs cs n

def orA : List ℕ → ℕ
  | [] => 0
  | it :: r => Nat.lor (fld it 0) (orA r)

def go (K base : ℕ) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [] => fun _ _ _ => true
  | it :: rest => fun us hs cs =>
    tryL K (Nat.lor base (orA rest)) (fld it 0) (fld it 1) (go K base rest) us hs cs (Nat.succ K)

def vs (t t2 : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: l => cond (Nat.beq (Nat.land (priv t a) t2) 0) (vs t t2 l)
      (put (Nat.land a full) 1 (priv t a) :: vs t t2 l)

def fcov (t t2 : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => cond (Nat.beq (Nat.land (priv t a) t2) 0) (Nat.lor a (fcov t t2 l)) (fcov t t2 l)

def degI (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: l => cond (Nat.beq (Nat.land (fld y 1) (fld x 1)) 0) (degI x l) (Nat.succ (degI x l))

def insD (all : List ℕ) (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: l => cond (Nat.blt (degI y all) (degI x all)) (x :: y :: l) (y :: insD all x l)

def sortD (all : List ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: l => insD all x (sortD all l)

theorem insD_perm (all : List ℕ) (x : ℕ) : ∀ l : List ℕ, (insD all x l).Perm (x :: l) := by
  intro l
  induction l with
  | nil => exact List.Perm.refl _
  | cons y l ih =>
    unfold insD
    cases Nat.blt (degI y all) (degI x all)
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y l)
    · exact List.Perm.refl _

theorem sortD_perm (all : List ℕ) : ∀ l : List ℕ, (sortD all l).Perm l := by
  intro l
  induction l with
  | nil => exact List.Perm.refl _
  | cons x l ih => exact (insD_perm all x _).trans (List.Perm.cons x ih)

def classP3 (K t t2 : ℕ) (as : List ℕ) : Bool :=
  go K (fcov t t2 as)
    (cond (Nat.blt 1 K) (sortD (vs t t2 as) (vs t t2 as)) (vs t t2 as)) 0 0 0

def classP2 (K : ℕ) (as : List ℕ) (t : ℕ) : Bool := classP3 K t (tw (as.map (priv t)) 0 0) as

def classP (l : List ℕ) (k : ℕ) : Bool :=
  classP2 (Nat.sub (Nat.succ k) l.length) (l.map rectW) (tw (l.map rectW) 0 0)
def chkA' (bc hs cs K n : ℕ) : ℕ → Bool :=
  @Nat.rec (fun _ => ℕ → Bool) (fun _ => true)
    (fun n ih pre => band (subM (fld hs (Nat.sub K n)) (Nat.lor bc (Nat.lor pre (fld cs (Nat.sub K n)))))
      (ih (Nat.lor pre (fld cs (Nat.sub K n))))) n

theorem chkA'_eq (bc hs cs K n : ℕ) : ∀ pre : ℕ, chkA' bc hs cs K n pre = chkA bc hs cs K n pre := by
  induction n with
  | zero => intro pre; rfl
  | succ n ih =>
    intro pre
    show band (subM (fld hs (Nat.sub K n)) (Nat.lor bc (Nat.lor pre (fld cs (Nat.sub K n)))))
      (chkA' bc hs cs K n (Nat.lor pre (fld cs (Nat.sub K n)))) =
      (subM (fld hs (Nat.sub K n)) (Nat.lor bc (Nat.lor pre (fld cs (Nat.sub K n)))) &&
        chkA bc hs cs K n (Nat.lor pre (fld cs (Nat.sub K n))))
    rw [ih, band_eq]

def tryL' (K bc a h : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs n : ℕ) : Bool :=
  @Nat.rec (fun _ => Bool) false
    (fun n ih => bor
      (band (Nat.beq (Nat.land (fld us (Nat.sub K n)) h) 0)
        (band (chkA' bc (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
            (put cs (Nat.sub K n) a) K K 0)
          (cont (put us (Nat.sub K n) h)
            (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
            (put cs (Nat.sub K n) a))))
      ih) n

theorem tryL'_eq (K bc a h : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs n : ℕ) :
    tryL' K bc a h cont us hs cs n = tryL K bc a h cont us hs cs n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show bor
      (band (Nat.beq (Nat.land (fld us (Nat.sub K n)) h) 0)
        (band (chkA' bc (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
            (put cs (Nat.sub K n) a) K K 0)
          (cont (put us (Nat.sub K n) h)
            (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
            (put cs (Nat.sub K n) a))))
      (tryL' K bc a h cont us hs cs n) = tryL K bc a h cont us hs cs (n + 1)
    rw [ih, bor_eq, band_eq, band_eq, chkA'_eq]
    rfl

def orA' (l : List ℕ) : ℕ := @List.rec ℕ (fun _ => ℕ) 0 (fun it _ ih => Nat.lor (fld it 0) ih) l

theorem orA'_eq (l : List ℕ) : orA' l = orA l := by
  induction l with
  | nil => rfl
  | cons it r ih => show Nat.lor (fld it 0) (orA' r) = Nat.lor (fld it 0) (orA r); rw [ih]

def go' (K base : ℕ) (l : List ℕ) : ℕ → ℕ → ℕ → Bool :=
  @List.rec ℕ (fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => true)
    (fun it rest ih us hs cs =>
      tryL' K (Nat.lor base (orA' rest)) (fld it 0) (fld it 1) ih us hs cs (Nat.succ K)) l

theorem go'_eq (K base : ℕ) (l : List ℕ) : go' K base l = go K base l := by
  induction l with
  | nil => rfl
  | cons it rest ih =>
    funext us hs cs
    show tryL' K (Nat.lor base (orA' rest)) (fld it 0) (fld it 1) (go' K base rest) us hs cs
      (Nat.succ K) = tryL K (Nat.lor base (orA rest)) (fld it 0) (fld it 1) (go K base rest) us hs cs
      (Nat.succ K)
    rw [ih, orA'_eq, tryL'_eq]

def vs' (t t2 : ℕ) (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) []
    (fun a _ ih => @Bool.rec (fun _ => List ℕ) (put (Nat.land a full) 1 (priv t a) :: ih) ih
      (Nat.beq (Nat.land (priv t a) t2) 0)) l

theorem vs'_eq (t t2 : ℕ) (l : List ℕ) : vs' t t2 l = vs t t2 l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show @Bool.rec (fun _ => List ℕ) (put (Nat.land a full) 1 (priv t a) :: vs' t t2 l) (vs' t t2 l)
      (Nat.beq (Nat.land (priv t a) t2) 0) =
      cond (Nat.beq (Nat.land (priv t a) t2) 0) (vs t t2 l)
        (put (Nat.land a full) 1 (priv t a) :: vs t t2 l)
    rw [ih]
    cases Nat.beq (Nat.land (priv t a) t2) 0 <;> rfl

def fcov' (t t2 : ℕ) (l : List ℕ) : ℕ :=
  @List.rec ℕ (fun _ => ℕ) 0
    (fun a _ ih => @Bool.rec (fun _ => ℕ) ih (Nat.lor a ih) (Nat.beq (Nat.land (priv t a) t2) 0)) l

theorem fcov'_eq (t t2 : ℕ) (l : List ℕ) : fcov' t t2 l = fcov t t2 l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show @Bool.rec (fun _ => ℕ) (fcov' t t2 l) (Nat.lor a (fcov' t t2 l))
      (Nat.beq (Nat.land (priv t a) t2) 0) =
      cond (Nat.beq (Nat.land (priv t a) t2) 0) (Nat.lor a (fcov t t2 l)) (fcov t t2 l)
    rw [ih]
    cases Nat.beq (Nat.land (priv t a) t2) 0 <;> rfl

def degI' (x : ℕ) (l : List ℕ) : ℕ :=
  @List.rec ℕ (fun _ => ℕ) 0
    (fun y _ ih => @Bool.rec (fun _ => ℕ) (Nat.succ ih) ih
      (Nat.beq (Nat.land (fld y 1) (fld x 1)) 0)) l

theorem degI'_eq (x : ℕ) (l : List ℕ) : degI' x l = degI x l := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    show @Bool.rec (fun _ => ℕ) (Nat.succ (degI' x l)) (degI' x l)
      (Nat.beq (Nat.land (fld y 1) (fld x 1)) 0) =
      cond (Nat.beq (Nat.land (fld y 1) (fld x 1)) 0) (degI x l) (Nat.succ (degI x l))
    rw [ih]
    cases Nat.beq (Nat.land (fld y 1) (fld x 1)) 0 <;> rfl

def insD' (all : List ℕ) (x : ℕ) (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) [x]
    (fun y t ih => @Bool.rec (fun _ => List ℕ) (y :: ih) (x :: y :: t)
      (Nat.blt (degI' y all) (degI' x all))) l

theorem insD'_eq (all : List ℕ) (x : ℕ) (l : List ℕ) : insD' all x l = insD all x l := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    show @Bool.rec (fun _ => List ℕ) (y :: insD' all x l) (x :: y :: l)
      (Nat.blt (degI' y all) (degI' x all)) =
      cond (Nat.blt (degI y all) (degI x all)) (x :: y :: l) (y :: insD all x l)
    rw [ih, degI'_eq, degI'_eq]
    cases Nat.blt (degI y all) (degI x all) <;> rfl

def sortD' (all : List ℕ) (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) [] (fun x _ ih => insD' all x ih) l

theorem sortD'_eq (all : List ℕ) (l : List ℕ) : sortD' all l = sortD all l := by
  induction l with
  | nil => rfl
  | cons x l ih => show insD' all x (sortD' all l) = insD all x (sortD all l); rw [ih, insD'_eq]

def mapP' (t : ℕ) (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) [] (fun a _ ih => priv t a :: ih) l

theorem mapP'_eq (t : ℕ) (l : List ℕ) : mapP' t l = l.map (priv t) := by
  induction l with
  | nil => rfl
  | cons a l ih => show priv t a :: mapP' t l = priv t a :: l.map (priv t); rw [ih]

def classQ (K : ℕ) (as : List ℕ) : Bool :=
  (fun t => (fun t2 => (fun items =>
      go' K (fcov' t t2 as)
        (@Bool.rec (fun _ => List ℕ) items (sortD' items items) (Nat.blt 1 K)) 0 0 0)
    (vs' t t2 as)) (tw' (mapP' t as) 0 0)) (tw' as 0 0)

def classP' (l : List ℕ) (k : ℕ) : Bool := classQ (Nat.sub (Nat.succ k) (l.length)) (mapW' l)

theorem classP'_eq (l : List ℕ) (k : ℕ) : classP' l k = classP l k := by
  show go' _ (fcov' _ _ (mapW' l))
    (@Bool.rec (fun _ => List ℕ) (vs' _ _ (mapW' l)) (sortD' (vs' _ _ (mapW' l)) (vs' _ _ (mapW' l)))
      (Nat.blt 1 (Nat.sub (Nat.succ k) (l.length)))) 0 0 0 = classP l k
  rw [mapW'_eq, tw'_eq, mapP'_eq, tw'_eq, go'_eq, fcov'_eq, vs'_eq, sortD'_eq]
  unfold classP classP2 classP3
  cases Nat.blt 1 (Nat.sub (Nat.succ k) l.length) <;> rfl

def privH (l : List ℕ) (x : ℕ) : ℕ := priv (tw (l.map rectW) 0 0) (rectW x)

def t2Of (l : List ℕ) : ℕ := tw ((l.map rectW).map (priv (tw (l.map rectW) 0 0))) 0 0

def isConf (l : List ℕ) (x : ℕ) : Prop := Nat.land (privH l x) (t2Of l) ≠ 0

def ClassLab (l : List ℕ) (K : ℕ) (c : ℕ → ℕ) : Prop :=
  (∀ x ∈ l, isConf l x → c x ≤ K) ∧
  (l.Pairwise (fun x y => isConf l x → isConf l y → c x = c y →
        Nat.land (privH l x) (privH l y) = 0)) ∧
  (∀ i U : ℕ, 1 ≤ i → i ≤ K →
        (∀ r, U.testBit r = true →
          ∃ x ∈ l, isConf l x ∧ c x = i ∧ (privH l x).testBit r = true) →
        ∀ q, (hull U).testBit q = true →
        ∃ y ∈ l, (rectW y).testBit q = true ∧ (isConf l y → 1 ≤ c y ∧ c y ≤ i))

theorem ClassLab.le {l : List ℕ} {K : ℕ} {c : ℕ → ℕ} (h : ClassLab l K c) :
    ∀ x ∈ l, isConf l x → c x ≤ K := h.1

theorem ClassLab.ne {l : List ℕ} {K : ℕ} {c : ℕ → ℕ} (h : ClassLab l K c) :
    l.Pairwise (fun x y => isConf l x → isConf l y → c x = c y →
        Nat.land (privH l x) (privH l y) = 0) := h.2.1

theorem ClassLab.cov {l : List ℕ} {K : ℕ} {c : ℕ → ℕ} (h : ClassLab l K c) :
    ∀ i U : ℕ, 1 ≤ i → i ≤ K →
        (∀ r, U.testBit r = true →
          ∃ x ∈ l, isConf l x ∧ c x = i ∧ (privH l x).testBit r = true) →
        ∀ q, (hull U).testBit q = true →
        ∃ y ∈ l, (rectW y).testBit q = true ∧ (isConf l y → 1 ≤ c y ∧ c y ≤ i) := h.2.2

theorem ValidLab.classLab {l : List ℕ} {K : ℕ} {c : ℕ → ℕ} (hnd : l.Nodup)
    (h : ValidLab l K c) : ClassLab l K c := by
  obtain ⟨h1, h2, h3, _⟩ := h
  refine ⟨fun x hx _ => h1 x hx, ?_, ?_⟩
  · have hnd' : l.Pairwise (fun x y => x ≠ y) := hnd
    exact List.Pairwise.imp_of_mem (fun hx hy hxy _ _ hc => h2 _ hx _ hy hxy hc) hnd'
  · intro i U hi1 _ hU q hq
    obtain ⟨y, hy, hc1, hc2, hb⟩ :=
      h3 i U hi1 (fun r hr => (hU r hr).imp (fun x hx => ⟨hx.1, hx.2.2⟩)) q hq
    exact ⟨y, hy, hb, fun _ => ⟨hc1, hc2⟩⟩

theorem fld_tb (x i q : ℕ) :
    (fld x i).testBit q = (x.testBit (576 * i + q) && decide (q < 576)) := by
  unfold fld
  rw [tb_land, full_tb]
  show ((x >>> (576 * i)).testBit q && decide (q < 576)) = _
  rw [Nat.testBit_shiftRight]

theorem put_tb (x i v r : ℕ) :
    (put x i v).testBit r = (x.testBit r || (decide (576 * i ≤ r) && v.testBit (r - 576 * i))) := by
  unfold put
  rw [tb_lor]
  show (x.testBit r || (v <<< (576 * i)).testBit r) = _
  rw [Nat.testBit_shiftLeft]

theorem fld_lt (x i q : ℕ) (h : (fld x i).testBit q = true) : q < 576 := by
  rw [fld_tb, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem fld_zero (j q : ℕ) : (fld 0 j).testBit q = false := by
  rw [fld_tb, Nat.zero_testBit]
  rfl

theorem fld_put_same (x i v q : ℕ) (hv : ∀ r, v.testBit r = true → r < 576) :
    (fld (put x i v) i).testBit q = ((fld x i).testBit q || v.testBit q) := by
  rw [fld_tb, put_tb, fld_tb]
  have e : 576 * i + q - 576 * i = q := by omega
  have e2 : decide (576 * i ≤ 576 * i + q) = true := decide_eq_true (by omega)
  rw [e, e2]
  cases h : v.testBit q
  · simp
  · have e3 : decide (q < 576) = true := decide_eq_true (hv q h)
    rw [e3]
    simp

theorem fld_put_ne (x i j v q : ℕ) (hv : ∀ r, v.testBit r = true → r < 576) (hij : j ≠ i) :
    (fld (put x i v) j).testBit q = (fld x j).testBit q := by
  rw [fld_tb, put_tb, fld_tb]
  by_cases hq : q < 576
  · have e : (decide (576 * i ≤ 576 * j + q) && v.testBit (576 * j + q - 576 * i)) = false := by
      by_cases hle : 576 * i ≤ 576 * j + q
      · have hb : v.testBit (576 * j + q - 576 * i) = false := by
          cases hc : v.testBit (576 * j + q - 576 * i)
          · rfl
          · have := hv _ hc
            omega
        rw [hb]
        exact Bool.and_false _
      · rw [decide_eq_false hle]
        rfl
    rw [e, Bool.or_false]
  · rw [decide_eq_false hq, Bool.and_false, Bool.and_false]

theorem land_zero_tb (a b q : ℕ) (h : Nat.land a b = 0) (ha : a.testBit q = true)
    (hb : b.testBit q = true) : False := by
  have e := tb_land a b q
  rw [h, ha, hb, Nat.zero_testBit] at e
  exact Bool.noConfusion e

theorem chkA_true (bc hs cs K : ℕ)
    (G : ∀ i, 1 ≤ i → i ≤ K → ∀ q, (fld hs i).testBit q = true →
      bc.testBit q = true ∨ ∃ j, 1 ≤ j ∧ j ≤ i ∧ (fld cs j).testBit q = true) :
    ∀ n pre : ℕ, n ≤ K →
      (∀ j, 1 ≤ j → j + n ≤ K → ∀ q, (fld cs j).testBit q = true → pre.testBit q = true) →
      chkA bc hs cs K n pre = true := by
  intro n
  induction n with
  | zero => intro pre _ _; rfl
  | succ n ih =>
    intro pre hn hpre
    show (subM (fld hs (K - n)) (Nat.lor bc (Nat.lor pre (fld cs (K - n)))) &&
      chkA bc hs cs K n (Nat.lor pre (fld cs (K - n)))) = true
    rw [Bool.and_eq_true]
    constructor
    · have e : Nat.land (fld hs (K - n)) (Nat.lor bc (Nat.lor pre (fld cs (K - n)))) =
          fld hs (K - n) := by
        apply land_sub
        intro q hq
        rw [tb_lor, tb_lor]
        rcases G (K - n) (by omega) (by omega) q hq with h | ⟨j, hj1, hj2, hj⟩
        · rw [h]; rfl
        · by_cases hj' : j = K - n
          · subst hj'; rw [hj]; simp
          · rw [hpre j hj1 (by omega) q hj]; simp
      unfold subM
      rw [e]
      exact Nat.beq_refl _
    · apply ih _ (by omega)
      intro j hj1 hj2 q hq
      rw [tb_lor]
      by_cases hj' : j = K - n
      · subst hj'; rw [hq]; simp
      · rw [hpre j hj1 (by omega) q hq]; simp

theorem tryL_true (K bc a h : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs j : ℕ)
    (h1 : Nat.land (fld us j) h = 0)
    (h2 : chkA bc (put hs j (hull (Nat.lor (fld us j) h))) (put cs j a) K K 0 = true)
    (h3 : cont (put us j h) (put hs j (hull (Nat.lor (fld us j) h))) (put cs j a) = true) :
    ∀ n : ℕ, j ≤ K → K - j < n → tryL K bc a h cont us hs cs n = true := by
  intro n
  induction n with
  | zero => intro _ hn; omega
  | succ n ih =>
    intro hj hn
    show ((Nat.beq (Nat.land (fld us (K - n)) h) 0 &&
      (chkA bc (put hs (K - n) (hull (Nat.lor (fld us (K - n)) h)))
          (put cs (K - n) a) K K 0 &&
        cont (put us (K - n) h)
          (put hs (K - n) (hull (Nat.lor (fld us (K - n)) h)))
          (put cs (K - n) a))) ||
      tryL K bc a h cont us hs cs n) = true
    by_cases e : K - j = n
    · have e2 : K - n = j := by omega
      rw [e2, h1, h2, h3]
      rfl
    · rw [ih hj (by omega)]
      exact Bool.or_true _

theorem orA_tb (q : ℕ) : ∀ (rest : List (ℕ × ℕ)), ∀ p ∈ rest, (fld p.1 0).testBit q = true →
    (orA (rest.map Prod.fst)).testBit q = true := by
  intro rest
  induction rest with
  | nil => intro p hp; simp at hp
  | cons r rest ih =>
    intro p hp hb
    show (Nat.lor (fld r.1 0) (orA (rest.map Prod.fst))).testBit q = true
    rw [tb_lor]
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [hb]; rfl
    · rw [ih p hp hb]; exact Bool.or_true _

theorem go_inv (K base : ℕ) (M : ℕ × ℕ → Prop)
    (h2 : ∀ i, 1 ≤ i → i ≤ K → ∀ q,
      (∃ U : ℕ, (∀ r, U.testBit r = true → ∃ p, M p ∧ p.2 = i ∧ (fld p.1 1).testBit r = true) ∧
        (hull U).testBit q = true) →
      base.testBit q = true ∨ ∃ p, M p ∧ 1 ≤ p.2 ∧ p.2 ≤ i ∧ (fld p.1 0).testBit q = true) :
    ∀ (rest : List (ℕ × ℕ)) (us hs cs : ℕ),
      (∀ p ∈ rest, M p) → (∀ p ∈ rest, p.2 ≤ K) →
      rest.Pairwise (fun p r => p.2 = r.2 → Nat.land (fld p.1 1) (fld r.1 1) = 0) →
      (∀ r ∈ rest, ∀ q, (fld us r.2).testBit q = true → (fld r.1 1).testBit q = true → False) →
      (∀ j q, (fld us j).testBit q = true → ∃ p, M p ∧ p.2 = j ∧ (fld p.1 1).testBit q = true) →
      (∀ j q, (fld hs j).testBit q = true →
        ∃ U : ℕ, (∀ r, U.testBit r = true → ∃ p, M p ∧ p.2 = j ∧ (fld p.1 1).testBit r = true) ∧
          (hull U).testBit q = true) →
      (∀ p, M p → p ∈ rest ∨ ∀ q, (fld p.1 0).testBit q = true → (fld cs p.2).testBit q = true) →
      go K base (rest.map Prod.fst) us hs cs = true := by
  intro rest
  induction rest with
  | nil => intro us hs cs _ _ _ _ _ _ _; rfl
  | cons it rest ih =>
    intro us hs cs hM hK hP Ius Ius2 Ihs Ics
    show tryL K (Nat.lor base (orA (rest.map Prod.fst))) (fld it.1 0) (fld it.1 1)
      (go K base (rest.map Prod.fst)) us hs cs (Nat.succ K) = true
    have hit : it ∈ it :: rest := List.mem_cons_self
    have bh : ∀ r, (fld it.1 1).testBit r = true → r < 576 := fun r => fld_lt _ _ r
    have ba : ∀ r, (fld it.1 0).testBit r = true → r < 576 := fun r => fld_lt _ _ r
    have bH : ∀ r, (hull (Nat.lor (fld us it.2) (fld it.1 1))).testBit r = true → r < 576 :=
      fun r hr => (hull_spec _ r hr).1
    have Fus : ∀ j q, (fld (put us it.2 (fld it.1 1)) j).testBit q = true →
        ∃ p, M p ∧ p.2 = j ∧ (fld p.1 1).testBit q = true := by
      intro j q hq
      by_cases hj : j = it.2
      · subst hj
        rw [fld_put_same _ _ _ _ bh, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact Ius2 _ q hq
        · exact ⟨it, hM it hit, rfl, hq⟩
      · rw [fld_put_ne _ _ _ _ _ bh hj] at hq
        exact Ius2 j q hq
    have Fhs : ∀ j q,
        (fld (put hs it.2 (hull (Nat.lor (fld us it.2) (fld it.1 1)))) j).testBit q = true →
        ∃ U : ℕ, (∀ r, U.testBit r = true → ∃ p, M p ∧ p.2 = j ∧ (fld p.1 1).testBit r = true) ∧
          (hull U).testBit q = true := by
      intro j q hq
      by_cases hj : j = it.2
      · subst hj
        rw [fld_put_same _ _ _ _ bH, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact Ihs _ q hq
        · refine ⟨Nat.lor (fld us it.2) (fld it.1 1), ?_, hq⟩
          intro r hr
          rw [tb_lor, Bool.or_eq_true] at hr
          rcases hr with hr | hr
          · exact Ius2 _ r hr
          · exact ⟨it, hM it hit, rfl, hr⟩
      · rw [fld_put_ne _ _ _ _ _ bH hj] at hq
        exact Ihs j q hq
    have Fcs : ∀ p, M p → p ∈ rest ∨
        ∀ q, (fld p.1 0).testBit q = true →
          (fld (put cs it.2 (fld it.1 0)) p.2).testBit q = true := by
      intro p hp
      have key : (∀ q, (fld p.1 0).testBit q = true → (fld cs p.2).testBit q = true) →
          ∀ q, (fld p.1 0).testBit q = true →
            (fld (put cs it.2 (fld it.1 0)) p.2).testBit q = true := by
        intro hold q hq
        by_cases hj : p.2 = it.2
        · rw [hj, fld_put_same _ _ _ _ ba, ← hj, hold q hq]
          rfl
        · rw [fld_put_ne _ _ _ _ _ ba hj]
          exact hold q hq
      rcases Ics p hp with hin | hold
      · rcases List.mem_cons.mp hin with rfl | hin
        · right
          intro q hq
          rw [fld_put_same _ _ _ _ ba, hq]
          exact Bool.or_true _
        · exact Or.inl hin
      · exact Or.inr (key hold)
    have hP' := List.pairwise_cons.mp hP
    apply tryL_true K _ _ _ _ us hs cs it.2 ?_ ?_ ?_ (Nat.succ K) (hK it hit)
      (Nat.lt_succ_of_le (Nat.sub_le _ _))
    · exact land_disj _ _ (Ius it hit)
    · apply chkA_true _ _ _ _ ?_ K 0 (Nat.le_refl _)
      · intro j hj1 hj2; omega
      · intro i hi1 hi2 q hq
        rcases h2 i hi1 hi2 q (Fhs i q hq) with hb | ⟨p, hp, hp1, hp2, hpq⟩
        · left
          rw [tb_lor, hb]
          rfl
        · rcases Fcs p hp with hin | hc
          · left
            rw [tb_lor, orA_tb q rest p hin hpq]
            exact Bool.or_true _
          · exact Or.inr ⟨p.2, hp1, hp2, hc q hpq⟩
    · apply ih _ _ _ (fun p hp => hM p (List.mem_cons_of_mem _ hp))
        (fun p hp => hK p (List.mem_cons_of_mem _ hp)) hP'.2 ?_ Fus Fhs Fcs
      intro r hr q hq hrq
      by_cases hj : r.2 = it.2
      · rw [hj, fld_put_same _ _ _ _ bh, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · rw [← hj] at hq
          exact Ius r (List.mem_cons_of_mem _ hr) q hq hrq
        · exact land_zero_tb _ _ q (hP'.1 r hr hj.symm) hq hrq
      · rw [fld_put_ne _ _ _ _ _ bh hj] at hq
        exact Ius r (List.mem_cons_of_mem _ hr) q hq hrq

theorem perm_map_lift {α β : Type} (f : α → β) {l1 l2 : List β} (h : l1.Perm l2) :
    ∀ ps : List α, ps.map f = l1 → ∃ ps' : List α, ps'.Perm ps ∧ ps'.map f = l2 := by
  induction h with
  | nil => intro ps hps; exact ⟨ps, List.Perm.refl _, hps⟩
  | cons x _ ih =>
    intro ps hps
    rcases ps with _ | ⟨p, ps⟩
    · simp at hps
    · rw [List.map_cons, List.cons.injEq] at hps
      obtain ⟨qs, hq1, hq2⟩ := ih ps hps.2
      refine ⟨p :: qs, List.Perm.cons p hq1, ?_⟩
      rw [List.map_cons, hq2, hps.1]
  | swap x y l =>
    intro ps hps
    rcases ps with _ | ⟨p, _ | ⟨q, r⟩⟩
    · simp at hps
    · rw [List.map_cons, List.cons.injEq] at hps
      simp at hps
    · rw [List.map_cons, List.map_cons, List.cons.injEq, List.cons.injEq] at hps
      refine ⟨q :: p :: r, List.Perm.swap _ _ _, ?_⟩
      rw [List.map_cons, List.map_cons, hps.1, hps.2.1, hps.2.2]
  | trans _ _ ih1 ih2 =>
    intro ps hps
    obtain ⟨qs, a, b⟩ := ih1 ps hps
    obtain ⟨rs, c, d⟩ := ih2 qs b
    exact ⟨rs, c.trans a, d⟩

theorem go_complete (K base : ℕ) (all : List (ℕ × ℕ)) (its : List ℕ)
    (hperm : its.Perm (all.map Prod.fst))
    (hK : ∀ p ∈ all, p.2 ≤ K)
    (h1 : all.Pairwise (fun p r => p.2 = r.2 → Nat.land (fld p.1 1) (fld r.1 1) = 0))
    (h2 : ∀ i, 1 ≤ i → i ≤ K → ∀ q,
      (∃ U : ℕ, (∀ r, U.testBit r = true →
          ∃ p, p ∈ all ∧ p.2 = i ∧ (fld p.1 1).testBit r = true) ∧
        (hull U).testBit q = true) →
      base.testBit q = true ∨
        ∃ p, p ∈ all ∧ 1 ≤ p.2 ∧ p.2 ≤ i ∧ (fld p.1 0).testBit q = true) :
    go K base its 0 0 0 = true := by
  obtain ⟨ps, hps, hmap⟩ := perm_map_lift Prod.fst hperm.symm all rfl
  rw [← hmap]
  have hsym : ∀ {p r : ℕ × ℕ}, (p.2 = r.2 → Nat.land (fld p.1 1) (fld r.1 1) = 0) →
      (r.2 = p.2 → Nat.land (fld r.1 1) (fld p.1 1) = 0) := by
    intro p r h e
    have h' := h e.symm
    apply land_disj
    intro q ha hb
    exact land_zero_tb _ _ q h' hb ha
  apply go_inv K base (fun p => p ∈ all) h2 ps 0 0 0
  · exact fun p hp => hps.mem_iff.mp hp
  · exact fun p hp => hK p (hps.mem_iff.mp hp)
  · exact (hps.pairwise_iff hsym).mpr h1
  · intro r _ q hq
    rw [fld_zero] at hq
    exact Bool.noConfusion hq
  · intro j q hq
    rw [fld_zero] at hq
    exact Bool.noConfusion hq
  · intro j q hq
    rw [fld_zero] at hq
    exact Bool.noConfusion hq
  · exact fun p hp => Or.inl (hps.mem_iff.mpr hp)

theorem vs_eq (t t2 : ℕ) : ∀ l : List ℕ, vs t t2 (l.map rectW) =
    (l.filter (fun x => !(Nat.beq (Nat.land (priv t (rectW x)) t2) 0))).map
      (fun x => put (Nat.land (rectW x) full) 1 (priv t (rectW x))) := by
  intro l
  induction l with
  | nil => rfl
  | cons x l ih =>
    show cond (Nat.beq (Nat.land (priv t (rectW x)) t2) 0) (vs t t2 (l.map rectW))
      (put (Nat.land (rectW x) full) 1 (priv t (rectW x)) :: vs t t2 (l.map rectW)) = _
    rw [ih]
    cases hb : Nat.beq (Nat.land (priv t (rectW x)) t2) 0
    · rw [List.filter_cons_of_pos (by rw [hb]; rfl)]
      rfl
    · rw [List.filter_cons_of_neg (by rw [hb]; exact Bool.noConfusion)]
      rfl

theorem fcov_tb (t t2 q : ℕ) : ∀ as : List ℕ, ∀ a ∈ as,
    Nat.beq (Nat.land (priv t a) t2) 0 = true → a.testBit q = true →
    (fcov t t2 as).testBit q = true := by
  intro as
  induction as with
  | nil => intro a ha; simp at ha
  | cons b as ih =>
    intro a ha hb hq
    show (cond (Nat.beq (Nat.land (priv t b) t2) 0) (Nat.lor b (fcov t t2 as))
      (fcov t t2 as)).testBit q = true
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [hb]
      show (Nat.lor a (fcov t t2 as)).testBit q = true
      rw [tb_lor, hq]
      rfl
    · have := ih a ha hb hq
      cases Nat.beq (Nat.land (priv t b) t2) 0
      · exact this
      · show (Nat.lor b (fcov t t2 as)).testBit q = true
        rw [tb_lor, this]
        exact Bool.or_true _

theorem item_tb1 (a h q : ℕ) (hh : (fld (put (Nat.land a full) 1 h) 1).testBit q = true) :
    h.testBit q = true := by
  rw [fld_tb, put_tb, tb_land, full_tb] at hh
  have e : 576 * 1 + q - 576 * 1 = q := by omega
  have e1 : decide (576 * 1 + q < 576) = false := decide_eq_false (by omega)
  rw [e, e1, Bool.and_false, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true] at hh
  exact hh.1.2

theorem item_tb0 (a h q : ℕ) (hq : q < 576) (ha : a.testBit q = true) :
    (fld (put (Nat.land a full) 1 h) 0).testBit q = true := by
  rw [fld_tb, put_tb, tb_land, full_tb]
  have e : 576 * 0 + q = q := by omega
  rw [e, ha, decide_eq_true hq]
  rfl

theorem beq0_false {n : ℕ} (h : Nat.beq n 0 = false) : n ≠ 0 := by
  intro e
  rw [e] at h
  exact Bool.noConfusion h

theorem classP3_of_lab (K t t2 : ℕ) (l : List ℕ) (c : ℕ → ℕ)
    (hle : ∀ x ∈ l, Nat.land (priv t (rectW x)) t2 ≠ 0 → c x ≤ K)
    (hne : l.Pairwise (fun x y => Nat.land (priv t (rectW x)) t2 ≠ 0 →
      Nat.land (priv t (rectW y)) t2 ≠ 0 → c x = c y →
      Nat.land (priv t (rectW x)) (priv t (rectW y)) = 0))
    (hcov : ∀ i U : ℕ, 1 ≤ i → i ≤ K →
      (∀ r, U.testBit r = true → ∃ x ∈ l, Nat.land (priv t (rectW x)) t2 ≠ 0 ∧ c x = i ∧
        (priv t (rectW x)).testBit r = true) →
      ∀ q, (hull U).testBit q = true → ∃ y ∈ l, (rectW y).testBit q = true ∧
        (Nat.land (priv t (rectW y)) t2 ≠ 0 → 1 ≤ c y ∧ c y ≤ i)) :
    classP3 K t t2 (l.map rectW) = true := by
  have hmem : ∀ p : ℕ × ℕ,
      p ∈ (l.filter (fun x => !(Nat.beq (Nat.land (priv t (rectW x)) t2) 0))).map
        (fun x => (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x)) →
      ∃ x ∈ l, Nat.land (priv t (rectW x)) t2 ≠ 0 ∧
        p = (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x) := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
    refine ⟨x, hx1, ?_, rfl⟩
    apply beq0_false
    cases hb : Nat.beq (Nat.land (priv t (rectW x)) t2) 0
    · rfl
    · rw [hb] at hx2
      exact Bool.noConfusion hx2
  unfold classP3
  apply go_complete K _
    ((l.filter (fun x => !(Nat.beq (Nat.land (priv t (rectW x)) t2) 0))).map
      (fun x => (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x)))
  · have e : ((l.filter (fun x => !(Nat.beq (Nat.land (priv t (rectW x)) t2) 0))).map
        (fun x => (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x))).map Prod.fst =
        vs t t2 (l.map rectW) := by
      rw [vs_eq, List.map_map]
      rfl
    rw [e]
    cases Nat.blt 1 K
    · exact List.Perm.refl _
    · exact sortD_perm _ _
  · intro p hp
    obtain ⟨x, hx, hc, rfl⟩ := hmem p hp
    exact hle x hx hc
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.Pairwise.filter _ hne)
    intro x y hx hy hxy hc
    have hx' := hmem _ (List.mem_map_of_mem (f := fun x =>
      (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x)) hx)
    have hy' := hmem _ (List.mem_map_of_mem (f := fun x =>
      (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x)) hy)
    obtain ⟨x', _, hcx, ex⟩ := hx'
    obtain ⟨y', _, hcy, ey⟩ := hy'
    have ex1 := congrArg Prod.fst ex
    have ey1 := congrArg Prod.fst ey
    have ex2 := congrArg Prod.snd ex
    have ey2 := congrArg Prod.snd ey
    have hcx' : Nat.land (priv t (rectW x)) t2 ≠ 0 := by
      have hx2 := (List.mem_filter.mp hx).2
      apply beq0_false
      cases hb : Nat.beq (Nat.land (priv t (rectW x)) t2) 0
      · rfl
      · rw [hb] at hx2
        exact Bool.noConfusion hx2
    have hcy' : Nat.land (priv t (rectW y)) t2 ≠ 0 := by
      have hy2 := (List.mem_filter.mp hy).2
      apply beq0_false
      cases hb : Nat.beq (Nat.land (priv t (rectW y)) t2) 0
      · rfl
      · rw [hb] at hy2
        exact Bool.noConfusion hy2
    have h0 := hxy hcx' hcy' hc
    apply land_disj
    intro q ha hb
    exact land_zero_tb _ _ q h0 (item_tb1 _ _ q ha) (item_tb1 _ _ q hb)
  · intro i hi1 hi2 q hq
    obtain ⟨U, hU, hUq⟩ := hq
    have hq144 : q < 576 := (hull_spec U q hUq).1
    obtain ⟨y, hy, hyq, hyc⟩ := hcov i U hi1 hi2 (by
      intro r hr
      obtain ⟨p, hp, hpi, hpr⟩ := hU r hr
      obtain ⟨x, hx, hc, rfl⟩ := hmem p hp
      exact ⟨x, hx, hc, hpi, item_tb1 _ _ r hpr⟩) q hUq
    cases hb : Nat.beq (Nat.land (priv t (rectW y)) t2) 0
    · right
      have hc := hyc (beq0_false hb)
      refine ⟨(put (Nat.land (rectW y) full) 1 (priv t (rectW y)), c y), ?_, hc.1, hc.2,
        item_tb0 _ _ q hq144 hyq⟩
      apply List.mem_map_of_mem
      apply List.mem_filter.mpr
      refine ⟨hy, ?_⟩
      rw [hb]
      rfl
    · left
      exact fcov_tb t t2 q _ (rectW y) (List.mem_map_of_mem hy) hb hyq

theorem classP_of_classLab (l : List ℕ) (k : ℕ) (c : ℕ → ℕ)
    (h : ClassLab l (Nat.sub (Nat.succ k) l.length) c) : classP l k = true :=
  classP3_of_lab _ _ _ l c h.le h.ne h.cov

theorem classP_of_validLab (l : List ℕ) (k : ℕ) (c : ℕ → ℕ) (hnd : l.Nodup)
    (h : ValidLab l (Nat.sub (Nat.succ k) l.length) c) : classP l k = true :=
  classP_of_classLab l k c (h.classLab hnd)

theorem classP'_of_validLab (l : List ℕ) (k : ℕ) (c : ℕ → ℕ) (hnd : l.Nodup)
    (h : ValidLab l (Nat.sub (Nat.succ k) l.length) c) : classP' l k = true := by
  rw [classP'_eq]
  exact classP_of_validLab l k c hnd h

theorem reachMore {m : Bool} {S : Finset Nat} {k : Nat} (h : Reach m S k) : Reach m S (k+1) := by
  induction h using Reach.ind with
  | done k => exact Or.inl rfl
  | step D k u v w ka kb hu hv gate hd hb tail ih =>
    exact Or.inr ⟨u,v,w,ka,kb,hu,hv,gate,hd,hb,ih⟩

theorem reachPad {m : Bool} {S : Finset Nat} {k cap : Nat}
    (le : k ≤ cap) (h : Reach m S k) : Reach m S cap := by
  induction le with
  | refl => exact h
  | step _ ih => exact reachMore ih

def forceWord (w : Nat) (k : Nat → Bool) : Bool :=
  Nat.rec (k 0) (fun n _ => k (n + 1)) w

theorem forceWordEq (w : Nat) (k : Nat → Bool) : forceWord w k = k w := by
  cases w <;> rfl

def forceColumns (ws : List Nat) (k : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun f => f [])
    (fun a _ next f => forceWord a (fun w => next (fun tail => f (w :: tail)))) ws) k

theorem forceColumnsEq (ws : List Nat) (k : List Nat → Bool) : forceColumns ws k = k ws := by
  induction ws generalizing k with
  | nil => rfl
  | cons a ws ih =>
    change forceWord a (fun w => forceColumns ws (fun tail => k (w :: tail))) = _
    rw [forceWordEq, ih]

def tryFast (K base a h : Nat) (cont : Nat → Nat → Nat → Bool)
    (us hs cs n : Nat) : Bool :=
  Nat.rec false (fun i more =>
    let j := K - i
    forceWord (fld us j) (fun old =>
      if Nat.beq (old &&& h) 0 then
        forceWord (hull (old ||| h)) (fun box =>
          forceWord (put hs j box) (fun boxes =>
            forceWord (put cs j a) (fun covered =>
              (chkA' base boxes covered K K 0 && cont (put us j h) boxes covered) || more)))
      else more)) n

theorem tryFastEq (K base a h : Nat) (cont : Nat → Nat → Nat → Bool)
    (us hs cs n : Nat) : tryFast K base a h cont us hs cs n = tryL' K base a h cont us hs cs n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    let j := K-i
    let old := fld us j
    let box := hull (old ||| h)
    let boxes := put hs j box
    let covered := put cs j a
    change forceWord old (fun prev => if Nat.beq (prev &&& h) 0 then
      forceWord (hull (prev ||| h)) (fun shape =>
        forceWord (put hs j shape) (fun saved =>
          forceWord covered (fun bank =>
            (chkA' base saved bank K K 0 && cont (put us j h) saved bank) ||
              tryFast K base a h cont us hs cs i))) else tryFast K base a h cont us hs cs i)
      = bor (band (Nat.beq (old &&& h) 0)
        (band (chkA' base boxes covered K K 0) (cont (put us j h) boxes covered)))
        (tryL' K base a h cont us hs cs i)
    simp only [forceWordEq, ih, bor_eq, band_eq]
    cases Nat.beq (old &&& h) 0 <;> rfl

def goFast (K base : Nat) (items : List Nat) : Nat → Nat → Nat → Bool :=
  List.rec (fun _ _ _ => true)
    (fun item rest run us hs cs =>
      forceWord (base ||| orA' rest) (fun cover =>
        tryFast K cover (fld item 0) (fld item 1) run us hs cs (K+1))) items

theorem goFastEq (K base : Nat) (items : List Nat) : goFast K base items = go' K base items := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    funext us hs cs
    change forceWord (base ||| orA' rest) (fun cover =>
      tryFast K cover (fld item 0) (fld item 1) (goFast K base rest) us hs cs (K+1)) =
      tryL' K (base ||| orA' rest) (fld item 0) (fld item 1) (go' K base rest) us hs cs (K+1)
    rw [forceWordEq, tryFastEq, ih]

def classQFast (K : Nat) (as : List Nat) : Bool :=
  forceWord (tw' as 0 0) fun t =>
    forceColumns (mapP' t as) fun ps =>
      forceWord (tw' ps 0 0) fun t2 =>
        forceColumns (vs' t t2 as) fun items =>
          forceWord (fcov' t t2 as) fun cover =>
            goFast K cover (cond (Nat.blt 1 K) (sortD' items items) items) 0 0 0

theorem classQFastEq (K : Nat) (as : List Nat) : classQFast K as = classQ K as := by
  simp only [classQFast, forceWordEq, forceColumnsEq, goFastEq, classQ]
  cases Nat.blt 1 K <;> rfl

def forceClass (ws : List Nat) (fuel : Nat) : Bool :=
  forceColumns (mapW' ws) (classQFast (fuel + 1 - ws.length))

theorem forceClassEq (ws : List Nat) (fuel : Nat) : forceClass ws fuel = classP' ws fuel := by
  simp only [forceClass, forceColumnsEq, classQFastEq, classP']
  rfl

noncomputable def packedClassTerm : {f : List Nat → Nat → Bool // f = forceClass} := by
  refine ⟨?f, ?proof⟩
  case proof =>
    delta forceClass classQFast forceColumns forceWord goFast tryFast chkA' fld put subM hull hullC rowsOf colsOf orS orSL rowM full
      band bor bnot vs' fcov' priv tw' mapP' mapW' rectW' rect' tb' orA' sortD' insD' degI'
    beta_reduce
    exact rfl

noncomputable def packedClass : List Nat → Nat → Bool := packedClassTerm.1

theorem packedClassEq : packedClass = classP' := by
  unfold packedClass
  rw [packedClassTerm.2]
  funext ws fuel
  exact forceClassEq ws fuel

def orFast (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ acc => rectW' w ||| acc) ws

theorem orFastEq (ws : List Nat) : orFast ws = orR ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change rectW' w ||| orFast ws = rectW w ||| orR ws
    rw [rectW'_eq, ih]

def fastRectColumn (ws : List Nat) : Bool :=
  forceColumns (mapW' ws) fun rs =>
    forceWord (tw' rs 0 0) fun twice => hullsOK' twice rs 0

theorem fastRectColumnEq (ws : List Nat) : fastRectColumn ws = rectOK1 ws := by
  simp only [fastRectColumn, forceColumnsEq, forceWordEq, mapW'_eq, hullsOK'_eq, tw'_eq, rectOK1, avOK1]

noncomputable def fastRectTerm : {f : List Nat → Bool // f = fastRectColumn} := by
  refine ⟨?algorithm, ?proof⟩
  case proof =>
    delta fastRectColumn forceColumns forceWord mapW' hullsOK' tw' priv hull hullC rowsOf colsOf orS orSL rowM full rectW'
      rect' tb' band bor bnot
    beta_reduce
    exact rfl

noncomputable def fastRect := fastRectTerm.1

theorem fastRectEq (ws : List Nat) : fastRect ws = rectOK1 ws :=
  congrFun fastRectTerm.2 ws |>.trans (fastRectColumnEq ws)

end PackedRect

def mixStep (m : (List (Nat × Nat) × List (Nat × Nat))) (w : Nat) : Nat :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right

def mixMove (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (w : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) id
    (fun step _ next w => next (mixStep step w)) move) w

def MonoAuto (target : Nat) (stock : List Nat) (map : Fin rows → Fin rows) : Prop :=
  Function.Surjective map ∧ relabel map target = target ∧
    stock.toFinset.image (relabel map) = stock.toFinset

theorem monoImage {map : Fin rows → Fin rows} {target : Nat} {stock : List Nat}
    (auto : MonoAuto target stock map) (stockMasked : ∀ w ∈ stock, Masked (fullMask rows) w)
    {k : Nat} {S : Finset Nat}
    (stateMasked : ∀ w ∈ S, Masked (fullMask rows) w)
    (run : MonoPlan false (fullMask rows) target stock k S) :
    MonoPlan false (fullMask rows) target stock k (S.image (relabel map)) := by
  let f := relabel map
  have inj {a b : Nat} (ha : Masked (fullMask rows) a) (hb : Masked (fullMask rows) b) :
      f a = f b → a = b := relabelInj map auto.1 ha hb
  have maskConst : Masked (fullMask rows) (fullMask rows) := by simp [Masked]
  have zeroConst : Masked (fullMask rows) 0 := by simp [Masked]
  have proper {w : Nat} (hm : Masked (fullMask rows) w) (hp : properWord (fullMask rows) w) :
      properWord (fullMask rows) (f w) := by
    refine ⟨fun h => hp.1 (inj hm zeroConst (h.trans (relabelZero map).symm)),
      fun h => hp.2 (inj hm maskConst (h.trans (relabelMask map).symm))⟩
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := run
    change (Finset.image f {target}) = {target} ∧ _
    rw [Finset.image_singleton, show f target = target from auto.2.1]
    exact ⟨rfl, hp⟩
  | succ k ih =>
    obtain ⟨U,a,b,op,rfl,pa,pb,ab,fresh,old,_,tail⟩ := run
    let v := binWord op a b
    have ma := stateMasked a (Finset.mem_insert_self ..)
    have mb := stateMasked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : Masked (fullMask rows) v := by
      have av : ∀ w ∈ [a,b], Masked (fullMask rows) w := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro w (rfl | rfl) <;> assumption
      apply maskedGate av
      exact Or.inr ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
        cases op <;> simp [v, binWord]⟩
    have childMasked : ∀ w ∈ insert v U, Masked (fullMask rows) w := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hU
      · exact mv
      · exact stateMasked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have mapV : f v = binWord op (f a) (f b) := by
      cases op
      · exact relabelAnd ..
      · exact relabelOr ..
    have freshMap : f v ∉ (insert a (insert b U)).image f := by
      intro hh
      obtain ⟨w, hw, hEq⟩ := Finset.mem_image.mp hh
      have eq := inj (stateMasked _ hw) mv hEq
      change v ∉ _ at fresh
      exact fresh (eq ▸ hw)
    have oldMap : f v ∉ stock := by
      intro hm
      have he : f v ∈ stock.toFinset.image f := by
        rw [auto.2.2]
        exact List.mem_toFinset.mpr hm
      obtain ⟨w, hw, eq⟩ := Finset.mem_image.mp he
      have wm := List.mem_toFinset.mp hw
      have heq := inj (stockMasked _ wm) mv eq
      change v ∉ stock at old
      exact old (heq ▸ wm)
    have next := ih childMasked tail
    change MonoPlan false (fullMask rows) target stock (k+1) ((insert a (insert b U)).image f)
    refine ⟨U.image f,f a,f b,op,by simp only [Finset.image_insert],proper ma pa,proper mb pb,
      fun h => ab (inj ma mb h),?_,?_,by simp [DominanceRule],?_⟩
    · rwa [← mapV]
    · rwa [← mapV]
    · rw [Finset.image_insert] at next
      change MonoPlan false (fullMask rows) target stock k (insert (f v) (U.image f)) at next
      rw [mapV] at next
      exact next

def KWAuto (target : Nat) (stock : List Nat) (move : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 48 → Fin 48))) : Prop :=
  MonoAuto target stock move.2 ∧
    ∀ w, Masked (fullMask 48) w → mixMove move.1 w = relabel move.2 w

def imageWords (move : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 48 → Fin 48))) (ws : List Nat) : List Nat :=
  List.rec [] (fun w _ next => insertWord (mixMove move.1 w) next) ws

theorem imageWordsSet (move : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 48 → Fin 48))) (ws : List Nat)
    (agree : ∀ w ∈ ws, mixMove move.1 w = relabel move.2 w) :
    (imageWords move ws).toFinset = ws.toFinset.image (relabel move.2) := by
  induction ws with
  | nil => simp [imageWords]
  | cons w ws ih =>
    change (insertWord (mixMove move.1 w) (imageWords move ws)).toFinset = _
    rw [insertWordSet, ih (fun w h => agree w (List.mem_cons_of_mem _ h)),
      agree w (by simp), List.toFinset_cons, Finset.image_insert]

def kwMove (fuel : Nat) (ws : List Nat) (x y w : Nat) (keep : Nat) : (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (fuel - 1, insertWord w (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)), [(w,x,y)])

theorem binaryTransition {mask fuel : Nat} {x y : Nat} {d : Bool} {U : Finset Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hf : fuel ≠ 0)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : binWord d x y ∉ insert x (insert y U))
    (p : properWord mask (binWord d x y)) :
    ∃ a b keep child, a < b ∧ b < ws.length ∧ keep < 4 ∧
      childState mask (gateToken a b (if d then 1 else 0) keep) (fuel, ws, history) = some child ∧
      ws.getD a 0 = x ∧ ws.getD b 0 = y ∧ child.2.1 = (kwMove fuel ws x y (binWord d x y) keep).2.1 ∧
      child.1 = fuel - 1 ∧ child.2.2.head?.map Prod.fst = some (binWord d x y) ∧ child.2.1.Nodup ∧ child.2.1.toFinset = insert (binWord d x y) U := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := getWord xm
  have hy : ws.getD b 0 = y := getWord ym
  let v := binWord d x y
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep
    cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord saveY y (keepWord saveX x ws)
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, insertWord v rest, (v, x, y) :: history)
  refine ⟨a, b, keep, child, hab, hb, keepLt, ?_, ?_⟩
  · have eq := binaryChild (fuel := fuel) (history := history) d hab hb (by omega) hf keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨hx, hy, by simp [child, kwMove, rest, v, bx, by'], rfl, rfl, insertWordNodup (keepNodup (keepNodup nd saveX x) saveY y)
      (fun h => fn (keepSubset saveX x ws _ (keepSubset saveY y _ _ h))), ?_⟩
    change (insertWord v rest).toFinset = insert v U
    rw [insertWordSet, keepPairSet nd xy he]

theorem monoPlanPacked {enabled : Bool} {stock : List Nat} {k : Nat} {S : Finset Nat}
    (h : MonoPlan enabled 281474976710655 16777215 stock k S) :
    PackedRect.Reach false S k := by
  induction k generalizing S with
  | zero => exact h.1
  | succ k ih =>
    obtain ⟨U,a,b,op,eq,pa,pb,ab,fresh,old,rule,tail⟩ := h
    have allowed : ∀ d ∈ S, PackedRect.blk false (binWord op a b) d = false := by
      intro d hd
      apply Bool.eq_false_iff.mpr
      intro h
      have e : binWord op a b = d := by simpa [PackedRect.blk] using h
      exact fresh (e.symm ▸ hd)
    have ha : a ∈ S := by rw [eq]; simp
    have hb : b ∈ S := by rw [eq]; simp
    have opEq : binWord op a b = a &&& b ∨ binWord op a b = a ||| b := by
      cases op <;> simp [binWord]
    apply Or.inr
    refine ⟨a,b,binWord op a b,decide (a ∈ U),decide (b ∈ U),ha,hb,opEq,allowed,trivial,?_⟩
    rw [keepFilterEq ab eq]
    exact ih tail

theorem packedValidClass {enabled : Bool} {stock ws : List Nat} {k fuel : Nat}
    (nd : ws.Nodup) (cap : k ≤ fuel)
    (plan : MonoPlan enabled 281474976710655 16777215 stock k ws.toFinset) :
    PackedRect.covR (PackedRect.orR ws) = true ∧
      (if ws.length == fuel + 1 then PackedRect.rectOK1 ws else PackedRect.classP' ws fuel) = true := by
  have packed := monoPlanPacked plan
  have grow : PackedRect.Reach false ws.toFinset fuel := by
    exact PackedRect.reachPad cap packed
  have cover : PackedRect.covR (PackedRect.orR ws) = true := by
    cases h : PackedRect.covR (PackedRect.orR ws)
    · exact False.elim (PackedRect.cover_sound h grow)
    · rfl
  refine ⟨cover, ?_⟩
  by_cases hlen : ws.length = fuel + 1
  · simp [hlen, PackedRect.rectOK1_sound nd hlen grow]
  · obtain ⟨c, hc⟩ := PackedRect.reach_validLab nd grow
    simp [hlen, PackedRect.classP'_of_validLab _ _ c nd hc]

def MonoViable (enabled : Bool) (mask target : Nat) (stock : List Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  state.2.1.Nodup ∧ (∀ w ∈ state.2.1, Masked mask w) ∧
    ∃ k, k ≤ state.1 ∧ MonoPlan enabled mask target stock k state.2.1.toFinset

def monoBlocked (dom : Bool) (mask target : Nat) (stock : List Nat) (state child : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  match child.2.2.head? with
  | none => true
  | some (w, _, _) =>
    stock.contains w || (dom && (dominanceB mask target 0 w || dominanceB mask target mask w ||
      (state.2.1 ++ stock).any (fun d => dominanceB mask target d w)))

theorem monoBlockedClear {dom : Bool} {stock : List Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    {w : Nat} (value : child.2.2.head?.map Prod.fst = some w) (fresh : w ∉ stock)
    (rule : DominanceRule dom mask target stock state.2.1.toFinset w) :
    monoBlocked dom mask target stock state child = false := by
  cases eq : child.2.2.head? with
  | none => simp [eq] at value
  | some recipe =>
    unfold monoBlocked
    rw [eq]
    obtain ⟨v,a,b⟩ := recipe
    have ev : v = w := by simpa [eq] using value
    subst v
    have absent : stock.contains w = false := by simpa using fresh
    change (stock.contains w || _) = false
    rw [absent, Bool.false_or]
    cases enabled : dom
    · rfl
    have zero : dominanceB mask target 0 w = false :=
      Bool.eq_false_iff.mpr (fun h => rule enabled _ (Or.inr (Or.inl rfl)) (dominanceB_spec.mp h))
    have one : dominanceB mask target mask w = false :=
      Bool.eq_false_iff.mpr (fun h => rule enabled _ (Or.inr (Or.inr (Or.inl rfl))) (dominanceB_spec.mp h))
    have bank : (state.2.1 ++ stock).any (fun d => dominanceB mask target d w) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨d, hd, dc⟩ := List.any_eq_true.mp h
      rcases List.mem_append.mp hd with hl | hs
      · exact rule enabled d (Or.inl (List.mem_toFinset.mpr hl)) (dominanceB_spec.mp dc)
      · exact rule enabled d (Or.inr (Or.inr (Or.inr hs))) (dominanceB_spec.mp dc)
    simp [enabled, zero, one, bank]

theorem monoProgress {dom : Bool} {stock : List Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (width : state.2.1.length ≤ 64) (h : MonoViable dom mask target stock state) :
    target ∈ state.2.1 ∨ ∃ a b op keep child, a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4 ∧
      childState mask (gateToken a b op keep) state = some child ∧
      monoBlocked dom mask target stock state child = false ∧
      let x := state.2.1.getD a 0
      let y := state.2.1.getD b 0
      let w := if op == 0 then x &&& y else x ||| y
      properWord mask w ∧ w ∉ state.2.1 ∧ w ∉ stock ∧
      child.2.1 = (kwMove state.1 state.2.1 x y w keep).2.1 ∧
      child.1 = state.1 - 1 ∧ MonoViable dom mask target stock child := by
  obtain ⟨fuel,ws,history⟩ := state
  obtain ⟨nd, masked, k, cap, plan⟩ := h
  cases k with
  | zero =>
    exact Or.inl (List.mem_toFinset.mp (by rw [plan.1]; simp))
  | succ k =>
    right
    obtain ⟨U,x,y,d,he,px,py,xy,fresh,old,rule,tail⟩ := plan
    have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
    have ne : ws.idxOf x ≠ ws.idxOf y := by
      intro h
      apply xy
      rw [← getWord xm, h, getWord ym]
    have advance {x y : Nat} (eq : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
        (ordered : ws.idxOf x < ws.idxOf y) (fresh : binWord d x y ∉ ws.toFinset)
        (old : binWord d x y ∉ stock) (rule : DominanceRule dom mask target stock ws.toFinset (binWord d x y))
        (tail : MonoPlan dom mask target stock k (insert (binWord d x y) U)) :
        ∃ a b op keep child, a < b ∧ b < ws.length ∧ op < 2 ∧ keep < 4 ∧
          childState mask (gateToken a b op keep) (fuel, ws, history) = some child ∧
          monoBlocked dom mask target stock (fuel, ws, history) child = false ∧
          let left := ws.getD a 0
          let right := ws.getD b 0
          let w := if op == 0 then left &&& right else left ||| right
          properWord mask w ∧ w ∉ ws ∧ w ∉ stock ∧
          child.2.1 = (kwMove fuel ws left right w keep).2.1 ∧
          child.1 = fuel - 1 ∧ MonoViable dom mask target stock child := by
      have pf := liveWordProper (monoPlanLive tail) _ (Finset.mem_insert_self ..)
      have hf : fuel ≠ 0 := by change k + 1 ≤ fuel at cap; omega
      obtain ⟨a,b,keep,child,hab,hb,hk,eval,hx,hy,words,budget,val,nodup,childSet⟩ :=
        binaryTransition (fuel := fuel) (history := history) nd width hf eq xy ordered (by simpa only [← eq] using fresh) pf
      refine ⟨a,b,if d then 1 else 0,keep,child,hab,hb,by cases d <;> decide,hk,eval,
        monoBlockedClear val old rule,?_,?_,?_,?_,budget,nodup,?_,k,?_,?_⟩
      · simp only [hx,hy]; cases d <;> exact pf
      · simp only [hx,hy,← List.mem_toFinset]; cases d <;> exact fresh
      · simp only [hx,hy]; cases d <;> exact old
      · simp only [hx,hy]; cases d <;> exact words
      · intro w hw
        have hm := List.mem_toFinset.mpr hw
        rw [childSet] at hm
        rcases Finset.mem_insert.mp hm with rfl | hU
        · have av : ∀ w ∈ ws, Masked mask w := masked
          apply maskedGate av
          have hx : x ∈ ws := by rw [← List.mem_toFinset,eq]; simp
          have hy : y ∈ ws := by rw [← List.mem_toFinset,eq]; simp
          exact Or.inr ⟨x,y,Or.inr (Or.inr hx),Or.inr (Or.inr hy),by cases d <;> simp [binWord]⟩
        · apply masked
          rw [← List.mem_toFinset, eq]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU)
      · rw [budget]
        change k + 1 ≤ fuel at cap
        omega
      · rwa [childSet]
    by_cases order : ws.idxOf x < ws.idxOf y
    · exact advance he xy order fresh old rule tail
    · apply advance (x := y) (y := x)
      · rw [he, Finset.insert_comm]
      · exact xy.symm
      · omega
      · simpa only [binWord_comm d y x] using fresh
      · simpa only [binWord_comm d y x] using old
      · simpa only [binWord_comm d y x] using rule
      · simpa only [binWord_comm d y x] using tail

def kwTableSize (table : (Nat × Nat × (Nat → List Nat))) : Nat := table.1

def unpackKW (dictionary fieldBits width word : Nat) : List Nat :=
  (Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun i next data =>
      let slot := unpack data fieldBits i
      if slot == 0 then [] else unpack dictionary 48 (slot-1) :: next data) width) word

def packKW (width : Nat) (ws : List Nat) : Nat :=
  let packed := (List.rec (motive := fun _ => Nat → Nat) id
    (fun w _ next acc => next ((acc <<< 48) ||| w)) ws) 0
  packed <<< (48 * (width - ws.length))

def kwLookup (table : (Nat × Nat × (Nat → List Nat))) (i : Nat) : Option (List Nat) :=
  if i < kwTableSize table then some (table.2.2 i) else none

theorem kwLookupInside {table : (Nat × Nat × (Nat → List Nat))} {i : Nat} {ws : List Nat}
    (lookup : kwLookup table i = some ws) : i < kwTableSize table := by
  by_contra! h
  simp [kwLookup, Nat.not_lt.mpr h] at lookup

def kwWordsEq (a b : List Nat) : Bool :=
  (List.rec (motive := fun _ => List Nat → Bool)
    (fun ys => List.rec true (fun _ _ _ => false) ys)
    (fun x _ next ys => List.rec false (fun y tail _ => Nat.beq x y && next tail) ys) a) b

theorem kwWordsEqSpec {a b : List Nat} (h : kwWordsEq a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [kwWordsEq]
  | cons x xs ih =>
    cases b with
    | nil => contradiction
    | cons y ys =>
      change (Nat.beq x y && kwWordsEq xs ys) = true at h
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp h
      rw [Nat.beq_eq.mp head, ih tail]

def kwSearch (entries : (Nat × Nat × (Nat → List Nat))) (key : List Nat) (limit lo hi : Nat) : Bool :=
  let packed := packKW entries.2.1 key
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => false)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo + hi) / 2
        let stored := packKW entries.2.1 (entries.2.2 mid)
        if Nat.beq packed stored then
          match kwLookup entries mid with
          | none => false
          | some ws => kwWordsEq key ws
        else if Nat.blt packed stored then next lo mid else next (mid + 1) hi
      else false) limit) lo hi

def kwFind (entries : (Nat × Nat × (Nat → List Nat))) (key : List Nat) : Bool :=
  kwSearch entries key (entries.1.log2 + 2) 0 entries.1

theorem kwSearchSpec {entries : (Nat × Nat × (Nat → List Nat))} {key : List Nat} {limit lo hi : Nat}
    (ok : kwSearch entries key limit lo hi = true) : ∃ i : Nat, kwLookup entries i = some key := by
  induction limit generalizing lo hi with
  | zero => contradiction
  | succ limit ih =>
    let mid := (lo + hi) / 2
    let stored := packKW entries.2.1 (entries.2.2 mid)
    let packed := packKW entries.2.1 key
    change (if Nat.blt lo hi then
        if Nat.beq packed stored then
          match kwLookup entries mid with
          | none => false
          | some ws => kwWordsEq key ws
        else if Nat.blt packed stored then kwSearch entries key limit lo mid
          else kwSearch entries key limit (mid + 1) hi
      else false) = true at ok
    split at ok
    · split at ok
      · split at ok
        · contradiction
        next ws entry =>
          have eq : key = ws := kwWordsEqSpec ok
          exact ⟨mid, by rwa [eq]⟩
      · split at ok <;> exact ih ok
    · contradiction

theorem kwFindSpec {entries : (Nat × Nat × (Nat → List Nat))} {key : List Nat} (ok : kwFind entries key = true) :
    ∃ i : Nat, kwLookup entries i = some key := kwSearchSpec ok

def kwReferences (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 48 → Fin 48))) (entries memo : (Nat × Nat × (Nat → List Nat))) (ws : List Nat) : Bool :=
  (kwFind entries ws || kwFind memo ws) ||
    maps.any (fun f => let image := imageWords f ws; kwFind entries image || kwFind memo image)

def kwHintLookup (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 48 → Fin 48))) (entries memo : (Nat × Nat × (Nat → List Nat)))
    (ws : List Nat) (hint : Nat) : Bool :=
  if hint == 0 then false
  else
    let code := hint - 1
    let table := if (code / 16) % 2 == 0 then entries else memo
    match kwLookup table (code / 32) with
    | none => false
    | some stored =>
      let transform := code % 16
      if transform == 0 then kwWordsEq ws stored
      else
        match maps[transform - 1]? with
        | none => false
        | some f => kwWordsEq (imageWords f ws) stored

theorem kwHintSpec {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 48 → Fin 48))} {entries memo : (Nat × Nat × (Nat → List Nat))}
    {ws : List Nat} {hint : Nat} (ok : kwHintLookup maps entries memo ws hint = true) :
    ∃ key i, (kwLookup entries i = some key ∨ kwLookup memo i = some key) ∧
      (key = ws ∨ ∃ f ∈ maps, key = imageWords f ws) := by
  unfold kwHintLookup at ok
  split at ok
  · contradiction
  next good =>
    let index := (hint - 1) / 32
    let table := if (hint - 1) / 16 % 2 == 0 then entries else memo
    change (match kwLookup table index with
      | none => false
      | some stored =>
        if (hint - 1) % 16 == 0 then kwWordsEq ws stored
        else match maps[(hint - 1) % 16 - 1]? with
             | none => false
             | some f => kwWordsEq (imageWords f ws) stored) = true at ok
    split at ok
    · contradiction
    next stored found =>
      have member : kwLookup entries index = some stored ∨ kwLookup memo index = some stored := by
        unfold table at found
        split at found
        · exact Or.inl found
        · exact Or.inr found
      refine ⟨stored,index,member,?_⟩
      split at ok
      · exact Or.inl (kwWordsEqSpec ok).symm
      · split at ok
        · contradiction
        next f hf =>
          exact Or.inr ⟨f,List.mem_of_getElem? hf,(kwWordsEqSpec ok).symm⟩

def kwReferenceCheck (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 48 → Fin 48))) (entries memo : (Nat × Nat × (Nat → List Nat)))
    (ws : List Nat) (hint : Option Nat) : Bool :=
  match hint with
  | none => kwReferences maps entries memo ws
  | some code => kwHintLookup maps entries memo ws code

theorem kwReferenceSpec {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 48 → Fin 48))} {entries memo : (Nat × Nat × (Nat → List Nat))}
    {ws : List Nat} {hint : Option Nat}
    (ok : kwReferenceCheck maps entries memo ws hint = true) :
    ∃ key i, (kwLookup entries i = some key ∨ kwLookup memo i = some key) ∧
      (key = ws ∨ ∃ f ∈ maps, key = imageWords f ws) := by
  cases hint with
  | some code => exact kwHintSpec ok
  | none =>
    have ref {key : List Nat} (lookup : (kwFind entries key || kwFind memo key) = true) :
        ∃ i, kwLookup entries i = some key ∨ kwLookup memo i = some key := by
      rcases Bool.or_eq_true_iff.mp lookup with he | hm
      · obtain ⟨i,hi⟩ := kwFindSpec he; exact ⟨i,Or.inl hi⟩
      · obtain ⟨i,hi⟩ := kwFindSpec hm; exact ⟨i,Or.inr hi⟩
    rcases Bool.or_eq_true_iff.mp ok with base | image
    · obtain ⟨i,hi⟩ := ref base
      exact ⟨ws,i,hi,Or.inl rfl⟩
    · obtain ⟨f,hf,hm⟩ := List.any_eq_true.mp image
      obtain ⟨i,hi⟩ := ref hm
      exact ⟨_,i,hi,Or.inr ⟨f,hf,rfl⟩⟩

namespace Rank
open PackedRect

structure V where
  w : Nat
  h : Nat
  u : Nat

def fullP := (1 <<< 4096) - 1
def pat : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, i => let s := 2^n
              if i == n then (2^s-1) <<< s
              else let p := pat n i; p ||| (p <<< s)

theorem pat_bits {n i : Nat} (hi : i < n) (p : Nat) :
    (pat n i).testBit p = (decide (p < 2^n) && p.testBit i) := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    have pow : 2^(n+1) = 2^n*2 := pow_succ ..
    by_cases eq : i = n
    · subst i
      simp only [pat,beq_self_eq_true,ite_true,Nat.testBit_shiftLeft,
        Nat.testBit_two_pow_sub_one,pow]
      by_cases low : p < 2^n
      · simp [Nat.not_le_of_lt low,Nat.testBit_lt_two_pow low]
      · by_cases inside : p < 2^n*2
        · have e : p = 2^n + (p-2^n) := by omega
          have small : p-2^n < 2^n := by omega
          have b : p.testBit n = true := by
            conv_lhs => rw [e,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow small]
            rfl
          simp [Nat.le_of_not_gt low,small,inside,b]
        · have big : ¬ p - 2^n < 2^n := by omega
          simp [inside,big]
    · have ii : i < n := by omega
      simp only [pat,beq_eq_false_iff_ne.mpr eq,Bool.false_eq_true,ite_false,Nat.testBit_or,
        Nat.testBit_shiftLeft,ih ii,pow]
      by_cases low : p < 2^n
      · have inside : p < 2^n*2 := by omega
        simp [low,inside,Nat.not_le_of_lt low]
      · by_cases inside : p < 2^n*2
        · have small : p-2^n < 2^n := by omega
          have md : p % 2^n = p - 2^n := by
            rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt low),Nat.mod_eq_of_lt small]
          have bit := Nat.testBit_mod_two_pow p n i
          rw [md] at bit
          simp [low,inside,Nat.le_of_not_gt low,small,bit,ii]
        · have big : ¬ p-2^n < 2^n := by omega
          simp [inside,low,big]

def plane := pat 12

theorem planes (i : Fin 12) (p : Fin 4096) : (plane i.val).testBit p.val = p.val.testBit i.val := by
  have h : p.val < 2^12 := p.isLt
  simp [plane,pat_bits i.isLt,h]

def twiceR (ws : List Nat) : Nat := tw' (mapW' ws) 0 0

def others (ws : List Nat) (w : Nat) : Nat :=
  List.rec 0 (fun v _ o => if v == w then o else rectW' v ||| o) ws

def verts (ws : List Nat) (t : Nat) : List V :=
  ws.map fun w => ⟨w,priv t (rectW' w),rectW' w &&& (full ^^^ others ws w)⟩

def score (p : V → Bool) : List V → Nat
  | [] => 0
  | e :: es => 2 * score p es + (if p e then 1 else 0)

def support (p : V → Bool) : List V → Nat
  | [] => 0
  | e :: es => if p e then e.h ||| support p es else support p es

def groups (es : List V) : List (Nat × Nat) :=
  List.rec [(0,0)] (fun e _ gs => gs.flatMap fun g =>
    let m := 2*g.1
    let p := (m,g.2)
    if e.h &&& g.2 == 0 then [p,(m+1,e.h ||| g.2)] else [p]) es

def gate (h : Nat) : List V → Nat → Nat → Nat
  | [], _, _ => fullP
  | e :: es, i, m =>
    let rest := gate h es (i+1) (m/2)
    if m.testBit 0 then (fullP ^^^ plane i) &&& rest
    else if e.u &&& h == 0 then rest else plane i &&& rest

def steps (es : List V) (gs : List (Nat × Nat)) : List (Nat × Nat) :=
  gs.map fun g => (g.1,gate (hull g.2) es 0 g.1)

def advance (ms : List (Nat × Nat)) (v : Nat) : Nat :=
  List.rec 0 (fun g _ rest => ((v &&& g.2) <<< g.1) ||| rest) ms

def reachV (ms : List (Nat × Nat)) (k : Nat) : Nat :=
  Nat.rec 1 (fun _ last => advance ms last) k

def forcePairs (xs : List (Nat × Nat)) (k : List (Nat × Nat) → Bool) :=
  (List.rec (motive := fun _ => (List (Nat × Nat) → Bool) → Bool) (fun cont => cont [])
    (fun p _ next cont => forceWord p.1 fun a => forceWord p.2 fun b =>
      next (fun rest => cont ((a,b)::rest))) xs) k

theorem forcePairs_eq (xs : List (Nat × Nat)) (k : List (Nat × Nat) → Bool) : forcePairs xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    change forceWord p.1 (fun a => forceWord p.2 (fun b => forcePairs tail (fun rest => k ((a,b)::rest)))) = _
    rw [forceWordEq,forceWordEq,ih]

def calcC (ms : List (Nat × Nat)) (k : Nat) (cont : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => (Nat → Bool) → Bool) (fun f => f 1)
    (fun _ next f => next fun v => forceWord (advance ms v) f) k) cont

theorem calcC_eq (ms : List (Nat × Nat)) (k : Nat) (cont : Nat → Bool) : calcC ms k cont = cont (reachV ms k) := by
  induction k generalizing cont with
  | zero => rfl
  | succ k ih =>
    change calcC ms k (fun v => forceWord (advance ms v) cont) = _
    rw [ih,forceWordEq]
    rfl

def conflict (es : List V) := tw' (es.map V.h) 0 0
def selectV (es : List V) := es.filter (fun e => e.h &&& conflict es != 0)

theorem filterV (f : Nat → V) (p : V → Bool) (ws : List Nat) :
    (ws.map f).filter p = (ws.filter (fun w => p (f w))).map f := by
  induction ws with
  | nil => rfl
  | cons w tail ih => cases h : p (f w) <;> simp [h,ih]

def test (ws : List Nat) (K : Nat) : Bool :=
  let es := selectV (verts ws (twiceR ws))
  let tot := (1 <<< es.length)-1
  forcePairs (groups es) fun gs =>
    forcePairs (steps es gs) fun ms =>
      calcC ms K fun v => gs.any fun g => v.testBit (tot - g.1)

theorem support_bit {p : V → Bool} {es : List V} {q : Nat} :
    (support p es).testBit q = true ↔ ∃ e ∈ es, p e = true ∧ e.h.testBit q = true := by
  induction es with
  | nil => simp [support]
  | cons e es ih =>
    cases h : p e <;> simp [support,h,ih,Nat.testBit_or] <;> grind

theorem groups_mem (p : V → Bool) {xs : List V}
    (ind : xs.Pairwise (fun a b => p a = true → p b = true → a.h &&& b.h = 0)) :
    (score p xs,support p xs) ∈ groups xs := by
  induction xs with
  | nil => simp [score,support,groups]
  | cons a xs ih =>
    have tail := ih (List.pairwise_cons.mp ind).2
    change _ ∈ (groups xs).flatMap _
    apply List.mem_flatMap.mpr
    refine ⟨_,tail,?_⟩
    cases h : p a
    · simp [score,support,h]; split <;> simp
    · have disj : a.h &&& support p xs = 0 := by
        apply land_disj
        intro q ha hr
        obtain ⟨b,hb,hp,ht⟩ := support_bit.mp hr
        exact land_zero_tb _ _ q ((List.pairwise_cons.mp ind).1 b hb h hp) ha ht
      simp [disj,score,support,h]

theorem score_bound (p : V → Bool) (xs : List V) : score p xs < 2 ^ xs.length := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons e xs ih => simp only [score,List.length_cons,pow_succ]; split <;> omega

theorem score_bit (p : V → Bool) (xs : List V) (i : Nat) (e : V) (he : xs[i]? = some e) :
    (score p xs).testBit i = p e := by
  induction xs generalizing i with
  | nil => simp at he
  | cons a xs ih =>
    cases i with
    | zero =>
      have ea : a = e := by simpa using he
      subst e
      cases h : p a <;> simp [score,h,Nat.testBit_zero]
    | succ i =>
      change xs[i]? = some e at he
      rw [score,Nat.testBit_succ]
      have eq : (2 * score p xs + (if p a then 1 else 0)) / 2 = score p xs := by split <;> omega
      rw [eq]
      exact ih i he

theorem score_add (a b c : V → Bool) (xs : List V)
    (bits : ∀ e ∈ xs, (if c e then 1 else 0) = (if a e then 1 else 0) + (if b e then 1 else 0)) :
    score a xs + score b xs = score c xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    have h := bits e (by simp)
    have t := ih (fun v hv => bits v (by simp [hv]))
    simp only [score]
    omega

theorem score_all (xs : List V) : score (fun _ => true) xs = 2^xs.length-1 := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    simp only [score,ite_true,ih,List.length_cons,pow_succ]
    have : 0 < 2^xs.length := by positivity
    omega

theorem gate_bit {h p m i : Nat} {xs : List V} (cap : p < 4096) (width : i+xs.length ≤ 12)
    (ok : ∀ j e, xs[j]? = some e →
      (m.testBit j = true → p.testBit (i+j) = false) ∧
      (m.testBit j = false → e.u &&& h ≠ 0 → p.testBit (i+j) = true)) :
    (gate h xs i m).testBit p = true := by
  have fp : fullP.testBit p = true := by simpa [fullP,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one] using cap
  induction xs generalizing i m with
  | nil => exact fp
  | cons e xs ih =>
    have hi : i < 12 := by simp at width; omega
    have hp := planes ⟨i,hi⟩ ⟨p,cap⟩
    have hd := ok 0 e (by simp)
    simp only [Nat.add_zero] at hd
    have tail : (gate h xs (i+1) (m/2)).testBit p = true := by
      apply ih (by simp at width; omega)
      intro j v hv
      have hh := ok (j+1) v (by simpa using hv)
      simpa only [Nat.testBit_succ,Nat.add_assoc,Nat.add_comm 1] using hh
    cases z : m.testBit 0
    · by_cases emp : e.u &&& h = 0
      · simpa [gate,z,emp] using tail
      · simp [gate,z,emp,Nat.testBit_and,tail,hp,hd.2 z emp]
    · simp [gate,z,Nat.testBit_and,Nat.testBit_xor,tail,fp,hp,hd.1 z]

theorem advance_bit {ms : List (Nat × Nat)} {m g v p : Nat} (mem : (m,g) ∈ ms)
    (a : v.testBit p = true) (b : g.testBit p = true) : (advance ms v).testBit (p+m) = true := by
  induction ms with
  | nil => simp at mem
  | cons q qs ih =>
    change (((v &&& q.2) <<< q.1) ||| advance qs v).testBit (p+m) = true
    rcases List.mem_cons.mp mem with eq | hm
    · subst q; simp [Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_and,a,b]
    · simp [Nat.testBit_or,ih hm]
open PackedRect

theorem others_bit {ws : List Nat} {w v q : Nat} (hv : v ∈ ws) (ne : v ≠ w)
    (bit : (rectW v).testBit q = true) : (others ws w).testBit q = true := by
  induction ws with
  | nil => simp at hv
  | cons a xs ih =>
    change (if a == w then others xs w else rectW' a ||| others xs w).testBit q = true
    rcases List.mem_cons.mp hv with rfl | mem
    · simp [ne,rectW'_eq,Nat.testBit_or,bit]
    · split
      · exact ih mem
      · simp [Nat.testBit_or,ih mem]

theorem overlap {a b : Nat} (h : a &&& b ≠ 0) : ∃ q, a.testBit q = true ∧ b.testBit q = true := by
  by_contra! no
  exact h (land_disj a b (fun q ha hb => no q ha hb))

def eqC (c : V → Nat) (t : Nat) (e : V) := decide (c e = t)
def leC (c : V → Nat) (t : Nat) (e : V) := decide (0 < c e ∧ c e ≤ t)

theorem rankModel {ws : List Nat} {K : Nat} {c : Nat → Nat} (nd : ws.Nodup) (valid : ValidLab ws K c) :
    let es := selectV (verts ws (twiceR ws))
    let f := fun e : V => c e.w
    (∀ e ∈ es, f e ≤ K) ∧
    (∀ t, es.Pairwise (fun a b => eqC f t a = true → eqC f t b = true → a.h &&& b.h = 0)) ∧
    (∀ t, 0 < t → ∀ e ∈ es, e.u &&& hull (support (eqC f t) es) ≠ 0 → 0 < f e ∧ f e ≤ t) := by
  let t0 := tw (ws.map rectW) 0 0
  have et : twiceR ws = t0 := by simp [twiceR,t0,tw'_eq,mapW'_eq]
  let mk := fun w : Nat => (⟨w,priv t0 (rectW w), rectW w &&& (full ^^^ others ws w)⟩ : V)
  let pred := fun e : V => e.h &&& conflict (ws.map mk) != 0
  let active := ws.filter (fun w => pred (mk w))
  have sub : ∀ w ∈ active, w ∈ ws := fun _ h => List.mem_of_mem_filter h
  let es := active.map mk
  change _ ∧ _ ∧ _
  have ev : selectV (verts ws (twiceR ws)) = es := by
    have a : verts ws (twiceR ws) = ws.map mk := by simp [verts,mk,et,rectW'_eq]
    rw [a]
    exact filterV mk pred ws
  rw [ev]
  refine ⟨?_,?_,?_⟩
  · intro e he
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp he
    exact valid.1 w (sub w hw)
  · intro t
    apply List.pairwise_map.mpr
    apply (nd.filter _).imp_of_mem
    intro x y hx hy xy ax ay
    apply valid.2.1 x (sub x hx) y (sub y hy) xy
    change decide (c x = t) = true at ax
    change decide (c y = t) = true at ay
    exact (of_decide_eq_true ax).trans (of_decide_eq_true ay).symm
  · intro t pos e he dep
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp he
    obtain ⟨q,uniq,hq⟩ := overlap dep
    let U := support (eqC (fun e => c e.w) t) es
    have sup {r : Nat} (bit : U.testBit r = true) :
        ∃ x ∈ ws, c x = t ∧ (priv t0 (rectW x)).testBit r = true := by
      obtain ⟨entry,he,eq,bit⟩ := support_bit.mp bit
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
      exact ⟨x,sub x hx,of_decide_eq_true eq,bit⟩
    obtain ⟨y,hy,lo,hi,yes⟩ := valid.2.2.1 t U pos (fun _ => sup) q hq
    have yEq : y = w := by
      by_contra ne
      have bad := others_bit hy ne yes
      have range := (hull_spec U q hq).1
      change (rectW w &&& (full ^^^ others ws w)).testBit q = true at uniq
      simp [Nat.testBit_and,Nat.testBit_xor,full_tb,range,bad] at uniq
    subst y
    exact ⟨lo,hi⟩

theorem testValid {ws : List Nat} {K : Nat} {c : Nat → Nat} (width : ws.length ≤ 12)
    (nd : ws.Nodup) (valid : ValidLab ws K c) : test ws K = true := by
  let es := selectV (verts ws (twiceR ws))
  let f := fun e : V => c e.w
  let gs := groups es
  let ms := steps es gs
  have len : es.length ≤ ws.length := by
    exact le_trans (List.length_filter_le ..) (by simp [verts])
  obtain ⟨bounded,ind,dep⟩ := rankModel nd valid
  change ∀ t, es.Pairwise (fun a b => eqC f t a = true → eqC f t b = true → a.h &&& b.h = 0) at ind
  change ∀ t, 0 < t → ∀ e ∈ es, e.u &&& hull (support (eqC f t) es) ≠ 0 → 0 < f e ∧ f e ≤ t at dep
  have reach (t : Nat) : (reachV ms t).testBit (score (leC f t) es) = true := by
    induction t with
    | zero =>
      have allz : ∀ xs : List V, score (leC f 0) xs = 0 := by
        intro xs
        induction xs with
        | nil => rfl
        | cons e xs ih => simp [score,ih,leC]; omega
      rw [allz]
      change (1 : Nat).testBit 0 = true
      decide
    | succ t ih =>
      let a := score (eqC f (t+1)) es
      let p := score (leC f t) es
      let h := support (eqC f (t+1)) es
      have mem : (a,h) ∈ gs := groups_mem _ (ind _)
      have mg : (a,gate (hull h) es 0 a) ∈ ms := List.mem_map_of_mem mem
      have sum : p + a = score (leC f (t+1)) es := by
        apply score_add
        intro e _
        simp only [leC,eqC,decide_eq_true_eq]
        split <;> split <;> split <;> omega
      have ub := score_bound (leC f t) es
      have lim : 2^es.length ≤ 4096 := Nat.pow_le_pow_right (by decide) (by omega : es.length ≤ 12)
      have gb : (gate (hull h) es 0 a).testBit p = true := by
        apply gate_bit (Nat.lt_of_lt_of_le ub lim) (by omega)
        intro j e he
        simp only [Nat.zero_add]
        rw [show a.testBit j = eqC f (t+1) e from score_bit _ es j e he,
          show p.testBit j = leC f t e from score_bit _ es j e he]
        have he' := List.mem_of_getElem? he
        simp only [leC,eqC,decide_eq_true_eq,decide_eq_false_iff_not]
        constructor
        · omega
        · intro ne hh
          have := dep (t+1) (by omega) e he' hh
          omega
      rw [← sum]
      exact advance_bit mg ih gb
  let m := score (eqC f 0) es
  let p := score (leC f K) es
  have fin : p + m = (1 <<< es.length)-1 := by
    rw [Nat.shiftLeft_eq,one_mul,← score_all]
    apply score_add
    intro e he
    have hb := bounded e he
    change f e ≤ K at hb
    simp only [leC,eqC,decide_eq_true_eq,ite_true]
    split <;> split <;> omega
  simp only [test,forcePairs_eq,calcC_eq,List.any_eq_true]
  refine ⟨(m,support (eqC f 0) es),groups_mem _ (ind 0),?_⟩
  change (reachV ms K).testBit ((1 <<< es.length)-1-m) = true
  have eq : (1 <<< es.length)-1-m = p := by omega
  rw [eq]
  exact reach K
open PackedRect

def forceVs (xs : List V) (k : List V → Bool) : Bool :=
  (List.rec (motive := fun _ => (List V → Bool) → Bool) (fun cont => cont [])
    (fun p _ next cont => forceWord p.h fun h => forceWord p.u fun u =>
      next (fun rest => cont (⟨p.w,h,u⟩::rest))) xs) k

theorem forceVs_eq (xs : List V) (k : List V → Bool) : forceVs xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    change forceWord p.h (fun h => forceWord p.u (fun u => forceVs tail (fun rest => k (⟨p.w,h,u⟩::rest)))) = _
    rw [forceWordEq,forceWordEq,ih]

def tabs : List V → Nat → List (Nat × Nat)
  | [], _ => []
  | e :: es,i => (e.u,plane i) :: tabs es (i+1)

def gateW (h : Nat) (xs : List (Nat × Nat)) : Nat → Nat :=
  List.rec (fun _ => fullP) (fun q _ next m =>
    let rest := next (m >>> 1)
    if m.testBit 0 then (fullP ^^^ q.2) &&& rest
    else if q.1 &&& h == 0 then rest else q.2 &&& rest) xs

theorem gateW_eq (h : Nat) (xs : List V) (i m : Nat) : gateW h (tabs xs i) m = gate h xs i m := by
  induction xs generalizing i m with
  | nil => rfl
  | cons e xs ih =>
    change (if m.testBit 0 then _ &&& gateW h (tabs xs (i+1)) (m >>> 1)
      else if e.u &&& h == 0 then gateW h (tabs xs (i+1)) (m >>> 1)
        else _ &&& gateW h (tabs xs (i+1)) (m >>> 1)) = _
    rw [ih,Nat.shiftRight_eq_div_pow]
    rfl

def makeSteps (tabs : List (Nat × Nat)) (gs : List (Nat × Nat))
    (k : List (Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => (List (Nat × Nat) → Bool) → Bool) (fun cont => cont [])
    (fun g _ next cont => forceWord (hull g.2) fun h =>
      forceWord (gateW h tabs g.1) fun bits =>
        next (fun rest => cont ((g.1,bits)::rest))) gs) k

theorem makeSteps_eq (xs : List V) (gs : List (Nat × Nat)) (k : List (Nat × Nat) → Bool) :
    makeSteps (tabs xs 0) gs k = k (steps xs gs) := by
  induction gs generalizing k with
  | nil => rfl
  | cons g gs ih =>
    change forceWord (hull g.2) (fun h => forceWord (gateW h (tabs xs 0) g.1) (fun bits =>
      makeSteps (tabs xs 0) gs (fun r => k ((g.1,bits)::r)))) = _
    rw [forceWordEq,forceWordEq,ih,gateW_eq]
    rfl

def rankFast (ws : List Nat) (K : Nat) : Bool :=
  forceWord (twiceR ws) fun t =>
    forceVs (verts ws t) fun all =>
      forceWord (conflict all) fun d =>
       let es := all.filter (fun e => e.h &&& d != 0)
       let tot := (1 <<< es.length)-1
       forcePairs (tabs es 0) fun cols =>
         forcePairs (groups es) fun gs =>
           makeSteps cols gs fun ms =>
             calcC ms K fun v => gs.any fun g => v.testBit (tot - g.1)

theorem rankFast_eq (ws : List Nat) (K : Nat) : rankFast ws K = test ws K := by
  simp only [rankFast,test,forceVs_eq,forcePairs_eq,forceWordEq,makeSteps_eq,selectV]

noncomputable def rankTerm : {f : List Nat → Nat → Bool // f = rankFast} := by
  refine ⟨?algo,?pr⟩
  case pr =>
    delta rankFast forceWord forceVs forcePairs makeSteps calcC advance gateW
    beta_reduce
    exact rfl

theorem rankTermValid {ws : List Nat} {K : Nat} {c : Nat → Nat} (width : ws.length ≤ 12)
    (nd : ws.Nodup) (valid : ValidLab ws K c) : rankTerm.1 ws K = true := by
  rw [rankTerm.2,rankFast_eq]
  exact testValid width nd valid
end Rank
def useRank (ws : List Nat) (fuel : Nat) : Bool :=
  decide (ws.length ≤ 12 ∧ 2 ≤ fuel+1-ws.length)

noncomputable def kwColor (fuel : Nat) (ws : List Nat) : Bool :=
  if useRank ws fuel then Rank.rankTerm.1 ws (fuel+1-ws.length)
  else if ws.length == fuel + 1 then PackedRect.fastRect ws else PackedRect.packedClass ws fuel

noncomputable def kwPruned (fuel : Nat) (ws : List Nat) : Bool :=
  ws.length > fuel + 1 || !kwColor fuel ws || !PackedRect.covR (PackedRect.orFast ws)

noncomputable def kwClosed (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 48 → Fin 48)))
    (entries memo : (Nat × Nat × (Nat → List Nat))) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (hint : Option Nat := none) : Bool :=
  let (fuel, ws, _) := state
  ws.length > fuel + 1 || !PackedRect.covR (PackedRect.orFast ws) ||
    (!ws.contains 16777215 && (fuel == 0 || kwReferenceCheck maps entries memo ws hint || !kwColor fuel ws))

def kwSortedAfter (previous : Nat) (ws : List Nat) : Bool :=
  (List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun w _ next prior => Nat.blt prior w && next w) ws) previous

theorem kwSortedSpec {previous : Nat} {ws : List Nat} (valid : kwSortedAfter previous ws = true) :
    (previous :: ws).Pairwise (· < ·) := by
  induction ws generalizing previous with
  | nil => simp
  | cons w tail ih =>
    change (Nat.blt previous w && kwSortedAfter w tail) = true at valid
    obtain ⟨less, sorted⟩ := Bool.and_eq_true_iff.mp valid
    exact List.Pairwise.cons_cons_of_trans (Nat.blt_eq.mp less) (ih sorted)

def kwStateValid (ws : List Nat) : Bool :=
  kwSortedAfter 0 ws && (ws.all fun w => w &&& 281474976710655 == w)

theorem kwStateValidSpec {ws : List Nat} (valid : kwStateValid ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, Masked 281474976710655 w := by
  simp only [kwStateValid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Masked] at valid
  refine ⟨?_, valid.2⟩
  exact (List.pairwise_cons.mp (kwSortedSpec valid.1)).2.imp (fun h => Nat.ne_of_lt h)

noncomputable def kwAfterCover (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 48 → Fin 48)))
    (next memo : (Nat × Nat × (Nat → List Nat))) (fuel : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  ws.length > fuel + 1 ||
    (!ws.contains 16777215 && (fuel == 0 || kwReferenceCheck maps next memo ws (some hint) || !kwColor fuel ws))

def kwCoverRest (ws : List Nat) (x y : Nat) : Nat :=
  List.rec 0 (fun w _ next => if w == x || w == y then next else PackedRect.rectW' w ||| next) ws

def kwCoverAdd (rest x y out : Nat) (keep : Nat) : Nat :=
  let left := if keep.testBit 0 then PackedRect.rectW' x else 0
  let right := if keep.testBit 1 then PackedRect.rectW' y else 0
  (rest ||| PackedRect.rectW' out) ||| (left ||| right)

def kwForceWord (word : Nat) (cont : Nat → Bool) : Bool :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word

theorem kwForceWordEq (word : Nat) (cont : Nat → Bool) :
    kwForceWord word cont = cont word := by cases word <;> rfl

def kwForceWords (words : List Nat) (cont : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => kwForceWord w (fun v => next (fun rest => k (v :: rest)))) words) cont

theorem kwForceWordsEq (words : List Nat) (cont : List Nat → Bool) :
    kwForceWords words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change kwForceWord w (fun v => kwForceWords ws (fun rest => cont (v :: rest))) = _
    rw [kwForceWordEq, ih]

def kwRetainedCount (size keep : Nat) : Nat :=
  (size + 1 - (if keep.testBit 0 then 0 else 1)) - (if keep.testBit 1 then 0 else 1)

def kwCachedRest (ws cols : List Nat) (x y : Nat) : Nat :=
  (List.rec (motive := fun _ => List Nat → Nat) (fun _ => 0)
    (fun w _ more cs => List.rec 0 (fun c tail _ =>
      if Nat.beq w x || Nat.beq w y then more tail else Nat.lor c (more tail)) cs) ws) cols

theorem kwCachedRestEq (ws : List Nat) (x y : Nat) :
    kwCachedRest ws (PackedRect.mapW' ws) x y = kwCoverRest ws x y := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change (if Nat.beq w x || Nat.beq w y then kwCachedRest ws (PackedRect.mapW' ws) x y
      else PackedRect.rectW' w ||| kwCachedRest ws (PackedRect.mapW' ws) x y) = _
    rw [ih]
    rfl

def kwCachedAdd (rest x y out : Nat) (keep : Nat) : Nat :=
  (rest ||| out) ||| ((if keep.testBit 0 then x else 0) ||| (if keep.testBit 1 then y else 0))

theorem kwCachedAddEq {ws : List Nat} {a b : Nat} (ha : a < ws.length) (hb : b < ws.length)
    (rest out keep : Nat) :
    kwCachedAdd rest ((PackedRect.mapW' ws).getD a 0) ((PackedRect.mapW' ws).getD b 0)
      (PackedRect.rectW' out) keep = kwCoverAdd rest (ws.getD a 0) (ws.getD b 0) out keep := by
  rw [PackedRect.mapW'_eq]
  simp only [kwCachedAdd, kwCoverAdd, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.map_some,
    Option.getD_some, PackedRect.rectW'_eq]

def kwScanWords (check : Nat → Nat → Bool) (ws : List Nat) (start : Nat) : Bool :=
  (List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun w _ rest i => check i w && rest (i+1)) ws) start

theorem kwScanAt {check : Nat → Nat → Bool} {ws : List Nat} {start i : Nat}
    (ok : kwScanWords check ws start = true) (inside : i < ws.length) :
    check (start+i) (ws.getD i 0) = true := by
  induction ws generalizing start i with
  | nil => simp at inside
  | cons w ws ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases i with
    | zero => exact head
    | succ i =>
      have e : start+i.succ = (start+1)+i := by omega
      rw [e]
      exact ih tail (by simpa using inside)

def kwScanPairs (check : Nat → Nat → Nat → Nat → Bool) (ws : List Nat) (start : Nat) : Bool :=
  (List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun w tail rest i => kwScanWords (check i w) tail (i+1) && rest (i+1)) ws) start

theorem kwScanPairAt {check : Nat → Nat → Nat → Nat → Bool} {ws : List Nat} {start a b : Nat}
    (ok : kwScanPairs check ws start = true) (lt : a < b) (inside : b < ws.length) :
    check (start+a) (ws.getD a 0) (start+b) (ws.getD b 0) = true := by
  induction ws generalizing start a b with
  | nil => simp at inside
  | cons w ws ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases b with
    | zero => omega
    | succ b =>
      have eb : start+b.succ = (start+1)+b := by omega
      rw [eb]
      cases a with
      | zero => exact kwScanAt head (by simpa using inside)
      | succ a =>
        have ea : start+a.succ = (start+1)+a := by omega
        rw [ea]
        exact ih tail (by omega) (by simpa using inside)

namespace PackedRect

def cachedV (t2 : Nat) (as hs : List Nat) : List Nat :=
  (List.rec (motive := fun _ => List Nat → List Nat) (fun _ => []) (fun a _ next ps => List.rec [] (fun h tail _ =>
      if Nat.beq (h &&& t2) 0 then next tail else put (a &&& full) 1 h :: next tail) ps) as) hs

def cachedF (t2 : Nat) (as hs : List Nat) : Nat :=
  (List.rec (motive := fun _ => List Nat → Nat) (fun _ => 0) (fun a _ next ps => List.rec 0 (fun h tail _ =>
      if Nat.beq (h &&& t2) 0 then a ||| next tail else next tail) ps) as) hs

theorem cachedV_eq (t t2 : Nat) (as : List Nat) : cachedV t2 as (mapP' t as) = vs' t t2 as := by
  induction as with
  | nil => rfl
  | cons a xs ih =>
    change (if Nat.beq (priv t a &&& t2) 0 then cachedV t2 xs (mapP' t xs) else _ :: cachedV t2 xs (mapP' t xs)) =
      Bool.rec (_ :: vs' t t2 xs) (vs' t t2 xs) (Nat.beq (priv t a &&& t2) 0)
    rw [ih]
    cases Nat.beq (priv t a &&& t2) 0 <;> rfl

theorem cachedF_eq (t t2 : Nat) (as : List Nat) : cachedF t2 as (mapP' t as) = fcov' t t2 as := by
  induction as with
  | nil => rfl
  | cons a xs ih =>
    change (if Nat.beq (priv t a &&& t2) 0 then a ||| cachedF t2 xs (mapP' t xs) else cachedF t2 xs (mapP' t xs)) =
      Bool.rec (fcov' t t2 xs) (a ||| fcov' t t2 xs) (Nat.beq (priv t a &&& t2) 0)
    rw [ih]
    cases Nat.beq (priv t a &&& t2) 0 <;> rfl

def classCached (K : Nat) (as : List Nat) : Bool :=
  forceWord (tw' as 0 0) fun t =>
    forceColumns (mapP' t as) fun ps =>
      forceWord (tw' ps 0 0) fun t2 =>
        forceColumns (cachedV t2 as ps) fun items =>
          forceWord (cachedF t2 as ps) fun cover =>
            goFast K cover (cond (Nat.blt 1 K) (sortD' items items) items) 0 0 0

theorem classCached_eq (K : Nat) (as : List Nat) : classCached K as = classQFast K as := by
  simp only [classCached,classQFast,forceWordEq,forceColumnsEq,cachedV_eq,cachedF_eq]

def readRect (ws cs : List Nat) (w : Nat) : Nat :=
  (List.rec (motive := fun _ => List Nat → Nat) (fun _ => rectW' w)
    (fun x _ rest cols => List.rec (rectW' w) (fun c tail _ =>
      if Nat.beq w x then c else rest tail) cols) ws) cs

theorem readRect_eq (ws : List Nat) (w : Nat) : readRect ws (mapW' ws) w = rectW' w := by
  induction ws with
  | nil => rfl
  | cons a xs ih =>
    change (if Nat.beq w a then rectW' a else readRect xs (mapW' xs) w) = _
    split
    · next eq => rw [Nat.beq_eq.mp eq]
    · exact ih

def cachedMap (ws cs : List Nat) (z out : Nat) (child : List Nat) : List Nat :=
  List.rec [] (fun w _ tail => (if Nat.beq w z then out else readRect ws cs w) :: tail) child

theorem cachedMap_eq (ws : List Nat) (z : Nat) (child : List Nat) :
    cachedMap ws (mapW' ws) z (rectW' z) child = mapW' child := by
  induction child with
  | nil => rfl
  | cons w tail ih =>
    change (if Nat.beq w z then rectW' z else readRect ws (mapW' ws) w) :: cachedMap ws (mapW' ws) z (rectW' z) tail = rectW' w :: mapW' tail
    split
    · next eq => rw [Nat.beq_eq.mp eq,ih]
    · rw [readRect_eq,ih]

noncomputable def cachedColorSpec (parents cs : List Nat) (z out fuel : Nat) (ws : List Nat) : Bool :=
  if useRank ws fuel then Rank.rankTerm.1 ws (fuel+1-ws.length) else
  forceColumns (cachedMap parents cs z out ws) fun rs =>
    if ws.length == fuel + 1 then forceWord (tw' rs 0 0) fun twice => hullsOK' twice rs 0
    else classCached (fuel + 1 - ws.length) rs

theorem cachedColorSpec_eq (parents : List Nat) (z fuel : Nat) (ws : List Nat) :
    cachedColorSpec parents (mapW' parents) z (rectW' z) fuel ws = kwColor fuel ws := by
  simp only [cachedColorSpec,cachedMap_eq,forceColumnsEq,kwColor]
  split
  · rfl
  · split
    · rw [fastRectEq,← fastRectColumnEq,fastRectColumn,forceColumnsEq]
    · rw [packedClassEq,← forceClassEq,forceClass,forceColumnsEq,classCached_eq]

noncomputable def cachedColorTerm : {f : List Nat → List Nat → Nat → Nat → Nat → List Nat → Bool // f = cachedColorSpec} := by
  refine ⟨?algo,?pr⟩
  case pr =>
    delta cachedColorSpec cachedMap readRect classCached cachedV cachedF forceColumns forceWord
      goFast tryFast chkA' fld put subM hull hullC rowsOf colsOf orS orSL rowM full
      band bor bnot priv tw' mapP' rectW' rect' tb' orA' sortD' insD' degI' hullsOK'
    beta_reduce
    exact rfl

end PackedRect
noncomputable def afterCached (parents columns : List Nat) (z out : Nat) (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 48 → Fin 48)))
    (next memo : (Nat × Nat × (Nat → List Nat))) (fuel : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  ws.length > fuel + 1 ||
    (!ws.contains 16777215 && (fuel == 0 || kwReferenceCheck maps next memo ws (some hint) || !(PackedRect.cachedColorTerm.1 parents columns z out fuel ws)))

theorem afterCached_eq (parents : List Nat) (z : Nat) (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 48 → Fin 48)))
    (next memo : Nat × Nat × (Nat → List Nat)) (fuel : Nat) (ws : List Nat) (hint : Nat) :
    afterCached parents (PackedRect.mapW' parents) z (PackedRect.rectW' z) maps next memo fuel ws hint =
      kwAfterCover maps next memo fuel ws hint := by
  simp only [afterCached,kwAfterCover,PackedRect.cachedColorTerm.2,PackedRect.cachedColorSpec_eq]

noncomputable def kwCheckState (dom : Bool) (stock : List Nat) (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 48 → Fin 48)))
    (next memo : (Nat × Nat × (Nat → List Nat))) (fuel : Nat) (ws : List Nat) (hints : Nat → Nat) : Bool :=
  let n := ws.length
  kwStateValid ws && (n ≤ 64) && !ws.contains 16777215 &&
    kwForceWords (PackedRect.mapW' ws) (fun columns =>
      kwScanPairs (fun a x b y =>
          kwForceWord (kwCachedRest ws columns x y) (fun rest =>
            treeBlock 0 2 (fun op =>
              let z := if op == 0 then x &&& y else x ||| y
              (z == 0 || z == 281474976710655 || stock.contains z || ws.contains z) ||
                kwForceWord (PackedRect.rectW' z) (fun out =>
                  treeBlock 0 4 (fun keep =>
                    (kwRetainedCount n keep > (fuel-1)+1) ||
                    !PackedRect.covR (kwCachedAdd rest (columns.getD a 0) (columns.getD b 0) out keep) ||
                    kwForceWords (kwMove fuel ws x y z keep).2.1
                      (fun child => kwAfterCover maps next memo (fuel-1) child (hints (gateToken a b op keep)))))))) ws 0)

noncomputable def kwCheckStateCached (dom : Bool) (stock : List Nat) (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 48 → Fin 48)))
    (next memo : (Nat × Nat × (Nat → List Nat))) (fuel : Nat) (ws : List Nat) (hints : Nat → Nat) : Bool :=
  let n := ws.length
  kwStateValid ws && (n ≤ 64) && !ws.contains 16777215 &&
    kwForceWords (PackedRect.mapW' ws) (fun columns =>
      kwScanPairs (fun a x b y =>
          kwForceWord (kwCachedRest ws columns x y) (fun rest =>
            treeBlock 0 2 (fun op =>
              let z := if op == 0 then x &&& y else x ||| y
              (z == 0 || z == 281474976710655 || stock.contains z || ws.contains z) ||
                kwForceWord (PackedRect.rectW' z) (fun out =>
                  treeBlock 0 4 (fun keep =>
                    (kwRetainedCount n keep > (fuel-1)+1) ||
                    !PackedRect.covR (kwCachedAdd rest (columns.getD a 0) (columns.getD b 0) out keep) ||
                    kwForceWords (kwMove fuel ws x y z keep).2.1
                      (fun child => afterCached ws columns z out maps next memo (fuel-1) child (hints (gateToken a b op keep)))))))) ws 0)

theorem kwCachedEq : kwCheckStateCached = kwCheckState := by
  funext dom stock maps next memo fuel ws hints
  simp only [kwCheckStateCached,kwCheckState,kwForceWordsEq,kwForceWordEq,afterCached_eq]

noncomputable def kwFastStateTerm :
    {f : Bool → List Nat → List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 48 → Fin 48)) → (Nat × Nat × (Nat → List Nat)) → (Nat × Nat × (Nat → List Nat)) →
      Nat → List Nat → (Nat → Nat) → Bool // f = kwCheckStateCached} := by
  refine ⟨?algorithm, ?proof⟩
  case proof =>
    delta kwCheckStateCached treeBlock kwScanPairs kwScanWords kwCachedRest kwCachedAdd PackedRect.mapW' PackedRect.rectW' PackedRect.rect' PackedRect.tb' afterCached kwReferenceCheck kwHintLookup
      kwMove keepWord insertWord kwWordsEq imageWords mixMove mixStep kwForceWords kwForceWord kwColor kwLookup kwTableSize packKW unpackKW
    beta_reduce
    exact rfl

noncomputable def kwFastState := kwFastStateTerm.1

theorem kwFastStateEq : kwFastState = kwCheckState := kwFastStateTerm.2.trans kwCachedEq

noncomputable def kwCheckNodeIn (dom : Bool) (stock : List Nat) (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 48 → Fin 48)))
    (here next memo : (Nat × Nat × (Nat → List Nat))) (hints : Nat → Nat → Nat) (fuel i : Nat) : Bool :=
  match kwLookup here i with
  | none => false
  | some ws => kwForceWords ws (fun known => kwFastState dom stock maps next memo fuel known (hints i))

noncomputable def kwCheckNode (dom : Bool) (stock : List Nat) (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 48 → Fin 48)))
    (levels memo : (Nat → (Nat × Nat × (Nat → List Nat)))) (hints : (Nat → Nat → Nat → Nat)) (fuel i : Nat) : Bool :=
  kwCheckNodeIn dom stock maps (levels fuel) (levels (fuel-1)) (memo (fuel-1)) (hints fuel) fuel i

noncomputable def kwCheckRoots (stock : List Nat) (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 48 → Fin 48)))
    (entries memo : (Nat × Nat × (Nat → List Nat))) (fuel : Nat) : Bool :=
  treeBlock 0 (2 ^ stock.length) fun token =>
    kwClosed maps entries memo (rootState stock fuel token)

theorem kwLocal {stock ws : List Nat} {k fuel : Nat}
    (nd : ws.Nodup) (cap : k ≤ fuel)
    (plan : MonoPlan false 281474976710655 16777215 stock k ws.toFinset) :
    ¬ ws.length > fuel + 1 ∧ PackedRect.covR (PackedRect.orFast ws) = true ∧ kwColor fuel ws = true := by
  obtain ⟨cover, coloring⟩ := packedValidClass nd cap plan
  have card := (liveWordSize (monoPlanLive plan)).2
  rw [List.toFinset_card_of_nodup nd] at card
  refine ⟨by omega, by simpa only [PackedRect.orFastEq] using cover, ?_⟩
  unfold kwColor
  split
  · next h =>
      have size := (of_decide_eq_true h).1
      obtain ⟨c,lab⟩ := PackedRect.reach_validLab nd (PackedRect.reachPad cap (monoPlanPacked plan))
      exact Rank.rankTermValid size nd lab
  · simpa only [PackedRect.fastRectEq, PackedRect.packedClassEq] using coloring

noncomputable def kwCheckMemoIn (table : (Nat × Nat × (Nat → List Nat))) (fuel i : Nat) : Bool :=
  match kwLookup table i with
  | none => false
  | some ws => kwForceWords ws (fun known => kwStateValid known && kwPruned fuel known)

noncomputable def kwCheckMemo (memo : (Nat → (Nat × Nat × (Nat → List Nat)))) (fuel i : Nat) : Bool :=
  kwCheckMemoIn (memo fuel) fuel i

theorem kwMemoSound {stock : List Nat} {memo : (Nat → (Nat × Nat × (Nat → List Nat)))} {fuel : Nat}
    (certified : treeBlock 0 (kwTableSize (memo fuel)) (kwCheckMemo memo fuel) = true) :
    ∀ (i : Nat) (ws : List Nat), kwLookup (memo fuel) i = some ws → ∀ k ≤ fuel,
      ¬ MonoPlan false 281474976710655 16777215 stock k ws.toFinset := by
  intro i ws hm k cap plan
  have inside := kwLookupInside hm
  have checked := treeBlock_at certified (Nat.zero_le i) (by simpa using inside)
  simp only [kwCheckMemo, kwCheckMemoIn, hm, kwForceWordsEq, Bool.and_eq_true] at checked
  have ⟨card, cover, color⟩ := kwLocal (kwStateValidSpec checked.1).1 cap plan
  simp [kwPruned, card, cover, color] at checked

theorem kwClosedSound {stock : List Nat} {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 48 → Fin 48))}
    (autos : ∀ f ∈ maps, KWAuto 16777215 stock f)
    (stockMasked : ∀ w ∈ stock, Masked 281474976710655 w)
    {entries memo : (Nat × Nat × (Nat → List Nat))} {state : (Nat × List Nat × List (Nat × Nat × Nat))} {hint : Option Nat}
    (refutes : ∀ (i : Nat) (ws : List Nat), kwLookup entries i = some ws → ∀ k ≤ state.1,
      ¬ MonoPlan false 281474976710655 16777215 stock k ws.toFinset)
    (refuteMemo : ∀ (i : Nat) (ws : List Nat), kwLookup memo i = some ws → ∀ k ≤ state.1,
      ¬ MonoPlan false 281474976710655 16777215 stock k ws.toFinset)
    (closed : kwClosed maps entries memo state hint = true)
    (viable : MonoViable false 281474976710655 16777215 stock state) : False := by
  obtain ⟨fuel,ws,history⟩ := state
  obtain ⟨nd, masked, k, cap, plan⟩ := viable
  change k ≤ fuel at cap
  obtain ⟨card, cover, color⟩ := kwLocal nd cap plan
  simp only [kwClosed, card, decide_false, cover, color, Bool.not_true, Bool.false_or,
    Bool.or_false, Bool.and_eq_true] at closed
  rcases Bool.or_eq_true_iff.mp closed.2 with hz | refs
  · have h0 : k = 0 := by rw [beq_iff_eq] at hz; omega
    subst k
    have mem : 16777215 ∈ ws.toFinset := by rw [plan.1]; simp
    have absent : 16777215 ∉ ws := by simpa using closed.1
    exact absent (List.mem_toFinset.mp mem)
  · obtain ⟨key,i,lookup,equiv⟩ := kwReferenceSpec refs
    have possible : MonoPlan false 281474976710655 16777215 stock k key.toFinset := by
      rcases equiv with rfl | ⟨f,hf,rfl⟩
      · exact plan
      · rw [imageWordsSet f ws (fun w hw => (autos f hf).2 w (masked w hw))]
        exact monoImage (autos f hf).1 stockMasked (fun w hw => masked w (List.mem_toFinset.mp hw)) plan
    rcases lookup with hi | hi
    · exact refutes i key hi k cap possible
    · exact refuteMemo i key hi k cap possible

theorem kwUnionBit (ws : List Nat) (i : Nat) :
    (PackedRect.orFast ws).testBit i = true ↔ ∃ w ∈ ws, (PackedRect.rectW' w).testBit i = true := by
  induction ws with
  | nil => simp [PackedRect.orFast]
  | cons w ws ih =>
    change (PackedRect.rectW' w ||| PackedRect.orFast ws).testBit i = true ↔ _
    simp only [Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨v,hv,ht⟩)
      · exact ⟨w, Or.inl rfl, h⟩
      · exact ⟨v, Or.inr hv, ht⟩
    · rintro ⟨v,rfl | hv, ht⟩
      · exact Or.inl ht
      · exact Or.inr ⟨v,hv,ht⟩

theorem kwRestBit (ws : List Nat) (x y : Nat) (i : Nat) :
    (kwCoverRest ws x y).testBit i = true ↔
      ∃ w ∈ ws, w ≠ x ∧ w ≠ y ∧ (PackedRect.rectW' w).testBit i = true := by
  induction ws with
  | nil => simp [kwCoverRest]
  | cons w ws ih =>
    change (if w == x || w == y then kwCoverRest ws x y
        else PackedRect.rectW' w ||| kwCoverRest ws x y).testBit i = true ↔ _
    by_cases hx : w = x <;> by_cases hy : w = y <;>
      simp only [hx, hy, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true, or_true, true_or,
        or_false, false_or, ↓reduceIte, Nat.testBit_or, ih, List.mem_cons]
    all_goals grind

theorem kwCoverChild {ws : List Nat} {x y w : Nat} {keep fuel : Nat}
    (nd : ws.Nodup) (xy : x ≠ y) (hx : x ∈ ws) (hy : y ∈ ws) :
    kwCoverAdd (kwCoverRest ws x y) x y w keep =
      PackedRect.orFast (kwMove fuel ws x y w keep).2.1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  unfold kwMove
  simp only [kwCoverAdd, kwUnionBit, insertWordMem, Bool.or_eq_true, Nat.testBit_or, kwRestBit]
  cases left : keep.testBit 0 <;> cases right : keep.testBit 1 <;>
    simp only [left, right, keepWord, Bool.false_eq_true, ite_true, ite_false, Nat.zero_testBit,
      or_false, false_or, nd.mem_erase_iff, (nd.erase x).mem_erase_iff] <;> grind

theorem insertWordLength (w : Nat) (ws : List Nat) :
    (insertWord w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change (if w ≤ x then w :: x :: xs else x :: insertWord w xs).length = _
    split <;> simp [ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem kwChildLength {ws : List Nat} {x y w : Nat} {keep fuel : Nat}
    (xy : x ≠ y) (hx : x ∈ ws) (hy : y ∈ ws) :
    kwRetainedCount ws.length keep = (kwMove fuel ws x y w keep).2.1.length := by
  have hy' : y ∈ ws.erase x := (List.mem_erase_of_ne xy.symm).mpr hy
  have lb : 0 < (ws.erase x).length := List.length_pos_of_mem hy'
  rw [List.length_erase_of_mem hx] at lb
  change (ws.length + 1 - (if keep.testBit 0 then 0 else 1)) -
    (if keep.testBit 1 then 0 else 1) =
      (insertWord w (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws))).length
  simp only [insertWordLength]
  cases left : keep.testBit 0 <;> cases right : keep.testBit 1 <;>
    simp only [left, right, Bool.false_eq_true, ite_true, ite_false, keepWord,
      List.length_erase_of_mem hx, List.length_erase_of_mem hy, List.length_erase_of_mem hy',
      Nat.sub_zero] <;> omega

theorem kwChildFrontier {stock : List Nat} {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 48 → Fin 48))}
    {next memo : (Nat × Nat × (Nat → List Nat))} {hints : Nat → Nat} {fuel a b op keep : Nat} {ws : List Nat} {child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (checked : kwCheckState false stock maps next memo fuel ws hints = true)
    (ab : a < b) (hb : b < ws.length) (hop : op < 2) (hk : keep < 4)
    (out : Nat) (outEq : out = if op == 0 then ws.getD a 0 &&& ws.getD b 0 else ws.getD a 0 ||| ws.getD b 0)
    (proper : properWord 281474976710655 out) (fresh : out ∉ ws) (new : out ∉ stock)
    (childFuel : child.1 = fuel - 1)
    (childWords : child.2.1 = (kwMove fuel ws (ws.getD a 0) (ws.getD b 0) out keep).2.1) :
    kwClosed maps next memo child (some (hints (gateToken a b op keep))) = true := by
  simp only [kwCheckState, kwForceWordsEq, Bool.and_eq_true, decide_eq_true_eq] at checked
  have nd := (kwStateValidSpec checked.1.1.1).1
  have pair := kwScanPairAt checked.2 ab hb
  have hv := pair
  simp only [Nat.zero_add] at hv
  rw [kwForceWordEq] at hv
  have opv := treeBlock_at hv (i := op) (Nat.zero_le _) (by omega)
  let x := ws.getD a 0
  let y := ws.getD b 0
  have hx : x ∈ ws := by
    simpa [x, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show a < ws.length by omega)]
      using List.getElem_mem (l := ws) (show a < ws.length by omega)
  have hy : y ∈ ws := by
    simpa [y, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb] using List.getElem_mem (l := ws) hb
  have xy : x ≠ y := by
    intro e
    simp [x,y,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hb,List.getElem?_eq_getElem (show a < ws.length by omega)] at e
    exact (Nat.ne_of_lt ab) (nd.getElem_inj_iff.mp e)
  rw [← outEq, kwForceWordEq] at opv
  have ok := treeBlock_at (by
    simpa [proper.1, proper.2, fresh, new] using opv) (i := keep) (Nat.zero_le _) (by simpa using hk)
  have addEq (rest w keep : Nat) := kwCachedAddEq (Nat.lt_trans ab hb) hb rest w keep
  simp only [List.getD_eq_getElem?_getD] at addEq
  rw [kwCachedRestEq, addEq] at ok
  change (decide (kwRetainedCount ws.length keep > (fuel-1)+1) ||
    !PackedRect.covR (kwCoverAdd (kwCoverRest ws x y) x y out keep) ||
    kwAfterCover maps next memo (fuel-1) (kwMove fuel ws x y out keep).2.1
      (hints (gateToken a b op keep))) = true at ok
  rw [kwChildLength (w := out) (fuel := fuel) xy hx hy,
    kwCoverChild (fuel := fuel) nd xy hx hy, ← childWords] at ok
  rcases Bool.or_eq_true_iff.mp ok with quick | rest
  · rcases Bool.or_eq_true_iff.mp quick with card | cut
    · rcases child with ⟨f,words,history⟩
      have cap : f = fuel - 1 := childFuel
      subst f
      unfold kwClosed
      exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl card)))
    · rcases child with ⟨f,words,history⟩
      simp [kwClosed, cut]
  · rcases child with ⟨f,words,history⟩
    change f = fuel - 1 at childFuel
    change words = _ at childWords
    change kwAfterCover maps next memo (fuel-1) words (hints (gateToken a b op keep)) = true at rest
    unfold kwAfterCover at rest
    rcases Bool.or_eq_true_iff.mp rest with tooMany | closed
    · simp [kwClosed, childFuel, tooMany]
    · unfold kwClosed
      rw [childFuel]
      exact Bool.or_eq_true_iff.mpr (Or.inr closed)

theorem kwLevelSound {stock : List Nat} {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 48 → Fin 48))}
    {levels memo : (Nat → (Nat × Nat × (Nat → List Nat)))} {hints : (Nat → Nat → Nat → Nat)} {budget : Nat}
    (autos : ∀ f ∈ maps, KWAuto 16777215 stock f)
    (stockMasked : ∀ w ∈ stock, Masked 281474976710655 w)
    (certified : ∀ fuel ≤ budget, treeBlock 0 (kwTableSize (levels fuel))
      (kwCheckNode false stock maps levels memo hints fuel) = true)
    (certMemo : ∀ fuel ≤ budget, treeBlock 0 (kwTableSize (memo fuel)) (kwCheckMemo memo fuel) = true) :
    ∀ fuel ≤ budget, ∀ (i : Nat) (ws : List Nat), kwLookup (levels fuel) i = some ws →
      ∀ k ≤ fuel, ¬ MonoPlan false 281474976710655 16777215 stock k ws.toFinset := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | ind fuel ih =>
    intro bf i ws fromLevel k cap plan
    have inside := kwLookupInside fromLevel
    have checked := treeBlock_at (certified fuel bf) (Nat.zero_le i) (by simpa using inside)
    have ok : kwCheckState false stock maps (levels (fuel-1)) (memo (fuel-1)) fuel ws (hints fuel i) = true := by
      simpa only [kwCheckNode, kwCheckNodeIn, kwFastStateEq, kwForceWordsEq, fromLevel] using checked
    have components := ok
    simp only [kwCheckState, Bool.and_eq_true, decide_eq_true_eq] at components
    obtain ⟨nd, masked⟩ := kwStateValidSpec components.1.1.1
    have width := components.1.1.2
    have absent : 16777215 ∉ ws := by simpa using components.1.2
    have v : MonoViable false 281474976710655 16777215 stock (fuel, ws, []) := ⟨nd,masked,k,cap,plan⟩
    have fuelPos : 0 < fuel := by
      by_contra! empty
      have kz : k = 0 := by omega
      subst k
      exact absent (List.mem_toFinset.mp (by rw [plan.1]; simp))
    rcases monoProgress width v with hit | ⟨a,b,op,keep,child,ab,hb,hop,hk,eval,allow,hproper,hfresh,hnew,childWords,childFuel,childOK⟩
    · exact absent hit
    have childClosed := kwChildFrontier ok ab hb hop hk _ rfl hproper hfresh hnew childFuel childWords
    apply kwClosedSound autos stockMasked _ _ childClosed childOK
    · intro j ys found k' bound
      change child.1 = fuel - 1 at childFuel
      rw [childFuel] at bound
      exact ih (fuel-1) (by omega) (by omega) j ys found k' bound
    · intro j ys found k' bound
      change child.1 = fuel - 1 at childFuel
      rw [childFuel] at bound
      exact kwMemoSound (certMemo (fuel-1) (by omega)) j ys found k' bound

theorem lowerKW {roots stock : List Nat} {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 48 → Fin 48))} {levels memo : (Nat → (Nat × Nat × (Nat → List Nat)))} {hints : (Nat → Nat → Nat → Nat)}
    {budget : Nat}
    (autos : ∀ f ∈ maps, KWAuto 16777215 stock f)
    (stockMasked : ∀ w ∈ stock, Masked 281474976710655 w)
    (rootMasked : ∀ w ∈ roots, Masked 281474976710655 w)
    (stockNd : stock.Nodup) (stockSub : ∀ w ∈ stock, w ∈ roots)
    (cover : ∀ w ∈ roots, properWord 281474976710655 w → w ∈ stock)
    (rootCheck : kwCheckRoots stock maps (levels budget) (memo budget) budget = true)
    (certified : ∀ fuel ≤ budget, treeBlock 0 (kwTableSize (levels fuel))
      (kwCheckNode false stock maps levels memo hints fuel) = true)
    (certMemo : ∀ fuel ≤ budget, treeBlock 0 (kwTableSize (memo fuel)) (kwCheckMemo memo fuel) = true) :
    MonoLower 281474976710655 roots 16777215 (budget + 1) := by
  intro values build hit
  by_contra! short
  obtain ⟨k,S,hk,plan,sub⟩ := extractMonoPlan stockSub rootMasked (monoAdmissible build) hit
    (by unfold properWord; decide : properWord 281474976710655 16777215)
  have stockCovers : S ⊆ stock.toFinset := by
    intro w hw
    exact List.mem_toFinset.mpr (cover w (sub w hw) (liveWordProper (monoPlanLive plan) w hw))
  obtain ⟨token, ht, eq⟩ := rootToken stock S
  rw [Finset.inter_eq_right.mpr stockCovers] at eq
  have ok := treeBlock_at rootCheck (Nat.zero_le token) (by simpa using ht)
  apply kwClosedSound (state := rootState stock budget token) (memo := memo budget) autos stockMasked
    (kwLevelSound autos stockMasked certified certMemo budget (Nat.le_refl _))
    (kwMemoSound (certMemo budget (Nat.le_refl _))) ok
  have sublist := rootWordSublist stock token
  refine ⟨sublist.nodup stockNd, fun w hw => stockMasked w (sublist.subset hw), k, ?_, ?_⟩
  · change k ≤ budget
    omega
  · change MonoPlan false 281474976710655 16777215 stock k (rootWords stock token).toFinset
    rwa [eq]

theorem monoBuildsWeaken {mask : Nat} {small big values : List Nat}
    (supply : ∀ w ∈ small, AvailableWord mask big w) (build : MonoBuilds mask small values) :
    MonoBuilds mask big values := by
  induction values generalizing small big with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨a,b,ha,hb,g⟩ := build.1
    refine ⟨⟨a,b,availableWeaken supply ha,availableWeaken supply hb,g⟩, ih ?_ build.2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

def repGateVal {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | _ => 0

def repStep {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [repGateVal bank g]

theorem repGetDBit {rows : Nat} (bank : List (BitVec rows)) (i k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp

theorem repAndBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]

theorem repOrBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]

theorem repGateBit {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (repGateVal bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl
  · simp only [repGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, repAndBit, List.map_map]
    congr 1; apply List.map_congr_left; intro k _; exact repGetDBit bank i.val k
  · simp only [repGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, repOrBit, List.map_map]
    congr 1; apply List.map_congr_left; intro k _; exact repGetDBit bank i.val k

theorem repFoldBits {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hmon : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl repStep bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (repStep bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [repStep, List.map_append, List.map_cons, List.map_nil,
        repGateBit bank i g (hmon g List.mem_cons_self).1]
    rw [ih (repStep bank g) (fun g' hg' => hmon g' (List.mem_cons_of_mem _ hg')), hstep]

theorem repMonoOfAv {mask : Nat} {bank : List Nat} {w : Nat}
    (av : AvailableWord mask bank w) : MonoGate mask bank w :=
  ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩

theorem repGateMono {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (hlen : g.inputs.length ≤ 2) :
    MonoGate (fullMask rows) (bank.map BitVec.toNat) (repGateVal bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have zeroAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl
  · cases ins with
    | nil => exact repMonoOfAv (by simpa [repGateVal, fullMask] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact repMonoOfAv (by simpa [repGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inl (by simp [repGateVal, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact repMonoOfAv (by simpa [repGateVal] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact repMonoOfAv (by simpa [repGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inr (by simp [repGateVal, BitVec.toNat_or])⟩
        | cons c t => simp at hlen

theorem repMonoBuilds {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hmon : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ vs, vs.length = gs.length ∧ MonoBuilds (fullMask rows) (bank.map BitVec.toNat) vs ∧
      ∀ v ∈ gs.foldl repStep bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  induction gs generalizing bank with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := repGateVal bank g
    have hg := hmon g List.mem_cons_self
    obtain ⟨xs, len, build, sub⟩ := ih (repStep bank g) (fun g' hg' => hmon g' (List.mem_cons_of_mem _ hg'))
    have eq : (repStep bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [repStep, v]
    rw [eq] at build
    refine ⟨v.toNat :: xs, by simp [len], ⟨repGateMono bank g hg.1 hg.2, monoBuildsWeaken ?_ build⟩, ?_⟩
    · intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    · intro u hu; have m := sub u hu; rw [eq] at m
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m

theorem repLowerOnRows {n m q : Nat} (rows : Fin q → Fin n × Fin m)
    (raw : List (BitVec q)) (goal : BitVec q) (minimum : Nat)
    (A : Fin n → Fin m → Bool)
    (inputs : ∀ i : Fin q, raw.map (fun w => w.getLsbD i.val) =
      PEqualNP.Represents.oneEach (rows i).1 (rows i).2)
    (output : ∀ i : Fin q, goal.getLsbD i.val = A (rows i).1 (rows i).2)
    (lower : MonoLower (fullMask q) (raw.map BitVec.toNat) goal.toNat minimum)
    (k : Nat) (h : PEqualNP.Represents.RepSizeAtMost A k) : minimum ≤ k := by
  obtain ⟨C, monotone, size, represents⟩ := h
  obtain ⟨values, length, builds, subset⟩ := repMonoBuilds raw C.gates monotone
  let bank := C.gates.foldl repStep raw
  have equal : bank.getD C.output 0 = goal := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let i : Fin q := ⟨j, hj⟩
    have hbits := repFoldBits raw i C.gates monotone
    have eval : (C.wires (PEqualNP.Represents.oneEach (rows i).1 (rows i).2)).getD C.output false =
        A (rows i).1 (rows i).2 := represents _ _
    change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun l => w.getD l false)])
      (PEqualNP.Represents.oneEach (rows i).1 (rows i).2)).getD C.output false = _ at eval
    rw [← inputs i, ← hbits] at eval
    change (bank.getD C.output 0).getLsbD i.val = goal.getLsbD i.val
    rw [output i, ← eval, ← repGetDBit]
  have available : AvailableWord (fullMask q) (values ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← equal, List.getD_eq_getElem?_getD]
    cases member : bank[C.output]? with
    | none => exact Or.inl rfl
    | some w => exact Or.inr (Or.inr (subset w (List.mem_of_getElem? member)))
  have bound := lower values builds available
  have gateCount : C.gates.length ≤ k := size
  omega

open Projected

theorem planRun {m g k : Nat} {s : List Nat} {S : Finset Nat} {en : Bool}
    (h : MonoPlan en m g s k S) : Run g k S.toList := by
  classical
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := h
    simpa using (Run.stop : Run g 0 [g])
  | succ k ih =>
    obtain ⟨U,a,b,t,rfl,_,_,ab,fresh,_,_,tail⟩ := h
    let R := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let z := binWord t a b
    have ma : a ∉ R := by simp [R]
    have mb : b ∉ R := by simp [R]
    have nd : R.Nodup := Finset.nodup_toList _
    have p : (a :: b :: R).Perm (insert a (insert b U)).toList := by
      apply (List.perm_ext_iff_of_nodup (by simp [ab,ma,mb,nd]) (Finset.nodup_toList _)).mpr
      intro v
      simp [R]
      grind
    change z ∉ insert a (insert b U) at fresh
    simp only [Finset.mem_insert, not_or] at fresh
    obtain ⟨za,zb,zu⟩ := fresh
    have mz : z ∉ R := by simp [R,zu]
    have p' : (insert z U).toList.Perm (z :: (keep ka a ++ keep kb b ++ R)) := by
      apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ?_).mpr
      · intro v
        by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;>
          simp [R,ka,kb,ha,hb,keep] <;> grind
      · cases ka <;> cases kb <;> simp [keep,ma,mb,mz,ab,za,zb,nd]
    exact Run.perm p (Run.step (Run.perm p' (ih tail)))

theorem wordsRun {m g k : Nat} {s words : List Nat} {en : Bool}
    (nd : words.Nodup) (h : MonoPlan en m g s k words.toFinset) : Run g k words := by
  apply Run.perm _ (planRun h)
  apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) nd).mpr
  simp

theorem buildsIff {m : Nat} {base vs : List Nat} : MonoBuilds m base vs ↔ Builds m base vs := by
  induction vs generalizing base with
  | nil => rfl
  | cons v vs ih => exact and_congr Iff.rfl ih

theorem floorIff {m g l : Nat} {base : List Nat} : MonoLower m base g l ↔ Floor m g l base := by
  unfold MonoLower Floor
  simp only [buildsIff,AvailableWord,Av,List.mem_append,List.mem_reverse]

theorem projectBase {d target low : Nat} {s roots : List Nat}
    (select : Fin 48 → Fin 48)
    (maskOK : relabel select d = 281474976710655)
    (goalOK : relabel select target = 16777215)
    (supply : ∀ w ∈ s.map (relabel select), AvailableWord 281474976710655 roots w)
    (base : MonoLower 281474976710655 roots 16777215 low) : Floor d target low s := by
  apply pullFloor (relabel select) (relabelZero select) maskOK
  · intro t a b
    cases t
    · exact relabelAnd select a b
    · exact relabelOr select a b
  · rw [goalOK]
    exact floorIff.mp (monoLowerWeaken base supply)

theorem extendFloor {m goal e low i j raw : Nat} {s : List Nat}
    (masked : ∀ w ∈ s, Masked m w) (proper : properWord m goal)
    (different : ¬ Preserves i j goal)
    (only : ∀ w ∈ s, w ≠ raw → Preserves i j w)
    (vanish : raw &&& e = 0) (pos : goal &&& e ≠ 0)
    (floor : Floor e (goal &&& e) low (s.map (· &&& e))) : Floor m goal (low+1) s := by
  apply floorIff.mp
  intro values build hit
  obtain ⟨k,S,len,plan,sub⟩ := extractMonoPlan (stock := s) (fun _ hw => hw) masked (monoAdmissible build) hit proper
  have run := planRun plan
  have input := forcedInput run different (fun w hw ne => only w (sub w (Finset.mem_toList.mp hw)) ne)
  have zero : 0 ∈ S.toList.map (· &&& e) := vanish ▸ List.mem_map_of_mem input
  have count : 0 < zeros (S.toList.map (· &&& e)) := List.count_pos_iff.mpr zero
  have cap := cutFloor run pos floor (fun w hw => Or.inr (Or.inr (List.mem_map_of_mem (sub w (Finset.mem_toList.mp hw)))))
  omega

open Projected

def cutWords (d : Nat) (ws : List Nat) := ws.map (· &&& d)

def Tight (ds : List (Nat × Nat)) (stock ws : List Nat) (fuel : Nat) : Prop :=
  ∀ q ∈ ds, ∃ pref, Builds q.1 (cutWords q.1 stock) pref ∧
    (∀ v ∈ cutWords q.1 ws, Av q.1 (pref.reverse ++ cutWords q.1 stock) v) ∧
    pref.length + fuel ≤ q.2 + zeros (cutWords q.1 ws)

def GoodCuts (ds : List (Nat × Nat)) (stock : List Nat) : Prop :=
  ∀ q ∈ ds, 16777215 &&& q.1 ≠ 0 ∧ Floor q.1 (16777215 &&& q.1) q.2 (cutWords q.1 stock)

def gateBits (d x y z : Nat) (ws stock : List Nat) : Nat :=
  if x &&& d == 0 then
    if y &&& d == 0 then 1 else if z &&& d == 0 then 0 else 5
  else if y &&& d == 0 then if z &&& d == 0 then 0 else 3
  else if z &&& d == 0 || z &&& d == d || (ws ++ stock).any (fun w => w &&& d == z &&& d) then 0 else 15

def allGateBits (ds : List (Nat × Nat)) (x y z : Nat) (ws stock : List Nat) : Nat :=
  List.rec 15 (fun q _ more => gateBits q.1 x y z ws stock &&& more) ds

theorem gateBitsRule {d x y z k : Nat} {ws stock : List Nat} (hk : k < 4)
    (good : allowed d (x &&& d) (y &&& d) (z &&& d) (cutWords d (ws ++ stock))
      (k.testBit 0) (k.testBit 1) = true) : (gateBits d x y z ws stock).testBit k = true := by
  have same : (cutWords d (ws ++ stock)).contains (z &&& d) =
      (ws ++ stock).any (fun w => w &&& d == z &&& d) := by
    apply Bool.eq_iff_iff.mpr
    simp [cutWords]
  unfold allowed skip at good
  rw [same] at good
  unfold gateBits
  split <;> split <;> simp_all only [beq_iff_eq, Bool.false_eq_true, ↓reduceIte]
  all_goals repeat' split
  all_goals interval_cases k <;> simp_all <;> first | decide | contradiction | grind

theorem allGateBitsRule {ds : List (Nat × Nat)} {x y z k : Nat} {ws stock : List Nat} (hk : k < 4)
    (good : ∀ q ∈ ds, allowed q.1 (x &&& q.1) (y &&& q.1) (z &&& q.1)
      (cutWords q.1 (ws ++ stock)) (k.testBit 0) (k.testBit 1) = true) :
    (allGateBits ds x y z ws stock).testBit k = true := by
  induction ds with
  | nil => change (15 : Nat).testBit k = true; interval_cases k <;> decide
  | cons q qs ih =>
    change (gateBits q.1 x y z ws stock &&& allGateBits qs x y z ws stock).testBit k = true
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨gateBitsRule hk (good q (by simp)), ih (fun r hr => good r (by simp [hr]))⟩

theorem insertPerm (z : Nat) (ws : List Nat) : (insertWord z ws).Perm (z :: ws) := by
  induction ws with
  | nil => rfl
  | cons a tail ih =>
    change (if z ≤ a then z :: a :: tail else a :: insertWord z tail).Perm _
    split
    · rfl
    · exact (ih.cons _).trans (List.Perm.swap ..)

theorem movePerms {ws : List Nat} {x y z f k : Nat} (xy : x ≠ y) (hx : x ∈ ws) (hy : y ∈ ws) :
    ∃ R, ws.Perm (x :: y :: R) ∧
      (kwMove f ws x y z k).2.1.Perm (z :: (keep (k.testBit 0) x ++ keep (k.testBit 1) y ++ R)) := by
  let R := (ws.erase x).erase y
  have p := (List.perm_cons_erase hx).trans ((List.perm_cons_erase ((List.mem_erase_of_ne xy.symm).mpr hy)).cons x)
  refine ⟨R,p,(insertPerm z _).trans (List.Perm.cons _ ?_)⟩
  change (keepWord (k.testBit 1) y (keepWord (k.testBit 0) x ws)).Perm _
  cases u : k.testBit 0 <;> cases v : k.testBit 1 <;> simp only [keepWord,keep,Bool.false_eq_true,
    ite_false,ite_true,List.nil_append,List.cons_append]
  · rfl
  · exact List.perm_cons_erase ((List.mem_erase_of_ne xy.symm).mpr hy)
  · simpa [List.erase_cons,xy,Ne.symm xy,R] using p.erase y
  · exact p

theorem cutOp (d : Nat) (t : Bool) (x y : Nat) :
    binWord t x y &&& d = op t (x &&& d) (y &&& d) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases t <;> simp only [binWord,op,Bool.false_eq_true,ite_true,ite_false,Nat.testBit_or,Nat.testBit_and]
    <;> cases x.testBit i <;> cases y.testBit i <;> cases d.testBit i <;> rfl

theorem tightStep {ds : List (Nat × Nat)} {stock ws child : List Nat} {f k x y : Nat} {t : Bool}
    (cuts : GoodCuts ds stock) (ctx : Tight ds stock ws (f+1))
    (xy : x ≠ y) (hx : x ∈ ws) (hy : y ∈ ws) (hk : k < 4)
    (wordEq : child = (kwMove (f+1) ws x y (binWord t x y) k).2.1)
    {len : Nat} (cap : len ≤ f) (run : Run 16777215 len child) :
    Tight ds stock child f ∧ (allGateBits ds x y (binWord t x y) ws stock).testBit k = true := by
  let z := binWord t x y
  let ka := k.testBit 0
  let kb := k.testBit 1
  obtain ⟨R,p,p'⟩ := movePerms (f := f+1) (k := k) (z := z) xy hx hy
  rw [← wordEq] at p'
  have per (q : Nat × Nat) (hq : q ∈ ds) :
      (∃ pre, Builds q.1 (cutWords q.1 stock) pre ∧
        (∀ v ∈ cutWords q.1 child, Av q.1 (pre.reverse ++ cutWords q.1 stock) v) ∧
        pre.length + f ≤ q.2 + zeros (cutWords q.1 child)) ∧
      allowed q.1 (x &&& q.1) (y &&& q.1) (z &&& q.1) (cutWords q.1 (ws ++ stock)) ka kb = true := by
    obtain ⟨d,l⟩ := q
    obtain ⟨pref,build,sup,pre⟩ := ctx (d,l) hq
    obtain ⟨pos,fl⟩ := cuts (d,l) hq
    let c := fun w : Nat => w &&& d
    let roots := cutWords d stock
    let bank := cutWords d (ws ++ stock)
    let old := pref.reverse ++ roots
    have known {v : Nat} (h : Av d bank v) : Av d old v := by
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · change v ∈ (ws ++ stock).map c at h
        rw [List.map_append] at h
        rcases List.mem_append.mp h with h | h
        · exact sup v h
        · exact Or.inr (Or.inr (List.mem_append_right _ h))
    have belongs {v : Nat} (h : v ∈ ws) : Av d bank (c v) :=
      Or.inr (Or.inr (List.mem_map_of_mem (List.mem_append_left _ h)))
    have ha := belongs hx
    have hb := belongs hy
    have hz : c z = op t (c x) (c y) := cutOp d t x y
    have kept (v : Nat) (save : Bool) : (keep save v).map c = keep save (c v) := by cases save <;> rfl
    have pp := p.map c
    have pp' := p'.map c
    simp only [List.map_cons,List.map_append,kept,hz] at pp pp'
    have count0 := pp.count_eq 0
    have count1 := pp'.count_eq 0
    let out := op t (c x) (c y)
    let e := if skip d bank out then 0 else 1
    have charge : e + zeros (cutWords d ws) ≤ 1 + zeros (cutWords d child) := by
      change e + (ws.map c).count 0 ≤ 1 + (child.map c).count 0
      rw [count0,count1]
      exact accounting (R := R.map c) t ka kb ha hb
    have before : pref.length + (f+1) ≤ l + zeros (cutWords d ws) := pre
    have ext : ∃ newp, Builds d roots newp ∧
        (∀ v ∈ cutWords d child, Av d (newp.reverse ++ roots) v) ∧ newp.length = pref.length + e := by
      have residual {v : Nat} (hv : v ∈ keep ka (c x) ++ keep kb (c y) ++ R.map c) : Av d old v := by
        rcases List.mem_append.mp hv with h | h
        · rcases List.mem_append.mp h with h | h
          · exact keepMem h ▸ known ha
          · exact keepMem h ▸ known hb
        · apply sup
          exact pp.mem_iff.mpr (by simp [h])
      cases sk : skip d bank out with
      | true =>
        refine ⟨pref,build,?_,by simp [e,sk]⟩
        intro v hv
        rcases List.mem_cons.mp (pp'.mem_iff.mp hv) with he | hm
        · exact he ▸ known (skipSpec.mp sk)
        · exact residual hm
      | false =>
        refine ⟨pref ++ [out], buildsAppend build ?_, ?_, by simp [e,sk]⟩
        · exact ⟨⟨c x,c y,known ha,known hb,by cases t <;> simp [out,op]⟩,trivial⟩
        · intro v hv
          have : Av d (out :: old) v := by
            rcases List.mem_cons.mp (pp'.mem_iff.mp hv) with he | hm
            · exact Or.inr (Or.inr (he ▸ List.mem_cons_self))
            · exact avCons (residual hm)
          simpa [List.reverse_append,old,List.append_assoc] using this
    obtain ⟨newp,bld,supply,nlen⟩ := ext
    have post := prefixInequality pos (runCut run d) fl bld supply
    change l + zeros (cutWords d child) ≤ newp.length + len at post
    have eq := forcedEquality before (show l + zeros (cutWords d child) ≤ pref.length + e + f by omega) charge
    refine ⟨⟨newp,bld,supply,by dsimp only; omega⟩,?_⟩
    change allowed d (c x) (c y) (c z) bank ka kb = true
    rw [hz]
    apply saturationRule (R := R.map c) t ka kb ha hb
    change e + _ = 1 + _
    change e + (ws.map c).count 0 = 1 + (child.map c).count 0 at eq
    rw [count0,count1] at eq
    exact eq
  exact ⟨fun q hq => (per q hq).1, allGateBitsRule hk (fun q hq => (per q hq).2)⟩

def chooseBits (ds : List (Nat × Nat)) (code x y z : Nat) (ws stock : List Nat) : Nat :=
  if code == 0 then 15
  else match ds[code-1]? with
    | some q => gateBits q.1 x y z ws stock
    | none => allGateBits ds x y z ws stock

theorem chooseBits_sound {ds : List (Nat × Nat)} {x y z k : Nat} {ws stock : List Nat} (hk : k < 4)
    (h : (allGateBits ds x y z ws stock).testBit k = true) (code : Nat) :
    (chooseBits ds code x y z ws stock).testBit k = true := by
  have each (q : Nat × Nat) (mem : q ∈ ds) : (gateBits q.1 x y z ws stock).testBit k = true := by
    induction ds with
    | nil => simp at mem
    | cons hd tl ih =>
      change (gateBits hd.1 x y z ws stock &&& allGateBits tl x y z ws stock).testBit k = true at h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rcases List.mem_cons.mp mem with rfl | m
      · exact h.1
      · exact ih h.2 m
  unfold chooseBits
  split
  · interval_cases k <;> decide
  · split
    next q eq => exact each q (List.mem_of_getElem? eq)
    next => exact h
noncomputable def projState (stock : List Nat) (ds : List (Nat × Nat))
    (next memo : (Nat × Nat × (Nat → List Nat))) (fuel : Nat) (ws : List Nat) (pick : Nat → Nat → Nat → Nat) (hints : Nat → Nat) : Bool :=
  let n := ws.length
  kwStateValid ws && (n ≤ 64) && !ws.contains 16777215 &&
    kwForceWords (PackedRect.mapW' ws) (fun columns =>
      kwScanPairs (fun a x b y =>
          kwForceWord (kwCachedRest ws columns x y) (fun rest =>
            treeBlock 0 2 (fun op =>
              let z := if op == 0 then x &&& y else x ||| y
              (z == 0 || z == 281474976710655 || stock.contains z || ws.contains z) ||
                kwForceWord (chooseBits ds (pick a b op) x y z ws stock) (fun bits =>
                  bits == 0 || kwForceWord (PackedRect.rectW' z) (fun out =>
                  treeBlock 0 4 (fun keep =>
                    !(bits.testBit keep) || (kwRetainedCount n keep > (fuel-1)+1) ||
                    !PackedRect.covR (kwCachedAdd rest (columns.getD a 0) (columns.getD b 0) out keep) ||
                    kwForceWords (kwMove fuel ws x y z keep).2.1
                      (fun child => kwAfterCover [] next memo (fuel-1) child (hints (gateToken a b op keep))))))))) ws 0)

noncomputable def projStateCached (stock : List Nat) (ds : List (Nat × Nat))
    (next memo : (Nat × Nat × (Nat → List Nat))) (fuel : Nat) (ws : List Nat) (pick : Nat → Nat → Nat → Nat) (hints : Nat → Nat) : Bool :=
  let n := ws.length
  kwStateValid ws && (n ≤ 64) && !ws.contains 16777215 &&
    kwForceWords (PackedRect.mapW' ws) (fun columns =>
      kwScanPairs (fun a x b y =>
          kwForceWord (kwCachedRest ws columns x y) (fun rest =>
            treeBlock 0 2 (fun op =>
              let z := if op == 0 then x &&& y else x ||| y
              (z == 0 || z == 281474976710655 || stock.contains z || ws.contains z) ||
                kwForceWord (chooseBits ds (pick a b op) x y z ws stock) (fun bits =>
                  bits == 0 || kwForceWord (PackedRect.rectW' z) (fun out =>
                  treeBlock 0 4 (fun keep =>
                    !(bits.testBit keep) || (kwRetainedCount n keep > (fuel-1)+1) ||
                    !PackedRect.covR (kwCachedAdd rest (columns.getD a 0) (columns.getD b 0) out keep) ||
                    kwForceWords (kwMove fuel ws x y z keep).2.1
                      (fun child => afterCached ws columns z out [] next memo (fuel-1) child (hints (gateToken a b op keep))))))))) ws 0)

theorem projCachedEq : projStateCached = projState := by
  funext stock ds next memo fuel ws pick hints
  simp only [projStateCached,projState,kwForceWordsEq,kwForceWordEq,afterCached_eq]

noncomputable def projFastStateTerm :
    {f : List Nat → List (Nat × Nat) → (Nat × Nat × (Nat → List Nat)) → (Nat × Nat × (Nat → List Nat)) →
      Nat → List Nat → (Nat → Nat → Nat → Nat) → (Nat → Nat) → Bool // f = projStateCached} := by
  refine ⟨?algorithm, ?proof⟩
  case proof =>
    delta projStateCached chooseBits allGateBits gateBits treeBlock kwScanPairs kwScanWords kwCachedRest kwCachedAdd PackedRect.mapW' PackedRect.rectW' PackedRect.rect' PackedRect.tb' afterCached kwReferenceCheck kwHintLookup
      kwMove keepWord insertWord kwWordsEq imageWords mixMove mixStep kwForceWords kwForceWord kwColor kwLookup kwTableSize packKW unpackKW
    beta_reduce
    exact rfl

noncomputable def projFastState := projFastStateTerm.1

theorem projFastStateEq : projFastState = projState := projFastStateTerm.2.trans projCachedEq

noncomputable def projNode (stock : List Nat) (ds : List (Nat × Nat))
    (here next memo : (Nat × Nat × (Nat → List Nat))) (picks : Nat → Nat → Nat → Nat → Nat) (hints : Nat → Nat → Nat) (fuel i : Nat) : Bool :=
  match kwLookup here i with
  | none => false
  | some ws => kwForceWords ws (fun known => projFastState stock ds next memo fuel known (picks i) (hints i))

noncomputable def projCheck (stock : List Nat) (ds : List (Nat × Nat))
    (levels memo : (Nat → (Nat × Nat × (Nat → List Nat)))) (picks : Nat → Nat → Nat → Nat → Nat → Nat) (hints : (Nat → Nat → Nat → Nat)) (fuel i : Nat) : Bool :=
  projNode stock ds (levels fuel) (levels (fuel-1)) (memo (fuel-1)) (picks fuel) (hints fuel) fuel i

theorem projFront {stock : List Nat} {ds : List (Nat × Nat)}
    {next memo : (Nat × Nat × (Nat → List Nat))} {pick : Nat → Nat → Nat → Nat} {hints : Nat → Nat} {fuel a b op keep : Nat} {ws : List Nat} {child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (checked : projState stock ds next memo fuel ws pick hints = true)
    (ab : a < b) (hb : b < ws.length) (hop : op < 2) (hk : keep < 4)
    (out : Nat) (outEq : out = if op == 0 then ws.getD a 0 &&& ws.getD b 0 else ws.getD a 0 ||| ws.getD b 0)
    (permit : (allGateBits ds (ws.getD a 0) (ws.getD b 0) out ws stock).testBit keep = true)
    (proper : properWord 281474976710655 out) (fresh : out ∉ ws) (new : out ∉ stock)
    (childFuel : child.1 = fuel - 1)
    (childWords : child.2.1 = (kwMove fuel ws (ws.getD a 0) (ws.getD b 0) out keep).2.1) :
    kwClosed [] next memo child (some (hints (gateToken a b op keep))) = true := by
  simp only [projState, kwForceWordsEq, Bool.and_eq_true, decide_eq_true_eq] at checked
  have nd := (kwStateValidSpec checked.1.1.1).1
  have pair := kwScanPairAt checked.2 ab hb
  have hv := pair
  simp only [Nat.zero_add] at hv
  rw [kwForceWordEq] at hv
  have opv := treeBlock_at hv (i := op) (Nat.zero_le _) (by omega)
  let x := ws.getD a 0
  let y := ws.getD b 0
  have hx : x ∈ ws := by
    simpa [x, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show a < ws.length by omega)]
      using List.getElem_mem (l := ws) (show a < ws.length by omega)
  have hy : y ∈ ws := by
    simpa [y, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb] using List.getElem_mem (l := ws) hb
  have xy : x ≠ y := by
    intro e
    simp [x,y,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hb,List.getElem?_eq_getElem (show a < ws.length by omega)] at e
    exact (Nat.ne_of_lt ab) (nd.getElem_inj_iff.mp e)
  rw [← outEq, kwForceWordEq] at opv
  replace permit := chooseBits_sound hk permit (pick a b op)
  have ne : chooseBits ds (pick a b op) (ws.getD a 0) (ws.getD b 0) out ws stock ≠ 0 := by
    intro eq
    rw [eq,Nat.zero_testBit] at permit
    contradiction
  simp only [ne,beq_eq_false_iff_ne.mpr ne,Bool.false_or,kwForceWordEq] at opv
  have ok := treeBlock_at (by
    simpa [proper.1, proper.2, fresh, new] using opv) (i := keep) (Nat.zero_le _) (by simpa using hk)
  simp only [List.getD_eq_getElem?_getD] at permit
  simp only [permit,Bool.not_true,Bool.false_or] at ok
  have addEq (rest w keep : Nat) := kwCachedAddEq (Nat.lt_trans ab hb) hb rest w keep
  simp only [List.getD_eq_getElem?_getD] at addEq
  rw [kwCachedRestEq, addEq] at ok
  change (decide (kwRetainedCount ws.length keep > (fuel-1)+1) ||
    !PackedRect.covR (kwCoverAdd (kwCoverRest ws x y) x y out keep) ||
    kwAfterCover [] next memo (fuel-1) (kwMove fuel ws x y out keep).2.1
      (hints (gateToken a b op keep))) = true at ok
  rw [kwChildLength (w := out) (fuel := fuel) xy hx hy,
    kwCoverChild (fuel := fuel) nd xy hx hy, ← childWords] at ok
  rcases Bool.or_eq_true_iff.mp ok with quick | rest
  · rcases Bool.or_eq_true_iff.mp quick with card | cut
    · rcases child with ⟨f,words,history⟩
      have cap : f = fuel - 1 := childFuel
      subst f
      unfold kwClosed
      exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl card)))
    · rcases child with ⟨f,words,history⟩
      simp [kwClosed, cut]
  · rcases child with ⟨f,words,history⟩
    change f = fuel - 1 at childFuel
    change words = _ at childWords
    change kwAfterCover [] next memo (fuel-1) words (hints (gateToken a b op keep)) = true at rest
    unfold kwAfterCover at rest
    rcases Bool.or_eq_true_iff.mp rest with tooMany | closed
    · simp [kwClosed, childFuel, tooMany]
    · unfold kwClosed
      rw [childFuel]
      exact Bool.or_eq_true_iff.mpr (Or.inr closed)

theorem projClosedSound {stock : List Nat} {ds : List (Nat × Nat)}
    (stockMasked : ∀ w ∈ stock, Masked 281474976710655 w)
    {entries memo : (Nat × Nat × (Nat → List Nat))} {state : (Nat × List Nat × List (Nat × Nat × Nat))} {hint : Option Nat}
    (refutes : ∀ (i : Nat) (ws : List Nat), kwLookup entries i = some ws → Tight ds stock ws state.1 → ∀ k ≤ state.1,
      ¬ MonoPlan false 281474976710655 16777215 stock k ws.toFinset)
    (refuteMemo : ∀ (i : Nat) (ws : List Nat), kwLookup memo i = some ws → ∀ k ≤ state.1,
      ¬ MonoPlan false 281474976710655 16777215 stock k ws.toFinset)
    (closed : kwClosed [] entries memo state hint = true)
    (ctx : Tight ds stock state.2.1 state.1)
    (viable : MonoViable false 281474976710655 16777215 stock state) : False := by
  obtain ⟨fuel,ws,history⟩ := state
  obtain ⟨nd, masked, k, cap, plan⟩ := viable
  change k ≤ fuel at cap
  obtain ⟨card, cover, color⟩ := kwLocal nd cap plan
  simp only [kwClosed, card, decide_false, cover, color, Bool.not_true, Bool.false_or,
    Bool.or_false, Bool.and_eq_true] at closed
  rcases Bool.or_eq_true_iff.mp closed.2 with hz | refs
  · have h0 : k = 0 := by rw [beq_iff_eq] at hz; omega
    subst k
    have mem : 16777215 ∈ ws.toFinset := by rw [plan.1]; simp
    have absent : 16777215 ∉ ws := by simpa using closed.1
    exact absent (List.mem_toFinset.mp mem)
  · obtain ⟨key,i,lookup,equiv⟩ := kwReferenceSpec refs
    have e : key = ws := by
      rcases equiv with e | ⟨f,hf,_⟩
      · exact e
      · simp at hf
    subst key
    rcases lookup with hi | hi
    · exact refutes i ws hi ctx k cap plan
    · exact refuteMemo i ws hi k cap plan


theorem projLevelSound {stock : List Nat} {ds : List (Nat × Nat)}
    {levels memo : (Nat → (Nat × Nat × (Nat → List Nat)))} {picks : Nat → Nat → Nat → Nat → Nat → Nat} {hints : (Nat → Nat → Nat → Nat)} {budget : Nat}
    (cuts : GoodCuts ds stock)
    (stockMasked : ∀ w ∈ stock, Masked 281474976710655 w)
    (certified : ∀ fuel ≤ budget, treeBlock 0 (kwTableSize (levels fuel))
      (projCheck stock ds levels memo picks hints fuel) = true)
    (certMemo : ∀ fuel ≤ budget, treeBlock 0 (kwTableSize (memo fuel)) (kwCheckMemo memo fuel) = true) :
    ∀ fuel ≤ budget, ∀ (i : Nat) (ws : List Nat), kwLookup (levels fuel) i = some ws → Tight ds stock ws fuel →
      ∀ k ≤ fuel, ¬ MonoPlan false 281474976710655 16777215 stock k ws.toFinset := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | ind fuel ih =>
    intro bf i ws fromLevel ctx k cap plan
    have inside := kwLookupInside fromLevel
    have checked := treeBlock_at (certified fuel bf) (Nat.zero_le i) (by simpa using inside)
    have ok : projState stock ds (levels (fuel-1)) (memo (fuel-1)) fuel ws (picks fuel i) (hints fuel i) = true := by
      simpa only [projCheck, projNode, projFastStateEq, kwForceWordsEq, fromLevel] using checked
    have components := ok
    simp only [projState, Bool.and_eq_true, decide_eq_true_eq] at components
    obtain ⟨nd, masked⟩ := kwStateValidSpec components.1.1.1
    have width := components.1.1.2
    have absent : 16777215 ∉ ws := by simpa using components.1.2
    have v : MonoViable false 281474976710655 16777215 stock (fuel, ws, []) := ⟨nd,masked,k,cap,plan⟩
    have fuelPos : 0 < fuel := by
      by_contra! empty
      have kz : k = 0 := by omega
      subst k
      exact absent (List.mem_toFinset.mp (by rw [plan.1]; simp))
    rcases monoProgress width v with hit | ⟨a,b,op,keep,child,ab,hb,hop,hk,eval,allow,hproper,hfresh,hnew,childWords,childFuel,childOK⟩
    · exact absent hit
    have hx : ws.getD a 0 ∈ ws := by
      simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (Nat.lt_trans ab hb)] using List.getElem_mem (l := ws) (Nat.lt_trans ab hb)
    have hy : ws.getD b 0 ∈ ws := by
      simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hb] using List.getElem_mem (l := ws) hb
    have xy : ws.getD a 0 ≠ ws.getD b 0 := by
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hb,List.getElem?_eq_getElem (Nat.lt_trans ab hb),nd.getElem_inj_iff, Nat.ne_of_lt ab]
    let t := !(op == 0)
    have hopEq : (if op == 0 then ws.getD a 0 &&& ws.getD b 0 else ws.getD a 0 ||| ws.getD b 0) =
        binWord t (ws.getD a 0) (ws.getD b 0) := by cases h : op == 0 <;> simp [h,t,binWord]
    have decomp : fuel-1+1 = fuel := by omega
    have cplan := childOK.2.2
    obtain ⟨len, bound, pp⟩ := cplan
    have step := tightStep (f := fuel-1) (t := t) cuts (decomp ▸ ctx) xy hx hy hk
      (by rw [decomp,← hopEq]; exact childWords) (le_trans bound (le_of_eq childFuel)) (wordsRun childOK.1 pp)
    rw [← hopEq] at step
    have childClosed := projFront ok ab hb hop hk _ rfl step.2 hproper hfresh hnew childFuel childWords
    apply projClosedSound stockMasked _ _ childClosed (childFuel ▸ step.1) childOK
    · intro j ys found hc k' bound
      change child.1 = fuel - 1 at childFuel
      rw [childFuel] at bound hc
      exact ih (fuel-1) (by omega) (by omega) j ys found hc k' bound
    · intro j ys found k' bound
      change child.1 = fuel - 1 at childFuel
      rw [childFuel] at bound
      exact kwMemoSound (certMemo (fuel-1) (by omega)) j ys found k' bound
open Projected
namespace Basis
def stock : List Nat := [4160749576,64424509488,86469788672,206158431168,1108370006274,4123168607232,4947819069593,8831526504964,19930862845984,30786325606400,246290738806791,246569928495168]
def domains : List (Nat × Nat) := [(34698889784383,13),(261479689355215,13),(261542100598743,13),(34075867897592,13),(34904930807736,13),(35184237903864,14),(281470815961079,14),(281268818279487,14),(34905048215487,14),(280366606704381,14),(261544113864671,14)]
def sel55c62 (i : Fin 48) : Fin 48 := ([0,1,2,3,4,5,10,11,13,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,25,26,28,29,30,31,33,34,35,39,40,41,42,43,44,25,25,25,25,25,25,25,25,25] : List (Fin 48)).getD i.val 0
theorem floor55c62 (h : MonoLower 281474976710655 [280925288004615,1006632968,7516192816,0,60129542336,481036337920,0,77326187545,18320720130,280927519375936,142002356356,309808070688] 16777215 13) : Floor 34698889784383 (16777215 &&& 34698889784383) 13 (cutWords 34698889784383 stock) := by
  apply projectBase sel55c62 (by decide +kernel) (by decide +kernel) _ h
  unfold AvailableWord; decide +kernel
def sel59c31 (i : Fin 48) : Fin 48 := ([0,1,2,3,6,7,8,9,10,11,12,13,14,0,0,0,0,0,0,0,0,0,0,0,24,25,27,28,29,30,36,38,39,40,42,43,24,24,24,24,24,24,24,24,24,24,24,24] : List (Fin 48)).getD i.val 0
theorem floor59c31 (h : MonoLower 281474976710655 [281406324334599,1006632968,0,1073742064,15032386304,51539614720,281408488604688,21491605545,8724154434,1375736064,34896609924,0] 16777215 13) : Floor 261479689355215 (16777215 &&& 261479689355215) 13 (cutWords 261479689355215 stock) := by
  apply projectBase sel59c31 (by decide +kernel) (by decide +kernel) _ h
  unfold AvailableWord; decide +kernel
def sel61c31 (i : Fin 48) : Fin 48 := ([0,1,2,4,6,7,8,9,10,11,12,13,14,0,0,0,0,0,0,0,0,0,0,0,24,25,32,33,34,35,36,38,39,40,42,43,24,24,24,24,24,24,24,24,24,24,24,24] : List (Fin 48)).getD i.val 0
theorem floor61c31 (h : MonoLower 281474976710655 [281406324334599,1006632968,0,1073742064,15032386304,51539614720,281408488604688,21491605545,8724154434,1375736064,34896609924,0] 16777215 13) : Floor 261542100598743 (16777215 &&& 261542100598743) 13 (cutWords 261542100598743 stock) := by
  apply projectBase sel61c31 (by decide +kernel) (by decide +kernel) _ h
  unfold AvailableWord; decide +kernel
def sel62c59 (i : Fin 48) : Fin 48 := ([7,6,9,3,4,5,10,11,12,14,7,7,7,7,7,7,7,7,7,7,7,7,7,7,36,37,27,29,30,31,32,34,35,39,38,41,42,43,44,36,36,36,36,36,36,36,36,36] : List (Fin 48)).getD i.val 0
theorem floor62c59 (h : MonoLower 281474976710655 [280925288004615,1006632968,7516192816,0,60129542336,481036337920,0,77326187545,18320720130,280927519375936,142002356356,309808070688] 16777215 13) : Floor 34075867897592 (16777215 &&& 34075867897592) 13 (cutWords 34075867897592 stock) := by
  apply projectBase sel62c59 (by decide +kernel) (by decide +kernel) _ h
  unfold AvailableWord; decide +kernel
def sel62c62 (i : Fin 48) : Fin 48 := ([7,8,9,3,4,5,10,11,13,14,7,7,7,7,7,7,7,7,7,7,7,7,7,7,36,37,28,29,30,31,33,34,35,39,40,41,42,43,44,36,36,36,36,36,36,36,36,36] : List (Fin 48)).getD i.val 0
theorem floor62c62 (h : MonoLower 281474976710655 [280925288004615,1006632968,7516192816,0,60129542336,481036337920,0,77326187545,18320720130,280927519375936,142002356356,309808070688] 16777215 13) : Floor 34904930807736 (16777215 &&& 34904930807736) 13 (cutWords 34904930807736 stock) := by
  apply projectBase sel62c62 (by decide +kernel) (by decide +kernel) _ h
  unfold AvailableWord; decide +kernel
theorem floor62c63 (h : Floor 34075867897592 (16777215 &&& 34075867897592) 13 (cutWords 34075867897592 stock)) : Floor 35184237903864 (16777215 &&& 35184237903864) 14 (cutWords 35184237903864 stock) := by
  apply extendFloor (e := 34075867897592) (i := 8) (j := 36) (raw := 1108370006272)
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · unfold Preserves; decide +kernel
  · unfold Preserves; decide +kernel
  · decide
  · decide
  · exact h
theorem floor61c63 (h : Floor 261542100598743 (16777215 &&& 261542100598743) 13 (cutWords 261542100598743 stock)) : Floor 281470815961079 (16777215 &&& 281470815961079) 14 (cutWords 281470815961079 stock) := by
  apply extendFloor (e := 261542100598743) (i := 5) (j := 32) (raw := 19928715362336)
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · unfold Preserves; decide +kernel
  · unfold Preserves; decide +kernel
  · decide
  · decide
  · exact h
theorem floor55c63 (h : Floor 34698889784383 (16777215 &&& 34698889784383) 13 (cutWords 34698889784383 stock)) : Floor 281268818279487 (16777215 &&& 281268818279487) 14 (cutWords 281268818279487 stock) := by
  apply extendFloor (e := 34698889784383) (i := 12) (j := 42) (raw := 246569928495104)
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · unfold Preserves; decide +kernel
  · unfold Preserves; decide +kernel
  · decide
  · decide
  · exact h
theorem floor63c62 (h : Floor 34698889784383 (16777215 &&& 34698889784383) 13 (cutWords 34698889784383 stock)) : Floor 34905048215487 (16777215 &&& 34905048215487) 14 (cutWords 34905048215487 stock) := by
  apply extendFloor (e := 34698889784383) (i := 7) (j := 39) (raw := 206158431104)
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · unfold Preserves; decide +kernel
  · unfold Preserves; decide +kernel
  · decide
  · decide
  · exact h
theorem floor63c59 (h : Floor 34075867897592 (16777215 &&& 34075867897592) 13 (cutWords 34075867897592 stock)) : Floor 280366606704381 (16777215 &&& 280366606704381) 14 (cutWords 280366606704381 stock) := by
  apply extendFloor (e := 34075867897592) (i := 0) (j := 39) (raw := 246290738806789)
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · unfold Preserves; decide +kernel
  · unfold Preserves; decide +kernel
  · decide
  · decide
  · exact h
theorem floor63c31 (h : Floor 261479689355215 (16777215 &&& 261479689355215) 13 (cutWords 261479689355215 stock)) : Floor 261544113864671 (16777215 &&& 261544113864671) 14 (cutWords 261544113864671 stock) := by
  apply extendFloor (e := 261479689355215) (i := 4) (j := 39) (raw := 64424509456)
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · unfold Preserves; decide +kernel
  · unfold Preserves; decide +kernel
  · decide
  · decide
  · exact h
theorem cuts (ha : MonoLower 281474976710655 [280925288004615,1006632968,7516192816,0,60129542336,481036337920,0,77326187545,18320720130,280927519375936,142002356356,309808070688] 16777215 13) (hb : MonoLower 281474976710655 [281406324334599,1006632968,0,1073742064,15032386304,51539614720,281408488604688,21491605545,8724154434,1375736064,34896609924,0] 16777215 13) : GoodCuts domains stock := by
  intro q hq
  simp only [domains,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide,floor55c62 ha⟩
  · exact ⟨by decide,floor59c31 hb⟩
  · exact ⟨by decide,floor61c31 hb⟩
  · exact ⟨by decide,floor62c59 ha⟩
  · exact ⟨by decide,floor62c62 ha⟩
  · exact ⟨by decide,floor62c63 (floor62c59 ha)⟩
  · exact ⟨by decide,floor61c63 (floor61c31 hb)⟩
  · exact ⟨by decide,floor55c63 (floor55c62 ha)⟩
  · exact ⟨by decide,floor63c62 (floor55c62 ha)⟩
  · exact ⟨by decide,floor63c59 (floor62c59 ha)⟩
  · exact ⟨by decide,floor63c31 (floor59c31 hb)⟩
theorem init : Tight domains stock stock 15 := by
  intro q hq
  refine ⟨[],trivial,fun v hv => Or.inr (Or.inr hv),?_⟩
  simp only [domains,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem rootFull {S : Finset Nat} {n : Nat} (run : Run 16777215 n S.toList) (sub : ∀ w ∈ S, w ∈ stock) : S = stock.toFinset := by
  apply Finset.Subset.antisymm (fun w hw => List.mem_toFinset.mpr (sub w hw))
  intro w hw
  have hw := List.mem_toFinset.mp hw
  simp only [stock,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply Finset.mem_toList.mp (forcedInput (raw := 4160749576) run (i := 3) (j := 39) (by unfold Preserves; decide) ?_)
    have h : ∀ v ∈ stock, v ≠ 4160749576 → Preserves 3 39 v := by unfold Preserves; decide
    exact fun v hv => h v (sub v (Finset.mem_toList.mp hv))
  · apply Finset.mem_toList.mp (forcedInput (raw := 64424509488) run (i := 4) (j := 39) (by unfold Preserves; decide) ?_)
    have h : ∀ v ∈ stock, v ≠ 64424509488 → Preserves 4 39 v := by unfold Preserves; decide
    exact fun v hv => h v (sub v (Finset.mem_toList.mp hv))
  · apply Finset.mem_toList.mp (forcedInput (raw := 86469788672) run (i := 10) (j := 38) (by unfold Preserves; decide) ?_)
    have h : ∀ v ∈ stock, v ≠ 86469788672 → Preserves 10 38 v := by unfold Preserves; decide
    exact fun v hv => h v (sub v (Finset.mem_toList.mp hv))
  · apply Finset.mem_toList.mp (forcedInput (raw := 206158431168) run (i := 6) (j := 24) (by unfold Preserves; decide) ?_)
    have h : ∀ v ∈ stock, v ≠ 206158431168 → Preserves 6 24 v := by unfold Preserves; decide
    exact fun v hv => h v (sub v (Finset.mem_toList.mp hv))
  · apply Finset.mem_toList.mp (forcedInput (raw := 1108370006274) run (i := 1) (j := 24) (by unfold Preserves; decide) ?_)
    have h : ∀ v ∈ stock, v ≠ 1108370006274 → Preserves 1 24 v := by unfold Preserves; decide
    exact fun v hv => h v (sub v (Finset.mem_toList.mp hv))
  · apply Finset.mem_toList.mp (forcedInput (raw := 4123168607232) run (i := 10) (j := 25) (by unfold Preserves; decide) ?_)
    have h : ∀ v ∈ stock, v ≠ 4123168607232 → Preserves 10 25 v := by unfold Preserves; decide
    exact fun v hv => h v (sub v (Finset.mem_toList.mp hv))
  · apply Finset.mem_toList.mp (forcedInput (raw := 4947819069593) run (i := 0) (j := 24) (by unfold Preserves; decide) ?_)
    have h : ∀ v ∈ stock, v ≠ 4947819069593 → Preserves 0 24 v := by unfold Preserves; decide
    exact fun v hv => h v (sub v (Finset.mem_toList.mp hv))
  · apply Finset.mem_toList.mp (forcedInput (raw := 8831526504964) run (i := 2) (j := 24) (by unfold Preserves; decide) ?_)
    have h : ∀ v ∈ stock, v ≠ 8831526504964 → Preserves 2 24 v := by unfold Preserves; decide
    exact fun v hv => h v (sub v (Finset.mem_toList.mp hv))
  · apply Finset.mem_toList.mp (forcedInput (raw := 19930862845984) run (i := 5) (j := 32) (by unfold Preserves; decide) ?_)
    have h : ∀ v ∈ stock, v ≠ 19930862845984 → Preserves 5 32 v := by unfold Preserves; decide
    exact fun v hv => h v (sub v (Finset.mem_toList.mp hv))
  · apply Finset.mem_toList.mp (forcedInput (raw := 30786325606400) run (i := 12) (j := 24) (by unfold Preserves; decide) ?_)
    have h : ∀ v ∈ stock, v ≠ 30786325606400 → Preserves 12 24 v := by unfold Preserves; decide
    exact fun v hv => h v (sub v (Finset.mem_toList.mp hv))
  · apply Finset.mem_toList.mp (forcedInput (raw := 246290738806791) run (i := 0) (j := 39) (by unfold Preserves; decide) ?_)
    have h : ∀ v ∈ stock, v ≠ 246290738806791 → Preserves 0 39 v := by unfold Preserves; decide
    exact fun v hv => h v (sub v (Finset.mem_toList.mp hv))
  · apply Finset.mem_toList.mp (forcedInput (raw := 246569928495168) run (i := 6) (j := 36) (by unfold Preserves; decide) ?_)
    have h : ∀ v ∈ stock, v ≠ 246569928495168 → Preserves 6 36 v := by unfold Preserves; decide
    exact fun v hv => h v (sub v (Finset.mem_toList.mp hv))
end Basis
abbrev Tbl := Nat × Nat × (Nat → List Nat)
def emptyTbl : Tbl := (0,0,fun _ => [])
def blob (ws : List Nat) : Nat := ws.foldr (fun w z => w ||| (z <<< 64)) 0
def miniHint (entries indexBits width scale first size token : Nat) : Nat :=
  let pair := token / 12
  let a := pair / 64
  let b := pair % 64
  let key := (b * (b-1) / 2 + a) * 8 + token % 12
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ _ => 0)
    (fun _ next lo hi =>
      if lo < hi then
        let mid := (lo + hi) / 2
        let e := unpack entries width mid
        let k := e >>> indexBits
        if k == key then 1 + scale * (e &&& ((1 <<< indexBits) - 1))
        else if key < k then next lo mid else next (mid+1) hi
      else 0) (size.log2+1)) first (first+size)

abbrev jb := @treeBlock_merge
namespace A
def raw : List Nat := [280925288004615,1006632968,7516192816,0,60129542336,481036337920,0,77326187545,18320720130,280927519375936,142002356356,309808070688]
def stock : List Nat := [1006632968,7516192816,18320720130,60129542336,77326187545,142002356356,309808070688,481036337920,280925288004615,280927519375936]
def maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 48 → Fin 48)) := []
theorem autos : ∀ f ∈ maps, KWAuto 16777215 stock f := by simp [maps]
def d12 : Nat := (blob [0x3000003c000008,0x440001020001c000,0xe000000c00004,0x84001200fffc19,0x2200002000211000,0x70000003000048,0x240ff8003fffc07,0xff808900])
def p12 (i : Nat) : Nat :=
  match i / 8 with
  | _ => 0x123456789a
def l12 : Tbl := (1,10,fun i => unpackKW d12 4 10 (unpack (p12 i) 40 (i % 8)))
def d11 : Nat := (blob [0x8000000000020,0xc000003000003c00,0x1fc0000380001,0x10a000444000102,0xc400013200047c00,0xe000000c00005,0xfc19000e440001c2,0xfffcd9001200ff,0x2110000084001e,0xb400213c00008c,0x220000200021d000,0x4e220000e00048,0x300005a22fffc39,0x1000038400700000,0x7200ffff190071,0xfc07007822000320,0x3ffffc0fff8003ff,0xff8089000240ff80,0x248ff808bfffe47,0xc9000270ff80bd00,0xff8e03fffcc7ff81,0xff07ffc823fffc27,0xfff003ff])
def p11 (i : Nat) : Nat :=
  match i / 8 with
  | 0 => (blob [0x8e04432a14c95b00,0x56c78432a14c7cad,0x1f2b64021950a63e,0x298f9640010ca853,0x2a14c84ad8008654,0x21950a64656c0043,0x10ca853255b600])
  | 1 => (blob [0x86542992b63a0,0xd8000432a14cadb0,0xe96c00021950a7ce,0x3212b600010ca863,0x2ad8f95b00008655,0x21a54c7cad800043,0x1150a63e56d800])
  | 2 => (blob [0x8a8539f2b6000,0x56c00474298f95b0,0x1f2b60032150a63e,0x31af95b00194c853,0x4298f95af800ca85,0x32a14c7cada00065,0x1950a6be56c000])
  | _ => 0xcc8531f2b6000
def l11 : Tbl := (25,11,fun i => unpackKW d11 5 11 (unpack (p11 i) 55 (i % 8)))
def d10 : Nat := (blob [0x30000000000020,0x3c00000800000000,0x1c00000300000,0x1020001fc000038,0x7c00010a00044400,0x5c40001320004,0xe0000e000000c0,0x440001c2000e0000,0xfc40001f2000e,0xfc39001200fffc19,0xfffcd9001200ff,0x1e44fffddb001e,0x8c002110000084,0xd00000b400213c00,0x48220000200021,0xfc39004e220000e0,0x22fffcf9005a22ff,0x7000000300005e,0x384007000000320,0xd00003b400711000,0x7200ffff190071,0x320007310ffff9d,0x22ffff3900782200,0x7e00ffffd9007a,0xfc0fff8003fffc07,0x89000240ff803fff,0xff808bfffe47ff80,0xfe4fff80bd000248,0xc9000270ff80bfff,0xff81cbfffe77ff81,0xfcc7ff84cfffff47,0x8bfffec7ff8e03ff,0xffa19bfffec7ff8e,0xfce7ffc823fffc27,0x3ffff07ffce23ff,0xfff08bffff47fff0,0xfff823ffff27])
def p10 (i : Nat) : Nat :=
  match i / 8 with
  | 0 => (blob [0x4310624d458900,0xc004310624d6a18c,0x8c004310b3516218,0x18c0045189351621,0x1892808318935162,0x5189290c41893515,0x151892b0c4189351,0xc418935])
  | 1 => (blob [0xc418935151892c,0x640c418935151893,0x9000c41893515588,0x89000c4189351558,0x1e8640c418935159,0x61e9000c41893516,0x16218ee0c4189351,0xc418935])
  | 2 => (blob [0xc41893516218f1,0xc00c4189351624b4,0x8ef0c41893516618,0x18f10c41893517a1,0x9b8630c41893517a,0x69d8630c41893546,0x46a40000c4189354,0xc418935])
  | 3 => (blob [0xc41893566a18c0,0x630c41893916218c,0x8630c418945471d8,0x19000c4189454720,0x240000c418945472,0x7218c00c41894547,0xc7e18c00c4189455,0xc418945])
  | 4 => (blob [0xc418945c863b40,0xea0c418a3516218c,0x8ee0c418d4556218,0x88630c418d455621,0x208630c418f41151,0x6219000c418f4546,0x46240000c418f454,0xc418f45])
  | 5 => (blob [0xc418f4576218c0,0x400c418f4587a18c,0xc418f458863b,0x30000c418f45e863,0x188630c419155c86,0x5188630c42cc3515,0x46240000c42cd411,0xc42cd45])
  | 6 => (blob [0xc42cd4566218c0,0xea0c42cd51a86300,0x9ef0c624d4546219,0x19c00c624d454621,0xa19c00c624d45562,0x8670000c624d4587,0x46219000c624d45e,0xc624d4d])
  | 7 => (blob [0xc624d4d8863b40,0xc625151c86700,0xc63515588670,0x30000c63d1518867,0x219000c63d351886,0x863b400c824d4546,0xc8630000c824d458,0xc825151])
  | 8 => (blob [0x105189351518900,0xc01051893546a18c,0x96a1052cd4546218,0x196f10624d454621,0x2198010624d45462,0x62498010624d4546,0x56218a310624d454,0x10624d45])
  | 9 => (blob [0x310624d455621940,0x4010624d4587a18a,0xb4010624d4587a19,0x3b4010624d458865,0x628c010624d4588a,0x62190010624d45e8,0x87a18c010624d494,0x10624d49])
  | 10 => (blob [0x10624d498863b40,0xc010624d49e86300,0x10625151c8628,0x28c010625151c865,0x628c010635155886,0x8650001063d15188,0x88630001063d1518,0x1063d251])
  | 11 => (blob [0x10724d454621900,0x4010724d4556218c,0x10724d458863b,0x300010725151c863,0x629c010735155886,0x8670001893515188,0x88628c0189352518,0x18935351])
  | _ => (blob [0x189353518865000,0xc01c935151886700,0x2093515188628,0x209351518865])
def l10 : Tbl := (100,10,fun i => unpackKW d10 6 10 (unpack (p10 i) 60 (i % 8)))
def d9 : Nat := (blob [0x30000000000020,0x18000000000,0x3c0000080000,0x380001c0000030,0x440001020001fc00,0x47c00010a0004,0xc00005c4000132,0xe0000e0000,0xe440001c2000e,0xfc19000fc40001f2,0xfffc39001200ff,0x1e00fffcd90012,0x84001e44fffddb,0x3c00008c00211000,0x21d00000b40021,0xe0004822000020,0x22fffc39004e2200,0x5e22fffcf9005a,0x320007000000300,0x1000038400700000,0x71d00003b40071,0xff9d007200ffff19,0x22000320007310ff,0x7a22ffff390078,0x3c6007e00ffffd9,0x3fffc07007f5400,0xff803ffffc0fff80,0xfe47ff8089000240,0xbd000248ff808bff,0xff80bffffe4fff80,0xfe77ff81c9000270,0xfffffe7fff81cbff,0xff84cfffff47ff81,0xffc7ff8e03fffcc7,0x9bfffec7ff8ecfff,0xffc823fffc27ffa1,0xff07ffce23fffce7,0x9bffffc7fff003ff,0xfff823ffff27fff1])
def p9 (i : Nat) : Nat :=
  match i / 8 with
  | 0 => (blob [0x4414728e6e6000,0x4414c39266600,0xa8004414c39b8e50,0x6a000441ca392666,0x660000451ca39266,0x8e50000461ca3926,0x98e50000461ca39b,0x4630e49])
  | 1 => (blob [0x841ca392666000,0x841ca39b8e500,0x94008430e4998e50,0x60000c414c3956e3,0xde9801051ca3926a,0x6e6cc01051ca3956,0x76e60001051ca395,0x1051ca39])
  | 2 => (blob [0x1051ca3d2666000,0x801051ca3db8e500,0x8e61051ca49575e9,0x19801051ca495761,0x66bc01051ca49576,0x7639801051ca4957,0x67660001051ca496,0x1051ca49])
  | 3 => (blob [0x1051ca49d823980,0x701051ca49d82600,0x1051ca49d8639,0x39401051ca49d9b0,0x639401051ca49e82,0x7a39401051ca4a08,0x26660001051ca5db,0x1051cb39])
  | 4 => (blob [0x61051d0452559980,0x801051d04956618e,0xb001051d04956619,0x39801051d0495666,0x660001051d049866,0x7e39801051d04986,0x97e60001051d0499,0x1051d049])
  | 5 => (blob [0x1051d0499863970,0x401051d04999b000,0x9401051d14986639,0x99801051d2619863,0xe394010530e45255,0x666b8010530e4556,0x766600010530e495,0x10530e49])
  | 6 => (blob [0x10530e55b7a3940,0x10530e55b8a394,0x10530e55b9800,0x500010530e5db8e5,0x6394010530f4998e,0x8e9c801053114976,0xf8e9d0010728e49f,0x10728e49])
  | 7 => (blob [0x10728e5199b0000,0x10729255d863a4,0x10729259d8e90,0x9b401072927608e9,0xe9c401073925998e,0x863a401073925998,0x98e9000107412559,0x10741261])
  | 8 => (blob [0x10741265f8e9000,0x401074127e3a4000,0x1074145598639,0x50001074145598e6,0x700001074146198e,0xa400001074146639,0x99b0000107496763,0x10928e49])
  | 9 => (blob [0x10929255d863940,0x10929255d8e600,0x1092927608e50,0x6000109292763970,0x660001461ca3956e,0x8e500014630e4956,0x5666ac014630e55b,0x14728e49])
  | 10 => (blob [0x14728e496663a00,0x14728e496666a0,0xa0014728e497666a,0x6a0014728e4997e3,0xe7c4014728e4997e,0x8e7d0014728e4998,0x9a3000014728e499,0x14728e49])
  | 11 => (blob [0x14728e49f8e7c80,0x2514728e4d97e398,0x9c014729255d8639,0x800014729255d863,0xa800014729255d8e,0x8e494014729255d9,0xd8e700014729259d,0x14729259])
  | 12 => (blob [0x1472927608e4940,0x1472927608e700,0x1472927639f00,0x7b40147292764970,0x639251473925998e,0x8639c01474125598,0x98e8000147412559,0x14741255])
  | 13 => (blob [0x1474125599a8000,0x1474126198e494,0x9401474126198e70,0x700014741265f8e4,0xf000014741265f8e,0x9700001474126639,0x3925000147412664,0x1474127e])
  | 14 => (blob [0x147413559863940,0x1474135598e600,0x14741365f8e50,0x50001474137e3940,0x6398014749676392,0x86394014828e4966,0xd8e600014829255d,0x14829255])
  | 15 => (blob [0x14829259d8e5000,0x14849676394000,0x94018728e49a8e50,0x500018728e55b723,0xe500018728f4998e,0x6639401872ce4998,0x98e4a4018c34e495,0x1ca39259])
  | 16 => (blob [0x1ca39265f8e4a40,0x1ca3927e392900,0x1ca39365f8e90,0x80001ca3937e3a40,0xf00001ca3945598e,0x9290001ca3946639,0x39290001ca495763,0x1ce49666])
  | 17 => (blob [0x1d0495663929000,0x1d04d5663a4000,0x1d05156639250,0x90001d05156639c0,0x4000020a3925998e,0xa4000020a495763a,0x98e800020e496663,0x24a39255])
  | _ => (blob [0x24a3926639f0000,0x24a49576392500,0x24a4957639c00])
def l9 : Tbl := (147,10,fun i => unpackKW d9 6 10 (unpack (p9 i) 60 (i % 8)))
def d8 : Nat := (blob [0x30000000000020,0x18000000000,0x3c0000080000,0x380001c0000030,0x440001020001fc00,0x47c00010a0004,0xc00005c4000132,0xe0000e0000,0xe440001c2000e,0xfc39001200fffc19,0xfffcd9001200ff,0x1e44fffddb001e,0x8c002110000084,0xd00000b400213c00,0x48220000200021,0xfc39004e220000e0,0x22fffcf9005a22ff,0x7000000300005e,0x384007000000320,0xffff1900711000,0x7310ffff9d0072,0xff39007822000320,0xffffd9007a22ff,0x7f540003c6007e,0xfc07007f54ffffdf,0x3fffd87ff8003ff,0xff803ffffc0fff80,0x3c0ff8089000240,0x8bfffe47ff808900,0xff80bd000248ff80,0x270ff80bffffe4f,0xcbfffe77ff81c900,0xff81fffffe7fff81,0xffc7ff84cfffff47,0x9bfffec7ff8ecfff,0xffc823fffc27ffa1,0xfff19bffffc7])
def p8 (i : Nat) : Nat :=
  match i / 8 with
  | 0 => (blob [0x110530d6a7000,0x270000461ca35a9c,0x6a294000118c3516,0xa351627b0004630d,0x841ca35a9c00011c,0x210c3516270000,0x8430d6a2940])
  | 1 => (blob [0x70021ca351627a40,0x1c8a50c414c3546a,0x3566a294310530d5,0x535051a8a50c414c,0xc414d5208a500310,0xc4414728d51c9f10,0x1051ca3566a7])
  | 2 => (blob [0x7bc414728e6a7000,0xdf9f01051ca45b7a,0x45c7a70041472916,0x729179f8a71051ca,0x51ca51b727bc414,0xb4414729669c9c01,0x1051cf457627])
  | 3 => (blob [0x70041473d161f9f0,0x1f8a71051d045762,0x4146a70041474576,0xc3515989ee10530d,0x530d51a72700414,0x94414c3546a09c01,0x10530d51a862])
  | 4 => (blob [0x500414c3546a2980,0xa7b8010530d51a8e,0x51a9f100414c3546,0xc3566a08a510530d,0x530d59a9c000414,0x414c3916270001,0x10530e6a2940])
  | 5 => (blob [0x294414c4115989c0,0xa294010531051a72,0x69c8a500414c4166,0xd4115189ee105316,0x53d0454627b4414,0x41ca351667ac01,0x10728e4589eb])
  | 6 => (blob [0x29c41cb351627ac0,0x229c01073d35187e,0x61f8a5c041cf4d76,0xf4d89f00001073d3,0x74d761f8a50041c,0x424a4546df8a71,0x1092916de8a7])
  | 7 => (blob [0x424a45b7e2970,0xe29401092916e7c0,0x51a9c000424a45e7,0xa351667a4014630d,0x4728e4589e90051c,0xa451ca4546dc9e91,0x14729151b7e2])
  | 8 => (blob [0x90051ca4546df9e9,0xe7a4014729155b8a,0x6de8a90051ca4556,0xa45b7a7a40147291,0x472916df8a8c051c,0x51ca45b7e49701,0x1472916e9c00])
  | 9 => (blob [0x80051ca45e7e2925,0x27a4014729179f8a,0x454627a451cb3516,0xf45461f8a91473d0,0x473d15187e7a451c,0x51cf457622a401,0x1473d15d89e9])
  | 10 => (blob [0x90051cf458762a40,0xe2a301473d161d9e,0x61f925c051cf4587,0xf458a700001473d1,0x473d25187e29c51c,0x9451cf4987629c01,0x14745761f8a4])
  | 11 => (blob [0x29c51d15d87e2a00,0xe29c014829151b7e,0x4599c000520a4556,0xa39162700018728d,0x8728e6a29400061c,0x61cb3516270001,0x18c391622940])
  | 12 => (blob [0xa00729151b7e292a,0xa4a801ca4556e292,0x61f8a4a872916de8,0x15d88a4a801cf454,0xcf45876292a0073d,0x73d176292a0001,0x1cf49461f8aa])
  | 13 => (blob [0x73d261d8aa000,0xe29251cf49d8aa00,0x61f8a80073d35187,0x35188a90001cf4d4,0xcf4d76229250073d,0x73d35d88a80001,0x1cf4d88a8c00])
  | 14 => (blob [0xa0074556e292a000,0xaa00020a4546df8a,0x8aa00000829155b8,0x151b7e292521155b,0x4a4546df8a800929,0x929151b8a90002,0x24a45b7a2925])
  | _ => (blob [0x92916de8a8000,0x24a45b8a8c0])
def l8 : Tbl := (122,9,fun i => unpackKW d8 6 9 (unpack (p8 i) 54 (i % 8)))
def d7 : Nat := (blob [0x30000000000020,0x18000000000,0x1c20000,0x8000000000384,0xc000003000003c00,0x1fc0000380001,0x132000444000102,0xc00005c400,0xe000000e0000e,0xfc19000e440001c2,0xfffc39001200ff,0x1e00fffcd90012,0x84001e44fffddb,0xd00000b400211000,0x48220000200021,0xfcf9005a22fffc39,0x300005e22ff,0x70000003200070,0xff19007110000384,0x10ffff9d007200ff,0x7a22ffff390073,0x3c6007e00ffffd9,0x54ffffdf007f5400,0xff8003fffc07007f,0xfc0fff8003fffd87,0x89000240ff803fff,0xff80890003c0ff80,0xffc7ff808bfffe47,0xbd000248ff808bff,0xff80bffffe4fff80,0xffc7ff81fffffe7f,0x23fffc27ff8ecfff,0xfff19bffffc7ffc8])
def p7 (i : Nat) : Nat :=
  match i / 8 with
  | 0 => (blob [0x500004834e665000,0xcd3946e508634e66,0xc61cd3956650c61,0xe9400c61ce454665,0xce51f8230c61ce51,0xc61ce55e8230c61])
  | 1 => (blob [0x49401061ce519940,0x4e5197e51461cd39,0x18734e5199801873,0xb86318734e51b824,0x4e51b96c18734e51,0x18734e5597a51873])
  | 2 => (blob [0x986318734e559824,0x4e55996a18734e55,0x18734e55996c1873,0x96e518734f665000,0x5155994018735151,0x18735565b9401873])
  | 3 => (blob [0x982418735565f823,0x9151986318739151,0x18739151996a1873,0x18c01873947a0900,0x135dd96b1873947a,0x1894d65dd8251894])
  | 4 => (blob [0xd82518a2d269d96b,0xd269da2b18a2d271,0x1c92d26dc9681c92,0xda2b1c92d271d828,0x525979681c94125d,0x1c94965dd8281c94])
  | 5 => (blob [0x50002092cf665000,0xd982300020d3d25e,0x24b392625a4020d3,0x5a4024b3d25e5a40,0xd45dd82824c3925e,0x2504d65e0a002504])
  | _ => (blob [0x8a32504d77609eb,0x977609c025359776,0x28b49469d8282535,0x9eb28b49a720a00,0x9c7608a328b49a76,0x28b49c7609c028b4])
def l7 : Tbl := (56,8,fun i => unpackKW d7 6 8 (unpack (p7 i) 48 (i % 8)))
def d6 : Nat := (blob [0x1c2000000000180,0x38400000000,0x3c0000080000,0x380001c0000030,0x440001020001fc00,0x5c40001320004,0x1c2000e000000c0,0xfffc19000e4400,0x1200fffc390012,0x84001e44fffddb,0xd00000b400211000,0x48220000200021,0xfcf9005a22fffc39,0x300005e22ff,0x71100003840070,0xff39007310ffff9d,0xffffd9007a22ff,0x7f540003c6007e,0xfc07007f54ffffdf,0x3fffd87ff8003ff,0xff8089000240ff80,0xfe47ff80890003c0,0x8bffffc7ff808bff,0xff80bffffe4fff80])
def p6 (i : Nat) : Nat :=
  match i / 8 with
  | 0 => (blob [0xb4587811052d065e,0x821052d055e04414,0x28b45e08414b4547,0xf0c414b350783105,0x8b4547c414a2d055,0x1052])
  | 1 => (blob [0xd4147c414a45465e,0x4414b4187c01052c,0x4196dc1052d065a7,0xc1052d161a74414b,0x1478000414b4586d,0x18a3])
  | _ => (blob [0x65da8073d24d76a0,0x20939])
def l6 : Tbl := (18,7,fun i => unpackKW d6 6 7 (unpack (p6 i) 42 (i % 8)))
def d5 : Nat := (blob [0x3000003c000008,0xfffc190001c000,0x48220000200012,0x3c6005a22fffc39,0x54ffffdf007f5400,0xff808bffffc7007f])
def p5 (i : Nat) : Nat :=
  match i / 8 with
  | _ => 0x123568123478
def l5 : Tbl := (2,6,fun i => unpackKW d5 4 6 (unpack (p5 i) 24 (i % 8)))
def levels : Nat → Tbl
  | 12 => l12
  | 11 => l11
  | 10 => l10
  | 9 => l9
  | 8 => l8
  | 7 => l7
  | 6 => l6
  | 5 => l5
  | _ => emptyTbl
def hp12 (i : Nat) : Nat × Nat × Nat :=
  match i / 8 with
  | _ => (0x320,5,(blob [0xe0522074c0cc00d2,0x9015a82a5c4c6858,0x3a6254a4a308100b,0x9bc737126a28cc59,0xb23e245907f84e6a,0x2ca35908963d24]))
def h12 (i t : Nat) : Nat :=
  let (offsets, ob, data) := hp12 i
  let j := i % 8
  let lo := unpack offsets ob j
  miniHint data 5 15 32 lo (unpack offsets ob (j+1) - lo) t
def hp11 (i : Nat) : Nat × Nat × Nat :=
  match i / 8 with
  | 0 => (0x3ed71a193cb1c0,6,(blob [0x50c8980834420a03,0x112c800dc0256121,0x9b383d2c64924325,0x338412c669244370,0xa9384c4c0a3d032c,0xc34cc384a8a171b8,0xbc0680924545089b,0x951640801313858,0xde1c6a17330e93a3,0xf0e7b863bc29cd18,0x3c065947c4a1e20f,0x8b0f3f911cd1ccc,0xb28a5905a58d1249,0x20c350c100102c60,0x1339a48a93c4c52b,0xe4b1aa49291e208b,0x1651ab20]))
  | 1 => (0x487ad94a42e40580,7,(blob [0x528098a8147c065a,0x25959309c402e381,0x5aaa413d1e8e1139,0x1be50ae9a2a51131,0xb2042c6203413b1b,0x85c9f2c43951d4c0,0x786c580a3f032da3,0x8a63e4f9a25cd8da,0xec727253359015d4,0x458065c474e23874,0x48763a35d195d509,0xa36a80f1e0695c2f,0x57552994948ac974,0xe273b1d9c958d654,0xae05d680d091d4c8,0xf27188dac0590417,0xd2f058ec04c28e2,0x91b128e46568323a,0xd997ec8aeba53352,0x37]))
  | 2 => (0x298d938e38a140,6,(blob [0x9301ace0aebe163c,0x9f15d88947e8eb73,0x1859091d7a726335,0x8098964806a411e0,0xcb1c64a81a5f0b2a,0x930a692524d25290,0x5804c6b245492e9a,0x894a632c80d30059,0xdf886b4b2fe194d2,0x69e52510b2ba3b14,0x8ece392f1ad40a]))
  | _ => (0x30,3,(blob [0x5ad1296c65b2325c,0x11db072613]))
def h11 (i t : Nat) : Nat :=
  let (offsets, ob, data) := hp11 i
  let j := i % 8
  let lo := unpack offsets ob j
  miniHint data 7 17 32 lo (unpack offsets ob (j+1) - lo) t
def hp10 (i : Nat) : Nat × Nat × Nat :=
  match i / 8 with
  | 0 => (0x1ce6f3683100,5,(blob [0x404c010d07c1405,0xcee0437000ac0c15,0x4111300814063d80,0x20d0d01407470005,0xb01c1c7d47004a40,0x14a4061f1e8347c0,0x1c08290242c0a470,0x1308d244f2000d]))
  | 1 => (0x107b54620420,5,(blob [0x140cc16031d4cc15,0x2c2f39944cc1749,0xc2639948d40f2002,0x41309d2453151644,0x39154e65]))
  | 2 => (0x157b16a41820,5,(blob [0xe04c290511ce456,0x47a2b15c9c1b17,0xc373b0d8e4584703,0xd1d0782c30011ece,0x64002c3201931640,0xdf0e27c34750f1]))
  | 3 => (0x2e9a0693288100,6,(blob [0x3c9e1e160242c33,0xa4110b0d0047c47,0xc7659048a41c4704,0xa39968a41d051200,0x90512c394916d0e1,0x581449031dd65135,0xd41b2986097131b4,0x1225c506d1739170,0x33c54ae5d298649f,0xe8e45f2b9780c78,0x4144a474591c173b,0x4612b980751c1b47,0x474611c193b0ece]))
  | 4 => (0x2271530a247140,6,(blob [0x1887c631bc68144b,0x11c1f011f4dc1b2b,0x42a3b0f4ec3c3919,0xb0f1083470590809,0x91990e28399946c2,0xc56521590892c3e4,0x97211b4903c430d1,0x203919cd42929898,0x2989c97221b4942f,0x2fc8cae68]))
  | 5 => (0x2375a6564ce200,6,(blob [0x9a4962b0f1102d2a,0x11c253b0fce46a2b,0x46c2b9ac34724749,0x5474991c273b100e,0xb1b47c6e1bca03c4,0x47e6f0d1ccdc292,0xb4461f9d00c792d1,0x2c350b49435011f8,0x164042f2c0193564,0xbf2e270c86d2f]))
  | 6 => (0x1dd5a4e6b080,5,(blob [0xbc9c33160282d35,0xc39020bcb4064e47,0xf3019cc4630b134c,0xc290d8643c370c86,0xf8f0ae7f250e8048,0xd8ae800d2082c402,0x7e810d20c2c41358,0x84350e02c4329cdc,0xe4]))
  | 7 => (0x257dc6533490c0,6,(blob [0x234dc382b2142c45,0xc6739114e8444601,0x446012387e861d8e,0xf072249f3d1fa1c6,0xd900744119cf8453,0x286742115107e881,0xdd432b22c9e451fa,0x4b3923cd44725124,0x19d20dc472b2406c,0x2489e4b1fa44764a,0xdd492b]))
  | 8 => (0x2179740e308100,6,(blob [0x93cd44c1e0142c4d,0x7e7b140182c4e3b,0xc4e1401c0e7e4713,0x8531546464471349,0xb19c048f53158a45,0x4c945c1954034840,0x51040b1a0d457299,0x54251746d5219544,0x491fc945e3953ca6,0x16450]))
  | 9 => (0x1ccdeb259c80,5,(blob [0x540d6552f990945f,0x16453492002c6b47,0xd5337958d6580b1b,0x20d2142c6d012411,0x3558f5553715c6c6,0xbcdc571b18c2c6e4,0xa6590b1c4e4810b1,0x47564e4820b1c8]))
  | 10 => (0x2581a490282000,6,(blob [0x1d004912b20c2c73,0xc766019d68455e11,0x49247170e4862718,0x21d984675b1157c0,0x921c6474375709e6,0xbc6765115a41c8a3,0xe488271b8766b1d1,0x66115a81c8b4719c,0x3759c9e6d1d9b067,0x22476721d1cc6770,0xdd712b]))
  | 11 => (0x17ac98a29440,5,(blob [0x2309478251dc6575,0x84578111e51d7539,0x479375dcac8d19dd,0xf0f21c14882b2386,0xda007481192183d7,0x2876821d20c14891,0x11c84052]))
  | _ => (0xb8630,4,(blob [0x238dd8427a14148b,0xc6491192343d8c0f,0xd8f27a4064924723,0xd]))
def h10 (i t : Nat) : Nat :=
  let (offsets, ob, data) := hp10 i
  let j := i % 8
  let lo := unpack offsets ob j
  miniHint data 8 18 32 lo (unpack offsets ob (j+1) - lo) t
def hp9 (i : Nat) : Nat × Nat × Nat :=
  match i / 8 with
  | 0 => (0x1dd5e2d49860,5,(blob [0x5010a8404c000a01,0x138280ca4001a260,0x7068bc1c606e000d,0x68f41c9476041f1,0x58081cbc76041f1e,0xc10a4023e5b0d2e0,0x7cdc021a5d0b0196,0x6e021d01839]))
  | 1 => (0x1bbd22e39460,5,(blob [0xb0396c20a40a1606,0x861b818740e6e050,0x93a28941a3a8b13,0x96d1c1272202b1,0xe8582c3a5b2e2b9e,0xa38751e162345870,0x3c9e2c2c050b1293,0x1be]))
  | 2 => (0x16ace305a0a0,5,(blob [0xb9e948402c4c025c,0x80589c04ba5b2f2,0xca0c54e67c521337,0xa1848a4280a36032,0x4c449e2a7340491f,0xae847241032d1]))
  | 3 => (0x17a49cd51860,5,(blob [0xd499c90c6d280a37,0x23028e0cf2257441,0x9028e51c2472452b,0x28e91c263e471bc,0x58ad1d2872492ba4,0xcc0ae94025e470b0,0x16]))
  | 4 => (0x149c5cb4a060,5,(blob [0xd2a9ecb4e6964a19,0x26218606c341e310,0x90da5c2e5a734d49,0x85a64e49c4b1a0f1,0xc94034ac5f972ba7,0x2ba89]))
  | 5 => (0x1bbd1ec41c80,5,(blob [0x70c1c948aca61e33,0xc8f9506f301e344,0xd1c960aeae123547,0x1ecb0d4364a28474,0x3c7c9652450c1b15,0x8886d38172c470d9,0x709c4a2c060b5413,0x17e]))
  | 6 => (0x1def778924a0,5,(blob [0x34f8c2284c5616a9,0x4f8c0344d488e1d2,0x5e6c06768e1e25,0x8ce78631226a50e4,0x5aa8a74647a21bce,0xcac6748318b0e038,0x98744e025f37128d,0x8e2827151b8]))
  | 7 => (0x986665310,4,(blob [0x13915d8004e21634,0xb18399c7ec43f610,0x3f642b]))
  | 8 => (0x17b522d49040,5,(blob [0x5b3039a47eca0e68,0x3599cccaed422351,0xa0cec445648eb139,0xfdb4666a566c271,0xf9bc47666eb22b37,0x8e456e00273291a0,0xd]))
  | 9 => (0x17b52506a4a0,5,(blob [0x93a99ce0aee83a3a,0x1c8ecdc676c8eb63,0xc0fddc4574567627,0x8f9e447706eb72b3,0xa0085002163b291c,0x10dc761803271d8,0xa]))
  | 10 => (0x7b6c688,3,(blob [0xb280a02094844a41,0xd91c2ca816510]))
  | 11 => (0x16acdea30400,5,(blob [0x3230e92004e81656,0x24809d5647e92603,0x809d91d7e67451d,0x1391c768633bf116,0xed106f7c33c01161,0xdd828e4139308]))
  | 12 => (0x1aac58c51c80,5,(blob [0x7219c98845900277,0x3c9bb0c459202784,0x388f18a48e23c501,0x9994c44ae0e6a292,0x89601cd6b24c4931,0xb381cd88ecc33a90,0x9ca83b5019e608]))
  | 13 => (0x149c5cd5a080,5,(blob [0xda88cf34459e0bcb,0x271c99066ae0e6d1,0x29bb3866b00e6e47,0x39bcdda08e50393,0x495047a6525411e9,0x2b331]))
  | 14 => (0xdb9876420,4,(blob [0xdab0cf551daa7267,0x380f9a4ddac56681,0xd23b64e4e24a5a2b,0x33d9116]))
  | 15 => (0x988744320,4,(blob [0x72d8f9ccddb45672,0x2f1b97074ba0a5f3,0x326137]))
  | 16 => (0xba6543210,4,(blob [0x534829a014cc0a65,0x70849c014de0a6c0,0x79c04ec41fe009]))
  | 17 => (0x149c9ee51c80,5,(blob [0x3b2899983fc612e4,0x7689da04cd21fe71,0x584bb8dcd81fea09,0x8c9c8a5d8376f0ff,0x79cc3fe212f20939,0x193b0]))
  | _ => (0x8410,4,(blob [0x73b09ddc3fe82279,0x7b0dde44ef01ff53,0x29]))
def h9 (i t : Nat) : Nat :=
  let (offsets, ob, data) := hp9 i
  let j := i % 8
  let lo := unpack offsets ob j
  miniHint data 7 17 32 lo (unpack offsets ob (j+1) - lo) t
def hp8 (i : Nat) : Nat × Nat × Nat :=
  match i / 8 with
  | 0 => (0xedcb86420,4,(blob [0xd280b000d140500,0x2900072a1d000729,0xb01152b072c032d,0x29011d01]))
  | 1 => (0x18bda2d49400,5,(blob [0x274225051d431384,0x390c2b0d25062b0b,0x39102b1125074702,0x39192b1a27064703,0x1f1d1b4613474704,0xb130b0e37052b1c]))
  | 2 => (0x887754220,4,(blob [0x2b2205200b140128,0xb17392405212ba3]))
  | 3 => (0x169c16a28c40,5,(blob [0x91f2ba62b250f1e,0x259522841b163927,0xb5527122f9b278a,0x358e234a18421317,0x1318254a1805134f,0x470a1806]))
  | 4 => (0x1ee6a706a8a0,5,(blob [0x1b4c191c13500b99,0x191d13510b9a370b,0x13520b9b370b1b4d,0x2e081b4e13533409,0xb56470f25181807,0x1b9719cf18c30e01,0x1d14012929d323d2,0x2914012a]))
  | 5 => (0x987764210,4,(blob [0x37161b9847152716,0x2b2b271b37171958,0x2b2c]))
  | 6 => (0x117b12831020,5,(blob [0x392e331e111f2b2d,0x371e2b302b2f199f,0x375f2b321fb111de,0x1161393333201d21,0x2b34]))
  | 7 => (0xda9876320,4,(blob [0x1fb611e037202b35,0x2b2b0c0037612b37,0x1d2401331d232b2c,0x3322]))
  | 8 => (0x7d5a000,3,(blob [0x135136311640134,0x11e237223722]))
  | 9 => (0xcb9965420,4,(blob [0x3764013747240136,0x1127072e19262b2d,0x56619a7072f3325]))
  | 10 => (0x6923400,3,(blob [0x11e5372537250730,0x47270331]))
  | 11 => (0xb98632220,4,(blob [0x5291fab37670332,0x2928052a1fac1d28,0x2929132a1fad]))
  | 12 => (0x0,1,0x0)
  | 13 => (0xcb9752000,4,(blob [0x25b00932472e0931,0xfb10fee096f376e,0x9f0296f0fb2372f]))
  | 14 => (0x975200000,4,(blob [0x25b5133747331336,0x97613b40ff33773,0x3734]))
  | _ => (0x38,2,0x9f529740977)
def h8 (i t : Nat) : Nat :=
  let (offsets, ob, data) := hp8 i
  let j := i % 8
  let lo := unpack offsets ob j
  miniHint data 6 16 32 lo (unpack offsets ob (j+1) - lo) t
def hp7 (i : Nat) : Nat × Nat × Nat :=
  match i / 8 with
  | 0 => (0x106a8e518420,5,(blob [0x725025618940038f,0xa0134256249c0158,0xb802b163e307c50d,0x370256347c71]))
  | 1 => (0x117b98a31040,5,(blob [0x81d4827146d109a3,0x8a134e1724600098,0xc8c370c322c6d30c,0x128818025c08dc30]))
  | 2 => (0x987765420,4,(blob [0x4370e3238dc38c8d,0xa81b90023cb819a0,0xc]))
  | 3 => (0xdcc965310,4,(blob [0x91b186e246c59b88,0x8a115616b4d029b8,0x590291422b02d714,0x1]))
  | 4 => (0x3a950,2,0x6400489591)
  | 5 => (0x58db688,3,(blob [0x9203a3c4c7828f,0x7d]))
  | _ => (0x6b23440,3,(blob [0x109622644a581b90,0xa589b9]))
def h7 (i t : Nat) : Nat :=
  let (offsets, ob, data) := hp7 i
  let j := i % 8
  let lo := unpack offsets ob j
  miniHint data 5 15 32 lo (unpack offsets ob (j+1) - lo) t
def hp6 (i : Nat) : Nat × Nat × Nat :=
  match i / 8 with
  | 0 => (0x4692488,3,0x1923207c8f8)
  | 1 => (0x7fac640,3,(blob [0xa49482902282d8d8,0x524]))
  | _ => (0x0,1,0x0)
def h6 (i t : Nat) : Nat :=
  let (offsets, ob, data) := hp6 i
  let j := i % 8
  let lo := unpack offsets ob j
  miniHint data 1 11 32 lo (unpack offsets ob (j+1) - lo) t
def hints : Nat → Nat → Nat → Nat
  | 12 => h12
  | 11 => h11
  | 10 => h10
  | 9 => h9
  | 8 => h8
  | 7 => h7
  | 6 => h6
  | _ => fun _ _ => 0
end A
namespace A
noncomputable def rootC (t : Nat) := kwClosed maps (levels 12) emptyTbl (rootState stock 12 t)
set_option maxRecDepth 100000 in
theorem rtb0 : treeBlock 0 128 rootC = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rtb1 : treeBlock 128 128 rootC = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rtb2 : treeBlock 256 128 rootC = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rtb3 : treeBlock 384 128 rootC = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rtb4 : treeBlock 512 128 rootC = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rtb5 : treeBlock 640 128 rootC = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rtb6 : treeBlock 768 128 rootC = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rtb7 : treeBlock 896 128 rootC = true := by decide +kernel
theorem rtok : treeBlock 0 1024 rootC = true :=
  (@jb 0 512 512 rootC (@jb 0 256 256 rootC (@jb 0 128 128 rootC rtb0 rtb1) (@jb 256 128 128 rootC rtb2 rtb3)) (@jb 512 256 256 rootC (@jb 512 128 128 rootC rtb4 rtb5) (@jb 768 128 128 rootC rtb6 rtb7)))
noncomputable def c12 := kwCheckNodeIn false stock maps l12 l11 emptyTbl (hints 12) 12
set_option maxRecDepth 100000 in
theorem v12b0 : treeBlock 0 1 c12 = true := by decide +kernel
theorem v12ok : treeBlock 0 1 c12 = true :=
  v12b0
noncomputable def c11 := kwCheckNodeIn false stock maps l11 l10 emptyTbl (hints 11) 11
set_option maxRecDepth 100000 in
theorem v11b0 : treeBlock 0 2 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b1 : treeBlock 2 2 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b2 : treeBlock 4 2 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b3 : treeBlock 6 2 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b4 : treeBlock 8 2 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b5 : treeBlock 10 2 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b6 : treeBlock 12 2 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b7 : treeBlock 14 2 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b8 : treeBlock 16 2 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b9 : treeBlock 18 2 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b10 : treeBlock 20 2 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b11 : treeBlock 22 2 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b12 : treeBlock 24 1 c11 = true := by decide +kernel
theorem v11ok : treeBlock 0 25 c11 = true :=
  (@jb 0 12 13 c11 (@jb 0 6 6 c11 (@jb 0 2 4 c11 v11b0 (@jb 2 2 2 c11 v11b1 v11b2)) (@jb 6 2 4 c11 v11b3 (@jb 8 2 2 c11 v11b4 v11b5))) (@jb 12 6 7 c11 (@jb 12 2 4 c11 v11b6 (@jb 14 2 2 c11 v11b7 v11b8)) (@jb 18 4 3 c11 (@jb 18 2 2 c11 v11b9 v11b10) (@jb 22 2 1 c11 v11b11 v11b12))))
noncomputable def c10 := kwCheckNodeIn false stock maps l10 l9 emptyTbl (hints 10) 10
set_option maxRecDepth 100000 in
theorem v10b0 : treeBlock 0 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b1 : treeBlock 2 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b2 : treeBlock 4 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b3 : treeBlock 6 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b4 : treeBlock 8 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b5 : treeBlock 10 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b6 : treeBlock 12 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b7 : treeBlock 14 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b8 : treeBlock 16 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b9 : treeBlock 18 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b10 : treeBlock 20 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b11 : treeBlock 22 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b12 : treeBlock 24 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b13 : treeBlock 26 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b14 : treeBlock 28 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b15 : treeBlock 30 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b16 : treeBlock 32 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b17 : treeBlock 34 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b18 : treeBlock 36 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b19 : treeBlock 38 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b20 : treeBlock 40 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b21 : treeBlock 42 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b22 : treeBlock 44 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b23 : treeBlock 46 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b24 : treeBlock 48 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b25 : treeBlock 50 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b26 : treeBlock 52 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b27 : treeBlock 54 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b28 : treeBlock 56 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b29 : treeBlock 58 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b30 : treeBlock 60 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b31 : treeBlock 62 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b32 : treeBlock 64 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b33 : treeBlock 66 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b34 : treeBlock 68 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b35 : treeBlock 70 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b36 : treeBlock 72 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b37 : treeBlock 74 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b38 : treeBlock 76 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b39 : treeBlock 78 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b40 : treeBlock 80 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b41 : treeBlock 82 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b42 : treeBlock 84 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b43 : treeBlock 86 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b44 : treeBlock 88 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b45 : treeBlock 90 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b46 : treeBlock 92 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b47 : treeBlock 94 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b48 : treeBlock 96 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b49 : treeBlock 98 2 c10 = true := by decide +kernel
theorem v10ok : treeBlock 0 100 c10 = true :=
  (@jb 0 50 50 c10 (@jb 0 24 26 c10 (@jb 0 12 12 c10 (@jb 0 6 6 c10 (@jb 0 2 4 c10 v10b0 (@jb 2 2 2 c10 v10b1 v10b2)) (@jb 6 2 4 c10 v10b3 (@jb 8 2 2 c10 v10b4 v10b5))) (@jb 12 6 6 c10 (@jb 12 2 4 c10 v10b6 (@jb 14 2 2 c10 v10b7 v10b8)) (@jb 18 2 4 c10 v10b9 (@jb 20 2 2 c10 v10b10 v10b11)))) (@jb 24 12 14 c10 (@jb 24 6 6 c10 (@jb 24 2 4 c10 v10b12 (@jb 26 2 2 c10 v10b13 v10b14)) (@jb 30 2 4 c10 v10b15 (@jb 32 2 2 c10 v10b16 v10b17))) (@jb 36 6 8 c10 (@jb 36 2 4 c10 v10b18 (@jb 38 2 2 c10 v10b19 v10b20)) (@jb 42 4 4 c10 (@jb 42 2 2 c10 v10b21 v10b22) (@jb 46 2 2 c10 v10b23 v10b24))))) (@jb 50 24 26 c10 (@jb 50 12 12 c10 (@jb 50 6 6 c10 (@jb 50 2 4 c10 v10b25 (@jb 52 2 2 c10 v10b26 v10b27)) (@jb 56 2 4 c10 v10b28 (@jb 58 2 2 c10 v10b29 v10b30))) (@jb 62 6 6 c10 (@jb 62 2 4 c10 v10b31 (@jb 64 2 2 c10 v10b32 v10b33)) (@jb 68 2 4 c10 v10b34 (@jb 70 2 2 c10 v10b35 v10b36)))) (@jb 74 12 14 c10 (@jb 74 6 6 c10 (@jb 74 2 4 c10 v10b37 (@jb 76 2 2 c10 v10b38 v10b39)) (@jb 80 2 4 c10 v10b40 (@jb 82 2 2 c10 v10b41 v10b42))) (@jb 86 6 8 c10 (@jb 86 2 4 c10 v10b43 (@jb 88 2 2 c10 v10b44 v10b45)) (@jb 92 4 4 c10 (@jb 92 2 2 c10 v10b46 v10b47) (@jb 96 2 2 c10 v10b48 v10b49))))))
noncomputable def c9 := kwCheckNodeIn false stock maps l9 l8 emptyTbl (hints 9) 9
set_option maxRecDepth 100000 in
theorem v9b0 : treeBlock 0 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b1 : treeBlock 2 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b2 : treeBlock 4 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b3 : treeBlock 6 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b4 : treeBlock 8 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b5 : treeBlock 10 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b6 : treeBlock 12 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b7 : treeBlock 14 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b8 : treeBlock 16 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b9 : treeBlock 18 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b10 : treeBlock 20 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b11 : treeBlock 22 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b12 : treeBlock 24 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b13 : treeBlock 26 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b14 : treeBlock 28 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b15 : treeBlock 30 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b16 : treeBlock 32 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b17 : treeBlock 34 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b18 : treeBlock 36 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b19 : treeBlock 38 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b20 : treeBlock 40 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b21 : treeBlock 42 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b22 : treeBlock 44 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b23 : treeBlock 46 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b24 : treeBlock 48 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b25 : treeBlock 50 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b26 : treeBlock 52 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b27 : treeBlock 54 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b28 : treeBlock 56 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b29 : treeBlock 58 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b30 : treeBlock 60 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b31 : treeBlock 62 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b32 : treeBlock 64 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b33 : treeBlock 66 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b34 : treeBlock 68 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b35 : treeBlock 70 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b36 : treeBlock 72 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b37 : treeBlock 74 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b38 : treeBlock 76 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b39 : treeBlock 78 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b40 : treeBlock 80 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b41 : treeBlock 82 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b42 : treeBlock 84 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b43 : treeBlock 86 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b44 : treeBlock 88 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b45 : treeBlock 90 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b46 : treeBlock 92 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b47 : treeBlock 94 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b48 : treeBlock 96 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b49 : treeBlock 98 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b50 : treeBlock 100 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b51 : treeBlock 102 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b52 : treeBlock 104 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b53 : treeBlock 106 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b54 : treeBlock 108 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b55 : treeBlock 110 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b56 : treeBlock 112 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b57 : treeBlock 114 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b58 : treeBlock 116 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b59 : treeBlock 118 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b60 : treeBlock 120 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b61 : treeBlock 122 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b62 : treeBlock 124 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b63 : treeBlock 126 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b64 : treeBlock 128 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b65 : treeBlock 130 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b66 : treeBlock 132 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b67 : treeBlock 134 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b68 : treeBlock 136 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b69 : treeBlock 138 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b70 : treeBlock 140 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b71 : treeBlock 142 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b72 : treeBlock 144 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b73 : treeBlock 146 1 c9 = true := by decide +kernel
theorem v9ok : treeBlock 0 147 c9 = true :=
  (@jb 0 74 73 c9 (@jb 0 36 38 c9 (@jb 0 18 18 c9 (@jb 0 8 10 c9 (@jb 0 4 4 c9 (@jb 0 2 2 c9 v9b0 v9b1) (@jb 4 2 2 c9 v9b2 v9b3)) (@jb 8 4 6 c9 (@jb 8 2 2 c9 v9b4 v9b5) (@jb 12 2 4 c9 v9b6 (@jb 14 2 2 c9 v9b7 v9b8)))) (@jb 18 8 10 c9 (@jb 18 4 4 c9 (@jb 18 2 2 c9 v9b9 v9b10) (@jb 22 2 2 c9 v9b11 v9b12)) (@jb 26 4 6 c9 (@jb 26 2 2 c9 v9b13 v9b14) (@jb 30 2 4 c9 v9b15 (@jb 32 2 2 c9 v9b16 v9b17))))) (@jb 36 18 20 c9 (@jb 36 8 10 c9 (@jb 36 4 4 c9 (@jb 36 2 2 c9 v9b18 v9b19) (@jb 40 2 2 c9 v9b20 v9b21)) (@jb 44 4 6 c9 (@jb 44 2 2 c9 v9b22 v9b23) (@jb 48 2 4 c9 v9b24 (@jb 50 2 2 c9 v9b25 v9b26)))) (@jb 54 10 10 c9 (@jb 54 4 6 c9 (@jb 54 2 2 c9 v9b27 v9b28) (@jb 58 2 4 c9 v9b29 (@jb 60 2 2 c9 v9b30 v9b31))) (@jb 64 4 6 c9 (@jb 64 2 2 c9 v9b32 v9b33) (@jb 68 2 4 c9 v9b34 (@jb 70 2 2 c9 v9b35 v9b36)))))) (@jb 74 36 37 c9 (@jb 74 18 18 c9 (@jb 74 8 10 c9 (@jb 74 4 4 c9 (@jb 74 2 2 c9 v9b37 v9b38) (@jb 78 2 2 c9 v9b39 v9b40)) (@jb 82 4 6 c9 (@jb 82 2 2 c9 v9b41 v9b42) (@jb 86 2 4 c9 v9b43 (@jb 88 2 2 c9 v9b44 v9b45)))) (@jb 92 8 10 c9 (@jb 92 4 4 c9 (@jb 92 2 2 c9 v9b46 v9b47) (@jb 96 2 2 c9 v9b48 v9b49)) (@jb 100 4 6 c9 (@jb 100 2 2 c9 v9b50 v9b51) (@jb 104 2 4 c9 v9b52 (@jb 106 2 2 c9 v9b53 v9b54))))) (@jb 110 18 19 c9 (@jb 110 8 10 c9 (@jb 110 4 4 c9 (@jb 110 2 2 c9 v9b55 v9b56) (@jb 114 2 2 c9 v9b57 v9b58)) (@jb 118 4 6 c9 (@jb 118 2 2 c9 v9b59 v9b60) (@jb 122 2 4 c9 v9b61 (@jb 124 2 2 c9 v9b62 v9b63)))) (@jb 128 10 9 c9 (@jb 128 4 6 c9 (@jb 128 2 2 c9 v9b64 v9b65) (@jb 132 2 4 c9 v9b66 (@jb 134 2 2 c9 v9b67 v9b68))) (@jb 138 4 5 c9 (@jb 138 2 2 c9 v9b69 v9b70) (@jb 142 2 3 c9 v9b71 (@jb 144 2 1 c9 v9b72 v9b73)))))))
noncomputable def c8 := kwCheckNodeIn false stock maps l8 l7 emptyTbl (hints 8) 8
set_option maxRecDepth 100000 in
theorem v8b0 : treeBlock 0 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b1 : treeBlock 2 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b2 : treeBlock 4 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b3 : treeBlock 6 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b4 : treeBlock 8 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b5 : treeBlock 10 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b6 : treeBlock 12 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b7 : treeBlock 14 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b8 : treeBlock 16 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b9 : treeBlock 18 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b10 : treeBlock 20 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b11 : treeBlock 22 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b12 : treeBlock 24 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b13 : treeBlock 26 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b14 : treeBlock 28 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b15 : treeBlock 30 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b16 : treeBlock 32 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b17 : treeBlock 34 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b18 : treeBlock 36 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b19 : treeBlock 38 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b20 : treeBlock 40 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b21 : treeBlock 42 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b22 : treeBlock 44 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b23 : treeBlock 46 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b24 : treeBlock 48 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b25 : treeBlock 50 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b26 : treeBlock 52 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b27 : treeBlock 54 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b28 : treeBlock 56 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b29 : treeBlock 58 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b30 : treeBlock 60 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b31 : treeBlock 62 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b32 : treeBlock 64 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b33 : treeBlock 66 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b34 : treeBlock 68 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b35 : treeBlock 70 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b36 : treeBlock 72 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b37 : treeBlock 74 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b38 : treeBlock 76 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b39 : treeBlock 78 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b40 : treeBlock 80 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b41 : treeBlock 82 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b42 : treeBlock 84 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b43 : treeBlock 86 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b44 : treeBlock 88 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b45 : treeBlock 90 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b46 : treeBlock 92 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b47 : treeBlock 94 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b48 : treeBlock 96 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b49 : treeBlock 98 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b50 : treeBlock 100 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b51 : treeBlock 102 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b52 : treeBlock 104 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b53 : treeBlock 106 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b54 : treeBlock 108 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b55 : treeBlock 110 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b56 : treeBlock 112 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b57 : treeBlock 114 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b58 : treeBlock 116 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b59 : treeBlock 118 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b60 : treeBlock 120 2 c8 = true := by decide +kernel
theorem v8ok : treeBlock 0 122 c8 = true :=
  (@jb 0 60 62 c8 (@jb 0 30 30 c8 (@jb 0 14 16 c8 (@jb 0 6 8 c8 (@jb 0 2 4 c8 v8b0 (@jb 2 2 2 c8 v8b1 v8b2)) (@jb 6 4 4 c8 (@jb 6 2 2 c8 v8b3 v8b4) (@jb 10 2 2 c8 v8b5 v8b6))) (@jb 14 8 8 c8 (@jb 14 4 4 c8 (@jb 14 2 2 c8 v8b7 v8b8) (@jb 18 2 2 c8 v8b9 v8b10)) (@jb 22 4 4 c8 (@jb 22 2 2 c8 v8b11 v8b12) (@jb 26 2 2 c8 v8b13 v8b14)))) (@jb 30 14 16 c8 (@jb 30 6 8 c8 (@jb 30 2 4 c8 v8b15 (@jb 32 2 2 c8 v8b16 v8b17)) (@jb 36 4 4 c8 (@jb 36 2 2 c8 v8b18 v8b19) (@jb 40 2 2 c8 v8b20 v8b21))) (@jb 44 8 8 c8 (@jb 44 4 4 c8 (@jb 44 2 2 c8 v8b22 v8b23) (@jb 48 2 2 c8 v8b24 v8b25)) (@jb 52 4 4 c8 (@jb 52 2 2 c8 v8b26 v8b27) (@jb 56 2 2 c8 v8b28 v8b29))))) (@jb 60 30 32 c8 (@jb 60 14 16 c8 (@jb 60 6 8 c8 (@jb 60 2 4 c8 v8b30 (@jb 62 2 2 c8 v8b31 v8b32)) (@jb 66 4 4 c8 (@jb 66 2 2 c8 v8b33 v8b34) (@jb 70 2 2 c8 v8b35 v8b36))) (@jb 74 8 8 c8 (@jb 74 4 4 c8 (@jb 74 2 2 c8 v8b37 v8b38) (@jb 78 2 2 c8 v8b39 v8b40)) (@jb 82 4 4 c8 (@jb 82 2 2 c8 v8b41 v8b42) (@jb 86 2 2 c8 v8b43 v8b44)))) (@jb 90 16 16 c8 (@jb 90 8 8 c8 (@jb 90 4 4 c8 (@jb 90 2 2 c8 v8b45 v8b46) (@jb 94 2 2 c8 v8b47 v8b48)) (@jb 98 4 4 c8 (@jb 98 2 2 c8 v8b49 v8b50) (@jb 102 2 2 c8 v8b51 v8b52))) (@jb 106 8 8 c8 (@jb 106 4 4 c8 (@jb 106 2 2 c8 v8b53 v8b54) (@jb 110 2 2 c8 v8b55 v8b56)) (@jb 114 4 4 c8 (@jb 114 2 2 c8 v8b57 v8b58) (@jb 118 2 2 c8 v8b59 v8b60))))))
noncomputable def c7 := kwCheckNodeIn false stock maps l7 l6 emptyTbl (hints 7) 7
set_option maxRecDepth 100000 in
theorem v7b0 : treeBlock 0 2 c7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v7b1 : treeBlock 2 2 c7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v7b2 : treeBlock 4 2 c7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v7b3 : treeBlock 6 2 c7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v7b4 : treeBlock 8 2 c7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v7b5 : treeBlock 10 2 c7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v7b6 : treeBlock 12 2 c7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v7b7 : treeBlock 14 2 c7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v7b8 : treeBlock 16 2 c7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v7b9 : treeBlock 18 2 c7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v7b10 : treeBlock 20 2 c7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v7b11 : treeBlock 22 2 c7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v7b12 : treeBlock 24 2 c7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v7b13 : treeBlock 26 2 c7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v7b14 : treeBlock 28 2 c7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v7b15 : treeBlock 30 2 c7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v7b16 : treeBlock 32 2 c7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v7b17 : treeBlock 34 2 c7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v7b18 : treeBlock 36 2 c7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v7b19 : treeBlock 38 2 c7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v7b20 : treeBlock 40 2 c7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v7b21 : treeBlock 42 2 c7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v7b22 : treeBlock 44 2 c7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v7b23 : treeBlock 46 2 c7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v7b24 : treeBlock 48 2 c7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v7b25 : treeBlock 50 2 c7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v7b26 : treeBlock 52 2 c7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v7b27 : treeBlock 54 2 c7 = true := by decide +kernel
theorem v7ok : treeBlock 0 56 c7 = true :=
  (@jb 0 28 28 c7 (@jb 0 14 14 c7 (@jb 0 6 8 c7 (@jb 0 2 4 c7 v7b0 (@jb 2 2 2 c7 v7b1 v7b2)) (@jb 6 4 4 c7 (@jb 6 2 2 c7 v7b3 v7b4) (@jb 10 2 2 c7 v7b5 v7b6))) (@jb 14 6 8 c7 (@jb 14 2 4 c7 v7b7 (@jb 16 2 2 c7 v7b8 v7b9)) (@jb 20 4 4 c7 (@jb 20 2 2 c7 v7b10 v7b11) (@jb 24 2 2 c7 v7b12 v7b13)))) (@jb 28 14 14 c7 (@jb 28 6 8 c7 (@jb 28 2 4 c7 v7b14 (@jb 30 2 2 c7 v7b15 v7b16)) (@jb 34 4 4 c7 (@jb 34 2 2 c7 v7b17 v7b18) (@jb 38 2 2 c7 v7b19 v7b20))) (@jb 42 6 8 c7 (@jb 42 2 4 c7 v7b21 (@jb 44 2 2 c7 v7b22 v7b23)) (@jb 48 4 4 c7 (@jb 48 2 2 c7 v7b24 v7b25) (@jb 52 2 2 c7 v7b26 v7b27)))))
noncomputable def c6 := kwCheckNodeIn false stock maps l6 l5 emptyTbl (hints 6) 6
set_option maxRecDepth 100000 in
theorem v6b0 : treeBlock 0 2 c6 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v6b1 : treeBlock 2 2 c6 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v6b2 : treeBlock 4 2 c6 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v6b3 : treeBlock 6 2 c6 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v6b4 : treeBlock 8 2 c6 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v6b5 : treeBlock 10 2 c6 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v6b6 : treeBlock 12 2 c6 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v6b7 : treeBlock 14 2 c6 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v6b8 : treeBlock 16 2 c6 = true := by decide +kernel
theorem v6ok : treeBlock 0 18 c6 = true :=
  (@jb 0 8 10 c6 (@jb 0 4 4 c6 (@jb 0 2 2 c6 v6b0 v6b1) (@jb 4 2 2 c6 v6b2 v6b3)) (@jb 8 4 6 c6 (@jb 8 2 2 c6 v6b4 v6b5) (@jb 12 2 4 c6 v6b6 (@jb 14 2 2 c6 v6b7 v6b8))))
noncomputable def c5 := kwCheckNodeIn false stock maps l5 emptyTbl emptyTbl (hints 5) 5
set_option maxRecDepth 100000 in
theorem v5b0 : treeBlock 0 2 c5 = true := by decide +kernel
theorem v5ok : treeBlock 0 2 c5 = true :=
  v5b0
theorem certified : ∀ f ≤ 12, treeBlock 0 (kwTableSize (levels f)) (kwCheckNode false stock maps levels (fun _ => emptyTbl) hints f) = true := by
  intro f hf
  interval_cases f
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact v5ok
  · exact v6ok
  · exact v7ok
  · exact v8ok
  · exact v9ok
  · exact v10ok
  · exact v11ok
  · exact v12ok
set_option maxRecDepth 100000 in
theorem result : MonoLower 281474976710655 raw 16777215 13 := by
  apply lowerKW (budget := 12) (roots := raw) (stock := stock) (maps := maps) (levels := levels) (memo := fun _ => emptyTbl) (hints := hints) autos _ _ _ _ _ rtok certified (by intros; rfl)
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
end A
namespace B
def raw : List Nat := [281406324334599,1006632968,0,1073742064,15032386304,51539614720,281408488604688,21491605545,8724154434,1375736064,34896609924,0]
def stock : List Nat := [1006632968,1073742064,1375736064,8724154434,15032386304,21491605545,34896609924,51539614720,281406324334599,281408488604688]
def maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 48 → Fin 48)) := []
theorem autos : ∀ f ∈ maps, KWAuto 16777215 stock f := by simp [maps]
def d12 : Nat := (blob [0xf000003c000008,0x5200110000004000,0x2080008420000,0xe029000380000300,0x20000284000500ff,0xc00001c000008,0x410fff003ffe007,0xfff08500])
def p12 (i : Nat) : Nat :=
  match i / 8 with
  | _ => 0x123456789a
def l12 : Tbl := (1,10,fun i => unpackKW d12 4 10 (unpack (p12 i) 40 (i % 8)))
def d11 : Nat := (blob [0xf000003c000008,0x5200110000004000,0x520011f00000,0x84200007c0000f8,0x8000030000020800,0x388000b420003,0x284000500ffe029,0x1c0000082000,0xc20001e84000c,0xe00ffff003ffe007,0x43ffe0f7fff03fff,0xfff053fff107fff0,0x710fff085000410,0xfff38500])
def p11 (i : Nat) : Nat :=
  match i / 8 with
  | 0 => (blob [0xd88022198e952df1,0x2a5b640088663a58,0x8684a96d88022199,0x8022218e952db108,0x5b620088c74a9708,0x63a54b6c42431d2a,0x10ca])
  | _ => 0x4331d2a5b5d1
def l11 : Tbl := (9,10,fun i => unpackKW d11 5 10 (unpack (p11 i) 50 (i % 8)))
def d10 : Nat := (blob [0xf000003c000008,0x5200110000004000,0x520011f00000,0x11f800007c0000f8,0x800084200007e00,0x3800003000002,0xe029000388000b42,0x20000284000500ff,0xc00001c000008,0x1ef4000c20001e84,0x3ffe007000c6000,0xfff03fffe00ffff0,0xf107fff043ffe0f7,0x53fff1f7fff053ff,0xfff07ffff10ffff0,0x710fff085000410,0xfff38500])
def p10 (i : Nat) : Nat :=
  match i / 8 with
  | 0 => (blob [0x1a802219d0a6b9f5,0x4d7d80008867429b,0x86952d91a802219d,0x80221a54d7d40008,0x63ea008887429afa,0x852d929d4222254b,0x88e])
  | 1 => (blob [0x5000223a14b64ea0,0x6c95400088e85365,0xe852d8f9d4224a9,0x243a14b64ea009,0x7d800090e8535f50,0xa5b1f5000243a96c,0x912])
  | _ => (blob [0xfa804329d0a6bea0,0x6c7c2c010ca952d8,0x4e852d92a80433a9,0x80474296c952a011,0x63ea0214e852d8fa,0xa5b1f0a80863a14b,0x21d0])
def l10 : Tbl := (24,10,fun i => unpackKW d10 5 10 (unpack (p10 i) 50 (i % 8)))
def d9 : Nat := (blob [0xf000003c000008,0x5200110000004000,0x520011f00000,0x11f800007c0000f8,0x800084200007e00,0x3800003000002,0xe029000388000b42,0x20000284000500ff,0xc00001c000008,0x1ef4000c20001e84,0x72001ff4000c6000,0xfff003ffe007000c,0xe0f7fff03fffe00f,0x53fff107fff043ff,0xfff053fff1f7fff0,0xf1fffff07ffff10f,0x85000410fff07fff,0xfff385000710fff0])
def p9 (i : Nat) : Nat :=
  match i / 8 with
  | 0 => (blob [0xd95c0110d2a6ba17,0x444a9b0b80221a54,0xe97088e8535d3b84,0xa14da5c0111d0a6c,0x44952d93a5c223,0x892a5b297])
  | 1 => (blob [0xd74ae11254d9dc00,0x87429ae85c233a14,0x297090e8535f0b84,0xa14da5c0121d0a6c,0x48752d90a60243,0x90ea5b298])
  | 2 => (blob [0xc852e121d4d86000,0x8952d94b80244a96,0x2e00912a6c2e0004,0xa14d9dc021952a6c,0xb88a952d93b80453,0x11d0a5b295])
  | 3 => (blob [0xd85c023a14b652d7,0xa952d90b80853a14,0x300218e853617010,0xa96c85c0431d4b64,0xb90e852d91a5c864,0x21d0a5b296])
  | _ => 0x43a96c84700
def l9 : Tbl := (33,9,fun i => unpackKW d9 5 9 (unpack (p9 i) 45 (i % 8)))
def d8 : Nat := (blob [0xf000003c000008,0x5200110000004000,0x520011f00000,0x11f800007c0000f8,0x800084200007e00,0x3800003000002,0xe029000388000b42,0x20000284000500ff,0xc00001c000008,0x1ef4000c20001e84,0x72001ff4000c6000,0xfff003ffe007000c,0xe0f7fff03fffe00f,0x53fff107fff043ff,0xfff053fff1f7fff0,0x410fff07ffff1ff,0x85000710fff08500,0xfff3])
def p8 (i : Nat) : Nat :=
  match i / 8 with
  | 0 => (blob [0xa6ce960892a6ba76,0x560892a6d2c00892,0xea6be1708d2a6ba,0xd2e0090ea6c29709,0x912a6ba16090ea6])
  | 1 => (blob [0xa6c2960912a6be16,0x960912a6d2c00912,0xd0a6be9609d0a6ba,0xc2c01152a6cec009,0x218ea6c2e02152a6])
  | _ => (blob [0xb646972192a6c2c0,0x21d4b652b721d4])
def l8 : Tbl := (19,8,fun i => unpackKW d8 5 8 (unpack (p8 i) 40 (i % 8)))
def d7 : Nat := (blob [0x84200003c000008,0x88000b4200020800,0x500ffe0290003,0x1ef4000c20001e84,0x72001ff4000c6000,0xfff053fff1f7000c,0x710fff085000410,0xfff38500])
def p7 (i : Nat) : Nat :=
  match i / 8 with
  | _ => (blob [0x891345689124578a,0x13457])
def l7 : Tbl := (3,7,fun i => unpackKW d7 4 7 (unpack (p7 i) 28 (i % 8)))
def levels : Nat → Tbl
  | 12 => l12
  | 11 => l11
  | 10 => l10
  | 9 => l9
  | 8 => l8
  | 7 => l7
  | _ => emptyTbl
def hp12 (i : Nat) : Nat × Nat × Nat :=
  match i / 8 with
  | _ => (0x90,4,(blob [0xc1130c1540518067,0x14423d14ed039a0d]))
def h12 (i t : Nat) : Nat :=
  let (offsets, ob, data) := hp12 i
  let j := i % 8
  let lo := unpack offsets ob j
  miniHint data 4 14 32 lo (unpack offsets ob (j+1) - lo) t
def hp11 (i : Nat) : Nat × Nat × Nat :=
  match i / 8 with
  | 0 => (0x2995e61438b0c0,6,(blob [0xd01a07a20dc08983,0xa121c02610152828,0x482051c8208bc496,0x2a6051e0344ae91,0x300952f145a8ca42,0xc500d33d106e144c,0xb7396a82ba852242,0xaeb948d0b1e0358,0x4404a9f8e2dd65ab,0x1d93372026]))
  | _ => (0x8,2,0x13c90097)
def h11 (i t : Nat) : Nat :=
  let (offsets, ob, data) := hp11 i
  let j := i % 8
  let lo := unpack offsets ob j
  miniHint data 5 15 32 lo (unpack offsets ob (j+1) - lo) t
def hp10 (i : Nat) : Nat × Nat × Nat :=
  match i / 8 with
  | 0 => (0x1abd20a41c80,5,(blob [0x3d033b091300050a,0x5102f0521891301,0x51301942f072901,0x2308214117c00542,0x2f05218a13020119,0xb062f072902011a,0x2b172904]))
  | 1 => (0x237da5103080c0,6,(blob [0x1952b9829050b07,0x21c4214517c30b08,0x21c621471d080196,0x4f0e2b1e290c0b11,0x3f0f2b9f290d0b12,0x214d17cb0b13019b,0x1d10019c311021cc,0x19d21ce214f1fa0,0x21d121521d13]))
  | _ => (0x117b14939860,5,(blob [0x11a2d1513140119,0xb1601202d162914,0x29190b1a1f572915,0x1f5e3f1c291b0b1d,0x3d20]))
def h10 (i t : Nat) : Nat :=
  let (offsets, ob, data) := hp10 i
  let j := i % 8
  let lo := unpack offsets ob j
  miniHint data 6 16 32 lo (unpack offsets ob (j+1) - lo) t
def hp9 (i : Nat) : Nat × Nat × Nat :=
  match i / 8 with
  | 0 => (0xfedba8530,4,(blob [0x217865e00b418287,0x8023042f1c047118,0xbcb0b041604b4585,0x3a087408]))
  | 1 => (0x14941ab41880,5,(blob [0x317c22e883f000cd,0x882d16161cb45858,0xf850b127e10b4605,0x8e85310c2f302c51,0x1fa43a187c8]))
  | 2 => (0xeedca6540,4,(blob [0x917ca2e983f200cf,0xaa0fd003407450e8,0x58d211a02385f48b,0x7468]))
  | 3 => (0x876542100,4,(blob [0xf311e1640747058e,0x3d247a447480e8]))
  | _ => (0x2,1,0xab1)
def h9 (i t : Nat) : Nat :=
  let (offsets, ob, data) := hp9 i
  let j := i % 8
  let lo := unpack offsets ob j
  miniHint data 5 15 32 lo (unpack offsets ob (j+1) - lo) t
def hp8 (i : Nat) : Nat × Nat × Nat :=
  match i / 8 with
  | 0 => (0x6b23448,3,(blob [0x10f82102110f9211,0x21]))
  | 1 => (0x5b6b448,3,0x2f00520510fa212)
  | _ => (0x0,1,0x0)
def h8 (i t : Nat) : Nat :=
  let (offsets, ob, data) := hp8 i
  let j := i % 8
  let lo := unpack offsets ob j
  miniHint data 2 12 32 lo (unpack offsets ob (j+1) - lo) t
def hints : Nat → Nat → Nat → Nat
  | 12 => h12
  | 11 => h11
  | 10 => h10
  | 9 => h9
  | 8 => h8
  | _ => fun _ _ => 0
end B
namespace B
noncomputable def rootC (t : Nat) := kwClosed maps (levels 12) emptyTbl (rootState stock 12 t)
set_option maxRecDepth 100000 in
theorem rtb0 : treeBlock 0 128 rootC = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rtb1 : treeBlock 128 128 rootC = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rtb2 : treeBlock 256 128 rootC = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rtb3 : treeBlock 384 128 rootC = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rtb4 : treeBlock 512 128 rootC = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rtb5 : treeBlock 640 128 rootC = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rtb6 : treeBlock 768 128 rootC = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rtb7 : treeBlock 896 128 rootC = true := by decide +kernel
theorem rtok : treeBlock 0 1024 rootC = true :=
  (@jb 0 512 512 rootC (@jb 0 256 256 rootC (@jb 0 128 128 rootC rtb0 rtb1) (@jb 256 128 128 rootC rtb2 rtb3)) (@jb 512 256 256 rootC (@jb 512 128 128 rootC rtb4 rtb5) (@jb 768 128 128 rootC rtb6 rtb7)))
noncomputable def c12 := kwCheckNodeIn false stock maps l12 l11 emptyTbl (hints 12) 12
set_option maxRecDepth 100000 in
theorem v12b0 : treeBlock 0 1 c12 = true := by decide +kernel
theorem v12ok : treeBlock 0 1 c12 = true :=
  v12b0
noncomputable def c11 := kwCheckNodeIn false stock maps l11 l10 emptyTbl (hints 11) 11
set_option maxRecDepth 100000 in
theorem v11b0 : treeBlock 0 2 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b1 : treeBlock 2 2 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b2 : treeBlock 4 2 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b3 : treeBlock 6 2 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b4 : treeBlock 8 1 c11 = true := by decide +kernel
theorem v11ok : treeBlock 0 9 c11 = true :=
  (@jb 0 4 5 c11 (@jb 0 2 2 c11 v11b0 v11b1) (@jb 4 2 3 c11 v11b2 (@jb 6 2 1 c11 v11b3 v11b4)))
noncomputable def c10 := kwCheckNodeIn false stock maps l10 l9 emptyTbl (hints 10) 10
set_option maxRecDepth 100000 in
theorem v10b0 : treeBlock 0 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b1 : treeBlock 2 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b2 : treeBlock 4 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b3 : treeBlock 6 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b4 : treeBlock 8 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b5 : treeBlock 10 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b6 : treeBlock 12 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b7 : treeBlock 14 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b8 : treeBlock 16 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b9 : treeBlock 18 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b10 : treeBlock 20 2 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b11 : treeBlock 22 2 c10 = true := by decide +kernel
theorem v10ok : treeBlock 0 24 c10 = true :=
  (@jb 0 12 12 c10 (@jb 0 6 6 c10 (@jb 0 2 4 c10 v10b0 (@jb 2 2 2 c10 v10b1 v10b2)) (@jb 6 2 4 c10 v10b3 (@jb 8 2 2 c10 v10b4 v10b5))) (@jb 12 6 6 c10 (@jb 12 2 4 c10 v10b6 (@jb 14 2 2 c10 v10b7 v10b8)) (@jb 18 2 4 c10 v10b9 (@jb 20 2 2 c10 v10b10 v10b11))))
noncomputable def c9 := kwCheckNodeIn false stock maps l9 l8 emptyTbl (hints 9) 9
set_option maxRecDepth 100000 in
theorem v9b0 : treeBlock 0 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b1 : treeBlock 2 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b2 : treeBlock 4 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b3 : treeBlock 6 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b4 : treeBlock 8 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b5 : treeBlock 10 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b6 : treeBlock 12 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b7 : treeBlock 14 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b8 : treeBlock 16 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b9 : treeBlock 18 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b10 : treeBlock 20 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b11 : treeBlock 22 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b12 : treeBlock 24 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b13 : treeBlock 26 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b14 : treeBlock 28 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b15 : treeBlock 30 2 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b16 : treeBlock 32 1 c9 = true := by decide +kernel
theorem v9ok : treeBlock 0 33 c9 = true :=
  (@jb 0 16 17 c9 (@jb 0 8 8 c9 (@jb 0 4 4 c9 (@jb 0 2 2 c9 v9b0 v9b1) (@jb 4 2 2 c9 v9b2 v9b3)) (@jb 8 4 4 c9 (@jb 8 2 2 c9 v9b4 v9b5) (@jb 12 2 2 c9 v9b6 v9b7))) (@jb 16 8 9 c9 (@jb 16 4 4 c9 (@jb 16 2 2 c9 v9b8 v9b9) (@jb 20 2 2 c9 v9b10 v9b11)) (@jb 24 4 5 c9 (@jb 24 2 2 c9 v9b12 v9b13) (@jb 28 2 3 c9 v9b14 (@jb 30 2 1 c9 v9b15 v9b16)))))
noncomputable def c8 := kwCheckNodeIn false stock maps l8 l7 emptyTbl (hints 8) 8
set_option maxRecDepth 100000 in
theorem v8b0 : treeBlock 0 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b1 : treeBlock 2 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b2 : treeBlock 4 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b3 : treeBlock 6 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b4 : treeBlock 8 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b5 : treeBlock 10 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b6 : treeBlock 12 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b7 : treeBlock 14 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b8 : treeBlock 16 2 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b9 : treeBlock 18 1 c8 = true := by decide +kernel
theorem v8ok : treeBlock 0 19 c8 = true :=
  (@jb 0 10 9 c8 (@jb 0 4 6 c8 (@jb 0 2 2 c8 v8b0 v8b1) (@jb 4 2 4 c8 v8b2 (@jb 6 2 2 c8 v8b3 v8b4))) (@jb 10 4 5 c8 (@jb 10 2 2 c8 v8b5 v8b6) (@jb 14 2 3 c8 v8b7 (@jb 16 2 1 c8 v8b8 v8b9))))
noncomputable def c7 := kwCheckNodeIn false stock maps l7 emptyTbl emptyTbl (hints 7) 7
set_option maxRecDepth 100000 in
theorem v7b0 : treeBlock 0 2 c7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v7b1 : treeBlock 2 1 c7 = true := by decide +kernel
theorem v7ok : treeBlock 0 3 c7 = true :=
  (@jb 0 2 1 c7 v7b0 v7b1)
theorem certified : ∀ f ≤ 12, treeBlock 0 (kwTableSize (levels f)) (kwCheckNode false stock maps levels (fun _ => emptyTbl) hints f) = true := by
  intro f hf
  interval_cases f
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact v7ok
  · exact v8ok
  · exact v9ok
  · exact v10ok
  · exact v11ok
  · exact v12ok
set_option maxRecDepth 100000 in
theorem result : MonoLower 281474976710655 raw 16777215 13 := by
  apply lowerKW (budget := 12) (roots := raw) (stock := stock) (maps := maps) (levels := levels) (memo := fun _ => emptyTbl) (hints := hints) autos _ _ _ _ _ rtok certified (by intros; rfl)
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
end B
namespace D
def raw : List Nat := [246290738806791,4160749576,64424509488,206158431168,4123168607232,30786325606400,246569928495168,4947819069593,1108370006274,86469788672,8831526504964,19930862845984]
def stock : List Nat := [4160749576,64424509488,86469788672,206158431168,1108370006274,4123168607232,4947819069593,8831526504964,19930862845984,30786325606400,246290738806791,246569928495168]
def maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 48 → Fin 48)) := []
theorem autos : ∀ f ∈ maps, KWAuto 16777215 stock f := by simp [maps]
def d15 : Nat := (blob [0x300000f8000008,0x22004400000f0000,0x30000003c00014,0xc00010210002102,0xff809903c00000,0x80840000a040480,0x7000122084000020,0x7ff80071c000000,0xe04109001040e000])
def p15 (i : Nat) : Nat :=
  match i / 8 with
  | _ => 0x123456789abc
def l15 : Tbl := (1,12,fun i => unpackKW d15 4 12 (unpack (p15 i) 48 (i % 8)))
def d14 : Nat := (blob [0x300000f8000008,0x22004400000f0000,0x14fa0044080014,0x3c0001f22004430,0x220047c000300000,0x102100021020034,0x21320102f800210a,0xc00010f1000,0x3c210002d0203c0,0x8c99048000ff8099,0x40000a0407c000ff,0x808f8000a0c0808,0x20080f40000a34,0x840003e012208400,0x13e084000c201230,0x700016a084ff80b9,0x40007a041c000000,0x1c8000fff0991c08,0x80071e2084007020,0x27ffc407e00007ff,0xe04109001040e014,0x1048e0410fff9047,0x9001070e041f900,0xe3c109001c40e04f,0xf22087ff8027])
def p14 (i : Nat) : Nat :=
  match i / 8 with
  | 0 => (blob [0x20c620b34f496740,0xc620b34f51669c04,0x20b34f55669c0420,0xb34f59969c0420c6,0x4f59c8400420c620,0x65a7000420c620b3,0xa7000420c620b34f,0x420c620b3525d,0x420c620b3d261a7])
  | 1 => (blob [0x20c620d3d259a800,0xc620d3d459a70004,0x20e3d259a7000420,0xd3d259a7000420c6,0xd359a7000420c630,0x59b7000420c82cd3,0xa7000421882cd3d2,0xc00421c82cd3d259,0x431882cd3d259a7])
  | _ => (blob [0x31882cd45259a700,0x8a2cd3d259a70004,0x2cd3d259a7000431,0xd3d049669c045188,0xd259a7800831882c,0x59a7000831882cd3,0xa7000831882cd412,0x831892cd3d259,0x841882cd3d259a7])
def l14 : Tbl := (24,12,fun i => unpackKW d14 6 12 (unpack (p14 i) 72 (i % 8)))
def d13 : Nat := (blob [0x300000f8000008,0x22004400000f0000,0x14fa0044080014,0x3c0001f22004430,0x220047c000300000,0x34fa0047c80034,0x210a010210002102,0x100021320102f800,0x10ff800213a010f,0x2d0203c000000c00,0x22004fc003c21000,0x48000ff809903f4,0xad9b07c000ff8c99,0x40000a0407c210ff,0x808f8000a0c0808,0x4fc4080f40000a34,0xf8002b0e083c6200,0x90f50002b36090a,0x3e0122084000020,0xfc0003e812308400,0x13e084000c201230,0x8cb916a084ff80b9,0x700017e084ff,0x1c0840007a041c00,0xf0991c34220077c0,0x40fffa9d1c8000ff,0x1e20840070201c88,0xf0b91e30840073e0,0xfffc991ea084ff,0xe00007ff80071fc0,0xc40fe01427ffc407,0x27ffc7c7e014ffff,0xe04109001040e034,0x1048e0410fff9047,0x9001070e041f900,0xe04ff9001078e04f,0x3d42e3c109001c40,0x27ffcc07e3c31900,0xe7c109ff9cd9e3d4,0x1a4ce81c67ffce07,0x49001a74e849f900,0xf22087ff8027e84f,0xf027f220ffff802f,0xfe2087ff])
def p13 (i : Nat) : Nat :=
  match i / 8 with
  | 0 => (blob [0x20c624d41371fb40,0xc624d4137ece3a04,0x24d419823a2c0420,0xd41d828b000420c6,0xd98a3a2c0420c624,0x8a7a2c0420c624d4,0xd0000420c624d4d9,0x420c624d4d98a,0x420c624d4dc8a8b])
  | 1 => (blob [0x20c624d4e29a8b00,0xc62504d97e8c7404,0x2504dc7ed0000420,0x4dd7e8c400420c6,0xdfc780000420c625,0xa310000420c62504,0x7a2c0420c6250660,0x420c62514d97e,0x420c62514de7e8b])
  | 2 => (blob [0x20c62514df928b00,0xc62514e4a2c00004,0x253722a2c0000420,0x49365fa2c0420c6,0xd97e8c800420c639,0x7e8b000420c63904,0xc0000420c63904dd,0x2c0420c6390660a2,0x420c93504da7e5a])
  | 3 => (blob [0x21893504d97e9b33,0x893504d97e9b3504,0x3504dc7e9b000421,0x4dd7e9b00042189,0xdf929b0004218935,0xa6c0000421893504,0xc000042189350660,0x42189353662a6,0x4218945365fa6c0])
  | 4 => (blob [0x218e41365fa6c000,0xc934f41365fa2c04,0x3504d665fa2c0421,0x4d97e1a2c0421c9,0xd97ebb000421c935,0x7e8b000421c93504,0x8b000421c93504dc,0x421c93504dd7e,0x421c93504df928b])
  | 5 => (blob [0x21c9350660a2c000,0xc9353662a2c00004,0x41365fa310000421,0x365fa2c0000421c9,0x5fa2c0000421c945,0x7e8bf70421ce4136,0xf0000431893504d9,0x43189353662a2,0x4318945565fa2c0])
  | 6 => (blob [0x318b3504d865fa2c,0x8b353662a2c00004,0x41365fa2f0000431,0x4d97ed00004318e,0xdc7e8b0004518935,0x928b000451893504,0xc0000451893504df,0x451893504e4a2,0x45189353662a2c0])
  | 7 => (blob [0x518941371fa2c000,0x8945365fa2c00004,0x41365fa6f0000451,0x4d97e8bb604624d,0xdc7e8b8008318935,0xb38e400831893504,0x8b000831893504df,0x8318935051f92,0x83189350524a2c0])
  | 8 => (blob [0x3189353662a2e000,0x8941371fa2e00008,0x45465fa2c0000831,0x4d765fa2c083189,0xdc7e8b0008318a35,0xa2c00008318a3504,0xc00008318a353662,0x8318a41371fa2,0x8324d41369b7e8b])
  | 9 => (blob [0x41893504d97ed000,0x893504dc7e8b0008,0x3504df928b000841,0x3662a2c000084189,0x5fa2c00008418935,0xa6ab000841894536,0xe00008624d41365f,0x8624d41365fa6,0x872093504d97e8b])
  | 10 => (blob [0x624d41365fa2fc00,0x8d41365fa2f0000c,0x3504d97e8b000c62,0x365fa2e0000c62cc,0x5fa2f0000c62cd41,0xa2c00010624d4136,0xc00010624d41565f,0x1062cd41365fa2,0x14624d41365fa2e0])
  | _ => (blob [0x624d41465fa2c000,0x8d41365fa2c00014,0x1462])
def l13 : Tbl := (90,12,fun i => unpackKW d13 6 12 (unpack (p13 i) 72 (i % 8)))
def d12 : Nat := (blob [0x300000f8000008,0x22004400000f0000,0x14fa0044080014,0x3c0001f22004430,0x220047c000300000,0x34fa0047c80034,0x210a010210002102,0x100021320102f800,0x10ff800213a010f,0x2d0203c000000c00,0x22004fc003c21000,0x3f632006fc203f4,0x8c99048000ff8099,0x10ffad9b07c000ff,0x80840000a0407c2,0xa340808f8000a0c,0x62004fc4080f4000,0x90f50002b36083c,0x3e8122084000020,0x84000c201230fc00,0x16a084ff80b913e0,0x700017e084ff8cb9,0x40007a041c000000,0x1c34220077c01c08,0xf0991c3c62007fc4,0x40fffa9d1c8000ff,0x1e20840070201c88,0xf0b91e30840073e0,0xfffc991ea084ff,0x1fca50007f061fc0,0xc407e00007ff8007,0xffffc40fe01427ff,0xe03427ffc7c7e014,0x1040e034ffffc7cf,0xfff9047e0410900,0xe041f9001048e041,0x1078e04f09001070,0x9001c40e04ff900,0xe3c319003d42e3c1,0xcfc7e3d427ffcc07,0x9ff9cd9e3f427ff,0xe81c67ffce07e7c1,0x1a74e83c67ffcfc7,0x87ff8027e84f4900,0xf220ffff802ff220,0xfe2087fff027])
def p12 (i : Nat) : Nat :=
  match i / 8 with
  | 0 => (blob [0x20c624d51b8af000,0xc624d5229af00004,0x24d5239a9b800420,0xd5269e9b800420c6,0x1f8e9b800420c624,0x8e9cc00420c624d7,0x3dc00420c625165f,0x420c625165fa7,0x420c625171fa730])
  | 1 => (blob [0x20c62546e2bc0000,0xc625475e9e9b8004,0x3914d97e9b800420,0x151c7a9d000420c6,0x5f8e9b800420c639,0xa29b800420c63916,0x40000420c639165f,0x420c639165fa7,0x420c639171fa6e0])
  | 2 => (blob [0x20c639351c7a9b80,0xc64535197a9d0004,0x35165f8eab800420,0x171faae000042189,0x628eab8004218935,0x9eab800421893546,0xee00042189354662,0x42189354662aa,0x421893546e2aae0])
  | 3 => (blob [0x21893548a6aae000,0x8949465e9eab8004,0x49475eaae0000421,0x47a4aae000042189,0x197aab8004218949,0xab400004218e4535,0xe00004218e45465e,0x4218e45471eaa,0x4218e4597eab800])
  | 4 => (blob [0x21c934f5198a9b80,0xc93515197acbb604,0x3515197acbb90421,0x151b7acb800421c9,0x1c7acb800421c935,0x92cb800421c93515,0x9b800421c935151e,0x800421c935165f86,0x421c935165f8e9b])
  | 5 => (blob [0x21c935165fb2e000,0xc935171fa6e00004,0x3545d98a9b800421,0x46628e9b800421c9,0x629e9b800421c935,0xb2e0000421c93546,0xe0000421c9354662,0x421c93546e2a6,0x421c93548a6a6e0])
  | 6 => (blob [0x21c945465ea73dc0,0xc945465eb3300004,0x45471ea730000421,0x97e9cc00000421c9,0x5e829b800421c945,0x9e9b800421c94946,0xe0000421c949465e,0x421c949465eb2,0x421c949475ea6e0])
  | 7 => (blob [0x21c94947a4a6e000,0xce4115197a9b8004,0x4535197a9b800421,0x465ea740000421ce,0x5eb2e0000421ce45,0xa6e0000421ce4546,0x421ce45471e,0x800421ce4597e9b8,0x4224d3d15197acb])
  | 8 => (blob [0x224d4545d97acb80,0x4d45465e82cb8004,0x3546628e9c400422,0x46629e9c40043189,0xa6a7100004318935,0x9e9b800431893548,0xe00004318949665e,0x8004318949675ea6,0x4318b3546629e9b])
  | 9 => (blob [0x318b3548a6a6e000,0x8935151b7af00004,0x3546629e9b800451,0x4662bc0000045189,0xe2a6e00004518935,0xa6e0000451893546,0x451893548a6,0x800451894546debc,0x4518949465e9e9b])
  | 10 => (blob [0x518949475ea6e000,0x894947a4a6e00004,0x494929b800000451,0xb8a9b80000045189,0x5eab1d4004518951,0xab1e0004624d4546,0x4624d45465e,0x4624d5198aac4,0x463915197aac400])
  | 11 => (blob [0x318935151ebbcf40,0x893546628e9c0008,0x3546629e9c000831,0x46e2a70000083189,0xa6a7000008318935,0xefc0000831893548,0x9b800831894547b3,0x8318949565e9e,0x831894957a4a6e0])
  | 12 => (blob [0x3189495929b80000,0x8951b8a9c0000008,0x3546629e9b800831,0x46e2a6e00008318a,0xa9b8000008318a35,0x969b8008318a51b8,0xf00008324d45469e,0x8008418935151b7a,0x841893546629e9b])
  | 13 => (blob [0x4189354662bc0000,0x893546e2a6e00008,0x3548a6a6e0000841,0x465e9e9b80084189,0x5ea6e00008418949,0xa6e0000841894947,0xd400841894947a4,0x8624d45465eab,0x8624d45465eab0e])
  | 14 => (blob [0x624d4546deaabb80,0x4d4546deab000008,0x45471eaabb800862,0x47a4aabb8008624d,0xaaaee00008624d45,0xc0000008624d5198,0xe00008624d5198aa,0x800862525197aaae,0x8720935151b7a9b])
  | 15 => (blob [0x720935151c7a9b80,0x935151e929b8008,0x35165fa6e0000872,0x4662a6e000087209,0x5ea7300008720935,0xa6e0000872094546,0xe00008720949465e,0x8008720e45465ea6,0x8724d45465eb2db])
  | 16 => (blob [0x824d3d15197a9b80,0x4d45465e829b8008,0x45465eb2e0000882,0x465ea72e8008824d,0xa9c400000c624d45,0xc000000c628d5198,0x9b800c62cd5198a9,0xc630d4546197a,0xc63915197a9c720])
  | 17 => (blob [0x624d5198a9c40000,0x525997a9b8000010,0x5198a9b800001062,0x46dea700001062cd,0xa4a6e00014624d45,0xb8000014624d4557,0x14624d455929,0x14624d5198a9c0,0x14625151b7a9c000])
  | _ => (blob [0x62525597a9b80000,0x8d4546dea6e00014,0x5198a9b800001462,0xb7a9b8000014628d,0xaaaf100014629151,0xc720001893515197,0x1893515197aa])
def l12 : Tbl := (150,12,fun i => unpackKW d12 6 12 (unpack (p12 i) 72 (i % 8)))
def d11 : Nat := (blob [0x300000f8000008,0x22004400000f0000,0x14fa0044080014,0x3c0001f22004430,0x220047c000300000,0x34fa0047c80034,0x210a010210002102,0x100021320102f800,0x3c000000c00010f,0x4fc003c210002d02,0x32006fc203f42200,0x48000ff809903f6,0xad9b07c000ff8c99,0x40000a0407c210ff,0x808f8000a0c0808,0x4fc4080f40000a34,0x84000020083c6200,0x13e084000c201220,0x8cb916a084ff80b9,0x700017e084ff,0x1c0840007a041c00,0x7fc41c34220077c0,0xfff0991c3c6200,0x1c8840fffa9d1c80,0xf0b91e2084007020,0xfffc991ea084ff,0x1fca50007f061fc0,0x80071fca50ffff9f,0x27ffc407e00007ff,0xe014ffffc40fe014,0xc7cfe03427ffc7c7,0x9001040e034ffff,0xe0410fff9047e041,0x1070e041f9001048,0xf9001078e04f0900,0xe3c109001c40e04f,0x9cd9e3c319003d42,0x67ffce07e7c109ff,0xe83c67ffcfc7e81c])
def p11 (i : Nat) : Nat :=
  match i / 8 with
  | 0 => (blob [0x10831895dc826c32,0x420c62597209b000,0x8318d4177209b10,0x20c63505dc966ac1,0x8318d4197249ab04,0xc635065c9b10010,0x318d4977209ab042,0xc635265c9ab00108,0x420])
  | 1 => (blob [0x108318d65c826ac0,0x420c64125dc9b100,0x831905dc926c400,0x20c649365b9b1001,0x8624c4df8a7af304,0x1893138229eb0010,0x624c5df827af3042,0x893197209eb00108,0x421])
  | 2 => (blob [0x1086350497727ac0,0x4218d41365b9f100,0x863505dc827ac00,0x218d4177249eb001,0x863505dc9f100004,0x18d419727ac00010,0x63524d96e7ac0042,0x904935db9f100108,0x421])
  | 3 => (blob [0x108724c3937e29ab,0x421c93105dc829ac,0x8724c4177a09ab0,0x21c931065c7a6ac1,0x8724c419729ac004,0x1c931359f8a6ac10,0x724c4d77e0a6b042,0xc93135df8e9ac108,0x421])
  | 4 => (blob [0x108724c4d77e9af4,0x421c931361fa6b00,0x8724c4df8a9ac00,0x21c93138229ab001,0x8724c5977e09ab04,0x1c93197209ab0010,0x724e4d77e39ab042,0xc941365ba7000108,0x421])
  | 5 => (blob [0x10872505dc7a6c00,0x421c94177209b000,0x872505dc9b0c800,0x21c9417729c00001,0x8725065c9b000004,0x1c94535db8e9ac10,0x72514d77639ab042,0xc945369b766ac108,0x421])
  | 6 => (blob [0x10872514da6e9ac0,0x421c94536e1a6b00,0x8734f41365b9ab0,0x21cd3d05dc9ab001,0x873504935dba6b04,0x1cd4125dc9ab0010,0x73504d76e9c40042,0xcd41365b9b100108,0x421])
  | 7 => (blob [0x10873504d96e9ac0,0x421cd41771e9ab00,0x873505dc826ac00,0x21cd4177249ab001,0x873505dc9b100004,0x1cd417729ac00010,0x735065c9ab000042,0xcd49365b9ab00108,0x421])
  | 8 => (blob [0x10873d04935db9ab,0x421d04935db9b100,0x8930e4d77e9ac00,0x224c41771ea6b001,0x893135977e9ac004,0x2514d76dda6b0010,0x624c4e08a6b80042,0x8955a6e39ab0010c,0x431])
  | 9 => (blob [0x10c62cc4e28e6ac0,0x4518931361fb0000,0x14624c4df8ac0000,0x51894d87ec000001,0x893135df827b8004,0x24c4d77e39ee0011,0x93135df9eecc0046,0x4c4df8a7b8000118,0x462])
  | 10 => (blob [0x20c624c4e28e6b40,0x8418931361fb0000,0x10624c4df8ac0000,0x41893138a39ab002,0x625369b8e6ac008,0x24c4d77e09e8ac21,0x93135df827b40086,0x4c4d77e39e8ac218,0x862])
  | 11 => (blob [0x21893135df8e7b40,0x8624c4d77e7b7300,0x18931361f9e8ac00,0x624c4d87e7b40002,0x893137e29e8ac008,0x2514d76e39e8ac21,0x945369b9e8ac0086,0x514db867a2b00218,0x862])
  | 12 => (blob [0x21c824c4177209ab,0x8720931065c9ab00,0x1c824c4d77e09ab0,0x72093135df8e6ac2,0xc824c4d87e6ac008,0x2093137e29ab0021,0x82504d96e6c00087,0x9417726c000021c,0x872])
  | 13 => (blob [0x21c82514d76e39ab,0x8720945369b9ab00,0x1c82514db866ac00,0x720d4124d76e6ac2,0xc83504d76e6c4008,0x20d41365b9ab0021,0x83505dc9ab000087,0x4c41361ba6aac21c,0x872])
  | 14 => (blob [0x21c93104d96e9aab,0x8724c4136e1a6aac,0x1c93135dfa6aac00,0x72504d76e9ab0002,0xc94535dba6aac008,0x24c3935df9ab0021,0x94535db766ac0088,0xe4135dba6aac220,0x893])
  | 15 => (blob [0x224c4135976e9aab,0x893104d76dda6aac,0x18a3135df8e6b800,0x62cc4d77e39ad003,0x8b3137e29ad0000c,0x24c4d77e39ae0031,0x93137e29ae000106,0x515576e39ab00418,0x1062])
  | 16 => (blob [0x418945569b9ab000,0x62cc4d77e39ab00,0x18b3137e29ab0001,0x624c4d77e39ad004,0x8931361f9ad00014,0x24c4df8a6b400051,0x94545db8e6ac0146,0x5151b866ac000518,0x1462])
  | _ => (blob [0x5189454866ac0000,0x4625361f9ad00000,0x18a3135df8e6ac01,0x628c4d87e6ac0005,0x8a4d87e6ac000014,0x3135df9e8b800051,0x4d76e7baf000189,0x635])
def l11 : Tbl := (143,11,fun i => unpackKW d11 6 11 (unpack (p11 i) 66 (i % 8)))
def d10 : Nat := (blob [0x300000f8000008,0x22004400000f0000,0x14fa0044080014,0x47c00030000003c0,0xfa0047c800342200,0x102100021020034,0xc00010f10002132,0x10002d0203c00000,0x3f422004fc003c2,0x809903f632006fc2,0xff8c99048000ff,0x7c210ffad9b07c0,0xa34080840000a04,0x62004fc4080f4000,0x122084000020083c,0x80b913e084000c20,0x84ff8cb916a084ff,0x1c000000700017e0,0x77c01c0840007a04,0x62007fc41c342200,0x1c8000fff0991c3c,0x70201c8840fffa9d,0x84fff0b91e208400,0x1fc000fffc991ea0,0xff9f1fca50007f06,0x7ff80071fca50ff,0xe01427ffc407e000,0xc7c7e014ffffc40f,0xffffc7cfe03427ff,0xe04109001040e034,0x1070e041f9001048,0x9001c40e04f0900,0xe3c319003d42e3c1,0xce07e7c109ff9cd9,0x67ffcfc7e81c67ff,0xe83c])
def p10 (i : Nat) : Nat :=
  match i / 8 with
  | 0 => (blob [0x108314b599763b00,0x420c52d66628e800,0x8314e5198a3b000,0x20c53966618ec001,0x831505998ec00004,0x14829d7e4a2e0010,0x52ce519764b00042,0x4b39466292800108,0x421])
  | 1 => (blob [0x10852ce599864a00,0x4214b396664b0000,0x852d0519764a000,0x214b416664a00001,0x852d665d92800004,0x14e414664b000010,0x539466192c000042,0x50456624b0000108,0x421])
  | 2 => (blob [0x108620a45c7e6a2f,0x4218829175f9a800,0x8620a4dd7e3a000,0x218829471d9a8bc1,0x8620a599766a0004,0x1882966dd8e80010,0x620e519766ac0042,0x883946dd8eb00108,0x421])
  | 3 => (blob [0x108620e5996e3ac0,0x42188396666ac000,0x8621465d8ebb400,0x2188599763ac0001,0x862cd39465d8e804,0x18b34e5998e80010,0x62ce41465b8e8042,0x8b3905199a800108,0x421])
  | 4 => (blob [0x10862ce456626b00,0x4218b39465b8ec00,0x862ce519763b000,0x218b39465d9a8001,0x862ce519866a0004,0x18b3946628e80010,0x62ce5199ac000042,0x8b3946dd8e800108,0x421])
  | 5 => (blob [0x10862ce51b863a00,0x4218b39665b8e800,0x862ce599863a000,0x218b396663b00001,0x862ce5999a800004,0x18b4115989a80010,0x62d0519763a00042,0x8b416663a0000108,0x421])
  | 6 => (blob [0x10862d665d8e8000,0x4218d3905198e800,0x8634e519863a000,0x218e4115189ac001,0x863905198ec00004,0x18e519863b000010,0x64115988ec000042,0xa31171f9a800108,0x422])
  | 7 => (blob [0x108828e51b766a00,0x4220a39665b9a800,0x882914dc7e6a000,0x220e5196e6ac0001,0x883d15d86a6a0004,0x2cd39465b8e80010,0xb39465b9a8000042,0xa45c7e4aae00108,0x452])
  | 8 => (blob [0x114829175f92a000,0x4520a51c764aae00,0x14829175f925a000,0x520a51c764a6e002,0x8720a45d7e3a0008,0x1c829665d8e80021,0x720e519763ac0086,0xc8396663ac000218,0x861])
  | 9 => (blob [0x21872ce456623b00,0x861cb39465d8e800,0x1872ce5998e80000,0x61cb4115988e8002,0x87390454623b0008,0x20a45471d9a7a021,0x829151c8269e8086,0xa4557269e800218,0x862])
  | 10 => (blob [0x218829171f9a7a00,0x8620e4566269eb00,0x1883d15188269e80,0x620f4576269e8002,0x883d161e9a7a0008,0x20a31171f8e80021,0x83d15d86a3a00087,0x8c4547269e80021c,0x882])
  | _ => (blob [0x220a45351c9a7a00,0x883d15186a69e800,0x1492917e08e90000,0x52125d8823a00003,0x492917e08e800010,0x29151c76496a0041,0xa454720925a80148,0x9171f925a8000520,0x1482])
def l10 : Tbl := (96,11,fun i => unpackKW d10 6 11 (unpack (p10 i) 66 (i % 8)))
def d9 : Nat := (blob [0x8000000003d40,0x300000f800,0x1422004400000f,0x47c00030000003c0,0xfa0047c800342200,0x102100021020034,0x2d0203c000000c00,0x22004fc003c21000,0x3f632006fc203f4,0x8c99048000ff8099,0x10ffad9b07c000ff,0x80840000a0407c2,0x20083c62004fc4,0x84ff80b912208400,0x17e084ff8cb916a0,0x7a041c0000007000,0x220077c01c084000,0x1c3c62007fc41c34,0xfa9d1c8000fff099,0x84fff0b91c8840ff,0x1fca50007f061ea0,0x80071fca50ffff9f,0x27ffc407e00007ff,0xe014ffffc40fe014,0xc7cfe03427ffc7c7,0x9001040e034ffff,0xe04f09001070e041,0x3d42e3c109001c40,0xe3c31900])
def p9 (i : Nat) : Nat :=
  match i / 8 with
  | 0 => (blob [0x420c628d496780,0x800831054d675e98,0x8c008314a4d669f9,0xf98008314a4d675f,0x1f98008314d49675,0x7e600008314d4d67,0x66a194008314f4d6,0x831884d])
  | 1 => (blob [0x30831884d869e940,0x6608318a31359a7a,0x86308318a35259a8,0xa7a608318a35259d,0x1d7a308318a35261,0x5987a608318a3526,0x359c86308318a353,0x8318a35])
  | 2 => (blob [0x308318a3535a1980,0x6308318a35361c7a,0x7a308318a3d259a8,0x18c008318a3d3598,0x9e98008318a3d35a,0x6a18c008318a4d66,0x675e8c008318a4d6,0x8318a4d])
  | 3 => (blob [0x308318a4d869e8c0,0xa308318c35259d7a,0x7a608318c35359c7,0x198008318d3d2598,0x2198008318d3d25a,0x75e98008318d4967,0x871e98008318d496,0x8318d49])
  | 4 => (blob [0x8318d4d671e980,0x8318f41356198,0x94008318f4d67a60,0x194008320d4986a1,0x1a7a308320d4d662,0x5987a308328c3526,0x259886308328c353,0x8328d3d])
  | 5 => (blob [0x8328d496621980,0xc008328d4986a18c,0x8c008328d4987218,0x87a308328d4d6621,0x1e8c008330d3d259,0x69e94008330d4987,0x669e8c00c61c84d6,0xc61ca4d])
  | _ => (blob [0x30c61cf41355e980,0xa30c620941a6e18a,0x8a30c824b4196e18,0x18a30c82504596e1,0xe09000c83905155e,0x14825069b7])
def l9 : Tbl := (54,10,fun i => unpackKW d9 6 10 (unpack (p9 i) 60 (i % 8)))
def d8 : Nat := (blob [0x8000000003d40,0x300000f800,0x30000003c0000f,0x2d020034220047c0,0x32006fc203c21000,0x48000ff809903f6,0x2007c210ffad9b,0x84ff80b912208400,0x1c0840007a0416a0,0xfa9d1c3c62007fc4,0x50007f061c8840ff,0x1fca50ffff9f1fca,0xc407e00007ff8007,0x27ffc7c7e01427ff,0xe04109001040e034,0xe3c319003d42])
def p8 (i : Nat) : Nat :=
  match i / 8 with
  | 0 => (blob [0x85b22110ca6429d1,0x432a12a64422194c,0x26008865429f1004,0x2d909540110cc853,0xa086532d8e9d4432,0x10ca65b213])
  | 1 => (blob [0xd846a21950a64275,0x6542d8f9d4432a14,0x63510ca85b5f1a88,0xa56c9d4021952b63,0xa88655b211a80432,0x10cc8535d3])
  | _ => (blob [0xc6cea21990a6c274,0x6642daf9d0433216,0x23410cc95b1b3a08,0xa16d7c68219d0a6c,0x8684a98d9d4433,0x10d0a6be75])
def l8 : Tbl := (24,9,fun i => unpackKW d8 5 9 (unpack (p8 i) 45 (i % 8)))
def d7 : Nat := (blob [0x8000000003d40,0x300000f800,0x34220047c0000f,0x809903c210002d02,0x10ffad9b048000ff,0x12208400002007c2,0x7a0416a084ff80b9,0x62007fc41c084000,0x1c8840fffa9d1c3c,0xff9f1fca50007f06,0x7ff80071fca50ff,0xe03427ffc7c7e000,0xe3c319003d42])
def p7 (i : Nat) : Nat :=
  match i / 8 with
  | 0 => (blob [0x4325af08864321cf,0x90088643a54f0886,0x8653255008865321,0x3600088663a15008,0x10c8953a11088664])
  | _ => (blob [0x95b61110cc85ba11,0x10ce952e1110cc])
def l7 : Tbl := (11,8,fun i => unpackKW d7 5 8 (unpack (p7 i) 40 (i % 8)))
def d6 : Nat := (blob [0x8000000003d40,0x300000f800,0x48000ff8099000f,0x80b9122084000020,0x50007f0616a084ff,0x1fca50ffff9f1fca,0xe03427ffc7c7])
def p6 (i : Nat) : Nat :=
  match i / 8 with
  | _ => 0x12346791234589
def l6 : Tbl := (2,7,fun i => unpackKW d6 4 7 (unpack (p6 i) 28 (i % 8)))
def levels : Nat → Tbl
  | 15 => l15
  | 14 => l14
  | 13 => l13
  | 12 => l12
  | 11 => l11
  | 10 => l10
  | 9 => l9
  | 8 => l8
  | 7 => l7
  | 6 => l6
  | _ => emptyTbl
def hp15 (i : Nat) : Nat × Nat × Nat :=
  match i / 8 with
  | _ => (0x300,5,(blob [0x10d2c16381490197,0xd32b2a5228745879,0x1a143127e30b4815,0xac85570caa1d1512,0x7b7946b08be35661,0x8300f221c4]))
def h15 (i t : Nat) : Nat :=
  let (offsets, ob, data) := hp15 i
  let j := i % 8
  let lo := unpack offsets ob j
  miniHint data 5 15 32 lo (unpack offsets ob (j+1) - lo) t
def hp14 (i : Nat) : Nat × Nat × Nat :=
  match i / 8 with
  | 0 => (0x3291e6d848d140,6,(blob [0x3402182814660648,0x12828d00c92aa064,0xe2f869540e1a440b,0x8e8542c4d06006f1,0x1929e416be1b5701,0x8f8a4201627051a8,0x56e7aa60c5f0e15,0xac7e5211051b35e,0x17046e831d0b058a,0x46e064b6506a6875,0x241e310d22858a41,0x8b8443c29aa1cd4,0xba2e5b20268791e1,0x1b40c]))
  | 1 => (0x3dda975b50a140,6,(blob [0x70622834d516162a,0x9069181470cb895,0xc81931b414b64143,0x908bc7c84162b051,0x3c411c22878e3547,0xa547726162c4d0fa,0x5174649a20450b1a,0xc4c408f972ba3b1a,0xc3c6a9b334d0e87,0x730934d478e22875,0x9eba3a5b272ae654,0x43a2b131608e840e,0x7ba3355319a948f4,0xaa44793a28a10c52,0x320728809518c549,0xd5ba8258e90c5c26,0xcfa]))
  | _ => (0x2a89c611447080,6,(blob [0x7a900958745e0255,0x2cad94d0c624bb00,0xa198e07cb03a3907,0xa3cd51c6c8637335,0x394c04aeda335b2b,0x9390c8066bc33208,0xfc7484025867dda5,0x897860259479f238,0x6ca2864533621991,0xd923e551d2603959,0x90b65447a52192cc,0x1b4]))
def h14 (i t : Nat) : Nat :=
  let (offsets, ob, data) := hp14 i
  let j := i % 8
  let lo := unpack offsets ob j
  miniHint data 7 17 32 lo (unpack offsets ob (j+1) - lo) t
def hp13 (i : Nat) : Nat × Nat × Nat :=
  match i / 8 with
  | 0 => (0x2885c4ce2440c0,6,(blob [0x1615400051240c66,0x8dc041d0302c275b,0x40f0b0a5e4055f04,0xb6501d3413458107,0xf1657c14470082c2,0xb0144a0319dc4426,0x1c030f11c34620b0,0x687110dbc5a5f055,0x35400d4080512c0c,0xb8144c031a51e01,0x16c5b4d05c34630b,0x6d00]))
  | 1 => (0x2271545038c280,6,(blob [0x1202c2f051340c6a,0x1341837408d5030f,0xc306d00574445b17,0x243020144e450182,0xb0cd265d4501c2c3,0xad4f0635c14a5070,0x7c5e0b0d4144f031,0x6c5f064d40921114,0x211182c37051400c,0x4d0690e09]))
  | 2 => (0x2285a5502c7140,6,(blob [0x17c2c38051440c6d,0xc7c6005149341b1f,0x4084918434640514,0xc570290c100b0e96,0xd8442c3b770457c1,0xf5341d45038d50b1,0x341e4503c75100b0,0xf1dc282c3e6342d,0x3d07cd70c33c34a5,0x2b195450e]))
  | 3 => (0x1cc41ab41440,5,(blob [0x1bd0c165d1516c6e,0x526704305d74555b,0x6724504c4c1e5b1c,0x31307d26731d06d2,0x3c549d1735c48a51,0x58e67437860d7143,0x9d1a4b159247543c,0x399d8de1b33c64]))
  | 4 => (0x2791f70d288140,6,(blob [0x15cd41f274784f1c,0xd5420032013d1d4b,0xc815f1014c2a5f0f,0xf032097c411d0d00,0x39007436130f0463,0xb4f64135490cd232,0x267f478951428430,0x77630c5572251c85,0x39e13523430b80e,0xc93524450a44c3d,0x135251d0e00e7963]))
  | 5 => (0x2ba2285a50f1c0,6,(blob [0xc98a529130f80e7a,0xd44333d4a0d7272f,0xd2e19ca84720039e,0xd378bcd72b33cb09,0x50cc9d32039f0f52,0xdc0e7d51cc0f5313,0xde3833cd4bf34274,0x3a0bce40e7e3d4d8,0x3d4f0d43e274f44f,0x21004885b20d3d3b,0x8de4435d08cf4307,0xf452751804893b15,0xc]))
  | 6 => (0x19941ca39420,5,(blob [0x920cf47012281c86,0x926873b15d248537,0xc914312ccd493313,0x16d1256c8b431301,0xf23474521f230745,0x289d4c2714c1c921,0x644b49238de4d33d,0x1]))
  | 7 => (0x18b524f7a480,5,(blob [0x139248f3314c1c93,0x8cf4f27540549059,0xc560b15cde513714,0x543d54ff5439a50c,0xb1c50c5b0122d269,0x7c048c57561045d4,0x1d180048d1d1]))
  | 8 => (0x18bd60e72900,5,(blob [0x56c9c6107214048e,0x4de5c35d64cf5a27,0x49033184048f3b1d,0x13797cdc6033d780,0x719004924318c049,0x4d248433d889d632,0x45994cc64012]))
  | 9 => (0x246553cb144080,6,(blob [0x1990c69431a0cd66,0xc9d6907228746d6d,0x46849220de6a33d9,0xd33dac9d6c152256,0x75c89570131d8de6,0xc56c94379cccc742,0xf6f3fdb8cc75255,0x771d1f44c7e0fa01,0x431ecee81355e0cd,0x1f12c82479e5147a,0x63]))
  | 10 => (0xc98765430,4,(blob [0x2114d83392542c87,0x4cc88332148e8633,0x58b2523ccc8a1322,0x332389]))
  | _ => (0x198,3,(blob [0x24cde8c372344c90,0x33248959125]))
def h13 (i t : Nat) : Nat :=
  let (offsets, ob, data) := hp13 i
  let j := i % 8
  let lo := unpack offsets ob j
  miniHint data 8 18 32 lo (unpack offsets ob (j+1) - lo) t
def hp12 (i : Nat) : Nat × Nat × Nat :=
  match i / 8 with
  | 0 => (0x159c5ca39040,5,(blob [0x1280c52051240c51,0xd74464d0342c2305,0xc255b1403c480314,0x965005340f1d0202,0xb0a99600290042c2,0xd6010b0b0d6000]))
  | 1 => (0x247984cd243040,6,(blob [0xd45c4703150144b,0x1160343818d4070b,0x40b0b0dd8c094d04,0x60b0e93411450147,0xd049050329020750,0xca5040b0ed8d024,0x2c3c630293413434,0x233828a5051d824,0x1d41c2c3e3d050d7,0x414f41535820cf04,0x51]))
  | 2 => (0x1ac522c52080,5,(blob [0x2d34164501c2c3f,0xd14093302c2c4163,0xc152903c4c124d05,0xe49954dc0d3583c4,0x995d744c5b1594e0,0x30d60e5d1356c584,0xe65a4b1392459378,0x4916c]))
  | 3 => (0x158354731480,5,(blob [0x13d0f0c39970a50d,0x8e65f39979265d4b,0xe176105d14103305,0x513458d414274444,0xd4544f104f444d41,0xfd1427c4897131]))
  | 4 => (0x189356729080,5,(blob [0x1091e18418980c75,0x1266f430850c204d,0xc27499c1141c130e,0xb130e526711d0c58,0x30a1344335468a51,0x68a425130e80e606,0x630a535192f4]))
  | 5 => (0x247dd55238b140,6,(blob [0xc64be43294704c3d,0xc4c3e03985442b35,0x42c3d470d6252fc6,0x24d1111e1d438914,0xd478dc23194900e6,0x9351f114980e634,0xcf1f274846644119,0x20399c8de2235c78,0x3994f521039910f,0x488a52319c744718,0x3d]))
  | 6 => (0x1ccd22d39020,5,(blob [0x9ccd42b2749cd42a,0xcf527350b00e6639,0xf2923ca0752c0399,0xf031d9072a2f4ac9,0x39a13445334b89d2,0x149d304d4b4bd2e0,0xe674378c4cf2d2f9,0x3d4c0bf2f039a4]))
  | 7 => (0x258da5102c5080,6,(blob [0x4c86e403d4c40e6a,0xc2d40039ad143335,0x4414d4d11435330f,0xc274dc4e41039b18,0x74e04f343d4d8d43,0xc80e6d4f4d8d43d2,0xf538350f84d3f0bc,0x350bccc0e6e4f4dc,0x25cec8f391d4f84f,0x108fd3c2f4f49f3a,0x1267743]))
  | 8 => (0x138398931040,5,(blob [0x9e44c45499e10444,0x8047d4b130dc4649,0x546011f92c4d071e,0x2711c047f3b13ca,0x712004813391c048,0x16c7b3]))
  | 9 => (0x107b98931060,5,(blob [0x125247c275200482,0x49c4b5b20c1c8a43,0x4840722cde4a2752,0xb591292485591252,0x15218cc4]))
  | 10 => (0xcb6552100,4,(blob [0x2241c8c152205487,0x974d331391c4b39,0xf4e2ba34a64f27d3,0x39a38c]))
  | 11 => (0xcbaa75100,4,(blob [0x1401c7b0120d2c56,0x4ec5b012112c5837,0x486275401c7c0121,0x121c0]))
  | 12 => (0xa76654210,4,(blob [0x1e8048a012240488,0x50c5101230048b5b,0x5b1f4dc530720]))
  | 13 => (0xcbbb97320,4,(blob [0x2096451379489d51,0xd6452491f89d5307,0xe54152009c54151f,0x33164c]))
  | 14 => (0x107b10310820,5,(blob [0x5684c5f3316ccc5a,0x4a65c27d5497571b,0xf5625d606d5b4923,0xf25d746d5e33d649,0x43190a65]))
  | 15 => (0x205d33cd2040c0,6,(blob [0x1a98c66451844c6d,0xcd760295844c6e1d,0xf63275903e755119,0x727598de6535d88c,0x3da0b676275a4d46,0xb89d6d13dacde6a3,0x4c74099dd3d6c351,0x79275c0956f179e0,0x611ccde71331c8b6]))
  | 16 => (0x6b5a488,3,(blob [0xdec977a131d90c75,0x2b238a67c25]))
  | 17 => (0xed9876420,4,(blob [0xdfc6d80299f8977d,0xccc8429a08978125,0xd841b2244c881321,0x25224a68525e0c6]))
  | _ => (0xa987430,4,(blob [0x22ca687292209786,0x978a1b62c6c8c33,0x5238948d2523]))
def h12 (i t : Nat) : Nat :=
  let (offsets, ob, data) := hp12 i
  let j := i % 8
  let lo := unpack offsets ob j
  miniHint data 8 18 32 lo (unpack offsets ob (j+1) - lo) t
def hp11 (i : Nat) : Nat × Nat × Nat :=
  match i / 8 with
  | 0 => (0x19acdca30820,5,(blob [0x900058882c36161a,0x85895340c82022,0x858a98c049a0729,0x58ad8c069a08430,0xe824d60067031d02,0xc042c5e9a0a0b171,0xa2043d059a]))
  | 1 => (0x18bd22f62080,5,(blob [0x1401e830cd021630,0x69ac089c0816345,0x719a08750616353d,0x9e83cd40816363d0,0x1c14e684963f2902,0x905248652054b202,0x130625]))
  | 2 => (0x19bd62d51880,5,(blob [0xf069ac1cce144e0b,0x609a28d412260f4,0x38ea213d0c62871d,0xea244e1a9e0e334,0x2e204d164f862587,0x83cd4167e8927861,0x6a0d2507a7]))
  | 3 => (0x18bd24e51840,5,(blob [0x90a0988d346e0655,0xa8989d8c2c5e382,0xa898a58c2e9a3829,0x898b18c309a39350,0xa84944326b142f9c,0xc4d269a6e114d1d1,0x49a729]))
  | 4 => (0x138c58b40c40,5,(blob [0x19b9cd3cde206b13,0xc81cd40a522333a1,0x91ea446524074443,0x11a544c600745370,0xcd44d432a21b3d4a,0x1]))
  | 5 => (0x138c60c4a060,5,(blob [0x3a31e8ec9d2e3a98,0x8d1ea588d2e3a1b0,0xb11cec75324f1a51,0x93c6c8f30074727c,0x68f00cac93522f4c,0x2]))
  | 6 => (0x1ab4d8920c40,5,(blob [0x50e9cd50e6a65f3c,0x9917cf4a53a37314,0x9a287ccc5a6b9c31,0x17e789c5e16b1611,0x78d0f53e6b253397,0xd20d44c4ea01399a,0xf5406a2b131b01]))
  | 7 => (0x30b2479848a0c0,6,(blob [0xb9ea7a80d45826ad,0x5392aa07552279e0,0xe01d253d427a3e27,0x91a9c746026ae0bc,0x5ac93d447aa33152,0xa90cd4a46a81d550,0x84755627344f1a9e,0xcbd4c4fa2259a91e,0x9748473e1d5609e7,0xf3a074a3f5313e8c,0x604baa23d489abc2,0xe074b3f5597ab09e,0x4f1b1eab4d45]))
  | 8 => (0x1183dab39420,5,(blob [0x51a128d80e988a31,0x1f1cd5cde6e7ab33,0xd278ec9d703ab90b,0x1cd646d787358379,0x25b3b20]))
  | 9 => (0xb86522220,4,(blob [0x9ae9490124b4025c,0x9f93d04e6bc83413,0x19efcaebe3ac029]))
  | 10 => (0x7d5a248,3,(blob [0x9210696c1cb80e5a,0x2d9790686b65d2]))
  | 11 => (0x3fd50,2,0x2497c75844f43)
  | 12 => (0xca9777630,4,(blob [0x32531918a48a2649,0xaa9b911448e6b451,0x30eb1cd48e52c40f,0x27e]))
  | 13 => (0xba8531100,4,(blob [0x3a630930cc965b56,0x641a9284d964ec81,0x1993c9f923aca4f]))
  | 14 => (0x107b9a940820,5,(blob [0xfac04d5c4ca8c251,0xa813f34979c36cf0,0x910d646da636d129,0x8db58deaa535425e,0x332b]))
  | 15 => (0x5923488,3,(blob [0xb6d149682cb26258,0x365b1]))
  | 16 => (0x3ffe4,2,0xdb70a4b84b5b)
  | _ => (0xf000,2,0xed7c6fba33de)
def h11 (i t : Nat) : Nat :=
  let (offsets, ob, data) := hp11 i
  let j := i % 8
  let lo := unpack offsets ob j
  miniHint data 7 17 32 lo (unpack offsets ob (j+1) - lo) t
def hp10 (i : Nat) : Nat × Nat × Nat :=
  match i / 8 with
  | 0 => (0x138bdec49860,5,(blob [0xb173d0233010b15,0x1d010b1e51013d03,0x3d0533010b203d04,0x1d022f0627810b22,0x4f041d033104]))
  | 1 => (0xedb975520,4,(blob [0x258513064f053303,0x25433f0627832782,0x134527841b063f42,0x27062544]))
  | 2 => (0x975311100,4,(blob [0x13185107131639b1,0x1d0823231d075108,0x3d23]))
  | 3 => (0x179354721040,5,(blob [0x278723a43d242708,0x29092f47194803ae,0x319a2fa63f192f25,0x350d27130b2c3589,0x2fa72714611b4d27,0x4f1c358b3392]))
  | 4 => (0x247da551308080,6,(blob [0x1d4e139b35101321,0x56003d28274c251f,0x3d4a311e234c1d15,0x314b23291d161352,0x334b232a1d4f4f4a,0x234d1d170b594f1d,0x1d50139c4f1e3d4b,0xba527ca259d23a8,0x4f4c3d29314d1d18]))
  | 5 => (0x2175c69540b140,6,(blob [0x3d2a334d1d510b2d,0x255113530ba64f1f,0xb5a4f4e3d2b2718,0x4f203d4f33172351,0x279525a023ce1322,0x25cf23ab13542f50,0x4f2135143f502796,0x2f54279723d33d52,0x3f22]))
  | 6 => (0x19c562d5a0c0,5,(blob [0x255719580bc903af,0x35992fac3f552f56,0x25213359232d1d5a,0x279e23db1b22351c,0x255e195f13602f5c,0x2f61272203b02f5d,0x39b2]))
  | 7 => (0x118b10729040,5,(blob [0x4f240b2b4f230b29,0x39b41b63136439b3,0x2765232d1d6611ac,0x1b69196a136b0be7,0x3d68]))
  | 8 => (0x6b12448,3,(blob [0x512e132f49352bb5,0x27ae1d2e]))
  | 9 => (0x6dac688,3,(blob [0x4f3027af1d2f1330,0x29312530]))
  | 10 => (0x59246d8,3,(blob [0x21b41d710fb309b2,0x29b2]))
  | _ => (0x46d2488,3,0x13751d35117429b3)
def h10 (i t : Nat) : Nat :=
  let (offsets, ob, data) := hp10 i
  let j := i % 8
  let lo := unpack offsets ob j
  miniHint data 6 16 32 lo (unpack offsets ob (j+1) - lo) t
def hp9 (i : Nat) : Nat × Nat × Nat :=
  match i / 8 with
  | 0 => (0xccba98750,4,(blob [0x43540660ca508ec2,0x85250a5e142c71f8,0x1b8a4a144c29f]))
  | 1 => (0x138312618000,5,(blob [0x1d0e62208c78e86,0x3d1e62253c4119,0x98c4f127a402ca2a,0x919256027a449458,0x9e28cc3]))
  | 2 => (0x128398939c80,5,(blob [0x5278c4b288e8898d,0x8c3d269e2cf49059,0x28e3f1a4f1c8e9a7,0x17a73f4c4a9cbd31,0xfc7]))
  | 3 => (0x137b12610400,5,(blob [0x6271236308ca9194,0xc823ac36355811e9,0x98e2550325c4d513,0x92a913565ea06548,0x840cbcb]))
  | 4 => (0xc98777430,4,(blob [0xc271a5ea89470cab,0x952f2846b46e70ce,0x4d2c4e406c991]))
  | 5 => (0x10841cd51ca0,5,(blob [0x41b5e325c4d885d6,0xb013647abc8d8220,0xeb1196416ccf4b92,0x256826d49ca1]))
  | _ => (0x0,1,0x0)
def h9 (i t : Nat) : Nat :=
  let (offsets, ob, data) := hp9 i
  let j := i % 8
  let lo := unpack offsets ob j
  miniHint data 5 15 32 lo (unpack offsets ob (j+1) - lo) t
def hp8 (i : Nat) : Nat × Nat × Nat :=
  match i / 8 with
  | 0 => (0x1183deb41440,5,(blob [0xc433047423f0ccc0,0x7513f14d402708f,0x5187541394c46274,0xfc7251c9d32]))
  | 1 => (0xfdca86420,4,(blob [0x494200bc819204c7,0x8bca4204bc9251c6,0x3208d71b9c66a440,0x10832]))
  | _ => (0xc96665410,4,(blob [0x4944106490b28f48,0x51051b2044a3d28f,0x32186580b6]))
def h8 (i t : Nat) : Nat :=
  let (offsets, ob, data) := hp8 i
  let j := i % 8
  let lo := unpack offsets ob j
  miniHint data 4 14 32 lo (unpack offsets ob (j+1) - lo) t
def hp7 (i : Nat) : Nat × Nat × Nat :=
  match i / 8 with
  | 0 => (0x7f63488,3,(blob [0x4d9382524a0c4988,0x368]))
  | _ => (0xa4,2,0xc8990)
def h7 (i t : Nat) : Nat :=
  let (offsets, ob, data) := hp7 i
  let j := i % 8
  let lo := unpack offsets ob j
  miniHint data 1 11 32 lo (unpack offsets ob (j+1) - lo) t
def hints : Nat → Nat → Nat → Nat
  | 15 => h15
  | 14 => h14
  | 13 => h13
  | 12 => h12
  | 11 => h11
  | 10 => h10
  | 9 => h9
  | 8 => h8
  | 7 => h7
  | _ => fun _ _ => 0
def q15z0 : Nat → Nat
  | _ => (blob [0xc2c311c0c02233c0,0x334410002030c140,0x22330040110022,0xc120233200004011,0x10002030202022c0,0x44c0c02200000044,0xc140c244444045c0,0xc0101011c01510c1,0x5111])
def zq15 (i : Nat) : Nat :=
  match i / 12 with
  | _ => q15z0 (i % 12)
def q14z0 : Nat → Nat
  | 0 => (blob [0xc2c311c0c02233c0,0x334410002030c140,0x22330040110022,0xc120233200004011,0x10002030202022c0,0x54c1c12200000044,0x51c2545451c4c1])
  | 1 => (blob [0xc2c311c0c02233c0,0x334410002030c140,0x22330040110022,0x1100223200004011,0x1000203000000044,0x44c0c00200000044,0xc1404244444045c0,0x11101011c01510c1,0x5111])
  | 2 => (blob [0xc2c311c0c02233c0,0x334410002030c140,0x22330040110022,0x1100223300004011,0x1000203000000040,0x44c0c00000000044,0xc1404444444045c0,0x10101011c01510c1,0x5111])
  | 3 => (blob [0xc2c311c0c02233c0,0x334410002030c140,0x22330040110022,0x1000203000004011,0x1100223200000044,0x44c0c00000000244,0xc1424044444045c0,0x11101011c01510c1,0x5111])
  | 4 => (blob [0xc2c311c0c02233c0,0x334410002030c140,0x22330040110022,0x1000203000004011,0x1510c1c100000044,0x4223211101011c0,0x11020404024411])
  | 5 => (blob [0xc2c311c0c02233c0,0x334410002030c140,0x22330040110022,0x1100223200004011,0xc044c0c000000244,0x10c1c14244444045,0x5111101011c015])
  | 6 => (blob [0xc2c311c0c02233c0,0x334410002030c140,0x2023320040110022,0x110022332022c0c1,0xc044c0c022000044,0x10c1c144c2444045,0x5111c01011c015])
  | 7 => (blob [0xc2c311c0c02233c0,0x334410002030c140,0x2023320040110022,0x110022332022c0c1,0xc044c0c022000044,0x10c1c144c2444045,0x5111c01011c015])
  | 8 => (blob [0xc2c311c0c02233c0,0x334011002233c140,0x2023320040110022,0x100020302020c0c1,0xc044c0c022000044,0x213140c2444445,0x41012200004411])
  | 9 => (blob [0xc2c311c0c02233c0,0x334011002233c140,0x22320040110022,0x1000203000004411,0xc044c0c002000044,0x10c1c14042444445,0x5111111010c015])
  | 10 => (blob [0xc2c311c0c02233c0,0x334411002233c140,0x2023320040110022,0x100020302022c0c1,0xc044c0c022000044,0x10c1c140c2444445,0x5111c01011c015])
  | _ => (blob [0x223311c0c02233c0,0x3300110022331100,0x2023320000110022,0x10002030202022c1,0xc044c0c022000004,0x10c1c140c2444444,0x5111c010101115])
def q14z1 : Nat → Nat
  | 0 => (blob [0x203040c2c32233c0,0x3300400022334400,0x122320000400022,0x4400203001010241,0x4544c0c002000000,0x10c1c14042444440,0x511111101011c0])
  | 1 => (blob [0x2030c1c2c3c0c0c0,0x3300401122334410,0xc123320000401122,0x44102030202022c0,0x4411223322000000,0x15c1c10022040400,0x1111c0101011c0])
  | 2 => (blob [0x203041c2c32233c0,0x3300400122334400,0x2123320000400122,0x44002030202022c0,0x4544c0c022000000,0x11c1c140c2444440,0x5111c0101011c0])
  | 3 => (blob [0x30c140c311c033,0x3300401100334410,0xc120320000401100,0x44100030202022c0,0x45c044c022000000,0x11023140c2444440,0x41012202020142])
  | 4 => (blob [0x30c140c311c033,0x3300401100334410,0xc120320200421102,0x44100030222022c0,0x45c044c022000000,0x1510c140c2444440,0x5111c0111011c0])
  | 5 => (blob [0x3011023311c033,0x3300021100330410,0xc120320000021100,0x410003020202222,0x44c044c022000000,0x1510c140c2444440,0x5111c010101111])
  | 6 => (blob [0x30c142c311c033,0x3300401102334410,0xc122320000401102,0x44100030202022c0,0x45c044c022000000,0x1511c140c2444440,0x5111c0101011c0])
  | 7 => (blob [0x20c140c211c022,0x2200401100224410,0x1103220000401100,0xc0c1202300030043,0x4410002022202022,0xc044c02200000000,0xc140c24444444045,0xc011101011c01510,0x5111])
  | 8 => (blob [0x20c140c211c022,0x2200401100224410,0xc120230000401100,0x44100020202022c0,0x45c044c022000000,0x11032140c2444440,0x41012203030143])
  | 9 => (blob [0x20c140c211c022,0x2200401100224410,0xc120230300431103,0x44100020222022c0,0x45c044c022000000,0x1510c140c2444440,0x5111c0111011c0])
  | 10 => (blob [0x2011032211c022,0x2200031100220410,0xc120230000031100,0x410002020202222,0x44c044c022000000,0x1510c140c2444440,0x5111c010101111])
  | _ => (blob [0x20c143c211c022,0x2200401103224410,0xc122230000401103,0x44100020202022c0,0x45c044c022000000,0x1511c140c2444440,0x5111c0101011c0])
def zq14 (i : Nat) : Nat :=
  match i / 12 with
  | 0 => q14z0 (i % 12)
  | _ => q14z1 (i % 12)
def q13z0 : Nat → Nat
  | 0 => (blob [0xc2c311c0c02233c0,0x334410002030c140,0x22330040110022,0x1100223200004011,0x1000203000000044,0x54c1c10200000044,0x5155545451c4c1])
  | 1 => (blob [0xc2c311c0c02233c0,0x334410002030c140,0x22330040110022,0x1000203000004011,0x1510c1c100000044,0x4223211101011c0,0x3211020404024411,0x244110022,0x11])
  | 2 => (blob [0xc2c311c0c02233c0,0x334410002030c140,0x2023320040110022,0x110022332022c0c1,0x1100223322000044,0x44c0c00022000044,0xc14444c2444045c0,0x11c01011c01510c1,0x5111])
  | 3 => (blob [0xc2c311c0c02233c0,0x334410002030c140,0x22330040110022,0x1100223300004011,0xc044c0c000000044,0x10c1c14444444045,0x5111101011c015])
  | 4 => (blob [0xc2c311c0c02233c0,0x334410002030c140,0x2023320040110022,0x110022332022c0c1,0x1100223322000044,0x44c0c00022000044,0xc14444c2444045c0,0x11c01011c01510c1,0x5111])
  | 5 => (blob [0xc2c311c0c02233c0,0x334410002030c140,0x2023320040110022,0x110022332022c0c1,0x1100223322000044,0x44c0c00022000044,0xc14444c2444045c0,0x11c01011c01510c1,0x5111])
  | 6 => (blob [0xc2c311c0c02233c0,0x334410002030c140,0x2023320040110022,0x110022332022c0c1,0xc154c1c122000044,0x55c25451c4])
  | 7 => (blob [0xc2c311c0c02233c0,0x334410002030c140,0x22320040110022,0x1100223300004411,0xc044c0c000000044,0x10c1c14442444045,0x5111111011c015])
  | 8 => (blob [0xc2c311c0c02233c0,0x334410002030c140,0x22330040110022,0x1100223300004411,0xc044c0c000000044,0x10c1c14444444045,0x5111111011c015])
  | 9 => (blob [0xc2c311c0c02233c0,0x334011002233c140,0x2023320040110022,0x100020302020c0c1,0xc044c0c022000044,0x213140c2444445,0x3341012200004411,0x22000044110022,0x44])
  | 10 => (blob [0xc2c311c0c02233c0,0x334011002233c140,0x22320040110022,0x1000203000004411,0xc154c1c102000044,0x51555454c4])
  | _ => (blob [0xc2c311c0c02233c0,0x334011002233c140,0x22330040110022,0x1000203000004011,0xc044c0c000000044,0x21314044444445,0x41010000004411])
def q13z1 : Nat → Nat
  | 0 => (blob [0xc2c311c0c02233c0,0x334011002233c140,0x20300040110022,0x1100213100004410,0x1104223201000044,0x2040444])
  | 1 => (blob [0xc2c311c0c02233c0,0x324011002233c140,0x223320c0c12023,0xc044c0c022004411,0x1100213144c24445,0x4100220044])
  | 2 => (blob [0xc2c311c0c02233c0,0x334411002233c140,0x2023320040110022,0x100020302022c0c1,0x1100223322000044,0x44c0c00022000044,0xc14440c2444445c0,0x11c01011c01510c1,0x5111])
  | 3 => (blob [0xc2c311c0c02233c0,0x334411002233c140,0x22330040110022,0x1000203000004411,0xc044c0c000000044,0x10c1c14044444445,0x5111111011c015])
  | 4 => (blob [0xc2c311c0c02233c0,0x334411002233c140,0x20300040110022,0x1100223200004410,0xc044c0c000000044,0x10c1c14240444445,0x5111111011c015])
  | 5 => (blob [0xc2c311c0c02233c0,0x334411002233c140,0x22320040110022,0xc044c0c000004411,0x1510c1c142444445,0x51111011c0])
  | 6 => (blob [0xc2c311c0c02233c0,0x324011002233c140,0x22330044110022,0xc044c0c000004411,0x1510c1c144424445,0x51111110c0])
  | 7 => (blob [0x223311c0c02233c0,0x3300110022331100,0x22330000110022,0xc120233200000011,0x1000203020222022,0x44c0c02200000004,0xc140c244444444c0,0xc0101110111510c1,0x5111])
  | 8 => (blob [0x223311c0c02233c0,0x3300110022331100,0x2023320000110022,0x10002030202022c1,0xc044c0c022000004,0x223340c2444444,0x44002200000011])
  | 9 => (blob [0x223311c0c02233c0,0x3300110022331100,0x22330000110022,0x1000203000000011,0xc044c0c000000004,0x10c1c14044444444,0x51111010101115])
  | 10 => (blob [0x223311c0c02233c0,0x3200110022331100,0x22332022c12023,0xc044c0c022000011,0x1510c1c144c24444,0x5111c01011])
  | _ => (blob [0x203040c2c32233c0,0x3300400022334400,0x122320000400022,0x4400203001010241,0x4400223202000000,0x44c0c00000000002,0xc142404244444045,0x1111101011c010c1,0x5111])
def q13z2 : Nat → Nat
  | 0 => (blob [0x2030c1c2c3c0c0c0,0x3300401122334410,0xc123320000401122,0x44102030202022c0,0x4411223322000000,0x15c1c10022040400,0x331111c0101011c0,0x22000000441122,0x1100])
  | 1 => (blob [0x2030c1c2c3c0c0c0,0x3300401122334410,0xc123320000401122,0x44102030202022c0,0x4411223322000000,0x15c1c10022040400,0x331111c0101011c0,0x22000400441122,0x1100])
  | 2 => (blob [0x2030c1c2c3c0c0c0,0x3300401122334410,0x1122320000401122,0x4410203000000044,0x4411223302000000,0x15c1c10000040400,0x111111101011c0])
  | 3 => (blob [0x2030c1c2c3c0c0c0,0x3300401122334410,0x1122330000401122,0x4410203000000040,0x4411223300000000,0x15c1c10004040400,0x111110101011c0])
  | 4 => (blob [0x2030c1c2c3c0c0c0,0x3300401122334410,0x1020300000401122,0x4411223200000044,0x4411223300000002,0x15c1c10000040400,0x111111101011c0])
  | 5 => (blob [0x2030c1c2c3c0c0c0,0x3200401122334410,0x1122332022c0c123,0x4411223322000044,0xc015c1c100220400,0x1111c01011])
  | 6 => (blob [0x2030c1c2c3c0c0c0,0x3200401122334410,0x1122332022c0c123,0x4411223322000044,0xc015c1c100220400,0x1111c01011])
  | 7 => (blob [0x2233c1c2c3c0c0c0,0x3200401122334411,0x1020302022c0c123,0x4411223322000044,0xc015c1c100220400,0x1111c01011])
  | 8 => (blob [0x2233112233c0c0c0,0x3200001122330011,0x102030202022c123,0x11223322000004,0x1115c1c100220404,0x1111c01010])
  | 9 => (blob [0x203041c2c32233c0,0x3300440022334400,0x122330000400122,0xc021233200000040,0x4400203020202222,0x44c0c02200000000,0xc140c24444444045,0xc010101111c011c1,0x5111])
  | 10 => (blob [0x203041c2c32233c0,0x3300400122334400,0x22330000400122,0xc021233200010041,0x4400203021202022,0x44c0c02200000000,0xc140c24444444045,0xc011101011c011c1,0x5111])
  | _ => (blob [0x203041c2c32233c0,0x3300400122334400,0x2123320000400122,0x44002030202022c0,0x4400223322000000,0x44c0c00022000000,0xc14440c244444045,0x11c0101011c011c1,0x5111])
def q13z3 : Nat → Nat
  | 0 => (blob [0x203041c2c32233c0,0x3300400122334400,0x2123320000400122,0x44002030202022c0,0x4400223322000000,0x11c1c10022000000,0x1111c0101011c0])
  | 1 => (blob [0x203041c2c32233c0,0x3300400122334400,0x22320000400122,0x4400203000000044,0x4544c0c002000000,0x11c1c14042444440,0x511111101011c0])
  | 2 => (blob [0x203041c2c32233c0,0x3300400122334400,0x122330000400122,0x4400203000000040,0x4544c0c000000000,0x11c1c14044444440,0x511110101011c0])
  | 3 => (blob [0x203041c2c32233c0,0x3300400122334400,0x20300000400122,0x4400223200000044,0x4544c0c000000002,0x11c1c14240444440,0x511111101011c0])
  | 4 => (blob [0x203041c2c32233c0,0x3200400122334400,0x22332022c02123,0x4544c0c022000044,0xc011c1c144c24440,0x5111c01011])
  | 5 => (blob [0x203041c2c32233c0,0x3200400122334400,0x22332022c02123,0x4544c0c022000044,0xc011c1c144c24440,0x5111c01011])
  | 6 => (blob [0x223341c2c32233c0,0x3200400122334001,0x20302020c02123,0x4544c0c022000044,0x4400213140c24444,0x4101220000])
  | 7 => (blob [0x223341c2c32233c0,0x3200400122334400,0x20302022c02123,0x4544c0c022000044,0xc011c1c140c24444,0x5111c01011])
  | 8 => (blob [0x22330022332233c0,0x3200000122330001,0x20302020222123,0x4444c0c022000004,0x1111c1c140c24444,0x5111c01010])
  | 9 => (blob [0x30c140c311c033,0x3300401100334410,0xc120320000401100,0x44100030202022c0,0x45c044c022000000,0x11023140c2444440,0x3341012202020142,0x22000200421102,0x44])
  | 10 => (blob [0x30c140c311c033,0x3200401100334410,0x1100332022c0c120,0x45c044c022000044,0x4211023144c24440,0x4100220201])
  | _ => (blob [0x33c140c311c033,0x3200421102334411,0x1000302222c0c120,0x45c044c022000044,0xc01510c140c24444,0x5111c01111])
def q13z4 : Nat → Nat
  | 0 => (blob [0x3011023311c033,0x3300021100330410,0x1102330000021100,0x22c1203200020000,0x410003022202022,0xc044c02200000000,0xc140c24444444044,0xc011101011111510,0x5111])
  | 1 => (blob [0x3011023311c033,0x3200021100330410,0x110033202222c120,0x44c044c022000000,0x111510c144c24440,0x5111c01011])
  | 2 => (blob [0x3311003311c033,0x3200001100330011,0x100030202022c120,0x44c044c022000004,0x11023140c24444,0x4101220202])
  | 3 => (blob [0x30c142c311c033,0x3300401102334410,0xc122320000401102,0x44100030202022c0,0xc4c155c122000000,0x51c2545451])
  | 4 => (blob [0x30c142c311c033,0x3300401102334410,0x1100320000401102,0x4410003000000044,0x45c044c002000000,0x1511c14042444440,0x511111101011c0])
  | 5 => (blob [0x30c142c311c033,0x3300401102334410,0x1000300000401102,0x4411003200000044,0x45c044c000000002,0x1511c14240444440,0x511111101011c0])
  | 6 => (blob [0x30c142c311c033,0x3300401102334410,0x1100320000401102,0x45c044c000000244,0xc01511c142444440,0x5111101011])
  | 7 => (blob [0x30c142c311c033,0x3200401102334410,0x1100332022c0c122,0x45c044c022000044,0xc01511c144c24440,0x5111c01011])
  | 8 => (blob [0x233c142c311c033,0x3200401102334011,0x1000300000441100,0x45c044c002000044,0xc01511c140424444,0x5111111010])
  | 9 => (blob [0x33c142c311c033,0x3200401102334411,0x1000302022c0c122,0x45c044c022000044,0xc01511c140c24444,0x5111c01011])
  | 10 => (blob [0x1133441030c1c3c0,0x3200004011330040,0x441030202022c0c1,0x44113322000000,0x142113100220404,0x1220202])
  | _ => (blob [0x20c140c211c022,0x2200401100224410,0xc120230000401100,0x44100020202022c0,0x45c044c022000000,0x11032140c2444440,0x2241012203030143,0x22000300431103,0x44])
def q13z5 : Nat → Nat
  | 0 => (blob [0x20c140c211c022,0x2200401100224410,0x1100220000401100,0x4410002000000044,0x45c044c002000000,0x1103214042444440,0x41010003030143])
  | 1 => (blob [0x20c140c211c022,0x2200401100224410,0x1000200000401100,0xc01510c100000044,0x4411042211101011,0x1100221102040402,0x110200000244])
  | 2 => (blob [0x20c140c211c022,0x2200401100224410,0x1000200300431103,0x4411002200000044,0x45c044c000000002,0x1510c14240444440,0x511111111011c0])
  | 3 => (blob [0x20c140c211c022,0x2200401100224410,0x1100220300431103,0x45c044c000000244,0xc01510c142444440,0x5111111011])
  | 4 => (blob [0x20c140c211c022,0x2300401100224410,0x1100222022c0c120,0x45c044c022000044,0x4311032144c24440,0x4100220301])
  | 5 => (blob [0x22c140c211c022,0x2200401100224011,0x1000200000441100,0x45c044c002000044,0x4311032140424444,0x4101000303])
  | 6 => (blob [0x22c140c211c022,0x2300431103224411,0x1000202222c0c120,0x45c044c022000044,0xc01510c140c24444,0x5111c01111])
  | 7 => (blob [0x2011032211c022,0x2200031100220410,0x1103220000031100,0x22c1202300030000,0x410002022202022,0xc044c02200000000,0xc140c24444444044,0xc011101011111510,0x5111])
  | 8 => (blob [0x2011032211c022,0x2200031100220410,0x1100220000031100,0x410002000000000,0x44c044c002000000,0x1510c14042444440,0x51111110101111])
  | 9 => (blob [0x2011032211c022,0x2300031100220410,0x110022202222c120,0x44c044c022000000,0x111510c144c24440,0x5111c01011])
  | 10 => (blob [0x2211032211c022,0x2200031100220311,0x1000200000001100,0x44c044c002000004,0x111510c140424444,0x5111111010])
  | _ => (blob [0x2244002040c222,0x2200004000220040,0x4400220101024101,0x44002000000002,0x404544c002020000,0xc010c14042424444,0x51111111101011])
def q13z6 : Nat → Nat
  | 0 => (blob [0x20c143c211c022,0x2200401103224410,0xc122230000401103,0x44100020202022c0,0xc4c155c122000000,0x51c2545451])
  | 1 => (blob [0x20c143c211c022,0x2200401103224410,0x1100220000401103,0x4410002000000044,0x45c044c002000000,0x1511c14042444440,0x511111101011c0])
  | 2 => (blob [0x20c143c211c022,0x2200401103224410,0x1000200000401103,0x4411002200000044,0x45c044c000000002,0x1511c14240444440,0x511111101011c0])
  | 3 => (blob [0x20c143c211c022,0x2300401103224410,0x1100222022c0c122,0x45c044c022000044,0xc01511c144c24440,0x5111c01011])
  | 4 => (blob [0x22c143c211c022,0x2300401103224411,0x1000202022c0c122,0x45c044c022000044,0xc01511c140c24444,0x5111c01011])
  | 5 => (blob [0x1122441020c1c2c0,0x2300004011220040,0x441020202022c0c1,0x44112222000000,0x44112200220404,0xc015c10000220000,0x111111c0101011])
  | 6 => (blob [0x1122441020c1c2c0,0x2300004011220040,0x441020202022c0c1,0x44112222000000,0x143112100220404,0x1220303])
  | 7 => (blob [0x204441c2002222,0x2200400001224400,0x2221230000400001,0x44000020202022c0,0x454444c022000000,0x1111c140c2444440,0x5111c0101011c0])
  | 8 => (blob [0x1100441000c14011,0x2000004011000040,0x441000202022c0c1,0x4045c04422000000,0x142110240c24444,0x4411004101220202,0x410122000001])
  | 9 => (blob [0x1100041000110311,0x2000000311000003,0x4100020202222c1,0x4044c04422000000,0x100110240c24444,0x4101220202])
  | 10 => (blob [0x1000001100110211,0x211000404,0x22c1200000000211,0x404100020202222,0x4444c04422000000,0x11151040c2444440,0x5111c010101111])
  | _ => (blob [0x1100041000110211,0x2000000211000002,0x4100020202222c1,0x4044c04422000000,0x100110340c24444,0x4101220303])
def q13z7 : Nat → Nat
  | 0 => (blob [0x1103441000c14311,0x2200004011030040,0x441000202022c0c1,0x4045c04422000000,0x142110040c24444,0x4101220202])
  | 1 => (blob [0x1103441000c14311,0x2202004211000040,0x441000222022c0c1,0x4045c04422000000,0x11c0151140c24444,0x5111c01110])
  | 2 => (blob [0x1103041000110011,0x2200000211030002,0x4100020202222c1,0x4044c04422000000,0x1111151140c24444,0x5111c01010])
  | 3 => (blob [0x1102441000c14211,0x2200004011020040,0x441000202022c0c1,0x4045c04422000000,0x143110040c24444,0x4101220303])
  | 4 => (blob [0x1102441000c14211,0x2203004311000040,0x441000222022c0c1,0x4045c04422000000,0x11c0151140c24444,0x5111c01110])
  | _ => (blob [0x1102041000110011,0x2200000311020003,0x4100020202222c1,0x4044c04422000000,0x1111151140c24444,0x5111c01010])
def zq13 (i : Nat) : Nat :=
  match i / 12 with
  | 0 => q13z0 (i % 12)
  | 1 => q13z1 (i % 12)
  | 2 => q13z2 (i % 12)
  | 3 => q13z3 (i % 12)
  | 4 => q13z4 (i % 12)
  | 5 => q13z5 (i % 12)
  | 6 => q13z6 (i % 12)
  | _ => q13z7 (i % 12)
def q12z0 : Nat → Nat
  | 0 => (blob [0xc2c311c0c02233c0,0x334410002030c140,0x22320040110022,0x1100223300004411,0xc154c1c100000044,0x55555451c4])
  | 1 => (blob [0xc2c311c0c02233c0,0x334410002030c140,0x22330040110022,0x1100223300004411,0xc154c1c100000044,0x55555451c4])
  | 2 => (blob [0xc2c311c0c02233c0,0x334410002030c140,0x22330040110022,0x1100223300004411,0xc044c0c022200044,0x10c1c14444444045,0x5111111011c015])
  | 3 => (blob [0xc2c311c0c02233c0,0x334410002030c140,0x22330040110022,0x1100223300204411,0xc044c0c022000044,0x10c1c14444444045,0x5111111011c015])
  | 4 => (blob [0xc2c311c0c02233c0,0x334410002030c140,0x22330040110022,0x1100223320004411,0xc044c0c000220044,0x10c1c14444444045,0x5111111011c015])
  | 5 => (blob [0xc2c311c0c02233c0,0x324011002233c140,0x223320c0c12023,0x1100223322004411,0xc044c0c000220044,0x21314444c24445,0x41000022004411])
  | 6 => (blob [0xc2c311c0c02233c0,0x324011002233c140,0x223320c0c12023,0xc044c0c022004411,0x1100213144c24445,0x22334100220044,0x440022004411])
  | 7 => (blob [0xc2c311c0c02233c0,0x334011002233c140,0x22330040110022,0xc044c0c000004411,0x1100213144444445,0x4100000044])
  | 8 => (blob [0xc2c311c0c02233c0,0x324011002233c140,0x22330044110022,0xc154c1c100004411,0x555554c4])
  | 9 => (blob [0xc2c311c0c02233c0,0x334011002233c140,0x20300044110022,0x1100223320004410,0xc044c0c000220044,0x10c1c14440444445,0x5111111110c015])
  | 10 => (blob [0x223311c0c02233c0,0x3300110022331100,0x2023320000110022,0x11002233222022c1,0xc044c0c022000000,0x10c1c144c2444444,0x5111c011101115])
  | _ => (blob [0x223311c0c02233c0,0x3300110022331100,0x22330000110022,0x1000203000000011,0xc044c0c000000004,0x22334044444444,0x44000000000011])
def q12z1 : Nat → Nat
  | 0 => (blob [0x223311c0c02233c0,0x3200110022331100,0x22332022c12023,0x1100223322000011,0xc044c0c000220000,0x10c1c14444c24444,0x511111c0101115])
  | 1 => (blob [0x223311c0c02233c0,0x3200110022331100,0x22332022c12023,0x1100223322000011,0xc044c0c000220000,0x10c1c14444c24444,0x511111c0101115])
  | 2 => (blob [0x223311c0c02233c0,0x3200110022331100,0x22332022c12023,0xc044c0c022000011,0x1100223344c24444,0x4400220000])
  | 3 => (blob [0x223311c0c02233c0,0x3300110022331100,0x22330000110022,0xc044c0c000000011,0x1510c1c144444444,0x5111101011])
  | 4 => (blob [0x223311c0c02233c0,0x3300110022331100,0x22330000110022,0x1000203000222011,0xc044c0c000000004,0x10c1c14044444444,0x51111010111115])
  | 5 => (blob [0x223311c0c02233c0,0x3300110022331100,0x2023320000110022,0x10002030202220c1,0xc044c0c022000000,0x223340c2444444,0x44002200111011])
  | 6 => (blob [0x2030c1c2c3c0c0c0,0x3200401122334410,0x1122332022c0c123,0x4411223322000044,0x4411223300220000,0x15c1c10000220400,0x111111c01011c0])
  | 7 => (blob [0x2030c1c2c3c0c0c0,0x3300401122334410,0x1122330000401122,0x4411223300000044,0xc015c1c100040400,0x1111101011])
  | 8 => (blob [0x2030c1c2c3c0c0c0,0x3200401122334410,0x1122332022c0c123,0x4411223322000044,0x4411223300220000,0x15c1c10000220400,0x111111c01011c0])
  | 9 => (blob [0x2030c1c2c3c0c0c0,0x3200401122334410,0x1122332022c0c123,0x4411223322000044,0x4411223300220000,0x15c1c10000220400,0x111111c01011c0])
  | 10 => (blob [0x2030c1c2c3c0c0c0,0x3200401122334410,0x1122332022c0c123,0x4411223322000044,0xc015c1c100220400,0x1122331111c01011,0x11000022000044])
  | _ => (blob [0x2030c1c2c3c0c0c0,0x3200401122334410,0x1122330000441122,0x4411223300000044,0xc015c1c100000400,0x1111111011])
def q12z2 : Nat → Nat
  | 0 => (blob [0x2030c1c2c3c0c0c0,0x3300401122334410,0x1122330000441122,0x4411223300000044,0xc015c1c100000400,0x1111111011])
  | 1 => (blob [0x2233c1c2c3c0c0c0,0x3200401122334411,0x1020302022c0c123,0x4411223322000044,0x4411223300220000,0x15c1c10000220400,0x111111c01011c0])
  | 2 => (blob [0x2233c1c2c3c0c0c0,0x3300401122334411,0x1020300000441122,0x4411223300000044,0xc015c1c100000400,0x1111111011])
  | 3 => (blob [0x2233c1c2c3c0c0c0,0x3000401122334411,0x1122320000441020,0x4411223300000044,0xc015c1c100000400,0x1111111011])
  | 4 => (blob [0x2233112233c0c0c0,0x3300001122330011,0xc123320000001122,0x410203020222022,0x11223322000000,0x15c1c10022040004,0x1111c010111011])
  | 5 => (blob [0x2233112233c0c0c0,0x3200001122330011,0x102030202022c123,0x11223322000004,0x11223300220404,0x220000])
  | 6 => (blob [0x2233112233c0c0c0,0x3300001122330011,0x1020300000001122,0x11223300000004,0x1115c1c100040404,0x1111101010])
  | 7 => (blob [0x2233112233c0c0c0,0x332022c123320011,0x1122332200001122,0x1115c1c100220400,0x1111c010])
  | 8 => (blob [0x203041c2c32233c0,0x3300440022334400,0x2123320000400122,0x44002233202222c0,0x4544c0c022000000,0x11c1c144c2444440,0x5111c0101111c0])
  | 9 => (blob [0x203041c2c32233c0,0x3300400122334440,0x2123320000400122,0x44002030202022c0,0x4400223322000000,0x11c1c10022000000,0x331111c0101011c0,0x22000000440022,0x1100])
  | 10 => (blob [0x203041c2c32233c0,0x3300400122334400,0x2123320000404122,0x44002030202022c0,0x4400223322000000,0x11c1c10022000000,0x331111c0101011c0,0x22000000440022,0x1100])
  | _ => (blob [0x203041c2c32233c0,0x3300400122334400,0x22320000400122,0x4400203000000044,0x4400223302000000,0x11c1c10000000000,0x111111101011c0])
def q12z3 : Nat → Nat
  | 0 => (blob [0x203041c2c32233c0,0x3300400122334400,0x122330000400122,0x4400203000000040,0x4400223300000000,0x11c1c10000000000,0x111110101011c0])
  | 1 => (blob [0x203041c2c32233c0,0x3300400122334400,0x20300000400122,0x4400223200000044,0x4400223300000002,0x11c1c10000000000,0x111111101011c0])
  | 2 => (blob [0x203041c2c32233c0,0x3200400122334400,0x22332022c02123,0x4400223322000044,0x4544c0c000220000,0x11c1c14444c24440,0x511111c01011c0])
  | 3 => (blob [0x203041c2c32233c0,0x3200400122334400,0x22332022c02123,0x4400223322000044,0x4544c0c000220000,0x11c1c14444c24440,0x511111c01011c0])
  | 4 => (blob [0x203041c2c32233c0,0x3200400122334400,0x22332022c02123,0x4400223322000044,0xc011c1c100220000,0x1111c01011])
  | 5 => (blob [0x203041c2c32233c0,0x3300400122334400,0x22330000400122,0x4544c0c000000044,0xc011c1c144444440,0x5111101011])
  | 6 => (blob [0x203041c2c32233c0,0x3300400122334400,0x2123320000410022,0x44002233212022c0,0x4544c0c022000000,0x11c1c144c2444440,0x5111c0111011c0])
  | 7 => (blob [0x203041c2c32233c0,0x3200400122334400,0x22332022c02123,0x4400223322000044,0x4544c0c000220000,0x11c1c14444c24440,0x511111c01011c0])
  | 8 => (blob [0x203041c2c32233c0,0x3200400122334400,0x22332022c02123,0x4400223322000044,0x4544c0c000220000,0x11c1c14444c24440,0x511111c01011c0])
  | 9 => (blob [0x203041c2c32233c0,0x3200400122334400,0x22332022c02123,0x4400223322000044,0xc011c1c100220000,0x1111c01011])
  | 10 => (blob [0x203041c2c32233c0,0x3200400122334400,0x22330000440022,0x4544c0c000000044,0xc011c1c144424440,0x5111111011])
  | _ => (blob [0x203041c2c32233c0,0x3300400122334400,0x22330000440022,0x4544c0c000000044,0xc011c1c144444440,0x5111111011])
def q12z4 : Nat → Nat
  | 0 => (blob [0x223341c2c32233c0,0x3200400122334001,0x20302020c02123,0x4544c0c022000044,0x4400213140c24444,0x22334101220000,0x440022000044])
  | 1 => (blob [0x223341c2c32233c0,0x3200400122334001,0x20302020c02123,0x4400223322000044,0x4400213100220000,0x1220000])
  | 2 => (blob [0x223341c2c32233c0,0x3300400122334001,0x20300000400122,0x4544c0c000000044,0x4400213140444444,0x4101000000])
  | 3 => (blob [0x223341c2c32233c0,0x3320c02123324001,0x44c0c02200440022,0x4400213144c24445,0x41002200])
  | 4 => (blob [0x223341c2c32233c0,0x3200400122334400,0x20302022c02123,0x4400223322000044,0x4544c0c000220000,0x11c1c14440c24444,0x511111c01011c0])
  | 5 => (blob [0x223341c2c32233c0,0x3200400122334400,0x20302022c02123,0x4400223322000044,0x4544c0c000220000,0x11c1c14440c24444,0x511111c01011c0])
  | 6 => (blob [0x223341c2c32233c0,0x3200400122334400,0x20302022c02123,0x4400223322000044,0xc011c1c100220000,0x1111c01011])
  | 7 => (blob [0x223341c2c32233c0,0x3300400122334400,0x20300000440022,0x4544c0c000000044,0xc011c1c140444444,0x5111111011])
  | 8 => (blob [0x223341c2c32233c0,0x3000400122334400,0x22320000440020,0x4544c0c000000044,0xc011c1c142404444,0x5111111011])
  | 9 => (blob [0x22330022332233c0,0x3300000122330000,0x2123320000000122,0x400203020202222,0x4444c0c022000000,0x11c1c140c2444444,0x5111c010101111])
  | 10 => (blob [0x22330022332233c0,0x3300000022330001,0x2123320000000122,0x400203020222022,0x4444c0c022000000,0x11c1c140c2444444,0x5111c010111011])
  | _ => (blob [0x22330022332233c0,0x3200000122330001,0x20302020222123,0x4444c0c022000004,0x223340c24444,0x4400220000])
def q12z5 : Nat → Nat
  | 0 => (blob [0x22330022332233c0,0x3200000122330001,0x20302020222123,0x223322000004,0x1111c1c100220000,0x1111c01010])
  | 1 => (blob [0x22330022332233c0,0x3300000122330001,0x20300000000122,0x4444c0c000000004,0x1111c1c140444444,0x5111101010])
  | 2 => (blob [0x22330022332233c0,0x3320222123320001,0x44c0c02200000022,0x1111c1c144c24444,0x5111c010])
  | 3 => (blob [0x2233442030c2c3c0,0x3300004022330044,0xc023320000004022,0x44203020202222,0x4044223322000000,0xc0c1c10022000041,0x1111c010101111])
  | 4 => (blob [0x2233442030c2c3c0,0x3300004022330040,0xc023320001004122,0x44203021202022,0x44223322000000,0xc0c1c10022444000,0x1111c011101011])
  | 5 => (blob [0x2233442030c2c3c0,0x3200004022330040,0x442030202022c023,0x44223322000000,0x44223300220000,0xc0c1c14140220000,0x111111c0101011])
  | 6 => (blob [0x30c140c311c033,0x3200401100334410,0x1100332022c0c120,0x4411003322000044,0x45c044c000220000,0x1102314444c24440,0x41000022020142])
  | 7 => (blob [0x30c140c311c033,0x3200401100334410,0x1100332022c0c120,0x4411003322000044,0x45c044c000220000,0x1102314444c24440,0x41000022020142])
  | 8 => (blob [0x30c140c311c033,0x3300401100334410,0x1100330000441100,0x45c044c000000044,0x4211023144444440,0x4100000201])
  | 9 => (blob [0x33c140c311c033,0x3200421102334411,0x1000302222c0c120,0x4411003322000044,0x45c044c000220000,0x1510c14440c24444,0x511111c01111c0])
  | 10 => (blob [0x33c140c311c033,0x3300421102334411,0x1000300000441100,0x45c044c000000044,0xc01510c140444444,0x5111111111])
  | _ => (blob [0x3011023311c033,0x3200021100330410,0x110033202222c120,0x11003322000000,0x44c044c000220000,0x1510c14444c24440,0x511111c0101111])
def q12z6 : Nat → Nat
  | 0 => (blob [0x3011023311c033,0x3300021100330410,0x1100330000001100,0x44c044c000000000,0x111510c144444440,0x5111111011])
  | 1 => (blob [0x30c142c311c033,0x3300401102334410,0x1100320000401102,0x4410003000000044,0xc4c155c102000000,0x5155545451])
  | 2 => (blob [0x30c142c311c033,0x3200401102334410,0x1100332022c0c122,0x4411003322000044,0x45c044c000220000,0x1511c14444c24440,0x511111c01011c0])
  | 3 => (blob [0x30c142c311c033,0x3200401102334410,0x1100332022c0c122,0xc4c155c122000044,0x55c25451])
  | 4 => (blob [0x30c142c311c033,0x3200401102334410,0x1100330000441100,0x45c044c000000044,0xc01511c144424440,0x5111111011])
  | 5 => (blob [0x30c142c311c033,0x3300401102334410,0x1100330000441100,0x45c044c000000044,0xc01511c144444440,0x5111111011])
  | 6 => (blob [0x233c142c311c033,0x3200401102334011,0x1000300000441100,0xc4c155c102000044,0x51555454])
  | 7 => (blob [0x33c142c311c033,0x3200401102334411,0x1000302022c0c122,0x4411003322000044,0x45c044c000220000,0x1511c14440c24444,0x511111c01011c0])
  | 8 => (blob [0x33c142c311c033,0x3300401102334411,0x1000300000441100,0x45c044c000000044,0xc01511c140444444,0x5111111011])
  | 9 => (blob [0x33c142c311c033,0x3000401102334411,0x1100320000441000,0x45c044c000000044,0xc01511c142404444,0x5111111011])
  | 10 => (blob [0x33c142c311c033,0x3200401102334411,0xc044c00000441100,0xc01511c142444445,0x51111011])
  | _ => (blob [0x233c142c311c033,0x3300441100324011,0xc044c00000441100,0xc01511c144424445,0x51111110])
def q12z7 : Nat → Nat
  | 0 => (blob [0x1133441030c1c3c0,0x3200004011330040,0x441030202022c0c1,0x44113322000000,0x142113100220404,0x4411330001220202,0x22000000])
  | 1 => (blob [0x1133441030c1c3c0,0x3200004011330040,0x441030202022c0c1,0x44113322000000,0x142113100220404,0x4411330001220202,0x22000400])
  | 2 => (blob [0x1133441030c1c3c0,0x332022c0c1320040,0x4411332200004411,0x142113100220400,0x2202])
  | 3 => (blob [0x11330011331133c0,0x30202022c1320000,0x11332200000410,0x200113100220404,0x12202])
  | 4 => (blob [0x20c140c211c022,0x2200401100224410,0x1000200000401100,0xc01510c100000044,0x4411002211101011,0x1100221132000002,0x32110000000244])
  | 5 => (blob [0x20c140c211c022,0x2300401100224410,0x1100222022c0c120,0x4411002222000044,0x45c044c000220000,0x1103214444c24440,0x41000022030143])
  | 6 => (blob [0x20c140c211c022,0x2300401100224410,0x1100222022c0c120,0x4411002222000044,0x45c044c000220000,0x1103214444c24440,0x41000022030143])
  | 7 => (blob [0x20c140c211c022,0x2200401100224410,0x1100220000441100,0x45c044c000000044,0x4311032144424440,0x4100000301])
  | 8 => (blob [0x20c140c211c022,0x2200401100224410,0x1100220000441100,0x45c044c000000044,0x4311032144444440,0x4100000301])
  | 9 => (blob [0x22c140c211c022,0x2000401100224011,0x1100210000441000,0x4411042201000044,0x4411002200020404,0x20000])
  | 10 => (blob [0x22c140c211c022,0x2300431103224411,0x1000202222c0c120,0x4411002222000044,0x45c044c000220000,0x1510c14440c24444,0x511111c01111c0])
  | _ => (blob [0x22c140c211c022,0x2000431103224411,0x1100220000441000,0x45c044c000000044,0xc01510c142404444,0x5111111111])
def q12z8 : Nat → Nat
  | 0 => (blob [0x22c140c211c022,0x2200431103224411,0xc044c00000441100,0xc01510c142444445,0x51111111])
  | 1 => (blob [0x22c140c211c022,0x2200441100224011,0xc044c00000441100,0x4311032144424445,0x41000003])
  | 2 => (blob [0x2011032211c022,0x2300031100220410,0x110022202222c120,0x11002222000000,0x44c044c000220000,0x1510c14444c24440,0x511111c0101111])
  | 3 => (blob [0x2011032211c022,0x2200031100220410,0x1100220000001100,0x44c044c000000000,0x111510c144424440,0x5111111011])
  | 4 => (blob [0x2211032211c022,0x2200001100220311,0xc044c00000001100,0x111510c144424444,0x51111110])
  | 5 => (blob [0x2244002040c222,0x2200004000220040,0x4400200000024400,0x244002232000000,0x404544c000310000,0xc010c14240424444,0x51111111101011])
  | 6 => (blob [0x20c143c211c022,0x2200401103224410,0x1100220000401103,0x4410002000000044,0xc4c155c102000000,0x5155545451])
  | 7 => (blob [0x20c143c211c022,0x2300401103224410,0x1100222022c0c122,0x4411002222000044,0x45c044c000220000,0x1511c14444c24440,0x511111c01011c0])
  | 8 => (blob [0x20c143c211c022,0x2300401103224410,0x1100222022c0c122,0xc4c155c122000044,0x55c25451])
  | 9 => (blob [0x20c143c211c022,0x2200401103224410,0x1100220000441100,0x45c044c000000044,0xc01511c144424440,0x5111111011])
  | 10 => (blob [0x20c143c211c022,0x2200401103224410,0x1100220000441100,0x45c044c000000044,0xc01511c144444440,0x5111111011])
  | _ => (blob [0x22c143c211c022,0x2300401103224411,0x1000202022c0c122,0x4411002222000044,0x45c044c000220000,0x1511c14440c24444,0x511111c01011c0])
def q12z9 : Nat → Nat
  | 0 => (blob [0x22c143c211c022,0x2200401103224411,0x1000200000441100,0x45c044c000000044,0xc01511c140444444,0x5111111011])
  | 1 => (blob [0x22c143c211c022,0x2000401103224411,0x1100220000441000,0x45c044c000000044,0xc01511c142404444,0x5111111011])
  | 2 => (blob [0x1122441020c1c2c0,0x2300004011220040,0x441020202022c0c1,0x44112222000000,0x143112100220404,0x4411220001220303,0x22000000])
  | 3 => (blob [0x1122441020c1c2c0,0x2300004011220040,0x441020202022c0c1,0x44112222000000,0x143112100220404,0x4411220001220303,0x22000400])
  | 4 => (blob [0x1122441020c1c2c0,0x2200004011220040,0x4410200000004411,0x44112202000000,0x44112200000404,0xc015c10000000000,0x11111111101011])
  | 5 => (blob [0x1122441020c1c2c0,0x2200004011220040,0x4410200000004411,0x44112202000000,0x143112100000404,0x1000303])
  | 6 => (blob [0x1122441020c1c2c0,0x2200004011220040,0x4410200000004011,0x44112200000000,0x44112200040404,0xc015c10000000000,0x11111110101011])
  | 7 => (blob [0x1122441020c1c2c0,0x2000004011220040,0x4411220000004410,0x44112200000002,0x44112200000404,0xc015c10000000000,0x11111111101011])
  | 8 => (blob [0x1122441020c1c2c0,0x222022c0c1230040,0x4411222200004411,0x44112200220400,0x11c015c100002200,0x111111c010])
  | 9 => (blob [0x1122441020c1c2c0,0x222022c0c1230040,0x4411222200004411,0x143112100220400,0x2203])
  | 10 => (blob [0x1122441122c1c2c0,0x202022c0c1230040,0x4411222200004410,0x44112200220400,0x11c015c100002200,0x111111c010])
  | _ => (blob [0x204441c2002222,0x2200400001224400,0x220000400001,0x4400002000000044,0x454444c002000000,0x1111c14042444440,0x511111101011c0])
def q12z10 : Nat → Nat
  | 0 => (blob [0x204441c2002222,0x2200400001224400,0x1220000400001,0x4400002000000040,0x454444c000000000,0x1111c14044444440,0x511110101011c0])
  | 1 => (blob [0x204441c2002222,0x2200400001224400,0x200000400001,0x4400002200000044,0x454444c000000002,0x1111c14240444440,0x511111101011c0])
  | 2 => (blob [0x204441c2002222,0x2300400001224400,0x222022c02221,0x454444c022000044,0xc01111c144c24440,0x5111c01011])
  | 3 => (blob [0x204441c2002222,0x2300400001224400,0x222022c02221,0x454444c022000044,0xc01111c144c24440,0x5111c01011])
  | 4 => (blob [0x1224441c2002222,0x2300400001224000,0x202020c02221,0x454444c022000044,0x4400002140c24444,0x4101220000])
  | 5 => (blob [0x224441c2002222,0x2300400001224400,0x202022c02221,0x454444c022000044,0xc01111c140c24444,0x5111c01011])
  | 6 => (blob [0x122000022002222,0x2300000001220000,0x202020222221,0x444444c022000004,0x111111c140c24444,0x5111c01010])
  | 7 => (blob [0x12244002041c222,0x2300004001220040,0x440020202022c021,0x44002222000000,0x44002200220000,0xc011c10000220000,0x111111c0101011])
  | 8 => (blob [0x312244302044c222,0x2200004000220044,0xc022230000004000,0x44002020202222,0x404544c022000000,0xc011c140c2444444,0x5111c010101111])
  | 9 => (blob [0x2244002044c222,0x2300004000220040,0x443020202022c022,0x44312222000000,0x404544c000220000,0xc011c14440c24444,0x511111c0101011])
  | 10 => (blob [0x2244002044c222,0x2300004000220040,0x440020202022c022,0x44312222000000,0x11c011c100220000,0x1111c01010])
  | _ => (blob [0x1100441000c14011,0x2000004011000040,0x441000202022c0c1,0x4045c04422000000,0x144110040c24444,0x4211024101223000,0x33440022000200])
def q12z11 : Nat → Nat
  | 0 => (blob [0x1100041000110311,0x202222c1200003,0x44c0442200000011,0x100110244c24440,0x41002202])
  | 1 => (blob [0x1100041000110211,0x202222c1200002,0x44c0442200000011,0x100110344c24440,0x41002203])
  | 2 => (blob [0x1100041000110011,0x200003011000000,0x22c1200002003311,0x4100022202022,0x4044c04422000000,0x11151040c2444444,0x5111c011101011])
  | 3 => (blob [0x1100001100110011,0x202022c1200000,0x44c0442200000410,0x200110240c24444,0x110041012202,0x41012200])
  | 4 => (blob [0x1103441000c14311,0x2022c0c1220040,0x45c0442200004411,0x142110044c24440,0x41002202])
  | 5 => (blob [0x1100441100c14311,0x2222c0c1220042,0x45c0442200004410,0x11c0151140c24444,0x5111c011])
  | 6 => (blob [0x1103041000110011,0x202222c1220002,0x44c0442200000011,0x1111151144c24440,0x5111c010])
  | 7 => (blob [0x1102441000c14211,0x4011020040,0x4410000000004411,0x4045c04402000000,0x143110040424444,0x4101000303])
  | 8 => (blob [0x1102441000c14211,0x3004311000040,0x4411000000004410,0x4045c04400000002,0x11c0151142404444,0x5111111110])
  | 9 => (blob [0x1102441000c14211,0x3004311000040,0x45c0440000024411,0x11c0151142444440,0x51111110])
  | 10 => (blob [0x1102441000c14211,0x2022c0c1220040,0x45c0442200004411,0x143110044c24440,0x41002203])
  | _ => (blob [0x1102401102c14211,0x4411000040,0x45c0440200004410,0x343110040424444,0x41010003])
def q12z12 : Nat → Nat
  | 0 => (blob [0x1100441100c14211,0x2222c0c1220043,0x45c0442200004410,0x11c0151140c24444,0x5111c011])
  | 1 => (blob [0x1102041000110011,0x311020003,0x410000000000011,0x4044c04402000000,0x1111151140424444,0x5111111010])
  | 2 => (blob [0x1102041000110011,0x202222c1220003,0x44c0442200000011,0x1111151144c24440,0x5111c010])
  | 3 => (blob [0x1102031102110011,0x11000003,0x44c0440200000410,0x1011151140424444,0x51111110])
  | 4 => (blob [0x40110040114410c1,0x10202022c0c10000,0x44112200000044,0x441100220404,0x201421100002200,0x12202])
  | _ => (blob [0x40110040114410c1,0x10202022c0c10000,0x44112200000044,0x201421100220404,0x1441100012202,0x12200])
def zq12 (i : Nat) : Nat :=
  match i / 12 with
  | 0 => q12z0 (i % 12)
  | 1 => q12z1 (i % 12)
  | 2 => q12z2 (i % 12)
  | 3 => q12z3 (i % 12)
  | 4 => q12z4 (i % 12)
  | 5 => q12z5 (i % 12)
  | 6 => q12z6 (i % 12)
  | 7 => q12z7 (i % 12)
  | 8 => q12z8 (i % 12)
  | 9 => q12z9 (i % 12)
  | 10 => q12z10 (i % 12)
  | 11 => q12z11 (i % 12)
  | _ => q12z12 (i % 12)
def q11z0 : Nat → Nat
  | 0 => (blob [0xc2c311c0c02233c0,0x33c0c1202332c140,0x22332244110022,0xc044c0c000224411,0x110021314444c245,0x22334100002244,0x440000224411])
  | 1 => (blob [0xc2c311c0c02233c0,0x334011002233c140,0x22332044110022,0xc044c0c000224411,0x1100213144444445,0x4100000044])
  | 2 => (blob [0x223311c0c02233c0,0x3200110022331100,0x22332022c12023,0x1100223322000011,0xc044c0c000220000,0x22334444c24444,0x44000022000011])
  | 3 => (blob [0x223311c0c02233c0,0x3200110022331100,0x22332022c12023,0x1100223322000011,0xc044c0c000220000,0x10c1c14444c24444,0x511111c0101115])
  | 4 => (blob [0x223311c0c02233c0,0x3300110022331100,0x22330000110022,0x1100223300000011,0xc044c0c000000000,0x10c1c14444444444,0x51111110101115])
  | 5 => (blob [0x223311c0c02233c0,0x3300110022331100,0x22330000110022,0xc044c0c000000011,0x1100223344444444,0x4400000000])
  | 6 => (blob [0x223311c0c02233c0,0x3200110022331100,0x22332222c12023,0x1100223322000011,0xc044c0c000220000,0x10c1c14444c24444,0x511111c0111115])
  | 7 => (blob [0x223311c0c02233c0,0x3300110022331100,0x22332220110022,0xc044c0c000000011,0x1510c1c144444444,0x5111101111])
  | 8 => (blob [0x223311c0c02233c0,0x3300110022331100,0x22332000110022,0xc044c0c000220011,0x1510c1c144444444,0x5111111011])
  | 9 => (blob [0x223311c0c02233c0,0x3200110022331100,0x22332220c12023,0xc044c0c022000011,0x1100223344c24444,0x4400221110])
  | 10 => (blob [0x223311c0c02233c0,0x3320c12023321100,0x22332200110022,0xc044c0c000220011,0x110022334444c244,0x4411102200])
  | _ => (blob [0x223311c0c02233c0,0x3300110022331100,0x20300022110022,0xc044c0c000000010,0x1100223340444444,0x4400000011])
def q11z1 : Nat → Nat
  | 0 => (blob [0x2030c1c2c3c0c0c0,0x3300401122334410,0x1122330000441122,0x4411223300000044,0xc015c1c100000400,0x1122331111111011,0x11000000000044])
  | 1 => (blob [0x2030c1c2c3c0c0c0,0x3300401122334410,0x1122330000441122,0x4411223322200044,0xc015c1c100000400,0x1111111011])
  | 2 => (blob [0x2030c1c2c3c0c0c0,0x3322c0c123324410,0x1122332200441122,0x4411223300220044,0xc015c1c100002200,0x112233111111c011,0x11000000220044])
  | 3 => (blob [0x2030c1c2c3c0c0c0,0x3300401122334410,0x1122332000441122,0x4411223300220044,0xc015c1c100000400,0x1111111011])
  | 4 => (blob [0x2233112233c0c0c0,0x3200001122330011,0x112233222022c123,0x11223322000000,0x1115c1c100220004,0x1111c01110])
  | 5 => (blob [0x2233112233c0c0c0,0x3300001122330011,0x1020300000001122,0x11223300000004,0x11223300040404])
  | 6 => (blob [0x2233112233c0c0c0,0x332022c123320011,0x1122332200001122,0x11223300220000,0x1115c1c100002204,0x111111c010])
  | 7 => (blob [0x2233112233c0c0c0,0x332022c123320011,0x1122332200001122,0x11223300220000,0x1115c1c100002204,0x111111c010])
  | 8 => (blob [0x2233112233c0c0c0,0x332022c123320011,0x1122332200001122,0x11223300220400,0x2200])
  | 9 => (blob [0x2233112233c0c0c0,0x3300001122330011,0x1122330000001122,0x1115c1c100040400,0x11111010])
  | 10 => (blob [0x2233112233c0c0c0,0x3300001122330011,0x1020300022201122,0x11223300000004,0x1115c1c100040400,0x1111101011])
  | _ => (blob [0x2233112233c0c0c0,0x3200001122330011,0x102030202220c123,0x411223322000000,0x1011223300220400,0x220011])
def q11z2 : Nat → Nat
  | 0 => (blob [0x203041c2c32233c0,0x3300440022334400,0x22330000400122,0x4400223300000044,0x4544c0c000000000,0x11c1c14444444440,0x511111101111c0])
  | 1 => (blob [0x203041c2c32233c0,0x3200400122334400,0x22332022c02123,0x4400223322000044,0x4400223300220000,0x11c1c10000220000,0x111111c01011c0])
  | 2 => (blob [0x203041c2c32233c0,0x3200400122334400,0x22332022c02123,0x4400223322000044,0x4544c0c000220000,0x11c1c14444c24440,0x511111c01011c0])
  | 3 => (blob [0x203041c2c32233c0,0x3300400122334400,0x22330000400122,0x4400223300000044,0x4544c0c000000000,0x11c1c14444444440,0x511111101011c0])
  | 4 => (blob [0x203041c2c32233c0,0x3300400122334400,0x22330000400122,0x4400223300000044,0xc011c1c100000000,0x1111101011])
  | 5 => (blob [0x203041c2c32233c0,0x3300400122334400,0x22330000410022,0x4400223300000044,0x4544c0c000000000,0x11c1c14444444440,0x511111111011c0])
  | 6 => (blob [0x203041c2c32233c0,0x3200400122334400,0x22332022c02123,0x4400223322000044,0x4400223300220000,0x11c1c10000220000,0x111111c01011c0])
  | 7 => (blob [0x203041c2c32233c0,0x3200400122334400,0x22332022c02123,0x4400223322000044,0x4400223300220000,0x11c1c10000220000,0x111111c01011c0])
  | 8 => (blob [0x203041c2c32233c0,0x3200404122334400,0x22332022c02123,0x4400223322000044,0xc011c1c100220000,0x22331111c01011,0x11000022000044])
  | 9 => (blob [0x203041c2c32233c0,0x3200400122334400,0x22330000440022,0x4400223300000044,0xc011c1c100000000,0x1111111011])
  | 10 => (blob [0x203041c2c32233c0,0x3300400122334400,0x22330000440022,0x4400223300000044,0xc011c1c100000000,0x1111111011])
  | _ => (blob [0x203041c2c32233c0,0x3300400122334400,0x22330000440022,0x4544c0c022200044,0xc011c1c144444440,0x5111111011])
def q11z3 : Nat → Nat
  | 0 => (blob [0x203041c2c32233c0,0x3200410022334400,0x22332122c02123,0x4400223322000044,0x4544c0c000220000,0x11c1c14444c24440,0x511111c01111c0])
  | 1 => (blob [0x203041c2c32233c0,0x3300400122334400,0x22332000440022,0x4544c0c000220044,0xc011c1c144444440,0x5111111011])
  | 2 => (blob [0x223341c2c32233c0,0x3200400122334400,0x22332022c02123,0x4400223322000044,0x4544c0c000220000,0x11c1c14444c24444,0x511111c01011c0])
  | 3 => (blob [0x223341c2c32233c0,0x3300400122334001,0x20300000400122,0x4400223300000044,0x4400213100000000,0x1000000])
  | 4 => (blob [0x223341c2c32233c0,0x3320c02123324001,0x22332200440022,0x4544c0c000220044,0x440021314444c244,0x4100002200])
  | 5 => (blob [0x223341c2c32233c0,0x3320c02123324001,0x22332200440022,0x4544c0c000220044,0x440021314444c244,0x4100002200])
  | 6 => (blob [0x223341c2c32233c0,0x3320c02123324001,0x44c0c02200440022,0x4400213144c24445,0x4400223341002200,0x44002200])
  | 7 => (blob [0x223341c2c32233c0,0x3320c02123324001,0x22332200440022,0x4400213100220044,0x2200])
  | 8 => (blob [0x223341c2c32233c0,0x3300400122334001,0x44c0c00000440022,0x4400213144444445,0x41000000])
  | 9 => (blob [0x223341c2c32233c0,0x3200400122334400,0x20302022c02123,0x4400223322000044,0x4400223300220000,0x11c1c10000220000,0x111111c01011c0])
  | 10 => (blob [0x223341c2c32233c0,0x3200400122334400,0x22332022c02123,0x4400223322000044,0x4544c0c000220000,0x11c1c14444c24444,0x511111c01011c0])
  | _ => (blob [0x223341c2c32233c0,0x3300400122334400,0x20300000440022,0x4400223300000044,0x4544c0c000000000,0x11c1c14440444444,0x511111111011c0])
def q11z4 : Nat → Nat
  | 0 => (blob [0x223341c2c32233c0,0x3300400122334400,0x20300000440022,0x4400223300000044,0xc011c1c100000000,0x1111111011])
  | 1 => (blob [0x223341c2c32233c0,0x3000400122334400,0x22320000440020,0x4400223300000044,0xc011c1c100000000,0x1111111011])
  | 2 => (blob [0x22330022332233c0,0x3300000122330000,0x122330000000122,0x400203000000000,0x4444c0c000000000,0x11c1c14044444444,0x51111010101111])
  | 3 => (blob [0x22330022332233c0,0x3200000122330000,0x22332022222123,0x4444c0c022000000,0x1111c1c144c24444,0x5111c01011])
  | 4 => (blob [0x22330022332233c0,0x3300000022330001,0x2123320000000122,0x400203020222022,0x223322000000,0x11c1c10022000000,0x1111c010111011])
  | 5 => (blob [0x22330022332233c0,0x3200000022330001,0x22332220222123,0x4444c0c022000000,0x1111c1c144c24444,0x5111c01110])
  | 6 => (blob [0x22330022332233c0,0x3200000122330001,0x20302020222123,0x223322000004,0x223300220000,0x220000])
  | 7 => (blob [0x22330022332233c0,0x3300000122330001,0x20300000000122,0x4444c0c000000004,0x223340444444,0x4400000000])
  | 8 => (blob [0x22330022332233c0,0x3300000122330001,0x20300000000122,0x223300000004,0x1111c1c100000000,0x1111101010])
  | 9 => (blob [0x22330022332233c0,0x3320222123320001,0x22332200000022,0x4444c0c000220000,0x1111c1c14444c244,0x511111c010])
  | 10 => (blob [0x22330022332233c0,0x3320222123320001,0x22332200000022,0x4444c0c000220000,0x1111c1c14444c244,0x511111c010])
  | _ => (blob [0x22330022332233c0,0x3320222123320001,0x22332200000022,0x4444c0c000220000,0x1111c1c14444c244,0x511111c010])
def q11z5 : Nat → Nat
  | 0 => (blob [0x22330022332233c0,0x3320222123320001,0x44c0c02200000022,0x223344c24444,0x44002200])
  | 1 => (blob [0x22330022332233c0,0x3320222123320001,0x22332200000022,0x1111c1c100220000,0x1111c010])
  | 2 => (blob [0x22330022332233c0,0x3300000122330001,0x44c0c00000000022,0x1111c1c144444444,0x51111010])
  | 3 => (blob [0x22330022332233c0,0x3300000122330000,0x20300022200122,0x4444c0c000000004,0x1111c1c140444444,0x5111101011])
  | 4 => (blob [0x22330022332233c0,0x3300000022330001,0x2123320000000122,0x203020222022,0x4444c0c022000000,0x11c1c140c2444444,0x5111c010111011])
  | 5 => (blob [0x22330122332233c0,0x3200000122330000,0x20302022202123,0x4444c0c022000000,0x1000223340c24444,0x4400220011])
  | 6 => (blob [0x2233442030c2c3c0,0x3200004022330044,0x442233202222c023,0x4044223322000000,0x11c0c1c100220041,0x1111c01011])
  | 7 => (blob [0x2233442030c2c3c0,0x332022c023320040,0x4422332200004422,0x44223300220000,0x11c0c1c144402200,0x111111c010])
  | 8 => (blob [0x2233442030c2c3c0,0x3200004122330040,0x442233212022c023,0x44223322000000,0x11c0c1c100224440,0x1111c01110])
  | 9 => (blob [0x2233442233c2c3c0,0x302022c023320040,0x4422332200004420,0x44223300220000,0x11c0c1c141402200,0x111111c010])
  | 10 => (blob [0x30c140c311c033,0x3300401100334410,0x1100330000441100,0x45c044c022200044,0x4211023144444440,0x4100000201])
  | _ => (blob [0x233c140c311c033,0x3000441100334211,0x1100332000441000,0x45c044c000220044,0xc01510c144404444,0x5111111111])
def q11z6 : Nat → Nat
  | 0 => (blob [0x3011023311c033,0x3300021100330410,0x1100330020001100,0x44c044c022000000,0x111510c144444440,0x5111111011])
  | 1 => (blob [0x30c142c311c033,0x3200401102334410,0x1100330000441100,0xc4c155c100000044,0x55555451])
  | 2 => (blob [0x30c142c311c033,0x3300401102334410,0x1100330000441100,0xc4c155c100000044,0x55555451])
  | 3 => (blob [0x233c142c311c033,0x3300441100324011,0xc155c10000441100,0x555554c4])
  | 4 => (blob [0x1133441030c1c3c0,0x332022c0c1320040,0x4411332200004411,0x44113300220000,0x142113100002204,0x2202])
  | 5 => (blob [0x1133441030c1c3c0,0x332022c0c1320040,0x4411332200004411,0x44113300220000,0x142113100002204,0x2202])
  | 6 => (blob [0x1133441030c1c3c0,0x332022c0c1320040,0x4411332200004411,0x142113100220400,0x44113300002202,0x2200])
  | 7 => (blob [0x1133441030c1c3c0,0x3300004411330040,0x4411330000004411,0x142113100000400,0x2])
  | 8 => (blob [0x20c140c211c022,0x2200401100224410,0x1100220020441100,0x45c044c022000044,0x4311032144444440,0x4100000301])
  | 9 => (blob [0x20c143c211c022,0x2200401103224410,0x1100220000441100,0xc4c155c100000044,0x55555451])
  | 10 => (blob [0x20c143c211c022,0x2200401103224410,0x1100220000441100,0xc4c155c100000044,0x55555451])
  | _ => (blob [0x20c143c211c022,0x2200401103224410,0x1100220020441100,0x45c044c022000044,0xc01511c144444440,0x5111111011])
def q11z7 : Nat → Nat
  | 0 => (blob [0x322c143c211c022,0x2000441100224011,0x1100222000441000,0x45c044c000220044,0xc01511c144404444,0x5111111110])
  | 1 => (blob [0x1122441020c1c2c0,0x222022c0c1230040,0x4411222200004411,0x44112200220000,0x44112200002204,0xc015c10000002200,0x11111111c01011])
  | 2 => (blob [0x1122441020c1c2c0,0x222022c0c1230040,0x4411222200004411,0x44112200220000,0x143112100002204,0x2203])
  | 3 => (blob [0x1122441020c1c2c0,0x222022c0c1230040,0x4411222200004411,0x44112200220000,0x44112200002204,0xc015c10000002200,0x11111111c01011])
  | 4 => (blob [0x1122441020c1c2c0,0x222022c0c1230040,0x4411222200004411,0x44112200220000,0x143112100002204,0x2203])
  | 5 => (blob [0x1122441020c1c2c0,0x222022c0c1230040,0x4411222200004411,0x143112100220400,0x44112200002203,0x2200])
  | 6 => (blob [0x1122441020c1c2c0,0x2200004411220040,0x4411220000004411,0x44112200000400,0x11c015c100000000,0x1111111110])
  | 7 => (blob [0x1122441020c1c2c0,0x2200004411220040,0x4411220000004411,0x143112100000400,0x3])
  | 8 => (blob [0x1122441020c1c2c0,0x2200004411220040,0x4411220000004411,0x44112200000400,0x11c015c100000000,0x1111111110])
  | 9 => (blob [0x1122441122c1c2c0,0x202022c0c1230040,0x4411222200004410,0x44112200220000,0x44112200002204,0xc015c10000002200,0x11111111c01011])
  | 10 => (blob [0x1122441122c1c2c0,0x2000004411220040,0x4411220000004410,0x44112200000400,0x11c015c100000000,0x1111111110])
  | _ => (blob [0x1122441122c1c2c0,0x2200004410200040,0x4411220000004411,0x44112200000400,0x11c015c100000000,0x1111111110])
def q11z8 : Nat → Nat
  | 0 => (blob [0x204441c2002222,0x2300400001224400,0x222022c02221,0x4400002222000044,0x454444c000220000,0x1111c14444c24440,0x511111c01011c0])
  | 1 => (blob [0x204441c2002222,0x2200400001224400,0x220000400001,0x454444c000000044,0xc01111c144444440,0x5111101011])
  | 2 => (blob [0x204441c2002222,0x2300400001224400,0x222022c02221,0x4400002222000044,0x454444c000220000,0x1111c14444c24440,0x511111c01011c0])
  | 3 => (blob [0x204441c2002222,0x2300400001224400,0x222022c02221,0x4400002222000044,0x454444c000220000,0x1111c14444c24440,0x511111c01011c0])
  | 4 => (blob [0x204441c2002222,0x2200400001224400,0x220000440000,0x454444c000000044,0xc01111c144424440,0x5111111011])
  | 5 => (blob [0x204441c2002222,0x2200400001224400,0x220000440000,0x454444c000000044,0xc01111c144444440,0x5111111011])
  | 6 => (blob [0x1224441c2002222,0x2200400001224000,0x200000400001,0x454444c000000044,0x4400002140444444,0x4101000000])
  | 7 => (blob [0x1224441c2002222,0x2220c02221234000,0x4444c02200440000,0x4400002144c24445,0x41002200])
  | 8 => (blob [0x224441c2002222,0x2300400001224400,0x202022c02221,0x4400002222000044,0x454444c000220000,0x1111c14440c24444,0x511111c01011c0])
  | 9 => (blob [0x224441c2002222,0x2200400001224400,0x200000440000,0x454444c000000044,0xc01111c140444444,0x5111111011])
  | 10 => (blob [0x224441c2002222,0x2000400001224400,0x220000440000,0x454444c000000044,0xc01111c142404444,0x5111111011])
  | _ => (blob [0x122000022002222,0x2200000000220000,0x2221230000000001,0x400002020222022,0x444444c022000000,0x1111c140c2444444,0x5111c010111011])
def q11z9 : Nat → Nat
  | 0 => (blob [0x122000022002222,0x2300000001220000,0x202020222221,0x444444c022000004,0x2240c24444,0x4400220000])
  | 1 => (blob [0x122000022002222,0x2200000001220000,0x200000000001,0x444444c000000004,0x111111c140444444,0x5111101010])
  | 2 => (blob [0x122000022002222,0x2220222221230000,0x4444c02200000000,0x111111c144c24444,0x5111c010])
  | 3 => (blob [0x12244002041c222,0x2200004001220040,0x4400200000004400,0x44002202000000,0x44002200000000,0xc011c10000000000,0x11111111101011])
  | 4 => (blob [0x12244002041c222,0x2200004001220040,0x4400200000004001,0x44002200000000,0x44002200000000,0xc011c10000000000,0x11111110101011])
  | 5 => (blob [0x12244002041c222,0x2000004001220040,0x4400220000004400,0x44002200000002,0x44002200000000,0xc011c10000000000,0x11111111101011])
  | 6 => (blob [0x12244002041c222,0x222022c021230040,0x4400222200004400,0x44002200220000,0x11c011c100002200,0x111111c010])
  | 7 => (blob [0x12240012241c222,0x202020c021230040,0x4400222200004400,0x44002200220000,0x44002100002200,0x12200])
  | 8 => (blob [0x12244002241c222,0x202022c021230040,0x4400222200004400,0x44002200220000,0x11c011c100002200,0x111111c010])
  | 9 => (blob [0x312244302044c222,0x2300004000220044,0x440022202222c022,0x404544c022000000,0x11c011c144c24444,0x5111c01011])
  | 10 => (blob [0x2244002244c222,0x202022c022230040,0x4431222200004430,0x444544c000220000,0x11c011c14440c244,0x511111c010])
  | _ => (blob [0x40220044224420c2,0x2300000040220000,0x442020202222c0,0x4140442222000000,0x100442200220000,0x11c0c10000220000,0x111111c0101011])
def q11z10 : Nat → Nat
  | 0 => (blob [0x40220040224420c2,0x2300010041220000,0x442021202022c0,0x442222000000,0x442200224440,0x11c0c10000220000,0x111111c0111010])
  | 1 => (blob [0x40220040224420c2,0x20202022c0230000,0x44222200000044,0x442200220000,0x442241402200,0x11c0c10001002200,0x11111111c01010])
  | 2 => (blob [0x1100041000110311,0x202222c1200003,0x11002200000011,0x4044c04400220000,0x10011024444c244,0x4100002202])
  | 3 => (blob [0x1100041000110211,0x202222c1200002,0x11002200000011,0x4044c04400220000,0x10011034444c244,0x4100002203])
  | 4 => (blob [0x1100041000110211,0x11000002,0x44c0440000000011,0x100110344444440,0x41000003])
  | 5 => (blob [0x1103441000c14311,0x2022c0c1220040,0x4411002200004411,0x4045c04400220000,0x14211004444c244,0x4100002202])
  | 6 => (blob [0x1103441000c14311,0x4411000040,0x45c0440000004411,0x142110044444440,0x41000002])
  | 7 => (blob [0x1100441100c14311,0x2222c0c1220042,0x4411002200004410,0x4445c04400220000,0x11c015114440c244,0x511111c011])
  | 8 => (blob [0x1100441100c14311,0x4411000042,0x45c0440000004410,0x11c0151140444444,0x51111111])
  | 9 => (blob [0x1103041000110011,0x202222c1220002,0x11002200000011,0x4044c04400220000,0x111115114444c244,0x511111c010])
  | 10 => (blob [0x1103041000110011,0x11000002,0x44c0440000000011,0x1111151144444440,0x51111110])
  | _ => (blob [0x1102441000c14211,0x2022c0c1220040,0x4411002200004411,0x4045c04400220000,0x14311004444c244,0x4100002203])
def q11z11 : Nat → Nat
  | 0 => (blob [0x1102441000c14211,0x4411000040,0x45c0440000004411,0x143110044424440,0x41000003])
  | 1 => (blob [0x1102441000c14211,0x4411000040,0x45c0440000004411,0x143110044444440,0x41000003])
  | 2 => (blob [0x1100441100c14211,0x2222c0c1220043,0x4411002200004410,0x4445c04400220000,0x11c015114440c244,0x511111c011])
  | 3 => (blob [0x1100441100c14211,0x4410000043,0x45c0440000004411,0x11c0151142404444,0x51111111])
  | 4 => (blob [0x1100441100c14211,0x4400004411000043,0xc0151142444445c0,0x51111111])
  | 5 => (blob [0x1100401102c14211,0x4400004411000044,0x43110044424445c0,0x41000003])
  | 6 => (blob [0x1102041000110011,0x202222c1220003,0x11002200000011,0x4044c04400220000,0x111115114444c244,0x511111c010])
  | 7 => (blob [0x1102041000110011,0x11000003,0x44c0440000000011,0x1111151144424440,0x51111110])
  | 8 => (blob [0x1100031102110011,0x4400000011000000,0x11151144424444c0,0x51111110])
  | 9 => (blob [0xc0c10040114410c1,0x1122000044112022,0x44110022040044,0x201421100002200,0x22])
  | _ => (blob [0x22c1000011001111,0x1122000004102020,0x200110022040400,0x1100012202,0x122])
def zq11 (i : Nat) : Nat :=
  match i / 12 with
  | 0 => q11z0 (i % 12)
  | 1 => q11z1 (i % 12)
  | 2 => q11z2 (i % 12)
  | 3 => q11z3 (i % 12)
  | 4 => q11z4 (i % 12)
  | 5 => q11z5 (i % 12)
  | 6 => q11z6 (i % 12)
  | 7 => q11z7 (i % 12)
  | 8 => q11z8 (i % 12)
  | 9 => q11z9 (i % 12)
  | 10 => q11z10 (i % 12)
  | _ => q11z11 (i % 12)
def q10z0 : Nat → Nat
  | 0 => (blob [0x223311c0c02233c0,0x3300110022331100,0x22332000110022,0xc044c0c000220011,0x1100223344444444,0x4400000000])
  | 1 => (blob [0x223311c0c02233c0,0x3300110022331100,0x22330000110022,0xc044c0c000220011,0x1510c1c144444444,0x5111111011])
  | 2 => (blob [0x223311c0c02233c0,0x3320c12023321100,0x22332200110022,0xc044c0c000220011,0x110022334444c244,0x4411002200])
  | 3 => (blob [0x223311c0c02233c0,0x3300110022331100,0x22330000110022,0xc044c0c000000011,0x1100223344444444,0x4411100000])
  | 4 => (blob [0x223311c0c02233c0,0x3322110022331100,0x44c0c00000110022,0x11002233444444c0,0x44000011])
  | 5 => (blob [0x2030c1c2c3c0c0c0,0x3300441122334410,0x1122332200441122,0xc015c1c100000044,0x4411223311111111,0x1100000000])
  | 6 => (blob [0x2233112233c0c0c0,0x332022c123320011,0x1122332200001122,0x11223300220000,0x11223300002204,0x2200])
  | 7 => (blob [0x2233112233c0c0c0,0x332022c123320011,0x1122332200001122,0x11223300220000,0x1115c1c100002204,0x111111c010])
  | 8 => (blob [0x2233112233c0c0c0,0x3300001122330011,0x1122330000001122,0x11223300000000,0x1115c1c100000404,0x1111111010])
  | 9 => (blob [0x2233112233c0c0c0,0x3300001122330011,0x1122330000001122,0x11223300040400])
  | 10 => (blob [0x2233112233c0c0c0,0x332222c123320011,0x1122332200001122,0x11223300220000,0x1115c1c100002200,0x111111c011])
  | _ => (blob [0x2233112233c0c0c0,0x3322201122330011,0x1122330000001122,0x1115c1c100040000,0x11111011])
def q10z1 : Nat → Nat
  | 0 => (blob [0x2233112233c0c0c0,0x3320001122330011,0x1122330022001122,0x1115c1c100000400,0x11111110])
  | 1 => (blob [0x2233112233c0c0c0,0x332220c123320011,0x1122332200001122,0x1011223300220004,0x2211])
  | 2 => (blob [0x2332112233c0c0c0,0x33220011223320c1,0x1122330022001122,0x11223300002204,0x111022])
  | 3 => (blob [0x2233112233c0c0c0,0x3000221122330011,0x1122330000001020,0x1111223300040400])
  | 4 => (blob [0x203041c2c32233c0,0x3300404122334400,0x22330000440022,0x4400223300000044,0xc011c1c100000000,0x22331111111011,0x11000000000044])
  | 5 => (blob [0x203041c2c32233c0,0x3300400122334400,0x22330000440022,0x4400223322200044,0xc011c1c100000000,0x1111111011])
  | 6 => (blob [0x203041c2c32233c0,0x3300410022334400,0x22330000440022,0x4544c0c022000044,0xc011c1c144444440,0x5111111111])
  | 7 => (blob [0x203041c2c32233c0,0x3322c02123324400,0x22332200440022,0x4400223300220044,0xc011c1c100002200,0x2233111111c011,0x11000000220044])
  | 8 => (blob [0x203041c2c32233c0,0x3300400122334400,0x22332000440022,0x4400223300220044,0xc011c1c100000000,0x1111111011])
  | 9 => (blob [0x203041c2c32233c0,0x3300400122334400,0x22330000440022,0x4544c0c000220044,0xc011c1c144444440,0x5111111011])
  | 10 => (blob [0x223341c2c32233c0,0x3320c02123324001,0x22332200440022,0x4400223300220044,0x4400213100002200,0x2200])
  | _ => (blob [0x223341c2c32233c0,0x3320c02123324001,0x22332200440022,0x4544c0c000220044,0x440021314444c244,0x4100002200])
def q10z2 : Nat → Nat
  | 0 => (blob [0x223341c2c32233c0,0x3300400122334001,0x22330000440022,0x4544c0c000000044,0x4400213144444444,0x4100000000])
  | 1 => (blob [0x223341c2c32233c0,0x3300400122334001,0x22330000440022,0x4400213100000044])
  | 2 => (blob [0x233241c2c32233c0,0x332244002233c021,0x44c0c00022440022,0x440021314444c245,0x4400223341000022,0x44000022])
  | 3 => (blob [0x223341c2c32233c0,0x3320440022334001,0x44c0c00022440022,0x4400213144444445,0x41000000])
  | 4 => (blob [0x22330022332233c0,0x3200000122330000,0x22332022222123,0x223322000000,0x4444c0c000220000,0x11c1c14444c24444,0x511111c0101111])
  | 5 => (blob [0x22330022332233c0,0x3300000122330000,0x22330000000122,0x4444c0c000000000,0x1111c1c144444444,0x5111101011])
  | 6 => (blob [0x22330022332233c0,0x3200000022330001,0x22332220222123,0x223322000000,0x4444c0c000220000,0x11c1c14444c24444,0x511111c0111011])
  | 7 => (blob [0x22330022332233c0,0x3200000022330001,0x22332220222123,0x223322000000,0x1111c1c100220000,0x1111c01110])
  | 8 => (blob [0x22330022332233c0,0x3300000122330001,0x20300000000122,0x223300000004,0x223300000000])
  | 9 => (blob [0x22330022332233c0,0x3320222123320001,0x22332200000022,0x4444c0c000220000,0x22334444c244,0x4400002200])
  | 10 => (blob [0x22330022332233c0,0x3320222123320001,0x22332200000022,0x4444c0c000220000,0x22334444c244,0x4400002200])
  | _ => (blob [0x22330022332233c0,0x3320222123320001,0x22332200000022,0x223300220000,0x1111c1c100002200,0x111111c010])
def q10z3 : Nat → Nat
  | 0 => (blob [0x22330022332233c0,0x3320222123320001,0x22332200000022,0x223300220000,0x1111c1c100002200,0x111111c010])
  | 1 => (blob [0x22330022332233c0,0x3320222123320001,0x22332200000022,0x4444c0c000220000,0x1111c1c14444c244,0x511111c010])
  | 2 => (blob [0x22330022332233c0,0x3320222123320001,0x22332200000022,0x223300220000,0x2200])
  | 3 => (blob [0x22330022332233c0,0x3320222123320001,0x22332200000022,0x4444c0c000220000,0x1111c1c14444c244,0x511111c010])
  | 4 => (blob [0x22330022332233c0,0x3320222123320001,0x22332200000022,0x4444c0c000220000,0x1111c1c14444c244,0x511111c010])
  | 5 => (blob [0x22330022332233c0,0x3300000122330001,0x22330000000022,0x4444c0c000000000,0x1111c1c144444444,0x5111111010])
  | 6 => (blob [0x22330022332233c0,0x3300000122330001,0x22330000000022,0x4444c0c000000000,0x1111c1c144444444,0x5111111010])
  | 7 => (blob [0x22330022332233c0,0x3300000122330001,0x44c0c00000000022,0x223344444444,0x44000000])
  | 8 => (blob [0x22330022332233c0,0x3300000122330001,0x22330000000022,0x1111c1c100000000,0x11111010])
  | 9 => (blob [0x22330022332233c0,0x3300000122330000,0x20300022200122,0x223300000004,0x1111c1c100000000,0x1111101011])
  | 10 => (blob [0x22330022332233c0,0x3322222123320000,0x22332200000022,0x4444c0c000220000,0x1111c1c14444c244,0x511111c011])
  | _ => (blob [0x22330022332233c0,0x3322200122330000,0x44c0c00000000022,0x1111c1c144444444,0x51111011])
def q10z4 : Nat → Nat
  | 0 => (blob [0x22330022332233c0,0x3320000022330001,0x44c0c00022000022,0x1111c1c144444444,0x51111110])
  | 1 => (blob [0x22330022332233c0,0x3200000022330001,0x22332220222123,0x4444c0c022000000,0x1111c1c144c24444,0x5111c01110])
  | 2 => (blob [0x22330022332233c0,0x3320222123320001,0x22332200000022,0x4444c0c000220000,0x1111c1c14444c244,0x511111c010])
  | 3 => (blob [0x22330122332233c0,0x3200000122330000,0x20302022202123,0x223322000000,0x1000223300220000,0x220011])
  | 4 => (blob [0x22330122332233c0,0x3322202123320000,0x44c0c02200000022,0x1000223344c24444,0x44002211])
  | 5 => (blob [0x23320122332233c0,0x3322000022332021,0x44c0c00022000022,0x22334444c244,0x44111022])
  | 6 => (blob [0x22330022332233c0,0x3000220122330001,0x44c0c00000000020,0x1100223340444444,0x44000000])
  | 7 => (blob [0x2233442030c2c3c0,0x3300004022330044,0x4422330000004422,0x4044223300000000,0x11c0c1c100000041,0x1111111011])
  | 8 => (blob [0x2233442030c2c3c0,0x332022c023320040,0x4422332200004422,0x44223300220000,0x11c0c1c100442200,0x111111c010])
  | 9 => (blob [0x2233442030c2c3c0,0x3300004022330040,0x4422330000004422,0x44223300000000,0x11c0c1c144400000,0x1111111010])
  | 10 => (blob [0x2233442030c2c3c0,0x3300004122330040,0x4422330000004422,0x44223300000000,0x11c0c1c100004440,0x1111111110])
  | _ => (blob [0x2332402233c2c3c0,0x33220044223320c0,0x4422330022004422,0x44213144402200,0x22])
def q10z5 : Nat → Nat
  | 0 => (blob [0x2233442233c2c3c0,0x3000004422330040,0x4422330000004420,0x44223300000000,0x11c0c1c141400000,0x1111111110])
  | 1 => (blob [0x22330022332233c0,0x3320222223320000,0x22332200000022,0x4444c0c000220000,0x1111c1c14444c244,0x511111c010])
  | 2 => (blob [0x23320022332233c0,0x3322000022332022,0x22330022000022,0x1011c1c144402200,0x111111c0])
  | 3 => (blob [0x1133441030c1c3c0,0x3300004411330040,0x4411330000004411,0x142113100000400,0x44113300000002])
  | 4 => (blob [0x1133441030c1c3c0,0x3300004411330040,0x4411332220004411,0x142113100000400,0x2])
  | 5 => (blob [0xc132441030c1c3c0,0x33220044113322c0,0x4411330022004411,0x142113100002200,0x44113300000022,0x22])
  | 6 => (blob [0x1122441020c1c2c0,0x2200004411220040,0x4411222220004411,0x44112200000400,0x11c015c100000000,0x1111111110])
  | 7 => (blob [0xc123441020c1c2c0,0x22220044112222c0,0x4411220022004411,0x143112100002200,0x44112200000022,0x22])
  | 8 => (blob [0x204441c2002222,0x2200400001224400,0x220000440000,0x454444c022200044,0xc01111c144444440,0x5111111011])
  | 9 => (blob [0x204441c2002222,0x2200400001224400,0x222000440000,0x454444c000220044,0xc01111c144444440,0x5111111011])
  | 10 => (blob [0x1224441c2002222,0x2220c02221234000,0x222200440000,0x454444c000220044,0x440000214444c244,0x4100002200])
  | _ => (blob [0x1224441c2002222,0x2200400001224000,0x4444c00000440000,0x4400002144444445,0x41000000])
def q10z6 : Nat → Nat
  | 0 => (blob [0x122000022002222,0x2200000001220000,0x200000000001,0x444444c000000004,0x2240444444,0x4400000000])
  | 1 => (blob [0x122000022002222,0x2220222221230000,0x222200000000,0x444444c000220000,0x111111c14444c244,0x511111c010])
  | 2 => (blob [0x122000022002222,0x2200000001220000,0x4444c00000000000,0x111111c144444444,0x51111010])
  | 3 => (blob [0x22000022002222,0x2200000001220000,0x200022200001,0x444444c000000004,0x111111c140444444,0x5111101011])
  | 4 => (blob [0x22000122002222,0x2300000001220000,0x202022202221,0x444444c022000000,0x1000002240c24444,0x4400220011])
  | 5 => (blob [0x12244002041c222,0x222022c021230040,0x4400222200004400,0x44002200220000,0x44002200002200,0xc011c10000002200,0x11111111c01011])
  | 6 => (blob [0x12244002041c222,0x222022c021230040,0x4400222200004400,0x44002200220000,0x44002200002200,0xc011c10020002200,0x11111111c01011])
  | 7 => (blob [0x12244002041c222,0x2200004400220040,0x4400220000004400,0x44002200000000,0x11c011c100000000,0x1111111110])
  | 8 => (blob [0x12244002041c222,0x2200004400220040,0x4400220000004400,0x44002200000000,0x11c011c100000000,0x1111111110])
  | 9 => (blob [0x12240012241c222,0x2000004001220040,0x4400220000004400,0x44002200000000,0x44002100000000,0x10000])
  | 10 => (blob [0x12244002241c222,0x202022c021230040,0x4400222200004400,0x44002200220000,0x44002200002200,0xc011c10020002200,0x11111111c01011])
  | _ => (blob [0x12244002241c222,0x2000004400220040,0x4400220000004400,0x44002200000000,0x11c011c100000000,0x1111111110])
def q10z7 : Nat → Nat
  | 0 => (blob [0x12244002241c222,0x2200004400200040,0x4400220000004400,0x44002200000000,0x11c011c100000000,0x1111111110])
  | 1 => (blob [0x312244302044c222,0x2200004000220044,0x4400220000004400,0x404544c000000000,0x11c011c144444444,0x5111111011])
  | 2 => (blob [0x2244002244c222,0x2000004400220040,0x4431220000004430,0x444544c000000000,0x11c011c144404444,0x5111111110])
  | 3 => (blob [0x40220044224420c2,0x22202222c0230000,0x4044222200000044,0x100442200220041,0x1111c0c100002200,0x111111c010])
  | 4 => (blob [0x41220040224420c2,0x22212022c0230000,0x44222200000044,0x442200224440,0x1011c0c100002200,0x111111c011])
  | 5 => (blob [0xc0230040224422c2,0x2222000044202022,0x44220022000044,0x442241402200,0x1011c0c100010022,0x11111111c0])
  | 6 => (blob [0x1100041000110211,0x200011000002,0x44c0442200000011,0x100110344444440,0x41000003])
  | 7 => (blob [0x1100421100c14311,0x20004410000044,0x45c0440022004411,0x11c0151144404444,0x51111111])
  | 8 => (blob [0x1103041000110011,0x200011000002,0x44c0442200000011,0x1111151144444440,0x51111110])
  | 9 => (blob [0xc0c10040114410c1,0x1122000044112022,0x44110022000044,0x441100002204,0x201421100000022,0x22])
  | 10 => (blob [0xc0c10040114410c1,0x1122000044112022,0x44110022000044,0x441100002204,0x201421100000022,0x22])
  | _ => (blob [0x44110040114410c1,0x1100000044110000,0x44110000040044,0x201421100000000])
def zq10 (i : Nat) : Nat :=
  match i / 12 with
  | 0 => q10z0 (i % 12)
  | 1 => q10z1 (i % 12)
  | 2 => q10z2 (i % 12)
  | 3 => q10z3 (i % 12)
  | 4 => q10z4 (i % 12)
  | 5 => q10z5 (i % 12)
  | 6 => q10z6 (i % 12)
  | _ => q10z7 (i % 12)
def q9z0 : Nat → Nat
  | 0 => (blob [0x3311223300c02030,0x2000012233000022,0x2233002022212332,0x44c0c04022000000,0x44c24444])
  | 1 => (blob [0x223311c0c02233c0,0x3300110022331100,0x44c0c00022110022,0x11002233444444c0,0x44110000])
  | 2 => (blob [0x2233112233c0c0c0,0x3320001122330011,0x1122330022001122,0x11223300000400])
  | 3 => (blob [0x2233112233c0c0c0,0x3300001122330011,0x1122330022001122,0x1115c1c100000400,0x11111110])
  | 4 => (blob [0x2332112233c0c0c0,0x33220011223320c1,0x1122330022001122,0x11223300002204,0x110022])
  | 5 => (blob [0x2233112233c0c0c0,0x3300001122330011,0x1122330000001122,0x11223300000404,0x111000])
  | 6 => (blob [0x2233112233c0c0c0,0x3300001122332211,0x1122330004001122,0x11])
  | 7 => (blob [0x223341c2c32233c0,0x3320440022334001,0x22330022440022,0x4400213100000044])
  | 8 => (blob [0x223341c2c32233c0,0x3300440022334001,0x44c0c00022440022,0x4400213144444445,0x41000000])
  | 9 => (blob [0x22330022332233c0,0x3300000122330000,0x22332000000022,0x4444c0c000220000,0x1111c1c144444444,0x5111111011])
  | 10 => (blob [0x22330022332233c0,0x3320222123320001,0x22332200000022,0x223300220000,0x223300002200,0x2200])
  | _ => (blob [0x22330022332233c0,0x3320222123320001,0x22332200000022,0x223300220000,0x1111c1c100002200,0x111111c010])
def q9z1 : Nat → Nat
  | 0 => (blob [0x22330022332233c0,0x3320222123320001,0x22332200000022,0x4444c0c000220000,0x22334444c244,0x4400002200])
  | 1 => (blob [0x22330022332233c0,0x3320222123320001,0x22332200000022,0x4444c0c000220000,0x1111c1c14444c244,0x511111c010])
  | 2 => (blob [0x22330022332233c0,0x3300000122330001,0x22330000000022,0x4444c0c000000000,0x223344444444,0x4400000000])
  | 3 => (blob [0x22330022332233c0,0x3300000122330001,0x22330000000022,0x223300000000,0x1111c1c100000000,0x1111111010])
  | 4 => (blob [0x22330022332233c0,0x3300000122330001,0x22330000000022,0x223300000000])
  | 5 => (blob [0x22330022332233c0,0x3300000122330001,0x22330000000022,0x4444c0c000000000,0x1111c1c144444444,0x5111111010])
  | 6 => (blob [0x22330022332233c0,0x3322222123320000,0x22332200000022,0x223300220000,0x1111c1c100002200,0x111111c011])
  | 7 => (blob [0x22330022332233c0,0x3322200122330000,0x22330000000022,0x4444c0c000000000,0x1111c1c144444444,0x5111111011])
  | 8 => (blob [0x22330022332233c0,0x3322200122330000,0x22330000000022,0x1111c1c100000000,0x11111011])
  | 9 => (blob [0x22330022332233c0,0x3320000022330001,0x44c0c00022000022,0x223344444444,0x44000000])
  | 10 => (blob [0x22330022332233c0,0x3320000022330001,0x22330022000022,0x1111c1c100000000,0x11111110])
  | _ => (blob [0x22330022332233c0,0x3300000022330001,0x44c0c00022000022,0x1111c1c144444444,0x51111110])
def q9z2 : Nat → Nat
  | 0 => (blob [0x22330022332233c0,0x3300000022330001,0x44c0c00022000022,0x1111c1c144444444,0x51111110])
  | 1 => (blob [0x22330022332233c0,0x3320222123320001,0x22332200000022,0x4444c0c000220000,0x1111c1c14444c244,0x511111c010])
  | 2 => (blob [0x22330022332233c0,0x3300000122330001,0x22330000000022,0x4444c0c000000000,0x1111c1c144444444,0x5111111010])
  | 3 => (blob [0x22330122332233c0,0x3322202123320000,0x22332200000022,0x4444c0c000220000,0x100022334444c244,0x4400002211])
  | 4 => (blob [0x22330122332233c0,0x3322202123320000,0x22332200000022,0x1000223300220000,0x2211])
  | 5 => (blob [0x23320122332233c0,0x3322000022332021,0x22330022000022,0x223300002200,0x111022])
  | 6 => (blob [0x23320122332233c0,0x3322000022332021,0x44c0c00022000022,0x22334444c244,0x44110022])
  | 7 => (blob [0x23320122332233c0,0x3322000022332021,0x44c0c00022000022,0x22334444c244,0x44110022])
  | 8 => (blob [0x22330122332233c0,0x3300000022330001,0x44c0c00000000022,0x223344444444,0x44111000])
  | 9 => (blob [0x22330022332233c0,0x3000220122330001,0x22330000000020,0x1100223300000000])
  | 10 => (blob [0x22330022332233c0,0xc000000022332201,0x223344444444c0,0x44000011])
  | _ => (blob [0x2332402233c2c3c0,0x33220044223320c0,0x4422330022004422,0x44213100442200,0x22])
def q9z3 : Nat → Nat
  | 0 => (blob [0x2233402233c2c3c0,0x3300004422330040,0x4422330000004422,0x44213144400000])
  | 1 => (blob [0x22330022332233c0,0x3320222223320000,0x22332200000022,0x4444c0c000220000,0x1111c1c14444c244,0x511111c010])
  | 2 => (blob [0x22330022332233c0,0x3300000022330000,0x22330000000022,0x4444c0c000000000,0x1111c1c144444444,0x5111111010])
  | 3 => (blob [0x22330022332233c0,0x3322202223320000,0x22332200000022,0x223300220000,0x1011c1c144402200,0x111111c011])
  | 4 => (blob [0x23320022332233c0,0x3322000022332022,0x22330022000022,0x223344402200,0x22])
  | 5 => (blob [0x23320022332233c0,0x3322000022332022,0x22330022000022,0x1011c1c100442200,0x111111c0])
  | 6 => (blob [0x23320022332233c0,0x3322000022332022,0x22330022000022,0x1011c1c100442200,0x111111c0])
  | 7 => (blob [0x22330022332233c0,0x3300000022330000,0x22330000000022,0x1011c1c144400000,0x11111110])
  | 8 => (blob [0x22330022332233c0,0x3322202223320000,0x22332200000022,0x4444c0c000220000,0x1011c1c14444c244,0x511111c011])
  | 9 => (blob [0x23320022332233c0,0x3322000022332022,0x44c0c00022000022,0x1011c1c14444c244,0x511111c0])
  | 10 => (blob [0x1224441c2002222,0x2220440000224000,0x4444c00022440000,0x4400002144444445,0x41000000])
  | _ => (blob [0x122000022002222,0x2220000000220000,0x4444c00022000000,0x111111c144444444,0x51111110])
def q9z4 : Nat → Nat
  | 0 => (blob [0x122000022002222,0x2000220001220000,0x4444c00000000000,0x1100002240444444,0x44000000])
  | 1 => (blob [0x12244002041c222,0x2200004400220040,0x4400222220004400,0x44002200000000,0x11c011c100000000,0x1111111110])
  | 2 => (blob [0x40220044224420c2,0x2200000044220000,0x4044220000000044,0x100442200000041,0x1111c0c100000000,0x1111111110])
  | 3 => (blob [0x41220040224420c2,0x2200000044220000,0x44220000000044,0x442200004440,0x1011c0c100000000,0x1111111111])
  | 4 => (blob [0x44220040224422c2,0x2200000044200000,0x44220000000044,0x442241400000,0x1011c0c100010000,0x1111111111])
  | _ => (blob [0x44110040114410c1,0x1122200044110000,0x44110000040044,0x201421100000000])
def zq9 (i : Nat) : Nat :=
  match i / 12 with
  | 0 => q9z0 (i % 12)
  | 1 => q9z1 (i % 12)
  | 2 => q9z2 (i % 12)
  | 3 => q9z3 (i % 12)
  | _ => q9z4 (i % 12)
def q8z0 : Nat → Nat
  | 0 => (blob [0x3311223300c02030,0x2000012233000022,0x2233002022212332,0x44c0c04022000000,0x44c24444])
  | 1 => (blob [0x3311223300c02030,0x12233000022,0x2233000000012233,0x44c0c04000000000,0x44444444])
  | 2 => (blob [0x3300223300c02030,0x2000002233110122,0x2233002220212332,0x44c0c04022000000,0x44c24444])
  | 3 => (blob [0x3300223300c02030,0x1120212332200122,0xc0c0402200002233,0x44c24444])
  | 4 => (blob [0x3300223311c02030,0x20222332200022,0x2233002200002233,0x220000])
  | 5 => (blob [0x2233112233c0c0c0,0x3300221122330011,0x1122330000041122,0x110000])
  | 6 => (blob [0x22330022332233c0,0x3320000022330001,0x22330022000022,0x223300000000])
  | 7 => (blob [0x22330022332233c0,0x3300000022330001,0x22330022000022,0x1111c1c100000000,0x11111110])
  | 8 => (blob [0x23320122332233c0,0x3322000022332021,0x22330022000022,0x223300002200,0x110022])
  | 9 => (blob [0x23320122332233c0,0x3322000022332021,0x44c0c00022000022,0x22334444c244,0x44110022])
  | 10 => (blob [0x22330122332233c0,0x3300000022330001,0x22330000000022,0x223300000000,0x111000])
  | _ => (blob [0x22330122332233c0,0x3300000022330001,0x44c0c00000000022,0x223344444444,0x44110000])
def q8z1 : Nat → Nat
  | 0 => (blob [0x22330022332233c0,0x3300000022332201,0x44c0c00000000022,0x1100223344444444,0x44000000])
  | 1 => (blob [0x22330022332233c0,0x3300000022332201,0x22330000000022,0x11])
  | 2 => (blob [0x22330122332233c0,0xc000220022330000,0x223344444444c0,0x44110000])
  | 3 => (blob [0x23320022332233c0,0x3322000022332022,0x22330022000022,0x223300442200,0x22])
  | 4 => (blob [0x23320022332233c0,0x3322000022332022,0x22330022000022,0x1011c1c100442200,0x111111c0])
  | 5 => (blob [0x22330022332233c0,0x3300000022330000,0x22330000000022,0x223344400000])
  | 6 => (blob [0x22330022332233c0,0x3300000022330000,0x22330000000022,0x1011c1c100440000,0x11111110])
  | 7 => (blob [0x22330022332233c0,0x3300000022332220,0x22330000000022,0x1111c1c144400000,0x11111110])
  | 8 => (blob [0x23320022332233c0,0x3322000022332022,0x44c0c00022000022,0x1011c1c14444c244,0x511111c0])
  | 9 => (blob [0x22330022332233c0,0x3300000022330000,0x44c0c00000000022,0x1011c1c144444444,0x51111110])
  | 10 => (blob [0x23320022332233c0,0x3322000022332220,0x22330022000022,0x1110223344402200,0x22])
  | _ => (blob [0x22332023322233c0,0x3300220022332200,0x22330044220022,0x110022])
def zq8 (i : Nat) : Nat :=
  match i / 12 with
  | 0 => q8z0 (i % 12)
  | _ => q8z1 (i % 12)
def q7z0 : Nat → Nat
  | 0 => (blob [0x3300223300c02030,0x1120212332200122,0xc0c0402200002233,0x44c24444])
  | 1 => (blob [0x3300223300c02030,0x1100012233000122,0xc0c0400000002233,0x44444444])
  | 2 => (blob [0x3311223300c02030,0x22012233000022,0xc0c0400000002233,0x44444444])
  | 3 => (blob [0x3300223311c02030,0x20222332200022,0x2233002200002233,0x220000])
  | 4 => (blob [0x3300223311c02030,0x2233000022,0x2233000000002233])
  | 5 => (blob [0x3311223300c02030,0x22202332200022,0x2233002200002233,0x220000])
  | 6 => (blob [0x3220223300c02030,0x22002233112023,0x22002233])
  | 7 => (blob [0x22330122332233c0,0x3300220022330000,0x22330000000022,0x110000])
  | 8 => (blob [0x22332023322233c0,0x3300220022332200,0x22330044220022,0x110022])
  | 9 => (blob [0x22330022332233c0,0x3300000022330000,0x22330044000022,0x110000])
  | _ => (blob [0x22332222332233c0,0x3300000022330000,0x1122334440000022])
def zq7 (i : Nat) : Nat :=
  match i / 12 with
  | _ => q7z0 (i % 12)
def q6z0 : Nat → Nat
  | 0 => (blob [0x3220223300c02030,0x22002233112023,0x22002233])
  | _ => (blob [0x3300223300c02030,0x2233110022,0x2233])
def zq6 (i : Nat) : Nat :=
  match i / 12 with
  | _ => q6z0 (i % 12)
def ppg : Nat → Nat → Nat
  | 15 => zq15
  | 14 => zq14
  | 13 => zq13
  | 12 => zq12
  | 11 => zq11
  | 10 => zq10
  | 9 => zq9
  | 8 => zq8
  | 7 => zq7
  | 6 => zq6
  | _ => fun _ => 0
def picks (f i a b op : Nat) : Nat := unpack (ppg f i) 4 (2*(b*(b-1)/2+a)+op)
end D
namespace D
noncomputable def c15 := projNode stock Basis.domains l15 l14 emptyTbl (picks 15) (hints 15) 15
set_option maxRecDepth 100000 in
theorem v15b0 : treeBlock 0 1 c15 = true := by decide +kernel
theorem v15ok : treeBlock 0 1 c15 = true :=
  v15b0
noncomputable def c14 := projNode stock Basis.domains l14 l13 emptyTbl (picks 14) (hints 14) 14
set_option maxRecDepth 100000 in
theorem v14b0 : treeBlock 0 3 c14 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v14b1 : treeBlock 3 3 c14 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v14b2 : treeBlock 6 3 c14 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v14b3 : treeBlock 9 3 c14 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v14b4 : treeBlock 12 3 c14 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v14b5 : treeBlock 15 3 c14 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v14b6 : treeBlock 18 3 c14 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v14b7 : treeBlock 21 3 c14 = true := by decide +kernel
theorem v14ok : treeBlock 0 24 c14 = true :=
  (@jb 0 12 12 c14 (@jb 0 6 6 c14 (@jb 0 3 3 c14 v14b0 v14b1) (@jb 6 3 3 c14 v14b2 v14b3)) (@jb 12 6 6 c14 (@jb 12 3 3 c14 v14b4 v14b5) (@jb 18 3 3 c14 v14b6 v14b7)))
noncomputable def c13 := projNode stock Basis.domains l13 l12 emptyTbl (picks 13) (hints 13) 13
set_option maxRecDepth 100000 in
theorem v13b0 : treeBlock 0 3 c13 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v13b1 : treeBlock 3 3 c13 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v13b2 : treeBlock 6 3 c13 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v13b3 : treeBlock 9 3 c13 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v13b4 : treeBlock 12 3 c13 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v13b5 : treeBlock 15 3 c13 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v13b6 : treeBlock 18 3 c13 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v13b7 : treeBlock 21 3 c13 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v13b8 : treeBlock 24 3 c13 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v13b9 : treeBlock 27 3 c13 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v13b10 : treeBlock 30 3 c13 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v13b11 : treeBlock 33 3 c13 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v13b12 : treeBlock 36 3 c13 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v13b13 : treeBlock 39 3 c13 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v13b14 : treeBlock 42 3 c13 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v13b15 : treeBlock 45 3 c13 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v13b16 : treeBlock 48 3 c13 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v13b17 : treeBlock 51 3 c13 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v13b18 : treeBlock 54 3 c13 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v13b19 : treeBlock 57 3 c13 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v13b20 : treeBlock 60 3 c13 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v13b21 : treeBlock 63 3 c13 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v13b22 : treeBlock 66 3 c13 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v13b23 : treeBlock 69 3 c13 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v13b24 : treeBlock 72 3 c13 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v13b25 : treeBlock 75 3 c13 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v13b26 : treeBlock 78 3 c13 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v13b27 : treeBlock 81 3 c13 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v13b28 : treeBlock 84 3 c13 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v13b29 : treeBlock 87 3 c13 = true := by decide +kernel
theorem v13ok : treeBlock 0 90 c13 = true :=
  (@jb 0 45 45 c13 (@jb 0 21 24 c13 (@jb 0 9 12 c13 (@jb 0 3 6 c13 v13b0 (@jb 3 3 3 c13 v13b1 v13b2)) (@jb 9 6 6 c13 (@jb 9 3 3 c13 v13b3 v13b4) (@jb 15 3 3 c13 v13b5 v13b6))) (@jb 21 12 12 c13 (@jb 21 6 6 c13 (@jb 21 3 3 c13 v13b7 v13b8) (@jb 27 3 3 c13 v13b9 v13b10)) (@jb 33 6 6 c13 (@jb 33 3 3 c13 v13b11 v13b12) (@jb 39 3 3 c13 v13b13 v13b14)))) (@jb 45 21 24 c13 (@jb 45 9 12 c13 (@jb 45 3 6 c13 v13b15 (@jb 48 3 3 c13 v13b16 v13b17)) (@jb 54 6 6 c13 (@jb 54 3 3 c13 v13b18 v13b19) (@jb 60 3 3 c13 v13b20 v13b21))) (@jb 66 12 12 c13 (@jb 66 6 6 c13 (@jb 66 3 3 c13 v13b22 v13b23) (@jb 72 3 3 c13 v13b24 v13b25)) (@jb 78 6 6 c13 (@jb 78 3 3 c13 v13b26 v13b27) (@jb 84 3 3 c13 v13b28 v13b29)))))
noncomputable def c12 := projNode stock Basis.domains l12 l11 emptyTbl (picks 12) (hints 12) 12
set_option maxRecDepth 100000 in
theorem v12b0 : treeBlock 0 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b1 : treeBlock 3 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b2 : treeBlock 6 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b3 : treeBlock 9 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b4 : treeBlock 12 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b5 : treeBlock 15 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b6 : treeBlock 18 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b7 : treeBlock 21 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b8 : treeBlock 24 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b9 : treeBlock 27 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b10 : treeBlock 30 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b11 : treeBlock 33 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b12 : treeBlock 36 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b13 : treeBlock 39 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b14 : treeBlock 42 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b15 : treeBlock 45 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b16 : treeBlock 48 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b17 : treeBlock 51 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b18 : treeBlock 54 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b19 : treeBlock 57 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b20 : treeBlock 60 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b21 : treeBlock 63 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b22 : treeBlock 66 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b23 : treeBlock 69 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b24 : treeBlock 72 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b25 : treeBlock 75 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b26 : treeBlock 78 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b27 : treeBlock 81 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b28 : treeBlock 84 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b29 : treeBlock 87 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b30 : treeBlock 90 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b31 : treeBlock 93 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b32 : treeBlock 96 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b33 : treeBlock 99 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b34 : treeBlock 102 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b35 : treeBlock 105 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b36 : treeBlock 108 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b37 : treeBlock 111 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b38 : treeBlock 114 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b39 : treeBlock 117 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b40 : treeBlock 120 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b41 : treeBlock 123 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b42 : treeBlock 126 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b43 : treeBlock 129 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b44 : treeBlock 132 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b45 : treeBlock 135 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b46 : treeBlock 138 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b47 : treeBlock 141 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b48 : treeBlock 144 3 c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v12b49 : treeBlock 147 3 c12 = true := by decide +kernel
theorem v12ok : treeBlock 0 150 c12 = true :=
  (@jb 0 75 75 c12 (@jb 0 36 39 c12 (@jb 0 18 18 c12 (@jb 0 9 9 c12 (@jb 0 3 6 c12 v12b0 (@jb 3 3 3 c12 v12b1 v12b2)) (@jb 9 3 6 c12 v12b3 (@jb 12 3 3 c12 v12b4 v12b5))) (@jb 18 9 9 c12 (@jb 18 3 6 c12 v12b6 (@jb 21 3 3 c12 v12b7 v12b8)) (@jb 27 3 6 c12 v12b9 (@jb 30 3 3 c12 v12b10 v12b11)))) (@jb 36 18 21 c12 (@jb 36 9 9 c12 (@jb 36 3 6 c12 v12b12 (@jb 39 3 3 c12 v12b13 v12b14)) (@jb 45 3 6 c12 v12b15 (@jb 48 3 3 c12 v12b16 v12b17))) (@jb 54 9 12 c12 (@jb 54 3 6 c12 v12b18 (@jb 57 3 3 c12 v12b19 v12b20)) (@jb 63 6 6 c12 (@jb 63 3 3 c12 v12b21 v12b22) (@jb 69 3 3 c12 v12b23 v12b24))))) (@jb 75 36 39 c12 (@jb 75 18 18 c12 (@jb 75 9 9 c12 (@jb 75 3 6 c12 v12b25 (@jb 78 3 3 c12 v12b26 v12b27)) (@jb 84 3 6 c12 v12b28 (@jb 87 3 3 c12 v12b29 v12b30))) (@jb 93 9 9 c12 (@jb 93 3 6 c12 v12b31 (@jb 96 3 3 c12 v12b32 v12b33)) (@jb 102 3 6 c12 v12b34 (@jb 105 3 3 c12 v12b35 v12b36)))) (@jb 111 18 21 c12 (@jb 111 9 9 c12 (@jb 111 3 6 c12 v12b37 (@jb 114 3 3 c12 v12b38 v12b39)) (@jb 120 3 6 c12 v12b40 (@jb 123 3 3 c12 v12b41 v12b42))) (@jb 129 9 12 c12 (@jb 129 3 6 c12 v12b43 (@jb 132 3 3 c12 v12b44 v12b45)) (@jb 138 6 6 c12 (@jb 138 3 3 c12 v12b46 v12b47) (@jb 144 3 3 c12 v12b48 v12b49))))))
noncomputable def c11 := projNode stock Basis.domains l11 l10 emptyTbl (picks 11) (hints 11) 11
set_option maxRecDepth 100000 in
theorem v11b0 : treeBlock 0 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b1 : treeBlock 3 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b2 : treeBlock 6 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b3 : treeBlock 9 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b4 : treeBlock 12 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b5 : treeBlock 15 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b6 : treeBlock 18 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b7 : treeBlock 21 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b8 : treeBlock 24 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b9 : treeBlock 27 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b10 : treeBlock 30 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b11 : treeBlock 33 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b12 : treeBlock 36 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b13 : treeBlock 39 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b14 : treeBlock 42 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b15 : treeBlock 45 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b16 : treeBlock 48 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b17 : treeBlock 51 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b18 : treeBlock 54 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b19 : treeBlock 57 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b20 : treeBlock 60 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b21 : treeBlock 63 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b22 : treeBlock 66 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b23 : treeBlock 69 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b24 : treeBlock 72 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b25 : treeBlock 75 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b26 : treeBlock 78 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b27 : treeBlock 81 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b28 : treeBlock 84 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b29 : treeBlock 87 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b30 : treeBlock 90 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b31 : treeBlock 93 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b32 : treeBlock 96 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b33 : treeBlock 99 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b34 : treeBlock 102 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b35 : treeBlock 105 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b36 : treeBlock 108 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b37 : treeBlock 111 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b38 : treeBlock 114 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b39 : treeBlock 117 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b40 : treeBlock 120 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b41 : treeBlock 123 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b42 : treeBlock 126 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b43 : treeBlock 129 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b44 : treeBlock 132 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b45 : treeBlock 135 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b46 : treeBlock 138 3 c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v11b47 : treeBlock 141 2 c11 = true := by decide +kernel
theorem v11ok : treeBlock 0 143 c11 = true :=
  (@jb 0 72 71 c11 (@jb 0 36 36 c11 (@jb 0 18 18 c11 (@jb 0 9 9 c11 (@jb 0 3 6 c11 v11b0 (@jb 3 3 3 c11 v11b1 v11b2)) (@jb 9 3 6 c11 v11b3 (@jb 12 3 3 c11 v11b4 v11b5))) (@jb 18 9 9 c11 (@jb 18 3 6 c11 v11b6 (@jb 21 3 3 c11 v11b7 v11b8)) (@jb 27 3 6 c11 v11b9 (@jb 30 3 3 c11 v11b10 v11b11)))) (@jb 36 18 18 c11 (@jb 36 9 9 c11 (@jb 36 3 6 c11 v11b12 (@jb 39 3 3 c11 v11b13 v11b14)) (@jb 45 3 6 c11 v11b15 (@jb 48 3 3 c11 v11b16 v11b17))) (@jb 54 9 9 c11 (@jb 54 3 6 c11 v11b18 (@jb 57 3 3 c11 v11b19 v11b20)) (@jb 63 3 6 c11 v11b21 (@jb 66 3 3 c11 v11b22 v11b23))))) (@jb 72 36 35 c11 (@jb 72 18 18 c11 (@jb 72 9 9 c11 (@jb 72 3 6 c11 v11b24 (@jb 75 3 3 c11 v11b25 v11b26)) (@jb 81 3 6 c11 v11b27 (@jb 84 3 3 c11 v11b28 v11b29))) (@jb 90 9 9 c11 (@jb 90 3 6 c11 v11b30 (@jb 93 3 3 c11 v11b31 v11b32)) (@jb 99 3 6 c11 v11b33 (@jb 102 3 3 c11 v11b34 v11b35)))) (@jb 108 18 17 c11 (@jb 108 9 9 c11 (@jb 108 3 6 c11 v11b36 (@jb 111 3 3 c11 v11b37 v11b38)) (@jb 117 3 6 c11 v11b39 (@jb 120 3 3 c11 v11b40 v11b41))) (@jb 126 9 8 c11 (@jb 126 3 6 c11 v11b42 (@jb 129 3 3 c11 v11b43 v11b44)) (@jb 135 3 5 c11 v11b45 (@jb 138 3 2 c11 v11b46 v11b47))))))
noncomputable def c10 := projNode stock Basis.domains l10 l9 emptyTbl (picks 10) (hints 10) 10
set_option maxRecDepth 100000 in
theorem v10b0 : treeBlock 0 3 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b1 : treeBlock 3 3 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b2 : treeBlock 6 3 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b3 : treeBlock 9 3 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b4 : treeBlock 12 3 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b5 : treeBlock 15 3 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b6 : treeBlock 18 3 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b7 : treeBlock 21 3 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b8 : treeBlock 24 3 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b9 : treeBlock 27 3 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b10 : treeBlock 30 3 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b11 : treeBlock 33 3 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b12 : treeBlock 36 3 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b13 : treeBlock 39 3 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b14 : treeBlock 42 3 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b15 : treeBlock 45 3 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b16 : treeBlock 48 3 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b17 : treeBlock 51 3 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b18 : treeBlock 54 3 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b19 : treeBlock 57 3 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b20 : treeBlock 60 3 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b21 : treeBlock 63 3 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b22 : treeBlock 66 3 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b23 : treeBlock 69 3 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b24 : treeBlock 72 3 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b25 : treeBlock 75 3 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b26 : treeBlock 78 3 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b27 : treeBlock 81 3 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b28 : treeBlock 84 3 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b29 : treeBlock 87 3 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b30 : treeBlock 90 3 c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v10b31 : treeBlock 93 3 c10 = true := by decide +kernel
theorem v10ok : treeBlock 0 96 c10 = true :=
  (@jb 0 48 48 c10 (@jb 0 24 24 c10 (@jb 0 12 12 c10 (@jb 0 6 6 c10 (@jb 0 3 3 c10 v10b0 v10b1) (@jb 6 3 3 c10 v10b2 v10b3)) (@jb 12 6 6 c10 (@jb 12 3 3 c10 v10b4 v10b5) (@jb 18 3 3 c10 v10b6 v10b7))) (@jb 24 12 12 c10 (@jb 24 6 6 c10 (@jb 24 3 3 c10 v10b8 v10b9) (@jb 30 3 3 c10 v10b10 v10b11)) (@jb 36 6 6 c10 (@jb 36 3 3 c10 v10b12 v10b13) (@jb 42 3 3 c10 v10b14 v10b15)))) (@jb 48 24 24 c10 (@jb 48 12 12 c10 (@jb 48 6 6 c10 (@jb 48 3 3 c10 v10b16 v10b17) (@jb 54 3 3 c10 v10b18 v10b19)) (@jb 60 6 6 c10 (@jb 60 3 3 c10 v10b20 v10b21) (@jb 66 3 3 c10 v10b22 v10b23))) (@jb 72 12 12 c10 (@jb 72 6 6 c10 (@jb 72 3 3 c10 v10b24 v10b25) (@jb 78 3 3 c10 v10b26 v10b27)) (@jb 84 6 6 c10 (@jb 84 3 3 c10 v10b28 v10b29) (@jb 90 3 3 c10 v10b30 v10b31)))))
noncomputable def c9 := projNode stock Basis.domains l9 l8 emptyTbl (picks 9) (hints 9) 9
set_option maxRecDepth 100000 in
theorem v9b0 : treeBlock 0 3 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b1 : treeBlock 3 3 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b2 : treeBlock 6 3 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b3 : treeBlock 9 3 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b4 : treeBlock 12 3 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b5 : treeBlock 15 3 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b6 : treeBlock 18 3 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b7 : treeBlock 21 3 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b8 : treeBlock 24 3 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b9 : treeBlock 27 3 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b10 : treeBlock 30 3 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b11 : treeBlock 33 3 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b12 : treeBlock 36 3 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b13 : treeBlock 39 3 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b14 : treeBlock 42 3 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b15 : treeBlock 45 3 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b16 : treeBlock 48 3 c9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v9b17 : treeBlock 51 3 c9 = true := by decide +kernel
theorem v9ok : treeBlock 0 54 c9 = true :=
  (@jb 0 27 27 c9 (@jb 0 12 15 c9 (@jb 0 6 6 c9 (@jb 0 3 3 c9 v9b0 v9b1) (@jb 6 3 3 c9 v9b2 v9b3)) (@jb 12 6 9 c9 (@jb 12 3 3 c9 v9b4 v9b5) (@jb 18 3 6 c9 v9b6 (@jb 21 3 3 c9 v9b7 v9b8)))) (@jb 27 12 15 c9 (@jb 27 6 6 c9 (@jb 27 3 3 c9 v9b9 v9b10) (@jb 33 3 3 c9 v9b11 v9b12)) (@jb 39 6 9 c9 (@jb 39 3 3 c9 v9b13 v9b14) (@jb 45 3 6 c9 v9b15 (@jb 48 3 3 c9 v9b16 v9b17)))))
noncomputable def c8 := projNode stock Basis.domains l8 l7 emptyTbl (picks 8) (hints 8) 8
set_option maxRecDepth 100000 in
theorem v8b0 : treeBlock 0 3 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b1 : treeBlock 3 3 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b2 : treeBlock 6 3 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b3 : treeBlock 9 3 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b4 : treeBlock 12 3 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b5 : treeBlock 15 3 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b6 : treeBlock 18 3 c8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v8b7 : treeBlock 21 3 c8 = true := by decide +kernel
theorem v8ok : treeBlock 0 24 c8 = true :=
  (@jb 0 12 12 c8 (@jb 0 6 6 c8 (@jb 0 3 3 c8 v8b0 v8b1) (@jb 6 3 3 c8 v8b2 v8b3)) (@jb 12 6 6 c8 (@jb 12 3 3 c8 v8b4 v8b5) (@jb 18 3 3 c8 v8b6 v8b7)))
noncomputable def c7 := projNode stock Basis.domains l7 l6 emptyTbl (picks 7) (hints 7) 7
set_option maxRecDepth 100000 in
theorem v7b0 : treeBlock 0 3 c7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v7b1 : treeBlock 3 3 c7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v7b2 : treeBlock 6 3 c7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem v7b3 : treeBlock 9 2 c7 = true := by decide +kernel
theorem v7ok : treeBlock 0 11 c7 = true :=
  (@jb 0 6 5 c7 (@jb 0 3 3 c7 v7b0 v7b1) (@jb 6 3 2 c7 v7b2 v7b3))
noncomputable def c6 := projNode stock Basis.domains l6 emptyTbl emptyTbl (picks 6) (hints 6) 6
set_option maxRecDepth 100000 in
theorem v6b0 : treeBlock 0 2 c6 = true := by decide +kernel
theorem v6ok : treeBlock 0 2 c6 = true :=
  v6b0
theorem certified : ∀ f ≤ 15, treeBlock 0 (kwTableSize (levels f)) (projCheck stock Basis.domains levels (fun _ => emptyTbl) picks hints f) = true := by
  intro f hf
  interval_cases f
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact v6ok
  · exact v7ok
  · exact v8ok
  · exact v9ok
  · exact v10ok
  · exact v11ok
  · exact v12ok
  · exact v13ok
  · exact v14ok
  · exact v15ok
theorem result (ac : MonoLower 281474976710655 [280925288004615,1006632968,7516192816,0,60129542336,481036337920,0,77326187545,18320720130,280927519375936,142002356356,309808070688] 16777215 13)
    (bc : MonoLower 281474976710655 [281406324334599,1006632968,0,1073742064,15032386304,51539614720,281408488604688,21491605545,8724154434,1375736064,34896609924,0] 16777215 13) : MonoLower 281474976710655 raw 16777215 16 := by
  intro values build hit
  by_contra! h
  have rootMasked : ∀ w ∈ raw, Masked 281474976710655 w := by unfold Masked; decide +kernel
  obtain ⟨k,S,len,plan,sub⟩ := extractMonoPlan (stock := stock)
    (by decide +kernel : ∀ w ∈ stock, w ∈ raw) rootMasked (monoAdmissible build) hit
    (by unfold properWord; decide : properWord 281474976710655 16777215)
  have rootSub : ∀ w ∈ raw, w ∈ Basis.stock := by decide +kernel
  have e := Basis.rootFull (planRun plan) (fun w hw => rootSub w (sub w hw))
  rw [e] at plan
  have node : kwLookup (levels 15) 0 = some Basis.stock := by decide +kernel
  have mask : ∀ w ∈ stock, Masked 281474976710655 w := by unfold Masked; decide +kernel
  exact projLevelSound (budget := 15) (ds := Basis.domains) (stock := stock) (levels := levels)
    (memo := fun _ => emptyTbl) (picks := picks) (hints := hints) (Basis.cuts ac bc) mask certified
    (by intros; rfl) 15 (by decide) 0 Basis.stock node Basis.init k (by omega) plan
end D
theorem c0b0Lower : MonoLower 281474976710655 [246290738806791,4160749576,64424509488,206158431168,4123168607232,30786325606400,246569928495168,4947819069593,1108370006274,86469788672,8831526504964,19930862845984] 16777215 16 := D.result A.result B.result
def samplePoints (i : Fin 48) : Fin 6 × Fin 6 :=
  ([(0,1),(0,2),(0,4),(1,1),(2,1),(2,5),(3,0),(3,1),(3,2),(3,4),(4,3),(4,4),(5,0),(5,2),(5,3),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,0),(0,3),(0,5),(1,0),(1,2),(1,3),(1,4),(1,5),(2,0),(2,2),(2,3),(2,4),(3,3),(3,5),(4,0),(4,1),(4,2),(4,5),(5,1),(5,4),(5,5),(0,0),(0,0),(0,0)] : List (Fin 6 × Fin 6)).getD i.val (0, 0)

def sampleBase : List (BitVec 48) := [246290738806791,4160749576,64424509488,206158431168,4123168607232,30786325606400,246569928495168,4947819069593,1108370006274,86469788672,8831526504964,19930862845984]

theorem negative : ¬ PEqualNP.Represents.RepSizeAtMost
    (fun u v : Fin 6 => (14367465622 : ℕ).testBit (6 * u.val + v.val)) 15 := by
  intro h
  have bound := repLowerOnRows samplePoints sampleBase (16777215 : BitVec 48) 16
    (fun u v : Fin 6 => (14367465622 : ℕ).testBit (6 * u.val + v.val))
    (by decide +kernel) (by decide +kernel) c0b0Lower 15 h
  omega

end KW

namespace KW
theorem lower : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C → PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C → PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14367465622 (6 * i.val + j.val)) C → 16 ≤ C.size := by
  intro C hmono _ hrep
  by_contra h
  have hsize : C.size ≤ 15 := by omega
  exact negative ⟨C, hmono, hsize, hrep⟩
end KW

namespace Witness

private def witnessCircuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or,[0,3]⟩, ⟨.or,[4,8]⟩, ⟨.or,[7,11]⟩, ⟨.or,[5,10]⟩,
    ⟨.and,[2,14]⟩, ⟨.or,[6,13]⟩, ⟨.or,[7,13]⟩, ⟨.or,[9,12]⟩,
    ⟨.or,[3,15]⟩, ⟨.and,[17,20]⟩, ⟨.or,[15,18]⟩, ⟨.or,[16,21]⟩,
    ⟨.and,[19,22]⟩, ⟨.or,[23,24]⟩, ⟨.and,[1,7]⟩, ⟨.or,[25,26]⟩],27⟩

private theorem witnessMono : PEqualNP.MetaComplexity.Monotone2 witnessCircuit := by
  intro g hg
  simp only [witnessCircuit,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem witnessReadsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witnessCircuit := by
  have h : ∀ j : Fin witnessCircuit.gates.length,
      ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt witnessCircuit j.val).inputs,
        i < 12 + j.val := by
    decide +kernel
  intro j hj
  exact h ⟨j,hj⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
    C.size ≤ 16 ∧
    PEqualNP.Represents.Represents
      (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14367465622 (6 * i.val + j.val)) C := by
  refine ⟨witnessCircuit,witnessMono,witnessReadsBack,by decide,?_⟩
  decide +kernel

end Witness

end PEqualNP.Outside.V_meta_124458__k16_aux

theorem PEqualNP.Outside.V_meta_124458__k16 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14367465622 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14367465622 (6 * i.val + j.val)) C →
  16 ≤ C.size) := by
  exact ⟨PEqualNP.Outside.V_meta_124458__k16_aux.Witness.upper, PEqualNP.Outside.V_meta_124458__k16_aux.KW.lower⟩
