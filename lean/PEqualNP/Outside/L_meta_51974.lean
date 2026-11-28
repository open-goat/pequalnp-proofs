import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_51974.Contraction
abbrev Forest := Nat → Nat × Nat
def unpack (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)
def decodeNode (parentWidth width packed index : Nat) : Nat × Nat :=
  let entry := unpack packed width index
  (entry &&& ((1 <<< parentWidth) - 1), entry >>> parentWidth)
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
abbrev Word := Nat
abbrev RowState := Nat × List Word × List (Word × Word × Word)
abbrev CutCheck := RowState → Bool
def rootWords (base : List Word) (token : Nat) : List Word :=
  List.rec (motive := fun _ => Nat → List Word) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token
def rootState (base : List Word) (fuel token : Nat) : RowState :=
  (fuel, rootWords base token, [])
def insertWord (w : Word) (ws : List Word) : List Word :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws
abbrev Bound := Nat × List Word × Nat × Word
def maskFlat (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask
def flatCount (mask : Nat) (words : List Word) : Nat :=
  List.rec 0 (fun word _ count => if maskFlat mask word then count + 1 else count) words
def AvailableWord (mask : Nat) (bank : List Word) (word : Word) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank
def GateWord (mask : Nat) (bank : List Word) (out : Word) : Prop :=
  (∃ a, AvailableWord mask bank a ∧ out = mask ^^^ a) ∨
  (∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))
def WordBuilds (mask : Nat) (roots : List Word) : List Word → Prop
  | [] => True
  | w :: ws => GateWord mask roots w ∧ WordBuilds mask (w :: roots) ws
def Lower (mask : Nat) (roots : List Word) (target : Word) (minimum : Nat) : Prop :=
  ∀ values, WordBuilds mask roots values →
    AvailableWord mask (values ++ roots) target → minimum ≤ values.length
theorem restrictWord (mask : Nat) (word : Word) : word &&& mask &&& mask = word &&& mask := by
  simp
def AgreesAt (i j : Nat) (word : Word) : Prop :=
  word.testBit i = word.testBit j
def properWord (mask word : Word) : Prop := word ≠ 0 ∧ word ≠ mask
def binWord (isOr : Bool) (a b : Word) : Word :=
  if isOr then a ||| b else a &&& b
variable {mask : Nat} {target : Word}
def wordRep (mask : Nat) (ws : List Word) (w : Word) : Prop :=
  w ∈ ws ∨ ¬properWord mask w
def Masked (mask word : Nat) : Prop := word &&& mask = word
theorem insertWordMem {x w : Word} {ws : List Word} :
    x ∈ insertWord w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: insertWord w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]
theorem insertWordNodup {w : Word} {ws : List Word} (nd : ws.Nodup) (fresh : w ∉ ws) :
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
theorem insertWordSet (w : Word) (ws : List Word) :
    (insertWord w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [insertWordMem]
theorem eraseWordSet {ws : List Word} (nd : ws.Nodup) (w : Word) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]
def keepWord (save : Bool) (w : Word) (ws : List Word) : List Word :=
  if save then ws else ws.erase w
theorem keepNodup {ws : List Word} (nd : ws.Nodup) (save : Bool) (w : Word) :
    (keepWord save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd
theorem keepSubset (save : Bool) (w : Word) (ws : List Word) :
    ∀ v ∈ keepWord save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h
theorem keepSet {ws : List Word} (nd : ws.Nodup) {w : Word} {U : Finset Word}
    (eq : ws.toFinset = insert w U) :
    (keepWord (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [keepWord, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [keepWord, hw, eraseWordSet nd, eq]
theorem keepPairSet {ws : List Word} (nd : ws.Nodup) {a b : Word} {U : Finset Word}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (keepWord (decide (b ∈ U)) b (keepWord (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := keepSet nd eq
  rw [x] at h
  exact keepSet (keepNodup nd _ _) h
theorem getWord {ws : List Word} {x : Word} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb
theorem rootWordSublist (base : List Word) (token : Nat) : (rootWords base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then rootWords ws (token >>> 1)
      else w :: rootWords ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _
theorem rootToken (base : List Word) (S : Finset Word) :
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
theorem positiveInMask {i : Nat} (mt : Masked mask target) (ht : target.testBit i = true) :
    mask.testBit i = true := by
  have h := congrArg (fun n : Nat => n.testBit i) mt
  simpa [Nat.testBit_and, ht] using h
variable {rows : Nat}
def fullMask (rows : Nat) : Nat := 2 ^ rows - 1
theorem notNat (v : BitVec rows) : (~~~v).toNat = fullMask rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl
theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))
abbrev maskedFlat (m a : Word) : Prop := a &&& m = 0 ∨ a &&& m = m
def flatSet (m : Word) (s : Finset (Word)) := s.filter (maskedFlat m)
def visibleWords (m : Word) (s : Finset (Word)) := s.image fun w => w &&& m
theorem flIns {m a : Word} {s : Finset (Word)} (ha : a ∉ s) :
    (flatSet m (insert a s)).card = (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases f : maskedFlat m a <;> simp [flatSet,Finset.filter_insert,f,ha]
theorem flLe (m a : Word) (s : Finset (Word)) :
    (flatSet m (insert a s)).card ≤ (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [flIns old]
theorem prIns (m a : Word) (s : Finset (Word)) :
    visibleWords m (insert a s) = insert (a &&& m) (visibleWords m s) := Finset.image_insert ..
theorem cofNot {mask m : Nat} (sub : mask &&& m = m) (a : Word) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]
theorem cofBinary (m a b : Word) (d : Bool) :
    binWord d a b &&& m = binWord d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [binWord, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp
theorem flNot {mask m : Nat} (sub : mask &&& m = m) (a : Word) :
    maskedFlat m (mask ^^^ a) ↔ maskedFlat m a := by
  unfold maskedFlat
  rw [cofNot sub]
  constructor <;> intro h
  · rcases h with h | h
    · right
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
    · left
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
  · rcases h with h | h <;> simp [h]
def projectedStock (m : Word) (s : Finset (Word)) := insert 0 (insert m (visibleWords m s))
theorem flatCountCard (mask : Nat) {words : List Word} (nodup : words.Nodup) :
    flatCount mask words = (flatSet mask words.toFinset).card := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    have nd := List.nodup_cons.mp nodup
    have fresh : w ∉ ws.toFinset := by simpa using nd.1
    have bool : maskFlat mask w = true ↔ maskedFlat mask w := by
      simp [maskFlat, maskedFlat]
    change (if maskFlat mask w then flatCount mask ws + 1 else flatCount mask ws) = _
    rw [List.toFinset_cons, flIns fresh, ih nd.2]
    by_cases h : maskedFlat mask w
    · simp [h, bool.mpr h]
    · have no : maskFlat mask w = false := Bool.eq_false_iff.mpr (fun ht => h (bool.mp ht))
      simp [h, no]
abbrev PointWire (rows : Nat) := Fin rows → Bool
def encodePoint (f : PointWire rows) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn
theorem encodeBit (f : PointWire rows) (i : Fin rows) :
    (encodePoint f).getLsbD i.val = f i := by
  simp only [encodePoint, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]
theorem encodeAnd (a b : PointWire rows) :
    encodePoint (fun i => a i && b i) = encodePoint a &&& encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
theorem encodeOr (a b : PointWire rows) :
    encodePoint (fun i => a i || b i) = encodePoint a ||| encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
def pointWord (f : PointWire rows) : Word := (encodePoint f).toNat
def relabel (sourceIndex : Fin rows → Fin rows) (word : Word) : Word :=
  pointWord fun i => word.testBit (sourceIndex i).val
theorem pointZero : pointWord (fun _ : Fin rows => false) = 0 := by
  have eq : encodePoint (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp
  simp [pointWord, eq]
theorem relabelZero (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex 0 = 0 := by
  simpa [relabel] using (pointZero (rows := rows))
theorem relabelAnd (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    relabel sourceIndex (a &&& b) = relabel sourceIndex a &&& relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_and, pointWord, encodeAnd, BitVec.toNat_and]
theorem relabelOr (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    relabel sourceIndex (a ||| b) = relabel sourceIndex a ||| relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_or, pointWord, encodeOr, BitVec.toNat_or]
theorem relabelXor (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    relabel sourceIndex (a ^^^ b) = relabel sourceIndex a ^^^ relabel sourceIndex b := by
  have eq : encodePoint (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      encodePoint (fun i => a.testBit (sourceIndex i).val) ^^^
      encodePoint (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [relabel, pointWord, BitVec.toNat_xor] using congrArg BitVec.toNat eq
theorem relabelBit (sourceIndex : Fin rows → Fin rows) (word : Word) (i : Fin rows) :
    (relabel sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  encodeBit _ i
theorem relabelOutside (sourceIndex : Fin rows → Fin rows) (word i : Word) (h : rows ≤ i) :
    (relabel sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (encodePoint _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)
theorem relabelInj (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Word} (ba : Masked (fullMask rows) a) (bb : Masked (fullMask rows) b)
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
namespace PackedRect
def full : ℕ := 22300745198530623141535718272648361505980415
def IsRect (R : ℕ → Prop) : Prop :=
  ∀ e i e' i' : ℕ, e < 12 → i < 12 → e' < 12 → i' < 12 →
    R (12 * e + i) → R (12 * e' + i') → R (12 * e + i')
def Part (zs : List ((ℕ → Prop) × ℕ)) : Prop :=
  (∀ z ∈ zs, IsRect z.1) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → q < 144) ∧
  (zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False)) ∧
  (∀ q, q < 144 → ∃ z ∈ zs, z.1 q) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true)
end PackedRect
abbrev Witness := Word × Nat × Nat
def witnessWord (w : Witness) : Word := w.1
def essentialB (mask target : Word) (stock : List Word) (entry : Witness) : Bool :=
  let (w,p,n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)
def unpackWitnesses (stock : List Word) (codes : List Nat) : List Witness :=
  List.rec [] (fun code _ rest =>
    (stock.getD (code >>> 18) 0, (code >>> 9) &&& 511, code &&& 511) :: rest) codes
def DagAuto (mask goal : Word) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ relabel select mask = mask ∧ relabel select goal = goal
abbrev WordMoveStep := List (Word × Nat) × List (Word × Nat)
abbrev WordMove := List WordMoveStep
def mixStep (m : WordMoveStep) (w : Word) : Word :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right
def BitLinear (f : Word → Word) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true
theorem bitLinearZero : BitLinear (fun _ => 0) := by
  simp [BitLinear]
theorem bitLinearOr {f g : Word → Word} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f w ||| g w) := by
  intro w i
  change ((f w ||| g w).testBit i = true) ↔ _
  simp only [Nat.testBit_or, Bool.or_eq_true]
  rw [hf w i, hg w i]
  constructor
  · rintro (⟨j,hw,hj⟩ | ⟨j,hw,hj⟩)
    · exact ⟨j,hw,Or.inl hj⟩
    · exact ⟨j,hw,Or.inr hj⟩
  · rintro ⟨j,hw,hj | hj⟩
    · exact Or.inl ⟨j,hw,hj⟩
    · exact Or.inr ⟨j,hw,hj⟩
theorem bitLinearLeft (mask n : Nat) : BitLinear (fun w => (w &&& mask) <<< n) := by
  intro w i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hw, hm⟩
    exact ⟨i-n,hw,h,rfl,hm⟩
  · rintro ⟨j,hw,h,rfl,hm⟩
    exact ⟨h,hw,hm⟩
theorem bitLinearRight (mask n : Nat) : BitLinear (fun w => (w &&& mask) >>> n) := by
  intro w i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw,hm⟩
    exact ⟨n+i,hw,rfl,hm⟩
  · rintro ⟨j,hw,rfl,hm⟩
    exact ⟨hw,hm⟩
theorem mixStepLinear (move : WordMoveStep) : BitLinear (mixStep move) := by
  obtain ⟨left, right⟩ := move
  unfold mixStep
  apply bitLinearOr
  · induction left with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearLeft part count) ih
  · induction right with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearRight part count) ih
def mixMove (move : WordMove) (w : Word) : Word :=
  (List.rec (motive := fun _ => Word → Word) id
    (fun step _ next w => next (mixStep step w)) move) w
theorem bitLinearId : BitLinear id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]
theorem bitLinearComp {f g : Word → Word} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f (g w)) := by
  intro w i
  change (f (g w)).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (g (2 ^ j))).testBit i = true
  rw [hf]
  constructor
  · rintro ⟨j,gj,fj⟩
    obtain ⟨k,wk,gk⟩ := (hg w j).mp gj
    exact ⟨k,wk,(hf (g (2^k)) i).mpr ⟨j,gk,fj⟩⟩
  · rintro ⟨j,wj,h⟩
    obtain ⟨k,gk,fk⟩ := (hf (g (2^j)) i).mp h
    exact ⟨k,(hg w k).mpr ⟨j,wj,gk⟩,fk⟩
theorem mixMoveLinear (move : WordMove) : BitLinear (mixMove move) := by
  induction move with
  | nil => exact bitLinearId
  | cons op ops ih =>
    change BitLinear (fun w => mixMove ops (mixStep op w))
    exact bitLinearComp ih (mixStepLinear op)
def permuteAxes (axes : List Nat) (offset row : Nat) : Nat :=
  offset ^^^ (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun j _ next i => (if row.testBit i then 1 <<< j else 0) ||| next (i + 1)) axes) 0
theorem relabelLinear (select : Fin rows → Fin rows) : BitLinear (relabel select) := by
  intro w i
  by_cases inside : i < rows
  · let ii : Fin rows := ⟨i,inside⟩
    change (relabel select w).testBit ii.val = true ↔ _
    rw [relabelBit]
    constructor
    · intro h
      refine ⟨(select ii).val,h,?_⟩
      change (relabel select (2 ^ (select ii).val)).testBit ii.val = true
      rw [relabelBit, Nat.testBit_two_pow]
      simp
    · rintro ⟨j,h,bit⟩
      change (relabel select (2^j)).testBit ii.val = true at bit
      rw [relabelBit, Nat.testBit_two_pow, decide_eq_true_eq] at bit
      exact bit ▸ h
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]
    simp [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]
theorem wordMoveAgreement {select : Fin rows → Fin rows} {mask : Word} {move : WordMove}
    (bounded : Masked (fullMask rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = relabel select (2 ^ i.val))
    {w : Word} (masked : Masked mask w) : mixMove move w = relabel select w := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [mixMoveLinear, relabelLinear]
  have source {j : Nat} (bit : w.testBit j = true) :
      mixMove move (2^j) = relabel select (2^j) := by
    have m : mask.testBit j = true := by
      have eq := congrArg (fun x : Nat => x.testBit j) masked
      simpa [Nat.testBit_and, bit] using eq
    have within : j < rows := by
      have eq := congrArg (fun x : Nat => x.testBit j) bounded
      simpa [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, m] using eq
    exact basis ⟨j,within⟩ m
  constructor <;> rintro ⟨j,hj,hi⟩
  · exact ⟨j,hj,by rwa [← source hj]⟩
  · exact ⟨j,hj,by rwa [source hj]⟩
theorem relabelBasis {select inverse : Fin rows → Fin rows}
    (left : ∀ i, inverse (select i) = i) :
    ∀ j : Fin rows, select (inverse j) = j →
      relabel select (2 ^ j.val) = 2 ^ (inverse j).val := by
  intro j right
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · let pos : Fin rows := ⟨i,inside⟩
    change (relabel select (2 ^ j.val)).testBit pos.val = _
    rw [relabelBit, Nat.testBit_two_pow, Nat.testBit_two_pow]
    apply (Bool.eq_iff_iff).mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro eq
      have e : j = select pos := Fin.ext eq
      rw [e,left]
    · intro eq
      have hp : inverse j = pos := Fin.ext eq
      rw [← hp, right]
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside), Nat.testBit_two_pow]
    have ne : (inverse j).val ≠ i := by have := (inverse j).isLt; omega
    simp [ne]
theorem dagAutoFromMove {select inverse : Fin rows → Fin rows} {mask goal : Word} {move : WordMove}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : Masked (fullMask rows) mask)
    (gm : Masked mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : mixMove move mask = mask) (sameGoal : mixMove move goal = goal) :
    DagAuto mask goal select ∧ ∀ w, Masked mask w → mixMove move w = relabel select w := by
  have agree {w : Word} (hw : Masked mask w) : mixMove move w = relabel select w :=
    wordMoveAgreement bm (fun i h => (basis i h).trans (relabelBasis left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [Masked])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩
theorem maskedBelow {mask w : Word} (bm : Masked (fullMask rows) mask)
    (bw : Masked mask w) : Masked (fullMask rows) w := by
  unfold Masked at *
  rw [← bw, Nat.land_assoc, bm, bw]
theorem maskedTransfer {mask w : Word} {select : Fin rows → Fin rows}
    (same : relabel select mask = mask) (hw : Masked mask w) :
    Masked mask (relabel select w) := by
  unfold Masked at *
  rw [← same, ← relabelAnd, hw]
def dagForceWord {α : Type} (word : Word) (cont : Word → α) : α :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word
theorem dagForceWordEq {α : Type} (word : Word) (cont : Word → α) :
    dagForceWord word cont = cont word := by cases word <;> rfl
def dagForceWords (words : List Word) (cont : List Word → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Word → Bool) → Bool) (fun k => k [])
    (fun w _ next k => dagForceWord w (fun v => next (fun rest => k (v :: rest)))) words) cont
theorem dagForceWordsEq (words : List Word) (cont : List Word → Bool) :
    dagForceWords words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change dagForceWord w (fun v => dagForceWords ws (fun rest => cont (v :: rest))) = _
    rw [dagForceWordEq, ih]
abbrev DagLink := Nat × Nat
abbrev DagLinks := Nat → Nat → Option DagLink
def dagPartition (directed : Bool) (ws : List Word) : Word → Word → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      Nat.beq p 0 || Nat.beq n 0 ||
      dagForceWord (p &&& w) (fun up =>
        dagForceWord (n &&& w) (fun down =>
          rest up down &&
            dagForceWord (p ^^^ up) (fun offP =>
              dagForceWord (if directed then n else n ^^^ down) (rest offP))))) ws
theorem dagOffBits {v w : Word} {i : Nat} (bit : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at bit
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at bit ⊢
theorem dagPartitionSound {directed : Bool} {ws : List Word} {positive negative : Word}
    (fail : dagPartition directed ws positive negative = false) :
    ∃ p n, positive.testBit p = true ∧ negative.testBit n = true ∧
      ∀ w ∈ ws, if directed then w.testBit p = true → w.testBit n = true
                  else w.testBit p = w.testBit n := by
  have nonempty {w : Word} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i
    simp [all i]
  induction ws generalizing positive negative with
  | nil =>
    change (Nat.beq positive 0 || Nat.beq negative 0) = false at fail
    simp only [Bool.or_eq_false_iff] at fail
    obtain ⟨p,hp⟩ := nonempty (w := positive) (fun eq => by simp [eq] at fail)
    obtain ⟨n,hn⟩ := nonempty (w := negative) (fun eq => by simp [eq] at fail)
    exact ⟨p,n,hp,hn,by simp⟩
  | cons w ws ih =>
    change (Nat.beq positive 0 || Nat.beq negative 0 ||
      dagForceWord (positive &&& w) (fun up =>
        dagForceWord (negative &&& w) (fun down =>
          dagPartition directed ws up down &&
            dagForceWord (positive ^^^ up) (fun offP =>
              dagForceWord (if directed then negative else negative ^^^ down)
                (dagPartition directed ws offP))))) = false at fail
    simp only [dagForceWordEq, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p,n,hp,hn,agree⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p,n,hp.1,hn.1,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · simp [hp.2, hn.2]
      · exact agree _ tail
    · obtain ⟨p,n,hp,hn,agree⟩ := ih off
      have hp' := dagOffBits hp
      cases mode : directed
      · have hn' : negative.testBit n = true ∧ w.testBit n = false := by
          apply dagOffBits
          simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn'.1,?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2, hn'.2]
        · simpa [mode] using agree _ tail
      · have hn' : negative.testBit n = true := by simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn',?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2]
        · simpa [mode] using agree _ tail
abbrev DagSample := Nat × Nat
abbrev DagSignals := Word × Word
abbrev DagCounts := Word × Word × Word
def dagForceCache (tags : List DagSignals) (use : List DagSignals → Bool) : Bool :=
  (List.rec (motive := fun _ => (List DagSignals → Bool) → Bool) (fun k => k [])
    (fun tag _ next k =>
      dagForceWord tag.1 (fun up => dagForceWord tag.2 (fun down =>
        next (fun tail => k ((up,down)::tail))))) tags) use
theorem dagForceCacheEq (tags : List DagSignals) (use : List DagSignals → Bool) :
    dagForceCache tags use = use tags := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag rest ih =>
    obtain ⟨a,b⟩ := tag
    change dagForceWord a (fun up => dagForceWord b (fun down =>
      dagForceCache rest (fun tail => use ((up,down)::tail)))) = _
    simp only [dagForceWordEq, ih]
def dagSignalContrast (directed : Bool) (full : Word) (tag : DagSignals) : Word :=
  if directed then tag.1 &&& (tag.2 ^^^ full) else tag.1 ^^^ tag.2
def dagCountStep (acc : DagCounts) (column : Word) : DagCounts :=
  (acc.1 ||| column, acc.2.1 ||| (acc.1 &&& column), acc.2.2 ||| (acc.2.1 &&& column))
def dagCountSigns (directed : Bool) (full : Word) (tags : List DagSignals)
    (use : DagCounts → Bool) : Bool :=
  (List.rec (motive := fun _ => (DagCounts → Bool) → Bool) (fun k => k (0,0,0))
    (fun tag _ more k =>
      dagForceWord (dagSignalContrast directed full tag) (fun column =>
        more (fun acc =>
          dagForceWord (acc.1 ||| column) (fun once =>
            dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
              dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => k (once,twice,thrice)))))))
    tags) use
theorem dagCountSignsEq (directed : Bool) (full : Word) (tags : List DagSignals)
    (use : DagCounts → Bool) : dagCountSigns directed full tags use =
    use (tags.foldr (fun tag acc => dagCountStep acc (dagSignalContrast directed full tag)) (0,0,0)) := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag tags ih =>
    change dagForceWord (dagSignalContrast directed full tag) (fun column =>
      dagCountSigns directed full tags (fun acc =>
        dagForceWord (acc.1 ||| column) (fun once =>
          dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
            dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => use (once,twice,thrice)))))) = _
    simp only [dagForceWordEq, ih]
    rfl
def dagPairReject (mask goal : Word) (directed : Bool) (ws : List Word) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    let p := code &&& 511
    let n := code >>> 9
    goal.testBit p && mask.testBit n && !goal.testBit n &&
      ws.all (fun w => if directed then !(w.testBit p) || w.testBit n
                       else w.testBit p == w.testBit n)
abbrev DagTagged := Word × DagSignals
def dagTagBases (stock : List Word) (positive negative width : Nat) : List DagTagged :=
  (List.rec (motive := fun _ => Nat → List DagTagged) (fun _ => [])
    (fun w _ next i => (w, unpack positive width i, unpack negative width i) :: next (i+1)) stock) 0
def dagTagRoot (bank : List DagTagged) (token : Nat) : List DagTagged :=
  (List.rec (motive := fun _ => Nat → List DagTagged) (fun _ => [])
    (fun tag _ next k =>
      if Nat.beq (k &&& 1) 0 then next (k >>> 1) else tag :: next (k >>> 1)) bank) token
def dagTagKeep (keep : Bool) (w : Word) (bank : List DagTagged) : List DagTagged :=
  if keep then bank
  else List.rec [] (fun tag tail next => if Nat.beq tag.1 w then tail else tag :: next) bank
def dagTagInsert (tag : DagTagged) (bank : List DagTagged) : List DagTagged :=
  List.rec [tag] (fun old tail next => if Nat.ble tag.1 old.1 then tag :: old :: tail else old :: next) bank
def dagStateOK (mask : Word) (ws : List Word) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)
theorem dagStateOKSpec {mask : Word} {ws : List Word} (ok : dagStateOK mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, Masked mask w := by
  simp only [dagStateOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩
theorem dagInsertLength (w : Word) (ws : List Word) :
    (insertWord w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (if w ≤ a then w :: a :: ws else a :: insertWord w ws).length = _
    split <;> simp [ih]
theorem dagKeepLength (keep : Bool) (w : Word) (ws : List Word) :
    ws.length - (if keep then 0 else 1) ≤ (keepWord keep w ws).length := by
  cases keep
  · exact List.le_length_erase
  · simp [keepWord]
theorem dagKeepMem {ws : List Word} {x w : Word} {keep : Bool}
    (nd : ws.Nodup) (h : w ∈ keepWord keep x ws) : w ∈ ws ∧ (keep = true ∨ w ≠ x) := by
  cases keep
  · simpa [keepWord, nd.mem_erase_iff, and_comm] using h
  · simpa [keepWord] using h
theorem dagKeepNodup {ws : List Word} (nd : ws.Nodup) (keep : Bool) (x : Word) :
    (keepWord keep x ws).Nodup := by
  cases keep
  · exact nd.erase x
  · exact nd
theorem readWordMasked {mask : Word} {ws : List Word}
    (all : ∀ w ∈ ws, Masked mask w) (i : Nat) : Masked mask (ws.getD i 0) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : ws[i]? with
  | none => simp [Masked]
  | some w => exact all w (List.mem_of_getElem? h)
def DagMovesOK (mask goal : Word) (width : Nat) (moves : Array WordMove) : Prop :=
  ∀ (i : Nat) (m : WordMove), moves[i]? = some m →
    ∃ select : Fin width → Fin width, DagAuto mask goal select ∧
      ∀ w, Masked mask w → mixMove m w = relabel select w
abbrev DagMoveRecord (width : Nat) := WordMove × (Fin width → Fin width) × (Fin width → Fin width)
def dagMoves (cert : List (DagMoveRecord width)) : Array WordMove := (cert.map Prod.fst).toArray
def dagMoveRecordProps {width : Nat} (mask goal : Word) (entry : DagMoveRecord width) : Prop :=
  let (move, select, inverse) := entry
  (∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal
def dagMoveRecordOK {width : Nat} (mask goal : Word) (entry : DagMoveRecord width) : Bool :=
  let (move, select, inverse) := entry
  decide ((∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal)
theorem dagMoveRecordSpec {width : Nat} {mask goal : Word} {entry : DagMoveRecord width}
    (ok : dagMoveRecordOK mask goal entry = true) : dagMoveRecordProps mask goal entry := by
  rcases entry with ⟨move,select,inverse⟩
  unfold dagMoveRecordProps
  exact of_decide_eq_true ok
theorem dagMovesOfCheck {width : Nat} {mask goal : Word} {cert : List (DagMoveRecord width)}
    (ok : cert.all (dagMoveRecordOK mask goal) = true) :
    DagMovesOK mask goal width (dagMoves cert) := by
  intro i m get
  simp only [dagMoves, List.getElem?_toArray, List.getElem?_map] at get
  cases e : cert[i]? with
  | none => simp [e] at get
  | some entry =>
    have eq : entry.1 = m := by simpa [e] using get
    rcases entry with ⟨move,select,inverse⟩
    obtain ⟨left,right,bm,gm,basis,mm,mg⟩ :=
      dagMoveRecordSpec (List.all_eq_true.mp ok _ (List.mem_of_getElem? e))
    subst m
    exact ⟨select, dagAutoFromMove left right bm gm basis mm mg⟩
def projectDAGStock (mask : Word) (source : List Word) (indices : List Nat) : List Word :=
  List.rec [] (fun i _ rest => (mask &&& source.getD i 0) :: rest) indices
theorem stockMaskedOfCheck {mask : Word} {stock : List Word}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, Masked mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)
def dagShift (mask : Word) (move : WordMove) (word : Word) : Word :=
  mixMove move (word &&& mask)
def dagShiftUnique (mask : Word) (move : WordMove) : Nat → Word → Bool :=
  Nat.rec (fun _ => true) (fun i next occupied =>
    if mask.testBit i then
      dagForceWord (mixMove move (2^i)) (fun col =>
        Nat.beq (col &&& occupied) 0 && dagForceWord (occupied ||| col) next)
    else next occupied)
theorem dagShiftLinear (mask : Word) (move : WordMove) : BitLinear (dagShift mask move) := by
  apply bitLinearComp (mixMoveLinear move)
  simpa using bitLinearRight mask 0
theorem dagShiftBasis (mask : Word) (move : WordMove) (i : Nat) :
    dagShift mask move (2 ^ i) = if mask.testBit i then mixMove move (2^i) else 0 := by
  have select : 2 ^ i &&& mask = if mask.testBit i then 2^i else 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases same : i = j
    · subst j
      simp only [Nat.testBit_and, Nat.testBit_two_pow, decide_true, Bool.true_and]
      cases mask.testBit i <;> simp
    · cases h : mask.testBit i <;> simp [Nat.testBit_and, Nat.testBit_two_pow, same, h]
  rw [dagShift, select]
  split
  · rfl
  · apply Nat.eq_of_testBit_eq
    intro j
    apply Bool.eq_iff_iff.mpr
    rw [mixMoveLinear]
    simp
theorem dagShiftUniqueSpec {mask : Word} {move : WordMove} {n : Nat} {occupied : Word}
    (ok : dagShiftUnique mask move n occupied = true) :
    (∀ j < n, ∀ b, (dagShift mask move (2^j)).testBit b = true → occupied.testBit b = false) ∧
    (∀ j < n, ∀ k < n, ∀ b, (dagShift mask move (2^j)).testBit b = true →
      (dagShift mask move (2^k)).testBit b = true → j = k) := by
  induction n generalizing occupied with
  | zero => simp
  | succ n ih =>
    let col := mixMove move (2^n)
    change (if mask.testBit n then dagForceWord col (fun w =>
      Nat.beq (w &&& occupied) 0 && dagForceWord (occupied ||| w) (dagShiftUnique mask move n))
      else dagShiftUnique mask move n occupied) = true at ok
    cases active : mask.testBit n
    · simp [active,dagForceWordEq] at ok
      obtain ⟨existing,unique⟩ := ih ok
      have dead : dagShift mask move (2^n) = 0 := by simp [dagShiftBasis,active]
      refine ⟨?_,?_⟩
      · intro j hj b h
        by_cases same : j = n
        · simp [same,dead] at h
        · exact existing j (by omega) b h
      · intro j hj k hk b a c
        by_cases e : j = n
        · simp [e,dead] at a
        by_cases e' : k = n
        · simp [e',dead] at c
        exact unique j (by omega) k (by omega) b a c
    · simp only [active,ite_true,dagForceWordEq,Bool.and_eq_true] at ok
      have disjoint := Nat.beq_eq.mp ok.1
      obtain ⟨existing,unique⟩ := ih ok.2
      have colEq : dagShift mask move (2^n) = col := by simp [dagShiftBasis,active,col]
      have old {j b : Nat} (hj : j < n) (h : (dagShift mask move (2^j)).testBit b = true) :
          occupied.testBit b = false ∧ col.testBit b = false := by
        simpa [Nat.testBit_or, Bool.or_eq_false_iff] using existing j hj b h
      refine ⟨?_,?_⟩
      · intro j hj b h
        by_cases same : j = n
        · rw [same,colEq] at h
          have bit := congrArg (fun w => Nat.testBit w b) disjoint
          simpa [Nat.testBit_and,h] using bit
        · exact (old (by omega) h).1
      · intro j hj k hk b a c
        by_cases e : j = n
        · by_cases e' : k = n
          · exact e.trans e'.symm
          · rw [e,colEq,(old (by omega) c).2] at a
            contradiction
        by_cases e' : k = n
        · rw [e',colEq,(old (by omega) a).2] at c
          contradiction
        exact unique j (by omega) k (by omega) b a c
theorem dagShiftGates {mask : Word} {move : WordMove} {width : Nat}
    (bounded : Masked (fullMask width) mask) (checked : dagShiftUnique mask move width 0 = true) :
    (∀ a b, dagShift mask move (a &&& b) = dagShift mask move a &&& dagShift mask move b) ∧
    (∀ a b, dagShift mask move (a ||| b) = dagShift mask move a ||| dagShift mask move b) ∧
    (∀ a b, dagShift mask move (a ^^^ b) = dagShift mask move a ^^^ dagShift mask move b) := by
  let f := dagShift mask move
  have lin := dagShiftLinear mask move
  have uniq {j k i : Nat} (hj : (f (2^j)).testBit i = true) (hk : (f (2^k)).testBit i = true) : j = k := by
    have within {m : Nat} (a : (f (2^m)).testBit i = true) : m < width := by
      by_contra! big
      have eq := congrArg (fun w => Nat.testBit w m) bounded
      have zero : mask.testBit m = false := by
        simpa [Masked,fullMask,Nat.testBit_and,Nat.testBit_two_pow_sub_one,show ¬m < width by omega] using eq.symm
      simp [f,dagShiftBasis,zero] at a
    exact (dagShiftUniqueSpec checked).2 j (within hj) k (within hk) i hj hk
  refine ⟨?_,?_,?_⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_and, Bool.and_eq_true, lin, lin, lin]
    constructor
    · rintro ⟨j,hj,h⟩
      rw [Nat.testBit_and, Bool.and_eq_true] at hj
      exact ⟨⟨j,hj.1,h⟩,⟨j,hj.2,h⟩⟩
    · rintro ⟨⟨j,hj,q⟩,⟨k,hk,r⟩⟩
      have same := uniq q r
      subst k
      exact ⟨j,by simp [Nat.testBit_and,hj,hk],q⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr
    rw [lin (a ||| b) i, Nat.testBit_or, Bool.or_eq_true, lin a i, lin b i]
    simp only [Nat.testBit_or, Bool.or_eq_true]
    constructor
    · rintro ⟨j,(left | right),same⟩
      · exact Or.inl ⟨j,left,same⟩
      · exact Or.inr ⟨j,right,same⟩
    · rintro (⟨j,left,same⟩ | ⟨j,right,same⟩)
      · exact ⟨j,Or.inl left,same⟩
      · exact ⟨j,Or.inr right,same⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    have l := lin a i
    have r := lin b i
    have v := lin (a ^^^ b) i
    cases pa : (f a).testBit i <;> cases pb : (f b).testBit i
    · rw [Nat.testBit_xor,pa,pb]
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨j,hj,h⟩ := v.mp yes
      have disj : a.testBit j = true ∨ b.testBit j = true := by
        rw [Nat.testBit_xor] at hj
        cases aj : a.testBit j <;> cases bj : b.testBit j <;> simp [aj,bj] at hj ⊢
      rcases disj with da | db
      · have := l.mpr ⟨j,da,h⟩
        change (f a).testBit i = true at this
        simp [pa] at this
      · have := r.mpr ⟨j,db,h⟩
        change (f b).testBit i = true at this
        simp [pb] at this
    · rw [Nat.testBit_xor,pa,pb]
      apply v.mpr
      obtain ⟨j,hj,h⟩ := r.mp pb
      have notA : a.testBit j = false := Bool.eq_false_iff.mpr (fun yes => by
        have := l.mpr ⟨j,yes,h⟩
        change (f a).testBit i = true at this
        simp [pa] at this)
      exact ⟨j,by simp [Nat.testBit_xor,notA,hj],h⟩
    · rw [Nat.testBit_xor,pa,pb]
      apply v.mpr
      obtain ⟨j,hj,h⟩ := l.mp pa
      have notB : b.testBit j = false := Bool.eq_false_iff.mpr (fun yes => by
        have := r.mpr ⟨j,yes,h⟩
        change (f b).testBit i = true at this
        simp [pb] at this)
      exact ⟨j,by simp [Nat.testBit_xor,hj,notB],h⟩
    · rw [Nat.testBit_xor,pa,pb]
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨j,hj,h⟩ := v.mp yes
      obtain ⟨a',ha,q⟩ := l.mp pa
      obtain ⟨b',hb,r⟩ := r.mp pb
      have ea := uniq h q
      have eb := uniq h r
      rw [← ea] at ha
      rw [← eb] at hb
      simp [Nat.testBit_xor,ha,hb] at hj
def hcsGateVal {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0
def hcsStep {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [hcsGateVal bank g]
theorem hcsGetDBit {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp
theorem hcsAndBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]
theorem hcsOrBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]
theorem hcsGateBit {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (hcsGateVal bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsAndBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsOrBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, hcsGetDBit]
theorem hcsFoldBits {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl hcsStep bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (hcsStep bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [hcsStep, List.map_append, List.map_cons, List.map_nil,
        hcsGateBit bank i g (hfan g List.mem_cons_self).1]
    rw [ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]
def GateWordMono (mask : Nat) (bank : List Word) (out : Word) : Prop :=
  ∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b)
def WordBuildsMono (mask : Nat) (roots : List Word) : List Word → Prop
  | [] => True
  | w :: ws => GateWordMono mask roots w ∧ WordBuildsMono mask (w :: roots) ws
def MonoLower (mask : Nat) (roots : List Word) (target : Word) (minimum : Nat) : Prop :=
  ∀ values, WordBuildsMono mask roots values →
    AvailableWord mask (values ++ roots) target → minimum ≤ values.length
theorem gateMonoOfAvailable {mask : Nat} {bank : List Word} {w : Word}
    (av : AvailableWord mask bank w) : GateWordMono mask bank w :=
  ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩
def maskFlatF (mask word : Word) : Bool :=
  dagForceWord (word &&& mask) (fun v => v == 0 || v == mask)
theorem maskFlatF_eq (mask word : Word) : maskFlatF mask word = maskFlat mask word := by
  simp [maskFlatF, maskFlat, dagForceWordEq]
def flatCountF (mask : Word) (words : List Word) : Nat :=
  List.rec 0 (fun word _ count => if maskFlatF mask word then count + 1 else count) words
theorem flatCountF_eq (mask : Word) (words : List Word) : flatCountF mask words = flatCount mask words := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    change (if maskFlatF mask w then flatCountF mask ws + 1 else flatCountF mask ws) =
      (if maskFlat mask w then flatCount mask ws + 1 else flatCount mask ws)
    rw [maskFlatF_eq, ih]
def dagBoundHeaderOK (target : Word) (bound : Bound) : Bool :=
  let (mask, _, _, goal) := bound
  (target &&& mask) == goal && goal != 0 && goal != mask
abbrev DagLinkList := Nat → List (Nat × Nat × Nat)
def dagUnpackLinksGo (data width tokenBits destBits tokMask destMask : Nat) : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, pos =>
      dagForceWord (unpack data width pos) (fun code =>
        dagForceWord (code &&& tokMask) (fun tk =>
          dagForceWord ((code >>> tokenBits) &&& destMask) (fun ds =>
            dagForceWord (code >>> (tokenBits + destBits)) (fun au =>
              (tk, ds, au) :: dagUnpackLinksGo data width tokenBits destBits tokMask destMask n (pos + 1)))))
def dagExtractLinks (index data indexWidth sizeBits tokenBits destBits autoBits : Nat) : DagLinkList :=
  fun parent =>
    dagForceWord (unpack index indexWidth parent) (fun entry =>
      dagForceWord (entry &&& fullMask sizeBits) (fun size =>
        dagForceWord (entry >>> sizeBits) (fun offset =>
          dagUnpackLinksGo data (tokenBits + destBits + autoBits) tokenBits destBits
            (fullMask tokenBits) (fullMask destBits) size offset)))
def dagFindLink : List (Nat × Nat × Nat) → Nat → Option DagLink
  | [], _ => none
  | (tk, ds, au) :: rest, token =>
      if Nat.beq tk token then some (ds, au) else dagFindLink rest token
def dagForceLinkList (ls : List (Nat × Nat × Nat)) (cont : List (Nat × Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => (List (Nat × Nat × Nat) → Bool) → Bool) (fun k => k [])
    (fun e _ next k =>
      dagForceWord e.1 (fun tk =>
        dagForceWord e.2.1 (fun ds =>
          dagForceWord e.2.2 (fun au =>
            next (fun rest => k ((tk, ds, au) :: rest)))))) ls) cont
theorem dagForceLinkListEq (ls : List (Nat × Nat × Nat)) (cont : List (Nat × Nat × Nat) → Bool) :
    dagForceLinkList ls cont = cont ls := by
  induction ls generalizing cont with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨tk, ds, au⟩ := e
    change dagForceWord tk (fun tk' => dagForceWord ds (fun ds' => dagForceWord au (fun au' =>
      dagForceLinkList es (fun rest => cont ((tk', ds', au') :: rest))))) = _
    rw [dagForceWordEq, dagForceWordEq, dagForceWordEq, ih]
def dagHighest7 (value : Word) : Nat :=
  (Nat.rec (motive := fun _ => Word → Nat → Nat) (fun _ offset => offset)
    (fun i next w offset =>
      let shift := 1 <<< i
      dagForceWord (w >>> shift) (fun upper =>
        if Nat.beq upper 0 then next w offset else next upper (offset + shift))) 7) value 0
def dagSamplePairOK (mask goal : Word) (code : Nat) : Bool :=
  let p := code &&& 511
  let n := code >>> 9
  goal.testBit p && mask.testBit n && !goal.testBit n && Nat.blt p 256 && Nat.blt n 256
def dagSampleValid (mask goal : Word) (sample : DagSample) : Bool :=
  treeBlock 0 sample.2 (fun k => dagSamplePairOK mask goal (unpack sample.1 18 k))
def dagPackWords256 (ws : List Word) : Word :=
  List.rec 0 (fun w _ tail => (w &&& fullMask 256) ||| (tail <<< 256)) ws
def dagLaneMarks256 (n : Nat) : Word :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 256)) n
def dagOmitted256 (aBit bBit : Word) (left right : Bool) : Word :=
  (if left then 0 else aBit) ||| (if right then 0 else bBit)
theorem dagPackBits256 {ws : List Word} {i row : Nat} (inside : i < ws.length) (width : row < 256) :
    (dagPackWords256 ws).testBit (256 * i + row) = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& fullMask 256) ||| (dagPackWords256 ws <<< 256)).testBit (256 * i + row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases i with
    | zero =>
      rw [fullMask, Nat.testBit_two_pow_sub_one]
      simp [width, Nat.not_le.mpr width]
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 256 ≤ 256 * i.succ + row := by omega
      have offset : 256 * i.succ + row - 256 = 256 * i + row := by omega
      have past : ¬ 256 * i.succ + row < 256 := by omega
      rw [fullMask, Nat.testBit_two_pow_sub_one]
      simp [crossed, offset, past, ih hi]
theorem dagMarkBits256 {length i : Nat} (inside : i < length) :
    (dagLaneMarks256 length).testBit (256 * i) = true := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    change (1 ||| (dagLaneMarks256 length <<< 256)).testBit (256 * i) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < length := by omega
      have crossed : 256 ≤ 256 * i.succ := by omega
      have offset : 256 * i.succ - 256 = 256 * i := by omega
      simp [crossed, offset, ih hi]
def dagPackedPair256 (packed marks erased out : Word) (directed : Bool) (code : Nat) : Bool :=
  dagForceWord (code &&& 511) (fun p =>
    dagForceWord (code >>> 9) (fun n =>
      let gateOK := if directed then !out.testBit p || out.testBit n else out.testBit p == out.testBit n
      gateOK &&
        dagForceWord ((packed >>> p) &&& marks) (fun up =>
          dagForceWord ((packed >>> n) &&& marks) (fun down =>
            let contrast := if directed then up &&& (down ^^^ marks) else up ^^^ down
            Nat.beq (contrast &&& (marks ^^^ erased)) 0))))
theorem dagPackedPair256Sound {mask goal out : Word} {ws : List Word} {directed : Bool}
    {code a b : Nat} {left right : Bool}
    (nd : ws.Nodup) (pairOK : dagSamplePairOK mask goal code = true)
    (checked : dagPackedPair256 (dagPackWords256 ws) (dagLaneMarks256 ws.length)
      (dagOmitted256 (1 <<< (256 * a)) (1 <<< (256 * b)) left right) out directed code = true) :
    dagPairReject mask goal directed
      (out :: keepWord right (ws.getD b 0) (keepWord left (ws.getD a 0) ws)) [code] = true := by
  apply List.any_eq_true.mpr
  refine ⟨code, List.mem_cons_self, ?_⟩
  simp only [dagSamplePairOK, Bool.and_eq_true, Nat.blt_eq] at pairOK
  obtain ⟨⟨⟨⟨hp, hn⟩, neg⟩, wp⟩, wn⟩ := pairOK
  simp only [dagPackedPair256, dagForceWordEq, Bool.and_eq_true] at checked
  obtain ⟨output, closure⟩ := checked
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨
    Bool.and_eq_true_iff.mpr ⟨hp, hn⟩, neg⟩, List.all_eq_true.mpr ?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | later
  · exact output
  have rightMem := dagKeepMem (dagKeepNodup nd left (ws.getD a 0)) later
  have leftMem := dagKeepMem nd rightMem.1
  obtain ⟨i, inside, eq⟩ := List.mem_iff_getElem.mp leftMem.1
  have atIndex : ws.getD i 0 = w := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside] using eq
  have omitted : (dagOmitted256 (1 <<< (256 * a)) (1 <<< (256 * b)) left right).testBit (256 * i) = false := by
    have cleared (j : Nat) (keep : Bool) (h : keep = true ∨ w ≠ ws.getD j 0) :
        (if keep then 0 else 1 <<< (256 * j)).testBit (256 * i) = false := by
      rcases h with yes | diff
      · simp [yes]
      · have ne : i ≠ j := fun same => diff (same ▸ atIndex).symm
        cases keep <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, show 256 * j ≠ 256 * i by omega]
    simp [dagOmitted256, Nat.testBit_or, cleared a left leftMem.2, cleared b right rightMem.2]
  let p := code &&& 511
  let n := code >>> 9
  let marks := dagLaneMarks256 ws.length
  let signal := dagPackWords256 ws
  have mark : marks.testBit (256 * i) = true := dagMarkBits256 inside
  have test {j : Nat} (within : j < 256) :
      ((signal >>> j) &&& marks).testBit (256 * i) = w.testBit j := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mark, Bool.and_true,
      Nat.add_comm j, dagPackBits256 inside within, atIndex]
  have h := congrArg (fun word => Nat.testBit word (256 * i)) (Nat.beq_eq.mp closure)
  simp only [Nat.zero_testBit] at h
  change (((if directed then (signal >>> p &&& marks) &&& ((signal >>> n &&& marks) ^^^ marks)
      else (signal >>> p &&& marks) ^^^ (signal >>> n &&& marks)) &&&
    (marks ^^^ dagOmitted256 (1 <<< (256 * a)) (1 <<< (256 * b)) left right)).testBit (256 * i)) = false at h
  have pt := test (j := p) wp
  have nt := test (j := n) wn
  cases directed <;> cases px : w.testBit p <;> cases nx : w.testBit n <;>
    simp [px, nx, pt, nt, Nat.testBit_and, Nat.testBit_xor, mark, omitted, p, n] at h ⊢
def dagSampleKill256 (sample : DagSample) (full : Word) (counts : DagCounts)
    (xC yC outC packed marks aBit bBit out : Word) (directed ka kb : Bool) : Bool :=
  let dx := if ka then 0 else xC
  let dy := if kb then 0 else yC
  let rest := counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& dx &&& dy)) |||
    (counts.1 ^^^ (counts.1 &&& (dx ||| dy)))
  dagForceWord ((rest ||| outC) ^^^ full) (fun missing =>
    if Nat.beq missing 0 then false
    else dagForceWord (dagHighest7 missing) (fun idx =>
      if Nat.blt idx sample.2 then
        dagForceWord (unpack sample.1 18 idx) (fun code =>
          dagPackedPair256 packed marks (dagOmitted256 aBit bBit ka kb) out directed code)
      else false))
def dagNodeBoundsGo (bounds : Array Bound) (dataPacked cutBits : Nat) : Nat → Nat → List Bound
  | 0, _ => []
  | n + 1, pos =>
      match bounds[unpack dataPacked cutBits pos]? with
      | none => dagNodeBoundsGo bounds dataPacked cutBits n (pos + 1)
      | some b => b :: dagNodeBoundsGo bounds dataPacked cutBits n (pos + 1)
theorem dagNodeBoundsGo_mem {bounds : Array Bound} {dataPacked cutBits : Nat} :
    ∀ cnt off b, b ∈ dagNodeBoundsGo bounds dataPacked cutBits cnt off → b ∈ bounds.toList := by
  intro cnt
  induction cnt with
  | zero => intro _ _ h; cases h
  | succ n ih =>
    intro off b h
    unfold dagNodeBoundsGo at h
    split at h
    · exact ih _ _ h
    next x hx =>
      rcases List.mem_cons.mp h with rfl | h
      · exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hx)
      · exact ih _ _ h
def dagNodeBounds (bounds : Array Bound) (idxPacked dataPacked indexWidth sizeBits cutBits i : Nat) : List Bound :=
  let entry := unpack idxPacked indexWidth i
  dagNodeBoundsGo bounds dataPacked cutBits (entry &&& fullMask sizeBits) (entry >>> sizeBits)
theorem dagNodeBounds_mem {bounds : Array Bound} {idxPacked dataPacked indexWidth sizeBits cutBits i : Nat} :
    ∀ b ∈ dagNodeBounds bounds idxPacked dataPacked indexWidth sizeBits cutBits i, b ∈ bounds.toList :=
  fun b h => dagNodeBoundsGo_mem _ _ b h
def normWord (mask w : Word) : Word :=
  if w < mask ^^^ w then w else mask ^^^ w
theorem xor_cancel_left (mask w : Word) : mask ^^^ (mask ^^^ w) = w := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
theorem normWord_symm (mask w : Word) : normWord mask (mask ^^^ w) = normWord mask w := by
  unfold normWord
  rw [xor_cancel_left]
  by_cases h : w < mask ^^^ w
  · have h' : ¬(mask ^^^ w < w) := Nat.lt_asymm h
    simp [h, h']
  · by_cases h' : mask ^^^ w < w
    · simp [h, h']
    · have eq : w = mask ^^^ w := Nat.le_antisymm (Nat.le_of_not_lt h') (Nat.le_of_not_lt h)
      rw [if_neg h', if_neg h]; exact eq
theorem normWord_eq_or (mask w : Word) : normWord mask w = w ∨ normWord mask w = mask ^^^ w := by
  unfold normWord; split <;> simp
theorem normWord_idem (mask w : Word) : normWord mask (normWord mask w) = normWord mask w := by
  rcases normWord_eq_or mask w with h | h
  · rw [h, h]
  · rw [h, normWord_symm, h]
theorem normWord_zero (mask : Word) : normWord mask 0 = 0 := by
  unfold normWord
  rw [Nat.xor_zero]
  by_cases h : 0 < mask
  · rw [if_pos h]
  · have hm : mask = 0 := Nat.eq_zero_of_not_pos h
    rw [hm]; rfl
theorem normWord_mask (mask : Word) : normWord mask mask = 0 := by
  have h : normWord mask (mask ^^^ 0) = normWord mask 0 := normWord_symm mask 0
  rwa [Nat.xor_zero, normWord_zero] at h
theorem masked_xor {mask w : Word} (hw : Masked mask w) : Masked mask (mask ^^^ w) := by
  apply Nat.eq_of_testBit_eq; intro i
  have bit := congrArg (fun n : Nat => n.testBit i) hw
  simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
  cases hm : mask.testBit i <;> simp_all
theorem masked_norm {mask w : Word} (hw : Masked mask w) : Masked mask (normWord mask w) := by
  rcases normWord_eq_or mask w with h | h
  · rw [h]; exact hw
  · rw [h]; exact masked_xor hw
theorem proper_xor {mask w : Word} (hp : properWord mask w) : properWord mask (mask ^^^ w) := by
  refine ⟨?_, ?_⟩
  · intro h
    have := congrArg (fun x => mask ^^^ x) h
    rw [xor_cancel_left, Nat.xor_zero] at this
    exact hp.2 this
  · intro h
    have := congrArg (fun x => mask ^^^ x) h
    rw [xor_cancel_left, Nat.xor_self] at this
    exact hp.1 this
theorem proper_norm {mask w : Word} (hp : properWord mask w) : properWord mask (normWord mask w) := by
  rcases normWord_eq_or mask w with h | h
  · rw [h]; exact hp
  · rw [h]; exact proper_xor hp
theorem demorgan_and {mask a b : Word} (ma : Masked mask a) (mb : Masked mask b) :
    mask ^^^ (a &&& b) = (mask ^^^ a) ||| (mask ^^^ b) := by
  apply Nat.eq_of_testBit_eq; intro i
  have ba := congrArg (fun n : Nat => n.testBit i) ma
  have bb := congrArg (fun n : Nat => n.testBit i) mb
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] at ba bb ⊢
  cases hm : mask.testBit i <;> cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
theorem demorgan_or {mask a b : Word} (ma : Masked mask a) (mb : Masked mask b) :
    mask ^^^ (a ||| b) = (mask ^^^ a) &&& (mask ^^^ b) := by
  apply Nat.eq_of_testBit_eq; intro i
  have ba := congrArg (fun n : Nat => n.testBit i) ma
  have bb := congrArg (fun n : Nat => n.testBit i) mb
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] at ba bb ⊢
  cases hm : mask.testBit i <;> cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
theorem masked_and_self_xor {mask a : Word} (ma : Masked mask a) : a &&& (mask ^^^ a) = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  have ba := congrArg (fun n : Nat => n.testBit i) ma
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at ba ⊢
  cases hm : mask.testBit i <;> cases ha : a.testBit i <;> simp_all
theorem masked_or_self_xor {mask a : Word} (ma : Masked mask a) : a ||| (mask ^^^ a) = mask := by
  apply Nat.eq_of_testBit_eq; intro i
  have ba := congrArg (fun n : Nat => n.testBit i) ma
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] at ba ⊢
  cases hm : mask.testBit i <;> cases ha : a.testBit i <;> simp_all
theorem masked_or_mask {mask a : Word} (ma : Masked mask a) : a ||| mask = mask := by
  apply Nat.eq_of_testBit_eq; intro i
  have ba := congrArg (fun n : Nat => n.testBit i) ma
  simp only [Nat.testBit_and, Nat.testBit_or] at ba ⊢
  cases hm : mask.testBit i <;> cases ha : a.testBit i <;> simp_all
def AvBin (mask : Word) (bank : List Word) (w : Word) : Prop :=
  w = 0 ∨ w = mask ∨ w ∈ bank ∨ (mask ^^^ w) ∈ bank
theorem avBin_not {mask : Word} {bank : List Word} {w : Word}
    (h : AvBin mask bank w) : AvBin mask bank (mask ^^^ w) := by
  rcases h with rfl | hmask | hm | hm
  · exact Or.inr (Or.inl (Nat.xor_zero mask))
  · rw [hmask]; exact Or.inl (Nat.xor_self mask)
  · exact Or.inr (Or.inr (Or.inr (by rwa [xor_cancel_left])))
  · exact Or.inr (Or.inr (Or.inl hm))
theorem avBin_weaken {mask : Word} {small big : List Word} {w : Word}
    (sub : ∀ x ∈ small, AvBin mask big x) (av : AvBin mask small w) : AvBin mask big w := by
  rcases av with rfl | rfl | h | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h
  · simpa [xor_cancel_left] using avBin_not (sub (mask ^^^ w) h)
theorem avBin_of_av {mask : Word} {bank : List Word} {w : Word}
    (h : AvailableWord mask bank w) : AvBin mask bank w := by
  rcases h with rfl | rfl | hm
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl hm))
theorem masked_avBin {mask : Word} {bank : List Word} {w : Word}
    (all : ∀ x ∈ bank, Masked mask x) (av : AvBin mask bank w) : Masked mask w := by
  rcases av with rfl | rfl | hm | hm
  · simp [Masked]
  · simp [Masked]
  · exact all _ hm
  · simpa [xor_cancel_left] using masked_xor (all _ hm)
def GateBin (mask : Word) (bank : List Word) (out : Word) : Prop :=
  ∃ a b, AvBin mask bank a ∧ AvBin mask bank b ∧ (out = a &&& b ∨ out = a ||| b)
theorem gateBin_weaken {mask : Word} {small big : List Word} {out : Word}
    (sub : ∀ x ∈ small, AvBin mask big x) (g : GateBin mask small out) : GateBin mask big out := by
  rcases g with ⟨a, b, ha, hb, eq⟩
  exact ⟨a, b, avBin_weaken sub ha, avBin_weaken sub hb, eq⟩
theorem masked_gateBin {mask : Word} {bank : List Word} {out : Word}
    (all : ∀ x ∈ bank, Masked mask x) (g : GateBin mask bank out) : Masked mask out := by
  rcases g with ⟨a, b, ha, hb, rfl | rfl⟩
  · have ma := masked_avBin all ha; have mb := masked_avBin all hb
    simp only [Masked] at ma mb ⊢; rw [Nat.land_assoc, mb]
  · have ma := masked_avBin all ha; have mb := masked_avBin all hb
    apply Nat.eq_of_testBit_eq; intro i
    have ba := congrArg (fun n : Nat => n.testBit i) ma
    have bb := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at ba bb ⊢
    cases hm : mask.testBit i <;> simp_all
def WordBuildsBin (mask : Word) (roots : List Word) : List Word → Prop
  | [] => True
  | w :: ws => GateBin mask roots w ∧ WordBuildsBin mask (w :: roots) ws
def BinLower (mask : Word) (roots : List Word) (target : Word) (minimum : Nat) : Prop :=
  ∀ values, WordBuildsBin mask roots values →
    AvBin mask (values ++ roots) target → minimum ≤ values.length
theorem buildsBin_weaken {mask : Word} {small big values : List Word}
    (supply : ∀ w ∈ small, AvBin mask big w) (build : WordBuildsBin mask small values) :
    WordBuildsBin mask big values := by
  induction values generalizing small big with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gateBin_weaken supply build.1, ih ?_ build.2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr (Or.inl List.mem_cons_self))
    · exact avBin_weaken (fun x hx => Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ hx)))) (supply _ hw)
theorem buildsBin_append {mask : Word} {roots first second : List Word}
    (left : WordBuildsBin mask roots first)
    (right : WordBuildsBin mask (first ++ roots) second) :
    WordBuildsBin mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact right
  | cons w ws ih =>
    refine ⟨left.1, ih left.2 ?_⟩
    exact buildsBin_weaken (fun x hx => Or.inr (Or.inr (Or.inl (by
      simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hx)))) right
def binOp4 (mask : Word) (op : Nat) (a b : Word) : Word :=
  if op == 0 then a &&& b
  else if op == 1 then a ||| b
  else if op == 2 then a &&& (mask ^^^ b)
  else (mask ^^^ a) &&& b
def normBinOp4 (mask : Word) (op : Nat) (a b : Word) : Word :=
  normWord mask (binOp4 mask op a b)
def swapOp4 (op : Nat) : Nat :=
  if op == 2 then 3 else if op == 3 then 2 else op
theorem swapOp4_lt {op : Nat} (h : op < 4) : swapOp4 op < 4 := by
  unfold swapOp4
  split
  · decide
  · split
    · decide
    · exact h
theorem binOp4_swap (mask : Word) {op : Nat} (hop : op < 4) (a b : Word) :
    binOp4 mask (swapOp4 op) b a = binOp4 mask op a b := by
  have : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;>
    simp [binOp4, swapOp4, Nat.land_comm, Nat.lor_comm]
theorem normBinOp4_swap (mask : Word) {op : Nat} (hop : op < 4) (a b : Word) :
    normBinOp4 mask (swapOp4 op) b a = normBinOp4 mask op a b := by
  unfold normBinOp4; rw [binOp4_swap mask hop]
theorem gateBin_normBinOp4 {mask : Word} {bank : List Word} {op : Nat} {a b : Word}
    (hop : op < 4) (ma : Masked mask a) (mb : Masked mask b)
    (ha : AvBin mask bank a) (hb : AvBin mask bank b) :
    GateBin mask bank (normBinOp4 mask op a b) := by
  have hna := avBin_not ha
  have hnb := avBin_not hb
  have mna := masked_xor ma
  have mnb := masked_xor mb
  have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
  unfold normBinOp4
  rcases normWord_eq_or mask (binOp4 mask op a b) with heq | heq
  · rw [heq]
    rcases hcase with rfl | rfl | rfl | rfl
    · exact ⟨a, b, ha, hb, Or.inl rfl⟩
    · exact ⟨a, b, ha, hb, Or.inr rfl⟩
    · exact ⟨a, mask ^^^ b, ha, hnb, Or.inl rfl⟩
    · exact ⟨mask ^^^ a, b, hna, hb, Or.inl rfl⟩
  · rw [heq]
    rcases hcase with rfl | rfl | rfl | rfl
    · exact ⟨mask ^^^ a, mask ^^^ b, hna, hnb, Or.inr (demorgan_and ma mb)⟩
    · exact ⟨mask ^^^ a, mask ^^^ b, hna, hnb, Or.inl (demorgan_or ma mb)⟩
    · refine ⟨mask ^^^ a, b, hna, hb, Or.inr ?_⟩
      change mask ^^^ (a &&& (mask ^^^ b)) = (mask ^^^ a) ||| b
      rw [demorgan_and ma mnb, xor_cancel_left]
    · refine ⟨a, mask ^^^ b, ha, hnb, Or.inr ?_⟩
      change mask ^^^ ((mask ^^^ a) &&& b) = a ||| (mask ^^^ b)
      rw [demorgan_and mna mb, xor_cancel_left]
def LiveBin (mask target : Word) : Nat → Finset Word → Prop
  | 0, S => S = {normWord mask target} ∧ properWord mask target
  | k + 1, S =>
    ∃ (U : Finset Word) (a b : Word) (op : Nat),
      op < 4 ∧ S = insert a (insert b U) ∧
      properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      normWord mask a = a ∧ normWord mask b = b ∧
      normBinOp4 mask op a b ∉ insert a (insert b U) ∧
      LiveBin mask target k (insert (normBinOp4 mask op a b) U)
theorem LiveBin.stop {mask target : Word} (hp : properWord mask target) :
    LiveBin mask target 0 {normWord mask target} := ⟨rfl, hp⟩
theorem LiveBin.step {mask target : Word} {k : Nat} {U : Finset Word} {a b : Word} {op : Nat}
    (hop : op < 4) (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (na : normWord mask a = a) (nb : normWord mask b = b)
    (hfresh : normBinOp4 mask op a b ∉ insert a (insert b U))
    (tail : LiveBin mask target k (insert (normBinOp4 mask op a b) U)) :
    LiveBin mask target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, op, hop, rfl, ha, hb, hab, na, nb, hfresh, tail⟩
theorem LiveBin.ind {mask target : Word}
    {motive : ∀ (k : Nat) (S : Finset Word), LiveBin mask target k S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 {normWord mask target} (LiveBin.stop hp))
    (step : ∀ {k : Nat} {U : Finset Word} {a b : Word} {op : Nat}
      (hop : op < 4) (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
      (na : normWord mask a = a) (nb : normWord mask b = b)
      (hfresh : normBinOp4 mask op a b ∉ insert a (insert b U))
      (tail : LiveBin mask target k (insert (normBinOp4 mask op a b) U)),
      motive k (insert (normBinOp4 mask op a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (LiveBin.step hop ha hb hab na nb hfresh tail))
    {k : Nat} {S : Finset Word} (h : LiveBin mask target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, op, hop, rfl, ha, hb, hab, na, nb, hf, tail⟩ := h
    exact step hop ha hb hab na nb hf tail (ih tail)
theorem liveBinProps {mask target : Word} {k : Nat} {S : Finset Word}
    (h : LiveBin mask target k S) : ∀ a ∈ S, properWord mask a ∧ normWord mask a = a := by
  induction h using LiveBin.ind with
  | stop hp =>
    intro a ha
    rw [Finset.mem_singleton.mp ha]
    exact ⟨proper_norm hp, normWord_idem mask target⟩
  | step hop ha hb hab na nb hf tail ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨⟨ha, na⟩, ⟨hb, nb⟩, fun w hw => ih w (Finset.mem_insert_of_mem hw)⟩
theorem liveBinSize {mask target : Word} {k : Nat} {S : Finset Word}
    (h : LiveBin mask target k S) : S.card ≤ k + 1 := by
  induction h using LiveBin.ind with
  | stop => simp
  | @step k U a b op hop ha hb hab na nb hf tail ih =>
    have hu : normBinOp4 mask op a b ∉ U := fun hm =>
      hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    omega
def binWitness (mask : Word) (nws : List Word) (w : Word) : Prop :=
  ∃ op a b, op < 4 ∧ a ∈ nws ∧ b ∈ nws ∧ properWord mask a ∧ properWord mask b ∧
    normWord mask a = a ∧ normWord mask b = b ∧ a ≠ b ∧ w = normBinOp4 mask op a b
theorem classifyGateBin {mask : Word} {bank : List Word} {out : Word}
    (all : ∀ w ∈ bank, Masked mask w) (g : GateBin mask bank out) :
    wordRep mask (bank.map (normWord mask)) (normWord mask out) ∨
    binWitness mask (bank.map (normWord mask)) (normWord mask out) := by
  let nbank := bank.map (normWord mask)
  have c0 : wordRep mask nbank 0 := Or.inr fun h => h.1 rfl
  have cnorm (x : Word) (hx : AvBin mask bank x) :
      x = 0 ∨ x = mask ∨ (normWord mask x ∈ nbank ∧ properWord mask (normWord mask x)) := by
    by_cases hz : x = 0
    · exact Or.inl hz
    by_cases hm : x = mask
    · exact Or.inr (Or.inl hm)
    have hp : properWord mask x := ⟨hz, hm⟩
    refine Or.inr (Or.inr ⟨?_, proper_norm hp⟩)
    rcases (hx.resolve_left hz).resolve_left hm with hmem | hmem
    · exact List.mem_map_of_mem hmem
    · rw [← normWord_symm]; exact List.mem_map_of_mem hmem
  rcases g with ⟨a, b, ha, hb, eq⟩
  have ma := masked_avBin all ha
  have mb := masked_avBin all hb
  have trivial_word (w : Word) (hw : AvBin mask bank w) : wordRep mask nbank (normWord mask w) := by
    rcases cnorm w hw with rfl | rfl | ⟨hm, _⟩
    · rw [normWord_zero]; exact c0
    · rw [normWord_mask]; exact c0
    · exact Or.inl hm
  rcases cnorm a ha with rfl | rfl | ⟨hma, pa⟩
  · rcases eq with rfl | rfl
    · simp only [Nat.zero_and, normWord_zero]; exact Or.inl c0
    · simp only [Nat.zero_or]; exact Or.inl (trivial_word b hb)
  · rcases eq with rfl | rfl
    · rw [Nat.land_comm, mb]; exact Or.inl (trivial_word b hb)
    · rw [Nat.lor_comm, masked_or_mask mb, normWord_mask]; exact Or.inl c0
  rcases cnorm b hb with rfl | rfl | ⟨hmb, pb⟩
  · rcases eq with rfl | rfl
    · simp only [Nat.and_zero, normWord_zero]; exact Or.inl c0
    · simp only [Nat.or_zero]; exact Or.inl (trivial_word a ha)
  · rcases eq with rfl | rfl
    · rw [ma]; exact Or.inl (trivial_word a ha)
    · rw [masked_or_mask ma, normWord_mask]; exact Or.inl c0
  let na := normWord mask a
  let nb := normWord mask b
  have mna : Masked mask na := masked_norm ma
  have mnb : Masked mask nb := masked_norm mb
  by_cases same : na = nb
  · have hrel : b = a ∨ b = mask ^^^ a := by
      rcases normWord_eq_or mask a with ea | ea <;> rcases normWord_eq_or mask b with eb | eb
      · left; exact eb.symm.trans (same.symm.trans ea)
      · right
        have h1 : a = mask ^^^ b := ea.symm.trans (same.trans eb)
        have := congrArg (fun z => mask ^^^ z) h1
        rw [xor_cancel_left] at this; exact this.symm
      · right; exact eb.symm.trans (same.symm.trans ea)
      · left
        have h1 : mask ^^^ a = mask ^^^ b := ea.symm.trans (same.trans eb)
        have := congrArg (fun z => mask ^^^ z) h1
        rw [xor_cancel_left, xor_cancel_left] at this; exact this.symm
    rcases hrel with rfl | rfl <;> rcases eq with rfl | rfl
    · rw [Nat.and_self]; exact Or.inl (Or.inl hma)
    · rw [Nat.or_self]; exact Or.inl (Or.inl hma)
    · rw [masked_and_self_xor ma, normWord_zero]; exact Or.inl c0
    · rw [masked_or_self_xor ma, normWord_mask]; exact Or.inl c0
  have ea : a = na ∨ a = mask ^^^ na := by
    rcases normWord_eq_or mask a with h | h
    · exact Or.inl h.symm
    · right; have := congrArg (fun z => mask ^^^ z) h; rw [xor_cancel_left] at this; exact this.symm
  have eb : b = nb ∨ b = mask ^^^ nb := by
    rcases normWord_eq_or mask b with h | h
    · exact Or.inl h.symm
    · right; have := congrArg (fun z => mask ^^^ z) h; rw [xor_cancel_left] at this; exact this.symm
  have mkWit (op : Nat) (hop : op < 4) (heq : normWord mask out = normBinOp4 mask op na nb) :
      binWitness mask nbank (normWord mask out) :=
    ⟨op, na, nb, hop, hma, hmb, pa, pb, normWord_idem mask a, normWord_idem mask b, same, heq⟩
  right
  rcases eq with hout | hout <;> rcases ea with hea | hea <;> rcases eb with heb | heb
  · exact mkWit 0 (by decide) (by rw [hout, hea, heb]; rfl)
  · exact mkWit 2 (by decide) (by rw [hout, hea, heb]; rfl)
  · exact mkWit 3 (by decide) (by rw [hout, hea, heb]; rfl)
  · exact mkWit 1 (by decide) (by rw [hout, hea, heb, ← demorgan_or mna mnb, normWord_symm]; rfl)
  · exact mkWit 1 (by decide) (by rw [hout, hea, heb]; rfl)
  · exact mkWit 3 (by decide) (by
      have h1 : mask ^^^ ((mask ^^^ na) &&& nb) = na ||| (mask ^^^ nb) := by
        rw [demorgan_and (masked_xor mna) mnb, xor_cancel_left]
      rw [hout, hea, heb, ← h1, normWord_symm]; rfl)
  · exact mkWit 2 (by decide) (by
      have h1 : mask ^^^ (na &&& (mask ^^^ nb)) = (mask ^^^ na) ||| nb := by
        rw [demorgan_and mna (masked_xor mnb), xor_cancel_left]
      rw [hout, hea, heb, ← h1, normWord_symm]; rfl)
  · exact mkWit 0 (by decide) (by rw [hout, hea, heb, ← demorgan_and mna mnb, normWord_symm]; rfl)
theorem pullBin {mask target : Word} {nws : List Word} {z : Word} {k : Nat} {S : Finset Word}
    (h : LiveBin mask target k S)
    (hz : wordRep mask nws z ∨ binWitness mask nws z) (sub : ∀ a ∈ S, a ∈ nws ++ [z]) :
    ∃ k' S', k' ≤ k + 1 ∧ LiveBin mask target k' S' ∧ ∀ a ∈ S', a ∈ nws := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ nws
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      rcases (by simpa using sub a ha : a ∈ nws ∨ a = z) with hu | rfl
      · exact hu
      · exact hw
    · have hp := (liveBinProps h z hm).1
      rcases hz with hr | ⟨op, a, b, hop, ha, hb, pa, pb, na, nb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (normBinOp4 mask op a b)
        have ht : LiveBin mask target k (insert (normBinOp4 mask op a b) U) := by
          simpa [U, Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ nws := by
          intro v hv
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hmem
        have hf : normBinOp4 mask op a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨k + 1, insert a (insert b U), Nat.le_refl _,
          LiveBin.step hop pa pb hab na nb hf ht, by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
theorem extractBinLive {mask target : Word} {roots values : List Word}
    (all : ∀ w ∈ roots, Masked mask w) (builds : WordBuildsBin mask roots values)
    (hit : AvBin mask (values ++ roots) target) (p : properWord mask target) :
    ∃ k S, k ≤ values.length ∧ LiveBin mask target k S ∧ ∀ w ∈ S, w ∈ roots.map (normWord mask) := by
  have hm : normWord mask target ∈ (values ++ roots).map (normWord mask) := by
    rcases (hit.resolve_left p.1).resolve_left p.2 with hmem | hmem
    · exact List.mem_map_of_mem hmem
    · rw [← normWord_symm]; exact List.mem_map_of_mem hmem
  induction values generalizing roots with
  | nil =>
    exact ⟨0, {normWord mask target}, Nat.zero_le _, LiveBin.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have next : ∀ v ∈ w :: roots, Masked mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact masked_gateBin all builds.1
      · exact all _ hv
    have ht : AvBin mask (ws ++ w :: roots) target := by
      rcases hit with rfl | rfl | hmem | hmem
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hmem)))
      · exact Or.inr (Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hmem)))
    have hm' : normWord mask target ∈ (ws ++ w :: roots).map (normWord mask) := by
      rcases (ht.resolve_left p.1).resolve_left p.2 with hmem | hmem
      · exact List.mem_map_of_mem hmem
      · rw [← normWord_symm]; exact List.mem_map_of_mem hmem
    obtain ⟨k, S, hk, live, sub⟩ := ih next builds.2 ht hm'
    have available : ∀ v ∈ S, v ∈ roots.map (normWord mask) ++ [normWord mask w] := by
      intro v h
      simpa [List.map_cons, or_comm] using sub v h
    obtain ⟨k', S', hk', hl, hsub⟩ := pullBin live (classifyGateBin all builds.1) available
    exact ⟨k', S', by simp only [List.length_cons]; omega, hl, hsub⟩
theorem agreesNorm {i j mask w : Word} (m : AgreesAt i j mask) (hw : AgreesAt i j w) :
    AgreesAt i j (normWord mask w) := by
  rcases normWord_eq_or mask w with h | h
  · rw [h]; exact hw
  · rw [h]; simp only [AgreesAt, Nat.testBit_xor] at m hw ⊢; rw [m, hw]
theorem liveBinAgrees {mask target : Word} {i j k : Nat} {S : Finset Word}
    (h : LiveBin mask target k S) (m : AgreesAt i j mask)
    (all : ∀ w ∈ S, AgreesAt i j w) : AgreesAt i j target := by
  induction h using LiveBin.ind with
  | stop =>
    have hn := all _ (Finset.mem_singleton_self _)
    rcases normWord_eq_or mask target with h | h
    · rwa [h] at hn
    · rw [h] at hn
      change mask.testBit i = mask.testBit j at m
      change (mask ^^^ target).testBit i = (mask ^^^ target).testBit j at hn
      rw [Nat.testBit_xor, Nat.testBit_xor, m] at hn
      change target.testBit i = target.testBit j
      cases hmj : mask.testBit j <;> cases hti : target.testBit i <;> cases htj : target.testBit j <;> simp_all
  | @step k U a b op hop pa pb hab na nb hf tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · unfold normBinOp4
      apply agreesNorm m
      have aa : a.testBit i = a.testBit j := all a (Finset.mem_insert_self _ _)
      have bb : b.testBit i = b.testBit j := all b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have mm : mask.testBit i = mask.testBit j := m
      have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
      rcases hcase with rfl | rfl | rfl | rfl <;>
        simp [binOp4, AgreesAt, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, aa, bb, mm]
    · exact all _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
theorem dagPartitionLiveBin {mask goal : Word} {ws : List Word} {k : Nat}
    (goalMask : Masked mask goal) (live : LiveBin mask goal k ws.toFinset) :
    dagPartition false ws goal (mask ^^^ goal) = true := by
  by_contra fail
  have openPair : dagPartition false ws goal (mask ^^^ goal) = false := by
    cases h : dagPartition false ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p, n, hp, hn, agree⟩ := dagPartitionSound openPair
  have pm := positiveInMask goalMask hp
  have nm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have implied := fun ht : goal.testBit n = true => positiveInMask goalMask ht
    cases hm : mask.testBit n <;> cases ht : goal.testBit n <;> simp_all
  have same := liveBinAgrees live (pm.trans nm.1.symm) (fun w hw => by
    simpa [AgreesAt] using agree w (List.mem_toFinset.mp hw))
  simp [AgreesAt, hp, nm.2] at same
theorem dagPairsOpenBin {mask goal : Word} {ws : List Word} {pairs : List Nat} {k : Nat}
    (masked : Masked mask goal) (live : LiveBin mask goal k ws.toFinset) :
    dagPairReject mask goal false ws pairs = false := by
  apply Bool.eq_false_iff.mpr
  intro close
  obtain ⟨code, _, check⟩ := List.any_eq_true.mp close
  simp only [Bool.and_eq_true, Bool.not_eq_true, List.all_eq_true] at check
  obtain ⟨⟨⟨hp, mn⟩, hn⟩, bank⟩ := check
  have neg : goal.testBit (code >>> 9) = false := by simpa using hn
  have h := liveBinAgrees live ((positiveInMask masked hp).trans mn.symm) (fun w hw => by
    have pair := bank _ (List.mem_toFinset.mp hw)
    simpa [AgreesAt] using pair)
  simp [AgreesAt, hp, neg] at h
theorem essentialRequiredBin {mask target : Word} {stock : List Word} {entry : Witness}
    {S : Finset Word} {k : Nat}
    (ok : essentialB mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock.map (normWord mask)) (live : LiveBin mask target k S) :
    normWord mask (witnessWord entry) ∈ S := by
  obtain ⟨w, p, n⟩ := entry
  simp only [essentialB, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨mp, mn⟩, tp⟩, tn⟩, unequal⟩, rest⟩ := ok
  by_contra no
  have all : ∀ x ∈ S, AgreesAt p n x := by
    intro x hx
    obtain ⟨orig, omem, rfl⟩ := List.mem_map.mp (sub x hx)
    have horig : orig ≠ w := fun e => no (by simpa [witnessWord, e] using hx)
    have h := List.all_eq_true.mp rest orig omem
    have hag : AgreesAt p n orig := by simpa [horig, AgreesAt] using h
    exact agreesNorm (mp.trans mn.symm) hag
  have agree := liveBinAgrees live (mp.trans mn.symm) all
  have falseBit : target.testBit n = false := by simpa using tn
  simp [AgreesAt, tp, falseBit] at agree
theorem essentialWordsInBin {mask target : Word} {stock : List Word} {witnesses : List Witness}
    {S : Finset Word} {k : Nat}
    (ok : witnesses.all (essentialB mask target stock) = true)
    (sub : ∀ w ∈ S, w ∈ stock.map (normWord mask)) (live : LiveBin mask target k S) :
    (witnesses.map (fun e => normWord mask (witnessWord e))).toFinset ⊆ S := by
  intro w hw
  obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  exact essentialRequiredBin (List.all_eq_true.mp ok entry mem) sub live
theorem essentialLowerBin {mask target : Word} {stock : List Word} {witnesses : List Witness} {minimum : Nat}
    (proper : properWord mask target)
    (masked : ∀ w ∈ stock, Masked mask w)
    (ok : witnesses.all (essentialB mask target stock) = true)
    (bound : minimum ≤ (witnesses.map (fun e => normWord mask (witnessWord e))).toFinset.card - 1) :
    BinLower mask stock target minimum := by
  intro values build hit
  obtain ⟨k, S, hk, live, sub⟩ := extractBinLive masked build hit proper
  have card := Finset.card_le_card (essentialWordsInBin ok sub live)
  have size := liveBinSize live
  omega
def buildableBin (m g : Word) : Nat → Finset Word → Prop
  | 0, s => g ∈ s ∨ (m ^^^ g) ∈ s
  | n + 1, s => buildableBin m g n s ∨
      ∃ a b, (a ∈ s ∨ m ^^^ a ∈ s) ∧ (b ∈ s ∨ m ^^^ b ∈ s) ∧
        ∃ d : Bool, buildableBin m g n (insert (binWord d a b) s)
theorem supplyPoolBin {m g : Word} {n : Nat} {s q : Finset Word}
    (sub : ∀ w ∈ s, w ∈ q ∨ m ^^^ w ∈ q) (h : buildableBin m g n s) : buildableBin m g n q := by
  induction n generalizing s q with
  | zero =>
    rcases h with h1 | h1
    · exact sub g h1
    · rcases sub (m ^^^ g) h1 with h2 | h2
      · exact Or.inr h2
      · rw [xor_cancel_left] at h2; exact Or.inl h2
  | succ n ih =>
    have subPair {x : Word} (hx : x ∈ s ∨ m ^^^ x ∈ s) : x ∈ q ∨ m ^^^ x ∈ q := by
      rcases hx with h1 | h1
      · exact sub x h1
      · rcases sub (m ^^^ x) h1 with h2 | h2
        · exact Or.inr h2
        · rw [xor_cancel_left] at h2; exact Or.inl h2
    rcases h with h | ⟨a, b, ha, hb, d, h⟩
    · exact Or.inl (ih sub h)
    · refine Or.inr ⟨a, b, subPair ha, subPair hb, d, ih ?_ h⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Or.inl (Finset.mem_insert_self _ _)
      · rcases sub w hw with hq | hq
        · exact Or.inl (Finset.mem_insert_of_mem hq)
        · exact Or.inr (Finset.mem_insert_of_mem hq)
theorem buildableBinWords {mask goal n : Nat} {pool : Finset Word} {bank : List Word}
    (h : buildableBin mask goal n pool) (supply : ∀ w ∈ pool, AvBin mask bank w) :
    ∃ values, values.length ≤ n ∧ WordBuildsBin mask bank values ∧
      AvBin mask (values ++ bank) goal := by
  induction n generalizing pool bank with
  | zero =>
    refine ⟨[], Nat.le_refl _, trivial, ?_⟩
    rcases h with h1 | h1
    · exact supply goal h1
    · simpa [xor_cancel_left] using avBin_not (supply _ h1)
  | succ n ih =>
    have supPair {w : Word} (hw : w ∈ pool ∨ mask ^^^ w ∈ pool) : AvBin mask bank w := by
      rcases hw with h1 | h1
      · exact supply w h1
      · simpa [xor_cancel_left] using avBin_not (supply _ h1)
    rcases h with h | ⟨a, b, ha, hb, d, h⟩
    · obtain ⟨values, cap, build, hit⟩ := ih h supply
      exact ⟨values, by omega, build, hit⟩
    · let w := binWord d a b
      have g : GateBin mask bank w :=
        ⟨a, b, supPair ha, supPair hb, by cases d <;> simp [w, binWord]⟩
      have growing : ∀ v ∈ insert w pool, AvBin mask (w :: bank) v := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Or.inr (Or.inr (Or.inl List.mem_cons_self))
        · exact avBin_weaken (fun _ hh => Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ hh)))) (supply _ hv)
      obtain ⟨values, budget, build, hit⟩ := ih h growing
      refine ⟨w :: values, by simp only [List.length_cons]; omega, ⟨g, build⟩, ?_⟩
      exact avBin_weaken (fun x hx => Or.inr (Or.inr (Or.inl (by
        simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)))) hit
theorem cofBinOp4 {mask m : Word} (sub : mask &&& m = m) {op : Nat} (hop : op < 4) (a b : Word) :
    binOp4 mask op a b &&& m = binOp4 m op (a &&& m) (b &&& m) := by
  have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl
  · exact cofBinary m a b false
  · exact cofBinary m a b true
  · change (a &&& (mask ^^^ b)) &&& m = (a &&& m) &&& (m ^^^ (b &&& m))
    rw [← cofNot sub b]; exact cofBinary m a (mask ^^^ b) false
  · change ((mask ^^^ a) &&& b) &&& m = (m ^^^ (a &&& m)) &&& (b &&& m)
    rw [← cofNot sub a]; exact cofBinary m (mask ^^^ a) b false
theorem flNorm {mask m : Word} (sub : mask &&& m = m) (a : Word) :
    maskedFlat m (normWord mask a) ↔ maskedFlat m a := by
  rcases normWord_eq_or mask a with h | h
  · rw [h]
  · rw [h]; exact flNot sub a
theorem flBothOp4 {mask m : Word} (sub : mask &&& m = m) {op : Nat} (hop : op < 4) {a b : Word}
    (ha : maskedFlat m a) (hb : maskedFlat m b) : maskedFlat m (normBinOp4 mask op a b) := by
  rw [normBinOp4, flNorm sub]
  unfold maskedFlat at *
  rw [cofBinOp4 sub hop]
  have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;>
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp [binOp4, ha, hb]
theorem simpleBinOp4 {mask m : Word} (sub : mask &&& m = m) {op : Nat} (hop : op < 4) {a b : Word}
    (h : maskedFlat m a ∨ maskedFlat m b) :
    binOp4 mask op a b &&& m = 0 ∨ binOp4 mask op a b &&& m = m ∨
    binOp4 mask op a b &&& m = a &&& m ∨ binOp4 mask op a b &&& m = m ^^^ (a &&& m) ∨
    binOp4 mask op a b &&& m = b &&& m ∨ binOp4 mask op a b &&& m = m ^^^ (b &&& m) := by
  rw [cofBinOp4 sub hop]
  have top1 (x : Word) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]; simp
  have top2 (x : Word) : m ||| (x &&& m) = m := by rw [Nat.lor_comm]; exact masked_or_mask (restrictWord m x)
  have top3 (x : Word) : (m ^^^ (x &&& m)) &&& m = m ^^^ (x &&& m) :=
    masked_xor (restrictWord m x)
  have right1 (x : Word) : (x &&& m) &&& m = x &&& m := restrictWord m x
  have right2 (x : Word) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  have right3 (x : Word) : m &&& (m ^^^ (x &&& m)) = m ^^^ (x &&& m) := by
    rw [Nat.land_comm]; exact top3 x
  have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;> rcases h with (ha | ha) | (hb | hb) <;>
    simp [binOp4, *, top1, top2, top3, right1, right2, right3]
theorem maskedBuildBin {mask goal : Word} {k : Nat} {s : Finset Word}
    (run : LiveBin mask goal k s) (m : Word) (submask : mask &&& m = m)
    (properGoal : ¬ maskedFlat m goal) :
    ∃ n, n + (flatSet m s).card ≤ k ∧ buildableBin m (goal &&& m) n (projectedStock m s) := by
  induction run using LiveBin.ind with
  | stop =>
    refine ⟨0, ?_, ?_⟩
    · have pgn : ¬ maskedFlat m (normWord mask goal) := by rwa [flNorm submask]
      simp only [flatSet, Finset.filter_singleton, pgn, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · rcases normWord_eq_or mask goal with h | h
      · left; simp [projectedStock, visibleWords, h]
      · right; rw [← cofNot submask goal, ← h]; simp [projectedStock, visibleWords]
  | @step k u a b op hop pa pb ab na nb fresh tail ih =>
    let v := normBinOp4 mask op a b
    obtain ⟨n, cap, built⟩ := ih
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n + (flatSet m (insert v u)).card ≤ k at cap
    rw [flIns nn] at cap
    have ca := flLe m a (insert b u)
    have cb := flLe m b u
    have hv_rel : v &&& m = binOp4 mask op a b &&& m ∨
        v &&& m = m ^^^ (binOp4 mask op a b &&& m) := by
      rcases normWord_eq_or mask (binOp4 mask op a b) with h | h
      · left; simp [v, normBinOp4, h]
      · right; simp [v, normBinOp4, h, cofNot submask]
    by_cases simple : maskedFlat m a ∨ maskedFlat m b
    · have budget : n + (flatSet m (insert a (insert b u))).card ≤ k + 1 := by
        by_cases fa : maskedFlat m a <;> by_cases fb : maskedFlat m b <;>
          simp only [fa, fb, ite_true, ite_false] at ca cb simple
        all_goals first | have vf : maskedFlat m v := flBothOp4 submask hop fa fb; simp only [vf, ite_true] at cap; omega | omega | tauto
      refine ⟨n, budget, supplyPoolBin ?_ built⟩
      intro w hw
      simp only [projectedStock, prIns, Finset.mem_insert] at hw ⊢
      rcases hw with rfl | rfl | rfl | h
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · have sc := simpleBinOp4 submask hop simple
        rcases hv_rel with e | e <;> rw [e]
        · rcases sc with c | c | c | c | c | c <;> rw [c]
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (by rw [xor_cancel_left]; exact Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inr (by rw [xor_cancel_left]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · rcases sc with c | c | c | c | c | c <;> rw [c]
          · exact Or.inl (Or.inr (Or.inl (Nat.xor_zero m)))
          · exact Or.inl (Or.inl (Nat.xor_self m))
          · exact Or.inr (by rw [xor_cancel_left]; exact Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inl (by rw [xor_cancel_left]; exact Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (by rw [xor_cancel_left]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inl (by rw [xor_cancel_left]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · have fa : ¬maskedFlat m a := fun h => simple (Or.inl h)
      have fb : ¬maskedFlat m b := fun h => simple (Or.inr h)
      simp only [fa, fb, ite_false] at ca cb
      have ha_in : a &&& m ∈ projectedStock m (insert a (insert b u)) := by simp [projectedStock, prIns]
      have hb_in : b &&& m ∈ projectedStock m (insert a (insert b u)) := by simp [projectedStock, prIns]
      have hna_in : m ^^^ (m ^^^ (a &&& m)) ∈ projectedStock m (insert a (insert b u)) := by
        rwa [xor_cancel_left]
      have hnb_in : m ^^^ (m ^^^ (b &&& m)) ∈ projectedStock m (insert a (insert b u)) := by
        rwa [xor_cancel_left]
      have mkStep {a' b' : Word} {d : Bool}
          (ha' : a' ∈ projectedStock m (insert a (insert b u)) ∨ m ^^^ a' ∈ projectedStock m (insert a (insert b u)))
          (hb' : b' ∈ projectedStock m (insert a (insert b u)) ∨ m ^^^ b' ∈ projectedStock m (insert a (insert b u)))
          (heq : binOp4 mask op a b &&& m = binWord d a' b') :
          ∃ n', n' + (flatSet m (insert a (insert b u))).card ≤ k + 1 ∧
            buildableBin m (goal &&& m) n' (projectedStock m (insert a (insert b u))) := by
        refine ⟨n + 1, by omega, Or.inr ⟨a', b', ha', hb', d, supplyPoolBin ?_ built⟩⟩
        intro w hw
        simp only [projectedStock, prIns, Finset.mem_insert] at hw ⊢
        rcases hw with rfl | rfl | rfl | h
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
        · rcases hv_rel with e | e
          · exact Or.inl (Or.inl (e.trans heq))
          · exact Or.inr (by rw [e, xor_cancel_left]; exact Or.inl heq)
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
      rcases hcase with rfl | rfl | rfl | rfl
      · exact mkStep (d := false) (Or.inl ha_in) (Or.inl hb_in) (cofBinOp4 (op := 0) submask (by decide) a b)
      · exact mkStep (d := true) (Or.inl ha_in) (Or.inl hb_in) (cofBinOp4 (op := 1) submask (by decide) a b)
      · exact mkStep (d := false) (Or.inl ha_in) (Or.inr hnb_in) (cofBinOp4 (op := 2) submask (by decide) a b)
      · exact mkStep (d := false) (Or.inr hna_in) (Or.inl hb_in) (cofBinOp4 (op := 3) submask (by decide) a b)
theorem essentialLiftBin {mask target : Word} {stock cutStock : List Word} {witnesses : List Witness}
    {minimum cut prior : Nat}
    (proper : properWord mask target)
    (masked : ∀ w ∈ stock, Masked mask w)
    (ok : witnesses.all (essentialB mask target stock) = true)
    (submask : mask &&& cut = cut)
    (cutProper : properWord cut (target &&& cut))
    (supplies : ∀ w ∈ stock, AvBin cut cutStock (w &&& cut))
    (known : BinLower cut cutStock (target &&& cut) prior)
    (bound : minimum ≤ prior + (flatSet cut (witnesses.map (fun e => normWord mask (witnessWord e))).toFinset).card) :
    BinLower mask stock target minimum := by
  intro values build hit
  obtain ⟨k, S, hk, live, sub⟩ := extractBinLive masked build hit proper
  have subW := essentialWordsInBin ok sub live
  have subFlat : flatSet cut (witnesses.map (fun e => normWord mask (witnessWord e))).toFinset ⊆ flatSet cut S :=
    Finset.filter_subset_filter _ subW
  have card := Finset.card_le_card subFlat
  have pf : ¬maskedFlat cut target := by simpa [maskedFlat, properWord] using cutProper
  obtain ⟨n, budget, built⟩ := maskedBuildBin live cut submask pf
  have starts : ∀ w ∈ projectedStock cut S, AvBin cut cutStock w := by
    intro w hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image] at hw
    rcases hw with rfl | rfl | ⟨x, hx, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · obtain ⟨orig, omem, rfl⟩ := List.mem_map.mp (sub x hx)
      rcases normWord_eq_or mask orig with e | e
      · rw [e]; exact supplies _ omem
      · rw [e, cofNot submask]; exact avBin_not (supplies _ omem)
  obtain ⟨ys, len, built', out⟩ := buildableBinWords built starts
  have lower := known ys built' out
  omega
def normWordFast (mask w : Word) : Word :=
  dagForceWord (mask ^^^ w) (fun c => if Nat.blt w c then w else c)
theorem normWordFast_eq (mask w : Word) : normWordFast mask w = normWord mask w := by
  simp [normWordFast, normWord, dagForceWordEq, Nat.blt_eq]
def normBinOp4Fast (mask op x y : Word) : Word :=
  normWordFast mask (binOp4 mask op x y)
theorem normBinOp4Fast_eq (mask op x y : Word) : normBinOp4Fast mask op x y = normBinOp4 mask op x y :=
  normWordFast_eq mask (binOp4 mask op x y)
def availableNormB (bank : List Word) (v : Word) : Bool :=
  v == 0 || bank.contains v
theorem availableNormB_spec {mask : Word} {orig bank : List Word} {w : Word}
    (mw : Masked mask w) (hbank : ∀ x ∈ bank, AvBin mask orig x)
    (h : availableNormB bank (normWord mask w) = true) : AvBin mask orig w := by
  simp only [availableNormB, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  rcases h with hz | hm
  · rcases normWord_eq_or mask w with e | e
    · exact Or.inl (e.symm.trans hz)
    · have : mask ^^^ w = 0 := e.symm.trans hz
      have h1 : w = mask := by
        have h2 := congrArg (fun z => mask ^^^ z) this
        rw [xor_cancel_left, Nat.xor_zero] at h2
        exact h2
      exact Or.inr (Or.inl h1)
  · have hav := hbank _ hm
    rcases normWord_eq_or mask w with e | e
    · rwa [e] at hav
    · rw [e] at hav
      have := avBin_not hav
      rwa [xor_cancel_left] at this
def stockWordBinF (mask : Word) (nstock needed : List Word) (word : Word) : List Word :=
  dagForceWord (normWordFast mask (word &&& mask)) (fun v =>
    if availableNormB nstock v || needed.contains v then needed else v :: needed)
def recipeStartBinF (mask : Word) (nstock words : List Word) : List Word :=
  (List.rec (motive := fun _ => List Word → List Word) id
    (fun word _ next seen => next (stockWordBinF mask nstock seen word)) words) []
def recipeClosureBinF (mask : Word) (nstock : List Word) (history : List (Word × Word × Word))
    (start : List Word) : List Word :=
  List.rec (motive := fun _ => List Word → List Word) id
    (fun (out, a, b) _ next seen =>
      next (dagForceWord (normWordFast mask (out &&& mask)) (fun vo =>
        if seen.contains vo then
          stockWordBinF mask nstock (stockWordBinF mask nstock seen a) b else seen)))
    history start
def recipeGateBinNorm (mask : Word) (nbank : List Word) (v ma mb : Word) : Bool :=
  availableNormB nbank (normWordFast mask ma) && availableNormB nbank (normWordFast mask mb) &&
    (v == normWordFast mask (ma &&& mb) || v == normWordFast mask (ma ||| mb) ||
     v == normWordFast mask (ma &&& (mask ^^^ mb)) || v == normWordFast mask ((mask ^^^ ma) &&& mb))
theorem recipeGateBinNorm_spec {mask : Word} {orig nbank : List Word} {v ma mb : Word}
    (hma : Masked mask ma) (hmb : Masked mask mb)
    (hbank : ∀ x ∈ nbank, AvBin mask orig x)
    (h : recipeGateBinNorm mask nbank v ma mb = true) : GateBin mask orig v := by
  simp only [recipeGateBinNorm, normWordFast_eq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨ha, hb⟩, eq⟩ := h
  have havA := availableNormB_spec hma hbank ha
  have havB := availableNormB_spec hmb hbank hb
  rcases eq with ((rfl | rfl) | rfl) | rfl
  · exact gateBin_normBinOp4 (op := 0) (by decide) hma hmb havA havB
  · exact gateBin_normBinOp4 (op := 1) (by decide) hma hmb havA havB
  · exact gateBin_normBinOp4 (op := 2) (by decide) hma hmb havA havB
  · exact gateBin_normBinOp4 (op := 3) (by decide) hma hmb havA havB
def replayRecipesBinF (mask : Word) (needed : List Word) : List (Word × Word × Word) → List Word → List Word
  | [], _ => []
  | (w, a, b) :: rs, nbank =>
      dagForceWord (normWordFast mask (w &&& mask)) (fun v =>
        if needed.contains v && !availableNormB nbank v then
          dagForceWord (a &&& mask) (fun ma =>
            dagForceWord (b &&& mask) (fun mb =>
              if recipeGateBinNorm mask nbank v ma mb then
                v :: replayRecipesBinF mask needed rs (v :: nbank)
              else replayRecipesBinF mask needed rs nbank))
        else replayRecipesBinF mask needed rs nbank)
theorem replayRecipesBinFBuilds (mask : Word) (needed : List Word) (recipes : List (Word × Word × Word))
    (orig nbank : List Word) (hbank : ∀ x ∈ nbank, AvBin mask orig x) :
    WordBuildsBin mask orig (replayRecipesBinF mask needed recipes nbank) ∧
      ∀ x ∈ replayRecipesBinF mask needed recipes nbank, x ∈ replayRecipesBinF mask needed recipes nbank := by
  refine ⟨?_, fun _ h => h⟩
  induction recipes generalizing orig nbank with
  | nil => trivial
  | cons recipe recipes ih =>
    obtain ⟨w, a, b⟩ := recipe
    change WordBuildsBin mask orig (dagForceWord (normWordFast mask (w &&& mask)) (fun v =>
      if needed.contains v && !availableNormB nbank v then
        dagForceWord (a &&& mask) (fun ma =>
          dagForceWord (b &&& mask) (fun mb =>
            if recipeGateBinNorm mask nbank v ma mb then
              v :: replayRecipesBinF mask needed recipes (v :: nbank)
            else replayRecipesBinF mask needed recipes nbank))
      else replayRecipesBinF mask needed recipes nbank))
    simp only [dagForceWordEq, normWordFast_eq]
    split
    · split
      · rename_i h1 h2
        refine ⟨recipeGateBinNorm_spec (restrictWord mask a) (restrictWord mask b) hbank h2, ?_⟩
        apply ih (normWord mask (w &&& mask) :: orig) (normWord mask (w &&& mask) :: nbank)
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr (Or.inr (Or.inl List.mem_cons_self))
        · exact avBin_weaken (fun y hy => Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ hy)))) (hbank x hx)
      · exact ih orig nbank hbank
    · exact ih orig nbank hbank
def dagBoundClosesBinNoHdr (state : RowState) (bound : Bound) : Bool :=
  let (mask, nstock, lower, _) := bound
  let (fuel, ws, history) := state
  dagForceWord (fuel - flatCountF mask ws) (fun remaining =>
    if Nat.blt remaining lower then
      dagForceWords (recipeStartBinF mask nstock ws) (fun start =>
        if Nat.blt (start.length + remaining) lower then
          dagForceWords (recipeClosureBinF mask nstock history start) (fun needed =>
            if Nat.blt (needed.length + remaining) lower then
              dagForceWords (replayRecipesBinF mask needed history.reverse nstock) (fun replay =>
                Nat.blt (replay.length + remaining) lower &&
                  ws.all (fun w => dagForceWord (normWordFast mask (w &&& mask)) (fun v =>
                    availableNormB (replay ++ nstock) v)))
            else false)
        else false)
    else false)
def dagKnownClosesBinNoHdr (bounds : List Bound) (state : RowState) : Bool :=
  List.rec false (fun bound _ later => dagBoundClosesBinNoHdr state bound || later) bounds
def dagFilterForceBoundsBin (target : Word) (bounds : List Bound) (cont : List Bound → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Bound → Bool) → Bool) (fun k => k [])
    (fun b _ next k =>
      dagForceWord b.1 (fun m' =>
        dagForceWord b.2.2.2 (fun g' =>
          if (target &&& m') == g' && g' != 0 && g' != m' then
            dagForceWords (b.2.1.map (fun w => normWordFast m' w)) (fun nst' =>
              next (fun rest => k ((m', nst', b.2.2.1, g') :: rest)))
          else next k))) bounds) cont
theorem dagFilterForceBoundsBinEq (target : Word) (bounds : List Bound) (cont : List Bound → Bool) :
    dagFilterForceBoundsBin target bounds cont =
      cont ((bounds.filter (dagBoundHeaderOK target)).map (fun b => (b.1, b.2.1.map (normWord b.1), b.2.2.1, b.2.2.2))) := by
  induction bounds generalizing cont with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨m, st, lo, g⟩ := b
    change dagForceWord m (fun m' => dagForceWord g (fun g' =>
      if (target &&& m') == g' && g' != 0 && g' != m' then
        dagForceWords (st.map (fun w => normWordFast m' w)) (fun nst' =>
          dagFilterForceBoundsBin target bs (fun rest => cont ((m', nst', lo, g') :: rest)))
      else dagFilterForceBoundsBin target bs cont)) = _
    simp only [dagForceWordEq, dagForceWordsEq, List.filter_cons, dagBoundHeaderOK]
    have hm : st.map (fun w => normWordFast m w) = st.map (normWord m) := by
      congr 1; funext w; exact normWordFast_eq m w
    by_cases hc : ((target &&& m) == g && g != 0 && g != m) = true
    · simp only [hc, ite_true, hm, List.map_cons]; exact ih _
    · simp only [Bool.not_eq_true] at hc; simp only [hc, Bool.false_eq_true, ite_false]; exact ih _
def dagBoundClosesBinFast (target : Word) (state : RowState) (bound : Bound) : Bool :=
  let (mask, nstock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    dagForceWord (fuel - flatCountF mask ws) (fun remaining =>
      if Nat.blt remaining lower then
        dagForceWords (recipeStartBinF mask nstock ws) (fun start =>
          if Nat.blt (start.length + remaining) lower then
            dagForceWords (recipeClosureBinF mask nstock history start) (fun needed =>
              if Nat.blt (needed.length + remaining) lower then
                dagForceWords (replayRecipesBinF mask needed history.reverse nstock) (fun replay =>
                  Nat.blt (replay.length + remaining) lower &&
                    ws.all (fun w => dagForceWord (normWordFast mask (w &&& mask)) (fun v =>
                      availableNormB (replay ++ nstock) v)))
              else false)
          else false)
      else false)
def availableBinB (mask : Word) (bank : List Word) (w : Word) : Bool :=
  w == 0 || w == mask || bank.contains w || bank.contains (mask ^^^ w)
theorem availableBinB_spec {mask : Word} {bank : List Word} {v : Word} :
    availableBinB mask bank v = true ↔ AvBin mask bank v := by
  simp [availableBinB, AvBin, or_assoc]
def stockWordBin (mask : Word) (stock needed : List Word) (word : Word) : List Word :=
  let v := normWord mask (word &&& mask)
  if availableBinB mask stock v || needed.contains v then needed else v :: needed
def recipeStartBin (mask : Word) (stock words : List Word) : List Word :=
  (List.rec (motive := fun _ => List Word → List Word) id
    (fun word _ next seen => next (stockWordBin mask stock seen word)) words) []
def recipeClosureBin (mask : Word) (stock : List Word) (history : List (Word × Word × Word))
    (start : List Word) : List Word :=
  List.rec (motive := fun _ => List Word → List Word) id
    (fun (out, a, b) _ next seen =>
      next (if seen.contains (normWord mask (out &&& mask)) then
        stockWordBin mask stock (stockWordBin mask stock seen a) b else seen))
    history start
def recipeGateBin (mask : Word) (bank : List Word) (w a b : Word) : Bool :=
  availableBinB mask bank a && availableBinB mask bank b &&
    (w == normWord mask (a &&& b) || w == normWord mask (a ||| b) ||
     w == normWord mask (a &&& (mask ^^^ b)) || w == normWord mask ((mask ^^^ a) &&& b))
theorem recipeGateBin_spec {mask : Word} {bank : List Word} {v a b : Word}
    (ma : Masked mask a) (mb : Masked mask b)
    (h : recipeGateBin mask bank v a b = true) : GateBin mask bank v := by
  simp only [recipeGateBin, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, availableBinB_spec] at h
  obtain ⟨⟨ha, hb⟩, eq⟩ := h
  rcases eq with ((rfl | rfl) | rfl) | rfl
  · exact gateBin_normBinOp4 (op := 0) (by decide) ma mb ha hb
  · exact gateBin_normBinOp4 (op := 1) (by decide) ma mb ha hb
  · exact gateBin_normBinOp4 (op := 2) (by decide) ma mb ha hb
  · exact gateBin_normBinOp4 (op := 3) (by decide) ma mb ha hb
def replayRecipesBin (mask : Word) (needed : List Word) (recipes : List (Word × Word × Word))
    (bank : List Word) : List Word :=
  List.rec (motive := fun _ => List Word → List Word) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := normWord mask (w &&& mask)
      if needed.contains v && !availableBinB mask bank v &&
          recipeGateBin mask bank v (a &&& mask) (b &&& mask) then
        v :: next (v :: bank)
      else next bank) recipes bank
theorem replayRecipesBinBuilds (mask : Word) (needed : List Word) (recipes : List (Word × Word × Word))
    (bank : List Word) : WordBuildsBin mask bank (replayRecipesBin mask needed recipes bank) := by
  induction recipes generalizing bank with
  | nil => trivial
  | cons recipe recipes ih =>
    obtain ⟨w, a, b⟩ := recipe
    change WordBuildsBin mask bank
      (if needed.contains (normWord mask (w &&& mask)) && !availableBinB mask bank (normWord mask (w &&& mask)) &&
          recipeGateBin mask bank (normWord mask (w &&& mask)) (a &&& mask) (b &&& mask) then
        normWord mask (w &&& mask) :: replayRecipesBin mask needed recipes (normWord mask (w &&& mask) :: bank)
      else replayRecipesBin mask needed recipes bank)
    split
    · rename_i yes
      exact ⟨recipeGateBin_spec (restrictWord mask a) (restrictWord mask b) (Bool.and_eq_true_iff.mp yes).2, ih _⟩
    · exact ih _
def dagBoundClosesBin (target : Word) (state : RowState) (bound : Bound) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    dagForceWord (fuel - flatCount mask ws) (fun remaining =>
      if Nat.blt remaining lower then
        dagForceWords (recipeStartBin mask stock ws) (fun start =>
          if Nat.blt (start.length + remaining) lower then
            dagForceWords (recipeClosureBin mask stock history start) (fun needed =>
              if Nat.blt (needed.length + remaining) lower then
                dagForceWords (replayRecipesBin mask needed history.reverse stock) (fun replay =>
                  decide (replay.length + remaining < lower) &&
                    ws.all (fun w => availableBinB mask (replay ++ stock) (w &&& mask)))
              else false)
          else false)
      else false)
def dagKnownClosesBin (target : Word) (bounds : List Bound) (state : RowState) : Bool :=
  List.rec false (fun bound _ later => dagBoundClosesBin target state bound || later) bounds
def KnownBin (bounds : List Bound) : Prop :=
  ∀ bound ∈ bounds, BinLower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1
theorem extendKnownBin {bound : Bound} {bounds : List Bound}
    (old : KnownBin bounds)
    (new : BinLower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1) :
    KnownBin (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h
def BinViable (mask target : Word) (state : RowState) : Prop :=
  state.2.1.Nodup ∧ ∃ k, k ≤ state.1 ∧ LiveBin mask target k state.2.1.toFinset
theorem boundClosesBinSound {mask target : Word} {state : RowState} {bound : Bound}
    (known : BinLower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (submask : mask &&& bound.1 = bound.1)
    (viable : BinViable mask target state) :
    dagBoundClosesBin target state bound = false := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨cut, stock, minimum, goal⟩ := bound
  obtain ⟨nd, k, steps, live⟩ := viable
  change k ≤ fuel at steps
  change LiveBin mask target k ws.toFinset at live
  apply Bool.eq_false_iff.mpr
  intro hc
  let needed := recipeClosureBin cut stock history (recipeStartBin cut stock ws)
  let replay := replayRecipesBin cut needed history.reverse stock
  simp only [dagBoundClosesBin, dagForceWordEq, dagForceWordsEq, Nat.blt_eq,
    Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
  obtain ⟨⟨⟨goalEq, nonzero⟩, nonflat⟩, scan⟩ := hc
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  rcases Bool.and_eq_true_iff.mp scan with ⟨length, sources⟩
  simp only [decide_eq_true_eq] at length
  have hlen : replay.length + (fuel - flatCount cut ws) < minimum := length
  have pn : ¬maskedFlat cut target := by simpa [maskedFlat, goalEq] using And.intro nonzero nonflat
  obtain ⟨n, hn, build⟩ := maskedBuildBin live cut submask pn
  rw [← flatCountCard cut nd] at hn
  change n + flatCount cut ws ≤ k at hn
  have supply : ∀ w ∈ projectedStock cut ws.toFinset, AvBin cut (replay ++ stock) w := by
    intro w hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset] at hw
    rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact availableBinB_spec.mp (List.all_eq_true.mp sources v hv)
  obtain ⟨ys, hy, built, avail⟩ := buildableBinWords build supply
  have both := buildsBin_append (replayRecipesBinBuilds cut needed history.reverse stock) built
  have hit : AvBin cut ((replay ++ ys) ++ stock) goal := by
    rw [← goalEq]
    exact avBin_weaken (fun v hv => Or.inr (Or.inr (Or.inl (by
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hv)))) avail
  have enough := known (replay ++ ys) both hit
  simp only [List.length_append] at enough
  omega
theorem knownClosesBinSound {mask target : Word} {bounds : List Bound} {state : RowState}
    (known : KnownBin bounds) (submask : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (viable : BinViable mask target state) :
    dagKnownClosesBin target bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (dagBoundClosesBin target state bound || dagKnownClosesBin target bounds state) = false
    rw [boundClosesBinSound (known _ List.mem_cons_self) (submask _ List.mem_cons_self) viable]
    exact ih (fun b hb => known b (List.mem_cons_of_mem _ hb))
      (fun b hb => submask b (List.mem_cons_of_mem _ hb))
theorem boundClosesBinFastSound {mask target : Word} {state : RowState} {bound : Bound}
    (known : BinLower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (submask : mask &&& bound.1 = bound.1)
    (viable : BinViable mask target state) :
    dagBoundClosesBinFast target state (bound.1, bound.2.1.map (normWord bound.1), bound.2.2.1, bound.2.2.2) = false := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨cut, stock, minimum, goal⟩ := bound
  obtain ⟨nd, k, steps, live⟩ := viable
  change k ≤ fuel at steps
  change LiveBin mask target k ws.toFinset at live
  apply Bool.eq_false_iff.mpr
  intro hc
  let nstock := stock.map (normWord cut)
  let needed := recipeClosureBinF cut nstock history (recipeStartBinF cut nstock ws)
  let replay := replayRecipesBinF cut needed history.reverse nstock
  simp only [dagBoundClosesBinFast, dagForceWordEq, dagForceWordsEq, flatCountF_eq, normWordFast_eq,
    Nat.blt_eq, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
  obtain ⟨⟨⟨goalEq, nonzero⟩, nonflat⟩, scan⟩ := hc
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  rcases Bool.and_eq_true_iff.mp scan with ⟨length, sources⟩
  have hlen : replay.length + (fuel - flatCount cut ws) < minimum := Nat.blt_eq.mp length
  have pn : ¬maskedFlat cut target := by simpa [maskedFlat, goalEq] using And.intro nonzero nonflat
  obtain ⟨n, hn, build⟩ := maskedBuildBin live cut submask pn
  rw [← flatCountCard cut nd] at hn
  change n + flatCount cut ws ≤ k at hn
  have hnst : ∀ x ∈ nstock, AvBin cut stock x := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    rcases normWord_eq_or cut s with e | e
    · rw [e]; exact Or.inr (Or.inr (Or.inl hs))
    · rw [e]; exact Or.inr (Or.inr (Or.inr (by rwa [xor_cancel_left])))
  have hrep := (replayRecipesBinFBuilds cut needed history.reverse stock nstock hnst).1
  have hbank : ∀ x ∈ replay ++ nstock, AvBin cut (replay ++ stock) x := by
    intro x hx
    rcases List.mem_append.mp hx with hr | hs
    · exact Or.inr (Or.inr (Or.inl (List.mem_append_left stock hr)))
    · exact avBin_weaken (fun y hy => Or.inr (Or.inr (Or.inl (List.mem_append_right replay hy)))) (hnst x hs)
  have supply : ∀ w ∈ projectedStock cut ws.toFinset, AvBin cut (replay ++ stock) w := by
    intro w hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset] at hw
    rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact availableNormB_spec (restrictWord cut v) hbank (List.all_eq_true.mp sources v hv)
  obtain ⟨ys, hy, built, avail⟩ := buildableBinWords build supply
  have both := buildsBin_append hrep built
  have hit : AvBin cut ((replay ++ ys) ++ stock) goal := by
    rw [← goalEq]
    exact avBin_weaken (fun v hv => Or.inr (Or.inr (Or.inl (by
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hv)))) avail
  have enough := known (replay ++ ys) both hit
  simp only [List.length_append] at enough
  omega
theorem knownClosesBinNoHdrSound {mask target : Word} {bounds : List Bound} {state : RowState}
    (known : KnownBin bounds) (submask : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hdr : ∀ b ∈ bounds, dagBoundHeaderOK target b = true)
    (viable : BinViable mask target state) :
    dagKnownClosesBinNoHdr (bounds.map (fun b => (b.1, b.2.1.map (normWord b.1), b.2.2.1, b.2.2.2))) state = false := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (dagBoundClosesBinNoHdr state (bound.1, bound.2.1.map (normWord bound.1), bound.2.2.1, bound.2.2.2) ||
      dagKnownClosesBinNoHdr (bounds.map (fun b => (b.1, b.2.1.map (normWord b.1), b.2.2.1, b.2.2.2))) state) = false
    have h1 := boundClosesBinFastSound (known _ List.mem_cons_self) (submask _ List.mem_cons_self) viable
    have hh := hdr bound List.mem_cons_self
    have heq : dagBoundClosesBinNoHdr state (bound.1, bound.2.1.map (normWord bound.1), bound.2.2.1, bound.2.2.2) =
        dagBoundClosesBinFast target state (bound.1, bound.2.1.map (normWord bound.1), bound.2.2.1, bound.2.2.2) := by
      obtain ⟨f, ws, hist⟩ := state
      obtain ⟨m, st, lo, g⟩ := bound
      simp only [dagBoundHeaderOK] at hh
      simp only [dagBoundClosesBinNoHdr, dagBoundClosesBinFast, hh, Bool.true_and]
    rw [heq, h1]
    exact ih (fun b hb => known b (List.mem_cons_of_mem _ hb))
      (fun b hb => submask b (List.mem_cons_of_mem _ hb))
      (fun b hb => hdr b (List.mem_cons_of_mem _ hb))
theorem buildsBinMap {m n : Word} (f : Word → Word)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Word}
    (supply : ∀ v ∈ roots, AvBin n bank (f v))
    {values : List Word} (h : WordBuildsBin m roots values) :
    WordBuildsBin n bank (values.map f) := by
  have av {bank roots : List Word} {v : Word}
      (src : ∀ v ∈ roots, AvBin n bank (f v))
      (h : AvBin m roots v) : AvBin n bank (f v) := by
    rcases h with rfl | rfl | hv | hv
    · exact Or.inl zero
    · exact Or.inr (Or.inl ones)
    · exact src _ hv
    · have h1 := src _ hv; rw [invert] at h1; simpa [xor_cancel_left] using avBin_not h1
  induction values generalizing roots bank with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨?_, ih ?_ h.2⟩
    · rcases h.1 with ⟨a, b, ha, hb, eq | eq⟩
      · exact ⟨f a, f b, av supply ha, av supply hb, Or.inl (eq ▸ meet a b)⟩
      · exact ⟨f a, f b, av supply ha, av supply hb, Or.inr (eq ▸ join a b)⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inr (Or.inl List.mem_cons_self))
      · exact avBin_weaken (fun x hx => Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ hx)))) (supply _ hw)
theorem lowerBinMap {m n : Word} (f : Word → Word)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Word} {goal : Word} {minimum : Nat}
    (supply : ∀ v ∈ roots, AvBin n bank (f v))
    (bound : BinLower n bank (f goal) minimum) :
    BinLower m roots goal minimum := by
  intro values build hit
  suffices AvBin n (values.map f ++ bank) (f goal) by
    simpa using bound (values.map f) (buildsBinMap f zero ones invert meet join supply build) this
  rcases hit with rfl | rfl | mem | mem
  · exact Or.inl zero
  · exact Or.inr (Or.inl ones)
  · rcases List.mem_append.mp mem with hv | hr
    · exact Or.inr (Or.inr (Or.inl (List.mem_append_left _ (List.mem_map_of_mem hv))))
    · exact avBin_weaken (fun w hw => Or.inr (Or.inr (Or.inl (List.mem_append_right _ hw)))) (supply _ hr)
  · rcases List.mem_append.mp mem with hv | hr
    · have h1 : f (m ^^^ goal) ∈ values.map f ++ bank := List.mem_append_left _ (List.mem_map_of_mem hv)
      rw [invert] at h1
      exact Or.inr (Or.inr (Or.inr h1))
    · have h1 := supply _ hr
      rw [invert] at h1
      exact avBin_weaken (fun w hw => Or.inr (Or.inr (Or.inl (List.mem_append_right _ hw))))
        (by simpa [xor_cancel_left] using avBin_not h1)
theorem suppliesBinOfCheck {oldMask : Word} {old new : List Word} {rename : Word → Word}
    (h : new.all (fun w => availableBinB oldMask old (rename w)) = true) :
    ∀ w ∈ new, AvBin oldMask old (rename w) := by
  intro w hw
  exact availableBinB_spec.mp (List.all_eq_true.mp h w hw)
def dagShiftCheckBin (width mask goal oldMask oldGoal : Word) (stock old : List Word) (move : WordMove) : Bool :=
  Nat.beq (mask &&& fullMask width) mask && dagShiftUnique mask move width 0 &&
    Nat.beq (dagShift mask move mask) oldMask && Nat.beq (dagShift mask move goal) oldGoal &&
    stock.all (fun w => availableBinB oldMask old (dagShift mask move w))
theorem dagShiftLowerBin {width mask goal oldMask oldGoal : Word} {stock old : List Word} {min : Nat}
    (move : WordMove) (origin : BinLower oldMask old oldGoal min)
    (ok : dagShiftCheckBin width mask goal oldMask oldGoal stock old move = true) :
    BinLower mask stock goal min := by
  simp only [dagShiftCheckBin, Bool.and_eq_true, Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨bounded, unique⟩, masks⟩, goals⟩, supply⟩ := ok
  obtain ⟨andG, orG, xorG⟩ := dagShiftGates bounded unique
  have zero : dagShift mask move 0 = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr; rw [dagShiftLinear]; simp
  apply lowerBinMap (dagShift mask move) zero masks (fun w => by rw [xorG, masks]) andG orG (suppliesBinOfCheck supply)
  rwa [goals]
def gateTokenBin (a b op keep : Nat) : Nat := ((a * 64 + b) * 4 + op) * 4 + keep
theorem gateTokenBinFields {a b op keep : Nat} (hb : b < 64) (ho : op < 4) (hk : keep < 4) :
    gateTokenBin a b op keep % 4 = keep ∧
    gateTokenBin a b op keep / 4 % 4 = op ∧
    gateTokenBin a b op keep / (4 * 4 * 64) = a ∧
    gateTokenBin a b op keep / (4 * 4) % 64 = b := by
  unfold gateTokenBin; omega
def normStock (mask : Word) (stock : List Word) : List Word :=
  List.rec [] (fun w _ rest => insertWord (normWord mask w) rest) stock
theorem normStockSet (mask : Word) (stock : List Word) :
    (normStock mask stock).toFinset = (stock.map (normWord mask)).toFinset := by
  induction stock with
  | nil => simp [normStock]
  | cons w ws ih =>
    change (insertWord (normWord mask w) (normStock mask ws)).toFinset = _
    rw [insertWordSet, ih]; simp
def childStateBin (mask token : Nat) (state : RowState) : Option RowState :=
  let (fuel, ws, history) := state
  let keep := token % 4
  let op := (token / 4) % 4
  let a := token / (4 * 4 * 64)
  let b := (token / (4 * 4)) % 64
  if fuel == 0 || b ≥ ws.length || a ≥ b then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let w := normBinOp4 mask op x y
    if w == 0 || w == mask || ws.contains w then none
    else
      let rest := if keep.testBit 0 then ws else ws.erase x
      let rest := if keep.testBit 1 then rest else rest.erase y
      some (fuel - 1, insertWord w rest, (w, x, y) :: history)
def dagDirectChildBin (mask : Word) (state : RowState) (a b op keep x y out : Nat) : Option RowState :=
  let (fuel, ws, history) := state
  if fuel == 0 || b ≥ ws.length || a ≥ b then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    let rest := keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
    some (fuel - 1, insertWord out rest, (out, x, y) :: history)
theorem dagDirectChildBinEq {mask a b op keep : Nat} {state : RowState}
    (hb : b < 64) (hop : op < 4) (hk : keep < 4) :
    let x := state.2.1.getD a 0
    let y := state.2.1.getD b 0
    dagDirectChildBin mask state a b op keep x y (normBinOp4 mask op x y) =
      childStateBin mask (gateTokenBin a b op keep) state := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨keepEq, opEq, aEq, bEq⟩ := gateTokenBinFields (a := a) hb hop hk
  simp only [childStateBin, dagDirectChildBin, keepWord, keepEq, opEq, aEq, bEq]
def dagTraceBin (mask : Word) (nstock : List Word) (fuel : Nat) (forest : Forest)
    (i : Nat) : Option RowState :=
  (Nat.rec (motive := fun _ => Nat → Option RowState) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      if parent == 0 then
        if token < 2 ^ nstock.length then some (rootState nstock fuel token) else none
      else (previous (parent - 1)).bind (childStateBin mask token)) (fuel + 1)) i
def dagMoveWordsBin (mask : Word) (m : WordMove) (ws : List Word) : List Word :=
  List.rec [] (fun w _ next => insertWord (normWord mask (mixMove m w)) next) ws
theorem dagMoveSetBin {mask : Word} {m : WordMove} {ws : List Word} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, mixMove m w = relabel select w) :
    (dagMoveWordsBin mask m ws).toFinset = ws.toFinset.image (fun w => normWord mask (relabel select w)) := by
  induction ws with
  | nil => simp [dagMoveWordsBin]
  | cons w ws ih =>
    change (insertWord (normWord mask (mixMove m w)) (dagMoveWordsBin mask m ws)).toFinset = _
    rw [insertWordSet, ih (fun u hu => agree _ (List.mem_cons_of_mem _ hu)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]
def dagRefBin (mask : Word) (count : Nat) (states : Nat → Option RowState)
    (moves : Array WordMove) (links : DagLinks) (parent token : Nat) (state : RowState) : Bool :=
  match links parent token with
  | none => false
  | some (destination, auto) =>
    Nat.blt destination count &&
      match states destination with
      | none => false
      | some saved =>
        saved.1 == state.1 &&
          if auto == 0 then saved.2.1 == state.2.1
          else match moves[auto - 1]? with
               | none => false
               | some m => saved.2.1 == dagMoveWordsBin mask m state.2.1
theorem liveBinMaskedImage {mask goal : Word} {select : Fin rows → Fin rows}
    (auto : DagAuto mask goal select) (maskBounds : Masked (fullMask rows) mask)
    {k : Nat} {S : Finset Word} (live : LiveBin mask goal k S)
    (masked : ∀ w ∈ S, Masked mask w) :
    LiveBin mask goal k (S.image (fun w => normWord mask (relabel select w))) := by
  let g := relabel select
  let f := fun w => normWord mask (g w)
  have hmask : g mask = mask := auto.2.1
  have hxor (w : Word) : g (mask ^^^ w) = mask ^^^ g w := by dsimp only [g]; rw [relabelXor, auto.2.1]
  have fnrm (w : Word) : f (normWord mask w) = f w := by
    rcases normWord_eq_or mask w with h | h
    · rw [h]
    · simp only [f, h, hxor, normWord_symm]
  have injG {a b : Word} (ma : Masked mask a) (mb : Masked mask b) : g a = g b → a = b :=
    relabelInj select auto.1 (maskedBelow maskBounds ma) (maskedBelow maskBounds mb)
  have injF {a b : Word} (ma : Masked mask a) (mb : Masked mask b)
      (na : normWord mask a = a) (nb : normWord mask b = b) (eq : f a = f b) : a = b := by
    have hrel : g a = g b ∨ g a = mask ^^^ g b := by
      rcases normWord_eq_or mask (g a) with ea | ea <;> rcases normWord_eq_or mask (g b) with eb | eb
      · left; exact ea.symm.trans (eq.trans eb)
      · right; exact ea.symm.trans (eq.trans eb)
      · right
        have h1 : mask ^^^ g a = g b := ea.symm.trans (eq.trans eb)
        have := congrArg (fun z => mask ^^^ z) h1; rw [xor_cancel_left] at this; exact this
      · left
        have h1 : mask ^^^ g a = mask ^^^ g b := ea.symm.trans (eq.trans eb)
        have := congrArg (fun z => mask ^^^ z) h1; rw [xor_cancel_left, xor_cancel_left] at this; exact this
    rcases hrel with h1 | h1
    · exact injG ma mb h1
    · rw [← hxor] at h1
      have h2 := injG ma (masked_xor mb) h1
      rw [← na, h2, normWord_symm, nb]
  have properF {a : Word} (ma : Masked mask a) (ha : properWord mask a) : properWord mask (f a) := by
    apply proper_norm
    exact ⟨fun eq => ha.1 (injG ma (by simp [Masked]) (eq.trans (relabelZero select).symm)),
      fun eq => ha.2 (injG ma (by simp [Masked]) (eq.trans hmask.symm))⟩
  have freshImage {T : Finset Word} {v : Word} (hv : v ∉ T) (mv : Masked mask v) (nv : normWord mask v = v)
      (ms : ∀ w ∈ T, Masked mask w) (ns : ∀ w ∈ T, normWord mask w = w) : f v ∉ T.image f := by
    intro hw
    obtain ⟨w, hs, eq⟩ := Finset.mem_image.mp hw
    exact hv (injF (ms w hs) mv (ns w hs) nv eq ▸ hs)
  have opImage {a b : Word} (ma : Masked mask a) (mb : Masked mask b) {op : Nat} (hop : op < 4) :
      ∃ op', op' < 4 ∧ f (normBinOp4 mask op a b) = normBinOp4 mask op' (f a) (f b) := by
    have mfa : Masked mask (f a) := masked_norm (maskedTransfer hmask ma)
    have mfb : Masked mask (f b) := masked_norm (maskedTransfer hmask mb)
    have ga_rel : g a = f a ∨ g a = mask ^^^ f a := by
      rcases normWord_eq_or mask (g a) with h | h
      · exact Or.inl h.symm
      · right; have := congrArg (fun z => mask ^^^ z) h; rw [xor_cancel_left] at this; exact this.symm
    have gb_rel : g b = f b ∨ g b = mask ^^^ f b := by
      rcases normWord_eq_or mask (g b) with h | h
      · exact Or.inl h.symm
      · right; have := congrArg (fun z => mask ^^^ z) h; rw [xor_cancel_left] at this; exact this.symm
    have hstep : f (normBinOp4 mask op a b) = normWord mask (binOp4 mask op (g a) (g b)) := by
      rw [normBinOp4, fnrm]
      have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
      rcases hcase with rfl | rfl | rfl | rfl
      · simp [f, binOp4, g, relabelAnd]
      · simp [f, binOp4, g, relabelOr]
      · simp [f, binOp4, g, relabelAnd, hxor]
      · simp [f, binOp4, g, relabelAnd, hxor]
    rw [hstep]
    have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
    rcases hcase with rfl | rfl | rfl | rfl <;> rcases ga_rel with hga | hga <;> rcases gb_rel with hgb | hgb
    · exact ⟨0, by decide, by rw [hga, hgb]; rfl⟩
    · exact ⟨2, by decide, by rw [hga, hgb]; rfl⟩
    · exact ⟨3, by decide, by rw [hga, hgb]; rfl⟩
    · exact ⟨1, by decide, by rw [hga, hgb]; change normWord mask ((mask ^^^ f a) &&& (mask ^^^ f b)) = _; rw [← demorgan_or mfa mfb, normWord_symm]; rfl⟩
    · exact ⟨1, by decide, by rw [hga, hgb]; rfl⟩
    · exact ⟨3, by decide, by
        rw [hga, hgb]; change normWord mask (f a ||| (mask ^^^ f b)) = _
        have h1 : mask ^^^ ((mask ^^^ f a) &&& f b) = f a ||| (mask ^^^ f b) := by
          rw [demorgan_and (masked_xor mfa) mfb, xor_cancel_left]
        rw [← h1, normWord_symm]; rfl⟩
    · exact ⟨2, by decide, by
        rw [hga, hgb]; change normWord mask ((mask ^^^ f a) ||| f b) = _
        have h1 : mask ^^^ (f a &&& (mask ^^^ f b)) = (mask ^^^ f a) ||| f b := by
          rw [demorgan_and mfa (masked_xor mfb), xor_cancel_left]
        rw [← h1, normWord_symm]; rfl⟩
    · exact ⟨0, by decide, by rw [hga, hgb]; change normWord mask ((mask ^^^ f a) ||| (mask ^^^ f b)) = _; rw [← demorgan_and mfa mfb, normWord_symm]; rfl⟩
    · exact ⟨2, by decide, by rw [hga, hgb]; rfl⟩
    · exact ⟨0, by decide, by rw [hga, hgb]; change normWord mask (f a &&& (mask ^^^ (mask ^^^ f b))) = _; rw [xor_cancel_left]; rfl⟩
    · exact ⟨1, by decide, by rw [hga, hgb]; change normWord mask ((mask ^^^ f a) &&& (mask ^^^ f b)) = _; rw [← demorgan_or mfa mfb, normWord_symm]; rfl⟩
    · exact ⟨3, by decide, by rw [hga, hgb]; change normWord mask ((mask ^^^ f a) &&& (mask ^^^ (mask ^^^ f b))) = _; rw [xor_cancel_left]; rfl⟩
    · exact ⟨3, by decide, by rw [hga, hgb]; rfl⟩
    · exact ⟨1, by decide, by rw [hga, hgb]; change normWord mask ((mask ^^^ f a) &&& (mask ^^^ f b)) = _; rw [← demorgan_or mfa mfb, normWord_symm]; rfl⟩
    · exact ⟨0, by decide, by rw [hga, hgb]; change normWord mask ((mask ^^^ (mask ^^^ f a)) &&& f b) = _; rw [xor_cancel_left]; rfl⟩
    · exact ⟨2, by decide, by rw [hga, hgb]; change normWord mask ((mask ^^^ (mask ^^^ f a)) &&& (mask ^^^ f b)) = _; rw [xor_cancel_left]; rfl⟩
  induction live using LiveBin.ind with
  | stop hp =>
    rw [Finset.image_singleton]
    have hfg : f (normWord mask goal) = normWord mask goal := by
      rw [fnrm]; simp only [f, g, auto.2.2]
    change LiveBin mask goal 0 {f (normWord mask goal)}
    rw [hfg]
    exact LiveBin.stop hp
  | @step k U a b op hop pa pb ab na nb fresh tail ih =>
    let v := normBinOp4 mask op a b
    have ma := masked a (Finset.mem_insert_self ..)
    have mb := masked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : Masked mask v := by
      apply masked_norm
      have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
      rcases hcase with rfl | rfl | rfl | rfl
      · exact masked_gateBin (bank := [a, b]) (by simpa using And.intro ma mb)
          ⟨a, b, Or.inr (Or.inr (Or.inl (by simp))), Or.inr (Or.inr (Or.inl (by simp))), Or.inl rfl⟩
      · exact masked_gateBin (bank := [a, b]) (by simpa using And.intro ma mb)
          ⟨a, b, Or.inr (Or.inr (Or.inl (by simp))), Or.inr (Or.inr (Or.inl (by simp))), Or.inr rfl⟩
      · exact masked_gateBin (bank := [a, b]) (by simpa using And.intro ma mb)
          ⟨a, mask ^^^ b, Or.inr (Or.inr (Or.inl (by simp))), Or.inr (Or.inr (Or.inr (by rw [xor_cancel_left]; simp))), Or.inl rfl⟩
      · exact masked_gateBin (bank := [a, b]) (by simpa using And.intro ma mb)
          ⟨mask ^^^ a, b, Or.inr (Or.inr (Or.inr (by rw [xor_cancel_left]; simp))), Or.inr (Or.inr (Or.inl (by simp))), Or.inl rfl⟩
    have hnew : ∀ w ∈ insert v U, Masked mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have hns : ∀ w ∈ insert a (insert b U), normWord mask w = w := fun w hw =>
      (liveBinProps (LiveBin.step hop pa pb ab na nb fresh tail) w hw).2
    obtain ⟨op', hop', fve⟩ := opImage ma mb hop
    have ht := ih hnew
    have hf := freshImage fresh mv (normWord_idem mask _) masked hns
    change LiveBin mask goal (k + 1) ((insert a (insert b U)).image f)
    rw [Finset.image_insert] at ht
    change LiveBin mask goal k (insert (f v) (U.image f)) at ht
    rw [fve] at ht
    rw [Finset.image_insert, Finset.image_insert, fve] at hf
    rw [Finset.image_insert, Finset.image_insert]
    exact LiveBin.step hop' (properF ma pa) (properF mb pb)
      (fun h => ab (injF ma mb na nb h)) (normWord_idem mask _) (normWord_idem mask _) hf ht
theorem dagLinkedBin {mask goal : Word} {width count : Nat} {states : Nat → Option RowState}
    {moves : Array WordMove} {links : DagLinks} {parent token : Nat} {state : RowState}
    (bounds : Masked (fullMask width) mask)
    (valid : DagMovesOK mask goal width moves)
    (masked : ∀ w ∈ state.2.1, Masked mask w)
    (ok : dagRefBin mask count states moves links parent token state = true)
    {k : Nat} (live : LiveBin mask goal k state.2.1.toFinset) :
    ∃ i saved, i < count ∧ states i = some saved ∧ saved.1 = state.1 ∧
      LiveBin mask goal k saved.2.1.toFinset := by
  unfold dagRefBin at ok
  split at ok
  · contradiction
  next destination auto h =>
    have hd := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp ok).1
    have finish := (Bool.and_eq_true_iff.mp ok).2
    cases eq : states destination with
    | none => simp [eq] at finish
    | some saved =>
      simp only [eq, Bool.and_eq_true, beq_iff_eq] at finish
      refine ⟨destination, saved, hd, eq, finish.1, ?_⟩
      have last := finish.2
      split at last
      · have same : saved.2.1 = state.2.1 := beq_iff_eq.mp last
        rwa [same]
      · split at last
        · contradiction
        next m hm =>
          obtain ⟨select, hauto, agree⟩ := valid _ _ hm
          have same : saved.2.1 = dagMoveWordsBin mask m state.2.1 := beq_iff_eq.mp last
          rw [same, dagMoveSetBin (fun w hw => agree w (masked w hw))]
          exact liveBinMaskedImage hauto bounds live (fun w hw => masked _ (List.mem_toFinset.mp hw))
def dagLocalBinFast (mask goal ngoal negGoal : Word) (cut : CutCheck) (state : RowState) : Bool :=
  let (fuel, ws, _) := state
  ws.length > fuel + 1 ||
    (!ws.contains ngoal &&
      (fuel == 0 || cut state || !dagPartition false ws goal negGoal))
def dagLocalBin (mask goal : Word) (cut : CutCheck) (state : RowState) : Bool :=
  let (fuel, ws, _) := state
  ws.length > fuel + 1 ||
    (!ws.contains (normWord mask goal) &&
      (fuel == 0 || cut state || !dagPartition false ws goal (mask ^^^ goal)))
theorem dagLocalBinFast_eq (mask goal : Word) (cut : CutCheck) (state : RowState) :
    dagLocalBinFast mask goal (normWord mask goal) (mask ^^^ goal) cut state =
      dagLocalBin mask goal cut state := rfl
theorem dagLocalBinOpen {mask goal : Word} {cut : CutCheck} {state : RowState}
    (masked : Masked mask goal) (viable : BinViable mask goal state) (noCut : cut state = false) :
    dagLocalBin mask goal cut state = false := by
  obtain ⟨fuel, ws, history⟩ := state
  have ⟨nd, k, cap, live⟩ := viable
  change k ≤ fuel at cap
  have card := liveBinSize live
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length ≤ k + 1 at card
  have fit : ¬ ws.length > fuel + 1 := by omega
  by_cases hz : fuel = 0
  · have kz : k = 0 := by omega
    subst k
    obtain ⟨eq, _⟩ := live
    have hm : normWord mask goal ∈ ws := List.mem_toFinset.mp (by rw [eq]; simp)
    simp [dagLocalBin, fit, hm]
  have sep := dagPartitionLiveBin masked live
  simp [dagLocalBin, fit, hz, sep, noCut]
def dagSizeFloorBin (n keep : Nat) : Nat :=
  (n - (if keep.testBit 0 then 0 else 1) - (if keep.testBit 1 then 0 else 1)) + 1
def dagTooWideBin (n fuel token : Nat) : Bool :=
  dagSizeFloorBin n (token % 4) > (fuel - 1) + 1
theorem dagWideChildBin {mask token : Nat} {state child : RowState}
    (eval : childStateBin mask token state = some child)
    (wide : dagTooWideBin state.2.1.length state.1 token = true) :
    child.2.1.length > child.1 + 1 := by
  obtain ⟨fuel, ws, history⟩ := state
  let keep := token % 4
  let op := token / 4 % 4
  let i := token / (4 * 4 * 64)
  let j := token / (4 * 4) % 64
  let x := ws.getD i 0
  let y := ws.getD j 0
  let z := normBinOp4 mask op x y
  let a := keep.testBit 0
  let b := keep.testBit 1
  let rest := keepWord b y (keepWord a x ws)
  let bad : Bool := fuel == 0 || j ≥ ws.length || i ≥ j
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord z rest, (z, x, y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb, hs] at eval
  have eq : (fuel - 1, insertWord z rest, (z, x, y) :: history) = child := by simpa [hb, hs] using eval
  rw [← eq]
  change (insertWord z rest).length > fuel - 1 + 1
  rw [dagInsertLength]
  have h1 := dagKeepLength a x ws
  have h2 := dagKeepLength b y (keepWord a x ws)
  have h : ws.length - (if a then 0 else 1) - (if b then 0 else 1) + 1 > fuel - 1 + 1 :=
    of_decide_eq_true wide
  dsimp only [rest]
  omega
def dagTagStepBin (mask full token : Word) (bank : List DagTagged) : List DagTagged :=
  let keep := token % 4
  let op := token / 4 % 4
  let x := bank.getD (token / (4 * 4 * 64)) (0, 0, 0)
  let y := bank.getD (token / (4 * 4) % 64) (0, 0, 0)
  let raw := binOp4 mask op x.1 y.1
  let comp := mask ^^^ raw
  let up0 := binOp4 full op x.2.1 y.2.1
  let dn0 := binOp4 full op x.2.2 y.2.2
  let tag := if raw < comp then (raw, up0, dn0) else (comp, full ^^^ up0, full ^^^ dn0)
  dagTagInsert tag (dagTagKeep (keep.testBit 1) y.1 (dagTagKeep (keep.testBit 0) x.1 bank))
def dagTraceTagsBin (mask width : Word) (root : List DagTagged) (fuel : Nat) (forest : Forest)
    (i : Nat) : List DagSignals :=
  let tags := (Nat.rec (motive := fun _ => Nat → List DagTagged) (fun _ => [])
    (fun _ previous j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then dagTagRoot root token
      else dagTagStepBin mask (fullMask width) token (previous (parent - 1))) (fuel + 1)) i
  List.rec [] (fun tag _ rest => tag.2 :: rest) tags
def dagCheckChildrenBin (mask goal : Word) (cut : CutCheck)
    (reference : Nat → RowState → Bool) (state : RowState) (sample : DagSample) (tags : List DagSignals) : Bool :=
  let n := state.2.1.length
  dagForceWord (normWordFast mask goal) (fun ngoal =>
  dagForceWord (mask ^^^ goal) (fun negGoal =>
  (n ≤ 64) && !state.2.1.contains ngoal &&
  dagForceWord (dagPackWords256 state.2.1) (fun packed =>
    dagForceWord (dagLaneMarks256 n) (fun marks =>
      dagForceCache tags (fun tags =>
    dagForceWord (fullMask sample.2) (fun full =>
      dagCountSigns false full tags (fun normal =>
        treeBlock 0 n (fun a =>
          dagForceWord (state.2.1.getD a 0) (fun x =>
            dagForceWord (1 <<< (256 * a)) (fun aBit =>
              let xs := tags.getD a (0, 0)
              dagForceWord (dagSignalContrast false full xs) (fun xC =>
                treeBlock (a + 1) (n - (a + 1)) (fun b =>
                  dagForceWord (state.2.1.getD b 0) (fun y =>
                    dagForceWord (1 <<< (256 * b)) (fun bBit =>
                      let ys := tags.getD b (0, 0)
                      dagForceWord (dagSignalContrast false full ys) (fun yC =>
                        treeBlock 0 4 (fun op =>
                          dagForceWord (normBinOp4Fast mask op x y) (fun out =>
                            if out == 0 || out == mask || state.2.1.contains out then true else
                            dagForceWord (binOp4 full op xs.1 ys.1) (fun up =>
                              dagForceWord (binOp4 full op xs.2 ys.2) (fun down =>
                                dagForceWord (dagSignalContrast false full (up, down)) (fun outC =>
                                  treeBlock 0 4 (fun keep =>
                                    let ka := keep.testBit 0
                                    let kb := keep.testBit 1
                                    let nAfter := n - (if ka then 0 else 1) - (if kb then 0 else 1) + 1
                                    if Nat.blt state.1 nAfter then true
                                    else if dagSampleKill256 sample full normal xC yC outC packed marks aBit bBit out false ka kb then true
                                    else match dagDirectChildBin mask state a b op keep x y out with
                                    | none => true
                                    | some (fuel, ws, history) => dagForceWords ws (fun forced =>
                                      let child := (fuel, forced, history)
                                      let token := gateTokenBin a b op keep
                                      reference token child || dagLocalBinFast mask goal ngoal negGoal cut child))))))))))))))))))))))
theorem dagEarlyOpenBin256 {mask goal a b op keep out : Nat} {state child : RowState}
    {sample : DagSample} (full : Word) (counts : DagCounts) (xC yC outC : Word)
    (masked : Masked mask goal) (viable : BinViable mask goal child)
    (parent : state.2.1.Nodup) (svalid : dagSampleValid mask goal sample = true)
    (eval : dagDirectChildBin mask state a b op keep
      (state.2.1.getD a 0) (state.2.1.getD b 0) out = some child) :
    dagSampleKill256 sample full counts xC yC outC
      (dagPackWords256 state.2.1) (dagLaneMarks256 state.2.1.length)
      (1 <<< (256 * a)) (1 <<< (256 * b)) out false (keep.testBit 0) (keep.testBit 1) = false := by
  obtain ⟨fuel, ws, history⟩ := state
  let x := ws.getD a 0
  let y := ws.getD b 0
  apply Bool.eq_false_iff.mpr
  intro closed
  unfold dagSampleKill256 at closed
  simp only [dagForceWordEq] at closed
  generalize hmiss :
    (((counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& (if keep.testBit 0 then 0 else xC) &&& (if keep.testBit 1 then 0 else yC))) |||
       (counts.1 ^^^ (counts.1 &&& ((if keep.testBit 0 then 0 else xC) ||| (if keep.testBit 1 then 0 else yC))))) ||| outC) ^^^ full) = missing at closed
  by_cases hm : Nat.beq missing 0 = true
  · simp only [hm, ite_true] at closed; cases closed
  · simp only [Bool.not_eq_true] at hm
    simp only [hm, Bool.false_eq_true, ite_false] at closed
    by_cases hlt : Nat.blt (dagHighest7 missing) sample.2 = true
    · simp only [hlt, ite_true] at closed
      have hidx : dagHighest7 missing < sample.2 := Nat.blt_eq.mp hlt
      have pairOK := treeBlock_at svalid (Nat.zero_le _) (by simpa using hidx)
      have closed' := dagPackedPair256Sound parent pairOK closed
      let bad : Bool := fuel == 0 || b ≥ ws.length || a ≥ b
      let stale : Bool := out == 0 || out == mask || ws.contains out
      let bank := keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
      change (if bad then none else if stale then none else
        some (fuel - 1, insertWord out bank, (out, x, y) :: history)) = some child at eval
      by_cases h : bad = true
      · simp [h] at eval
      by_cases h' : stale = true
      · simp [h, h'] at eval
      have eq : (fuel - 1, insertWord out bank, (out, x, y) :: history) = child := by simpa [h, h'] using eval
      subst child
      obtain ⟨nd, k, cap, live⟩ := viable
      have same : (out :: bank).toFinset = (insertWord out bank).toFinset := by
        ext w
        simp only [List.mem_toFinset, List.mem_cons, insertWordMem]
      have refuses := dagPairsOpenBin (pairs := [unpack sample.1 18 (dagHighest7 missing)]) masked
        (show LiveBin mask goal k (out :: bank).toFinset by rwa [same])
      exact Bool.noConfusion (closed'.symm.trans refuses)
    · simp only [Bool.not_eq_true] at hlt
      simp only [hlt, Bool.false_eq_true, ite_false] at closed
theorem dagChildAtBin {mask goal : Word} {cut : CutCheck} {ref : Nat → RowState → Bool}
    {state child : RowState} {sample : DagSample} {tags : List DagSignals} {a b op keep : Nat}
    (checked : dagCheckChildrenBin mask goal cut ref state sample tags = true)
    (svalid : dagSampleValid mask goal sample = true)
    (ha : a < state.2.1.length) (hab : a < b) (hb : b < state.2.1.length) (hop : op < 4) (hk : keep < 4)
    (eval : childStateBin mask (gateTokenBin a b op keep) state = some child)
    (masked : Masked mask goal) (viable : BinViable mask goal child) (nd : state.2.1.Nodup)
    (openChild : dagLocalBin mask goal cut child = false) :
    ref (gateTokenBin a b op keep) child = true := by
  have narrow : Nat.blt state.1 (state.2.1.length - (if keep.testBit 0 then 0 else 1) - (if keep.testBit 1 then 0 else 1) + 1) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have hlt : state.1 < state.2.1.length - (if keep.testBit 0 then 0 else 1) - (if keep.testBit 1 then 0 else 1) + 1 := Nat.blt_eq.mp h
    have hb64 : b < 64 := by
      simp only [dagCheckChildrenBin, dagForceWordEq, dagForceCacheEq, dagCountSignsEq, normWordFast_eq,
        Bool.and_eq_true, decide_eq_true_eq] at checked
      omega
    obtain ⟨ke, _, _, _⟩ := gateTokenBinFields (a := a) hb64 hop hk
    have hpos : 0 < state.1 := by
      rcases state with ⟨sf, sws, shist⟩
      by_contra! hz
      have h0 : sf = 0 := by omega
      subst h0
      simp [childStateBin] at eval
    have hwide : dagTooWideBin state.2.1.length state.1 (gateTokenBin a b op keep) = true := by
      simp only [dagTooWideBin, dagSizeFloorBin, ke, decide_eq_true_eq]
      omega
    have tooMany := dagWideChildBin eval hwide
    obtain ⟨f, w, path⟩ := child
    simp [dagLocalBin, tooMany] at openChild
  simp only [dagCheckChildrenBin, dagForceCacheEq, dagForceWordEq, dagCountSignsEq, normWordFast_eq, normBinOp4Fast_eq,
    Bool.and_eq_true, decide_eq_true_eq] at checked
  have width := checked.1.1
  have atA := treeBlock_at checked.2 (i := a) (Nat.zero_le _) (by simpa using ha)
  have atB := treeBlock_at atA (i := b) (by omega) (by omega)
  have atOp := treeBlock_at atB (i := op) (Nat.zero_le _) (by simpa using hop)
  have fields := dagDirectChildBinEq (mask := mask) (state := state) (a := a) (b := b) (op := op)
    (keep := keep) (by omega) hop hk
  have direct := fields.trans eval
  have notStale : (normBinOp4 mask op (state.2.1.getD a 0) (state.2.1.getD b 0) == 0 ||
      normBinOp4 mask op (state.2.1.getD a 0) (state.2.1.getD b 0) == mask ||
      state.2.1.contains (normBinOp4 mask op (state.2.1.getD a 0) (state.2.1.getD b 0))) = false := by
    apply Bool.eq_false_iff.mpr
    intro hs
    rcases state with ⟨f, ws, hist⟩
    dsimp only [dagDirectChildBin] at hs direct
    by_cases hbad : (f == 0 || b ≥ ws.length || a ≥ b) = true
    · simp only [hbad, ite_true] at direct; cases direct
    · simp only [Bool.not_eq_true] at hbad
      simp only [hbad, Bool.false_eq_true, ite_false, hs, ite_true] at direct
      cases direct
  simp only [notStale, Bool.false_eq_true, ite_false] at atOp
  have atKeep := treeBlock_at atOp (i := keep) (Nat.zero_le _) (by simpa using hk)
  have early := fun full counts xC yC outC => dagEarlyOpenBin256 full counts xC yC outC masked viable nd svalid direct
  rcases child with ⟨fuel, ws, history⟩
  simpa only [narrow, Bool.false_eq_true, ite_false, fields, eval, dagForceWordsEq, early,
    dagLocalBinFast_eq, openChild, Bool.or_false] using atKeep
def HasChildBin (mask : Nat) (state child : RowState) : Prop :=
  ∃ a b op keep, a < state.2.1.length ∧ a < b ∧ b < state.2.1.length ∧ op < 4 ∧ keep < 4 ∧
    childStateBin mask (gateTokenBin a b op keep) state = some child
theorem binaryChildBin {mask fuel a b op : Nat} {ws : List Word}
    {history : List (Word × Word × Word)} {x y : Word} {keep : Nat}
    (hop : op < 4) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : properWord mask (normBinOp4 mask op x y)) (fresh : normBinOp4 mask op x y ∉ ws) :
    childStateBin mask (gateTokenBin a b op keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (normBinOp4 mask op x y)
        (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)),
        (normBinOp4 mask op x y, x, y) :: history) := by
  obtain ⟨ke, ope, aa, bb⟩ := gateTokenBinFields (a := a) hb64 hop hk
  simp only [childStateBin, ke, ope, aa, bb, hx, hy]
  simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, keepWord, properWord]
theorem stepProgressBin {mask fuel k op : Nat} {x y target : Word} {U : Finset Word}
    {ws : List Word} {history : List (Word × Word × Word)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel) (hop : op < 4)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : normBinOp4 mask op x y ∉ insert x (insert y U))
    (tail : LiveBin mask target k (insert (normBinOp4 mask op x y) U)) :
    ∃ child, HasChildBin mask (fuel, ws, history) child ∧ BinViable mask target child := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := getWord xm
  have hy : ws.getD b 0 = y := getWord ym
  let v := normBinOp4 mask op x y
  have p := (liveBinProps tail v (Finset.mem_insert_self _ _)).1
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep; cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord saveY y (keepWord saveX x ws)
  let child : RowState := (fuel - 1, insertWord v rest, (v, x, y) :: history)
  refine ⟨child, ⟨a, b, op, keep, ha, hab, hb, hop, keepLt, ?_⟩, ?_⟩
  · have eq := binaryChildBin (fuel := fuel) (history := history) hop hab hb (by omega) (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup (keepNodup nd saveX x) saveY y)
      (fun h => fn (keepSubset saveX x ws _ (keepSubset saveY y _ _ h))), k, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveBin mask target k (insertWord v rest).toFinset
    rw [insertWordSet, keepPairSet nd xy he]
    exact tail
theorem wordProgressBin {mask target : Word} {state : RowState}
    (width : state.2.1.length ≤ 64) (h : BinViable mask target state) :
    normWord mask target ∈ state.2.1 ∨ ∃ child, HasChildBin mask state child ∧ BinViable mask target child := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨nd, k, cap, live⟩ := h
  cases k with
  | zero =>
    obtain ⟨eq, _⟩ := live
    left
    change ws.toFinset = {normWord mask target} at eq
    rw [← List.mem_toFinset, eq]; simp
  | succ k =>
    right
    obtain ⟨U, x, y, op, hop, eq, px, py, xy, nx, ny, fresh, tail⟩ := live
    have xm : x ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have diff : ws.idxOf x ≠ ws.idxOf y := by
      intro same; apply xy; rw [← getWord xm, same, getWord ym]
    by_cases hord : ws.idxOf x < ws.idxOf y
    · exact stepProgressBin nd width cap hop eq xy hord fresh tail
    · have eq' : ws.toFinset = insert y (insert x U) := by rw [eq, Finset.insert_comm]
      have fresh' : normBinOp4 mask (swapOp4 op) y x ∉ insert y (insert x U) := by
        rw [normBinOp4_swap mask hop, Finset.insert_comm]; exact fresh
      have tail' : LiveBin mask target k (insert (normBinOp4 mask (swapOp4 op) y x) U) := by
        rw [normBinOp4_swap mask hop]; exact tail
      exact stepProgressBin nd width cap (swapOp4_lt hop) eq' xy.symm (by omega) fresh' tail'
theorem childStateBinData {mask token : Nat} {state child : RowState}
    (eval : childStateBin mask token state = some child)
    (masked : ∀ w ∈ state.2.1, Masked mask w) :
    child.1 < state.1 ∧ ∀ w ∈ child.2.1, Masked mask w := by
  obtain ⟨fuel, ws, history⟩ := state
  let keep := token % 4
  let op := token / 4 % 4
  let a := token / (4 * 4 * 64)
  let b := token / (4 * 4) % 64
  let x := ws.getD a 0
  let y := ws.getD b 0
  let z := normBinOp4 mask op x y
  let rest := keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
  let bad : Bool := fuel == 0 || b ≥ ws.length || a ≥ b
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord z rest, (z, x, y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb, hs] at eval
  have eq : (fuel - 1, insertWord z rest, (z, x, y) :: history) = child := by simpa [hb, hs] using eval
  subst child
  have pos : 0 < fuel := by
    by_contra! h
    have he : fuel = 0 := by omega
    simp [bad, he] at hb
  refine ⟨by dsimp; omega, ?_⟩
  have mx : Masked mask x := readWordMasked masked a
  have my : Masked mask y := readWordMasked masked b
  have hm : Masked mask z := by
    apply masked_norm
    unfold binOp4
    split
    · exact masked_gateBin (bank := [x, y]) (by simpa using And.intro mx my)
        ⟨x, y, Or.inr (Or.inr (Or.inl (by simp))), Or.inr (Or.inr (Or.inl (by simp))), Or.inl rfl⟩
    split
    · exact masked_gateBin (bank := [x, y]) (by simpa using And.intro mx my)
        ⟨x, y, Or.inr (Or.inr (Or.inl (by simp))), Or.inr (Or.inr (Or.inl (by simp))), Or.inr rfl⟩
    split
    · exact masked_gateBin (bank := [x, y]) (by simpa using And.intro mx my)
        ⟨x, mask ^^^ y, Or.inr (Or.inr (Or.inl (by simp))), Or.inr (Or.inr (Or.inr (by rw [xor_cancel_left]; simp))), Or.inl rfl⟩
    · exact masked_gateBin (bank := [x, y]) (by simpa using And.intro mx my)
        ⟨mask ^^^ x, y, Or.inr (Or.inr (Or.inr (by rw [xor_cancel_left]; simp))), Or.inr (Or.inr (Or.inl (by simp))), Or.inl rfl⟩
  intro w hw
  rcases insertWordMem.mp hw with rfl | other
  · exact hm
  · apply masked w
    apply keepSubset (keep.testBit 0) x ws w
    exact keepSubset (keep.testBit 1) y _ w other
def dagCheckNodeBin (mask goal : Word) (nodeBounds : Nat → List Bound)
    (count : Nat) (states : Nat → Option RowState) (moves : Array WordMove) (linkList : DagLinkList)
    (sample : DagSample) (tags : Nat → List DagSignals) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) =>
    dagForceWord goal (fun goal' =>
      dagFilterForceBoundsBin goal' (nodeBounds i) (fun activeBounds =>
        dagForceLinkList (linkList (i + 1)) (fun nlinks =>
          dagForceWords ws (fun forced =>
            dagStateOK mask forced && dagCheckChildrenBin mask goal' (dagKnownClosesBinNoHdr activeBounds)
              (dagRefBin mask count states moves (fun _ tok => dagFindLink nlinks tok) 0)
              (fuel, forced, history) sample (tags i)))))
def dagAllowedRootBin (mask : Word) (witnesses : List Witness) (ws : List Word) : Bool :=
  witnesses.all (fun entry => ws.contains (normWord mask (witnessWord entry)))
def dagCheckRootsBin (mask goal : Word) (cut : CutCheck)
    (witnesses : List Witness) (reference : Nat → RowState → Bool) (nstock : List Word)
    (fuel : Nat) : Bool :=
  treeBlock 0 (2 ^ nstock.length) fun token =>
    let state := rootState nstock fuel token
    !dagAllowedRootBin mask witnesses state.2.1 || dagLocalBin mask goal cut state || reference token state
theorem dagAllNodesBin {mask goal : Word} {width fuel count : Nat}
    {nstock : List Word} {nodeBounds : Nat → List Bound} {forest : Forest} {moves : Array WordMove}
    {linkList : DagLinkList} {sample : DagSample} {tags : Nat → List DagSignals}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal)
    (svalid : dagSampleValid mask goal sample = true)
    (cutSound : ∀ i s, BinViable mask goal s →
      dagKnownClosesBinNoHdr (((nodeBounds i).filter (dagBoundHeaderOK goal)).map
        (fun b => (b.1, b.2.1.map (normWord b.1), b.2.2.1, b.2.2.2))) s = false)
    (autos : DagMovesOK mask goal width moves)
    (verified : treeBlock 0 count (dagCheckNodeBin mask goal nodeBounds count
      (dagTraceBin mask nstock fuel forest) moves linkList sample tags) = true) :
    ∀ cap i saved, i < count → dagTraceBin mask nstock fuel forest i = some saved →
      saved.1 = cap → ∀ k, k ≤ cap → ¬LiveBin mask goal k saved.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k kBound live
    rcases s with ⟨remaining, words, history⟩
    let s : RowState := (remaining, words, history)
    let states := dagTraceBin mask nstock fuel forest
    change states i = some s at stateEq
    have checked := treeBlock_at verified (Nat.zero_le i) (by simpa using iBound)
    change dagCheckNodeBin mask goal nodeBounds count states moves linkList sample tags i = true at checked
    simp only [dagCheckNodeBin, stateEq, dagForceWordEq, dagFilterForceBoundsBinEq, dagForceLinkListEq,
      dagForceWordsEq, Bool.and_eq_true] at checked
    obtain ⟨nd, masked⟩ := dagStateOKSpec checked.1
    have ok := checked.2
    have viable : BinViable mask goal s := ⟨nd, k, sFuel ▸ kBound, live⟩
    have scanned := ok
    simp only [dagCheckChildrenBin, dagForceWordEq, normWordFast_eq, Bool.and_eq_true, decide_eq_true_eq] at scanned
    have wide := scanned.1.1
    have absent := scanned.1.2
    rcases wordProgressBin wide viable with hit | ⟨child, possible, cv⟩
    · simpa [hit] using absent
    obtain ⟨a, b, op, keep, ha, hab, hb, hop, hk, eval⟩ := possible
    have r := dagChildAtBin ok svalid ha hab hb hop hk eval goalMask cv nd
      (dagLocalBinOpen goalMask cv (cutSound i _ cv))
    have ⟨less, cm⟩ := childStateBinData eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_, k', fits, clive⟩ := cv
    obtain ⟨j, dest, bound, restore, fuelEq, tail⟩ := dagLinkedBin maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' fits tail
theorem lowerDagBin {mask goal : Word} {width fuel count : Nat}
    {stock : List Word} {forest : Forest} {moves : Array WordMove} {linkList : DagLinkList}
    {sample : DagSample} {tags : Nat → List DagSignals}
    {bounds : List Bound} {nodeBounds : Nat → List Bound} {witnesses : List Witness}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal) (proper : properWord mask goal)
    (svalid : dagSampleValid mask goal sample = true)
    (autos : DagMovesOK mask goal width moves)
    (stockMasked : ∀ w ∈ stock, Masked mask w)
    (nstockNd : (normStock mask stock).Nodup)
    (essential : witnesses.all (essentialB mask goal stock) = true)
    (known : KnownBin bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (nodeSub : ∀ i b, b ∈ nodeBounds i → b ∈ bounds)
    (rootCheck : dagCheckRootsBin mask goal (dagKnownClosesBin goal bounds) witnesses
      (dagRefBin mask count (dagTraceBin mask (normStock mask stock) fuel forest) moves
        (fun p tok => dagFindLink (linkList p) tok) 0)
      (normStock mask stock) fuel = true)
    (nodeCheck : treeBlock 0 count (dagCheckNodeBin mask goal nodeBounds
      count (dagTraceBin mask (normStock mask stock) fuel forest) moves linkList sample tags) = true) :
    BinLower mask stock goal (fuel + 1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k, S, hk, live, sub⟩ := extractBinLive stockMasked build hit proper
  let nstock := normStock mask stock
  have included : S ⊆ nstock.toFinset := by
    intro w hw
    rw [normStockSet, List.mem_toFinset]
    exact sub w hw
  obtain ⟨token, tokenBound, eq⟩ := rootToken nstock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := rootState nstock fuel token
  have eq' : state.2.1.toFinset = S := eq
  have v : BinViable mask goal state := by
    refine ⟨(rootWordSublist nstock token).nodup nstockNd, k, ?_, ?_⟩
    · change k ≤ fuel; omega
    · rwa [eq']
  have cutOpen (s : RowState) (h : BinViable mask goal s) : dagKnownClosesBin goal bounds s = false :=
    knownClosesBinSound known submasks h
  have nodeCutOpen (i : Nat) (s : RowState) (h : BinViable mask goal s) :
      dagKnownClosesBinNoHdr (((nodeBounds i).filter (dagBoundHeaderOK goal)).map
        (fun b => (b.1, b.2.1.map (normWord b.1), b.2.2.1, b.2.2.2))) s = false :=
    knownClosesBinNoHdrSound
      (fun b hb => known b (nodeSub i b (List.mem_filter.mp hb).1))
      (fun b hb => submasks b (nodeSub i b (List.mem_filter.mp hb).1))
      (fun b hb => (List.mem_filter.mp hb).2) h
  have openRoot := dagLocalBinOpen goalMask v (cutOpen _ v)
  have allowed : dagAllowedRootBin mask witnesses state.2.1 = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']
    exact essentialRequiredBin (List.all_eq_true.mp essential entry mem) sub live
  have checked := treeBlock_at rootCheck (Nat.zero_le token) (by simpa using tokenBound)
  change (!dagAllowedRootBin mask witnesses state.2.1 || dagLocalBin mask goal (dagKnownClosesBin goal bounds) state ||
    dagRefBin mask count (dagTraceBin mask nstock fuel forest) moves
      (fun p tok => dagFindLink (linkList p) tok) 0 token state) = true at checked
  simp only [allowed, openRoot, Bool.not_true, Bool.false_or] at checked
  have finish := dagAllNodesBin maskBounds goalMask svalid nodeCutOpen autos nodeCheck
  have fits : k ≤ fuel := by omega
  have still : LiveBin mask goal k state.2.1.toFinset := by rwa [eq']
  have nstockMasked : ∀ w ∈ nstock, Masked mask w := by
    intro w hw
    have h1 : w ∈ nstock.toFinset := List.mem_toFinset.mpr hw
    rw [normStockSet, List.mem_toFinset] at h1
    obtain ⟨orig, omem, rfl⟩ := List.mem_map.mp h1
    exact masked_norm (stockMasked orig omem)
  have stateMask : ∀ w ∈ state.2.1, Masked mask w := by
    intro w hw
    exact nstockMasked _ ((rootWordSublist nstock token).subset hw)
  obtain ⟨i, s, hi, restore, cap, plan⟩ := dagLinkedBin maskBounds autos stateMask checked still
  exact finish fuel i s hi restore cap k fits plan
theorem hcsGateWordMono {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or)
    (hlen : g.inputs.length ≤ 2) :
    GateWordMono (fullMask rows) (bank.map BitVec.toNat) (hcsGateVal bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  have zeroAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) := Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl
  · cases ins with
    | nil => exact gateMonoOfAvailable (by simpa [hcsGateVal, fullMask] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact gateMonoOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inl (by simp [hcsGateVal, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact gateMonoOfAvailable (by simpa [hcsGateVal] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact gateMonoOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inr (by simp [hcsGateVal, BitVec.toNat_or])⟩
        | cons c t => simp at hlen
def isNotOp : PEqualNP.CircuitLowerBounds.GateOp → Bool
  | PEqualNP.CircuitLowerBounds.GateOp.not => true
  | _ => false
def countNonNot : List PEqualNP.CircuitLowerBounds.Gate → Nat
  | [] => 0
  | g :: rest => (if isNotOp g.op then 0 else 1) + countNonNot rest
theorem countNonNot_le_sub {gs : List PEqualNP.CircuitLowerBounds.Gate}
    (h : ∃ g ∈ gs, g.op = PEqualNP.CircuitLowerBounds.GateOp.not) :
    countNonNot gs + 1 ≤ gs.length := by
  induction gs with
  | nil => obtain ⟨_, hm, _⟩ := h; simp at hm
  | cons g gs ih =>
    have hle : ∀ l, countNonNot l ≤ l.length := by
      intro l; induction l with
      | nil => simp [countNonNot]
      | cons x xs ihx => simp only [countNonNot, List.length_cons]; cases isNotOp x.op <;> simp <;> omega
    obtain ⟨g', hm, hop⟩ := h
    rcases List.mem_cons.mp hm with rfl | hm
    · simp only [countNonNot, hop, isNotOp, ite_true, Nat.zero_add, List.length_cons]
      have := hle gs; omega
    · have := ih ⟨g', hm, hop⟩
      simp only [countNonNot, List.length_cons]
      cases isNotOp g.op <;> simp <;> omega
theorem hcsBuildsBin {rows : Nat} (raw : List (BitVec rows)) (bank : List Word)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (sub0 : ∀ v ∈ raw, AvBin (fullMask rows) bank v.toNat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ vs, vs.length ≤ countNonNot gs ∧ WordBuildsBin (fullMask rows) bank vs ∧
      ∀ v ∈ gs.foldl hcsStep raw, AvBin (fullMask rows) (vs ++ bank) v.toNat := by
  induction gs generalizing raw bank with
  | nil => exact ⟨[], Nat.le_refl _, trivial, fun v hv => sub0 v hv⟩
  | cons g gs ih =>
    let v := hcsGateVal raw g
    have hg := hfan g List.mem_cons_self
    have hop := hg.1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    have avRaw (i : Nat) : AvBin (fullMask rows) bank (raw.getD i 0).toNat := by
      rw [List.getD_eq_getElem?_getD]
      cases h : raw[i]? with
      | none => exact Or.inl rfl
      | some a => exact sub0 a (List.mem_of_getElem? h)
    rcases hop with h_and | h_or | h_not
    · have gm : GateWordMono (fullMask rows) (raw.map BitVec.toNat) v.toNat :=
        hcsGateWordMono raw g (Or.inl h_and) hg.2
      have gbin : GateBin (fullMask rows) bank v.toNat := by
        rcases gm with ⟨a, b, ha, hb, eq⟩
        exact ⟨a, b, avBin_weaken (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact sub0 y hy) (avBin_of_av ha),
          avBin_weaken (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact sub0 y hy) (avBin_of_av hb), eq⟩
      have sub1 : ∀ u ∈ hcsStep raw g, AvBin (fullMask rows) (v.toNat :: bank) u.toNat := by
        intro u hu
        simp only [hcsStep, List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact avBin_weaken (fun x hx => Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ hx)))) (sub0 u hu)
        · exact Or.inr (Or.inr (Or.inl List.mem_cons_self))
      obtain ⟨xs, len, built, reach⟩ := ih (hcsStep raw g) (v.toNat :: bank) sub1 (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
      refine ⟨v.toNat :: xs, ?_, ⟨gbin, built⟩, fun u hu => ?_⟩
      · simp only [countNonNot, h_and, isNotOp, Bool.false_eq_true, ite_false, List.length_cons]; omega
      · exact avBin_weaken (fun x hx => Or.inr (Or.inr (Or.inl (by
          simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hx)))) (reach u hu)
    · have gm : GateWordMono (fullMask rows) (raw.map BitVec.toNat) v.toNat :=
        hcsGateWordMono raw g (Or.inr h_or) hg.2
      have gbin : GateBin (fullMask rows) bank v.toNat := by
        rcases gm with ⟨a, b, ha, hb, eq⟩
        exact ⟨a, b, avBin_weaken (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact sub0 y hy) (avBin_of_av ha),
          avBin_weaken (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact sub0 y hy) (avBin_of_av hb), eq⟩
      have sub1 : ∀ u ∈ hcsStep raw g, AvBin (fullMask rows) (v.toNat :: bank) u.toNat := by
        intro u hu
        simp only [hcsStep, List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact avBin_weaken (fun x hx => Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ hx)))) (sub0 u hu)
        · exact Or.inr (Or.inr (Or.inl List.mem_cons_self))
      obtain ⟨xs, len, built, reach⟩ := ih (hcsStep raw g) (v.toNat :: bank) sub1 (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
      refine ⟨v.toNat :: xs, ?_, ⟨gbin, built⟩, fun u hu => ?_⟩
      · simp only [countNonNot, h_or, isNotOp, Bool.false_eq_true, ite_false, List.length_cons]; omega
      · exact avBin_weaken (fun x hx => Or.inr (Or.inr (Or.inl (by
          simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hx)))) (reach u hu)
    · have hv : AvBin (fullMask rows) bank v.toNat := by
        obtain ⟨op, ins⟩ := g
        simp only at h_not; subst op
        cases ins with
        | nil =>
          have : v.toNat = fullMask rows ^^^ 0 := by simpa [v, hcsGateVal] using notNat (0 : BitVec rows)
          rw [this]; exact avBin_not (Or.inl rfl)
        | cons a _ =>
          have : v.toNat = fullMask rows ^^^ (raw.getD a 0).toNat := by
            simpa [v, hcsGateVal] using notNat (raw.getD a 0)
          rw [this]; exact avBin_not (avRaw a)
      have sub1 : ∀ u ∈ hcsStep raw g, AvBin (fullMask rows) bank u.toNat := by
        intro u hu
        simp only [hcsStep, List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact sub0 u hu
        · exact hv
      obtain ⟨xs, len, built, reach⟩ := ih (hcsStep raw g) bank sub1 (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
      refine ⟨xs, ?_, built, reach⟩
      simp only [countNonNot, h_not, isNotOp, ite_true, Nat.zero_add]; exact len

def memB (l : List Word) (x : Word) : Bool :=
  List.rec false (fun a _ r => Nat.beq x a || r) l
theorem natBeqEq (a b : Nat) : Nat.beq a b = (a == b) := by
  cases h : Nat.beq a b
  · have hne : a ≠ b := Nat.ne_of_beq_eq_false h
    simp [hne]
  · have he : a = b := Nat.eq_of_beq_eq_true h
    simp [he]
theorem memBEq (l : List Word) (x : Word) : memB l x = l.contains x := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    change (Nat.beq x a || memB t x) = (a :: t).contains x
    rw [ih, natBeqEq, List.contains_cons]
def availFast (bank : List Word) (v : Word) : Bool :=
  Nat.beq v 0 || memB bank v
theorem availFastEq (bank : List Word) (v : Word) : availFast bank v = availableNormB bank v := by
  simp only [availFast, availableNormB, natBeqEq, memBEq]
def maskFlatFast (mask word : Word) : Bool :=
  dagForceWord (word &&& mask) (fun v => Nat.beq v 0 || Nat.beq v mask)
theorem maskFlatFastEq (mask word : Word) : maskFlatFast mask word = maskFlatF mask word := by
  simp only [maskFlatFast, maskFlatF, natBeqEq]
def flatCountFast (mask : Word) (words : List Word) : Nat :=
  List.rec 0 (fun word _ count => if maskFlatFast mask word then count + 1 else count) words
theorem flatCountFastEq (mask : Word) (words : List Word) : flatCountFast mask words = flatCountF mask words := by
  simp only [flatCountFast, flatCountF, maskFlatFastEq]
def stockWordFast (mask : Word) (nstock needed : List Word) (word : Word) : List Word :=
  dagForceWord (normWordFast mask (word &&& mask)) (fun v =>
    if availFast nstock v || memB needed v then needed else v :: needed)
theorem stockWordFastEq (mask : Word) (nstock needed : List Word) (word : Word) :
    stockWordFast mask nstock needed word = stockWordBinF mask nstock needed word := by
  simp only [stockWordFast, stockWordBinF, availFastEq, memBEq]
def recipeStartFast (mask : Word) (nstock words : List Word) : List Word :=
  (List.rec (motive := fun _ => List Word → List Word) id
    (fun word _ next seen => next (stockWordFast mask nstock seen word)) words) []
theorem recipeStartFastEq (mask : Word) (nstock words : List Word) :
    recipeStartFast mask nstock words = recipeStartBinF mask nstock words := by
  simp only [recipeStartFast, recipeStartBinF, stockWordFastEq]
def recipeClosureFast (mask : Word) (nstock : List Word) (history : List (Word × Word × Word))
    (start : List Word) : List Word :=
  List.rec (motive := fun _ => List Word → List Word) id
    (fun (out, a, b) _ next seen =>
      next (dagForceWord (normWordFast mask (out &&& mask)) (fun vo =>
        if memB seen vo then
          stockWordFast mask nstock (stockWordFast mask nstock seen a) b else seen)))
    history start
theorem recipeClosureFastEq (mask : Word) (nstock : List Word) (history : List (Word × Word × Word))
    (start : List Word) :
    recipeClosureFast mask nstock history start = recipeClosureBinF mask nstock history start := by
  simp only [recipeClosureFast, recipeClosureBinF, stockWordFastEq, memBEq]
def recipeGateFast (mask : Word) (nbank : List Word) (v ma mb : Word) : Bool :=
  availFast nbank (normWordFast mask ma) && availFast nbank (normWordFast mask mb) &&
    (Nat.beq v (normWordFast mask (ma &&& mb)) || Nat.beq v (normWordFast mask (ma ||| mb)) ||
     Nat.beq v (normWordFast mask (ma &&& (mask ^^^ mb))) || Nat.beq v (normWordFast mask ((mask ^^^ ma) &&& mb)))
theorem recipeGateFastEq (mask : Word) (nbank : List Word) (v ma mb : Word) :
    recipeGateFast mask nbank v ma mb = recipeGateBinNorm mask nbank v ma mb := by
  simp only [recipeGateFast, recipeGateBinNorm, availFastEq, natBeqEq]
def replayFast (mask : Word) (needed : List Word) : List (Word × Word × Word) → List Word → List Word
  | [], _ => []
  | (w, a, b) :: rs, nbank =>
      dagForceWord (normWordFast mask (w &&& mask)) (fun v =>
        if memB needed v && !availFast nbank v then
          dagForceWord (a &&& mask) (fun ma =>
            dagForceWord (b &&& mask) (fun mb =>
              if recipeGateFast mask nbank v ma mb then
                v :: replayFast mask needed rs (v :: nbank)
              else replayFast mask needed rs nbank))
        else replayFast mask needed rs nbank)
theorem replayFastEq (mask : Word) (needed : List Word) :
    ∀ (rs : List (Word × Word × Word)) (nbank : List Word),
      replayFast mask needed rs nbank = replayRecipesBinF mask needed rs nbank := by
  intro rs
  induction rs with
  | nil => intro nbank; rfl
  | cons r rs ih =>
    intro nbank
    obtain ⟨w, a, b⟩ := r
    simp only [replayFast, replayRecipesBinF, memBEq, availFastEq, recipeGateFastEq, ih]
def boundClosesFast (state : RowState) (bound : Bound) : Bool :=
  let (mask, nstock, lower, _) := bound
  let (fuel, ws, history) := state
  dagForceWord (fuel - flatCountFast mask ws) (fun remaining =>
    if Nat.blt remaining lower then
      dagForceWords (recipeStartFast mask nstock ws) (fun start =>
        if Nat.blt (start.length + remaining) lower then
          dagForceWords (recipeClosureFast mask nstock history start) (fun needed =>
            if Nat.blt (needed.length + remaining) lower then
              dagForceWords (replayFast mask needed history.reverse nstock) (fun replay =>
                Nat.blt (replay.length + remaining) lower &&
                  dagForceWords (replay ++ nstock) (fun bank =>
                    ws.all (fun w => dagForceWord (normWordFast mask (w &&& mask)) (fun v =>
                      availFast bank v))))
            else false)
        else false)
    else false)
theorem boundClosesFastEq (state : RowState) (bound : Bound) :
    boundClosesFast state bound = dagBoundClosesBinNoHdr state bound := by
  simp only [boundClosesFast, dagBoundClosesBinNoHdr, flatCountFastEq, recipeStartFastEq,
    recipeClosureFastEq, replayFastEq, availFastEq, dagForceWordsEq]
def knownClosesFast (bounds : List Bound) (state : RowState) : Bool :=
  List.rec false (fun bound _ later => boundClosesFast state bound || later) bounds
theorem knownClosesFastEq (bounds : List Bound) :
    knownClosesFast bounds = dagKnownClosesBinNoHdr bounds := by
  funext state
  simp only [knownClosesFast, dagKnownClosesBinNoHdr, boundClosesFastEq]
def dagLocalFast (_mask goal ngoal negGoal : Word) (cut : CutCheck) (state : RowState) : Bool :=
  let (fuel, ws, _) := state
  ws.length > fuel + 1 ||
    (!memB ws ngoal &&
      (Nat.beq fuel 0 || cut state || !dagPartition false ws goal negGoal))
theorem dagLocalFastEq (mask goal ngoal negGoal : Word) (cut : CutCheck) (state : RowState) :
    dagLocalFast mask goal ngoal negGoal cut state = dagLocalBinFast mask goal ngoal negGoal cut state := by
  simp only [dagLocalFast, dagLocalBinFast, memBEq, natBeqEq]
def dagDirectChildFast (mask : Word) (state : RowState) (a b _op keep x y out : Nat) : Option RowState :=
  let (fuel, ws, history) := state
  if fuel == 0 || b ≥ ws.length || a ≥ b then none
  else if Nat.beq out 0 || Nat.beq out mask || memB ws out then none
  else
    let rest := keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
    some (fuel - 1, insertWord out rest, (out, x, y) :: history)
theorem dagDirectChildFastEq (mask : Word) (state : RowState) (a b op keep x y out : Nat) :
    dagDirectChildFast mask state a b op keep x y out = dagDirectChildBin mask state a b op keep x y out := by
  simp only [dagDirectChildFast, dagDirectChildBin, memBEq, natBeqEq]
theorem bitAgree (out p n : Nat) :
    Nat.beq (((out >>> p) ^^^ (out >>> n)) &&& 1) 0 = (out.testBit p == out.testBit n) := by
  have hp : out.testBit p = (out >>> p).testBit 0 := by simp
  have hn : out.testBit n = (out >>> n).testBit 0 := by simp
  rw [hp, hn, natBeqEq]
  generalize out >>> p = a
  generalize out >>> n = b
  have hx : ((a ^^^ b) &&& 1) = if (a.testBit 0 ^^ b.testBit 0) then 1 else 0 := by
    rw [← Nat.testBit_xor, Nat.and_one_is_mod, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one (a ^^^ b) with h | h <;> simp [h]
  rw [hx]
  cases a.testBit 0 <;> cases b.testBit 0 <;> rfl
def ppF (packed marks erased out : Word) (code : Nat) : Bool :=
  dagForceWord (code &&& 511) (fun p =>
    dagForceWord (code >>> 9) (fun n =>
      Nat.beq (((out >>> p) ^^^ (out >>> n)) &&& 1) 0 &&
        Nat.beq ((((packed >>> p) ^^^ (packed >>> n)) &&& marks) &&& (marks ^^^ erased)) 0))
theorem ppFEq (packed marks erased out : Word) (code : Nat) :
    ppF packed marks erased out code = dagPackedPair256 packed marks erased out false code := by
  simp only [ppF, dagPackedPair256, dagForceWordEq, Bool.false_eq_true, ↓reduceIte]
  rw [bitAgree, Nat.and_xor_distrib_right]
def skF (sample : DagSample) (full : Word) (counts : DagCounts)
    (xC yC outC packed marks aBit bBit out : Word) (ka kb : Bool) : Bool :=
  let dx := if ka then 0 else xC
  let dy := if kb then 0 else yC
  let rest := counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& dx &&& dy)) |||
    (counts.1 ^^^ (counts.1 &&& (dx ||| dy)))
  dagForceWord ((rest ||| outC) ^^^ full) (fun missing =>
    if Nat.beq missing 0 then false
    else dagForceWord (dagHighest7 missing) (fun idx =>
      if Nat.blt idx sample.2 then
        dagForceWord (unpack sample.1 18 idx) (fun code =>
          ppF packed marks (dagOmitted256 aBit bBit ka kb) out code)
      else false))
theorem skFEq (sample : DagSample) (full : Word) (counts : DagCounts)
    (xC yC outC packed marks aBit bBit out : Word) (ka kb : Bool) :
    skF sample full counts xC yC outC packed marks aBit bBit out ka kb =
      dagSampleKill256 sample full counts xC yC outC packed marks aBit bBit out false ka kb := by
  simp only [skF, dagSampleKill256, ppFEq]
def dagCheckChildrenFast (mask goal : Word) (cut : CutCheck)
    (reference : Nat → RowState → Bool) (state : RowState) (sample : DagSample) (tags : List DagSignals) : Bool :=
  let n := state.2.1.length
  dagForceWord (normWordFast mask goal) (fun ngoal =>
  dagForceWord (mask ^^^ goal) (fun negGoal =>
  (n ≤ 64) && !memB state.2.1 ngoal &&
  dagForceWord (dagPackWords256 state.2.1) (fun packed =>
    dagForceWord (dagLaneMarks256 n) (fun marks =>
      dagForceCache tags (fun tags =>
    dagForceWord (fullMask sample.2) (fun full =>
      dagCountSigns false full tags (fun normal =>
        treeBlock 0 n (fun a =>
          dagForceWord (state.2.1.getD a 0) (fun x =>
            dagForceWord (1 <<< (256 * a)) (fun aBit =>
              let xs := tags.getD a (0, 0)
              dagForceWord (dagSignalContrast false full xs) (fun xC =>
                treeBlock (a + 1) (n - (a + 1)) (fun b =>
                  dagForceWord (state.2.1.getD b 0) (fun y =>
                    dagForceWord (1 <<< (256 * b)) (fun bBit =>
                      let ys := tags.getD b (0, 0)
                      dagForceWord (dagSignalContrast false full ys) (fun yC =>
                        treeBlock 0 4 (fun op =>
                          dagForceWord (normBinOp4Fast mask op x y) (fun out =>
                            if Nat.beq out 0 || Nat.beq out mask || memB state.2.1 out then true else
                            dagForceWord (binOp4 full op xs.1 ys.1) (fun up =>
                              dagForceWord (binOp4 full op xs.2 ys.2) (fun down =>
                                dagForceWord (dagSignalContrast false full (up, down)) (fun outC =>
                                  treeBlock 0 4 (fun keep =>
                                    let ka := keep.testBit 0
                                    let kb := keep.testBit 1
                                    let nAfter := n - (if ka then 0 else 1) - (if kb then 0 else 1) + 1
                                    if Nat.blt state.1 nAfter then true
                                    else if skF sample full normal xC yC outC packed marks aBit bBit out ka kb then true
                                    else match dagDirectChildFast mask state a b op keep x y out with
                                    | none => true
                                    | some (fuel, ws, history) => dagForceWords ws (fun forced =>
                                      let child := (fuel, forced, history)
                                      let token := gateTokenBin a b op keep
                                      reference token child || dagLocalFast mask goal ngoal negGoal cut child))))))))))))))))))))))
theorem dagCheckChildrenFastEq (mask goal : Word) (cut : CutCheck)
    (reference : Nat → RowState → Bool) (state : RowState) (sample : DagSample) (tags : List DagSignals) :
    dagCheckChildrenFast mask goal cut reference state sample tags =
      dagCheckChildrenBin mask goal cut reference state sample tags := by
  simp only [dagCheckChildrenFast, dagCheckChildrenBin, memBEq, natBeqEq, dagDirectChildFastEq, dagLocalFastEq, skFEq]
def dagCheckNodeFast (mask goal : Word) (nodeBounds : Nat → List Bound)
    (count : Nat) (states : Nat → Option RowState) (moves : Array WordMove) (linkList : DagLinkList)
    (sample : DagSample) (tags : Nat → List DagSignals) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) =>
    dagForceWord goal (fun goal' =>
      dagFilterForceBoundsBin goal' (nodeBounds i) (fun activeBounds =>
        dagForceLinkList (linkList (i + 1)) (fun nlinks =>
          dagForceWords ws (fun forced =>
            dagStateOK mask forced && dagCheckChildrenFast mask goal' (knownClosesFast activeBounds)
              (dagRefBin mask count states moves (fun _ tok => dagFindLink nlinks tok) 0)
              (fuel, forced, history) sample (tags i)))))
theorem dagCheckNodeFastEq (mask goal : Word) (nodeBounds : Nat → List Bound)
    (count : Nat) (states : Nat → Option RowState) (moves : Array WordMove) (linkList : DagLinkList)
    (sample : DagSample) (tags : Nat → List DagSignals) :
    dagCheckNodeFast mask goal nodeBounds count states moves linkList sample tags =
      dagCheckNodeBin mask goal nodeBounds count states moves linkList sample tags := by
  funext i
  simp only [dagCheckNodeFast, dagCheckNodeBin, dagCheckChildrenFastEq, knownClosesFastEq]

end PEqualNP.Outside.L_meta_51974.Contraction

namespace PEqualNP.Outside.L_meta_51974.Cert
open PEqualNP.Outside.L_meta_51974.Contraction

def qS0 : WordMoveStep := ([(0x9999999999999999999999999999999999999999999999999999999999999999, 0), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0x4444444444444444444444444444444444444444444444444444444444444444, 1)])
def qS1 : WordMoveStep := ([(0xffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffff, 0), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xffff000000000000ffff000000000000ffff000000000000ffff00000000, 16)])
def qS2 : WordMoveStep := ([(0xff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ff, 0), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff0000, 8)])
def qS3 : WordMoveStep := ([(0xffffffffffffffff00000000000000000000000000000000ffffffffffffffff, 0), (0xffffffffffffffff0000000000000000, 64)], [(0xffffffffffffffff00000000000000000000000000000000, 64)])
def qS4 : WordMoveStep := ([(0xaa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55, 0), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0x5500550055005500550055005500550055005500550055005500550055005500, 7)])
def qS5 : WordMoveStep := ([(0xcc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33, 0), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0x3300330033003300330033003300330033003300330033003300330033003300, 6)])
def qS6 : WordMoveStep := ([(0xf00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00f, 0), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f00, 4)])
def qS7 : WordMoveStep := ([(0xffff0000ffff00000000ffff0000ffffffff0000ffff00000000ffff0000ffff, 0), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000000000000000, 48)])
def qS8 : WordMoveStep := ([(0xffffffff0000000000000000ffffffffffffffff0000000000000000ffffffff, 0), (0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xffffffff000000000000000000000000ffffffff0000000000000000, 32)])
def qS9 : WordMoveStep := ([(0xaaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555, 0), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0x5555000055550000555500005555000055550000555500005555000055550000, 15)])
def qS10 : WordMoveStep := ([(0xcccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333, 0), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0x3333000033330000333300003333000033330000333300003333000033330000, 14)])
def qS11 : WordMoveStep := ([(0xf0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0f, 0), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0000, 12)])
def qS12 : WordMoveStep := ([], [(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 8)])
def qS13 : WordMoveStep := ([(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 0)], [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00, 8)])
def qS14 : WordMoveStep := ([(0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3, 0), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0x3030303030303030303030303030303030303030303030303030303030303030, 2)])
def qS15 : WordMoveStep := ([(0xff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ff, 0), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00000000, 24)])
def qS16 : WordMoveStep := ([(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff, 0)], [(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000, 32)])
def qS17 : WordMoveStep := ([(0x3333333333333333333333333333333333333333333333333333333333333333, 0)], [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc, 2)])
def qS18 : WordMoveStep := ([(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff, 0)], [(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000, 16)])
def qS19 : WordMoveStep := ([(0xffffffffffffffffffffffffffffffff, 0)], [(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000, 128)])
def qS20 : WordMoveStep := ([(0x3333333333333333333333333333333333333333333333333333333333333333, 2)], [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc, 2)])
def qS21 : WordMoveStep := ([(0xffffffffffffffff0000000000000000ffffffffffffffff, 0)], [(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000, 64)])
def qS22 : WordMoveStep := ([(0x5555555555555555555555555555555555555555555555555555555555555555, 1)], [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 1)])
def qS23 : WordMoveStep := ([(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00, 0), (0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 32)], [])
def qS24 : WordMoveStep := ([(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 8)], [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00, 8)])
def qS25 : WordMoveStep := ([(0xcccccccc33333333cccccccc33333333cccccccc33333333cccccccc33333333, 0), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0x3333333300000000333333330000000033333333000000003333333300000000, 30)])
def qS26 : WordMoveStep := ([(0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0f, 0), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f00000000, 28)])
def qS27 : WordMoveStep := ([(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff, 32)], [(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000, 32)])
def qS28 : WordMoveStep := ([(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff, 16)], [(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000, 16)])
def qS29 : WordMoveStep := ([(0xffff0000ffff0000ffff0000ffff00000000ffff0000ffff0000ffff0000ffff, 0), (0xffff0000ffff0000ffff0000ffff0000, 112)], [(0xffff0000ffff0000ffff0000ffff00000000000000000000000000000000, 112)])
def qS30 : WordMoveStep := ([(0xaaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555, 0), (0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa, 63)], [(0x5555555555555555000000000000000055555555555555550000000000000000, 63)])
def qS31 : WordMoveStep := ([(0xffffffff00000000ffffffff0000000000000000ffffffff00000000ffffffff, 0), (0xffffffff00000000ffffffff00000000, 96)], [(0xffffffff00000000ffffffff00000000000000000000000000000000, 96)])
def qS32 : WordMoveStep := ([(0xaaaaaaaa55555555aaaaaaaa55555555aaaaaaaa55555555aaaaaaaa55555555, 0), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0x5555555500000000555555550000000055555555000000005555555500000000, 31)])
def qS33 : WordMoveStep := ([(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0), (0x5555555555555555555555555555555555555555555555555555555555555555, 64)], [])
def qS34 : WordMoveStep := ([(0xcccccccccccccccc3333333333333333cccccccccccccccc3333333333333333, 0), (0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)], [(0x3333333333333333000000000000000033333333333333330000000000000000, 62)])
def qS35 : WordMoveStep := ([(0xf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f, 0), (0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)], [(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0000000000000000, 60)])
def qS36 : WordMoveStep := ([(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa55555555555555555555555555555555, 0), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 127)], [(0x5555555555555555555555555555555500000000000000000000000000000000, 127)])
def qS37 : WordMoveStep := ([(0x3333333333333333333333333333333333333333333333333333333333333333, 0), (0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc, 8)], [])
def qBase : List Word := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000, 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]
def qGoal : Word := 0xffffffffffffffffffffffffffffffeefffffffffffffefefffefffceeeeaa00
def q0M : Word := 0x300030000000000030003
abbrev q0G : Word := qGoal &&& q0M
abbrev q0W : List Word := projectDAGStock q0M qBase [0, 4, 6]
def q0F : Bound := (q0M, q0W, 4, q0G)
def q0E := unpackWitnesses q0W [33344, 303168, 565264]
abbrev q0N : List Word := normStock q0M q0W
def q0C : List Bound := []
def q0S : DagSample := (0x80448041009040211201402050, 6)
def q0L : DagLinkList := dagExtractLinks 0x9 0x7 2 1 3 1 1
def q0D : Forest := fun i => decodeNode 1 4 0xe i
def q0T := dagTraceTagsBin q0M 6 (dagTagBases q0N 0x3624 0x337ad 6) 3 q0D
def q0St := dagTraceBin q0M q0N 3 q0D
def q0Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q0A : DagMovesOK q0M q0G 256 q0Mv := dagMovesOfCheck (by decide +kernel)
def q0NB : Nat → List Bound := dagNodeBounds q0C.toArray 0x0 0x0 2 1 1
def q0Ck := dagCheckNodeFast q0M q0G q0NB 1 q0St q0Mv q0L q0S q0T
def q0RA (token : Nat) : Bool :=
  let s := rootState q0N 3 token
  !dagAllowedRootBin q0M q0E s.2.1 || dagLocalBin q0M q0G (dagKnownClosesBin q0G q0C) s ||
  dagRefBin q0M 1 q0St q0Mv (fun p tok => dagFindLink (q0L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q0RB0 : treeBlock 0 8 q0RA = true := by decide +kernel
theorem q0R : dagCheckRootsBin q0M q0G (dagKnownClosesBin q0G q0C) q0E (dagRefBin q0M 1 q0St q0Mv (fun p tok => dagFindLink (q0L p) tok) 0) q0N 3 = true := q0RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q0B0 : treeBlock 0 1 q0Ck = true := by decide +kernel
theorem q0Bf : treeBlock 0 1 q0Ck = true := q0B0
theorem q0Bk : treeBlock 0 1 (dagCheckNodeBin q0M q0G q0NB 1 q0St q0Mv q0L q0S q0T) = true := by
  rw [← dagCheckNodeFastEq]
  exact q0Bf
theorem q0K : KnownBin q0C := (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q0Bin : BinLower q0M q0W q0G 4 := by
  apply lowerDagBin _ _ _ _ q0A _ _ _ q0K _ (fun _ b hb => dagNodeBounds_mem b hb) q0R q0Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q0C.all (fun b => q0M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q1M : Word := 0xf00000f00
abbrev q1G : Word := qGoal &&& q1M
abbrev q1W : List Word := projectDAGStock q1M qBase [0, 1, 3]
def q1F : Bound := (q1M, q1W, 3, q1G)
def q1E := unpackWitnesses q1W [5642, 280097, 541706]
abbrev q1N : List Word := normStock q1M q1W
def q1C : List Bound := []
def q1S : DagSample := (0x1009100881409108241422, 5)
def q1L : DagLinkList := dagExtractLinks 0x9 0x7 2 1 3 1 1
def q1D : Forest := fun i => decodeNode 1 4 0xe i
def q1T := dagTraceTagsBin q1M 5 (dagTagBases q1N 0x26d6 0x7755 5) 2 q1D
def q1St := dagTraceBin q1M q1N 2 q1D
def q1Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1A : DagMovesOK q1M q1G 256 q1Mv := dagMovesOfCheck (by decide +kernel)
def q1NB : Nat → List Bound := dagNodeBounds q1C.toArray 0x0 0x0 2 1 1
def q1Ck := dagCheckNodeFast q1M q1G q1NB 1 q1St q1Mv q1L q1S q1T
def q1RA (token : Nat) : Bool :=
  let s := rootState q1N 2 token
  !dagAllowedRootBin q1M q1E s.2.1 || dagLocalBin q1M q1G (dagKnownClosesBin q1G q1C) s ||
  dagRefBin q1M 1 q1St q1Mv (fun p tok => dagFindLink (q1L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1RB0 : treeBlock 0 8 q1RA = true := by decide +kernel
theorem q1R : dagCheckRootsBin q1M q1G (dagKnownClosesBin q1G q1C) q1E (dagRefBin q1M 1 q1St q1Mv (fun p tok => dagFindLink (q1L p) tok) 0) q1N 2 = true := q1RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1B0 : treeBlock 0 1 q1Ck = true := by decide +kernel
theorem q1Bf : treeBlock 0 1 q1Ck = true := q1B0
theorem q1Bk : treeBlock 0 1 (dagCheckNodeBin q1M q1G q1NB 1 q1St q1Mv q1L q1S q1T) = true := by
  rw [← dagCheckNodeFastEq]
  exact q1Bf
theorem q1K : KnownBin q1C := (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1Bin : BinLower q1M q1W q1G 3 := by
  apply lowerDagBin _ _ _ _ q1A _ _ _ q1K _ (fun _ b hb => dagNodeBounds_mem b hb) q1R q1Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q1C.all (fun b => q1M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q2M : Word := 0x5000000050000000500000005
abbrev q2G : Word := qGoal &&& q2M
abbrev q2W : List Word := projectDAGStock q2M qBase [1, 5, 6]
def q2F : Bound := (q2M, q2W, 4, q2G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2Bin : BinLower q2M q2W q2G 4 := dagShiftLowerBin (width := 256) [qS0, qS1] q0Bin (by decide +kernel)
def q3M : Word := 0x30300000000000000000000000000000303
abbrev q3G : Word := qGoal &&& q3M
abbrev q3W : List Word := projectDAGStock q3M qBase [0, 3, 7]
def q3F : Bound := (q3M, q3W, 4, q3G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3Bin : BinLower q3M q3W q3G 4 := dagShiftLowerBin (width := 256) [qS2, qS3] q0Bin (by decide +kernel)
def q4M : Word := 0x3000300000000000000000000000000030003
abbrev q4G : Word := qGoal &&& q4M
abbrev q4W : List Word := projectDAGStock q4M qBase [0, 4, 7]
def q4F : Bound := (q4M, q4W, 4, q4G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4Bin : BinLower q4M q4W q4G 4 := dagShiftLowerBin (width := 256) [qS3] q0Bin (by decide +kernel)
def q5M : Word := 0x5000500000000000000000000000000050005
abbrev q5G : Word := qGoal &&& q5M
abbrev q5W : List Word := projectDAGStock q5M qBase [1, 4, 7]
def q5F : Bound := (q5M, q5W, 4, q5G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5Bin : BinLower q5M q5W q5G 4 := dagShiftLowerBin (width := 256) [qS0, qS3] q0Bin (by decide +kernel)
def q6M : Word := 0x50000000500000000000000000000000500000005
abbrev q6G : Word := qGoal &&& q6M
abbrev q6W : List Word := projectDAGStock q6M qBase [1, 5, 7]
def q6F : Bound := (q6M, q6W, 4, q6G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6Bin : BinLower q6M q6W q6G 4 := dagShiftLowerBin (width := 256) [qS0, qS1, qS3] q0Bin (by decide +kernel)
def q7M : Word := 0x1010000010100000000000000000000010100000101
abbrev q7G : Word := qGoal &&& q7M
abbrev q7W : List Word := projectDAGStock q7M qBase [3, 5, 7]
def q7F : Bound := (q7M, q7W, 4, q7G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7Bin : BinLower q7M q7W q7G 4 := dagShiftLowerBin (width := 256) [qS4, qS5, qS6, qS1, qS3] q0Bin (by decide +kernel)
def q8M : Word := 0x3000000000000000300000000000000030000000000000003
abbrev q8G : Word := qGoal &&& q8M
abbrev q8W : List Word := projectDAGStock q8M qBase [0, 6, 7]
def q8F : Bound := (q8M, q8W, 4, q8G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8Bin : BinLower q8M q8W q8G 4 := dagShiftLowerBin (width := 256) [qS7, qS8, qS3] q0Bin (by decide +kernel)
def q9M : Word := 0x5000000000000000500000000000000050000000000000005
abbrev q9G : Word := qGoal &&& q9M
abbrev q9W : List Word := projectDAGStock q9M qBase [1, 6, 7]
def q9F : Bound := (q9M, q9W, 4, q9G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9Bin : BinLower q9M q9W q9G 4 := dagShiftLowerBin (width := 256) [qS0, qS7, qS8, qS3] q0Bin (by decide +kernel)
def q10M : Word := 0x10001000000000001000100000000000100010000000000010001
abbrev q10G : Word := qGoal &&& q10M
abbrev q10W : List Word := projectDAGStock q10M qBase [4, 6, 7]
def q10F : Bound := (q10M, q10W, 4, q10G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10Bin : BinLower q10M q10W q10G 4 := dagShiftLowerBin (width := 256) [qS9, qS10, qS11, qS2, qS7, qS8, qS3] q0Bin (by decide +kernel)
def q11M : Word := 0x50005000000000005000500
abbrev q11G : Word := qGoal &&& q11M
abbrev q11W : List Word := projectDAGStock q11M qBase [1, 4, 6]
def q11F : Bound := (q11M, q11W, 4, q11G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q11Bin : BinLower q11M q11W q11G 4 := dagShiftLowerBin (width := 256) [qS12, qS0] q0Bin (by decide +kernel)
def q12M : Word := 0xc030c03
abbrev q12G : Word := qGoal &&& q12M
abbrev q12W : List Word := projectDAGStock q12M qBase [0, 1, 4]
def q12F : Bound := (q12M, q12W, 4, q12G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q12Bin : BinLower q12M q12W q12G 4 := dagShiftLowerBin (width := 256) [qS13, qS14, qS6, qS15, qS1, qS8] q0Bin (by decide +kernel)
def q13M : Word := 0xa000a00050005
abbrev q13G : Word := qGoal &&& q13M
abbrev q13W : List Word := projectDAGStock q13M qBase [0, 1, 4]
def q13F : Bound := (q13M, q13W, 4, q13G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q13Bin : BinLower q13M q13W q13G 4 := dagShiftLowerBin (width := 256) [qS16, qS14, qS6, qS15, qS1, qS8] q0Bin (by decide +kernel)
def q14M : Word := 0x303000000000303
abbrev q14G : Word := qGoal &&& q14M
abbrev q14W : List Word := projectDAGStock q14M qBase [0, 3, 4]
def q14F : Bound := (q14M, q14W, 4, q14G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q14Bin : BinLower q14M q14W q14G 4 := dagShiftLowerBin (width := 256) [qS16, qS15, qS1, qS8] q0Bin (by decide +kernel)
def q15M : Word := 0x90900000909
abbrev q15G : Word := qGoal &&& q15M
abbrev q15W : List Word := projectDAGStock q15M qBase [0, 3, 5]
def q15F : Bound := (q15M, q15W, 4, q15G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q15Bin : BinLower q15M q15W q15G 4 := dagShiftLowerBin (width := 256) [qS17, qS2, qS8] q0Bin (by decide +kernel)
def q16M : Word := 0x500000505000005
abbrev q16G : Word := qGoal &&& q16M
abbrev q16W : List Word := projectDAGStock q16M qBase [1, 3, 5]
def q16F : Bound := (q16M, q16W, 4, q16G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q16Bin : BinLower q16M q16W q16G 4 := dagShiftLowerBin (width := 256) [qS18, qS0, qS2, qS8] q0Bin (by decide +kernel)
def q17M : Word := 0xc030000000000000c03
abbrev q17G : Word := qGoal &&& q17M
abbrev q17W : List Word := projectDAGStock q17M qBase [0, 1, 6]
def q17F : Bound := (q17M, q17W, 4, q17G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q17Bin : BinLower q17M q17W q17G 4 := dagShiftLowerBin (width := 256) [qS13, qS14, qS6, qS2] q0Bin (by decide +kernel)
def q18M : Word := 0x40104010000000004010401
abbrev q18G : Word := qGoal &&& q18M
abbrev q18W : List Word := projectDAGStock q18M qBase [1, 4, 6]
def q18F : Bound := (q18M, q18W, 4, q18G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q18Bin : BinLower q18M q18W q18G 4 := dagShiftLowerBin (width := 256) [qS13, qS0] q0Bin (by decide +kernel)
def q19M : Word := 0x1000001010000010100000101000001
abbrev q19G : Word := qGoal &&& q19M
abbrev q19W : List Word := projectDAGStock q19M qBase [3, 5, 6]
def q19F : Bound := (q19M, q19W, 4, q19G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q19Bin : BinLower q19M q19W q19G 4 := dagShiftLowerBin (width := 256) [qS18, qS4, qS5, qS6, qS1] q0Bin (by decide +kernel)
def q20M : Word := 0xc0300000000000000000000000000000c03
abbrev q20G : Word := qGoal &&& q20M
abbrev q20W : List Word := projectDAGStock q20M qBase [0, 1, 7]
def q20F : Bound := (q20M, q20W, 4, q20G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q20Bin : BinLower q20M q20W q20G 4 := dagShiftLowerBin (width := 256) [qS13, qS14, qS6, qS2, qS3] q0Bin (by decide +kernel)
def q21M : Word := 0xa0000000500000000000000000000000a00000005
abbrev q21G : Word := qGoal &&& q21M
abbrev q21W : List Word := projectDAGStock q21M qBase [0, 1, 7]
def q21F : Bound := (q21M, q21W, 4, q21G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q21Bin : BinLower q21M q21W q21G 4 := dagShiftLowerBin (width := 256) [qS16, qS14, qS6, qS2, qS3] q0Bin (by decide +kernel)
def q22M : Word := 0x500000500000000000000000000000005000005
abbrev q22G : Word := qGoal &&& q22M
abbrev q22W : List Word := projectDAGStock q22M qBase [1, 3, 7]
def q22F : Bound := (q22M, q22W, 4, q22G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q22Bin : BinLower q22M q22W q22G 4 := dagShiftLowerBin (width := 256) [qS18, qS0, qS2, qS3] q0Bin (by decide +kernel)
def q23M : Word := 0x401040100000000000000000000000004010401
abbrev q23G : Word := qGoal &&& q23M
abbrev q23W : List Word := projectDAGStock q23M qBase [1, 4, 7]
def q23F : Bound := (q23M, q23W, 4, q23G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q23Bin : BinLower q23M q23W q23G 4 := dagShiftLowerBin (width := 256) [qS13, qS0, qS3] q0Bin (by decide +kernel)
def q24M : Word := 0x401000000000000040100000000000004010000000000000401
abbrev q24G : Word := qGoal &&& q24M
abbrev q24W : List Word := projectDAGStock q24M qBase [1, 6, 7]
def q24F : Bound := (q24M, q24W, 4, q24G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q24Bin : BinLower q24M q24W q24G 4 := dagShiftLowerBin (width := 256) [qS13, qS0, qS7, qS8, qS3] q0Bin (by decide +kernel)
def q25M : Word := 0x30300000000000000000000000000000c0c
abbrev q25G : Word := qGoal &&& q25M
abbrev q25W : List Word := projectDAGStock q25M qBase [0, 1, 3]
def q25F : Bound := (q25M, q25W, 4, q25G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q25Bin : BinLower q25M q25W q25G 4 := dagShiftLowerBin (width := 256) [qS19, qS20, qS14, qS11, qS15, qS8] q0Bin (by decide +kernel)
def q26M : Word := 0x5050000000000000a0a
abbrev q26G : Word := qGoal &&& q26M
abbrev q26W : List Word := projectDAGStock q26M qBase [0, 1, 3]
def q26F : Bound := (q26M, q26W, 3, q26G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q26Bin : BinLower q26M q26W q26G 3 := dagShiftLowerBin (width := 256) [qS21, qS22, qS0, qS5, qS23] q1Bin (by decide +kernel)
def q27M : Word := 0x5000500000000000000000000000005000500
abbrev q27G : Word := qGoal &&& q27M
abbrev q27W : List Word := projectDAGStock q27M qBase [1, 3, 4]
def q27F : Bound := (q27M, q27W, 4, q27G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q27Bin : BinLower q27M q27W q27G 4 := dagShiftLowerBin (width := 256) [qS19, qS24, qS0, qS15, qS1, qS8] q0Bin (by decide +kernel)
def q28M : Word := 0x5000000050000000a0000000a
abbrev q28G : Word := qGoal &&& q28M
abbrev q28W : List Word := projectDAGStock q28M qBase [0, 1, 5]
def q28F : Bound := (q28M, q28W, 4, q28G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q28Bin : BinLower q28M q28W q28G 4 := dagShiftLowerBin (width := 256) [qS21, qS22, qS14, qS6, qS2, qS8] q0Bin (by decide +kernel)
def q29M : Word := 0x50000000500000000000000000000000a0000000a
abbrev q29G : Word := qGoal &&& q29M
abbrev q29W : List Word := projectDAGStock q29M qBase [0, 1, 5]
def q29F : Bound := (q29M, q29W, 4, q29G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29Bin : BinLower q29M q29W q29G 4 := dagShiftLowerBin (width := 256) [qS19, qS22, qS14, qS6, qS2, qS8] q0Bin (by decide +kernel)
def q30M : Word := 0x101000001010000020200000202
abbrev q30G : Word := qGoal &&& q30M
abbrev q30W : List Word := projectDAGStock q30M qBase [0, 3, 5]
def q30F : Bound := (q30M, q30W, 3, q30G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30Bin : BinLower q30M q30W q30G 3 := dagShiftLowerBin (width := 256) [qS21, qS4, qS25, qS26, qS1, qS23] q1Bin (by decide +kernel)
def q31M : Word := 0x3000300000000000000000003000300000000
abbrev q31G : Word := qGoal &&& q31M
abbrev q31W : List Word := projectDAGStock q31M qBase [0, 4, 5]
def q31F : Bound := (q31M, q31W, 4, q31G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q31Bin : BinLower q31M q31W q31G 4 := dagShiftLowerBin (width := 256) [qS19, qS27, qS8] q0Bin (by decide +kernel)
def q32M : Word := 0x1010000010100000000000000000101000001010000
abbrev q32G : Word := qGoal &&& q32M
abbrev q32W : List Word := projectDAGStock q32M qBase [3, 4, 5]
def q32F : Bound := (q32M, q32W, 4, q32G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q32Bin : BinLower q32M q32W q32G 4 := dagShiftLowerBin (width := 256) [qS19, qS28, qS4, qS5, qS6, qS8] q0Bin (by decide +kernel)
def q33M : Word := 0x30003000000000003000300000000000300030000000000030003
abbrev q33G : Word := qGoal &&& q33M
abbrev q33W : List Word := projectDAGStock q33M qBase [0, 4, 6, 7]
def q33F : Bound := (q33M, q33W, 7, q33G)
def q33E := unpackWitnesses q33W [66176, 336000, 622720, 884800]
abbrev q33N : List Word := normStock q33M q33W
def q33C : List Bound := [q4F, q0F, q8F, q10F]
def q33S : DagSample := (0x20104805008140201140204021140240209000a0402414030080c0, 12)
def q33L : DagLinkList := dagExtractLinks 0x884420300789e02c01 0x68300a098b2108641924442088648c13910210303e04065060cdca1999423620664408c08098000f 9 4 12 3 4
def q33D : Forest := fun i => decodeNode 3 15 0x10614131a19203e4064804c8078 i
def q33T := dagTraceTagsBin q33M 12 (dagTagBases q33N 0x63388f1f8f44 0xfb3cef3fef5d 12) 6 q33D
def q33St := dagTraceBin q33M q33N 6 q33D
def q33Mp0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 4, 5, 7, 6] 0 i.val)
def q33Mi0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 4, 5, 7, 6] 0 i.val)
def q33Mp1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 6, 5, 4, 7] 0 i.val)
def q33Mi1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 6, 5, 4, 7] 0 i.val)
def q33Mp2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 7, 5, 4, 6] 0 i.val)
def q33Mi2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 6, 5, 7, 4] 0 i.val)
def q33Mp3 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 1, 2, 3, 0, 5, 6, 7] 0 i.val)
def q33Mi3 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 1, 2, 3, 0, 5, 6, 7] 0 i.val)
def q33Mp4 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 1, 2, 3, 0, 5, 7, 6] 0 i.val)
def q33Mi4 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 1, 2, 3, 0, 5, 7, 6] 0 i.val)
def q33Mp5 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 1, 2, 3, 6, 5, 0, 7] 0 i.val)
def q33Mi5 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [6, 1, 2, 3, 0, 5, 4, 7] 0 i.val)
def q33Mp6 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 1, 2, 3, 7, 5, 0, 6] 0 i.val)
def q33Mi6 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [6, 1, 2, 3, 0, 5, 7, 4] 0 i.val)
def q33Mp7 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [6, 1, 2, 3, 7, 5, 0, 4] 0 i.val)
def q33Mi7 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [6, 1, 2, 3, 7, 5, 0, 4] 0 i.val)
def q33Mv := dagMoves ([([qS3], q33Mp0, q33Mi0), ([qS7], q33Mp1, q33Mi1), ([qS29, qS3], q33Mp2, q33Mi2), ([qS9], q33Mp3, q33Mi3), ([qS9, qS3], q33Mp4, q33Mi4), ([qS9, qS7], q33Mp5, q33Mi5), ([qS9, qS29, qS3], q33Mp6, q33Mi6), ([qS30, qS29], q33Mp7, q33Mi7)] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q33A : DagMovesOK q33M q33G 256 q33Mv := dagMovesOfCheck (by decide +kernel)
def q33NB : Nat → List Bound := dagNodeBounds q33C.toArray 0x16ac4a9105204 0x63e1e1 7 3 2
def q33Ck := dagCheckNodeFast q33M q33G q33NB 7 q33St q33Mv q33L q33S q33T
def q33RA (token : Nat) : Bool :=
  let s := rootState q33N 6 token
  !dagAllowedRootBin q33M q33E s.2.1 || dagLocalBin q33M q33G (dagKnownClosesBin q33G q33C) s ||
  dagRefBin q33M 7 q33St q33Mv (fun p tok => dagFindLink (q33L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q33RB0 : treeBlock 0 16 q33RA = true := by decide +kernel
theorem q33R : dagCheckRootsBin q33M q33G (dagKnownClosesBin q33G q33C) q33E (dagRefBin q33M 7 q33St q33Mv (fun p tok => dagFindLink (q33L p) tok) 0) q33N 6 = true := q33RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q33B0 : treeBlock 0 7 q33Ck = true := by decide +kernel
theorem q33Bf : treeBlock 0 7 q33Ck = true := q33B0
theorem q33Bk : treeBlock 0 7 (dagCheckNodeBin q33M q33G q33NB 7 q33St q33Mv q33L q33S q33T) = true := by
  rw [← dagCheckNodeFastEq]
  exact q33Bf
theorem q33K : KnownBin q33C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q10Bin) q8Bin) q0Bin) q4Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q33Bin : BinLower q33M q33W q33G 7 := by
  apply lowerDagBin _ _ _ _ q33A _ _ _ q33K _ (fun _ b hb => dagNodeBounds_mem b hb) q33R q33Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q33C.all (fun b => q33M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q34M : Word := 0xf000f0f000f00
abbrev q34G : Word := qGoal &&& q34M
abbrev q34W : List Word := projectDAGStock q34M qBase [0, 1, 3, 4]
def q34F : Bound := (q34M, q34W, 5, q34G)
def q34E := unpackWitnesses q34W [25136, 287792, 541706, 811553]
abbrev q34N : List Word := normStock q34M q34W
def q34C : List Bound := [q1F]
def q34S : DagSample := (0x1088c140b050241009180c4301a10088142210824141a108c44219, 12)
def q34L : DagLinkList := dagExtractLinks 0x9 0xf 2 1 4 1 1
def q34D : Forest := fun i => decodeNode 1 5 0x1e i
def q34T := dagTraceTagsBin q34M 12 (dagTagBases q34N 0x7438bf3874d 0x7f49ebf3f754 12) 4 q34D
def q34St := dagTraceBin q34M q34N 4 q34D
def q34Mv := dagMoves ([] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q34A : DagMovesOK q34M q34G 256 q34Mv := dagMovesOfCheck (by decide +kernel)
def q34NB : Nat → List Bound := dagNodeBounds q34C.toArray 0x1 0x0 2 1 1
def q34Ck := dagCheckNodeFast q34M q34G q34NB 1 q34St q34Mv q34L q34S q34T
def q34RA (token : Nat) : Bool :=
  let s := rootState q34N 4 token
  !dagAllowedRootBin q34M q34E s.2.1 || dagLocalBin q34M q34G (dagKnownClosesBin q34G q34C) s ||
  dagRefBin q34M 1 q34St q34Mv (fun p tok => dagFindLink (q34L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q34RB0 : treeBlock 0 16 q34RA = true := by decide +kernel
theorem q34R : dagCheckRootsBin q34M q34G (dagKnownClosesBin q34G q34C) q34E (dagRefBin q34M 1 q34St q34Mv (fun p tok => dagFindLink (q34L p) tok) 0) q34N 4 = true := q34RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q34B0 : treeBlock 0 1 q34Ck = true := by decide +kernel
theorem q34Bf : treeBlock 0 1 q34Ck = true := q34B0
theorem q34Bk : treeBlock 0 1 (dagCheckNodeBin q34M q34G q34NB 1 q34St q34Mv q34L q34S q34T) = true := by
  rw [← dagCheckNodeFastEq]
  exact q34Bf
theorem q34K : KnownBin q34C := (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q1Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q34Bin : BinLower q34M q34W q34G 5 := by
  apply lowerDagBin _ _ _ _ q34A _ _ _ q34K _ (fun _ b hb => dagNodeBounds_mem b hb) q34R q34Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q34C.all (fun b => q34M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q35M : Word := 0x5050000050500000a0a00000a0a
abbrev q35G : Word := qGoal &&& q35M
abbrev q35W : List Word := projectDAGStock q35M qBase [0, 1, 3, 5]
def q35F : Bound := (q35M, q35W, 6, q35G)
def q35E := unpackWitnesses q35W [49185, 300104, 545313, 839752]
abbrev q35N : List Word := normStock q35M q35W
def q35C : List Bound := [q28F, q26F, q30F]
def q35S : DagSample := (0x98090290182c904a018249068108a442091088c80420190802090188c9009201804260, 16)
def q35L : DagLinkList := dagExtractLinks 0x8888888179785c4a3a0e01 0x483c4820bc3eb4323c2e3422443c38303430284c2433903f88331821101f0813000f 8 3 11 4 1
def q35D : Forest := fun i => decodeNode 4 15 0x10343c306070c082614331042207c409880f0 i
def q35T := dagTraceTagsBin q35M 16 (dagTagBases q35N 0xcf1780eb39746b9c 0xd7d7abfbfc7eabb9 16) 5 q35D
def q35St := dagTraceBin q35M q35N 5 q35D
def q35Mp0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 5, 2, 3, 4, 1, 6, 7] 0 i.val)
def q35Mi0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 5, 2, 3, 4, 1, 6, 7] 0 i.val)
def q35Mv := dagMoves ([([qS25], q35Mp0, q35Mi0)] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35A : DagMovesOK q35M q35G 256 q35Mv := dagMovesOfCheck (by decide +kernel)
def q35NB : Nat → List Bound := dagNodeBounds q35C.toArray 0x39ce7399ac5a3 0x10a4 5 2 2
def q35Ck := dagCheckNodeFast q35M q35G q35NB 10 q35St q35Mv q35L q35S q35T
def q35RA (token : Nat) : Bool :=
  let s := rootState q35N 5 token
  !dagAllowedRootBin q35M q35E s.2.1 || dagLocalBin q35M q35G (dagKnownClosesBin q35G q35C) s ||
  dagRefBin q35M 10 q35St q35Mv (fun p tok => dagFindLink (q35L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35RB0 : treeBlock 0 16 q35RA = true := by decide +kernel
theorem q35R : dagCheckRootsBin q35M q35G (dagKnownClosesBin q35G q35C) q35E (dagRefBin q35M 10 q35St q35Mv (fun p tok => dagFindLink (q35L p) tok) 0) q35N 5 = true := q35RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35B0 : treeBlock 0 10 q35Ck = true := by decide +kernel
theorem q35Bf : treeBlock 0 10 q35Ck = true := q35B0
theorem q35Bk : treeBlock 0 10 (dagCheckNodeBin q35M q35G q35NB 10 q35St q35Mv q35L q35S q35T) = true := by
  rw [← dagCheckNodeFastEq]
  exact q35Bf
theorem q35K : KnownBin q35C := (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q30Bin) q26Bin) q28Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35Bin : BinLower q35M q35W q35G 6 := by
  apply lowerDagBin _ _ _ _ q35A _ _ _ q35K _ (fun _ b hb => dagNodeBounds_mem b hb) q35R q35Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q35C.all (fun b => q35M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q36M : Word := 0x50005000000000005000500000000000500050000000000050005
abbrev q36G : Word := qGoal &&& q36M
abbrev q36W : List Word := projectDAGStock q36M qBase [1, 4, 6, 7]
def q36F : Bound := (q36M, q36W, 7, q36G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q36Bin : BinLower q36M q36W q36G 7 := dagShiftLowerBin (width := 256) [qS0] q33Bin (by decide +kernel)
def q37M : Word := 0x500000005000000050000000500000005000000050000000500000005
abbrev q37G : Word := qGoal &&& q37M
abbrev q37W : List Word := projectDAGStock q37M qBase [1, 5, 6, 7]
def q37F : Bound := (q37M, q37W, 7, q37G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q37Bin : BinLower q37M q37W q37G 7 := dagShiftLowerBin (width := 256) [qS0, qS1] q33Bin (by decide +kernel)
def q38M : Word := 0xc030c03000000000c030c03
abbrev q38G : Word := qGoal &&& q38M
abbrev q38W : List Word := projectDAGStock q38M qBase [0, 1, 4, 6]
def q38F : Bound := (q38M, q38W, 7, q38G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q38Bin : BinLower q38M q38W q38G 7 := dagShiftLowerBin (width := 256) [qS13, qS14, qS6, qS15, qS1, qS31, qS3] q33Bin (by decide +kernel)
def q39M : Word := 0xa000a00050005000a000a00050005
abbrev q39G : Word := qGoal &&& q39M
abbrev q39W : List Word := projectDAGStock q39M qBase [0, 1, 4, 6]
def q39F : Bound := (q39M, q39W, 7, q39G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q39Bin : BinLower q39M q39W q39G 7 := dagShiftLowerBin (width := 256) [qS16, qS14, qS6, qS15, qS1, qS31, qS3] q33Bin (by decide +kernel)
def q40M : Word := 0x5000005050000050500000505000005
abbrev q40G : Word := qGoal &&& q40M
abbrev q40W : List Word := projectDAGStock q40M qBase [1, 3, 5, 6]
def q40F : Bound := (q40M, q40W, 7, q40G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q40Bin : BinLower q40M q40W q40G 7 := dagShiftLowerBin (width := 256) [qS18, qS0, qS2, qS31, qS3] q33Bin (by decide +kernel)
def q41M : Word := 0xc030c030000000000000000000000000c030c03
abbrev q41G : Word := qGoal &&& q41M
abbrev q41W : List Word := projectDAGStock q41M qBase [0, 1, 4, 7]
def q41F : Bound := (q41M, q41W, 7, q41G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41Bin : BinLower q41M q41W q41G 7 := dagShiftLowerBin (width := 256) [qS13, qS14, qS6, qS15, qS1, qS8] q33Bin (by decide +kernel)
def q42M : Word := 0xa000a000500050000000000000000000a000a00050005
abbrev q42G : Word := qGoal &&& q42M
abbrev q42W : List Word := projectDAGStock q42M qBase [0, 1, 4, 7]
def q42F : Bound := (q42M, q42W, 7, q42G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q42Bin : BinLower q42M q42W q42G 7 := dagShiftLowerBin (width := 256) [qS16, qS14, qS6, qS15, qS1, qS8] q33Bin (by decide +kernel)
def q43M : Word := 0x30300000000030300000000000000000303000000000303
abbrev q43G : Word := qGoal &&& q43M
abbrev q43W : List Word := projectDAGStock q43M qBase [0, 3, 4, 7]
def q43F : Bound := (q43M, q43W, 7, q43G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q43Bin : BinLower q43M q43W q43G 7 := dagShiftLowerBin (width := 256) [qS16, qS15, qS1, qS8] q33Bin (by decide +kernel)
def q44M : Word := 0x9090000090900000000000000000000090900000909
abbrev q44G : Word := qGoal &&& q44M
abbrev q44W : List Word := projectDAGStock q44M qBase [0, 3, 5, 7]
def q44F : Bound := (q44M, q44W, 7, q44G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q44Bin : BinLower q44M q44W q44G 7 := dagShiftLowerBin (width := 256) [qS17, qS2, qS8] q33Bin (by decide +kernel)
def q45M : Word := 0x50000050500000500000000000000000500000505000005
abbrev q45G : Word := qGoal &&& q45M
abbrev q45W : List Word := projectDAGStock q45M qBase [1, 3, 5, 7]
def q45F : Bound := (q45M, q45W, 7, q45G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q45Bin : BinLower q45M q45W q45G 7 := dagShiftLowerBin (width := 256) [qS18, qS0, qS2, qS8] q33Bin (by decide +kernel)
def q46M : Word := 0xc030000000000000c030000000000000c030000000000000c03
abbrev q46G : Word := qGoal &&& q46M
abbrev q46W : List Word := projectDAGStock q46M qBase [0, 1, 6, 7]
def q46F : Bound := (q46M, q46W, 7, q46G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46Bin : BinLower q46M q46W q46G 7 := dagShiftLowerBin (width := 256) [qS13, qS14, qS6, qS2] q33Bin (by decide +kernel)
def q47M : Word := 0x4010401000000000401040100000000040104010000000004010401
abbrev q47G : Word := qGoal &&& q47M
abbrev q47W : List Word := projectDAGStock q47M qBase [1, 4, 6, 7]
def q47F : Bound := (q47M, q47W, 7, q47G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q47Bin : BinLower q47M q47W q47G 7 := dagShiftLowerBin (width := 256) [qS13, qS0] q33Bin (by decide +kernel)
def q48M : Word := 0x100000101000001010000010100000101000001010000010100000101000001
abbrev q48G : Word := qGoal &&& q48M
abbrev q48W : List Word := projectDAGStock q48M qBase [3, 5, 6, 7]
def q48F : Bound := (q48M, q48W, 7, q48G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q48Bin : BinLower q48M q48W q48G 7 := dagShiftLowerBin (width := 256) [qS18, qS4, qS5, qS6, qS1] q33Bin (by decide +kernel)
def q49M : Word := 0x30303030c0c0c0c
abbrev q49G : Word := qGoal &&& q49M
abbrev q49W : List Word := projectDAGStock q49M qBase [0, 1, 3, 4]
def q49F : Bound := (q49M, q49W, 5, q49G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q49Bin : BinLower q49M q49W q49G 5 := dagShiftLowerBin (width := 256) [qS16, qS20, qS4, qS10, qS2, qS23] q34Bin (by decide +kernel)
def q50M : Word := 0x3030c0c03030c0c
abbrev q50G : Word := qGoal &&& q50M
abbrev q50W : List Word := projectDAGStock q50M qBase [0, 1, 3, 5]
def q50F : Bound := (q50M, q50W, 5, q50G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q50Bin : BinLower q50M q50W q50G 5 := dagShiftLowerBin (width := 256) [qS18, qS20, qS25, qS15, qS1, qS23] q34Bin (by decide +kernel)
def q51M : Word := 0x5050a0a05050a0a
abbrev q51G : Word := qGoal &&& q51M
abbrev q51W : List Word := projectDAGStock q51M qBase [0, 1, 3, 5]
def q51F : Bound := (q51M, q51W, 5, q51G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q51Bin : BinLower q51M q51W q51G 5 := dagShiftLowerBin (width := 256) [qS18, qS22, qS0, qS5, qS1, qS23] q34Bin (by decide +kernel)
def q52M : Word := 0x50a050a050a050a
abbrev q52G : Word := qGoal &&& q52M
abbrev q52W : List Word := projectDAGStock q52M qBase [0, 1, 4, 5]
def q52F : Bound := (q52M, q52W, 5, q52G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q52Bin : BinLower q52M q52W q52G 5 := dagShiftLowerBin (width := 256) [qS13, qS9, qS25, qS2, qS1, qS23] q34Bin (by decide +kernel)
def q53M : Word := 0x30303030303030300000000
abbrev q53G : Word := qGoal &&& q53M
abbrev q53W : List Word := projectDAGStock q53M qBase [0, 3, 4, 5]
def q53F : Bound := (q53M, q53W, 6, q53G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q53Bin : BinLower q53M q53W q53G 6 := dagShiftLowerBin (width := 256) [qS21, qS32, qS25, qS26, qS1, qS33] q35Bin (by decide +kernel)
def q54M : Word := 0xf00000f000000000f00000f00
abbrev q54G : Word := qGoal &&& q54M
abbrev q54W : List Word := projectDAGStock q54M qBase [0, 1, 3, 6]
def q54F : Bound := (q54M, q54W, 6, q54G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q54Bin : BinLower q54M q54W q54G 6 := dagShiftLowerBin (width := 256) [qS16, qS4, qS8, qS33] q35Bin (by decide +kernel)
def q55M : Word := 0x30003030003000003000303000300
abbrev q55G : Word := qGoal &&& q55M
abbrev q55W : List Word := projectDAGStock q55M qBase [0, 3, 4, 6]
def q55F : Bound := (q55M, q55W, 5, q55G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q55Bin : BinLower q55M q55W q55G 5 := dagShiftLowerBin (width := 256) [qS16, qS34, qS35, qS8, qS23] q34Bin (by decide +kernel)
def q56M : Word := 0x50005000000000005000500000000050005000000000005000500
abbrev q56G : Word := qGoal &&& q56M
abbrev q56W : List Word := projectDAGStock q56M qBase [1, 3, 4, 6]
def q56F : Bound := (q56M, q56W, 7, q56G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q56Bin : BinLower q56M q56W q56G 7 := dagShiftLowerBin (width := 256) [qS19, qS24, qS0, qS15, qS1, qS31, qS3] q33Bin (by decide +kernel)
def q57M : Word := 0xf0f0f0f0f0f0f0f
abbrev q57G : Word := qGoal &&& q57M
abbrev q57W : List Word := projectDAGStock q57M qBase [0, 1, 3, 4, 5]
def q57F : Bound := (q57M, q57W, 7, q57G)
def q57E := unpackWitnesses q57W [25136, 287792, 553008, 811553, 1077272]
abbrev q57N : List Word := normStock q57M q57W
def q57C : List Bound := [q14F, q49F, q12F, q13F, q15F, q16F, q34F, q50F, q51F, q52F]
def q57S : DagSample := (0x1088c140b05024060b0c06806090506860380504810090188c6031180442012100880209100a00422008443038108c44211, 22)
def q57L : DagLinkList := dagExtractLinks 0x30341 0x9c433833542370431013001f 6 3 12 1 3
def q57D : Forest := fun i => decodeNode 2 14 0x13407c i
def q57T := dagTraceTagsBin q57M 22 (dagTagBases q57N 0x2e1b42559be02f9bf463c1fb349 0x1af7b4895fbe54ffbf6e3edfb95c 22) 6 q57D
def q57St := dagTraceBin q57M q57N 6 q57D
def q57Mp0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 5, 2, 4, 3, 1, 6, 7] 0 i.val)
def q57Mi0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 5, 2, 4, 3, 1, 6, 7] 0 i.val)
def q57Mp1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [1, 0, 2, 5, 4, 3, 6, 7] 0 i.val)
def q57Mi1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [1, 0, 2, 5, 4, 3, 6, 7] 0 i.val)
def q57Mp2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 3, 2, 1, 0, 5, 6, 7] 0 i.val)
def q57Mi2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 3, 2, 1, 0, 5, 6, 7] 0 i.val)
def q57Mp3 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 4, 2, 5, 0, 1, 6, 7] 0 i.val)
def q57Mi3 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 5, 2, 0, 1, 3, 6, 7] 0 i.val)
def q57Mv := dagMoves ([([qS25, qS2], q57Mp0, q57Mi0), ([qS0, qS15], q57Mp1, q57Mi1), ([qS9, qS5], q57Mp2, q57Mi2), ([qS4, qS10, qS15, qS1], q57Mp3, q57Mi3)] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q57A : DagMovesOK q57M q57G 256 q57Mv := dagMovesOfCheck (by decide +kernel)
def q57NB : Nat → List Bound := dagNodeBounds q57C.toArray 0xa20a 0x109876150342 8 4 4
def q57Ck := dagCheckNodeFast q57M q57G q57NB 2 q57St q57Mv q57L q57S q57T
def q57RA (token : Nat) : Bool :=
  let s := rootState q57N 6 token
  !dagAllowedRootBin q57M q57E s.2.1 || dagLocalBin q57M q57G (dagKnownClosesBin q57G q57C) s ||
  dagRefBin q57M 2 q57St q57Mv (fun p tok => dagFindLink (q57L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q57RB0 : treeBlock 0 32 q57RA = true := by decide +kernel
theorem q57R : dagCheckRootsBin q57M q57G (dagKnownClosesBin q57G q57C) q57E (dagRefBin q57M 2 q57St q57Mv (fun p tok => dagFindLink (q57L p) tok) 0) q57N 6 = true := q57RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q57B0 : treeBlock 0 2 q57Ck = true := by decide +kernel
theorem q57Bf : treeBlock 0 2 q57Ck = true := q57B0
theorem q57Bk : treeBlock 0 2 (dagCheckNodeBin q57M q57G q57NB 2 q57St q57Mv q57L q57S q57T) = true := by
  rw [← dagCheckNodeFastEq]
  exact q57Bf
theorem q57K : KnownBin q57C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q52Bin) q51Bin) q50Bin) q34Bin) q16Bin) q15Bin) q13Bin) q12Bin) q49Bin) q14Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q57Bin : BinLower q57M q57W q57G 7 := by
  apply lowerDagBin _ _ _ _ q57A _ _ _ q57K _ (fun _ b hb => dagNodeBounds_mem b hb) q57R q57Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q57C.all (fun b => q57M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q58M : Word := 0xc030c03000000000c030c03000000000c030c03000000000c030c03
abbrev q58G : Word := qGoal &&& q58M
abbrev q58W : List Word := projectDAGStock q58M qBase [0, 1, 4, 6, 7]
def q58F : Bound := (q58M, q58W, 10, q58G)
def q58E := unpackWitnesses q58W [66176, 332928, 598144, 884864, 1146944]
abbrev q58N : List Word := normStock q58M q58W
def q58C : List Bound := [q12F, q0F, q46F, q33F, q38F, q10F, q41F, q47F, q4F, q17F, q20F, q8F, q18F, q23F, q24F]
def q58S : DagSample := (0x530402c105144205105204024a0830020910530080902012c024b00a2c025100a4480512016900114006800110010400810806c001a00128008a0024000c00502c201a05068804120128144a2014020500804500810082d008a05228021140240209000a0402414030080c0, 48)
def q58L : DagLinkList := dagExtractLinks 0x90c090c090c090c090c090c090c090c090a190a090819080908090619060904190409040904090409040904090218fe28fe08fe08fe08fc18fa18fa08fa08f818f428f408f218f018f008f008ee18ee08ec18ea18e628e228e208e208e018e008e008e008de18de08dc18dc08dc08dc08dc08dc08da18d628d228d208d018ce18ce08ce08ce08ce08ce08ce08ce08ce08ce08ce08ce08ce08c648c608bc58b828aa78a058a0089848942890288a388a088a088a088628841880287a3870586c28682868086808680868086618622862086208566856084c58482840483c283c083c083a1830582c282a182a082a082a082a0828182808280828081c68144814080297fc37f827ee57ee07ee07e457d487c867bc67ac87a447a407929788578427840782177e277647703766576607660766076037565752274a474057365728771e571077100710070c270c070c07082708070806fe56fa26fa06f626f606f416ec46e826de56dc16d446d026ca36c056be16ba26ba06ba06ba06ba06ba06ba06ba06ba06ba06ba06ba06ba06ba06ba06b056a2769e2694568a567c7678267046700670066c266c066c06663660365e165e065e065e06545652165206520652064e264e064e064836423642064206420638562e562c162a1610d5fca5f065ea35d6a5ca65be65b455ae35a835a2359c359065865580357a3574355ad5543540a53a3520d50ca506350034fa34f434dad4c0d49b348e6488346ed454d43ad4153400a3f653ea63e433de33d833bed3aaa396a38e438263785364a35a5350534463386332332c33263320331a3314330e3308330232fc32e2d2cea2baa2b242a6629c5282d27a426e6264524ad22722187200c1dd21ce71b6c1859153912f210b20fc70e4c0c6f0b870a0c082f05f203b20172002a0001 0x744018029203005250703a290a03484200e908401d190600a421021444182a8a44c6d11080ca21100147220028e84c7d110600a32100146620028cc404510880fa22101d44220068a44005148800a2b1209446201288c400d110801a221001442200a88c40051188039a90e0d2a2100a7e04c6c30040f8fb14014122822424406c7886049981401432283e384201cc98840a1a1387244210a7c44e14cc8840a1013912102102830507c818800a02101121028061603004fd07009e913013c020322203004f80a009d810013d628322805004f18a009db101911028361245064240a009ca1405388280270c5004e98a009c31017224280272c4e04e1884f97a1393224210a6c04e04da0a009ba1001368282e6284014bc06009ab1419300281e648500cb08a0c90110052921806460506c0c080d87a141b0b418321e450642c860092014033441802684300ccd0a01972100133228025c4406c14860c8280c01010260e5a8406c29060296910190a21842100400cc5080395a0c010202e020405c3cb10a0796a10071f4180264450643c0a028401001314240e54830345c0b848600c1b1f4280e3e8404c11060c8f914051f220220843034340a008681001080181e544506c88880c860140f2b228026043004c109c0979139b222211a2604e3430084296b14012e620361a85004a5060c8511421266274240c426c9909cd9021085262270a40442049809c090010812c6284246c401c790600969141104220361a05004b20a1091b101b204282606830147c880787014052a6274246c4204a909cd91a1095152272a1e4423c5409c787810812b4240254830446c8b829110c07294280e3c8404c0d060294914051e220220643004a40a008f0100d030180202c443c9c8a01939080d27028024e0203ca08a06940140101426025085004948400943170127426024c4504c4084009321413102103a20050049509c98c1139310221223004e44400840924141b0342032064403c8d0a09852100d23228221444004900a019120c01222181e428500c8508069091401212200246c50048588078fa14011e4183a14450048e0a0090b1001204282616830640c0a00913138121621023e842444489c8851108d1d0271a080423c7e0a0090314011f6202616830742c8a008f31093124272616842444889c8859108d1c0271a060420c748a008e814011d8280238450240106818d91403172200236050045c08018b1100116020063445004680a048020e011b624023485c0c548a0189110011a8280232450046509c18c1138312221023004e044808408c0140117624022c85c04548a01889100116628022843004560a01889100112028022884e0c4c89c18891081130270222042044c0600891140111220121ec50242d880187a14030b42002080502439884188213830b421022044e042c88408281381030210a2085004408a0287b14090a620021e8500c29080c84014010f828021cc501435880185210010b228021ac420c3109c185210810c2270214442042409c084010850c4180218430142d8a0285310010b4280214840142506008490c2108628361085064208a0c8441405086200210840041c0880838170101026120c03c0c1805808300701060220a0a85004148a04823140304428020845004120a0281b140103428020405c03fc09847f00f02fe01601fc01c04080b8080813090001e060002c040003807f81500fe02a15d905913ee0a296631080fd427255e842730488465f90c00fc211195442013d809c26b81080f2018b4f803003ee0a2f54b1080fa4270d6084203e48a007c1109aa821801ee42a13d409c26e01080f662891dcc4903d588207a10f989202801e603203c98c0c4621800f103601aec5123b589206e3105a7c428058683261f08a006190c80f002e81de03e01d006427641440eb6283d7cc4203b909c076a1084ea02701d905103ad8a0965b1092e4427255c84213a409c07531440e9620a5ac83203a087c96a90c80e7630357a4300398078073b180eca21801ca03c3350860c5010a1aa001e01cc86003950a0d5021020cb82901c8c5e82b98a467191798c8029098c040038e0a506b31480e242f41aa852631c0a456531404c542801c205c1b5188015010f08a002601c3050131088045001020c98301d988606aa50a007021006c3418199846062a48a106011004c3218195e06002c00a0440810007401819be460037c88104590c00de82901bac5e03718a4d3ea149a8042030fa452620088006d81780b002901b404d0b6407806c80b00d800e41930606b050c0d5621406c14200d5883063048c0c5611404c12200958430035c0c0633014087e02000cc0300b590b0165a1006be41801ac458032c88025f10c0c9f03601aa05802b808043d80c02ca4280d7a8400351060069a1700d242601a083c0b4407806880b00d000e019e06c03380b80668130ccca30019905082bd8a076021800c942805808404a05060c5491804a922020ca43061f40c023e81000730180199052032d8bd057b148ec1429057e840032906435520c0cc822f315845232540bc63f014808d02088f804003258867632138ec5421b5548420b1907c162a0cc6aa419198c44e3314886c5511080c621f018a43312a88646490138c8c02198f8042024807c04600cc07c0190191052031d0bc75f11480c6220192205e31ec0a4062b1402bd620018843c83018c0260b1420ab620358086003050a0d55a1000bc418098646012b08a083291000c303001580503194080d6041440c26280980c426ad909cd55a109e8f418a500830423c8a2e4011404b6227095644202d409c05481080c18290180c5202fd88005f2179aab429017a8311aa106084c9179081229096644112a88807498178e7d0290178c434a5d09c947210d2804210d6883e1ac906635420c9097227211c443420088425a10f84b22198950432325c09c647010cc80021016803e02c806605400c8cba8360174c4802ed0b805c2120eb6230056c43049fc84065b01800b601820fe02002e98a405ca1780b84291d6e45232dc0a405bb1780b6429016a45202d084084b017907f0290566c5002cd0a004511400b38280164c4002c4098158a1000b122010ce04032be8c0057c1400ad6281d568600aad08093d20c0cab230015644041e88600580180865020014603c0180060057c1480ae62f015ac523ab10a41552100cac229015444032940bc63301480a7026815905202ad8a405531000a9429015083042408bc83d1148ca202f18ca052029807a053c1402a6420014c4402178080052c1480a442f0146852217907a15111480a202910bc44c02840d804201702a001e014002c027d89004f21b009c42e013484c0a648c014a9140290220013206002540a0048010009e628813ac49026988214a10c80940190139052026d8bc04d3148298229013005202660a204c21380972280526442025809c0480108095829012885e024c8a4049110009102f01200520a3d8c0047a18008b230051ac5002350a0045114008f830011cc6002240d8046c14008c628010a05c022e0c043a91300880360115050219c8980420170289430011246002200c0043817028601e010c02c0a150a00429140084028010606c0a0807804100b088163010fcc5021e9880140a18027e42804f484002048c003f114007a22000e806001980a00350130060020010305112018a043eb10808042804fa84201fc89c03d110807902e80d204e019408403f414847d62908f8c4001f50a403e210007b22f00f445201dc0bc039814806c02690f2c6009e50c003c918007203000e505d01e1892035310487741904ee43201dc06403911b007602e10ea04c09d407803a80b007482890e6c4209cd084039910807202e80e204e01c009a037813006e02280c004221b407a13680b406d00e90d8c5009b10a0036114005f02800d6c5e01a98a402fb13486942904d245201a40a402f917006803610ce04c099c07803380b006682910cac5209950a4032914806402f00c605d01880b8030815406002900be04d217807a12f00b405e00e88bac51216189242ab10c45c62080ba851096109212aa10c05c4208c9883361008a0e1d90c983b21108b603e116806622c80c805b01700b4023016404422c314445762080b0851015d082923a0cc45601f00ac02e11558c222a314445362080aa86101510a2029a105046219188c422114807c82180c8052017188602281220a6d20b14864162134a285e693d0a6d1921486514270c9e84318c9084c209148441221008043061440bcc27814d83202908a204e113c0862190108c51829408ec530145882628117805021f307e05210fc064627d18804f828b48cc621919884c1f218843e421189c462013888462681b9a43031009a04e190c08402651860428294072c5e80cd8a4d1e21802424290c78840012d06490ea0c183c230008445210f088101410c901d218185006101280c001c81780330290050041207408102480f804901cc042032008406200c00c0048a314085062011d8dd019b188e3d431048285018ed08012320c8631418187a46201048a021d9100046219086243030b40dc60f01880360288064050009c08240e010004501f0088039010c06400f80c4014018188305201098a6020b104e3b429008084008ed06461f9178c3e229b06245200fc87c01f10cc431219185205e30940a660e014802901f004a033007006401ec14c43c6290876c4200f10a401da10803a418205445e40988a680e9148437227086a44310c48846150178c26029983a05200dc09c01a810c0310211870c5e00e50a601c20e4e37229046e42230dc0a401b8088c36a31006d05138d58c411ab108c35431006a842308c8c40119108c34037183e06200d009c00f8108c328290066c5300c9882718a148231419186245200c4864618017cc2f02f185c05330500a401800fc02f01f005c0330050064016c14c02c42f005684e08a88a4114910802a029005204200a20c4013c148226631044ac5200990c4012a148024231004645200880dc010818802002f003e052007a0a640eb14881c621043a852087108400e914801c221003605f00680bc00c814c018029002e04f005809c00a810c0140211026851804108240920e4811419c00e831084c8a2d08110421221c8422433681c862906108c013028b020041004807200880cd807018a0180233030026c08414a00c6298820c4168310a6008210460c419b016452102c864005908980f02f301c053601c0a420780f840e019880e032003c05c007008c007011181905300358a6006310ce0a42904168420829064605114800b221001443230180bc602814cc04029001204e0020086003810800601f000a0330010064001b10e0014219004833680488610110cc601211b0020430008066200808c001009800001f 16 5 13 9 5
def q58D : Forest := fun i => decodeNode 9 22 0x41c4f50812f42649d881206244598810b4273e809cfa8283e5080f941c3dc0a0f66283d58a0f46203d18a0ed6273b1884ec4203ae0a0ea628390860de2283748a0cd42433109cc722731d880c422830a0a0c14242fd060bf0282f58b8b74262dd0a0b64272d40a0b08282b189cab6212ad8a0aa6202a9884a982828c8a0a362426a0a0994272600a0976242598a09582825109c930182488a0912202448a0808281f98a07e6211f48607c4281ed0807b2181e10807402e1bc0886e2281aa0a0664281980b8610261840386102a1800a85f4271788445e82897509c5d2281748845d2151758a25c62097087c5c0191718c05b03616c0ba5a01f16909c594211660a2586281618a25762095c87c576301550c05342814d8bc528291450bc518281390804d2201320a44b62f12d8a44b02f12c09a4b0161280384a0301248b04802c1210604742e11909846016114038450361100b8440261120a44262f109064426219060a44042f100880406280fc8783f0300f98a03d8290f18a43c6200f10bc3c4188f18863b42e0e98a43942f0e50a43962f0e10a4382290e0840388280d9880362200d40c0348290cd8bc336290ce0a4326290c9880324290c9060328280c4880318290c10bc304290c00a4300360bc0582f6240b98a22d6248b60a42c62f0b18a42c8288ad09c2b2280ac09c2b8290a90bc2a2290a88802a02f0a80a42a83009d8c0278280998a0268300960a02423008c0c02302e088058222280840a021036080058208288790a01e22707a0a41d4290750801d22f0748a41d2300718921b01906c0b81a01606a0a2192210640ba1902706409a1902606408a1900e8648a01862f05d8a41702905c0d81601605a0a4152290540bc1502e8540b81502a8540a41502685403a1542885108214017050046140110510a21342084c05c134308490a21242084805c1262084087c1082883c8840f02703e8c20e4190380c00e01c83a8c40d6370348640d01f0340720d0190358a60c6208310800c21f0308660c82982d0a40b42102d0600b4298290720a01102a0a20942102409c096298218820821902007e0801f0200660882981d0bc0742701c0a40702101e0c4068290190c4064290188c4062290180dc060310180bc0602901a0a6052290148840502f8140bc050298140a40502781409c0502181408405028810072040198110820301700c0460362980988602221008864020270080860202100807c02019808064026218040660100980403e00 i
def q58T := dagTraceTagsBin q58M 48 (dagTagBases q58N 0x6c0a1f6f1b3fbc75c313c7fceb80cd9c78f094a776e0ff83435fb8ffa44 0xbbe1fffffdb3577ffff5bf7fecfffdfbe7efff9e7ffe5ffeffff9ffffadd 48) 9 q58D
def q58St := dagTraceBin q58M q58N 9 q58D
def q58Mp0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 4, 5, 7, 6] 0 i.val)
def q58Mi0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 4, 5, 7, 6] 0 i.val)
def q58Mp1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 6, 5, 4, 7] 0 i.val)
def q58Mi1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 6, 5, 4, 7] 0 i.val)
def q58Mp2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 7, 5, 4, 6] 0 i.val)
def q58Mi2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 6, 5, 7, 4] 0 i.val)
def q58Mp3 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 6, 5, 7, 4] 0 i.val)
def q58Mi3 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 7, 5, 4, 6] 0 i.val)
def q58Mp4 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 7, 5, 6, 4] 0 i.val)
def q58Mi4 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 1, 2, 3, 7, 5, 6, 4] 0 i.val)
def q58Mp5 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 1, 2, 3, 0, 5, 6, 7] 0 i.val)
def q58Mi5 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 1, 2, 3, 0, 5, 6, 7] 0 i.val)
def q58Mp6 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 1, 2, 3, 0, 5, 7, 6] 0 i.val)
def q58Mi6 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 1, 2, 3, 0, 5, 7, 6] 0 i.val)
def q58Mp7 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [6, 1, 2, 3, 0, 5, 4, 7] 0 i.val)
def q58Mi7 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 1, 2, 3, 6, 5, 0, 7] 0 i.val)
def q58Mp8 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [7, 1, 2, 3, 0, 5, 4, 6] 0 i.val)
def q58Mi8 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 1, 2, 3, 6, 5, 7, 0] 0 i.val)
def q58Mp9 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [6, 1, 2, 3, 0, 5, 7, 4] 0 i.val)
def q58Mi9 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 1, 2, 3, 7, 5, 0, 6] 0 i.val)
def q58Mp10 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [7, 1, 2, 3, 0, 5, 6, 4] 0 i.val)
def q58Mi10 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 1, 2, 3, 7, 5, 6, 0] 0 i.val)
def q58Mp11 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 1, 2, 3, 6, 5, 0, 7] 0 i.val)
def q58Mi11 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [6, 1, 2, 3, 0, 5, 4, 7] 0 i.val)
def q58Mp12 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 1, 2, 3, 7, 5, 0, 6] 0 i.val)
def q58Mi12 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [6, 1, 2, 3, 0, 5, 7, 4] 0 i.val)
def q58Mp13 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [6, 1, 2, 3, 4, 5, 0, 7] 0 i.val)
def q58Mi13 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [6, 1, 2, 3, 4, 5, 0, 7] 0 i.val)
def q58Mp14 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [7, 1, 2, 3, 4, 5, 0, 6] 0 i.val)
def q58Mi14 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [6, 1, 2, 3, 4, 5, 7, 0] 0 i.val)
def q58Mp15 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [6, 1, 2, 3, 7, 5, 0, 4] 0 i.val)
def q58Mi15 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [6, 1, 2, 3, 7, 5, 0, 4] 0 i.val)
def q58Mv := dagMoves ([([qS3], q58Mp0, q58Mi0), ([qS7], q58Mp1, q58Mi1), ([qS29, qS3], q58Mp2, q58Mi2), ([qS7, qS3], q58Mp3, q58Mi3), ([qS29], q58Mp4, q58Mi4), ([qS9], q58Mp5, q58Mi5), ([qS9, qS3], q58Mp6, q58Mi6), ([qS30, qS7], q58Mp7, q58Mi7), ([qS36, qS29, qS3], q58Mp8, q58Mi8), ([qS30, qS7, qS3], q58Mp9, q58Mi9), ([qS36, qS29], q58Mp10, q58Mi10), ([qS9, qS7], q58Mp11, q58Mi11), ([qS9, qS29, qS3], q58Mp12, q58Mi12), ([qS30], q58Mp13, q58Mi13), ([qS36, qS3], q58Mp14, q58Mi14), ([qS30, qS29], q58Mp15, q58Mi15)] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q58A : DagMovesOK q58M q58G 256 q58Mv := dagMovesOfCheck (by decide +kernel)
def q58NB : Nat → List Bound := dagNodeBounds q58C.toArray 0xaa42a81aa02a71a9c2a61a982a60a946a41a902a40a8c6a21a882a11a842a10a806a00a7c69f0a7869e0a7469d0a7429c1a6c69b0a686991a642981a602971a5c2961a546950a506931a4c2930a4c2930a4c2921a482920a482911a406900a402900a402900a3c68f0a3c28f0a3868d1a3428c1a3028c0a3028b1a2868a0a2828a0a2828a0a246863a182851a0167f19f0e7b19ec27a19e827739d4a7239c467109c427109b8e6d19b066c09a4e672994a6509906640988a62097ce5e197825d19706593960657195865519542523944650193c64e193464c192c64b09286473905a41090063d38e523728dc23348cc23308bd22e18ace2568942241890224088c622188821f3870e19385ca1618546150850614084c60e58382095818e03380860118005ff17fc1fe17f81fd17f41fc17f01fc07ec5fa17dcdf707d85f517d41f237c81f207bcdec37a4de54788ddf37749dc176c5da17609d717585d517505cf573c1ce17381c957241c81714dc4170c5c307085c117005bf16fc1be16f81be06f45ba36e45b816dc5b706d85b516d05b406cc5b306cc1b306c85b116b15a6668919e4661994464118c46211844604d7d45e517545c516e35a9165558155a6564554554114b55285491518d4154f153574c512d44a15235479517744d10f442d10654090fe43e90f463b98ea43954e3237d0db435d0d3433d0ca53154c142f50ba32dccb342c0cac42a4ca5427d89962550905238889521508051f887951cd86f41a1c6261790577141c49710d83d60e503270aa026407dc17804580b60158005 0x5911b551010818002e0e01055515588154d68549d51b1dc1d1dc1345022c15c001581ea4b02dc211b038111153110b81248015021a9b0191ed909b808a81a9380152030b810810012e0e680123810228120177271150520e0120b790a90901a91024040190141911415a92075a9203595033111111901737155511c6485d68354653cd01cd604c3406540652645c815c185384c316b621256128013263802e4523ed2a4d604c247b45245b09b3163435026103b2601742380120619b0193026d792092380a67349021e02530b3204801221804812201e64081263801280127643272235071202530c2702130a4097a4093a970a910472423a497e41a4937b42305a92607a92603a907264373772641a90372643732643526c5432645c31264572816472613807261e307624b70264372016373902672304817230438072617320a947320a964732072643572643172643072643 14 4 4
def q58Ck := dagCheckNodeFast q58M q58G q58NB 330 q58St q58Mv q58L q58S q58T
def q58RA (token : Nat) : Bool :=
  let s := rootState q58N 9 token
  !dagAllowedRootBin q58M q58E s.2.1 || dagLocalBin q58M q58G (dagKnownClosesBin q58G q58C) s ||
  dagRefBin q58M 330 q58St q58Mv (fun p tok => dagFindLink (q58L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q58RB0 : treeBlock 0 32 q58RA = true := by decide +kernel
theorem q58R : dagCheckRootsBin q58M q58G (dagKnownClosesBin q58G q58C) q58E (dagRefBin q58M 330 q58St q58Mv (fun p tok => dagFindLink (q58L p) tok) 0) q58N 9 = true := q58RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q58B0 : treeBlock 0 16 q58Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q58B16 : treeBlock 16 16 q58Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q58B32 : treeBlock 32 16 q58Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q58B48 : treeBlock 48 16 q58Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q58B64 : treeBlock 64 16 q58Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q58B80 : treeBlock 80 16 q58Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q58B96 : treeBlock 96 16 q58Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q58B112 : treeBlock 112 16 q58Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q58B128 : treeBlock 128 16 q58Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q58B144 : treeBlock 144 16 q58Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q58B160 : treeBlock 160 16 q58Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q58B176 : treeBlock 176 16 q58Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q58B192 : treeBlock 192 16 q58Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q58B208 : treeBlock 208 16 q58Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q58B224 : treeBlock 224 16 q58Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q58B240 : treeBlock 240 16 q58Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q58B256 : treeBlock 256 16 q58Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q58B272 : treeBlock 272 16 q58Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q58B288 : treeBlock 288 16 q58Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q58B304 : treeBlock 304 16 q58Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q58B320 : treeBlock 320 10 q58Ck = true := by decide +kernel
theorem q58Bf : treeBlock 0 330 q58Ck = true := (@treeBlock_merge 0 176 154 q58Ck (@treeBlock_merge 0 96 80 q58Ck (@treeBlock_merge 0 48 48 q58Ck (@treeBlock_merge 0 32 16 q58Ck (@treeBlock_merge 0 16 16 q58Ck q58B0 q58B16) q58B32) (@treeBlock_merge 48 32 16 q58Ck (@treeBlock_merge 48 16 16 q58Ck q58B48 q58B64) q58B80)) (@treeBlock_merge 96 48 32 q58Ck (@treeBlock_merge 96 32 16 q58Ck (@treeBlock_merge 96 16 16 q58Ck q58B96 q58B112) q58B128) (@treeBlock_merge 144 16 16 q58Ck q58B144 q58B160))) (@treeBlock_merge 176 80 74 q58Ck (@treeBlock_merge 176 48 32 q58Ck (@treeBlock_merge 176 32 16 q58Ck (@treeBlock_merge 176 16 16 q58Ck q58B176 q58B192) q58B208) (@treeBlock_merge 224 16 16 q58Ck q58B224 q58B240)) (@treeBlock_merge 256 48 26 q58Ck (@treeBlock_merge 256 32 16 q58Ck (@treeBlock_merge 256 16 16 q58Ck q58B256 q58B272) q58B288) (@treeBlock_merge 304 16 10 q58Ck q58B304 q58B320))))
theorem q58Bk : treeBlock 0 330 (dagCheckNodeBin q58M q58G q58NB 330 q58St q58Mv q58L q58S q58T) = true := by
  rw [← dagCheckNodeFastEq]
  exact q58Bf
theorem q58K : KnownBin q58C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q24Bin) q23Bin) q18Bin) q8Bin) q20Bin) q17Bin) q4Bin) q47Bin) q41Bin) q10Bin) q38Bin) q33Bin) q46Bin) q0Bin) q12Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q58Bin : BinLower q58M q58W q58G 10 := by
  apply lowerDagBin _ _ _ _ q58A _ _ _ q58K _ (fun _ b hb => dagNodeBounds_mem b hb) q58R q58Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q58C.all (fun b => q58M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q59M : Word := 0xf000f0f000f00000f000f0f000f00
abbrev q59G : Word := qGoal &&& q59M
abbrev q59W : List Word := projectDAGStock q59M qBase [0, 1, 3, 4, 6]
def q59F : Bound := (q59M, q59W, 8, q59G)
def q59E := unpackWitnesses q59W [37448, 300104, 573512, 831560, 1105968]
abbrev q59N : List Word := normStock q59M q59W
def q59C : List Bound := [q34F, q54F, q55F, q11F]
def q59S : DagSample := (0x420b181c042491088c140b05024301a180c41422108c4421904024426124124900910088904a050683058241606060051284209101809060, 25)
def q59L : DagLinkList := dagExtractLinks 0xe8743a1d0e870781b1d864b2181b8dc2c324541902a01 0x244504a0a0880f100161e4403d080700f0d828964423009c4810ab8294c8412c8a431088a02f120522005c2008874210c4421409c2010a3621c24330c086100cc10098001f 9 4 13 5 1
def q59D : Forest := fun i => decodeNode 5 18 0x20a0c01e28058a4201c07858289009c42290c0bc30290c05c34210888420270808420218406610098403e0 i
def q59T := dagTraceTagsBin q59M 25 (dagTagBases q59N 0x8503fb657e3bde4fc7eb8dbd93fe684 0x9f2ffbf37fbbde7febc3a5bd3fff2de 25) 7 q59D
def q59St := dagTraceBin q59M q59N 7 q59D
def q59Mp0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 6, 2, 3, 4, 5, 1, 7] 0 i.val)
def q59Mi0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 6, 2, 3, 4, 5, 1, 7] 0 i.val)
def q59Mv := dagMoves ([([qS34], q59Mp0, q59Mi0)] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q59A : DagMovesOK q59M q59G 256 q59Mv := dagMovesOfCheck (by decide +kernel)
def q59NB : Nat → List Bound := dagNodeBounds q59C.toArray 0xc1c0c0b9b8b1b0a9a89a989189888164442404 0x9c987b18787 8 3 2
def q59Ck := dagCheckNodeFast q59M q59G q59NB 19 q59St q59Mv q59L q59S q59T
def q59RA (token : Nat) : Bool :=
  let s := rootState q59N 7 token
  !dagAllowedRootBin q59M q59E s.2.1 || dagLocalBin q59M q59G (dagKnownClosesBin q59G q59C) s ||
  dagRefBin q59M 19 q59St q59Mv (fun p tok => dagFindLink (q59L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q59RB0 : treeBlock 0 32 q59RA = true := by decide +kernel
theorem q59R : dagCheckRootsBin q59M q59G (dagKnownClosesBin q59G q59C) q59E (dagRefBin q59M 19 q59St q59Mv (fun p tok => dagFindLink (q59L p) tok) 0) q59N 7 = true := q59RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q59B0 : treeBlock 0 16 q59Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q59B16 : treeBlock 16 3 q59Ck = true := by decide +kernel
theorem q59Bf : treeBlock 0 19 q59Ck = true := (@treeBlock_merge 0 16 3 q59Ck q59B0 q59B16)
theorem q59Bk : treeBlock 0 19 (dagCheckNodeBin q59M q59G q59NB 19 q59St q59Mv q59L q59S q59T) = true := by
  rw [← dagCheckNodeFastEq]
  exact q59Bf
theorem q59K : KnownBin q59C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q11Bin) q55Bin) q54Bin) q34Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q59Bin : BinLower q59M q59W q59G 8 := by
  apply lowerDagBin _ _ _ _ q59A _ _ _ q59K _ (fun _ b hb => dagNodeBounds_mem b hb) q59R q59Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q59C.all (fun b => q59M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q60M : Word := 0xa000a00050005000a000a00050005000a000a00050005000a000a00050005
abbrev q60G : Word := qGoal &&& q60M
abbrev q60W : List Word := projectDAGStock q60M qBase [0, 1, 4, 6, 7]
def q60F : Bound := (q60M, q60W, 10, q60G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q60Bin : BinLower q60M q60W q60G 10 := dagShiftLowerBin (width := 256) [qS16, qS37] q58Bin (by decide +kernel)
def q61M : Word := 0x500000505000005050000050500000505000005050000050500000505000005
abbrev q61G : Word := qGoal &&& q61M
abbrev q61W : List Word := projectDAGStock q61M qBase [1, 3, 5, 6, 7]
def q61F : Bound := (q61M, q61W, 10, q61G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q61Bin : BinLower q61M q61W q61G 10 := dagShiftLowerBin (width := 256) [qS18, qS0, qS5, qS6, qS1, qS37] q58Bin (by decide +kernel)
def q62M : Word := 0x50a050a050a050a050a050a050a050a
abbrev q62G : Word := qGoal &&& q62M
abbrev q62W : List Word := projectDAGStock q62M qBase [0, 1, 4, 5, 6]
def q62F : Bound := (q62M, q62W, 8, q62G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q62Bin : BinLower q62M q62W q62G 8 := dagShiftLowerBin (width := 256) [qS13, qS22, qS32, qS10, qS15, qS23] q59Bin (by decide +kernel)
def q63M : Word := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
abbrev q63G : Word := qGoal &&& q63M
abbrev q63W : List Word := projectDAGStock q63M qBase [0, 1, 3, 4, 5, 6]
def q63F : Bound := (q63M, q63W, 10, q63G)
def q63E := unpackWitnesses q63W [37448, 300104, 553008, 831560, 1101896, 1368112]
abbrev q63N : List Word := normStock q63M q63W
def q63C : List Bound := [q0F, q2F, q11F, q14F, q53F, q57F, q50F, q35F, q15F, q17F, q38F, q39F, q51F, q13F, q49F, q12F, q19F, q40F, q54F, q59F, q62F]
def q63S : DagSample := (0x1088820420c0480042180883028018881428008643019201480641040a000110c024064300048904a0184c0611010480022180c86012050a802310804404420014090580c16030501818090681098460701088c140b05024060b0c0680609050686038050480623180c460111008840280c0e04231108441009201042012201080209051281442008448050081400241010884060201809028, 68)
def q63L : DagLinkList := dagExtractLinks 0xb902e40b902e40b902e40b902e40b902e21b806e00b786de0b782de0b706da1b606d61b582d60b582d60b582d60b582d60b582d60b582d60b582d60b48ad01b402d00b386ce0b382ce0b382ce0b382ce0b382cc1b302ca1b282ca0b282c81b202c80b202c61b182c60b182c60b182c41b086c01b002c00b002c00b002c00b002c00b002c00b002c00b002c00b002c00b002bc2af02b82ad86b41ac86b20ac82ae2a89a9a4a58a8c5a18e7879c8e7019c027009c02700991a602980254692964058e8e3a08d8a2e48b822c18a862818a022808986241880a184848e10183860c180960017f85fe07e89f817d09f217c81ea47a05e047709d827509d02728dc436f11b826e01b806a9d94b638d883618584160098005f857a25d897605c896e25b056c05a855c75495219478508b3cacdea3514ab5290c9e31ec86e6105c32700e0001 0x5b11816c8645a11016a8605991016ac605ad1836705259a0c56843859912364450d89181644505891416484c58b10162c50c2010530031d3d188dc4324b80c52c4405800c55c8625791bb4b46252a0c6da4524d1109284403690cb47870d731f1468405720e15887056919158c6d55a0face061c1014552029d42186d0061c3010556462c38145260414580e5020315500a4fe02154a189004323f80c9508685331833ec585221c3428505091c13e46c5381252203153518946862c18145200415280e4d803152518546c52d0a148fc0314e006742862c281451e0414480e4fa031514164f8021330045434615011793f4624f41b91c0313d80853a46e4e21893606c4d10e13285ec8d18930c6ecbd1812e8504b11412a05cc85189208414a10e12684e47b1092402448c1792105247b1491c85e3290c11ac5e4641491684c45009112c4044b1491005e4410850ac7041b182ea460b60180e006c43c16504861432166ee44242d186ec452422126f44523d1180dc4383c9180da43841d18af24523c11410507c3f3100e607c40a130ee4604010a0fe0283eb100ec4603f3188fac523e21b8f685e3a9148de05e36014aeb462bbb1baecc62bd3178f4c59bcb148f2c513c3140ee8593b2144ea8313a4164e6461391164e306e383144de4213700b0da02cb65188d88313591b8d406c348190ce8703421a0cec6d3200f8cc86e329100ca83232118a9b46231a1b8c483e948144780411400ccc2029b05180c04502f8144bc0501d80c6a346ea6518e97462ae21beb686ea1a188ba84f2c918ca24392610cc964312e10acb64292190866605993814e4c0512001247c0431d0104660391380cc4c0312d00a43402196014e95461abb1b4b2c532ba16894832a311488c4328a01864a0531280cc280212c31bea6c632ba188ac46e2a90fa2c063958144720411900ec480332a0064a6c6f29318c92832a31188864328a818e540511c01046203b1180cca2c522811786e0411100c49e01927518c9ac5e26314c96c52252188928522411b88e4632311888a45e22114c8645296814c7e0491b0104600391080cc400310980848401920804e7f05320310c7e8331f314e7a05e1e80fa6f05f9b414e72c5f9c314e78c4f1e312c76c471d310c7284b1c210c6e83b1b20ce2445209108a6a04f9a011c6a03f1a00dc66c5219216c628531820c45e05e1700b85b46316414c56c6e15318852c5e14316c4ec531331484a86312216c468531120e4428331020c43e4520f01b83a05e0e016c360530d0148320430c00b82e0230b31bc2ac630a2188268320911002206e0800fa1105f83c14e18c4385217e1285387a13c1e84b07211c1a8430620cc1645305112c124430410ac0e42380814e0604b81010c0c0390280cc080310180ac0402300804c0003f 14 5 13 8 1
def q63D : Forest := fun i => decodeNode 8 21 0x2192b68c1484389422448a131e18a0ec0315f2372e20e1688c8b2c6d582312b00a5590c4aa86854024a7518930072994614b62925c165268c28e45e47a312341b9188dc88862430362110e0fd0bc7cc6e3d4281e1140f00b8784383b4271d0090e20bc6f052376291ba178dd8bc6d05235426198090cd8a4624213082c962164b28c2568492aa3113c1f0990984a4282501412b188858a44286e2142f10b164818a240c502042c90214481062410591f2308f91647e0dc3cc511e2108f00b074058388311b2370c81b0600c830868176368aa1b85106426462114370820f840052204500f0288781403d09e1c42b0e2148700a4398a618c6f0b4310591b82c87c160190b63785318c298a41245e0900c84d18c218bc10c5308629042188210a41046e08231841188208bc10453082290400642002610c430741983b14c1807c0cc4b0562382b10c150960a8430541d82a0cc1407e0a0370562902216c110a6088310402f0200b8128c6070530363701b1880d8bc06c5b0362981b1480d0c60685b0342981a0e40d06606831032290181b80c0bc0605b030298181480c0860602e0301181b1bc098c60486202419011100080dc0403e0242580a11c05086028330122980912c048860242b012118080e404066020310101580808c040260203f00 i
def q63T := dagTraceTagsBin q63M 68 (dagTagBases q63N 0xff28cf9fd0b8e1b6f05de106ff2537e4f7fa35bf79b80f9b9fedf1b4490ef44c6f1f70f7f93f07e90fff0afcebfe00ffffd489 0x7d6ecfbfd6bbe7b6ffceec76ff893ffcf7dab5bf78b957dbcfe93bdfcdc6f6cdefdf77fffcff47ec27ffbffdfbffbbffffd7bc 68) 9 q63D
def q63St := dagTraceBin q63M q63N 9 q63D
def q63Mp0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [5, 4, 2, 3, 1, 0, 6, 7] 0 i.val)
def q63Mi0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [5, 4, 2, 3, 1, 0, 6, 7] 0 i.val)
def q63Mv := dagMoves ([([qS32, qS10], q63Mp0, q63Mi0)] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q63A : DagMovesOK q63M q63G 256 q63Mv := dagMovesOfCheck (by decide +kernel)
def q63NB : Nat → List Bound := dagNodeBounds q63C.toArray 0x7883c05e00f007803c01de2ee8f707b81dc0ed8f6c3b61da1ed0760bb01d62ea174c7a43d20e88f3cb9e1cf0e7873879c1cd1e59724b8e5c34e10f00b7e3be1de8ef07781ba2dd06e83741ba0dd06e47703b71db0ed836a3b41da06c8b641b11d80ebc75c3a95d4869cb4a5a50d20e88b441a11d00e7c73c39d1ce0e7033819a2cc8e6072c5951c8a638f12b872c1a604afe57d2bd1dd56e0b6e2b61599ac495e4ae1568aae7543a825312927454a02ced66e9325979cad24cb233901c69a2e7143889c38e1670477fabd69e28ed4751b991c66e036e23689ac8d2467232cd8e8c52619300d788b935aa2c1552ea7251a27d138693947a230d0ea8524191f94f487643999c0cda669431b1848ba85852a213988ee4341e38e1066a2c7124081036a1830a203200cc006 0x12008001081224802000022000e1004010010330c48210041806719c0038465304e440cc43186b7000a00000104422082718406080e61840008801180220006118062400d230c020800261c4880181400e1181c07006008c011102834122204061840920c203a4811104901c23125211080161025024c30040639441224091942028020134026b4e61890069441034e441462080c11880403842184c3288026804d20cc10808030cc50a460304a409a074080809d813102830105005033910693083088e0410061a8614152861d26188a151c8818028219424190818103119a71044a08d281888f1058c2904c3844521047209e71048f394208acaa004e4308a1014020cd642840209440204a20456a28c013a48a28041594200ac0512ca2480a191d0221541504ab20a938a8ab 13 4 5
def q63Ck := dagCheckNodeFast q63M q63G q63NB 183 q63St q63Mv q63L q63S q63T
def q63RA (token : Nat) : Bool :=
  let s := rootState q63N 9 token
  !dagAllowedRootBin q63M q63E s.2.1 || dagLocalBin q63M q63G (dagKnownClosesBin q63G q63C) s ||
  dagRefBin q63M 183 q63St q63Mv (fun p tok => dagFindLink (q63L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q63RB0 : treeBlock 0 64 q63RA = true := by decide +kernel
theorem q63R : dagCheckRootsBin q63M q63G (dagKnownClosesBin q63G q63C) q63E (dagRefBin q63M 183 q63St q63Mv (fun p tok => dagFindLink (q63L p) tok) 0) q63N 9 = true := q63RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q63B0 : treeBlock 0 16 q63Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q63B16 : treeBlock 16 16 q63Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q63B32 : treeBlock 32 16 q63Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q63B48 : treeBlock 48 16 q63Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q63B64 : treeBlock 64 16 q63Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q63B80 : treeBlock 80 16 q63Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q63B96 : treeBlock 96 16 q63Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q63B112 : treeBlock 112 16 q63Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q63B128 : treeBlock 128 16 q63Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q63B144 : treeBlock 144 16 q63Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q63B160 : treeBlock 160 16 q63Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q63B176 : treeBlock 176 7 q63Ck = true := by decide +kernel
theorem q63Bf : treeBlock 0 183 q63Ck = true := (@treeBlock_merge 0 96 87 q63Ck (@treeBlock_merge 0 48 48 q63Ck (@treeBlock_merge 0 32 16 q63Ck (@treeBlock_merge 0 16 16 q63Ck q63B0 q63B16) q63B32) (@treeBlock_merge 48 32 16 q63Ck (@treeBlock_merge 48 16 16 q63Ck q63B48 q63B64) q63B80)) (@treeBlock_merge 96 48 39 q63Ck (@treeBlock_merge 96 32 16 q63Ck (@treeBlock_merge 96 16 16 q63Ck q63B96 q63B112) q63B128) (@treeBlock_merge 144 32 7 q63Ck (@treeBlock_merge 144 16 16 q63Ck q63B144 q63B160) q63B176)))
theorem q63Bk : treeBlock 0 183 (dagCheckNodeBin q63M q63G q63NB 183 q63St q63Mv q63L q63S q63T) = true := by
  rw [← dagCheckNodeFastEq]
  exact q63Bf
theorem q63K : KnownBin q63C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q62Bin) q59Bin) q54Bin) q40Bin) q19Bin) q12Bin) q49Bin) q13Bin) q51Bin) q39Bin) q38Bin) q17Bin) q15Bin) q35Bin) q50Bin) q57Bin) q53Bin) q14Bin) q11Bin) q2Bin) q0Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q63Bin : BinLower q63M q63W q63G 10 := by
  apply lowerDagBin _ _ _ _ q63A _ _ _ q63K _ (fun _ b hb => dagNodeBounds_mem b hb) q63R q63Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q63C.all (fun b => q63M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q64M : Word := 0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f
abbrev q64G : Word := qGoal &&& q64M
abbrev q64W : List Word := projectDAGStock q64M qBase [0, 1, 3, 4, 5, 7]
def q64F : Bound := (q64M, q64W, 11, q64G)
def q64E := unpackWitnesses q64W [66176, 328832, 594048, 860288, 1130624, 1400880]
abbrev q64N : List Word := normStock q64M q64W
def q64C : List Bound := [q3F, q5F, q4F, q31F, q12F, q57F, q6F, q34F, q27F, q41F, q32F, q29F, q51F, q42F, q13F, q43F, q15F, q14F, q45F, q25F, q44F, q7F, q16F, q49F, q50F, q52F, q21F, q20F, q22F]
def q64S : DagSample := (0x18a0201a0128820190406430b0100486098400884032008a0421901a0860221088820920508900a200a8430b84024500980c0482032108a00612100c44038402850028102204029180a00229010a8048a0022014881804804320824442a00124810980024006830c2401038000243011080c40622050a020380c0a010a8082c000110c02400120184c06110086430190104900a8402c040a8102c060a018240148a0c2600028108a4142a108240231080446032040a000a010a8460b01088c140b05024060b0c0680609050686038050480623180c460111008840280c0e0423110844100940204201201209008201a0402090422100880520802110824100900c22002810108840a0402804281, 120)
def q64L : DagLinkList := dagExtractLinks 0xd5a01ab40356806ad00d5a01ab40356806ad00d5a01ab40356806ad00d5a01ab40356806ad00d5a01ab40356806ad00d5a01ab40356806ad00d5a01ab40356806ad00d5a01ab40356806ad00d5a01ab40356806ad00d5a01ab40356806ad00d5a01ab20756406ac80d5901ab00756006ac00d5801ab00356006ac00d5801ab00356006ac00d5507aa80755006aa00d5009aa00354006a800d5001aa00354006a800d5001aa00354006a800d5001a9e075380ea700d4e01a9c0353806a700d4e01a9c0353806a700d4e01a9c0353806a681d4c03a980353006a600d4c01a980353006a600d4c01a980353006a581d4b01a960352c06a580d4b01a960352c06a580d4b01a960352c06a580d4b01a96035280ea500d4a01a940352806a481d4901a900752006a400d4801a900352006a400d4801a900352006a400d4801a900352006a381d4701a8c075140ea201d4401a860750c06a180d4301a860350c06a180d4301a840750806a081d4101a820350406a080d4003a7a0f4f00e9e00d3c01a78034f0069e00d3c01a78034f0069e00d3c01a78034f0069e00d3c01a78034f0069e00d3c01a78034f0069e00d3c01a78034f0069e00d3c01a78034f0069e00d3c01a76074ec069d80d3b01a76034ec069d01d3a01a72074e00e9b81d3701a6c074d40e9a80d3501a68074d0069a00d3401a68034d0069a00d3401a68034d0069a00d3401a68034cc0e9901d3103a60074c0069800d3001a60034c0069800d3001a60034b8169602d2c01a58034b0069600d2c01a58034ac0e9501d2903a52034a00e9381d2701a4e034980e9300d2405a440b480169000d1f03a3c07478068f00d1e01a3a07474068e80d1d01a380746c0e8d80d1a03a3403468068d00d1903a300745c0e8b01d1601a2c034540e8a80d1403a240b448068881d1101a2203444068880d1101a22034400e8800d0f03a1e034380e8700d0e01a1c034340e8680d0d01a1a03434068680d0d01a180742c0e8482d0607a080b40c0e8082d0101a00073fc0e7f01cfe019fc033f8067f00cfe019fc033f8067f00cfe019fc033f40e7e01cfb039f6033e4167c80cf6079e80b3cc0e7882cf0039e0033c0067506ce8059ce07394167280ce5019c807390067200ce0099c003380067000ce0019c003380067000ce0019c003380067000ce0019c003380066f81cdf019be0337c066f80cdf019be0337c066f80cdf019bc07378066f00cde019bc03378066f00cdd039ba03374066e80cdd019ba033700e6e00cda059b207364066c80cd9019b203364066c80cd9019b203364066c80cd9019b203364066c80cd9019b007360066b81cd7019ac07358066b00cd6019ac03358066b00cd5039a807350066a00cd4019a803350066a00cd4019a803350066a00cd4019a803350066a00cd4019a803350066a00cd4019a803350066a00cd4019a803350066a00cd3039a60334c066980cd3019a60334c066980cd3019a60334c066980cd2039a403348066900cd1039a203344066880cd1019a203344066801cd0019a003340066800cd0019a003340066702cce019980b32c0e6580ccb019960332c066580ccb019960332c066580cca0399207324066401cc8019900331c0e6380cc70198e0331c066380cc60398a07314066201cc3039860330c066180cc3019860330c066180cc3019860330c066180cc3019860330c066180cc2039800b2f8165d83cba0396e0f2dc065b80cb60396a072d4065982cb20395e0f2bc065682cad01958072a8165500caa01954032a8065500caa0194e0f2901e5200ca4019460728c065101ca10394203284065080ca10193c0f278064d04c97079280f250064883c9101918172241e4284c83059000f1e8363889c6f058d80f19c2e3301c610b8b22315c162a03c500989a0f124262382c4505882130f4261d82c3a0386a170c02e1781c2f018580f0a41e1401c26058460f08c061003c200184003080061000c200183c0b0642e0986c130181c170340e0582c090580c0f00c1e0003bfc097f40afd035f981bf0077d812fac0df482bdf157b80ef6c0ded80bdb017ac16f4c1de901bd2017a402f4805e900bd20179c12f2c1de384bc4077840aefc1ddf01bbd0377a02eec15dd01bba0177206ee00ddb81bb40776802ed005d883bb10176006ec005d800bad077540ee9825d183b9f097380ee6025ca83b94037220ee4405c684b8a0770e0ee101dc200b82056fe0edf415bc84b77056ec06dd805b904b6f076d80edac0db403b67036ca0ad9405b182b62036c402d6055ab02b54056a802d4815a783b4a0b68e0ed1415a005b3f036721ace00d9c00b380166a0ecc81d9802b2e056580acb005910ab1c0d63802c70058c83b160762c02c50158902b100561c0ac2c1d8384b05056060ac0c058003afd075f806bf0057e00afa055f402bdc1d7b80af7015ea0abd4057a80af4035e802bd0057a00af4015e802bd0057a00af4015e802bd0057a00af4015e802bd0057a00af4015e802bc41d7880aed095d806bac0d7482ae9015ce0ab9c057282ae3055c20ab84057080ae1015be0ab64356b03ad00d59e06b380d6602ac90758c0eb18056202ac30358406b08055f04abb0757602ae01d5b81ab40756606ac4155703aad0355a02aa4255480aa6075460ea880d5002a9e0553a06a74054e80a9d0153a02a74054d03a96095201aa30254404a850750806a00253e83a7a074f00a9dc0d3a82a74034e20e9b81d3485a66074ca06994053103a5d0b4b2129581d2983a520349e0e91c452301a45034860a904151f82a3e034780a8e41d1c80a360746c028d8051983a300745a0e8b00d1581a280744a0e894051084a1f0543a0a86c150b84a160342c028540d0609a070b40a0a8002cff029f6113ea067b444f4059e8013c21e76444ea059cf0b39c066e4acda059b205362066ac34d1889a1053381666024cb0298f0f31a0a6202cc302986013080a60814c00297d072f2125e00cbb81975052e8065cc0cb882971012ce2a59414b201961072be0a5701cad8195a032ae0e55c04ab809500f29e0652c24a3059410b27a124d04c988392a0f24e0e4901c889390d09210164102476188ec011d8023a81474818e8031ca0e3881c71008e0051c0023741c6e018db031b4063640c6c808d11119e0a3301c65028c90318e0a3180c62028c3031800e2e43c5a058b30315e122ac2454038a70314a0a2940451828a1051420225464488488b0d114062280444028870310a0a21404420188205102061f81c3e8187b050f6021ec043d01879030f0061d8143b00876010e80a1cc0c380386b0b0d6021a80c3481869010ce0a19c043203860090bc0a178042d04858050ac0a158042a81855010a8061481424898480308e061180c2281845010880610c0c210184103082020f4241e0183a05074020e0141b818310d060060b81415048290304a120900c12008200903e060780c0d83818070300205c0c0a03813030122a0200c0302805030060a00413f98e7f104fdc0dfb013f6007e906fce09f980bf2817e108fc005f7c0bee827db04fb209f600bec007d800fae05f5c03ea827d402fa605f4413e7827ce02f9809f241be4017c604f8411f040bdf037be00f7a05ee02bdb027b600f6a05ec81bd9007b004f5615eac03d4827a802f5001e9813d2027a204f4401e8013cc8779802f2e05e5413c90379102f1e09e3c03c48677e16ee62ddb82bac1675408e9a1dd104ba00473d06e7609ce80b929571c12e2a1dc285b820670106e0201bf4237c846f606de809bb43b73076de10db019b5023648b6b626d6809ac813501269712d1a299f48336116660ccbe1d9603b19a562914c38358543b058a6050cbfe197c86af4895df14bb01d73062db165ad12b403563892c60257f1aaf01d5c43ab20d55c10aaa1d53442a28853f0ca701d4d81290165190ea28154245a80094e830986952f03a590a4ae0894c21288224d0848922908151f8323e8147b048f00d1e0023a04472048da15158ba231043b168308d01499fd0b3ee187b450f3469e00d3bb0a710ccdd0a1b50a3611268678cd0799210314205b4e8b18a15e8929b444ec949a07122a323d1043c7c858410689202163ce6c75888d6a91a4123362463c60b72115a2828a5448128879110514196e8299284b100871e07b28005e00001 0x79cb05879c8c5809d546059d306069d285029c444069d285229d00392988031699402109d306009d346009d0c5009d106069cc84809ce83009cec6c09cec6c09ccc6c09ca86c09c886c79c005079be06009c6c6c79c205009c683009cc86009ca46009c806009c6c6c29ba45009c484029b044029a244029aa44079b645079b445029a044079a445009b644009b444009c4c4079b2460699806c69ba450699a05c09b244009b0440698806009ae03209ac44009c445869bc450699405029a8430699c05c79b845029a644009aa44009a843009a644009a444009a244009a044069b8450299e430099e43009c246009be43009c2c6c09c346009c043c09c0c4e09be85009bec5c09acc4c09ac42c09b083029bb05009bd06029b905009bd46029b906009b885009bb06829b2c4029b483129b6c4029b484009b885209b905009a084009acc4029aec4009a0c4c09b6c5809b485809b2c5c29a6c4009a485c09b2c5009b0c4829a6c4009acc4c09ae03409acc4c29a8c4e29a6c4209a885e09a6852599044e699005e09aac5809a883009a6c4009a4c5009a2c4809a084c299e85e099e84e598e44e698e05e099c460099a4600998460099d058099b06809988400998c6c09968400996c50099706009950600995460099246009900600992060098e0500990460098e4500991460098e450098e452098c440098c840098cc40098a054098a06c098a4600988c500989060796f061098706e0956422596105235ce4298854061098004109840390982c6e0981062097e06e76fc02c097d06e76fa03c29510500950c40097b06e796b462097806e76f802c294cc40094c8301959460391243e05d403e28ae83809764390826012090042e0824422097402e86ea04c3967050097206c9842061481e03109320199840061481c031081802109700198962c70481a440096e04c4814031080c021092e01948120310812021096c01948104400810430092c428480c040080c030496a031096a021096801988fe46e47f243185d006e096603187ee06147ee03147ec440661243047c0040696587099430700964c503942c40694086009404504965461295d06009650523942c52694285287e406127e4041092401905ec011884a06147f6021096204927e80313928029795b4620962c42290a44e284e442096006e095ec50095cc50694086257f405147f4031669a021095f062095d0506942862783205127e6041392603935ee031669c02106b6430068c03c17f80514808031095a0291830051283c04136980310958029185a051283e0314806021095b0520958c524804431095605e29548404800021095484048020212954c500954c400952031094e0300952c4047fe43147fc4300950031094e830094c0215944c60494b46e5944c62582004147ce02107ca011094b4622848041094803947cc02107c801105dc05c884606147dc02107c601187e2061094603947da0210946862283a04107c4021282c04147d803107c002147d644007c243007c003047d444007be43029430600944c580942870293e47c093e46c0943461094105287e006127bc04147d20310938019093f462093d06e27ba03137d002107b8011093a46e29390520938862493647c086844c093445c086644c38744340936c5009348583874848092887009328480930044492ec70092e870092c470092a07c4926c500926870092906909270610924c42886246987de461092204e0922462491807c092006c063004c091c06c091605c062e04c364e034091a06c491404c091403c491cc6a491ec524920c420920862091e852091c84a491a462091a44245f803105f80210918c500916858364e848091406c68be86e08be83e15dc42477a605027a604068bc47c68f246c77b2060690946168b887c08b884c45d4424091201868ca47c68c846c08b643c091046408ee45c08b443c27a805008ec45c08b243c27b405068c906e0910c5168cc47c68fc45c77a4050690d462690b46268c647c68c445c090e45e68c286e68c546268c046e08ea84e08ae83c279c04208e845c08ac44c279a050088643e090c46408aa44c090a06868b047c688e45c08a844c68fa46c08a644c088043c77ac060090846408e244c279604068ba47c08e045c089644c279405008de44c08a443c278c040090645408dc44c08a243c278e04008da85c08a084c278a050090487c08d645c087244c279e05008d485c05d0424279205008fe018687847c05ce46c087043c08d245c086e43c27ae050090244e086c43c090004208fec42687646e08d085c07ee83c27900506868c7c0868c4c08cec5c0866c4c068c83427a005008fb06008f8c7c08fc85908fb46208ee85d08d8849088084108f906108f086d08e683108f706e08f484908e483115dc43808f306808f0c7c08e284008e0c5008ef06008ed05808e8c5c08ea43808e883e08e706e688f06208e505e08e2c6e08e0c6208de86e08dc85e08d443908d043108da42908d905235ce42908ce83208d643e08d4c5008d245c08d0c5008ce858068c84808bac7008b0c606896870088e860779806008ccc6808aac40089c87c08cac4808c884808c6c7008c4870089a86c08c247008c007008a8c5008b4c6c08a6c50089286c088085008be44877aa06008bcc5908bb46108b842977b005208b706e08b4c5108b2c4908b146277a205008acc4e08ae43808ac84c088602808ab06e08a906208a70520898c6e0896c6208a486e08a285e05d043908a042977b6052089f059089cc6d089ac650898832087a469087446168974610896c4245d4429089506e0892c510890c49088f462088c84e088ac5e086a421088884c0886028088487c08828740881052087e86c087c85e087ac7c087844c65ce43c08760180874c7c08688400866840087244c087046e086e44e086c44c086ac4e0868862086684a086406c0862c40086044c2788441086243907ee01e27860410860029871e0610806830777846066f206c684b46167b445e777a452067003e0804c40085e04c085c852080a4326802860080083067fec7007fec4067fc86007fc83067fa45007fa4206818860670405c085a868083085007f88302772450269805006ee04c07f6830077a45006f005c085b051681886207b244e0778442667a06e671205d670206c05dc05c0858c416816462681e870681c860776e450681c86277844517770450684f462681a862085606e684d46268148706812850667807c670006c085485266fe06c085205e6812862667406e66fc05c66fa06c6810862667206e66f805c680e462680c862085006e07ae44e275244206ec04e07f2c4045cec42082e44207f0420274e04207ee8402750450268c05c277e4412758440066e03e06ea05c07ec832066c03e07c083205d403e07ea43207e8840084e468084c06467f487007e6840666005c45ee040683286007e484007bc8307776460769c06006e605c6808870084a868274244006e404c083c85c07d2840274045006e205c682087008488682730440272e450084685807e28302734440670606c07e084077684602732450082c85c083a84c272a450272c45006e005c272645007dec4006de05c065485c084406c05da05c269004c0842c7c0840c5c774846008430610841051083e83167a444e676e442084106267844516770450083cc50083ac4807a045c274c450083f06e083cc62071c431663c06e0836045083ac42079e44e2766442663a06e0838c620836841083483107c4840076645006ce05c076444008330607746460076244008334620830c5d07bc8326782451676a45055ea44155e8440663806e2760440275e45008310600760440676c460075e4502754450082e044274a450675c450075c4400780441075a440070c04d082cc5c07eec4c273c450082c841077e4410758440082a8620828842075644207ee83c273e45006cc05c075445067d8870079c45c075245006ca05c082644e0824442082204e07eec42079a44e075044285d006e273a45006c805c07d8c4c6612438663007c063004c07c4c4c074c45006b6438062e04c074a45027284500808c7807f4c600820c5867d287007ce86c774446065ec07066d206c664005c081ec6807e8c40081c868081a4680748440081884808160440814c7008128700810470080e07c080c07007e6c50074645007f8c6c07e4c5007e0c4007ca86c07bc85067744600744450669a060080a03408094610806c5e871c46167a845e6772452080443966d405e669805208030600800c6007fe46107fc46007fa06c07f8c5107f6c49079643e0742432664a06e671005d66d605c07f546207e0c427782451776a450079444e0740442664806e65ee06207eec4e079244e073e44207f243907f003407eec4c073c45007ec43807c003807ea034073845007e906e07e706207e505207e2c5e07e0c5207da86e07d286267ac45e6776452079044e0788449073a442077c441073644007de43925e6431664c06e66d805e669c052070a04d06aa04507dcc5907da832078e43e0734432471a42107d884c07d642807d442867d346107d2c4267d085e07d084e6732452073244207cf46207cd06e07cac5107c8c4967a645c078c43e0730432670e05d775c450072e44207c6c6e078a44e072c442071a421663e06e07c484c072a45007c242807c0028072645007be42807bd05207ba86e07b885e676845207284420724440663606e07b6c6c07ac47007b746207b085107aa46207a2450079842207a847007b446807b2458079642007b106c079443007ae4380792420275105c07a045c079043007ad46107aac5e07a886d07a644c07a444907a2c5c07a0441079e4290764c4c079a42e079c45c079a42c0798c5e0750c4e079685e0794852079284e0790842078e46e078c45e078a44e662806e0788c50275042c076442c0789050078644c075042c078684006c205c2750c4107648400750832278347007850580783460171886015ea4600780c4e67188625718852072284a071684255ea45265ea062077ec5c077d0500720848071484025e6440277706027690500776870076885007628402773060077b0580778858076084007428302732c50075e8500740840072e8300777461276b06007750520772c6d2744c410768852275c8400732832562445e0770c48076e8492748831076d062076b0502746c410768862075c840072e83215e8450074cc42076684e076483c0754c4a074ac42272884207630532760c5f275ec530760c4f075ec43275c852075c842075a83e0724832568444f562044e55e8442268243f2608437668405f662005e65e8052068203f0608037273cc41075884c075083e0756025273f0500754c50075285c075083c074e424273b050074cc58074ac502728850074906e074706207450520742c5e0740c52073ec4e073cc49073ac420738c410736c40073486e0732862073085e072e852072c84e072a849072884207268410724840562645e662206e070804d068003d0606035272085006c005c061804c07228500720842071e44e662c06e27210500722c500720c40071e83006be05c471d07c871487046bc47c36c646c0718860071cc500716850471ac6e071ac4e47148620714842362a44e25e6442662a06e85e606247190600718c6027150500716c500714c4007108700712848070a8400711478070e85c070c83e070ac5007084500708832070705866e6c6006d847006f505e66ef05265dcc44070483906d646006c60610702039070086106fe86006fc46006fa06106f806065dcc5806f706e06f4c6a06e883126a203166e746266ef06a06ee85d06e684106f306806e484006d447006e2c5006f105806eec60268cc5c06ec438268c83e06ea029666106206e905e06e705206e4c6e06e2c6206d246206cc43906c843106e042906c003906bc03106de02906dc86e06da85c06d046226a004106d946106d706806d486d06d284106d0839064083106ce43e06ccc5006ca45c06c8c5006c747806c405c06c203e06c0c5006be05c06bcc50067e44c06ba04c06b602c06b803e06ba84006b805c06b683205d403e06b083206b2c5106ae83206ac84006a883006b483206b347006aa840268c05c06b147806af47006acc5006aac4006a885006a603406a404c06a4840268a05c06a286e06a083e061c03e269d060069c870269607c069606c2699060069e054069d461069b0520698c6d069403e069204c35ce024069004c068c03c068e04c0697462268a05c068a02c26950522692c4e2690c4245ce84e06944620692439069043135ce429068e03905d404c068c832068a03e068887006868300688c7c068446006824500686c4e06804426600062067e04a068486006828500680840067e8400604034061c02c066a87c0660860064c470063c46c06364500626060067c864064a470067a4480678c70067687c067447006720700648470066286c065885c0638460062406006704280656c5c05d4834066e428066c0280654c5c0646470066b0610669059064e4610666470064446006640700662c510661462065e86e065c84e065a44806590520656849065484105d48390642462065243a06504360632421061a02945f002145ce85c45ce84e064046245d146e45d042c6610018064ec7c0630840064d461064b0690649061064686d0644865064284e0640842063e45e0636452062c069062a061062805e06220520618039063d462063b06e063905106364620620050062e84006344340632c4e0630862062e84a062c870661402c062a87006280620627462062505106224620620450061e034061c02c061ac4e0618862061607c061202c061402c061001c0616870061406e0612862061006e05dc05c060e830060c840060a450060e84045d004c0608450060cc420606442060b05006088500606830060404c060206405fc05c060047c05fe07c05fa06c05f406405f806c060087005f605c05f205405fe87005fc86e05fa86205f883205f606e45d203e05f486205f206e05f086e45eec5005ee87005e406c45da07c05e206c05ef06105ecc4245e646105d804e45d003e05ea45105e845005e006c45eb06005eac6045e8c5005e885005e705005de06c45d203e05d202e05e4c5345e085345e283305e245305e043345de05305de03305dc05c05dc05c05da84105d846225d606c05d605c05d403e05d206c05d0c4205ce46e757f05183ba06183b405114e004f13ca043235c0317583462757f06215ac841055242284d806f83bc06313c405113c0041235e03144f002f43e8023556505215ac8520534431053042114dc05f13c6053235204143e403143e002104a201f034e0130530432234c04133e6033034c0210214011757d463556105215aac5345a083e0558833055083284d446e83b846383b646213c245343e243304a042e0218423021642205cc06e83b406205ca05e13c005205c803e43e003201da02e021402284d205f83b005334ec02f33dc023757b4627576c6284d006f83ae06314ca05d13a805113a003105c6c53254e841054c42284ce05f83ac05305c403f05c203334ea02f33da02384cc05f83aa05314cc04f13aa04334e803d33d803133d002105c002f05be023757505375734632548c41054883284c646e83a646383a446214c645e13a645313a445234e443e33d643333d443225bc06e25ba06383a006205bc05e05ba05313a005205b803e05b603333d003275710532546831054642225b405f25b205305b404f05b204305b002f05ae023155506005ac45805aa0592346041335a031034202101f2011755f872753cc72655e872653c472051843013400612344051334404111f0031034002101f0011053083e233804134e203f33ce03305a80290338011059e45c259e43c053042c046a45c05a644e246a43c021442c342043b33cc43305a403e021401e023005c05a204e223003c835806105a0039059e85c0530428233e05143360410328031059602901ec011853246145304518392061838c051432e021049c01f0326013059e441053043124c404d239e041239a0314332021049a01f0324013059c433059a03f05980334330021049801f032201384c005f8396053049601f0320013356cc42056c8624530462053044284be06f839406324be04f2394043431e031031e0210164011356ec42656a863059684384ba46e8390463838e462239c443049442e01684230166422059406e0592063838c062059004e058e043239a042011a02e058c023016402213f205113ea0212388041238002184b646e8386463838446214f445e13f045313ee45224b644e23864432384442458606e45840638380062058a05e058805313ea052058604e05840432380042856287005828480580449057e4489360071057c049430c031030a021050e019457ac70057a87005784710576470057407c0572071057007043080310308021050c0195521062455ec62255ac50855a870055e862054446e053c46205244412518440934a071534a05151f404143060310306021050a0190140011156987255210721556c6c2566c50351ec400568872055c860055685815428484520472054246c251e45005184401304061530e051430e0310304021056d46e849e06f832a063056e05942f6021013e011453284c056c83c4530428833407142f4041031a031056a029453042082f207142f2041049003d0318031613c021013c01165674618563069855b0610569053454ac644562c5e455ac520566c42653885e652a853651e852452c833452c463053844e052a443051e442452c423849206f8418069831c06382f006174b005f737a05324b004f237a043449203f4418039431c03342f0031651402f65080296504023613a021051401f05080190504013013a0117557462056506e056283284ae06f8378063056004924b403f237e03342fa0210138011055f063055d0514554c6a055ac42651e86284ac06f8376063734805124b204f237c04342f803161ee0210136011053484c053042823560514302041048e03d0316031055802905570520554c52055285e14de05f13c8053235404143000310550029051201f0502013054f060054d050054a8300548041054604042fe0210530420233c05142fc041031403101ea02101340114543462454106e0544c630542c510540c4984aa06f837406314f205d053e04924aa03f237403342e602102e6011053d063451846205184428372063133a051237204342e403102e40210122011053ac6e0530c4e053846284a806f837006324a604f236a043053603942ee02102e2011053444c053243c053042c236c05142ec04102e0031052e019052d052052ac720528872052647e0524472241e059236805142ea04102de0310500021052201923620110521463251f052051e862251c46f251a46e2518462051c45f051a45e0518452836e063136e0532414049231004322dc0413416039331203332e80310414029031002302dc0210516019011e011451307a45150520514c720512c5a451047e051045e042444c442443c016442c450f06f050f06b050d067050b0634508c420508862841c46b8366463241c44b2366443450606e050604e016401e450307a45050520504c720502c5a450087205008524150441015043144fa07e836207204fe06d04fc06c04fa05e236205244f804d018404c04f803d418403c04f646c04f406064b187264df47a04dec6d04b0c5104f2848645a47e648646c048645c048044c045a43e72ca06022ca050113204064af87104f0c6e645847c647e46e045644e04ee43472d206264ed47c64eb47004ed07c04eb07004e887004e647c04e407064ad87104ad05204e2839645447e645247c647c46e047c45e045444e045244c043e43c03e642e72d006222d005204e147e04df06104dd059646047e04da454047a44e045043c22d604264b587204d8c7e646247e648a46c04d643472c806004d403804d387804d187204cf87004cd06c04ca860645e47e04c846c04c606064b3872645c47e648846c047845e044e44c043843c72c606022d405204bf05e04c4848047645e04c2444044c43c22be05204c0c6404bec4e047445c044a44e04bc43422c005004ba03804b845c04b605004b547e04b347204b146204af07e04ad07204aac7e04a8c6e049e849049284104a6839646447e648c46e047245e047045c044844e044644c04a443e043043c039442e72da06222bc05222ba050048ec42046c85c042a84e04a244e01da42422c405004a0018046a85c042884e034c83c021442822c2050049f052642e87e046885e042684c049c47e049a45e049845c0496454011a42422ce052049401804930520490c72048ec5a642c87e046685e042484c031e83c016442822cc052048d463048b06e048906204870520484c6e6438c620482c5e0480c52047e86f047c863047a85f0478853047684f047484904728430470841046e8390430831046c449046a44101da4390214431046842b04664230465463046306f046106b045f067045d063045b0530458c6e0456c6b0454c630452c620450c5e044ec52044cc4e044ac4b0448c430446c42044486e044286b0440863043e862043c85e043a8530438852043684e043484b04328430430842042e46b042c463042a44b042844304264390424431011a4290422423016442172d80520416830827c471427c441042043941e6431041003c03e601e0418840041e832041483022b4451427e441041c439041204c041a03e040e03c039401e041483222b64414282433034c01e0418c4204168620414842828046322b8443427a431640c06e031e01e040e831221a041021403142760230412c420410862040e842040c462827406322b2043416a0310164021639546303e6c630394c43631e862634c852034c842031e83262b045202b0442811a06e616406271da05e621405221da04e0214042411a03e016403263fe8706402860040285003fe84003fa83064088686404860040685003fc840040a83203f883004090530406c4103f843204050530402c53040043303fec6203fcc4203fa46203f844203f645303f443303f286003f046103ee46003ec06c03ea060637b87263c947a636f07203c8c6d037ac51036ec41630487263488600348850033a840030483272ae461729846022ae45122984501130441112e44061b207e71ee06021ee050024804c112204001b203e637987103e8c6e03e6c4e63468620302842030084003e4838826a47162d646e729c46203e2439624606e71f206201b004e03e003803de03463dd47c63db47003dd07c03db07003d887062fe86002fe83003d647103d447003d207c03d0070637787103770526372c620372c52633687e62fc872635a86e6344862035a85e0344852033684e02fc84203ce839031283102e88306282479826847162d446e729a46202d445e229a4520282449426844103cc43941e443161ae07e8134072624406e71f0062024405e21f005201ae04e413404201a203c411e03003cb47e03c906103c7059630a87203c4858034284202fa83003c245902d244e029c442426e43161b807e625e06d625006c03c005803be054024204e01f20424138030637f87203bcc7e630c87203ba83872ac461729646003b843903b643861ba07e03b403803b203403b187803af87203ad87003ab06c630887203a886003a646103a446061b607e03a206c03a0060624e05c637d8726372c72036ec526306872034085202f884002e483072aa461729446002d045e029a452426c44111e843161b407e6140072024005e01f00524136040019e03c0122030039505e033e852039e84802f683002ce45e228a452039c4494272431023e05e21ec052039a0480398044413e0300396c640394c4e035885c02f4842039283822a2451228c4500390439038e438023c05c01ac04e038c038038a034038885003864510384450038205c0380050037f47e037d472037b462037907e03770720374c7e0372c720370c6e036ec62630e872636086e634a862035685e035485c033c852033484e032a84902f2842031c84102f0840036c83e036a8390368832031083102dc83062da46e629e46202cc45e02b8459228845222a04512286450028044942704410366439212c43161bc07e625206e61f4062023a05e025c05d023805c020605521ea05201aa04e413c042413a040036403e019603c0362032011e0300361463035ec6e035cc5e034cc4e035a8630358849035684303548410352839626e46362c845e62ac453629645202c444e22a84432292442026a423618c06e613806203500350316c42034e84e034c83c02a8451029245002184290216428023205c018804e02140280328c4a0314c42031084202a64510290450023005c018604e01340420214020034b46303490520346c6f0344c630342c5f0340c53033ec4f033cc4362e4862033a852033883e02dc832626c46362c645e62aa453629445202c244e02b644922a6443229044202a4441028e440027c43b026843361ce06f618a06e6136062025804d01cc03f015c0370336c630334c43033286e033086c032e84e031e83e627246302c044e02a2443028c442619406e6154063613e0620200043032c025032b052631ac720328c52032687e032485e032285c0320854031e83c02be45e028a45201684290166428619207e022e05e01ec0520164028031d052031ac7a0318c720316c5a0314c520312872031085202bc45e02884520266441619007e613c072022c05e01ea052018404c0164020030f463030d06f030b06b0309067030706303050530302c6b0300c6a02fec6602fcc6302fac5e02f8c5202f6c4e02f4c4b02f2c4302f0c4202ee86e02ec86b02ea86302e886202e685e02e485202e284e02e084b02de84302dc842627e46b627046362ca45e62ae453629845202ba44e02b444b02a04430286442027a43942664330264431015042361d006f618e06e617406b615e0676152063613a062625a05f623405e620205361ee052025604f022004b020404701fe04301ca03f01c803d015a0350150033015002302db46302d8c5e02b0c4e02d686f02d486302d285f02d085302ce84f02cc84302ca46202c845e02c645202c444e02c244202c042e02be42b02bc42302ba422617e06e613206202b905102b6c5002b4c4202b244e021a43c02b042c022605c017a04e021401822ad47e22ab47222af46222a305922a105102aec7202acc6e02aac6222a8c5e02a8c5922a6c5202a6c5102a4c5002a2c4e02a0c4262628721262862027884a0260842522847e51e84721130462217844e212c44201f843e01f643c6130072622806e61e806221f805e21f605c017804e012c0420214010029f463229706e22950622299052229cc6f229ac63029cc5f029ac53228ac4f228cc492288c432286c410298862029685e0294852229284e029284922908420290841028e840028c83e028a83b0288833028683251c645f517c45e112e45221c443f2158437225442d61c606f617c06e612e062025404d01c403f0158037028401702830720281052027ec72027cc52027ac400278852027647e027445e016a43c618207e022405e01e6052017604c0164018426b07e4269072426f06e426d062427305e42710520272c7e0270c72026ec6e026cc62026ac5e0268c524266c420266c410264c40426087202628620260852422247e41e4472322a46e11e8462318045e212c452014443e014243c618007e812c072622a06e71e8062022205e01e4052414404e414204c0164010025f47a025cc51025a872025885002568320254450021e05821d80500253463025106a024f066024cc6e619ec62024ac5e0248c520214c4e21d8c4d024686f0244863024285f0240853023e84f023c849023a843023884102368390196831023446202324490230441022e42b022c423022a0630228053022604921f804321f6041022402b02220230220c42021e45c01c044e021c04e021a03c021802e021602c021401c02134780211470020f468020cc5c020ac510208c500206c41020483221da05c0202c720200c4e01fec4261c247e21d845c01be44e015644601fc07e01fa04e01f803e01f603c01f546321ef05221f2c6f21f0c6301f2c5f01f0c5321ecc4f21eac4301ee86201ec83b01ea83321e846301e845301e643b01e443321e206e612206201e205e112205221da04e21d804d01e003f01de03e01dc037011e03201da02e01d802d01d6c7e01d4c6e01d2c5e01d087201ce86201cc85201ca84201c884001c646201c4452617207a614e07201c206201c005a01be052411c042411804001bd46301bb06f01b906b01b706701b506301b305301b0c6b01aec6301acc4b01aac4301a886f01a686e01a486701a286201a085e019e852019c84f019a84e01988470196842411c83f016483e411883d019446e019246b0190463018e462018c45e018a452018844b01864430184431018206b0180063017e05e017c052017a04b01780430176039414403341420310174c72017247e017007e016e05c016c054016a03c016802e016602c016401c01630720161052015e872015c852015a83001584520156052411a04c014c0300154c7e0152c720150c42014e47e411c44e411844c014c444014a07e014806c0146064014403e014203c01410634134c634138c5e4136c52413ec4e413cc43413ac42013e86e013c863013a862013885e01368520134843412c463013245e0130453012e452012c443412006e411e062012a05e012805d012605c01240550122052012004e011e042411c03f411a03e411803d011c02f011a02e011802d70d546350c505210fac5340ea83e00c083300be832011646e011445e011243e011042e809a06f8056063109c05f1058053204804140a203f405e033008c02f0046023010e01970d3463210d068210b0622109060010d058010b0520109050010684c0104841010284020bc83100bc422809806f8054063109805f1054053010004c00fe04100fc04030a002f305c02370d146350c305220fac6f20f8c6300fac5f00f8c5320e8c4f20bac4360c286200e883b00ba83360b646210b645200f643e00f443b00f243300ae432809606f8052063109605f1052053208a04f207c04920440432042041309e03f308003b3072037305a033008a02f007c0290044023004202100f001f00ee01900ec013002201100eac6a30ccc4260ca86300e884300e646e00e444e00e244c00e044400de42e809206f804e063209404f20500434040031008802f003e02300dc01940d8c6200dac5200d8c42809006f804c06310a605f1062053209004f204c04300d603140cf46340d506f00d506b00d306700d106300cf05340c0c6b40bec6a40bcc6640bac6340c4c5e40c2c5240ccc4e40cac4b30c8c4330c6c4200cc86e00ca86b00c886300c686200c485e00c285200c084b00be84a00bc84600ba84340b446e40b246b40b046340ae46200b845e00b645200b444e00b244b00b044300ae442808e06f807e06b8070067804a06310a405f1060053208e04f207e04b2070047204a043408603f407a039403c033403a031008602f007a029003c023003a02100ac01f00aa01900a80130016011609346f609546b6091467608f463609b06f609d06b6099067609706300a705700a505360a2c6f00a2c6b00a0c67009ec63009cc5f009ac5b0098c570096c530094c4f0092c4b0090c47008ec43608886b6086863608c85b608a853008c84b008a843008883b0086833608246e608445e008444e008243e007442e70380522038042607f4630080c63007ec43607a862607c852007c842007a8328030463703645320364434030433607606e607805e007804e007603e007401e60714630072c630070c43606886860668626064860606e858606c852606a850006e848006c842006a840006883800668320064830604f46f605146b604d467604b463605706f605906b6055067605306300630570061053605ec6f005ec6b005cc67005ac630058c5f0056c5b0054c570052c530050c4f004ec4b004cc47004ac43604086e603e86b603c863603a862604885e604685b60448536042852004884e004684b00448430042842004083e003e83b003c833003a832603046b602e463603845e603645b60344536032452003844e003644b00344430032442003043b002e433602006f601e06e601c06b601a06760180636016062602c05f602a05e602805b602605760240536022052002c04f002a04e002804b002604700240430022042002003f001e03e001c03b001a03700180330016032900f05f700f05b700d057700b0539014c5f5014c5b5012c575010c53100ec4f500ec4b100cc47100ac43801485f401485b40128574010853101484f301484b10128471010843200e83f300e83b200c837200a833800e45f600e45b600c457600a453701444f601444b60124476010443201443f001443b00124370010433400e42f000e42b000c427000a423800805f800605b80040578002053100804f100604b10040471002043200803f200603b20040372002033300802f300602b30040273002023000801f000601b00040170002013000003f 19 7 13 11 4
def q64D : Forest := fun i => decodeNode 11 24 0xa304b3a304a183049363647243044e23044e03044e63644d22c3f5a303d66273d462e3cba303bb8343ba8283b562c3a542c3a56283a26243a201a3a062639f62c39b41839b62039a62839962439942639642739382c36d83436b63636a830356a3034e030323a303122293116203042302fa8302f78372e601cae46372e38312e20372e28372df8372db0372da21cace0172cd0362c700cac00262bf00cabc010ab900cab9018ab88292b46212b10372b18312ae8282ae8292a96292a902f2a96202a66202a5018aa54182a4010aa4a312a101caa143129c62c291a30a90829290a3128e83728e23728d43128c62828942c28942428802228843828723828703e287834a85830a8562128523128443127f42927f42527f22127f62827e42c27e03627d00c272628a6e22f26823225b03425b23225822a25543e25322724d02124d62124b42ca46a31244830a43837242424a4283424063e24083023e82c23e21c23c41f23b83723982f23963723963123943723942f239214a3982923821f23762823522e23562823442c23463423262423142423163823043823023823003823022422e62ca2da30a2a214a2a837229628a29624a29a3122821c22742622683722483122482922443722442f224214a2482ca23636a23632a2341922362122083721f628a1f624a1fa3121d42721d62f21c42621b01421b43e21a43a21a82921943621942f21963e21822621800c21863e21722621623721422721422621462721343121342521303621221ca0d014a0a0261f14291f08289e36209e00371db4291d702f1d70371d12341c00321c04341bd4341bb42c1b90361b28309b08311af8371ab6311ab6211aa6311a94209a94189a9a311a58301a20221a042099843119742119722719222119202719262c18863418743418723418742418602218663818543818523818503e18503818501a182a3098162f18121c98183018063018023098023018003618062897e62497ea3117d21c97c01a17c62617b21c17b01a17b83717983117982917962f17962917921c97962c978419178426177214177214176621175427175a3117483717462897462497463717242617121417101417121417082916f43716f42f16fa3116d23416c22c16a83616921c168a3096662f16643696622616622496562e16422096321496322e16021616062f15e42f15e42915e42715e42115e23715e22f15e22715e82815b42015a82c157a3015662715362e15282815182c14f42c14fa3094d82914d63694d62414c42494c83114b82814b43114b42714a41e14a82994862794862194842114841f14842614701294762814642e14641e14621214662c14562814583714483114482914462f14462914462714462494462114462094462014443714443114442f14442914442714442494442114442094442014462813d62013d41813b628136627133630132628131620131424130a3c12e42e12e41f12d62812c41912b82c12a41c92901c92943092843012823012803092803012883712663512683412482c12263012221c12001491f82f11d82911d63711d63111d21491d01491d43711c42e11ca3091b83411b43691b42091b41c91b21f11a62811822e118628117a3c11602e11601f11462811302e11362811242010f02e10f41910c419105a38104a3c103a3810362810362010342810301a1014200fe4370fc41f0fc02a0faa308f88290f86368f8a310f22310f021c8f02188f001c8f04190ee01f0ed63e0e96270e54300e44280e34200e34200e14320de2240dd6380dc43e0dc2380dc0380dc2140d92140d70140d78308d482c8d42380d30380d36288d1a310d04370d04270d02240cf8290ce4248ce4208ce21d0ce21b0ce63e0c9a308c88348c88308c84368c84328c84270c84210c822f0c8a310c78370c78288c62310c621a0c56270c34310c34250c34380c24380c10310c0a310bf8288bf2310bf2280bf01a0be0160bd6270bc4310bc4380b90370b64310b40370b44200b06210ae8280ad4280ad4180ad0260ac0320ab4380a84380a64370a54310a54190a50370a54310a40370a44370a283089e62109e63009942809882809762989422989421989401989402e09242089123109102e09001f09003608f62108e23708e03708802f08801f08862988501f88501988501788201188202f08002988001f08001988002787f02187f01787f01187f22c07e02c87e01487c22707901f07802707701c87622087321987201f87201987242186f03706f03186f02706f02186f01186f02f06c02986c02706c02186c42406b22486b22406b02486b43806a23886a23806a03e06a03886a03806a02c86741e06601486682986462106483706341906302486383186282886262106201486182906062906042f06001486083005f82805f41805f02085f02005f63185d62885d62485d02485d83185c63705b23105b01c85b22605a21e05a21605a00c85a82905963905943905923f05923905900c859a3185843105822f85822f05822905800c85863905762d05722f05783585683385683185643105602705663905562d05542905503685503605502f05501e85523605403005442405363705221a05283e05183805143805123e05103805141c850a3f04f83084f82c84f22a04f63f04e21a04e01c04ec3c04dc3904dc3804d83604d43004d23604d03004d42404b22204b63204a62704a21a04a01c04a22e049028049a3f048a39048a3104883f04883904863f04863704841c84821f04822704700c04782904523f04522f04522e04522a04500c04582904463904462d044a3184383704383104382904363704362f04362904343784343184342f84342984342784342484342184342084341c843224843220843215843211843a3184283784283584283384283184282984263704263584263184263104262f04262904262704262584262184262104243704243584243184243104242f04242984242904242704242584242184242104223584223184222584222184221c84221884221184221c84141904021c84001f04062103e43103e42103e62103c43103c42103c23103c41903982983862083782983662983621983663103462103423103422103422983321983343003223083223003203603203003263703062703041c03021c83001c03001a03083e02f83802f43802f23882f23802f03e02f03802f41c82e21c82ea3f02d83082d82c82d42c02d22c82d02c02d02a02d63f02c41c02c21c82c21c02c01c02c01a02cc3c02bc3902bc3802b83602b43002b23082b23002b03602b03002b42402922482902402902202963202862702841c02821c82821c02801c02801a02842802722882722802702e027028027a3f026a39026a3102683f02683902663f02663902663702663102641f02641c82641902621c82601f026019026a3182563702562f02543182542482542182542082541c82501a82542702441e024a3182282902263782263182262f82262982262782262182242902241f02263182162182143702143602142702101282182902062902043f02042f02042e02042a02041e02082901f63d01f63901f62d01f62901f43901f42901fa3181e83781e83581e83381e83181e82981e63581e63501e63301e63181e62f01e62901e62701e62581e62181e62101e43701e43581e43181e43101e42f01e42901e42701e42581e42181e42101ea3181d62f01d43781d43181d42f81d42981d42781d42181d23101d22f01d22901d22701d22101d21701d21581d21181d21101d82881c62801c62101c22701c21601c63901b63701b63101b62c81b62881b62801b62701b62101ba3181a62f81a62981a43101a42f01a42901a42481a42081a42001a41f01a41d81a41981a41901a00b81a83901982901963901962901962001942901923f01922f01963f01863901863701863101862f018629018620818620018431018429018a3d017628817439017428017419017228017a3181683501683301663701662f01662901643781643181642f81642981642781642481642181642081641c81623101622481622081621581621181603181602981602481601581601181662101522e01502701501e01501701501601500e015a3c014a38014a3401462e01462881462801462081441901463901362701362101303f01302701301f01301e013a3181262f81262981243101241d81241981222981221d81221981202f01201f81201f01201b81201701201681263f01163701162f01143901143101142901142101142001123101122901103101102d011029011a3181083781083581083381083181082981063581063181062581062181043781043701043381043101042f01042901042781042701042381042101023701023581023181023101022f01022901022581022181021881003581003181002f01002901002581002181001c81063900f23f00f03f00f02e00f02a00f01e00f01700f01600f00e00f83900e82900e43900e42900e41800e22900e02900e63f00d63900d62100d23f00d22200d03f00d03600d03200d01f00d01e00d83180c43700c43180c43100c42f00c42900c42180c22f00c22980c22900c22180c02f00c02e80c02e00c02a80c02900c02700c02100c01780c01700c01680c23700b22f00b21f00b21700b00c80b82c00a82900a82800a42600a42080a42000a02600a02080a02000a62f80962980921f00921d80921980900f80900c80900980963500842180823700822700822600822200821700800c80862900762100701880783580683380683180682980643700643580643180643100642f00642900642580642500642300642180622f00622900622700622580622180622100600f80600c80600980682b80582980563580563380563180562f80562d80562b80562980562780562580562380562180542580542180541d80541980522700521f00563180462180442100441900402700401f00400f00463180362180342400342100342000341c00341900341800382b80282980263580263380263180262f80262d80262b80262980262780262580262380262180242700242580242180242100241f00241d80241980241900222700222580222180222100221d80221980202780202700202580202380202180202100201f80201f00201d80201b80201980201900221d80121b80121980121580121380121180100f80100d80100b80100980101f800 i
def q64T := dagTraceTagsBin q64M 120 (dagTagBases q64N 0xe7efd7d6bf7b1f90ffd1d0b8e1ceee9d303cbfccdbefe77eeef2537e3df726cfeb6803ee70dcae07780f9be3dfa0aee08ffc449b205578ef44c6fe3f5b190e421ebec07f838a07e90ffff1daf683f5e301fe7f807f8ffffd1108 0x7fc5df3fbfbbeff1ffd3d6bbe7ceee5ff77fbfcadbe7f37eeff893ff5df7f3ff6dfffbecb4defe6f7957dbf5dfaafaecff7d7d995ef97cef6cdeff5ffca9ff4c7dbfffffe1d6c7ec27fffaff7fb3f3ffffffff9ffffffffdbbbd 120) 10 q64D
def q64St := dagTraceBin q64M q64N 10 q64D
def q64Mp0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 5, 2, 4, 3, 1, 6, 7] 0 i.val)
def q64Mi0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [0, 5, 2, 4, 3, 1, 6, 7] 0 i.val)
def q64Mp1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [1, 0, 2, 5, 4, 3, 6, 7] 0 i.val)
def q64Mi1 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [1, 0, 2, 5, 4, 3, 6, 7] 0 i.val)
def q64Mp2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [5, 0, 2, 1, 3, 4, 6, 7] 0 i.val)
def q64Mi2 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [1, 3, 2, 4, 5, 0, 6, 7] 0 i.val)
def q64Mp3 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 1, 2, 0, 5, 4, 6, 7] 0 i.val)
def q64Mi3 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 1, 2, 0, 5, 4, 6, 7] 0 i.val)
def q64Mp4 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 5, 2, 0, 1, 3, 6, 7] 0 i.val)
def q64Mi4 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 4, 2, 5, 0, 1, 6, 7] 0 i.val)
def q64Mp5 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 3, 2, 1, 0, 5, 6, 7] 0 i.val)
def q64Mi5 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 3, 2, 1, 0, 5, 6, 7] 0 i.val)
def q64Mp6 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 4, 2, 5, 0, 1, 6, 7] 0 i.val)
def q64Mi6 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [4, 5, 2, 0, 1, 3, 6, 7] 0 i.val)
def q64Mp7 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [1, 3, 2, 4, 5, 0, 6, 7] 0 i.val)
def q64Mi7 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [5, 0, 2, 1, 3, 4, 6, 7] 0 i.val)
def q64Mp8 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [5, 4, 2, 3, 1, 0, 6, 7] 0 i.val)
def q64Mi8 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [5, 4, 2, 3, 1, 0, 6, 7] 0 i.val)
def q64Mv := dagMoves ([([qS25, qS2], q64Mp0, q64Mi0), ([qS0, qS15], q64Mp1, q64Mi1), ([qS32, qS25, qS15, qS1], q64Mp2, q64Mi2), ([qS4, qS1], q64Mp3, q64Mi3), ([qS9, qS25, qS2, qS1], q64Mp4, q64Mi4), ([qS9, qS5], q64Mp5, q64Mi5), ([qS4, qS10, qS15, qS1], q64Mp6, q64Mi6), ([qS0, qS5, qS2, qS1], q64Mp7, q64Mi7), ([qS32, qS10], q64Mp8, q64Mi8)] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64A : DagMovesOK q64M q64G 256 q64Mv := dagMovesOfCheck (by decide +kernel)
def q64NB : Nat → List Bound := dagNodeBounds q64C.toArray 0xbfb3bf92bf90bf90bf90bf90bf90bf90bf81bf80bf80bf80bf80bf80bf80bf80bf80bf80bf71bf70bf61bf60bf60bf60bf60bf60bf51bf50bf50bf50bf50bf50bf41bf40bf40bf40bf40bf40bf31bf30bf30bf21bf11bf10bf01bef1bef0bef0bef0bef0bef0bee1bee0bed1bed0bec1bea2be91be81be62be06bdf1bdf0bdf0bdd2bdb2bda1bd82bd62bd51bd50bd50bd41bd22bd02bcf1bce1bce0bce0bcd1bcd0bcd0bcd0bcd0bcc1bcb1bcb0bcb0bcb0bcb0bca1bc91bc81bc80bc71bc70bc61bc60bc60bc51bc50bc50bc50bc50bc50bc50bc50bc50bc50bc41bc31bc21bc20bc11bc01bbf1bbe1bbe0bbd1bbd0bbc1bbc0bbc0bbc0bbb1bbb0bba1bba0bb91bb81bb71bb70bb61bb51bb50bb41bb31bb21bb11bb10bb10bb10bb10bb10bb10bb10bb10bb01baf1baf0baf0bae1bae0bae0bad1bad0bac1bac0bac0bab1bab0baa1ba82ba71ba70ba61ba51ba50ba50ba50ba41ba31ba30ba30ba21ba20ba11ba01b9f1b9f0b9e1b9d1b9c1b9b1b9b0b9b0b9b0b9b0b9a1b991b981b980b971b970b970b961b960b951b941b931b930b930b930b921b920b911b910b901b900b8e2b8e0b8d1b8c1b8c0b8c0b8c0b8b1b8b0b8a1b8a0b891b881b871b861b851b841b831b821b811b810b810b810b810b7f2b7d2b7c1b7a2b782b771b761b751b741b722b711b710b710b701b6e2b6c2b6c0b6c0b6b1b6b0b6b0b6a1b6a0b6a0b6a0b691b690b681b662b660b651b641b640b631b630b621b620b611b601b600b600b5f1b5f0b5f0b5e1b5d1b5b2b5b0b592b590b590b590b590b581b580b580b571b561b551b541b540b531b521b511b510b501b4f1b4e1b4c2b4a2b491b481b471b452b450b441b422b402b3e2b3b3b365b342b331b312b2d4b2a3b291b272b261b242b240b222b202b200b1d3b1c1b1b1b1a1b191b172b161b142b0e6b0d1b0b2b0a1b091b081b062b051b032afe5afc2af93af81af80af71af52af41af13af10af10af01aef1aee1aed1aec1aec0aeb1aeb0ae92ae81ae80ae62ae51ae50ae41ae31ae21ae20ae20ae11ae01ae00adf1adf0adf0adf0ade1add1adb2adb0adb0ada1ada0ad91ad81ad71ad70ad61ad60ad60ad51ad50ad41ad40ad40ad22ad11ad01ace2acc2aca2ac82ac80ac71ac70ac61ac60ac51ac41ac31ac21ac11ac01abf1abf0abe1abe0abd1abc1abb1aba1ab91ab90ab81ab71ab61ab51ab50ab50ab41ab40ab40ab31ab30ab30ab30ab21ab11ab10ab10ab10ab01aaf1aae1aad1aac1aab1aaa1aa91aa81aa71aa61aa51aa41aa40aa40aa40aa40aa40aa40aa31aa21aa20aa11aa01aa00a9f1a9f0a9f0a9d2a9c1a9c0a9c0a9c0a9c0a9c0a9c0a9c0a9b1a9b0a992a972a970a970a970a970a970a961a951a941a940a931a921a920a911a901a8f1a8c3a8a2a8a0a8a0a8a0a8a0a8a0a891a881a880a880a880a871a861a833a7f4a7b4a774a743a713a6e3a6b3a683a662a633a612a5d4a5a3a573a543a513a4f2a4b4a492a463a442a422a3f3a3b4a383a335a303a2b5a292a254a232a212a1e3a1c2a193a172a134a112a0d4a0a3a064a042a0049fd39f859f449f049ec49e849e449de69da49d559d059ce29c869c359c039bc49ba29b649b339b129af29ad29ab29a929a639a1599c599849962991598d498949854982397f397b4979297549723970296e29695965495f695d29594956394ca948494629424940293c493939363932492f392d292949272923491f491d2919491549132910390b59083905390238ff38fc38fa28f828f628f338ef48ec38e938e638e338e128dd48da38d648d338d038cd38c948c638c338bf48bd28ba38b738b528b238ae48ac28a938a638a428a1389f289c3899389638942891388e388b388838844880487e287958763872486c686a286738634860385d385b2859285728534851284988445842283f383c3838483538323830282d382a38264822481f381c3817581528132810380b5808380177fc57fa27f827f447f137ee37e957e457e047de27d957d637d157ce37cc27c937c367c127be37bb37b837b717b347b037ad37a947a637a337a0379f179c379847944791378e378b378837853782377f377c3778477627724770276d376857662760675e275b375747543751374e374c274937463743373f473d273a37382733572f472d272a3726472427222720271e271b371837153711470e370b370837062703370036fd36f856f626f336ef46ec36e756e436e226e026dd36da36d736d526d146cf26cc36c936c546c146be36bc26b846b626b336b036ad36a946a636a336a2169f369d2698569536941691368e368b36847682267e467b36774675267326721670266f166d2669466726634660365c46566650664c464a26464643363f463a56355632362b76274622561d561946163613360f460c36093605460145fe35f955f635f245ef35ec35e755e255de45d955d635d065cb55c655c245bc65b935b725b435af55ab45a565a2359f359e159d159c159b159925963591558e358c2589358635824580257e25768571556e356b35674564355e655c255935563554254e654b3546554335421541153e353b353745343531352a752735252523251a95164514250f550a5507350074fc44fa24f644f244ee44ec24ea24e824e624e424dd74da34d644d424d044cd34c944c544c144be34bc24ba24b644b244b024ae24ab34a834a624a334a0349e24986494448f548d248a348824835480347e247b3479247634733471246d446a346734643461345e345a44564452444e444a4446443f743c343a243644342430442e242b342834253423241f441c3419341724143412240f340d24049403140033fd33fa33f733f433f133ef23ee13ec23e843e623e333e123e013df13dc33da23d733d433d133ce33cb33c923c633c333c123bd43b943b363b123ae33ac23a393a2139d539943945390438c438a2388238623842381337e337a4378237623742371336e3369536633633360335d335a3358235623533351234e334c2349334633433342133f333b4339233723343331332c5329332723243321331e331a431643133310330e230a43082304430132fc52f932f452f132ee32e862e352e122dd42d942d542d232ce42c952c452c042bc42b842b442b132ac52a842a3529f429c329842944291328c52884284427f527d227a32755271426c52684264425f525b42583253524e52486243523c723842335230322972263221521d421a32173213420f420a5206420061fb51f381ed61ea31e551e141da71d641d241cb71c741c341be51ba41b551b051ad31a491a0419b51983193518c71875182517d517941754171416e31677162515d515941554151414d414a31464141513b6134712e6125911d81185113510c7105710050fb50f290ec60e840e170da70d550ce70c860c350bd60b850af90a870a08095b09050888084407c8077506f80687061705c5055704e7048604170398031802a7023701c7016600e8006800060000 0xc1004000000a10822100c008840102633044031806000c001822028220800210000000010000810000101c0008220842010008127210800a284020800100040500242004340c4238080200c4300c10002000420108002004258662300e42888204cf7bdc422dc572084500884200e0381071204710d07380e8120e3088e2c1c47804474088719ce03804759c2700007488e09adc43004e3cce73a4c204d6229c4741c08045e73a00100883688221040000c031600d08060034024106441104481043b14a08427000808908008801008204800d028210d0210042a50c0021c0713ca0280420286000808101c8328c224c0672c86105c00cc4031086005c020006210010104198886010c03980710141100e1388e078427108e60022693ce030ce254406844c301a2734402a908008a04129750982325427580a3a84c2192a12d423309c070ea15b42052c015b860a80c25a0403054b081033040f5902010675184401982203808988c03026230113300c601806000d9082a51805a165002a860b81032040b0839908c081980308027139030181a1180c38741304e33081b3815a5a0c00836a38b6101e6a5b5091840752c20101c838020494403840a08161382210004519c45028a301c6404401038410144514c8a9b2c00840e28023082010003021886009043203004c8a8cc4300801894c611401038c22803011a021580815800b0904320161584103830120c801a6610106408c82988641cc1b20861844811886414c6b00610222040cc052c20103211390243ac8c8738204a2438c220e6243912639087030872642721d89b0e5138d69810e40827121c0438e0641504483008208cca18009880418181430b225064018048104244081450c30e980caa6205064216b404c08210882050827640eb04241085836495000c15160028808474400c89d050440c300c201cc0e20c10018109c48184000b02702820b14c2004a2080a228405080a1014200b005080a1014202040218020188200807708064332ea6b001185611a80408c01280240820080404080201b00419980190623906033d6700de3029612008318060180201906018403201461806101860180c3010600806f91c201824018a4400c013906031c6118861004641848100c0100c4100023180cb30033100630802358cc4330041907869cc400ce2018c300d64a8c2d600810104c180273096303d6c3848020ce32182711c6110c470b0e2c1c470184711c820b0c469c067b580205817b48038881790801986712d8621c03311f239803081eb61c8100c440516c2814b604072880710003200643ad802980b300292980bc86672880b6012400480084cc7902b03c8110082901272880730169090c0624240516c280a130254080ac7dc1702ce049ca20144032d22280f71848310982c0c8711aec2142120ae211021389a220483102eb61ca0204e3200c1388e601c60310616b9072848339467190a20b88229c8e138e0298681084e40468120a310d022a04d49468389a810c4014d6e424c5004e32098438c8032980284c23b0e50ac8040c0233008189f02014c8062f8bdf03c08061cc1281f38bd03008613886041023010e7288851910020c611850b08e261886420e4418c8020c640006120d6d3a060881a36a0800a04138864394640208d2086408c88190e03204710c013886410d0200464185032042020c2020d041c5041852700d092904703901689c0389c171c032080e18c8a98c180340809c6070c0448c4050263200735b522711551b9024086e0909103864504832108088404244a22440232c8a209612080422c33209640b0201108218494539745808a5c5c224e21044649adb171c44a917108c8d090145b83159481a280120220208470900b0914131080880443088b0124a61832505830c8031840c1822018140184871902439041200a0115e40442051006044608846a7940350c04002031642d5022303655029430286038945182605146040c532a86050c18ba8605006a00f2469d0341c75510080822a0446511825308a2018e500448734c26bd2628402499a0a35352980f4c9a0299a04988d024cd014c2298402804109c4101cc2004e2280222802713c2500525780cf280d2a3cc06d1e1298207d226016a20144622681028a0a8523282a1114c00cea518440a3420a28a101420952af30406082af308032840079a80318a1016a205cb5101e5301c928c20394c103527288c1031c728405081451840101459c2434289850052508250284066484504845024b2808a6c012515809282c228418624e1288c0004a2280271142061ca103920404a24c025030c50810530400284453040500445081232040515586081a5304053340009445484051502508005785251840909683129251900148c850825448ccc2040b4946409809914604c8a3024a3112404946224809280614946102da50a483300a00906928061191250044d484a3388a0205ef58e25080a349020a1925034a320449a14614942e25068134a30a50258d2509880a3ca30a93023409288646a4602904130061424a038c81680e11b509280611452518404a452509011304605a4a60900a7948100de50a860950a9309b2a3da501932a24a17b452a34a933e4d2bc344ca892b5e0951ed496547b4a1026547b4a1026544bda5 16 4 5
def q64Ck := dagCheckNodeFast q64M q64G q64NB 1259 q64St q64Mv q64L q64S q64T
def q64RA (token : Nat) : Bool :=
  let s := rootState q64N 10 token
  !dagAllowedRootBin q64M q64E s.2.1 || dagLocalBin q64M q64G (dagKnownClosesBin q64G q64C) s ||
  dagRefBin q64M 1259 q64St q64Mv (fun p tok => dagFindLink (q64L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64RB0 : treeBlock 0 64 q64RA = true := by decide +kernel
theorem q64R : dagCheckRootsBin q64M q64G (dagKnownClosesBin q64G q64C) q64E (dagRefBin q64M 1259 q64St q64Mv (fun p tok => dagFindLink (q64L p) tok) 0) q64N 10 = true := q64RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B0 : treeBlock 0 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B16 : treeBlock 16 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B32 : treeBlock 32 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B48 : treeBlock 48 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B64 : treeBlock 64 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B80 : treeBlock 80 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B96 : treeBlock 96 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B112 : treeBlock 112 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B128 : treeBlock 128 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B144 : treeBlock 144 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B160 : treeBlock 160 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B176 : treeBlock 176 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B192 : treeBlock 192 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B208 : treeBlock 208 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B224 : treeBlock 224 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B240 : treeBlock 240 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B256 : treeBlock 256 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B272 : treeBlock 272 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B288 : treeBlock 288 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B304 : treeBlock 304 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B320 : treeBlock 320 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B336 : treeBlock 336 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B352 : treeBlock 352 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B368 : treeBlock 368 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B384 : treeBlock 384 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B400 : treeBlock 400 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B416 : treeBlock 416 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B432 : treeBlock 432 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B448 : treeBlock 448 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B464 : treeBlock 464 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B480 : treeBlock 480 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B496 : treeBlock 496 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B512 : treeBlock 512 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B528 : treeBlock 528 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B544 : treeBlock 544 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B560 : treeBlock 560 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B576 : treeBlock 576 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B592 : treeBlock 592 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B608 : treeBlock 608 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B624 : treeBlock 624 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B640 : treeBlock 640 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B656 : treeBlock 656 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B672 : treeBlock 672 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B688 : treeBlock 688 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B704 : treeBlock 704 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B720 : treeBlock 720 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B736 : treeBlock 736 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B752 : treeBlock 752 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B768 : treeBlock 768 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B784 : treeBlock 784 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B800 : treeBlock 800 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B816 : treeBlock 816 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B832 : treeBlock 832 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B848 : treeBlock 848 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B864 : treeBlock 864 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B880 : treeBlock 880 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B896 : treeBlock 896 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B912 : treeBlock 912 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B928 : treeBlock 928 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B944 : treeBlock 944 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B960 : treeBlock 960 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B976 : treeBlock 976 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B992 : treeBlock 992 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B1008 : treeBlock 1008 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B1024 : treeBlock 1024 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B1040 : treeBlock 1040 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B1056 : treeBlock 1056 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B1072 : treeBlock 1072 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B1088 : treeBlock 1088 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B1104 : treeBlock 1104 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B1120 : treeBlock 1120 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B1136 : treeBlock 1136 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B1152 : treeBlock 1152 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B1168 : treeBlock 1168 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B1184 : treeBlock 1184 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B1200 : treeBlock 1200 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B1216 : treeBlock 1216 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B1232 : treeBlock 1232 16 q64Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64B1248 : treeBlock 1248 11 q64Ck = true := by decide +kernel
theorem q64Bf : treeBlock 0 1259 q64Ck = true := (@treeBlock_merge 0 640 619 q64Ck (@treeBlock_merge 0 320 320 q64Ck (@treeBlock_merge 0 160 160 q64Ck (@treeBlock_merge 0 80 80 q64Ck (@treeBlock_merge 0 48 32 q64Ck (@treeBlock_merge 0 32 16 q64Ck (@treeBlock_merge 0 16 16 q64Ck q64B0 q64B16) q64B32) (@treeBlock_merge 48 16 16 q64Ck q64B48 q64B64)) (@treeBlock_merge 80 48 32 q64Ck (@treeBlock_merge 80 32 16 q64Ck (@treeBlock_merge 80 16 16 q64Ck q64B80 q64B96) q64B112) (@treeBlock_merge 128 16 16 q64Ck q64B128 q64B144))) (@treeBlock_merge 160 80 80 q64Ck (@treeBlock_merge 160 48 32 q64Ck (@treeBlock_merge 160 32 16 q64Ck (@treeBlock_merge 160 16 16 q64Ck q64B160 q64B176) q64B192) (@treeBlock_merge 208 16 16 q64Ck q64B208 q64B224)) (@treeBlock_merge 240 48 32 q64Ck (@treeBlock_merge 240 32 16 q64Ck (@treeBlock_merge 240 16 16 q64Ck q64B240 q64B256) q64B272) (@treeBlock_merge 288 16 16 q64Ck q64B288 q64B304)))) (@treeBlock_merge 320 160 160 q64Ck (@treeBlock_merge 320 80 80 q64Ck (@treeBlock_merge 320 48 32 q64Ck (@treeBlock_merge 320 32 16 q64Ck (@treeBlock_merge 320 16 16 q64Ck q64B320 q64B336) q64B352) (@treeBlock_merge 368 16 16 q64Ck q64B368 q64B384)) (@treeBlock_merge 400 48 32 q64Ck (@treeBlock_merge 400 32 16 q64Ck (@treeBlock_merge 400 16 16 q64Ck q64B400 q64B416) q64B432) (@treeBlock_merge 448 16 16 q64Ck q64B448 q64B464))) (@treeBlock_merge 480 80 80 q64Ck (@treeBlock_merge 480 48 32 q64Ck (@treeBlock_merge 480 32 16 q64Ck (@treeBlock_merge 480 16 16 q64Ck q64B480 q64B496) q64B512) (@treeBlock_merge 528 16 16 q64Ck q64B528 q64B544)) (@treeBlock_merge 560 48 32 q64Ck (@treeBlock_merge 560 32 16 q64Ck (@treeBlock_merge 560 16 16 q64Ck q64B560 q64B576) q64B592) (@treeBlock_merge 608 16 16 q64Ck q64B608 q64B624))))) (@treeBlock_merge 640 320 299 q64Ck (@treeBlock_merge 640 160 160 q64Ck (@treeBlock_merge 640 80 80 q64Ck (@treeBlock_merge 640 48 32 q64Ck (@treeBlock_merge 640 32 16 q64Ck (@treeBlock_merge 640 16 16 q64Ck q64B640 q64B656) q64B672) (@treeBlock_merge 688 16 16 q64Ck q64B688 q64B704)) (@treeBlock_merge 720 48 32 q64Ck (@treeBlock_merge 720 32 16 q64Ck (@treeBlock_merge 720 16 16 q64Ck q64B720 q64B736) q64B752) (@treeBlock_merge 768 16 16 q64Ck q64B768 q64B784))) (@treeBlock_merge 800 80 80 q64Ck (@treeBlock_merge 800 48 32 q64Ck (@treeBlock_merge 800 32 16 q64Ck (@treeBlock_merge 800 16 16 q64Ck q64B800 q64B816) q64B832) (@treeBlock_merge 848 16 16 q64Ck q64B848 q64B864)) (@treeBlock_merge 880 48 32 q64Ck (@treeBlock_merge 880 32 16 q64Ck (@treeBlock_merge 880 16 16 q64Ck q64B880 q64B896) q64B912) (@treeBlock_merge 928 16 16 q64Ck q64B928 q64B944)))) (@treeBlock_merge 960 160 139 q64Ck (@treeBlock_merge 960 80 80 q64Ck (@treeBlock_merge 960 48 32 q64Ck (@treeBlock_merge 960 32 16 q64Ck (@treeBlock_merge 960 16 16 q64Ck q64B960 q64B976) q64B992) (@treeBlock_merge 1008 16 16 q64Ck q64B1008 q64B1024)) (@treeBlock_merge 1040 48 32 q64Ck (@treeBlock_merge 1040 32 16 q64Ck (@treeBlock_merge 1040 16 16 q64Ck q64B1040 q64B1056) q64B1072) (@treeBlock_merge 1088 16 16 q64Ck q64B1088 q64B1104))) (@treeBlock_merge 1120 80 59 q64Ck (@treeBlock_merge 1120 48 32 q64Ck (@treeBlock_merge 1120 32 16 q64Ck (@treeBlock_merge 1120 16 16 q64Ck q64B1120 q64B1136) q64B1152) (@treeBlock_merge 1168 16 16 q64Ck q64B1168 q64B1184)) (@treeBlock_merge 1200 32 27 q64Ck (@treeBlock_merge 1200 16 16 q64Ck q64B1200 q64B1216) (@treeBlock_merge 1232 16 11 q64Ck q64B1232 q64B1248))))))
theorem q64Bk : treeBlock 0 1259 (dagCheckNodeBin q64M q64G q64NB 1259 q64St q64Mv q64L q64S q64T) = true := by
  rw [← dagCheckNodeFastEq]
  exact q64Bf
theorem q64K : KnownBin q64C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q22Bin) q20Bin) q21Bin) q52Bin) q50Bin) q49Bin) q16Bin) q7Bin) q44Bin) q25Bin) q45Bin) q14Bin) q15Bin) q43Bin) q13Bin) q42Bin) q51Bin) q29Bin) q32Bin) q41Bin) q27Bin) q34Bin) q6Bin) q57Bin) q12Bin) q31Bin) q4Bin) q5Bin) q3Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64Bin : BinLower q64M q64W q64G 11 := by
  apply lowerDagBin _ _ _ _ q64A _ _ _ q64K _ (fun _ b hb => dagNodeBounds_mem b hb) q64R q64Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q64C.all (fun b => q64M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q65M : Word := 0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f
abbrev q65G : Word := qGoal &&& q65M
abbrev q65W : List Word := projectDAGStock q65M qBase [0, 1, 3, 5, 6, 7]
def q65F : Bound := (q65M, q65W, 10, q65G)
def q65E := unpackWitnesses q65W [66176, 328832, 594048, 868480, 1147008, 1413192]
abbrev q65N : List Word := normStock q65M q65W
def q65C : List Bound := [q3F, q2F, q37F, q6F, q15F, q7F, q25F, q9F, q8F, q54F, q17F, q44F, q35F, q46F]
def q65S : DagSample := (0x403080682401090060050a842290022042a1001080643019040442241a042610020806830522800c02432042230502c14090182c904a018240623018881028100a04209201048042051281442101808060240a0100940204402201209008201a0402090422100880520804221028100a010a0402810090480c0403009088, 56)
def q65L : DagLinkList := dagExtractLinks 0x8d823608d823608d823608d823418c0a3008c023008b862c18b022a18a062618906240888620187861e087061c087021c087021c087021c087021a18606180860216185820e4828a062800dfa37d0df027c01f007a11e617889d857411c847201c807201c617105c407101c407101be36e89b626a1da426809a006801a0068019e167819c167019a166819a066819a0660594264858e262898a0620574a5b11644588554750293654d052e34b812e04b052824719182441110043850e03f24f823830da33604d233388cc1318cc033000bc22f00ba12d0cac4298ca0322307e51c1c6e11a884b0101421000bc001 0x10c8404321030804042a1010c4284331410a04c42b1410ac50421101064404221310684c41013504c503690c0f2c503f9170fc43cb801410245c4010d102858402120ff0603c2100ee8303f3144ee832b900c8ecc50b79140f404c3e01b0f605c3eb164f4c513e2128ea8323da160f4c603a2102f203fbb00ccf202f3b008cca0113cc180f084c3b90a2d80403b4182d64403a81b0e804c351100e643c392130e0450361100de85035a100e284c371140d2441341100e043e3790c8ce041328100dc03e351140da4283610f8d6432352104d3060343140cec5033c180cc05c332100cac50320136c8c60322100c484029a102c0832301104c6433a20106be03fad00cc880212f807cb4013270104c40292f007cb2013268144860312c0084c2019304180bf0612f3168a4c422e9178b844e2d90f28e0422d4184b2c5a28b108b0852a4913a8c4422b81b4ac06c2a8178a804e29b142840312900bca2023188044a08402821209e4492080809cc502010c47c4302731609a8511f90c47a4302580f09802e25a1006c0212411309443e9e01009203224318088850212102764419c91008e43e2310c8680419881008a03e2011447c450223144868432091387e4431e91087843e1d90cc724321b810c6a03e1980cc62032213180744311c10c0824302031807ec501b10f07c8501ea100784409dc1c076c501d310272c601ca100708301bb1406c03c1a91006907019b1406406c98b180628401801745e05c16210044051170064420510c80841c01116b1445884a13a0c8564431510cc4a04f10010e3c03f8d00cc3002114807c5001393b1804e8408b80c42e0210580444905e92a1864c8491311244a4318b00882c01212007a4685011914240c6191316642c51112164428511021063643e8a90ce284320d90b82a4230a108a3e03e8700c83e02e0700883cc610e91783843e0d814a260320d3184328520c21002e8320b11782a4530a11482643e0910cc224320801781e0530701481a03e0600cc160328421461484b84a10c1444b04910c1043103908c0c04f02812c0804701810e0402f80808c0401f00804c0003f 14 5 13 8 1
def q65D : Forest := fun i => decodeNode 8 21 0x3141e18a0ea84c7142637b141950b0bc8485e8302eb145718b2ae84a5742c2b3181560c0a684c5321429c181480d8a404c5221e26a131210988c43e452192280f9148508843e4321921a104fa0c078c503a8301a2100cd8a064840312199700a4b4032590602b830953168a88bc5444e2a21e154184a58b452852290369481b0a40bc5204e296281400bca00465084826224933160850a24202e214201010f87c0643ec601d21f0d90c86c07c36c51194218cb180608602ec60166280b2140550802a4401462809b1004d08024830126280800f0408801d0700d6280681b0350801805d0c02e0600642d8a21284a092218490cc2403e12013094200411241c8620e01e0622802a164110a208841040170231840c8bc0643e0302901b184090a40484002419011178088a6044520221f0110cc088640405e020298101480807c040330201901112c04886024310121180813c04096020470102180807c040260203f00 i
def q65T := dagTraceTagsBin q65M 56 (dagTagBases q65N 0xfa9ae139f9cfc7172c649e3e3cfff1f7506373e3fee2f3ef87c6fe3f4f039efc0ffff13cfc1ffffd1108 0xba9aed1bffcfc7b78e711f3f5cfff7f752ef33f5fefafbeff3deff5ffff7defce7fffa4ffffffffdbbbd 56) 9 q65D
def q65St := dagTraceBin q65M q65N 9 q65D
def q65Mp0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 1, 2, 0, 4, 6, 5, 7] 0 i.val)
def q65Mi0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [3, 1, 2, 0, 4, 6, 5, 7] 0 i.val)
def q65Mv := dagMoves ([([qS4, qS8], q65Mp0, q65Mi0)] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q65A : DagMovesOK q65M q65G 256 q65Mv := dagMovesOfCheck (by decide +kernel)
def q65NB : Nat → List Bound := dagNodeBounds q65C.toArray 0x8c18c08c08b98b18b08b08b08b08b08b08b08b08a98a88a189989889889189088988887a87887887887186986186085985885184983381b80a7ec7e17d97d17c97ac79378277276975a74a73a71c7116fb6ea6da6c36b26b069b68a68167267065b65863c62360b5f35e95da5c35ab59358257955553b53152950c4fa4ea4e84d34c94c14b249b48345d43c4233f63db3ca3b33a239237b36334432b3133022f22e22c42a427d26325223b21c20a1ec1c51ab19a18316b15313411b1030e40cb0ba0a307d05c04301d003 0x700310300007230158029700000430191751311c310017230031701c13658301591110c10c93031872031011026536530104193420120002340a040420008573032068103893003169210332001301011048526531656257100101017c2020459340242010410216510a410a412042040602420a40a420158120b32012001120db2016102b01b4102db2 12 3 4
def q65Ck := dagCheckNodeFast q65M q65G q65NB 135 q65St q65Mv q65L q65S q65T
def q65RA (token : Nat) : Bool :=
  let s := rootState q65N 9 token
  !dagAllowedRootBin q65M q65E s.2.1 || dagLocalBin q65M q65G (dagKnownClosesBin q65G q65C) s ||
  dagRefBin q65M 135 q65St q65Mv (fun p tok => dagFindLink (q65L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q65RB0 : treeBlock 0 64 q65RA = true := by decide +kernel
theorem q65R : dagCheckRootsBin q65M q65G (dagKnownClosesBin q65G q65C) q65E (dagRefBin q65M 135 q65St q65Mv (fun p tok => dagFindLink (q65L p) tok) 0) q65N 9 = true := q65RB0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q65B0 : treeBlock 0 16 q65Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q65B16 : treeBlock 16 16 q65Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q65B32 : treeBlock 32 16 q65Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q65B48 : treeBlock 48 16 q65Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q65B64 : treeBlock 64 16 q65Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q65B80 : treeBlock 80 16 q65Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q65B96 : treeBlock 96 16 q65Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q65B112 : treeBlock 112 16 q65Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q65B128 : treeBlock 128 7 q65Ck = true := by decide +kernel
theorem q65Bf : treeBlock 0 135 q65Ck = true := (@treeBlock_merge 0 80 55 q65Ck (@treeBlock_merge 0 48 32 q65Ck (@treeBlock_merge 0 32 16 q65Ck (@treeBlock_merge 0 16 16 q65Ck q65B0 q65B16) q65B32) (@treeBlock_merge 48 16 16 q65Ck q65B48 q65B64)) (@treeBlock_merge 80 32 23 q65Ck (@treeBlock_merge 80 16 16 q65Ck q65B80 q65B96) (@treeBlock_merge 112 16 7 q65Ck q65B112 q65B128)))
theorem q65Bk : treeBlock 0 135 (dagCheckNodeBin q65M q65G q65NB 135 q65St q65Mv q65L q65S q65T) = true := by
  rw [← dagCheckNodeFastEq]
  exact q65Bf
theorem q65K : KnownBin q65C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q46Bin) q35Bin) q44Bin) q17Bin) q54Bin) q8Bin) q9Bin) q25Bin) q7Bin) q15Bin) q6Bin) q37Bin) q2Bin) q3Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q65Bin : BinLower q65M q65W q65G 10 := by
  apply lowerDagBin _ _ _ _ q65A _ _ _ q65K _ (fun _ b hb => dagNodeBounds_mem b hb) q65R q65Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q65C.all (fun b => q65M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q66M : Word := 0x303030303030303030303030303030303030303030303030303030303030303
abbrev q66G : Word := qGoal &&& q66M
abbrev q66W : List Word := projectDAGStock q66M qBase [0, 3, 4, 5, 6, 7]
def q66F : Bound := (q66M, q66W, 10, q66G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q66Bin : BinLower q66M q66W q66G 10 := dagShiftLowerBin (width := 256) [qS32, qS10, qS11] q65Bin (by decide +kernel)
def q67M : Word := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
abbrev q67G : Word := qGoal &&& q67M
abbrev q67W : List Word := projectDAGStock q67M qBase [0, 1, 3, 4, 5, 6, 7]
def q67E := unpackWitnesses q67W [66176, 328832, 594048, 860288, 1130624, 1409152, 1675336]
abbrev q67N : List Word := normStock q67M q67W
def q67C : List Bound := [q64F, q0F, q33F, q2F, q8F, q63F, q37F, q36F, q11F, q32F, q7F, q9F, q25F, q50F, q10F, q31F, q17F, q46F, q65F, q14F, q38F, q43F, q66F, q56F, q59F, q19F, q51F, q40F, q39F, q58F, q49F, q44F, q60F, q15F, q29F, q48F, q54F, q35F, q61F, q62F]
def q67S : DagSample := (0x124100920820860330c02c021304068805200a4400920426040b02034100224028820320128040821022010294004802230108c90c0402450098402c00413100c40483100c806120004810280020800900106840380122804320128860220522042a001a0890491088800220c24002310028060280c0a00622050a00011000a060a02412830190c02460900804406830184c0611010489058180c86012108a4142a1082490680522890c80c26042a1182c042230502c14090182c301a01824141a180e014120188c6031180444022100a03038108c44211201048042051281442201402050101808060240a0100940204201201209008201a0402090422100880520802110824100900c22004221028100a010a0402810090480c0403009088, 128)
def q67L : DagLinkList := dagExtractLinks 0x16640b32059902cc816640b32059902cc816640b32059902cc816640b32059902cc816640b32059902cc816640b32059902cc816640b32059902cc816640b32059902cc816640b32059902cc816640b32059902cc436601b2e159702cb8165c0b2e059702cb8165c0b2e059686cb036580b2c059602cb016580b2c059602cb016580b2c059586cac16560b2a0d9486ca416520b29059482ca416520b29059482ca416520b29059482ca416520b29059482ca416520b29059482ca036500b28059402ca016500b28059402ca016500b28059386c9c164e0b27059382c9c164e0b260d9302c9436481b24059202c8c36460b23059182c8c16460b23059182c8c16460b23059182c8836421b21059082c8416420b21059082c8416420b21059082c8416401b20058f86c78363a1b1d058e82c74163a0b1d058e82c74163a0b1d058e82c7036361b1a0d8d02c64362e2b160d8a0ac4c36241b110d8882c4416220b11058882c4416220b11058882c4416220b11058882c4416220b11058882c4416220b11058882c4416220b11058882c4416220b11058882c4416220b100d8802c3c361e0b0f058706c3816163b081d8402c1c36083b0405810ac0436020b000d7f0abf815e8aaf30d788abc415d85aec057602bb015d61aea0d7502ba815d02ae8057402ba015d00ae8057386b9c15ca2ae40d7186b8c15c60ae305708ab7875b63ad7256a8ab4875a02acf0d6706b3435962aca0d640ab20158e1ac7056382b0c95841ac0155e8eaf035761abb055d82ae835740ab90d5c82ae035700ab8055b0aad8156c0ab415588eab495562aaa0d5502aa435520aa9055406aa0154e1aa60d5286a8c55422a9f154d92a6835302a96154a0aa48551c4a8d0d4606a2475101a851d40929f494f43a771d39169c434d85a6a15348699c54ca2a6125300697474b81a5a152c0a95474a81a5215290294814a40a5205271293054980a4c05229e908746cca312d16928b034504a2425101287094361a1a0d0b8e85454262a120d078e83074142a0815030a810540239fe1cfd8e7dc93ec19f50cfa827d033e619f304f9827cc13e609f304f9067bc73dc19ed0cf6067ac33d229e714f20e79013c809e404f20279013c809e404f20279013c809e404f20278c33c229dd24ec9276033aa39d314e90674433a019d004e786734539819cb0ce506728139219c904e48271c538839c024df866f8337c09be04dc966dc536c19b604db026d0536619b20cd9026c8136409b204d9026c8136409b204d9026c8136219b104d8066bc335e09af04d7826b8335c09ae04d7026b8135c09ae04d60a6ac335609ab04d5826ac135609ab04d5826ac135419aa04d48669c534a29a504d206690134809a404d202690134429a10cd00667c333e099d14cd8a6683334099a04cc866603330099804cb8665c132c199604cb02654332819930cc9066481320298f0cc68a630331619881cc30a614330439810cc0065ecb2f4197a04bc865d872e829730cb9825c832e409710cb78a5b832da196b14b40e59092c2395e1cae0a56852b2195334a7925383290693e549d8e4e8326c493414990a4bc725e092f0497824a8b24e392514918a480723e191e0c8d8e464522e2917048a8a454122a0915048a82454122a0915048a824503222390e1c860a428521219061c820a40091fa38fb147b163cc71e228ef1477823b451d628eb0475823ac11d608eb0475823ac11d608eb0475823a831d408e90c74823a411d018e70c730639431c818e30c710638431c018e004700238011c008e004700238011c008e004700238011c008df0c6f8237c11bc18dd0c6d0e36051ae18d60c6a8634871a028cf0c668a328718a58c314618230c118608c20c600a2fc317a28bd045e822f0317428ba045c862e4117018b70c5b062d4316a08b40c59862c8316028ae1456862ac515038a51c5206290114808a4045202290114808a4045202290114808a4045202290114808a4045202290114808a30c5182288314408a20451022789136389b044d822683134089a044c86258712c0896044896240311c28873c438220c910608801c3d961d0f0e61865742f9a17450a898495c1faa0ec907038313c151e090d0369817240b820545024380d2c0492018700067fa33fa19fc08fe007ea33f485f986fcc07df3bee89f740fb437d90beb89f582f9a97c44be201ef10f6c67ae43d39de9c0f4267a00bcc9de5c4f2e079703c915e3c6f1e078d13c681e340f18178b0bc581e2c0f16078b03c581e14cf00577463b621d9caec4575e23ac19d3d2e9c174b1ba391d0c8e8417410ba005cf84e7067351b9a05ccc2e641724738e21c608e2466fea37aa5bbccdd836e4436e9db648da666cd336681b340d61d6ad1b5225a6d2d18f6863341119f4acea86740b37199990cc2565e1b2d11954aca626501b268d9248c8a4641231d1d8d88c6636320b18098b08c5616291314818948c4a06221b0f8d864cc2856130b061d7fdabf835f822f9957c06bde15ef02f6897a86bd215e142ef8977c0bac95d032e8017400ba005cd1ae39970c8b8225bf12df816f82b7a15bc0add856ec0b7605bb02dd816e82b7215b902db896dc0b6e05b702db816d44b6245af12d60d6ac2b4a65a122d08167c4b3c159d0acd0d6680b2e359512c8916440b1e258e0ac49561c4b0c158412c1096080b04057f1abf055ec6af6057b02bb915bd0ad265623aae955702aac654f3aa1b14fc8a7835391a9b0d4c4aa58552a12938d47d0a2e85151287993f269e884f30a780d3a4e9c854e11a6e1536089b004d70a64b9310a972b4b04a53a5279293634943a4795238291a148b124489218690634801a3e8d1e0a8ea346d423415188c8ba545732291513c689a244b122391114488624401a1e8d0ec4870343422188d0b86854442812128d08c4840341f0a0e0d06468320419020c810640824741012078503c0818340a12038d008a7fa53f541f890fc027d273e809f308f8c67c603dd31ee80f60a7aa33d501e90cf29078863c401df94ef0676c63b411d88cebc475453a621d110e804738439c01ce00e700732339521c90ce34a712438331bd24ddc66e07359b9aa90d448686e33c399260c5da6245307597f24be4a5dcb2e3596e98b512594a2c7196190b0c057872a9995290a80a53e129a294b8ca5824fb9277313724953449a723c8916bc8b4042d71fcd0f83079d23baa1d730e7246d72349119d38cd0c64ce322218b30c0a85ba62b1614e509d504d8825a912540918843e8204d0fe207d103c141cab0e0286c2033d219a20cb10650430ce16700a19044e020120eca06d48341414ac0831026d80858005e0001 0xc67118318c470c6411c119c46046601b519cc5c4661181199070466416318847046521011904604631181194c6046551f119147c463317118847c4623181188c6046231c118406c46001b11844604601181184c504603101180c424614181180c6045f017517d07045f61c1178c5045c2103165c80bfd01c70fc0613fc00c6ff8071c4001850f804145b41c1169080c5d023117404cc5d6201164c8045e013117807c45d61c9170c7ec5601a7154063baf018516c04945a010d0340413c800c5158029455008cebc02145b61c1169c80459023315c07940c0144fd804145400c6fdc0214580231161c804371140fd444045741c1158c70457318915907045661c30e047045001f11550804543202fdc08045552030e848044e0231155c80c4111c114808c44d01f30e447044c01f1151480c3d120112c08c454720311c470c4811c3110470c3c11c114cc804512201148c8045361e514906245161e514106844e3201130c6044b220113d06044f61f9134c7244e720113507044c31c1130c7244b7203118470c4a11c3114060be811c30c8460be412030b447044431c50f0c4144a11f512148044751c10f505043c314111907044a4181114c6044321c50ed050449023112485144232030c048044811c1120c614393106f9848044711c1104c71447318511847d44511f30d8460be211c30ac460bf111c10d8450be91202eb8470c2e1201110470441520111147043a41410e4c50443623110804c44111caeb04703af01030d4460bef11c10d446042901f6f9c480c3111c10f4460c0c01c110148c43f51f2fac480c3411c10f8c5cbec12010d0470be312030b047043c11810e908043d41810e4c8043831f10f0c6043b01710cc47043a118aeb446041801c5034070be511c30bc46043211810c448040c0202fc848043011c10bc470439118aeac46041701c6fb8470bed11c10e045241d01c6fd0470bf012010b8470bf312010b4470bea12010b047043710e10ac450be111c10a846043541890d8c6e42601bd070063c0811faeb8472c3551f10d505842a3142eb0470c25113509407d3ac01010a8c50c24113509007d43341c30c5062c2f41810c4c7142f31c30d0c6e43431a70b0c6242c31850a8c60c1b110506c07143361c30bd06042e3186eb447042301f70bd062430318d08806f41a018d0c946843172010c147042d41c10b0c7042f61c10a8c60bab11c108407d42e51c90b507242c31c902405d42b31b90a8c6242001bd064063bd4120109cc414294202f5c48042611810a105042731410a505842511c1090470428420109cc80bd512010a18794231189058062bd8120108846042761e5084462bd612010804604243185084c4142531c5098c4942031050954704234141084c504245201089050420314108d0804224181084c80420318107cc8041e320107cc6841e31a907087041d423106c880415120106887041d720106487041b41450710594194145069460419418106dc8041a51c1065070417414506146041741810614804174202f788804151201061c80be0220105848c414023104404c4177202f7c880410017105905040e01310590804154145055c804144141051080bd9120104805c4133125049050bda11c1041050bdb1201040c50bdc120103808c40f41f9044c7e41031caf7447240f3101038c8040d41c303106240c31c702807d40a0135035870c0b01f5031c8040b420102905040b720102987240911c0ea80404093185020070408418cea883d3aa1130fd04603f311c1014c613fb20c901cc713fa20c8fe4c5040642010110703f2120101d88c406017101588c3f82100fdcc504040170fc4460403323100d8804003200ffcc72402023100988040161f8fc04803bc0144ebc0503ef118100008c3ff00b0fb84603ed1180ff948c3fd51f0fb04703fc3170fac4703ea11c0fed48c3fa51f0fe0c703f90170fdd0703f631c4f4c0713c801c0fe006e3f70188fa44703e81180fd94803e71200f1408c3f67200f984703e511c0f480713e411c0f8c4703f510e0f884503e11180fb4c503f43120fc0c803f331c0fa8c403f241c4fcd0613ea3108efc04e3f231c8f94c403d810f4fbcc703f131a0f5c43d3e93180eb80603e13100f5843d3bb0144fc10633e53108f804433be0138ee80433ad0108fbd07c3e13100ee40513ac0140f84c403ee3138f84c423df110cef404e3b8010ceac0423ed41a0f9cc713e531c0fb0c6e3eb31a4fa8c623e33184f84c603de1104f440713e9418cf98c633d0018cfa14683e77200f994703e441c0f8cc703e561c0f84c603e441c8f8cc723e231b8f84c623cf018cf810803df41c0f790503dd1230f6444c3e07200f7d0703dc1230f7d0723db11f8f798723da11b0f758803dc3200f6cc603da3100f658723d841c4f590613d53138f61c803d641c0f5d07e3d641c8f558723d431f8f4d0603d35200f4908c3d12200f4dc803d021c0f3806c3d27200f3405c3cf21c0f3006c3d14148f410603cf4140f2c07c3cf4148f2806c3d17200f414703cf41c0f2406c3ce3140f30c403cb11c0f30c423ca1180f390623cd31b8f30c623c91188f100623cb4184f28c603c93108f210703c70174f218703c60176f19c803c63140f1d8713c64188f148713c57200f1046c3c43108f0c05c3c33140f08c4e3c13230f04c713c001c8f00c4e3bf01c0ef80703bd0180ef88703bf2188ef48603be61c0ef48603bd2188ef10803bb21c0ef14803ba2200ed008c3bc7200ee48703b821c0ee90803b841c0ee50723bb4148ec004c3ba7200ee54703b841c0ed808c3b301f0ee10723b501f8edcc803b761e4ed84623b51180ed8c803b53180ed0c803b47200ecc4703b331c8ec808c3b23200ec4c7e3b01180ec10603af31c0eb84703af41c0eb44703af61c0eb04603ab1180eb4c703ab3180eb90633ac3188ea803d3ad61c0eb10603ab3180eacc623aa1180ea9060a8c01c6a2c061b440144d080313a331c8ea407ea8b01c8e88872ba801f6e69c82ba50238e0804cb987208ea108e2bc1122e9808e3a701f2e5d8723964180e9808cb997208e950823a13208e54c503823100e9088e3a0220a9e8071b3b0184ce80413a300e6e49c803924140e8803cb918240e45060ba10270e8404c3a000f0e7c85c39e2130e7483ca760206ce007133701449d40413944240e4cc70b8f3188e3c871a7001c6dfc069b78018e77406139c0124e6c0432c901049c003137f00a4de00231dd0086a28081b4101c4e68051a8001049bc0311dc0084e7187239241c8e6dc8239a5208e45082399023aa0008239801f4e5c07c3960134e5404c39341c0e50863b3301c6df8069b77018e76c06133301048ac03137e00a4ddc0231db0084e4d870a7b01c6cf00613920124e440432c801048a803137d00a4dd80231da0086d64061b570144cc403126d0086d6046239001bad5c06238f5202ce4081b8101e4cc005126c0104dd0031a710084e3dc80a8f0206d180712c701449ac04137300c6a34021a920206d2007132f014483804137200c6a40021b3201c6df0069b75018e76406132e01049a803138d00a4e2c0231d100869e007138e0164cb40312690084e3587138c01b8e2dc8136b0230e2807ea7701c4e24069b79014ccb00312680086a7c071a9e0184cac0312670084e2587238801faa78072a7d0206d0007132a01448a404137100c6cf4021a9d0206d580713290144998041a9500c6d2c021a740206cd8071328014499404137000c4e1c02938601a6d0c05132700c4990021a6301c6c98061326010498c03138500a471402138401f8e0c08e36201f0e0804c37f41c0df8c803813188df0c6037b0230e0006e37a01b0dfd87237d31c8df987137d4188df0c6237c31c8ded47137a5184de94723785200de54783774240dd50703743240dc0c70b3512029c40903680230de1c823764208dccc82b4511c0db808ea8d0208d9807c3600134d7004c3777204dd947237541c8dc4c72b3f11c8db408c36501facf40723754208dc8c82b4711c0db008ea900208d9007c3747204dcd47237241c8dc0c72b5411c8dac08c36301fad2c0723714208dc0c82b5511c0da808ea950208d8807c35e0134dbd87936e4188db4c8036c3188dac88036a2188da407c3687208d9d88e36641c0d94c8236431c0d8c88236221c0d7445c3610170d8147235f41f8d78c72b5311c8d7407235c4188d6cc6eb52018ad68c7c35a317090044023f1140d00c813563184cd8c41a511202c544703551180d64c5ca541202c6047035810e0d5c0383485240d1948035651c0ce5050336314294c490b171200d50470a0e0242b1c08034f01f0d2c0703474200d150703554180cfcc813543184cd4c413531234d4848c3515230d4147ca8251b0cf888134f2184cd105134e0170d3404e34c00b2a0801c33d3204d2cc6134a0230d2403e348318ccb8c41b1911c0d1c4629d51180b9007133c31c4d18c63341310e954470345118a75c4602fa01c4ac403e1dd00cac8846033b31c4d10c69b21114296c480b2011c0ac003e1dc00c8d0cc493263106940470b141180c944703241180c8c47032211c0bc007d33a41c8d08c7ea5e11c8c8446031101fcbe4073341720a97448232011c0bbc06d31f1180c7846033c5200d014723334140cb8c50b1a1200cfc4729d611c0b8c081ac80200cf807e2ea01f0cf40721db010074403033c7200ced48c33a4160c98c50a591200c7447030f0234768040326314296048031c11c0c3808d3324140c98c50a521202c584701d901007140303334200ce50623324180cc0c8132e3200cb0c7c33831b8cdcc693363188ca0c61326318295848031b11c0cd44629d81180be00812e201c4b2407033401a4b5c06133361c4cc906232a318e96847031a1188c3007d2e601b8b840632c80188cc907232f31ce97c4723191180c2c07f2f701cccc54693181148b800533307204cbd47232941c8ca0c72a601200c5c4722e501f8b1c07232e61c4cb4c6e326318a95c4703161188c2807d2df018ccb187232b51fa9884722f601ccca94823294208ca0c82a611208c544702b70174c9cc7e32631ca9704723141180c2407f2f501cec8906fb2141bac81063b144188c9505f3244178c8d05331e4148c74c63322312cc84c49320310cc50c41ab511beaa446eaa8118e75c462aba117eae0453b0710febcc43330701bcbcc0632ba017cae00532b500fcaa403e2a800cc75c03231f5180c79060ab91146c69c8031d51c0c69050b1631c0c58c509d61202c1844d306023475804031c51c8c65050b1631c8c50c50b081134c1407f2f201cca9c0411d50100c6d87231a41c8c6506031831f8c5cc7331631c8c54c613143182aa847e9d811cabd044130401fcbc40732ed01b4ad004d3124200c40c8131331a4c34c41a41120281408031261e4c38c6330a3104c2046230f3204c44c49309310690c4803071180c41c8930f51c8c3105030a3140c184722de01c8a98040a0400c290848030e5240c2d050309314291049030511c281809030d61e4c3108030b4188c28c80309318a9144803041188b740623084200c1d0603063204c14c613043106815c8c3002204c0c8592ff21c4c0885b3012164bec85130061ecbfd8792ea61c4bf8c7aa0421e8bf8c80a042200bf0c622fd21b8bec862a067234bf0c782fb21e0be94802f84144bd08802dc1200be9c802f94164bd50512f321c0bdd4602f54180bc8880a061270be1c812f751c8bd907e2f541c8bc48722db11c8b5c0722f47200bcd4702f241c4bc50512f0312cbbc44a2a500c8bb84702ed11c2b180702ee31a4bb4c412ec1134a900322e72184ba88712eb2164ba98802e931a0b98c402e721a0ba4c722e821f8b9c872ac651b4b98c722e521ccb914802e34204b89051a492200b704802d30170b91c802df41469288802da0230b4004e2d401b4b8e0902e15180b7d060a4b2240b7849c2d90270b3c05c2e27208b854822e04238b7d082a4c2208b7448e2db120ab1847c2b31170b6008e2d70208b4405d2ce0170b78c812dd3104b3003e2dc7200b6d051a070230b2c04e2da4200b64c812d83106918480a070200b5d0512d60170b5404e2d451c0b1447c2ca00b0b4d8722d241fa91c4722d15180b414822cf4208b390502cd323a9204822cc0238b2c0821c70102af047c2ca0172b21c802c84142b0c08dabf0230b0c04d2bf0130b0403d2bd00f07140302c961c8b210722c731ceb1007fac601b4b0804d2c661c8b1406d2bc0074b11c822c34208b090502c13208b0008e1c30100afcc722be21f8af48721c320f470c44c2a001f2af006d2bc0134ae84702bb4140aed0582ba41c0ae48702b821c0ae58702b851c0ad44701c20100ad906e2b7318cad04622b30188ad8c401c100c0ad54702b441407000402b34140ac50702af2230ab487c2b221b8aac86c2aa01c0ac58722b041cc70883d2a90180abd4712ab5184ab886e1c120f0ab58722ac51f8aad4722aa61c8aa50601c020f69388802a30230aa08702a511f070844c2a201f293c8802a61230a9c8702a851c0a9d0702a411f070044c2a101f0a98c80a04020282808c2a541c0a904701c71130a8007c2a34202934480a0a020281048c2a241c0a844702a001c09dcc5029f312098847029e01209f4c9029d31c09d0c4026112028a40902210230a6807c29501c0a4908128f41c4a7506127431089804702020138a7148c29b51f0a5946c2913204a38c7129a31849cc8322724148a6405e2980130a5c02c29600709f10902904204a3507129541849c4c422940174a4c04e29231c89a8c4025f120088008c29101f8a400721d101009ecc8028f31c89c0c5028a31088e0081a2a0200a3807e28d01c87e80511dd0140a2404e28001089e8c8028c31e097846028b01e09bcc6025d120077006026331009704701c50100a29c8225b11c07e40512897208a20c8e28731f0a18c5c28231309e50822850238a1004c28300b0a0801c26e4180a0404c28072089fc08e27e01f09ed07127d418c9a8c4225a11c09f00631ff01387e00431db01089edc8027a423098cc4025911c07dc0511da01409e40491e3010498cc4025811c09e0c4e263310895c4601fe01387d80431d901089c107027741a09b0c8126a32009a0c7c27631b89d4c692743188994c61263318095847023702048ac08021c01f09cc06e27201a49c4062215018674406027061c89bd07326b31cc95446023a01f88d807322a01c89b804324011409b5469254114886405326c72049ad47226641c8994c7225311c886807e20e01c89a987126931b898cc62252118886006326861c899d47e23501cc999082265320894447023902388a408226431f898cc7225011808d007323f118097d07126241a498506325c4184968c70260318895cc60256310893044324510f48cc0711fd01387d40431d8010897dc8025c41c0960c70252310091043d25e41f897507325c41c8964c72255314096cc42250310090c43d23201cc7d00511d70140969870259418495cc60252310893c47124b110c7f004e1f3010c758042258418c95cc62250310893846324a110c8c40631fb01387c80431d501089598722554180950c7e25331cc948c722513184940c6024911048c007324f420093907024d1130931c8224b4208929070249414092048e24711f091844c24561c89110732434184908c7e2413138900c501f1010c90105023f31448f0c5123b20c88f506223e31b88f0c6223d41e08f0c7823a21008ed46923a31488e485323852048dd05223322008e209023641808d105023222008bc07c23441488c487022e01b08ddc8123651c88d507e23441c88c087221711c885407222d01b08cdc8023251c48c507023041488b006c22f418c8b8c6222d31088b046221601887c0042a2a72008a8c5022801b489806c1c501008ad87122a41888a4c63a2401ba744062227017689d871228418c89cc42a220188888042a25417c898c53225312c89187122331b888846c1ea0230880c7121f31a4884c5321c20c8874c6121b20c8881c8021d31a087d87221e31f8874c7221c61c886d47e21a21cc86105021201308610521ef114878c05221942388610822171208854082217414885846c20f0130855052214017884c04c21241cc844c7e210313883c0721c5010081803d20e31cc83007e9d101c8834c6920c20c881044c20b01b082804c20931f882008e1e401f081c04c20641cc814c4e20401c8804c8c20331b8800c6c1ff22008088621fe21807f407020151c480146120051c87fd8711fe21887f00621fe21c87ec0601fd61c87f08721fb21807e94801f842407d90701f522007a008c1fa72087dd0821f941487d08701e001307e1c811f751c87d90721f321c87bc4721ed023079c07e1e301c87d90821f221c07b008e1e601f07c48601f572087d14701f342087c90701eb023879407c1de01307c50601f011b07a808c1ef42087a408e1e401f07b98791ed32007b0c621eb11887a80801e901887a1c821e73208798c701e511c07900701e3420878808e1e101307810621df31b87784621dd41c076cc801d931807604701d1020072807c1c801b07140601dd61c87710731da31c875c4601cd01b470803d1db61c47690621d931887584621d401f4764c721d5118073006d1d861c875d0601d631c8754c601cb01b470003d1d432007400801d061f474d4691c8518474048c1d201b07458711d001f473c06e1c5018873805d1cd41c0730c701cb11c07100701ca61c872547e1c851c871146d1c411f071c04c1c601f87140721c401b470c03d1c24188704c6e1c0118a56c0711bf016456c0411b700c65680611be012456803195901c45cc06115901446d804117100c657c07115801446d40411bd00a46b0c721bc21fa33007395e018455c0411bb00a6695c821ba42086ac8828cb020e57407115601446d00410c900c431402195511c055445010611026918721aa31cc690c419b801f86e405e1b800f841801d9a3720a6d508e9b442086dd06e1b641886a4c831a331446d4c491b431044184489af023e6b808e8c5020a6c407d9b001f06cc06f1b201b85c40621b101746c005c1af00fc6b803e0c500ca5500618f601445500410f600c654c061170014454c0411ad00e6685c809ac4230684c501ac31206ac84218e210230c08195101c45440511aa01246a404310f010430c03109f00846388408c2020654007115001462380410c200c42380211a641c26590681a23202678c6299b318067888119b220065887c9a821b86a08691a7218e64486219121846388608c0020653807198a01a660c06386c01845380410c000c4628029183008c1b00211a661c86950731a131c86748738cd01ce5800611a4012468c04310e01042fc03118900a460802306b00845bc0510be00c4620029181008c1a80211a261c468506299b318864c8638c401c654806314d010427803118700a4600023069008666cc7219c21ce338073961018453004108d00c461802917f008c1a00211a051a467c069967014c52c0310bd0084679c8119d51c867107219231c86448728d3020659807314a01442f004117e00c633c02119b61c466886e199218c6388628c101c653c06314901042ec03119800a465c023063008465987219551fa35407319401645200310ba008464d08219232086448828d4020e5a007114701442e404117d00c658802119021f863c87318e21ca32807395c01845180410b800c463402918c008c17c02118b01245140310b700845b806114401442d804117c00c4629873189418862105218731c8618c6218501f861006e183720c609472181518860108217f41c85f8c8217d31c85f0c6296511c85ec08e17a020e33c08217901f85e007396201c85dc06e176018c5d404d17401305cd06117041805c804e17101085c106216f31442b043296c01ba3d80620ab11005bd46016e31842a844016901305b403e16c51885acc6e16a20e45a4c4216142005810701684188571060152320459cc69166318c53cc6114e31062c048093f11c059446286711804c008188d020048007190e01c059006e12601b058c069162018846006185f01803bc03e06c00c855106015341425084700fc01843d80600f7014458587115c4188540c6314931062c447094011884f407d11f018c39803316061c857d07f15e41f857507315c41c856d05f15a41785650531534148544c73158312c55cc49156310c518c418b311c850c46015511284f007f12f01cc4ac06d104017c3ec0530f400fc3b803e0e500cc1ac032154518854d06214211884780630ed00f839003306a00c8549c8115151c853505014f31c8524c508b2120050447213b02344d008c12401f847407310f01c838c04106901003ac03c0d900c418c030150520853105014f3208518c508b41208500470139023c4c408e12e020e2380820e201041a00400e800f035c03105f00c053987314d41c853106214b31f8528c7314931c8520c6e147318c518c621453178510c538b511c84fc46213801fc4b407312901bc48406e11c018c438062102017c3f405e0fa014c3cc04d93f61ca50946194041c850d0601424148504c7314031844fcc418f111fe39c47e8e111ce19c472901117e3e445392811364dc43f92c10cc4dc07f12c01cc4a006d101017c3e40530f100fc39c03e0e100cc19c03213e61e44f508013c41884ecc8113a31e44e4c6313831062b4480137118a22008011b018838003288861f44d946b13551a449946113421c44cc86b13221a43ac861131214c4c1c8112f51c84b907312d41444b087288812304684720df11084600720d901084ad07012a31a44a4c4112811c24280700de00c849d47e12651ca42946d1254164490873123216c4888590e82144484831120720847d48211e518847508311c41462b888211b123846848290a11f040046e0f811883c044e0dd110846408e118020845c06f11601b83dc062115017445005c113013c44804e0d7010844402d11000b243987210f31cc438c4190901fe42007e90701ce17c07290a01b443405f10c017842c05310a013442403f10800f841c03305f00c841801d10551f84110721033164408c4110111c84000720dc00c83fd06e0fe21243f48310fc61c83ed4720fa41443e48720f811c836c4420f701c83d94620f501b83d14720f341403c8c7e0f111c83c007205b01003bd8730ee41883b50520ec21f83ac8720ea21bc3a486e0e8218816c83d0e701883994820e551c83914620e342083890728af22083848720e0123837c4820de11f83744720dc11b836c46205b113036808e0d9020836007e0d701c835806e0ce42043350710d541a43510630ca4184310c800d33188304c600c031082d44700a5020627808009901f034806e0d101a43400630cf0188240061863018020c04e07c010c1b00420ce72043290720c231c82ecc400b411c825c07e09401cc238072071010418c0400cd720833108e0cb420c3290820c332082fcc500c931082e0c400b311c029c08e0a4020c27c08207b01441ac0500c8013831c0490c6010c31404206f010417c0400be31402b046008701b01a80500c461c430d0630c131882ecc420b2118824c06307f01381e804306901083090730c131c82e0c420b1118028c07307e01381e404306801082ac450078010c3018730bf41882f90520bd31f82f0c730bb31c82e8c6e0b9318c2e0c620b731782d8c530b011882a84520a601f828807309e01c825406e092018c234062085014c2d58720b441cc2cd0610b231c82c4c600b031082bc4730ae110c2b443d0a101cc1f404e077010c19c0420ac41442acc500aa31081d80430a951a42a0c690a7314c2988320a572042914730a341c82890520a121c824447207511482400720a001b01c405289e61c427d06309e310a26c06e89a018e18c06209d017427005c09b0138268043063010826587209851f825cc730963164254832094520c24d0820924148244482074114824008206f014823c04c08e41cc234c4208c01f822c07386301c822804e089010c17c04208800f421cc510863124215052073114821004e08361cc208c7e08131b8200c5e07f21c81f886207d01881f1c8307b51c81e908207941c81e106207721c81d886207512081d047207311881c808e07102081c007e06f01c81b804d06d01301b187306b41881a905206931c81a0c62067118819807f06501f819007306301c818806f06101b818006305f018817805f05d017817005305b00f613187285731fe158c7e85531ce10cc7205a317c164c5e058314c140c5204f21cc13084105720ec15883905520cc10c83181d01ce0d006103d014c0d004105400ec14c03905200cc09c03101d008c145462050318812c84104020c60d806303c01440cc04102300c407002384a61c413d06304a310a118862046210a06c071832018c0c804301b00c404c02104e41cc124c4284621c810c84281e01ce0d4061031010c068031010008410084203b01440c004301900c403402104d61cc13106204b4148128c72049318812087e04721cc11887204521b8110863043218810885e041214c10085281f01ce0dc06303a014c0bc04101800c40fc02903e008c02802183a61ce0ed47283c51880f506303c41440ecc5103a310e05847201610ca0e007e80d01ca0e406e82301880e404e02301080e003e00d00c80dd873036518c0d507203441880cd05203231cc0c4c63030314c0bcc4181711c80b846202d01fc0b007e02b01ce04007202a01bc0a406e028018c09c062026017c09405e024014c08c05202200fc08403e02000cc02803201f61cc07907301d418c07105301b31c8068c620193148060c42017118805845201501f805007301301c804806e011018c04006200f017803805300d014803004e00b010c028042804518e015063808414e018c63009314c020c43007218c018853005210c010833801018e008053003010c008033001008c00007f 17 5 14 11 1
def q67D : Forest := fun i => decodeNode 11 25 0x31721aa0b109947c7f2a3e3ed3171f618e0f710607946303ca61c1e380f8e5d87272c63f39661c1c9b900e4808c724e4038b3189c030e0df9c806eee4037461e5b720c4db98796d883436961f9b3b900d990706cc6393657201b220c0d50851696630b483185a308fad1847c68ca3834062319f8098cf847267aa4633951f19c98b8ce106066c63033601719a88c4cd046265e22932d10e19498dcc8905863c634b1c61c18da8d0c65c80630a3831861c18ba8e4c5907262c63931631b98a98c4c55058620c3cb0d61e5859892c2147060ea40306420182a0c0c14c8060a63030531a18098d4c01c805ee82caf472017928e0bc90705e4e402e27201702100b79c805b88402d931256ba0a0b58c7e59e6392cf3101671900b35870592e402c872016230e4b0cc6156a831aaa62314900b8a4588c51e02e28e620144b100a0187e4fe04627a00b13d29189dd47c4ee62e27652313a28f89d005c4e6037271018938b9009b04384cc62426341853098e4980c684be831a5b41f12d189c9610684ae63725731a52b98c495d0634aca3425572012a28e09518704a683925231c92918dc944c624a2e4024c41c925b0e4929880492640249318124988092187248ee4024541f92220e491187248463f24272011bb9008d9c80462a3823141c118a0c48b8c6e45c63122e41851698c08b4c4245ac3822b61c51420c48a1c8043662121731410a989c850c714246272102188ff30e07f48623f8e401f84148fab9007d14703e88391f361e4f719007b0c603d8e401e831c8f3190078cc7e3c48301df61c0eda0c67618703ae8301d73188eb20c070407e3788471b201f0d901186c108235e4471af00e4d680786ac04c35401e1aa2170d490986a483c352c391a57208d2290469008e34803e9a401f0d2009a69004c3484319a361c0d100926880433440371a07200cf00b266d8713320371997204cc00fc66187232a03f19500a4c900d264402931e03f18e0238c68098634c6231603718b61c8c530e262106231063918751c4c328e4615478308e411837204c0a8e4605082300e4097f51c8bfa0e45fd0822fc64117e61e4be20c45f0c802f863117c2200be10c45f007c2f6e4117a6238bd20e05e8c822f463817a2208bd10e05e805c2f2a3917641f8bb18e45d80722ec83117531b8ba98b85ccc5c2d021c16800e0b428e059d0602cc6309661234b3091859948c2caa3e1652184b280b859004e2c80161643184b1811858c03e2c66319621188b118c65844622c263495f3124ae98fc561c822aea3915311c8a980fc54c0722a6e401525230a920b054906229e63714f31a4a798c453c46229e03494f61c4a720e4535469298e4094b51c8a5b0e2528c6e294c3914951f8a4a90452108229064114831f8a398e451d05f28882f144414ca21896510c492886219445180a1a0c050d470284a3914161c8a020e450106028063f14031cca018e4500c6128063014031a49fb0f24f8c4927ae4493c51c89e29204e987927284013941889c99004e4c6227284013841809c19024e0c6127062093821649b90b64d885926cc3d93561e49a99004d086e26663c13221e09939004c1059260e4092e51c89720fc4b907225ce4012d51c096a0e24b505125a62592c11289618d24a4c41252226929216493b100494c7224643f12321c89198e4488873244e4012082408f390447548223a84711d42088e9902470c41238e4011b41448da100468c8123462091a41448c80b846404e232a3811861c88aa0fc455460228a41113420889a0a044cc8e22604711302088980b844987221e83910f31cc87b0e442c06d216e4110a42088520a0428c8221404710a31c88490fc424872212026907416081a0e04098701f4a380fa318c7a18803cd4701e48280f241407890dc3c18721de8398ef51c47690dc3b18721d4a3f0ea51c87530e43a10601d0a380e241c07119003850701be2380df42006da0e03644701b20380d931206b00903590611a8a460d351f06998c234c05e1a40260d200b06900383490611a002e8d001386818e433c07e19e0390cf31c86700fc33807219c63c0cd01e066b904329c821926470c931f06498b832408e1900260c800b064003832004c18ee410c602386300f831906318a0318c572006221183100491886270c241a06098dc304c691826310c101b86080d2304062182c390c041cc60008630146917ce408bd51c85eb0e22f0c6e178c390bb51f85da1042e8c8217463f0b931c85ca0d22d906316c6310b672005aa0fc2d10731688390b431085a30e02cd0611668318b231885930e42c506016263f0b131cc5898e42c4c611626300b142005820e02c044c160e410af420857a0e02bd05015e2470af11f05788982bd87215c8398ae41845718fc2b8c4e15c8280ab31445598dc2a507815063c0a851a45398a429c85314f0480a5720451a8e428d07e1468390a372005128e22890701448290a2418c5098c4284c421422310a161c44fa0c427cc6313e83189e31084f18a6274c4b13ac3889c31b84e08d826cc53134e4009861c84b98fc25cc7212ec3909651f84b10e625908e12684109341484908d824905212202f091013048a0e6240c7e12062709001c84818e6238c6911a41908d01b0460098230c7e11604708a01304520e6224c4e11203908931b84210c4211471106a3908261c44010e41fd8720fc43907e21803f39041f10520f8e4087b51c83da1041e9c820f0a3807842083c20e01e10600ee23607642083ab0f21ccc800e663107311883981001cc0620e6e4107132083898e01c44700e2038071420838011c1c004c0e083106e31b83708c41b98720d883986c61c43520c41a8c720d2c3906841803418e41a0c600d064006751a43300d81958710c803e86401b83200ba1910700c663806311c031b0e418947e0c4a3906201303080fc1800720c003686000f43020c4170c6e0b823105c01642d80921680290b043f05700a42ba10415805e0a801f05441b829a0c414cc490a662085301bc2980dc14c05d0a602e05300fc29807c14c0390a262405021082800921400430a043484e218c2730e413507309a02484d010c26b0e212d062096a3484901a424b90212147209083904861c42390dc11c86308e014847008c23b0e411947e08c02c846420822990411488208a43f04421cc2210e4110029088011844012421b0e610106208082904031c82018c410007e080037040720c1fa8e40fd46207e84103f41c81f99040fcc7207e63103f02381f81060fc07e07e03983f01b81f80c60fc04d07e02603f41841f009c0f804207c83103d51801d98c20ec03e076a3103a31b81d10720e8c4207283103831a41c18c60e046207003703801a41c00c40e187106cc3903541fc1aa0fc0d507306a839035417c1aa0bc0d505306a62583531241a98860d444a06aa3103441881a39020cd472066a4103232081930e60c107206083103031f81818e60c0c72060637030318c1818c40c0c5e060629830418017a0a40bcc7305e63082f310417b0f20b908005c83102e32041718f20b8c6305c62082e11881728d60b546905a43882d21ac1690d20b485305ae4082c51c81620e60b105105843902c41c01598d20acc4105623802b51f81528e40a905905443982a216c1510b20a8831054e41029520814a8c40a508305282882912381489040a408e05204102901bc1480dc0a405d05202e029013c14809c0a402d05201602931cc1418820a005f05002f028014c14009a0a003f05001f02800cc14003a0a147e04e839027316413988209c47204e03902741b813109209883104cc3902551c812a0a209487204a23902501c812a8c409006e048a3902341401198fc08c47204603902361cc1120c408905204443f02221c81110de08886e0444310220188112904085472042a31021420810a0e408487204224702112081088fc084472042237021118810811c08408204203f02101c81080dc08506904083182031881000dc080069040031820018810390207dc8203c84701e420c0f2104078c4203c02701e01240f008607804203cc3881c418c0e20e606cc72036c3981941880ca0a4064c7e03263981931c80c98dc064c6303263101931780c98a606587203083981841840c18e4060c6003062101811cc0c088606043d03082881731400b988405d46902c634816314c0b1064059c8102aa3981541c80aa0a405487202a036015418c0a188405005d02802e01401380a0086051872026a3f01331cc0998b204c832026a4181242080920a404848202404101201300920e6044c4202203f01101cc08809c04404302201e811314408189204105201e02700e61cc0698fc034c6e01a62f00d21c80690c403406201ae4180c51c806210403107201883100c21c80610c403048201823900c118806011c03008201803f00c01c806009a03004c018c3980b418805a0a402cc7201663100b11880580fe02c07e01603980b01c80580de02c06e01603180b01880580be02c05e01602980b00f40598be028c5e01462980a20ec05107202883301401d80a00e4050066029462012631009418c0420e601d87300a83100541480298e4014c6200a43f00521cc0290e401486e00a43180521880290bc01485300a42900500a4028046015063008828804314402188601004e00801f00461cc01a8c600d07200683100341480198e600cc6300662980331040188c400c07f00603f00301cc0180de00c06e00603180301880180be00c05e006029803014801807e00c03e00601980361cc0120e600906300482980231c80118c4008c5200462100211880108a400807e00403980201c80100dc00806300403100201780100a6008052004027002010c010084008c53002621801218c0090a6004843002419801010c00806600402300203f800 i
def q67T := dagTraceTagsBin q67M 128 (dagTagBases q67N 0xe37fe963fffbbee43d7a171c7f9cefc780b8b1e85434fbde52de4a6f8fe3defff5dfcfbfb1dbe547ec0701f3df3e3dfe2806f70462ff3ee903f5e898f3efe3ffefe869d5ba2c813ff4b8fd21fc7ffe3ffef7fefffffbffdfefafffff00fffff11f051e1bcd475fbaffc1ffffffd11108 0xfb7ffbfeffe5bbfe3d7ad77cfffcefc77fff7deaf457f9fe1edf127fcff5defff5dfeeffbfdb75c7ee872afbcf3f5dfec7feffffffbf67a1f3f5ed9bfbeff5ffefef9ff5fbadefbbf178fd84fdffff5ffef7fefffffbffdfefafffff367ffffabff9f71fffffffffffffffffffdbbbbd 128) 12 q67D
def q67St := dagTraceBin q67M q67N 12 q67D
def q67Mp0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [5, 4, 2, 3, 1, 0, 6, 7] 0 i.val)
def q67Mi0 (i : Fin 256) : Fin 256 := Fin.ofNat 256 (permuteAxes [5, 4, 2, 3, 1, 0, 6, 7] 0 i.val)
def q67Mv := dagMoves ([([qS32, qS10], q67Mp0, q67Mi0)] : List (DagMoveRecord 256))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67A : DagMovesOK q67M q67G 256 q67Mv := dagMovesOfCheck (by decide +kernel)
def q67NB : Nat → List Bound := dagNodeBounds q67C.toArray 0x8b08458422c0316008b00458022c0116008af8c57c22ba515c18ac2454d62a2515108a80c5312292714728a30c510a288114408a20450c6284314208a08c500627e313d289e0c4e8a2705137189b0c4d46268313318990c4c8226231301898044b8a258512a28950449ce2469122188e34464e22e51161888ac440621a710b2883a4410e206310128800c3fc61fa50fd087e0c3ec61f430f9187c0c3dc61ec30f5187a0c3cc61e430ef3876943aca1d250e818738c39c21ce10e708730c39461bcf0dc286d14360a1ae30d5286a0c35021a630d308698434c21a610d308698434c21a430d118680c338a19c10cd186594328619410c648619c308617c90bc285c9c2d5216290af2856942a8e15050a5385194288613ab09b284c942552124708e484614228a110508628428c20ca104308118400c1fc60fc307d183d941e0e0ec50742839141c820e4107118380c1b4e0da106858338c19860c8506318318418c20c61063083094178e0b49057382b0c14ce0a4304f38270c1346096504a18248c1242092104728212c100a07a7039481aa40cca062503018169c0aca05250272811a4084a03a901a380b24045601e500c380424018a0066fff47fda3fe85fee6ff347f72bfa91fcaafe327eeb3f6c9facafd427e733f2cdf906fc627e123f009f7a6fbb27dc93edc9f686fb227d6abea15f488f9f57cda3e649f2c6f9067c623e211f088f8047bf13df09ef44f7647ba13dc11ed88f6a27b39bd949ec46f5d57ad1bd5cdea86f5047a69bd2c9e906f4627a19bd085e804f3d379d1bcdcde686f3137971bcacde4caf2427909bc78de366f18378b13c509e226f0e378613c1d5e086f02277eabbe8ddeaaef0577623ba11dcc4ee427709bb805dba6ed767692bb3cdd968ec74761a3afd1d74aeb64757bbaa1dd46ae9f474f0ba619d26ae8e5744aba1c9d068e7f473d2b9d91ce2ae6d4734a39915cbeae5b472ba394d1c934e42771e338d5dc5cee2a4712ab8761c30ae1087071382cdc124e0547011b8045bfa8df946fb937d0dbe44df026f7137acdbce8de616f2137889bc04ddd36ebb37549ba64dcf46e5a3720db8c4dc336e0936fc9b7a4dba36dc136d4db682db316d81b6b4db564da926d393690db426d9f26ce1b65d5b2a4d9146c62b624db08ad8226bf9b5f0daf26d7636ba135c11ad88d6846b29b588dabe6d5d26ad935649aac6d5516a8a35351a946d4826a29b50c9a7acd358699934c49a5e4d2c3694234911a426d1e368c334511a244d10268623424da0a8d0236808b3f519f46cf73679a33c499d8acea26739b390d9c08cde266e1335d59a2cccd46642b314d9864cc0365e9b2e8d96c8cb33657a32ad19506ca53650a327c99386c98464a9b248d91e6c8d2644a321c990a4c81463ea31ec98ee8c734638931bc98d68c6836331318cd8c06c5e262e1316898ae6c5436289b138d8984c484620bb0f158726c345617ab0b498528c2546111b07cd8368c16560a130411816ac0926040b005d7f8abf755f92afbcd7d68be655f122f7557b28bd275e5baf1957848bba85db9aec95756eba475cf32e619722eb8c55c422e0216f6ab7385b7a2da956cc8b6245aeaad6156aa6b5235a812d3116926b4635a212d01167a6b39459aa2ccc96606b2e25959ac9956484b20458f12c6cd6324b172589a2c3d16186b0a258412c14d6028aff257c3abc215dc4aeb35741ab8995c04adb556c92b58d5a84ad045669ab28d58e6ac2555f22af095744ab8255a9aacc955e8aac35549aaa055488aa0454e9aa6c95324a9635499aa44951e4a8d254592a2855104a85354192a00d4f88a7a253aaa9c154d88a6845329a98154bc4a5a452c1294d549caa4c252422905d47a8a3b251c928d8d4648a3025169a8a8d4504a2445102287114308a1625099a840d41a6a0b25041a814d400a9fe24fc327cd53dca9ea44f23277993ad09d334e7a2734939289c634e1226fcd37869b844d9aa6bd1354a9a824d29a6851334e99734ca1a6489320498e24c52261cd304a97f34bc3a5c992e0496c44b3aa58d12bac95944aaa253d9296894744a21a4f2127449382499aa4bd1252c924548eba45d9226890f4483c23fe11f2c8f45476ba39611c0a8db546a3a33d5192c8c5445fb22e59168a8ae6454aa28d9138e89754492a226510a8881443f1a1e550ec68733437a21b0d0d08864442e42155d0a0a847941f4a0da1060c82c4412ba0851034e8173409a203d1014a8073401a1ffd0ff4a7f643f8a9fb14fcea7e433f099f78cfb487d373e729f1dcf84a7bf33de19edd4f5f07a783d0b1e69cf2c878ca3c3a9e094efc877953ba29dbd4ed6876743b1a1d6e0ea3474b63a149cedce6ac72f6394b1c89ce3507137386b1c160e00a6fb537b29bc18dd106e1736d39b554da0a6cd336429b0d4d7ca6b9535b19acccd5ac6a7635219a75cd2ec691634719a290d0aa682333ea99e14ce8866f5335a19994cc6665e532d999558c9ec64a5322318f98c6ee6307316218a10c44c61e430ca98550c22860c5303a97fe0bf685f742f74979dcbbd25db32eab1748cb9aa5c672e1216fccb74a5b642d9216b54b50a5a352cfa166d0b2e859252c7216254b0a858142bea15e50aec657242b7215a90acc856152aea15614aaa655142a6a1528ca86e540329d314d54a60a52b5292b147d8a34a51642892143cca1685074282193fd49f2c4f45278213b109ccc4e0626c41349899e64c8725fc92de095f04a87251a9266892a84914246a121d8906847b8239491b188cae45d822b391490898c445721ec10dd8862c4298213190890838c4148206410198800c3f881f9a8fb947d2a3e451ef30f5dc7a683cc71e3a8f09477aa3b851da20eb9875483a641ce50e520720838a61c320e0546f8a37751b9a0db946d0c36441afa8d6586aa835141a6a0d19c67b2339419aa0cc5065a83294192a0c85063a831a318aa8c45061a830a318320c0cc60062fa617b98bbe05d0e2e3516eb0b6145aa62d14166a0b1d8584a2bc615ba8acd055e82aa5151b8a79452b228d8142c0a0504f6c2765136c8999c4c0c25b5129c0940c49a62476121288f54470a2335117288a54444e21d5109d082a440e620070fc407d103d901e570efb076583a4e1cd50e3386fdc374a1b370d5c0699433ee19b40cab0632430ae17e70bd205ca02dc816a40b0c856d82aac15050a4405098278c1375097484a18244c11c608b304418212e101807d383d901e480ec6073a838941b500cec06340301817100b17055b0295813ec0969047b82258108a07e603bb81c940d8c065703028165c0a8a04f5023480f6406ec0325016a80a14046a01b800a38039800ee0007 0x10531011411ca4c304710a0c128500440810b1031100502810492890ca04a28104a30c10e0ca0ca10104228c04228d2840c10071cc1040cb2ca0430042ca68a2c700310720d1044040c91030c30c204a0c30c30840c420a4020ca2010531430440070c81c14c710a0c304104120118118b02518e28434e1c004418a00110602538404038d04d10438110a1cc10810b2ce0401c434e2c700110620d4c40c77882014ca2830c131304106184b04b20104820404304f20f04520400704120a04a04900124a00138404140b0411030414040c44013c528408910a04224c10224a0422432474df04334108d1d908530728434d1011e14c730928430910e2843452840c128410a4c31d50421000c44041d310e1ca2c50112871472844c30471094203002842c92c524008b34b5d02040cb35008524b25038928524418234d10d1c434a04b2c42ca00510a00510b2c50043881401010052c43440c14090c128b40128b0c12c41010cb40928b10b10b2843492854c71034010022d040740b68404b0c83470492832020044010901c011034940434c0444113011041010031000830010c508a24228a08910e78724318a38a1836492811c90c124324234a34908c0ca7824c724629e4c71ce1872432830492420c62800c714414220a14108a2840ca1832894c31c524300a1c52400c41422852811cd14c28d3040c52c438c0c704a34c0c214338200b1ce1470c02c20031c510e3032cb14a0c02c20010852c528100b4000852cb10228b10e2812c31c014404608d20a04610604020818d11508128430a05509508d10600220608020d54c24400304a1cc2400c11822840030473020440031c01030473021c33043020cb11a2c13000c60951c53043553070440021d31090c12891031c91031040d31c01074031846831052432430c94491030432422421d324308518a0c01c90d024114224114724a2432831ca0c318a0ca0db2432432480c31040ca04330330c0c32400830490c94080cf0801070c32c22890c91030471070d31010c764411a1ca0c208a0c22430836840c96842476844c764a0990c96490840c124124c0c40521c12470844d92422422430812450430041d31420430041c32012412610478090471c24cc85320c2603021460071c508c1d330a0804030020c10890c22431001020c00831130c01020d30ca1000832830020c00834c00831d30cc2810020cc1010030840490840c10892090d02410cc11024440904224c2443051803883863c428d20f04900804918d24634e04f20c0480625cd18804d2011883891972011892813891972011801c510424110c24310d30730110904d3c73443c40493020500473501d010d18a1c13883850402861c50401c434304604014e14101138d38d04c2cb38404c0ce34c1880c138504010728640c1130011c51082cb38520b00218004214b3850012c100214b08b10e2812c51c100418108d64600138210a3a01891c004e3c304e00608700304438d28438a34010118704d10600e04734c1801011cf30300108678600e04738700b04614c0870011070012042022c468b30004220614704c10d1423060040481cc04a0c730130364f1030474cc1031c810330120c0530c20cc4c330101904c0c13011c33010cc0440022000481094032412410060470042c11010c13c71c82c804b2070dc80f20f2031013c80483c13c804b00620f20e14b0081821480421002c70843c80438883c50081823c818900220888320f10600e1881892022500483ce00418810008820a1011010880413d93832192466413da6990016a10010c13c70c90401813013cc04130c18c0433010c130804a04820018104c00a18120920a00128018100620101204e10f0c140440438810178810304340f2c83c11033944880840cf0401880483c80533c70804081030d010f22204678404f78409011e3c14033cc04c4c71133c74cf04f0c305300304528408918a1462842091031422412852091810893001012423070c60891840c004c2422094051872482451823c140f3060890483c210904910f0c108930518724814608f2504c224518726514620a1cf0502440490c90c90cf44528400221504528404228530155328238b08a3442040052840c504a10620d11530204a10a14d10304d10d20014610418d04600a04d0443470014ca1442041ca38b28d10414728d2830441cc24528b18708a10e2d114010a1c12c42881401151c100228511114738b0060852c00841c10072841462480041e014c00e08a2c004a10b1c10042c53802c628200214a2ce08a11a2c11402d72040da2ce15f00a2c108028b0c501124200354b1000852842ce30500a10b1c014a10e2ca34434e2ca10500218314010a04d1000880052842c500400810a0052c500404500b0c500440c1c324128b4110401c51031802044502050831c02d14050c11c200440720310014b4011c01449002040830401d02d00c82c11c20c04043011060042080c40514c00d00110c118d1080040c604310d1400881030022000c120490020b0401810060401811800837c51c91832852431ca1462090c228724318a1c90c10c91470c624a5830051c919f1490020ca1857c91032852440d619f7c634a59f3432800852461480c228404008820634454504228128554245508d10518a1040022040022090c58c00861cd5452440020ca1c90c014219e3852480c01823820c04451c50804431c34450060850040d11d04420c014b6912c308014745014100b09544700511154010518d0801830880039081120051826c00c10863090400d64873070c10120850040463021060490c61c90031890c01161c31011c90c90c11820401900c52430890c91430021851805831c72430032851891c524300609b5872890ca24320624304b0070db2433460020c404224310008314c0800d60020d60022832020c200a1c30890c904500308520400308608a2431822812432040010838522440431c704010314208a24318224384418124304a0c91032410800880c20c90460c02413091010a14891810050820c910314a10524218304028700404518c0892040c10051820022080c404224024104714230c4850064c210108908429b0010831000830022032040020db0010831010020c06c21800862030022040400830842430021080c20490c80890c40482410022000831000830910030400830400831010020c02820c51000c20020c70020c70800c00834cc48500308008348c0400c22c11c90d10450891000880d22c81c90c40c11422521140892032501c82430890c40422400884082431012474182c81c32440490901010890c00883c518100e24a1c17ce80624100520e18900a3880cf2191470813885d924818100538f1c838500218e10520028218f1470c004438a0cd10d38f28414100609104d10310d04304f11014c08404304d1052003860811cd2865001050873c500818278e18014808e1470115021911411801020040881401144464480870052da44b2020051852c004245104700511134110018508008800220414600e0473cc0c100818248530400604200848204748500704200450748130220a1cc04808430114c1c00581800886060405c26001025c11830070451892c004734028604b00150681c1cf20b2033c11c13c850b0801887013c818200834f14470b2001828941422c80061820081402029070460082c31883ce0401889c300220200620601424220400609420f08101208805410701204220f04e1883d220004530804008650700148518c08300704e20c05218004810c04c1c00400862140021840060401811802812011802120060462012801880120404814043833c844f05440b0830062122040d43c100418804811250f0400c620118f20848f0433c804308601020b0c620f0834503c11431013d15033c050f0ca1461c91800441490840c00882c82830051891c01030521490850040523090831c94010051891c80cb1895cb20308014f18910304240f00a1522420842413c01012921490823c80022021030483d14c024344508a1050801918c500611514228448519509154508700418214a11f4952911560061123420161852840060974450080865401050862871401821a30050912874551401840970084421851800911d244714018214008745118500708b44b1400861c51c00914551421c01124551050060850021915d10850061001980980021474575101800851d11570047021980087050860185c261c44015708600219c0025dc5a31c30050891976c50060961c00c519600518261b7400c50861405920c74831401820181a40985c018245d1471405921821561870031405870c66c65870031460805835926c01420c51895804820d759214018201b08300609b61b1800830801465c50807436c55d20027436115101c00854897435050021a30471d40050864951401141827546000862004940851d21401d40860010981d84471404825064941401c10851800570860021dc7061c00881487001821d21c009451208700150504048708600250771418200120600509748200651140020248f1945d151d0050921d648500609d1400861405921c50121c20051821d11850027521d715c02018214059274651d0120851e6816752140 17 4 6
def q67Ck := dagCheckNodeFast q67M q67G q67NB 1128 q67St q67Mv q67L q67S q67T
def q67RA (token : Nat) : Bool :=
  let s := rootState q67N 12 token
  !dagAllowedRootBin q67M q67E s.2.1 || dagLocalBin q67M q67G (dagKnownClosesBin q67G q67C) s ||
  dagRefBin q67M 1128 q67St q67Mv (fun p tok => dagFindLink (q67L p) tok) 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67RB0 : treeBlock 0 64 q67RA = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67RB64 : treeBlock 64 64 q67RA = true := by decide +kernel
theorem q67R : dagCheckRootsBin q67M q67G (dagKnownClosesBin q67G q67C) q67E (dagRefBin q67M 1128 q67St q67Mv (fun p tok => dagFindLink (q67L p) tok) 0) q67N 12 = true := (@treeBlock_merge 0 64 64 q67RA q67RB0 q67RB64)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B0 : treeBlock 0 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B16 : treeBlock 16 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B32 : treeBlock 32 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B48 : treeBlock 48 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B64 : treeBlock 64 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B80 : treeBlock 80 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B96 : treeBlock 96 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B112 : treeBlock 112 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B128 : treeBlock 128 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B144 : treeBlock 144 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B160 : treeBlock 160 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B176 : treeBlock 176 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B192 : treeBlock 192 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B208 : treeBlock 208 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B224 : treeBlock 224 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B240 : treeBlock 240 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B256 : treeBlock 256 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B272 : treeBlock 272 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B288 : treeBlock 288 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B304 : treeBlock 304 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B320 : treeBlock 320 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B336 : treeBlock 336 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B352 : treeBlock 352 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B368 : treeBlock 368 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B384 : treeBlock 384 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B400 : treeBlock 400 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B416 : treeBlock 416 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B432 : treeBlock 432 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B448 : treeBlock 448 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B464 : treeBlock 464 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B480 : treeBlock 480 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B496 : treeBlock 496 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B512 : treeBlock 512 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B528 : treeBlock 528 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B544 : treeBlock 544 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B560 : treeBlock 560 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B576 : treeBlock 576 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B592 : treeBlock 592 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B608 : treeBlock 608 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B624 : treeBlock 624 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B640 : treeBlock 640 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B656 : treeBlock 656 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B672 : treeBlock 672 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B688 : treeBlock 688 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B704 : treeBlock 704 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B720 : treeBlock 720 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B736 : treeBlock 736 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B752 : treeBlock 752 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B768 : treeBlock 768 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B784 : treeBlock 784 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B800 : treeBlock 800 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B816 : treeBlock 816 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B832 : treeBlock 832 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B848 : treeBlock 848 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B864 : treeBlock 864 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B880 : treeBlock 880 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B896 : treeBlock 896 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B912 : treeBlock 912 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B928 : treeBlock 928 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B944 : treeBlock 944 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B960 : treeBlock 960 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B976 : treeBlock 976 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B992 : treeBlock 992 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B1008 : treeBlock 1008 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B1024 : treeBlock 1024 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B1040 : treeBlock 1040 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B1056 : treeBlock 1056 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B1072 : treeBlock 1072 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B1088 : treeBlock 1088 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B1104 : treeBlock 1104 16 q67Ck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67B1120 : treeBlock 1120 8 q67Ck = true := by decide +kernel
theorem q67Bf : treeBlock 0 1128 q67Ck = true := (@treeBlock_merge 0 576 552 q67Ck (@treeBlock_merge 0 288 288 q67Ck (@treeBlock_merge 0 144 144 q67Ck (@treeBlock_merge 0 80 64 q67Ck (@treeBlock_merge 0 48 32 q67Ck (@treeBlock_merge 0 32 16 q67Ck (@treeBlock_merge 0 16 16 q67Ck q67B0 q67B16) q67B32) (@treeBlock_merge 48 16 16 q67Ck q67B48 q67B64)) (@treeBlock_merge 80 32 32 q67Ck (@treeBlock_merge 80 16 16 q67Ck q67B80 q67B96) (@treeBlock_merge 112 16 16 q67Ck q67B112 q67B128))) (@treeBlock_merge 144 80 64 q67Ck (@treeBlock_merge 144 48 32 q67Ck (@treeBlock_merge 144 32 16 q67Ck (@treeBlock_merge 144 16 16 q67Ck q67B144 q67B160) q67B176) (@treeBlock_merge 192 16 16 q67Ck q67B192 q67B208)) (@treeBlock_merge 224 32 32 q67Ck (@treeBlock_merge 224 16 16 q67Ck q67B224 q67B240) (@treeBlock_merge 256 16 16 q67Ck q67B256 q67B272)))) (@treeBlock_merge 288 144 144 q67Ck (@treeBlock_merge 288 80 64 q67Ck (@treeBlock_merge 288 48 32 q67Ck (@treeBlock_merge 288 32 16 q67Ck (@treeBlock_merge 288 16 16 q67Ck q67B288 q67B304) q67B320) (@treeBlock_merge 336 16 16 q67Ck q67B336 q67B352)) (@treeBlock_merge 368 32 32 q67Ck (@treeBlock_merge 368 16 16 q67Ck q67B368 q67B384) (@treeBlock_merge 400 16 16 q67Ck q67B400 q67B416))) (@treeBlock_merge 432 80 64 q67Ck (@treeBlock_merge 432 48 32 q67Ck (@treeBlock_merge 432 32 16 q67Ck (@treeBlock_merge 432 16 16 q67Ck q67B432 q67B448) q67B464) (@treeBlock_merge 480 16 16 q67Ck q67B480 q67B496)) (@treeBlock_merge 512 32 32 q67Ck (@treeBlock_merge 512 16 16 q67Ck q67B512 q67B528) (@treeBlock_merge 544 16 16 q67Ck q67B544 q67B560))))) (@treeBlock_merge 576 288 264 q67Ck (@treeBlock_merge 576 144 144 q67Ck (@treeBlock_merge 576 80 64 q67Ck (@treeBlock_merge 576 48 32 q67Ck (@treeBlock_merge 576 32 16 q67Ck (@treeBlock_merge 576 16 16 q67Ck q67B576 q67B592) q67B608) (@treeBlock_merge 624 16 16 q67Ck q67B624 q67B640)) (@treeBlock_merge 656 32 32 q67Ck (@treeBlock_merge 656 16 16 q67Ck q67B656 q67B672) (@treeBlock_merge 688 16 16 q67Ck q67B688 q67B704))) (@treeBlock_merge 720 80 64 q67Ck (@treeBlock_merge 720 48 32 q67Ck (@treeBlock_merge 720 32 16 q67Ck (@treeBlock_merge 720 16 16 q67Ck q67B720 q67B736) q67B752) (@treeBlock_merge 768 16 16 q67Ck q67B768 q67B784)) (@treeBlock_merge 800 32 32 q67Ck (@treeBlock_merge 800 16 16 q67Ck q67B800 q67B816) (@treeBlock_merge 832 16 16 q67Ck q67B832 q67B848)))) (@treeBlock_merge 864 144 120 q67Ck (@treeBlock_merge 864 80 64 q67Ck (@treeBlock_merge 864 48 32 q67Ck (@treeBlock_merge 864 32 16 q67Ck (@treeBlock_merge 864 16 16 q67Ck q67B864 q67B880) q67B896) (@treeBlock_merge 912 16 16 q67Ck q67B912 q67B928)) (@treeBlock_merge 944 32 32 q67Ck (@treeBlock_merge 944 16 16 q67Ck q67B944 q67B960) (@treeBlock_merge 976 16 16 q67Ck q67B976 q67B992))) (@treeBlock_merge 1008 64 56 q67Ck (@treeBlock_merge 1008 32 32 q67Ck (@treeBlock_merge 1008 16 16 q67Ck q67B1008 q67B1024) (@treeBlock_merge 1040 16 16 q67Ck q67B1040 q67B1056)) (@treeBlock_merge 1072 32 24 q67Ck (@treeBlock_merge 1072 16 16 q67Ck q67B1072 q67B1088) (@treeBlock_merge 1104 16 8 q67Ck q67B1104 q67B1120))))))
theorem q67Bk : treeBlock 0 1128 (dagCheckNodeBin q67M q67G q67NB 1128 q67St q67Mv q67L q67S q67T) = true := by
  rw [← dagCheckNodeFastEq]
  exact q67Bf
theorem q67K : KnownBin q67C := (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (extendKnownBin (show KnownBin [] from fun _ h => False.elim (List.not_mem_nil h)) q62Bin) q61Bin) q35Bin) q54Bin) q48Bin) q29Bin) q15Bin) q60Bin) q44Bin) q49Bin) q58Bin) q39Bin) q40Bin) q51Bin) q19Bin) q59Bin) q56Bin) q66Bin) q43Bin) q38Bin) q14Bin) q65Bin) q46Bin) q17Bin) q31Bin) q10Bin) q50Bin) q25Bin) q9Bin) q7Bin) q32Bin) q11Bin) q36Bin) q37Bin) q63Bin) q8Bin) q2Bin) q33Bin) q0Bin) q64Bin)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67Bin : BinLower q67M q67W q67G 13 := by
  apply lowerDagBin _ _ _ _ q67A _ _ _ q67K _ (fun _ b hb => dagNodeBounds_mem b hb) q67R q67Bk
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · have h : q67C.all (fun b => q67M &&& b.1 == b.1) = true := by decide +kernel
    intro b hb
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
def q68M : Word := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev q68G : Word := qGoal &&& q68M
abbrev q68W : List Word := projectDAGStock q68M qBase [0, 1, 2, 3, 4, 5, 6, 7]
def q68E := unpackWitnesses q68W [68228, 330884, 563272, 858244, 1124484, 1394820, 1673348, 1937480]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q68Bin : BinLower q68M q68W q68G 14 := by
  apply essentialLiftBin (witnesses := q68E) (cut := q67M)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesBinOfCheck (old := q67W) (by decide +kernel)
  · exact q67Bin
  · decide +kernel
theorem binLowerEq {m m2 : Word} {s s2 : List Word} {t t2 : Word} {k : Nat}
    (hm : m = m2) (hs : s = s2) (ht : t = t2) (h : BinLower m s t k) : BinLower m2 s2 t2 k := by
  subst hm; subst hs; subst ht; exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootLower : BinLower (fullMask 256) qBase qGoal 14 :=
  binLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) q68Bin

end PEqualNP.Outside.L_meta_51974.Cert

namespace PEqualNP.Outside.L_meta_51974

open PEqualNP.CircuitLowerBounds

def upperGates : List Gate :=
  [⟨.or, [0, 1]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 15]⟩, ⟨.and, [4, 16]⟩, ⟨.or, [17, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [5, 19]⟩, ⟨.and, [20, 11]⟩, ⟨.or, [18, 21]⟩]

def graphList : List Nat := [0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7]

def edgeValue (s : List Bool) : Bool := decide (∃ i < graphList.length / 2,
  s.getD (graphList.getD (2*i) 0) false = true ∧ s.getD (graphList.getD (2*i+1) 0) false = true)

theorem upper_shape : ∀ g ∈ upperGates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  intro g h
  simp only [upperGates, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ⟨Or.inl rfl, by decide⟩ | exact ⟨Or.inr rfl, by decide⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem upper_sem (x : Fin 8 → Bool) :
    Circuit.eval ⟨upperGates, 22⟩ (List.ofFn x) = edgeValue (List.ofFn x) := by
  have h : ∀ a b c d e f g h : Bool,
      Circuit.eval ⟨upperGates, 22⟩ [a,b,c,d,e,f,g,h] = edgeValue [a,b,c,d,e,f,g,h] := by decide
  simp only [List.ofFn_succ, List.ofFn_zero]
  apply h

end PEqualNP.Outside.L_meta_51974

namespace PEqualNP.Outside.L_meta_51974
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_51974.Contraction

def truthInputs : List (BitVec 256) := Cert.qBase.map (BitVec.ofNat 256)
def truthGoal : BitVec 256 := BitVec.ofNat 256 Cert.qGoal

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem countBinary (lb : BinLower (fullMask 256) Cert.qBase Cert.qGoal 14)
    (gates : List Gate) (o : Nat) (hfan : FanInTwo ⟨gates, o⟩)
    (he : ∀ x : Fin 8 → Bool, Circuit.eval ⟨gates,o⟩ (List.ofFn x) = edgeValue (List.ofFn x)) :
    14 ≤ countNonNot gates := by
  let eb := gates.foldl hcsStep truthInputs
  have same : eb.getD o 0 = truthGoal := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let x : Fin 8 → Bool := fun k => j.testBit k.val
    have hbank : ∀ i : Fin 256, truthInputs.map (fun v => v.getLsbD i.val) =
        List.ofFn (fun k : Fin 8 => i.val.testBit k.val) := by decide +kernel
    have hgraph : ∀ i : Fin 256, truthGoal.getLsbD i.val =
        edgeValue (List.ofFn (fun k : Fin 8 => i.val.testBit k.val)) := by decide +kernel
    have bits := hcsFoldBits truthInputs ⟨j,hj⟩ gates hfan
    calc
      (eb.getD o 0).getLsbD j = (eb.map fun v => v.getLsbD j).getD o false := hcsGetDBit eb j o
      _ = edgeValue (List.ofFn x) := by
        dsimp only [eb]
        rw [bits, hbank ⟨j,hj⟩]
        exact he x
      _ = truthGoal.getLsbD j := (hgraph ⟨j,hj⟩).symm
  have hroot : truthInputs.map BitVec.toNat = Cert.qBase := by decide +kernel
  have hr : ∀ v ∈ truthInputs, AvBin (fullMask 256) Cert.qBase v.toNat := by
    intro v hv
    apply Or.inr (Or.inr (Or.inl ?_))
    rw [← hroot]
    exact List.mem_map_of_mem hv
  obtain ⟨vs, len, built, reach⟩ := hcsBuildsBin truthInputs Cert.qBase gates hr hfan
  have av : AvBin (fullMask 256) (vs ++ Cert.qBase) Cert.qGoal := by
    rw [show Cert.qGoal = truthGoal.toNat by decide +kernel, ← same, List.getD_eq_getElem?_getD]
    cases h : eb[o]? with
    | none => exact Or.inl rfl
    | some v => exact reach v (List.mem_of_getElem? h)
  exact (lb vs built av).trans len

theorem finish (lb : BinLower (fullMask 256) Cert.qBase Cert.qGoal 14)
    (gates : List Gate) (o : Nat)
    (hg : ∀ g ∈ gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (he : ∀ x : Fin 8 → Bool, Circuit.eval ⟨gates,o⟩ (List.ofFn x) = edgeValue (List.ofFn x)) :
    ∃ (out : List Gate) (p : Nat),
      (∀ g ∈ out, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧ out.length ≤ gates.length ∧
      ∀ x : Fin 8 → Bool, Circuit.eval ⟨out,p⟩ (List.ofFn x) = edgeValue (List.ofFn x) := by
  by_cases hn : ∃ g ∈ gates, g.op = .not
  · have hfan : FanInTwo ⟨gates,o⟩ := by
      intro g h
      obtain ⟨hop, len⟩ := hg g h
      refine ⟨?_, len⟩
      rcases hop with h | h | h <;> simp [h]
    have floor := countBinary lb gates o hfan he
    have used := countNonNot_le_sub hn
    refine ⟨upperGates,22,upper_shape,?_,upper_sem⟩
    change 15 ≤ gates.length
    omega
  · refine ⟨gates,o,?_,Nat.le_refl _,he⟩
    intro g h
    obtain ⟨hop, len⟩ := hg g h
    refine ⟨?_,len⟩
    rcases hop with h₁ | h₂ | h₃
    · exact Or.inl h₁
    · exact Or.inr h₂
    · exact (hn ⟨g,h,h₃⟩).elim

end PEqualNP.Outside.L_meta_51974

theorem PEqualNP.Outside.L_meta_51974 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gates o hg _ hu
  apply PEqualNP.Outside.L_meta_51974.finish _ gates o hg hu
  exact PEqualNP.Outside.L_meta_51974.Cert.rootLower
