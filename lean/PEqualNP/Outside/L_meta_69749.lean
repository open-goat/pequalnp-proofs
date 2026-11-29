import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69749_aux
noncomputable section

def FA : Nat := 0xffffffffffff
def FB : Nat := 0xffffffffffff
def FC : Nat := 0xfffffffffffffff
def TGOAL : Nat := 0x1ab38a3
def RQA : Nat := 0x801540008540
def RQB : Nat := 0x8212801008
def RQC : Nat := 0xa42120080a4801
def CQA : Nat := 0x38038007007
def CQB : Nat := 0x3000c00c00c0
def CQC : Nat := 0xc00c00c00300300

structure W where
  w : Nat
  nn : Nat
  pa : Nat
  pb : Nat
  pc : Nat
  sa : Nat
  sb : Nat
  sc : Nat

structure WE where
  u : W
  sfa : Nat
  sfb : Nat
  sfc : Nat

def eR0 : WE := ⟨⟨0x1f, 0xff8, 0x1001, 0x0, 0x0, 0xff8ff8, 0x0, 0x0⟩, 0xfc7fc7ff8ff8, 0xcfff3ff3ff3f, 0x3ff3ff3ffcffcff⟩
def eR1 : WE := ⟨⟨0x3e0, 0xfc7, 0x1001000000, 0x0, 0x0, 0xfc7fc7000000, 0x0, 0x0⟩, 0xfc7fc7ff8ff8, 0xcfff3ff3ff3f, 0x3ff3ff3ffcffcff⟩
def eR2 : WE := ⟨⟨0x3ff, 0xfc0, 0x1001001001, 0x0, 0x0, 0xfc0fc0fc0fc0, 0x0, 0x0⟩, 0xfc7fc7ff8ff8, 0xcfff3ff3ff3f, 0x3ff3ff3ffcffcff⟩
def eR3 : WE := ⟨⟨0x7c00, 0xf3f, 0x0, 0x1001001, 0x0, 0x0, 0xf3ff3ff3f, 0x0⟩, 0xfc7fc7ff8ff8, 0xcfff3ff3ff3f, 0x3ff3ff3ffcffcff⟩
def eR4 : WE := ⟨⟨0x7c1f, 0xf38, 0x1001, 0x1001001, 0x0, 0xf38f38, 0xf38f38f38, 0x0⟩, 0xfc7fc7ff8ff8, 0xcfff3ff3ff3f, 0x3ff3ff3ffcffcff⟩
def eR5 : WE := ⟨⟨0x7fe0, 0xf07, 0x1001000000, 0x1001001, 0x0, 0xf07f07000000, 0xf07f07f07, 0x0⟩, 0xfc7fc7ff8ff8, 0xcfff3ff3ff3f, 0x3ff3ff3ffcffcff⟩
def eR6 : WE := ⟨⟨0x7fff, 0xf00, 0x1001001001, 0x1001001, 0x0, 0xf00f00f00f00, 0xf00f00f00, 0x0⟩, 0xfc7fc7ff8ff8, 0xcfff3ff3ff3f, 0x3ff3ff3ffcffcff⟩
def R0E7 : List WE := [
  ⟨⟨0xf8000, 0xcff, 0x0, 0x1000000000, 0x1001, 0x0, 0xcff000000000, 0xcffcff⟩, 0xfc7fc7ff8ff8, 0xcfff3ff3ff3f, 0x3ff3ff3ffcffcff⟩,
  ⟨⟨0xf801f, 0xcf8, 0x1001, 0x1000000000, 0x1001, 0xcf8cf8, 0xcf8000000000, 0xcf8cf8⟩, 0xfc7fc7ff8ff8, 0xcfff3ff3ff3f, 0x3ff3ff3ffcffcff⟩,
  ⟨⟨0xf83e0, 0xcc7, 0x1001000000, 0x1000000000, 0x1001, 0xcc7cc7000000, 0xcc7000000000, 0xcc7cc7⟩, 0xfc7fc7ff8ff8, 0xcfff3ff3ff3f, 0x3ff3ff3ffcffcff⟩,
  ⟨⟨0xf83ff, 0xcc0, 0x1001001001, 0x1000000000, 0x1001, 0xcc0cc0cc0cc0, 0xcc0000000000, 0xcc0cc0⟩, 0xfc7fc7ff8ff8, 0xcfff3ff3ff3f, 0x3ff3ff3ffcffcff⟩,
  ⟨⟨0xffc00, 0xc3f, 0x0, 0x1001001001, 0x1001, 0x0, 0xc3fc3fc3fc3f, 0xc3fc3f⟩, 0xfc7fc7ff8ff8, 0xcfff3ff3ff3f, 0x3ff3ff3ffcffcff⟩,
  ⟨⟨0xffc1f, 0xc38, 0x1001, 0x1001001001, 0x1001, 0xc38c38, 0xc38c38c38c38, 0xc38c38⟩, 0xfc7fc7ff8ff8, 0xcfff3ff3ff3f, 0x3ff3ff3ffcffcff⟩,
  ⟨⟨0xfffe0, 0xc07, 0x1001000000, 0x1001001001, 0x1001, 0xc07c07000000, 0xc07c07c07c07, 0xc07c07⟩, 0xfc7fc7ff8ff8, 0xcfff3ff3ff3f, 0x3ff3ff3ffcffcff⟩,
  ⟨⟨0xfffff, 0xc00, 0x1001001001, 0x1001001001, 0x1001, 0xc00c00c00c00, 0xc00c00c00c00, 0xc00c00⟩, 0xfc7fc7ff8ff8, 0xcfff3ff3ff3f, 0x3ff3ff3ffcffcff⟩,
  ⟨⟨0x1f00000, 0x3ff, 0x0, 0x0, 0x1001001000000, 0x0, 0x0, 0x3ff3ff3ff000000⟩, 0x3c73c73f83f8, 0xff33f33f33f, 0x3ff3ff3ff0ff0ff⟩,
  ⟨⟨0x1f0001f, 0x3f8, 0x1001, 0x0, 0x1001001000000, 0x3f83f8, 0x0, 0x3f83f83f8000000⟩, 0x3c73c73f83f8, 0xff33f33f33f, 0x3ff3ff3ff0ff0ff⟩,
  ⟨⟨0x1f003e0, 0x3c7, 0x1001000000, 0x0, 0x1001001000000, 0x3c73c7000000, 0x0, 0x3c73c73c7000000⟩, 0x3c73c73f83f8, 0xff33f33f33f, 0x3ff3ff3ff0ff0ff⟩,
  ⟨⟨0x1f003ff, 0x3c0, 0x1001001001, 0x0, 0x1001001000000, 0x3c03c03c03c0, 0x0, 0x3c03c03c0000000⟩, 0x3c73c73f83f8, 0xff33f33f33f, 0x3ff3ff3ff0ff0ff⟩,
  ⟨⟨0x1f07c00, 0x33f, 0x0, 0x1001001, 0x1001001000000, 0x0, 0x33f33f33f, 0x33f33f33f000000⟩, 0x3c73c73f83f8, 0xff33f33f33f, 0x3ff3ff3ff0ff0ff⟩,
  ⟨⟨0x1f07c1f, 0x338, 0x1001, 0x1001001, 0x1001001000000, 0x338338, 0x338338338, 0x338338338000000⟩, 0x3c73c73f83f8, 0xff33f33f33f, 0x3ff3ff3ff0ff0ff⟩,
  ⟨⟨0x1f07fe0, 0x307, 0x1001000000, 0x1001001, 0x1001001000000, 0x307307000000, 0x307307307, 0x307307307000000⟩, 0x3c73c73f83f8, 0xff33f33f33f, 0x3ff3ff3ff0ff0ff⟩,
  ⟨⟨0x1f07fff, 0x300, 0x1001001001, 0x1001001, 0x1001001000000, 0x300300300300, 0x300300300, 0x300300300000000⟩, 0x3c73c73f83f8, 0xff33f33f33f, 0x3ff3ff3ff0ff0ff⟩,
  ⟨⟨0x1ff8000, 0xff, 0x0, 0x1000000000, 0x1001001001001, 0x0, 0xff000000000, 0xff0ff0ff0ff0ff⟩, 0xc70c70f80f8, 0xff03f03f03f, 0xff0ff0ff0ff0ff⟩,
  ⟨⟨0x1ff801f, 0xf8, 0x1001, 0x1000000000, 0x1001001001001, 0xf80f8, 0xf8000000000, 0xf80f80f80f80f8⟩, 0xc70c70f80f8, 0xff03f03f03f, 0xff0ff0ff0ff0ff⟩,
  ⟨⟨0x1ff83e0, 0xc7, 0x1001000000, 0x1000000000, 0x1001001001001, 0xc70c7000000, 0xc7000000000, 0xc70c70c70c70c7⟩, 0xc70c70f80f8, 0xff03f03f03f, 0xff0ff0ff0ff0ff⟩,
  ⟨⟨0x1ff83ff, 0xc0, 0x1001001001, 0x1000000000, 0x1001001001001, 0xc00c00c00c0, 0xc0000000000, 0xc00c00c00c00c0⟩, 0xc70c70f80f8, 0xff03f03f03f, 0xff0ff0ff0ff0ff⟩,
  ⟨⟨0x1fffc00, 0x3f, 0x0, 0x1001001001, 0x1001001001001, 0x0, 0x3f03f03f03f, 0x3f03f03f03f03f⟩, 0x7007038038, 0x3f03f03f03f, 0x3f03f03f03f03f⟩,
  ⟨⟨0x1fffc1f, 0x38, 0x1001, 0x1001001001, 0x1001001001001, 0x38038, 0x38038038038, 0x38038038038038⟩, 0x7007038038, 0x3f03f03f03f, 0x3f03f03f03f03f⟩,
  ⟨⟨0x1ffffe0, 0x7, 0x1001000000, 0x1001001001, 0x1001001001001, 0x7007000000, 0x7007007007, 0x7007007007007⟩, 0x7007000000, 0x7007007007, 0x7007007007007⟩
]
def R0E6 : List WE := eR6 :: R0E7
def R0E5 : List WE := eR5 :: R0E6
def R0E4 : List WE := eR4 :: R0E5
def R0E3 : List WE := eR3 :: R0E4
def R0E2 : List WE := eR2 :: R0E3
def R0E1 : List WE := eR1 :: R0E2
def R0E : List WE := eR0 :: R0E1
def eC0 : WE := ⟨⟨0x108421, 0xabf, 0x1000001, 0x0, 0x0, 0xabf000abf, 0x0, 0x0⟩, 0x7feabfff7abf, 0xff7ded7feff7, 0xf5bdedff7f5b7fe⟩
def eC1 : WE := ⟨⟨0x210842, 0xff7, 0x1000, 0x1000000001, 0x1000000, 0xff7000, 0xff7000000ff7, 0xff7000000⟩, 0x7feabfff7abf, 0xff7ded7feff7, 0xf5bdedff7f5b7fe⟩
def eC2 : WE := ⟨⟨0x318c63, 0xab7, 0x1001001, 0x1000000001, 0x1000000, 0xab7ab7ab7, 0xab7000000ab7, 0xab7000000⟩, 0x7feabfff7abf, 0xff7ded7feff7, 0xf5bdedff7f5b7fe⟩
def eC3 : WE := ⟨⟨0x421084, 0x7fe, 0x1000000000, 0x1000, 0x1, 0x7fe000000000, 0x7fe000, 0x7fe⟩, 0x7feabfff7abf, 0xff7ded7feff7, 0xf5bdedff7f5b7fe⟩
def eC4 : WE := ⟨⟨0x5294a5, 0x2be, 0x1001000001, 0x1000, 0x1, 0x2be2be0002be, 0x2be000, 0x2be⟩, 0x7feabfff7abf, 0xff7ded7feff7, 0xf5bdedff7f5b7fe⟩
def eC5 : WE := ⟨⟨0x6318c6, 0x7f6, 0x1000001000, 0x1000001001, 0x1000001, 0x7f60007f6000, 0x7f60007f67f6, 0x7f60007f6⟩, 0x7feabfff7abf, 0xff7ded7feff7, 0xf5bdedff7f5b7fe⟩
def eC6 : WE := ⟨⟨0x739ce7, 0x2b6, 0x1001001001, 0x1000001001, 0x1000001, 0x2b62b62b62b6, 0x2b60002b62b6, 0x2b60002b6⟩, 0x7feabfff7abf, 0xff7ded7feff7, 0xf5bdedff7f5b7fe⟩
def eC7 : WE := ⟨⟨0x842108, 0xded, 0x0, 0x1000000, 0x1000000000, 0x0, 0xded000000, 0xded000000000⟩, 0x7feabfff7abf, 0xff7ded7feff7, 0xf5bdedff7f5b7fe⟩
def eC8 : WE := ⟨⟨0x94a529, 0x8ad, 0x1000001, 0x1000000, 0x1000000000, 0x8ad0008ad, 0x8ad000000, 0x8ad000000000⟩, 0x7feabfff7abf, 0xff7ded7feff7, 0xf5bdedff7f5b7fe⟩
def eC9 : WE := ⟨⟨0xa5294a, 0xde5, 0x1000, 0x1001000001, 0x1001000000, 0xde5000, 0xde5de5000de5, 0xde5de5000000⟩, 0x7feabfff7abf, 0xff7ded7feff7, 0xf5bdedff7f5b7fe⟩
def C0E10 : List WE := [
  ⟨⟨0xb5ad6b, 0x8a5, 0x1001001, 0x1001000001, 0x1001000000, 0x8a58a58a5, 0x8a58a50008a5, 0x8a58a5000000⟩, 0x7feabfff7abf, 0xff7ded7feff7, 0xf5bdedff7f5b7fe⟩,
  ⟨⟨0xc6318c, 0x5ec, 0x1000000000, 0x1001000, 0x1000000001, 0x5ec000000000, 0x5ec5ec000, 0x5ec0000005ec⟩, 0x7feabfff7abf, 0xff7ded7feff7, 0xf5bdedff7f5b7fe⟩,
  ⟨⟨0xd6b5ad, 0xac, 0x1001000001, 0x1001000, 0x1000000001, 0xac0ac0000ac, 0xac0ac000, 0xac0000000ac⟩, 0x7feabfff7abf, 0xff7ded7feff7, 0xf5bdedff7f5b7fe⟩,
  ⟨⟨0xe739ce, 0x5e4, 0x1000001000, 0x1001001001, 0x1001000001, 0x5e40005e4000, 0x5e45e45e45e4, 0x5e45e40005e4⟩, 0x7feabfff7abf, 0xff7ded7feff7, 0xf5bdedff7f5b7fe⟩,
  ⟨⟨0xf7bdef, 0xa4, 0x1001001001, 0x1001001001, 0x1001000001, 0xa40a40a40a4, 0xa40a40a40a4, 0xa40a40000a4⟩, 0x7feabfff7abf, 0xff7ded7feff7, 0xf5bdedff7f5b7fe⟩,
  ⟨⟨0x1084210, 0xf5b, 0x0, 0x0, 0x1000000001000, 0x0, 0x0, 0xf5b000000f5b000⟩, 0x75aa1bf53a1b, 0xf53d4975af53, 0xf5bd49f53f5b75a⟩,
  ⟨⟨0x118c631, 0xa1b, 0x1000001, 0x0, 0x1000000001000, 0xa1b000a1b, 0x0, 0xa1b000000a1b000⟩, 0x75aa1bf53a1b, 0xf53d4975af53, 0xf5bd49f53f5b75a⟩,
  ⟨⟨0x1294a52, 0xf53, 0x1000, 0x1000000001, 0x1000001001000, 0xf53000, 0xf53000000f53, 0xf53000f53f53000⟩, 0x75aa1bf53a1b, 0xf53d4975af53, 0xf5bd49f53f5b75a⟩,
  ⟨⟨0x139ce73, 0xa13, 0x1001001, 0x1000000001, 0x1000001001000, 0xa13a13a13, 0xa13000000a13, 0xa13000a13a13000⟩, 0x75aa1bf53a1b, 0xf53d4975af53, 0xf5bd49f53f5b75a⟩,
  ⟨⟨0x14a5294, 0x75a, 0x1000000000, 0x1000, 0x1000000001001, 0x75a000000000, 0x75a000, 0x75a00000075a75a⟩, 0x75aa1bf53a1b, 0xf53d4975af53, 0xf5bd49f53f5b75a⟩,
  ⟨⟨0x15ad6b5, 0x21a, 0x1001000001, 0x1000, 0x1000000001001, 0x21a21a00021a, 0x21a000, 0x21a00000021a21a⟩, 0x75aa1bf53a1b, 0xf53d4975af53, 0xf5bd49f53f5b75a⟩,
  ⟨⟨0x16b5ad6, 0x752, 0x1000001000, 0x1000001001, 0x1000001001001, 0x752000752000, 0x752000752752, 0x752000752752752⟩, 0x75aa1bf53a1b, 0xf53d4975af53, 0xf5bd49f53f5b75a⟩,
  ⟨⟨0x17bdef7, 0x212, 0x1001001001, 0x1000001001, 0x1000001001001, 0x212212212212, 0x212000212212, 0x212000212212212⟩, 0x75aa1bf53a1b, 0xf53d4975af53, 0xf5bd49f53f5b75a⟩,
  ⟨⟨0x18c6318, 0xd49, 0x0, 0x1000000, 0x1001000001000, 0x0, 0xd49000000, 0xd49d49000d49000⟩, 0x548809d41809, 0xd41d49548d41, 0xd49d49d41d49548⟩,
  ⟨⟨0x19ce739, 0x809, 0x1000001, 0x1000000, 0x1001000001000, 0x809000809, 0x809000000, 0x809809000809000⟩, 0x548809d41809, 0xd41d49548d41, 0xd49d49d41d49548⟩,
  ⟨⟨0x1ad6b5a, 0xd41, 0x1000, 0x1001000001, 0x1001001001000, 0xd41000, 0xd41d41000d41, 0xd41d41d41d41000⟩, 0x548809d41809, 0xd41d49548d41, 0xd49d49d41d49548⟩,
  ⟨⟨0x1bdef7b, 0x801, 0x1001001, 0x1001000001, 0x1001001001000, 0x801801801, 0x801801000801, 0x801801801801000⟩, 0x548809d41809, 0xd41d49548d41, 0xd49d49d41d49548⟩,
  ⟨⟨0x1ce739c, 0x548, 0x1000000000, 0x1001000, 0x1001000001001, 0x548000000000, 0x548548000, 0x548548000548548⟩, 0x548008540008, 0x540548548540, 0x548548540548548⟩,
  ⟨⟨0x1def7bd, 0x8, 0x1001000001, 0x1001000, 0x1001000001001, 0x8008000008, 0x8008000, 0x8008000008008⟩, 0x548008540008, 0x540548548540, 0x548548540548548⟩,
  ⟨⟨0x1ef7bde, 0x540, 0x1000001000, 0x1001001001, 0x1001001001001, 0x540000540000, 0x540540540540, 0x540540540540540⟩, 0x540000540000, 0x540540540540, 0x540540540540540⟩
]
def C0E9 : List WE := eC9 :: C0E10
def C0E8 : List WE := eC8 :: C0E9
def C0E7 : List WE := eC7 :: C0E8
def C0E6 : List WE := eC6 :: C0E7
def C0E5 : List WE := eC5 :: C0E6
def C0E4 : List WE := eC4 :: C0E5
def C0E3 : List WE := eC3 :: C0E4
def C0E2 : List WE := eC2 :: C0E3
def C0E1 : List WE := eC1 :: C0E2
def C0E : List WE := eC0 :: C0E1

def st (n : Nat) (f : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => (Nat → Bool) → Bool) (fun g => g 0) (fun m _ g => g m) (Nat.succ n) f

def cov3 (a b c ra rb rc : Nat) : Bool :=
  Bool.rec false
    (Bool.rec false (Nat.beq (Nat.land c rc) rc) (Nat.beq (Nat.land b rb) rb))
    (Nat.beq (Nat.land a ra) ra)

def full3 (a b c : Nat) : Bool :=
  Bool.rec false
    (Bool.rec false (Nat.beq c FC) (Nat.beq b FB))
    (Nat.beq a FA)

def isA0 (w : Nat) : Bool :=
  Bool.rec
    (Nat.beq (Nat.mul (Nat.land w 31) 1082401) w)
    true
    (Nat.beq (Nat.mul (Nat.land w 1082401) 31) w)

def memW (zw : Nat) : List W → Bool :=
  List.rec false (fun x _ ih => Bool.rec ih true (Nat.beq zw x.w))

def revAppW : List W → List W → List W :=
  List.rec (fun r => r) (fun x _ ih r => ih (x :: r))

def stLW (l : List W) (f : List W → Bool) : Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun g => g []) (fun h t _ g => g (h :: t)) l f

def isGoalW : List W → Bool :=
  List.rec false (fun x t _ => List.rec (Nat.beq x.w TGOAL) (fun _ _ _ => false) t)

def cutA : List W → Nat := List.rec 0 (fun x _ ih => Nat.lor x.sa ih)
def cutB : List W → Nat := List.rec 0 (fun x _ ih => Nat.lor x.sb ih)
def cutC : List W → Nat := List.rec 0 (fun x _ ih => Nat.lor x.sc ih)

def twA : List W → Nat := List.rec 0 (fun x t ih => Nat.lor (Nat.land x.sa (cutA t)) ih)
def twB : List W → Nat := List.rec 0 (fun x t ih => Nat.lor (Nat.land x.sb (cutB t)) ih)
def twC : List W → Nat := List.rec 0 (fun x t ih => Nat.lor (Nat.land x.sc (cutC t)) ih)

def or4 (u : Nat) : Nat :=
  Nat.lor (Nat.lor u (Nat.shiftRight u 12)) (Nat.lor (Nat.shiftRight u 24) (Nat.shiftRight u 36))

def negF (ua ub uc : Nat) : Nat :=
  Nat.land 4095 (Nat.lor (Nat.lor (or4 ua) (or4 ub)) (Nat.lor (or4 uc) (Nat.shiftRight uc 48)))

def nzB (u sh bit : Nat) : Nat :=
  Bool.rec bit 0 (Nat.beq (Nat.land (Nat.shiftRight u sh) 4095) 0)

def posF (ua ub uc : Nat) : Nat :=
  Nat.lor
    (Nat.lor (Nat.lor (nzB ua 0 1) (nzB ua 12 2)) (Nat.lor (nzB ua 24 4) (nzB ua 36 8)))
    (Nat.lor
      (Nat.lor (Nat.lor (nzB ub 0 16) (nzB ub 12 32)) (Nat.lor (nzB ub 24 64) (nzB ub 36 128)))
      (Nat.lor (Nat.lor (nzB uc 0 256) (nzB uc 12 512))
               (Nat.lor (nzB uc 24 1024) (Nat.lor (nzB uc 36 2048) (nzB uc 48 4096)))))

def packFN (ua ub uc : Nat) : Nat :=
  Nat.lor (posF ua ub uc) (Nat.mul (negF ua ub uc) 8192)

def hitPair (f1 f2 : Nat) : Bool :=
  Bool.rec
    (Bool.rec true false (Nat.beq (Nat.land (Nat.land f1 f2) 0x1ffe000) 0))
    false
    (Nat.beq (Nat.land (Nat.land f1 f2) 0x1fff) 0)

def hitAny (f : Nat) : List Nat → Bool :=
  List.rec false (fun g _ ih => Bool.rec ih true (hitPair f g))

def rectLoop (uqa uqb uqc : Nat) : List W → List Nat → Bool :=
  List.rec (fun _ => false)
    (fun x _ ih seen =>
      st (packFN (Nat.land x.sa uqa) (Nat.land x.sb uqb) (Nat.land x.sc uqc)) fun fx =>
        Bool.rec (ih (fx :: seen)) true (hitAny fx seen))

def rectMask (ma mb mc : Nat) (ws : List W) : Bool :=
  st (Nat.land ma (Nat.xor (cutA ws) (twA ws))) fun uqa =>
  st (Nat.land mb (Nat.xor (cutB ws) (twB ws))) fun uqb =>
  st (Nat.land mc (Nat.xor (cutC ws) (twC ws))) fun uqc =>
    rectLoop uqa uqb uqc ws []

def tryZ (ih : Nat → List W → Bool) (e : Nat) (ws : List W) (thr : Nat)
    (a b : W) (sk rest : List W) (ba bb bc zw znn zpa zpb zpc : Nat) : Bool :=
  st zw fun zw =>
    Bool.rec false
      (Bool.rec
        (Bool.rec
          (st znn fun znn =>
           st zpa fun zpa =>
           st zpb fun zpb =>
           st zpc fun zpc =>
           st (Nat.mul zpa znn) fun zsa =>
           st (Nat.mul zpb znn) fun zsb =>
           st (Nat.mul zpc znn) fun zsc =>
           st (Nat.lor zsa ba) fun va =>
           st (Nat.lor zsb bb) fun vb =>
           st (Nat.lor zsc bc) fun vc =>
             let z : W := ⟨zw, znn, zpa, zpb, zpc, zsa, zsb, zsc⟩
             Bool.rec
               (Nat.rec false
                 (fun e1 _ =>
                   Bool.rec
                     (Bool.rec false
                       (stLW (revAppW sk rest) fun r => ih e1 (z :: b :: r))
                       (full3 (Nat.lor va b.sa) (Nat.lor vb b.sb) (Nat.lor vc b.sc)))
                     true
                     (Bool.rec false
                       (stLW (revAppW sk rest) fun r => ih e1 (z :: a :: r))
                       (full3 (Nat.lor va a.sa) (Nat.lor vb a.sb) (Nat.lor vc a.sc))))
                 e)
               true
               (Bool.rec false
                 (stLW (revAppW sk rest) fun r => ih e (z :: r))
                 (full3 va vb vc)))
          false
          (memW zw ws))
        false
        (isA0 zw))
      (Nat.ble thr zw)

def inner (ih : Nat → List W → Bool) (e : Nat) (ws : List W) (thr : Nat) (a : W) (post : List W) :
    Nat → Nat → Nat → List W → Bool :=
  List.rec (fun _ _ _ _ => false)
    (fun b rest ihB aa ab ac sk =>
      st (Nat.lor aa (cutA rest)) fun ba =>
      st (Nat.lor ab (cutB rest)) fun bb =>
      st (Nat.lor ac (cutC rest)) fun bc =>
        Bool.rec
          (Bool.rec
            (st (Nat.lor aa b.sa) fun naa =>
             st (Nat.lor ab b.sb) fun nab =>
             st (Nat.lor ac b.sc) fun nac => ihB naa nab nac (b :: sk))
            true
            (tryZ ih e ws thr a b sk rest ba bb bc
              (Nat.lor a.w b.w) (Nat.land a.nn b.nn)
              (Nat.lor a.pa b.pa) (Nat.lor a.pb b.pb) (Nat.lor a.pc b.pc)))
          true
          (tryZ ih e ws thr a b sk rest ba bb bc
            (Nat.land a.w b.w) (Nat.lor a.nn b.nn)
            (Nat.land a.pa b.pa) (Nat.land a.pb b.pb) (Nat.land a.pc b.pc)))
    post

def outer (ih : Nat → List W → Bool) (e : Nat) (ws : List W) (thr : Nat) (post : List W) :
    Nat → Nat → Nat → List W → Bool :=
  List.rec (fun _ _ _ _ => false)
    (fun a rest ihA aa ab ac pre =>
      Bool.rec
        (st (Nat.lor aa a.sa) fun naa =>
         st (Nat.lor ab a.sb) fun nab =>
         st (Nat.lor ac a.sc) fun nac => ihA naa nab nac (a :: pre))
        true
        (inner ih e ws thr a rest aa ab ac pre))
    post

def goPairs (ih : Nat → List W → Bool) (e : Nat) (ws : List W) : Bool :=
  List.rec false
    (fun h tl _ =>
      Bool.rec
        (outer ih e ws h.w tl h.sa h.sb h.sc [h])
        true
        (inner ih e ws 0 h tl 0 0 0 []))
    ws

def node : Nat → Nat → List W → Bool :=
  Nat.rec
    (fun _ ws => isGoalW ws)
    (fun _ ih e ws =>
      Bool.rec
        (Nat.rec
          (Bool.rec (goPairs ih 0 ws) false (rectMask FA FB FC ws))
          (fun _ _ => goPairs ih e ws)
          e)
        true
        (isGoalW ws))

def tryRoot (e : Nat) (a b : W) (rRem cPre cRest : List W)
    (ba bb bc zw znn zpa zpb zpc : Nat) : Bool :=
  st zw fun zw =>
    Bool.rec
      (st znn fun znn =>
       st zpa fun zpa =>
       st zpb fun zpb =>
       st zpc fun zpc =>
       st (Nat.mul zpa znn) fun zsa =>
       st (Nat.mul zpb znn) fun zsb =>
       st (Nat.mul zpc znn) fun zsc =>
       st (Nat.lor zsa ba) fun va =>
       st (Nat.lor zsb bb) fun vb =>
       st (Nat.lor zsc bc) fun vc =>
         let z : W := ⟨zw, znn, zpa, zpb, zpc, zsa, zsb, zsc⟩
         Bool.rec
           (Nat.rec false
             (fun e1 _ =>
               Bool.rec
                 (Bool.rec false
                   (stLW (revAppW cPre cRest) fun cr =>
                    stLW (revAppW rRem cr) fun rem => node 7 e1 (z :: b :: rem))
                   (full3 (Nat.lor va b.sa) (Nat.lor vb b.sb) (Nat.lor vc b.sc)))
                 true
                 (Bool.rec false
                   (stLW (revAppW cPre cRest) fun cr =>
                    stLW (revAppW rRem cr) fun rem => node 7 e1 (z :: a :: rem))
                   (full3 (Nat.lor va a.sa) (Nat.lor vb a.sb) (Nat.lor vc a.sc))))
             e)
           true
           (Bool.rec false
             (stLW (revAppW cPre cRest) fun cr =>
              stLW (revAppW rRem cr) fun rem => node 7 e (z :: rem))
             (full3 va vb vc)))
      false
      (isA0 zw)

def loopC (e : Nat) (a : W) (rRem : List W) (rba rbb rbc : Nat) (cItems : List W) :
    Nat → Nat → Nat → List W → Bool :=
  List.rec (fun _ _ _ _ => false)
    (fun b cRest ihC ca cb cc cPre =>
      st (Nat.lor rba (Nat.lor ca (cutA cRest))) fun ba =>
      st (Nat.lor rbb (Nat.lor cb (cutB cRest))) fun bb =>
      st (Nat.lor rbc (Nat.lor cc (cutC cRest))) fun bc =>
        Bool.rec
          (Bool.rec
            (st (Nat.lor ca b.sa) fun nca =>
             st (Nat.lor cb b.sb) fun ncb =>
             st (Nat.lor cc b.sc) fun ncc => ihC nca ncb ncc (b :: cPre))
            true
            (tryRoot e a b rRem cPre cRest ba bb bc
              (Nat.lor a.w b.w) (Nat.land a.nn b.nn)
              (Nat.lor a.pa b.pa) (Nat.lor a.pb b.pb) (Nat.lor a.pc b.pc)))
          true
          (tryRoot e a b rRem cPre cRest ba bb bc
            (Nat.land a.w b.w) (Nat.lor a.nn b.nn)
            (Nat.land a.pa b.pa) (Nat.land a.pb b.pb) (Nat.land a.pc b.pc)))
    cItems

def loopR (e : Nat) (cItems : List W) (rItems : List W) :
    Nat → Nat → Nat → List W → Bool :=
  List.rec (fun _ _ _ _ => false)
    (fun a rRest ihR ra rb rc rPre =>
      st (Nat.lor ra (cutA rRest)) fun rba =>
      st (Nat.lor rb (cutB rRest)) fun rbb =>
      st (Nat.lor rc (cutC rRest)) fun rbc =>
      stLW (revAppW rPre rRest) fun rRem =>
        Bool.rec
          (st (Nat.lor ra a.sa) fun nra =>
           st (Nat.lor rb a.sb) fun nrb =>
           st (Nat.lor rc a.sc) fun nrc => ihR nra nrb nrc (a :: rPre))
          true
          (loopC e a rRem rba rbb rbc cItems 0 0 0 []))
    rItems

def rootRC (e ra rb rc : Nat) (rItems : List W) (ca cb cc : Nat) (cItems : List W) : Bool :=
  Bool.rec false
    (Nat.rec
      (stLW (revAppW rItems cItems) fun allW =>
        Bool.rec (loopR 0 cItems rItems 0 0 0 []) false (rectMask FA FB FC allW))
      (fun _ _ => loopR e cItems rItems 0 0 0 [])
      e)
    (full3 (Nat.lor ra ca) (Nat.lor rb cb) (Nat.lor rc cc))

def stepEx (k : Nat → Nat → Nat → List W → Bool) (ra rb rc : Nat) :
    List WE → Nat → Nat → Nat → Nat → List W → Bool :=
  List.rec
    (fun need ca cb cc acc =>
      Nat.rec (Bool.rec false (k ca cb cc acc) (cov3 ca cb cc ra rb rc)) (fun _ _ => false) need)
    (fun x _ ihU need ca cb cc acc =>
      Nat.rec
        (Bool.rec false (k ca cb cc acc) (cov3 ca cb cc ra rb rc))
        (fun need1 _ =>
          Bool.rec false
            (Bool.rec
              (ihU need ca cb cc acc)
              true
              (st (Nat.lor ca x.u.sa) fun nca =>
               st (Nat.lor cb x.u.sb) fun ncb =>
               st (Nat.lor cc x.u.sc) fun ncc => ihU need1 nca ncb ncc (x.u :: acc)))
            (cov3 (Nat.lor ca x.sfa) (Nat.lor cb x.sfb) (Nat.lor cc x.sfc) ra rb rc))
        need)

def anyExact (xs : List WE) (ra rb rc target : Nat) (k : Nat → Nat → Nat → List W → Bool) : Bool :=
  st ra fun ra => st rb fun rb => st rc fun rc => stepEx k ra rb rc xs target 0 0 0 []

def stepUp (ra rb rc : Nat) : List WE → Nat → Nat → Nat → Nat → Bool :=
  List.rec
    (fun _ ca cb cc => cov3 ca cb cc ra rb rc)
    (fun x _ ihU rem ca cb cc =>
      Bool.rec
        (Nat.rec false
          (fun rem1 _ =>
            Bool.rec false
              (Bool.rec (ihU rem ca cb cc) true
                (st (Nat.lor ca x.u.sa) fun nca =>
                 st (Nat.lor cb x.u.sb) fun ncb =>
                 st (Nat.lor cc x.u.sc) fun ncc => ihU rem1 nca ncb ncc))
              (cov3 (Nat.lor ca x.sfa) (Nat.lor cb x.sfb) (Nat.lor cc x.sfc) ra rb rc))
          rem)
        true
        (cov3 ca cb cc ra rb rc))

def anyUpto (xs : List WE) (ra rb rc maxK : Nat) : Bool :=
  st ra fun ra => st rb fun rb => st rc fun rc => stepUp ra rb rc xs maxK 0 0 0


def ALL25 : Nat := 0x1ffffff

def pIdx : List Nat := [0, 1, 5, 7, 11, 12, 13, 16, 17, 19, 21, 23, 24]
def nIdx : List Nat := [2, 3, 4, 6, 8, 9, 10, 14, 15, 18, 20, 22]

def pAt (i : Nat) : Nat := pIdx.getD i 0
def nAt (j : Nat) : Nat := nIdx.getD j 0

def b01 (b : Bool) : Nat := if b then 1 else 0

def pack4B (b0 b1 b2 b3 : Bool) : Nat :=
  b01 b0 + 4096 * (b01 b1 + 4096 * (b01 b2 + 4096 * b01 b3))

def pack5B (b0 b1 b2 b3 b4 : Bool) : Nat :=
  b01 b0 + 4096 * (b01 b1 + 4096 * (b01 b2 + 4096 * (b01 b3 + 4096 * b01 b4)))

def mkNN (w : Nat) : Nat :=
  b01 (!w.testBit 2) + 2 * (b01 (!w.testBit 3) + 2 * (b01 (!w.testBit 4) + 2 * (b01 (!w.testBit 6) +
  2 * (b01 (!w.testBit 8) + 2 * (b01 (!w.testBit 9) + 2 * (b01 (!w.testBit 10) + 2 * (b01 (!w.testBit 14) +
  2 * (b01 (!w.testBit 15) + 2 * (b01 (!w.testBit 18) + 2 * (b01 (!w.testBit 20) + 2 * b01 (!w.testBit 22)))))))))))

def mkPA (w : Nat) : Nat := pack4B (w.testBit 0) (w.testBit 1) (w.testBit 5) (w.testBit 7)
def mkPB (w : Nat) : Nat := pack4B (w.testBit 11) (w.testBit 12) (w.testBit 13) (w.testBit 16)
def mkPC (w : Nat) : Nat := pack5B (w.testBit 17) (w.testBit 19) (w.testBit 21) (w.testBit 23) (w.testBit 24)

def mkW (w : Nat) : W :=
  let nn := mkNN w
  let pa := mkPA w
  let pb := mkPB w
  let pc := mkPC w
  ⟨w, nn, pa, pb, pc, Nat.mul pa nn, Nat.mul pb nn, Nat.mul pc nn⟩

theorem brec_eq {α : Type} (x y : α) (c : Bool) : (Bool.rec x y c : α) = if c = true then y else x := by
  cases c <;> rfl

theorem brec_or (x : Bool) (c : Bool) : Bool.rec x true c = (c || x) := by
  cases c <;> rfl

theorem brec_and (y : Bool) (c : Bool) : Bool.rec false y c = (c && y) := by
  cases c <;> rfl

theorem st_eq (n : Nat) (f : Nat → Bool) : st n f = f n := by
  cases n <;> rfl

theorem stLW_eq (l : List W) (f : List W → Bool) : stLW l f = f l := by
  cases l <;> rfl

theorem revAppW_eq (l r : List W) : revAppW l r = l.reverse ++ r := by
  induction l generalizing r with
  | nil => rfl
  | cons x l ih =>
    change revAppW l (x :: r) = (x :: l).reverse ++ r
    rw [ih, List.reverse_cons, List.append_assoc, List.singleton_append]

theorem nl_eq (a b : Nat) : Nat.land a b = a &&& b := rfl
theorem no_eq (a b : Nat) : Nat.lor a b = a ||| b := rfl
theorem nx_eq (a b : Nat) : Nat.xor a b = a ^^^ b := rfl
theorem nm_eq (a b : Nat) : Nat.mul a b = a * b := rfl
theorem sr_eq (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl

theorem pack4B_land : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : Bool,
    pack4B (a0 && b0) (a1 && b1) (a2 && b2) (a3 && b3) = Nat.land (pack4B a0 a1 a2 a3) (pack4B b0 b1 b2 b3) := by
  decide +kernel

theorem pack4B_lor : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : Bool,
    pack4B (a0 || b0) (a1 || b1) (a2 || b2) (a3 || b3) = Nat.lor (pack4B a0 a1 a2 a3) (pack4B b0 b1 b2 b3) := by
  decide +kernel

theorem pack5B_land : ∀ a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Bool,
    pack5B (a0 && b0) (a1 && b1) (a2 && b2) (a3 && b3) (a4 && b4) =
      Nat.land (pack5B a0 a1 a2 a3 a4) (pack5B b0 b1 b2 b3 b4) := by
  decide +kernel

theorem pack5B_lor : ∀ a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Bool,
    pack5B (a0 || b0) (a1 || b1) (a2 || b2) (a3 || b3) (a4 || b4) =
      Nat.lor (pack5B a0 a1 a2 a3 a4) (pack5B b0 b1 b2 b3 b4) := by
  decide +kernel

theorem mkPA_land (a b : Nat) : mkPA (Nat.land a b) = Nat.land (mkPA a) (mkPA b) := by
  simp only [mkPA, nl_eq, Nat.testBit_and]; exact pack4B_land _ _ _ _ _ _ _ _

theorem mkPB_land (a b : Nat) : mkPB (Nat.land a b) = Nat.land (mkPB a) (mkPB b) := by
  simp only [mkPB, nl_eq, Nat.testBit_and]; exact pack4B_land _ _ _ _ _ _ _ _

theorem mkPC_land (a b : Nat) : mkPC (Nat.land a b) = Nat.land (mkPC a) (mkPC b) := by
  simp only [mkPC, nl_eq, Nat.testBit_and]; exact pack5B_land _ _ _ _ _ _ _ _ _ _

theorem mkPA_lor (a b : Nat) : mkPA (Nat.lor a b) = Nat.lor (mkPA a) (mkPA b) := by
  simp only [mkPA, no_eq, Nat.testBit_or]; exact pack4B_lor _ _ _ _ _ _ _ _

theorem mkPB_lor (a b : Nat) : mkPB (Nat.lor a b) = Nat.lor (mkPB a) (mkPB b) := by
  simp only [mkPB, no_eq, Nat.testBit_or]; exact pack4B_lor _ _ _ _ _ _ _ _

theorem mkPC_lor (a b : Nat) : mkPC (Nat.lor a b) = Nat.lor (mkPC a) (mkPC b) := by
  simp only [mkPC, no_eq, Nat.testBit_or]; exact pack5B_lor _ _ _ _ _ _ _ _ _ _

theorem b01_le (b : Bool) : b01 b ≤ 1 := by cases b <;> decide
theorem b01_bit0 (b : Bool) : (b01 b).testBit 0 = b := by cases b <;> rfl

theorem two_mul_add_bit0 (b : Bool) (r : Nat) : (b01 b + 2 * r).testBit 0 = b := by
  rw [Nat.testBit_zero]; cases b <;> simp [b01]

theorem two_mul_add_succ (b : Bool) (r k : Nat) : (b01 b + 2 * r).testBit (k + 1) = r.testBit k := by
  rw [Nat.testBit_succ]
  have hb := b01_le b
  have hdiv : (b01 b + 2 * r) / 2 = r := by omega
  rw [hdiv]

theorem mkNN_lt (w : Nat) : mkNN w < 4096 := by
  unfold mkNN
  have h0 := b01_le (!w.testBit 2); have h1 := b01_le (!w.testBit 3)
  have h2 := b01_le (!w.testBit 4); have h3 := b01_le (!w.testBit 6)
  have h4 := b01_le (!w.testBit 8); have h5 := b01_le (!w.testBit 9)
  have h6 := b01_le (!w.testBit 10); have h7 := b01_le (!w.testBit 14)
  have h8 := b01_le (!w.testBit 15); have h9 := b01_le (!w.testBit 18)
  have h10 := b01_le (!w.testBit 20); have h11 := b01_le (!w.testBit 22)
  omega

theorem mkNN_bit (w k : Nat) : (mkNN w).testBit k = (decide (k < 12) && !(w.testBit (nAt k))) := by
  by_cases hk : k < 12
  · rw [decide_eq_true hk, Bool.true_and]
    unfold mkNN
    interval_cases k <;> simp only [two_mul_add_succ, two_mul_add_bit0, b01_bit0] <;> rfl
  · have hle : 2 ^ 12 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le (mkNN_lt w) hle)]
    simp [hk]

theorem mkNN_land (a b : Nat) : mkNN (Nat.land a b) = Nat.lor (mkNN a) (mkNN b) := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [no_eq, nl_eq, mkNN_bit, Nat.testBit_or, Nat.testBit_and]
  cases decide (k < 12) <;> cases a.testBit (nAt k) <;> cases b.testBit (nAt k) <;> rfl

theorem mkNN_lor (a b : Nat) : mkNN (Nat.lor a b) = Nat.land (mkNN a) (mkNN b) := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [no_eq, nl_eq, mkNN_bit, Nat.testBit_and, Nat.testBit_or]
  cases decide (k < 12) <;> cases a.testBit (nAt k) <;> cases b.testBit (nAt k) <;> rfl

theorem mkW_land (a b : W) (ha : a = mkW a.w) (hb : b = mkW b.w) :
    (⟨Nat.land a.w b.w, Nat.lor a.nn b.nn, Nat.land a.pa b.pa, Nat.land a.pb b.pb, Nat.land a.pc b.pc,
      Nat.mul (Nat.land a.pa b.pa) (Nat.lor a.nn b.nn),
      Nat.mul (Nat.land a.pb b.pb) (Nat.lor a.nn b.nn),
      Nat.mul (Nat.land a.pc b.pc) (Nat.lor a.nn b.nn)⟩ : W) = mkW (Nat.land a.w b.w) := by
  let aw := a.w
  let bw := b.w
  have ha' : a = mkW aw := ha
  have hb' : b = mkW bw := hb
  rw [ha', hb']
  dsimp only [mkW]
  rw [← mkNN_land, ← mkPA_land, ← mkPB_land, ← mkPC_land]

theorem mkW_lor (a b : W) (ha : a = mkW a.w) (hb : b = mkW b.w) :
    (⟨Nat.lor a.w b.w, Nat.land a.nn b.nn, Nat.lor a.pa b.pa, Nat.lor a.pb b.pb, Nat.lor a.pc b.pc,
      Nat.mul (Nat.lor a.pa b.pa) (Nat.land a.nn b.nn),
      Nat.mul (Nat.lor a.pb b.pb) (Nat.land a.nn b.nn),
      Nat.mul (Nat.lor a.pc b.pc) (Nat.land a.nn b.nn)⟩ : W) = mkW (Nat.lor a.w b.w) := by
  let aw := a.w
  let bw := b.w
  have ha' : a = mkW aw := ha
  have hb' : b = mkW bw := hb
  rw [ha', hb']
  dsimp only [mkW]
  rw [← mkNN_lor, ← mkPA_lor, ← mkPB_lor, ← mkPC_lor]

theorem mul4096_add_bit (lo hi k : Nat) (hlo : lo < 4096) :
    (lo + 4096 * hi).testBit k = (if k < 12 then lo.testBit k else hi.testBit (k - 12)) := by
  rw [Nat.testBit, Nat.testBit, Nat.testBit]
  split_ifs with hk
  · have hpow : 4096 = 2 ^ k * 2 ^ (12 - k) := by
      rw [← Nat.pow_add, show k + (12 - k) = 12 by omega]
    have hdiv : (lo + 4096 * hi) / 2 ^ k = lo / 2 ^ k + 2 ^ (12 - k) * hi := by
      rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
    have heven : (2 ^ (12 - k) * hi) % 2 = 0 := by
      obtain ⟨d, hd⟩ : ∃ d, 12 - k = d + 1 := ⟨11 - k, by omega⟩
      rw [hd, Nat.pow_succ, Nat.mul_right_comm]; omega
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hdiv]
    congr 1
    rw [Nat.and_comm, Nat.and_one_is_mod, Nat.and_comm, Nat.and_one_is_mod]
    omega
  · have hpow : 2 ^ k = 4096 * 2 ^ (k - 12) := by
      rw [show (4096 : Nat) = 2 ^ 12 from rfl, ← Nat.pow_add, show 12 + (k - 12) = k by omega]
    have hdiv1 : (lo + 4096 * hi) / 4096 = hi := by omega
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hpow, ← Nat.div_div_eq_div_mul, hdiv1]

theorem b01_mul_bit (b : Bool) (nn j : Nat) : (b01 b * nn).testBit j = (b && nn.testBit j) := by
  cases b <;> simp [b01]

theorem b01_mul_lt (b : Bool) {nn : Nat} (h : nn < 4096) : b01 b * nn < 4096 := by
  cases b <;> simp [b01, h]

theorem pack4B_mul_bit (b0 b1 b2 b3 : Bool) {nn : Nat} (hnn : nn < 4096) (r j : Nat) (hr : r < 4) (hj : j < 12) :
    (pack4B b0 b1 b2 b3 * nn).testBit (12 * r + j) = ([b0, b1, b2, b3].getD r false && nn.testBit j) := by
  have eq1 : pack4B b0 b1 b2 b3 * nn =
      b01 b0 * nn + 4096 * (b01 b1 * nn + 4096 * (b01 b2 * nn + 4096 * (b01 b3 * nn))) := by
    unfold pack4B; ring
  rw [eq1]
  interval_cases r
  · rw [show 12 * 0 + j = j by omega, mul4096_add_bit _ _ _ (b01_mul_lt b0 hnn), ite_eq_left hj]
    exact b01_mul_bit b0 nn j
  · rw [mul4096_add_bit _ _ _ (b01_mul_lt b0 hnn), ite_eq_right (by omega), show 12 * 1 + j - 12 = j by omega,
        mul4096_add_bit _ _ _ (b01_mul_lt b1 hnn), ite_eq_left hj]
    exact b01_mul_bit b1 nn j
  · rw [mul4096_add_bit _ _ _ (b01_mul_lt b0 hnn), ite_eq_right (by omega), show 12 * 2 + j - 12 = 12 + j by omega,
        mul4096_add_bit _ _ _ (b01_mul_lt b1 hnn), ite_eq_right (by omega), show 12 + j - 12 = j by omega,
        mul4096_add_bit _ _ _ (b01_mul_lt b2 hnn), ite_eq_left hj]
    exact b01_mul_bit b2 nn j
  · rw [mul4096_add_bit _ _ _ (b01_mul_lt b0 hnn), ite_eq_right (by omega), show 12 * 3 + j - 12 = 24 + j by omega,
        mul4096_add_bit _ _ _ (b01_mul_lt b1 hnn), ite_eq_right (by omega), show 24 + j - 12 = 12 + j by omega,
        mul4096_add_bit _ _ _ (b01_mul_lt b2 hnn), ite_eq_right (by omega), show 12 + j - 12 = j by omega]
    exact b01_mul_bit b3 nn j

theorem pack5B_mul_bit (b0 b1 b2 b3 b4 : Bool) {nn : Nat} (hnn : nn < 4096) (r j : Nat) (hr : r < 5) (hj : j < 12) :
    (pack5B b0 b1 b2 b3 b4 * nn).testBit (12 * r + j) = ([b0, b1, b2, b3, b4].getD r false && nn.testBit j) := by
  have eq1 : pack5B b0 b1 b2 b3 b4 * nn =
      b01 b0 * nn + 4096 * (pack4B b1 b2 b3 b4 * nn) := by
    unfold pack5B pack4B; ring
  rw [eq1]
  by_cases h0 : r = 0
  · subst h0
    rw [show 12 * 0 + j = j by omega, mul4096_add_bit _ _ _ (b01_mul_lt b0 hnn), ite_eq_left hj]
    exact b01_mul_bit b0 nn j
  · have hr1 : 1 ≤ r := by omega
    rw [mul4096_add_bit _ _ _ (b01_mul_lt b0 hnn), ite_eq_right (by omega),
        show 12 * r + j - 12 = 12 * (r - 1) + j by omega,
        pack4B_mul_bit b1 b2 b3 b4 hnn (r - 1) j (by omega) hj]
    interval_cases r <;> rfl

def laneAt (a b c i j : Nat) : Bool :=
  if i < 4 then a.testBit (12 * i + j)
  else if i < 8 then b.testBit (12 * (i - 4) + j)
  else c.testBit (12 * (i - 8) + j)

def sepAt (x : W) (i j : Nat) : Bool := laneAt x.sa x.sb x.sc i j

theorem sepAt_mkW (w i j : Nat) (hi : i < 13) (hj : j < 12) :
    sepAt (mkW w) i j = (w.testBit (pAt i) && !(w.testBit (nAt j))) := by
  have hnn := mkNN_lt w
  have hnbit : (mkNN w).testBit j = !(w.testBit (nAt j)) := by rw [mkNN_bit]; simp [hj]
  unfold sepAt laneAt mkW
  simp only [nm_eq]
  split_ifs with h4 h8
  · rw [mkPA, pack4B_mul_bit _ _ _ _ hnn i j h4 hj, hnbit]
    interval_cases i <;> rfl
  · rw [mkPB, pack4B_mul_bit _ _ _ _ hnn (i - 4) j (by omega) hj, hnbit]
    interval_cases i <;> rfl
  · rw [mkPC, pack5B_mul_bit _ _ _ _ _ hnn (i - 8) j (by omega) hj, hnbit]
    interval_cases i <;> rfl

theorem mkW_lt48 (w : Nat) : (mkW w).sa < 2 ^ 48 ∧ (mkW w).sb < 2 ^ 48 ∧ (mkW w).sc < 2 ^ 60 := by
  have hnn := mkNN_lt w
  have p4 : ∀ b0 b1 b2 b3, pack4B b0 b1 b2 b3 ≤ 1 + 4096 * (1 + 4096 * (1 + 4096 * 1)) := by
    intro b0 b1 b2 b3; unfold pack4B
    have := b01_le b0; have := b01_le b1; have := b01_le b2; have := b01_le b3; omega
  have p5 : ∀ b0 b1 b2 b3 b4, pack5B b0 b1 b2 b3 b4 ≤ 1 + 4096 * (1 + 4096 * (1 + 4096 * (1 + 4096 * 1))) := by
    intro b0 b1 b2 b3 b4; unfold pack5B
    have := b01_le b0; have := b01_le b1; have := b01_le b2; have := b01_le b3; have := b01_le b4; omega
  unfold mkW mkPA mkPB mkPC
  simp only [nm_eq]
  have ha := p4 (w.testBit 0) (w.testBit 1) (w.testBit 5) (w.testBit 7)
  have hb := p4 (w.testBit 11) (w.testBit 12) (w.testBit 13) (w.testBit 16)
  have hc := p5 (w.testBit 17) (w.testBit 19) (w.testBit 21) (w.testBit 23) (w.testBit 24)
  refine ⟨?_, ?_, ?_⟩
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul ha (Nat.le_sub_one_of_lt hnn)) (by decide)
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul hb (Nat.le_sub_one_of_lt hnn)) (by decide)
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul hc (Nat.le_sub_one_of_lt hnn)) (by decide)

theorem laneAt_or (a1 b1 c1 a2 b2 c2 i j : Nat) :
    laneAt (Nat.lor a1 a2) (Nat.lor b1 b2) (Nat.lor c1 c2) i j =
      (laneAt a1 b1 c1 i j || laneAt a2 b2 c2 i j) := by
  unfold laneAt; simp only [no_eq]; split_ifs <;> simp [Nat.testBit_or]

theorem laneAt_and (a1 b1 c1 a2 b2 c2 i j : Nat) :
    laneAt (Nat.land a1 a2) (Nat.land b1 b2) (Nat.land c1 c2) i j =
      (laneAt a1 b1 c1 i j && laneAt a2 b2 c2 i j) := by
  unfold laneAt; simp only [nl_eq]; split_ifs <;> simp [Nat.testBit_and]

theorem laneAt_xor (a1 b1 c1 a2 b2 c2 i j : Nat) :
    laneAt (Nat.xor a1 a2) (Nat.xor b1 b2) (Nat.xor c1 c2) i j =
      xor (laneAt a1 b1 c1 i j) (laneAt a2 b2 c2 i j) := by
  unfold laneAt; simp only [nx_eq]; split_ifs <;> simp [Nat.testBit_xor]

theorem laneAt_zero (i j : Nat) : laneAt 0 0 0 i j = false := by
  unfold laneAt; split_ifs <;> simp

theorem laneAt_full (i j : Nat) (hi : i < 13) (hj : j < 12) : laneAt FA FB FC i j = true := by
  unfold laneAt
  split_ifs with h4 h8
  · rw [show FA = 2 ^ 48 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp; omega
  · rw [show FB = 2 ^ 48 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp; omega
  · rw [show FC = 2 ^ 60 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp; omega

theorem eq_pow_sub_one {m x : Nat} (hlt : x < 2 ^ m) (h : ∀ k < m, x.testBit k = true) : x = 2 ^ m - 1 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_two_pow_sub_one]
  by_cases hk : k < m
  · simp [hk, h k hk]
  · have hle : 2 ^ m ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    simp [hk, Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hlt hle)]

theorem full3_of_lanes {a b c : Nat} (ha : a < 2 ^ 48) (hb : b < 2 ^ 48) (hc : c < 2 ^ 60)
    (h : ∀ i < 13, ∀ j < 12, laneAt a b c i j = true) : full3 a b c = true := by
  have ea : a = FA := eq_pow_sub_one ha fun k hk => by
    have h1 := h (k / 12) (by omega) (k % 12) (Nat.mod_lt _ (by decide))
    unfold laneAt at h1
    rw [ite_eq_left (by omega), show 12 * (k / 12) + k % 12 = k by omega] at h1; exact h1
  have eb : b = FB := eq_pow_sub_one hb fun k hk => by
    have h1 := h (4 + k / 12) (by omega) (k % 12) (Nat.mod_lt _ (by decide))
    unfold laneAt at h1
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show 12 * (4 + k / 12 - 4) + k % 12 = k by omega] at h1
    exact h1
  have ec : c = FC := eq_pow_sub_one hc fun k hk => by
    have h1 := h (8 + k / 12) (by omega) (k % 12) (Nat.mod_lt _ (by decide))
    unfold laneAt at h1
    rw [ite_eq_right (by omega), ite_eq_right (by omega), show 12 * (8 + k / 12 - 8) + k % 12 = k by omega] at h1
    exact h1
  subst ea eb ec; rfl

theorem cov3_of_lanes {a b c ra rb rc : Nat}
    (hra : ra < 2 ^ 48) (hrb : rb < 2 ^ 48) (hrc : rc < 2 ^ 60)
    (h : ∀ i < 13, ∀ j < 12, laneAt ra rb rc i j = true → laneAt a b c i j = true) :
    cov3 a b c ra rb rc = true := by
  have ea : Nat.land a ra = ra := by
    apply Nat.eq_of_testBit_eq; intro k
    simp only [nl_eq, Nat.testBit_and]
    by_cases hk : k < 48
    · cases hr : ra.testBit k
      · simp
      · simp only [Bool.and_true]
        have h1 := h (k / 12) (by omega) (k % 12) (Nat.mod_lt _ (by decide))
        unfold laneAt at h1
        rw [ite_eq_left (by omega), ite_eq_left (by omega), show 12 * (k / 12) + k % 12 = k by omega] at h1
        exact h1 hr
    · have hle : 2 ^ 48 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hra hle)]; simp
  have eb : Nat.land b rb = rb := by
    apply Nat.eq_of_testBit_eq; intro k
    simp only [nl_eq, Nat.testBit_and]
    by_cases hk : k < 48
    · cases hr : rb.testBit k
      · simp
      · simp only [Bool.and_true]
        have h1 := h (4 + k / 12) (by omega) (k % 12) (Nat.mod_lt _ (by decide))
        unfold laneAt at h1
        rw [ite_eq_right (by omega), ite_eq_left (by omega),
            ite_eq_right (by omega), ite_eq_left (by omega),
            show 12 * (4 + k / 12 - 4) + k % 12 = k by omega] at h1
        exact h1 hr
    · have hle : 2 ^ 48 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hrb hle)]; simp
  have ec : Nat.land c rc = rc := by
    apply Nat.eq_of_testBit_eq; intro k
    simp only [nl_eq, Nat.testBit_and]
    by_cases hk : k < 60
    · cases hr : rc.testBit k
      · simp
      · simp only [Bool.and_true]
        have h1 := h (8 + k / 12) (by omega) (k % 12) (Nat.mod_lt _ (by decide))
        unfold laneAt at h1
        rw [ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega),
            show 12 * (8 + k / 12 - 8) + k % 12 = k by omega] at h1
        exact h1 hr
    · have hle : 2 ^ 60 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hrc hle)]; simp
  unfold cov3
  rw [ea, eb, ec, Nat.beq_refl, Nat.beq_refl, Nat.beq_refl]

theorem cutAt_iff (ws : List W) (i j : Nat) :
    laneAt (cutA ws) (cutB ws) (cutC ws) i j = true ↔ ∃ x ∈ ws, sepAt x i j = true := by
  induction ws with
  | nil => simp [cutA, cutB, cutC, laneAt_zero]
  | cons x tl ih =>
    change laneAt (Nat.lor x.sa (cutA tl)) (Nat.lor x.sb (cutB tl)) (Nat.lor x.sc (cutC tl)) i j = true ↔ _
    rw [laneAt_or, Bool.or_eq_true, ih]
    simp [sepAt]

theorem cut_lt (ws : List W) (hwf : ∀ x ∈ ws, x = mkW x.w) :
    cutA ws < 2 ^ 48 ∧ cutB ws < 2 ^ 48 ∧ cutC ws < 2 ^ 60 := by
  induction ws with
  | nil => decide
  | cons x tl ih =>
    obtain ⟨ta, tb, tc⟩ := ih (fun y hy => hwf y (List.mem_cons_of_mem _ hy))
    have hx := hwf x List.mem_cons_self
    obtain ⟨xa, xb, xc⟩ := mkW_lt48 x.w
    rw [← hx] at xa xb xc
    exact ⟨Nat.or_lt_two_pow xa ta, Nat.or_lt_two_pow xb tb, Nat.or_lt_two_pow xc tc⟩

theorem twAt_imp_cutAt (ws : List W) (i j : Nat) :
    laneAt (twA ws) (twB ws) (twC ws) i j = true → laneAt (cutA ws) (cutB ws) (cutC ws) i j = true := by
  induction ws with
  | nil => simp [twA, twB, twC, laneAt_zero]
  | cons x tl ih =>
    change laneAt (Nat.lor (Nat.land x.sa (cutA tl)) (twA tl))
                  (Nat.lor (Nat.land x.sb (cutB tl)) (twB tl))
                  (Nat.lor (Nat.land x.sc (cutC tl)) (twC tl)) i j = true →
           laneAt (Nat.lor x.sa (cutA tl)) (Nat.lor x.sb (cutB tl)) (Nat.lor x.sc (cutC tl)) i j = true
    rw [laneAt_or, laneAt_and, laneAt_or, Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_true]
    rintro (⟨h1, _⟩ | h2)
    · exact Or.inl h1
    · exact Or.inr (ih h2)

theorem uq_lane (ws : List W) (hnd : (ws.map W.w).Nodup) {x : W} (hx : x ∈ ws) (i j : Nat)
    (hs : sepAt x i j = true)
    (hxor : laneAt (Nat.xor (cutA ws) (twA ws)) (Nat.xor (cutB ws) (twB ws)) (Nat.xor (cutC ws) (twC ws)) i j = true) :
    ∀ y ∈ ws, y.w ≠ x.w → sepAt y i j = false := by
  induction ws with
  | nil => simp at hx
  | cons u tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    have h1 : laneAt (Nat.xor (Nat.lor u.sa (cutA tl)) (Nat.lor (Nat.land u.sa (cutA tl)) (twA tl)))
                     (Nat.xor (Nat.lor u.sb (cutB tl)) (Nat.lor (Nat.land u.sb (cutB tl)) (twB tl)))
                     (Nat.xor (Nat.lor u.sc (cutC tl)) (Nat.lor (Nat.land u.sc (cutC tl)) (twC tl))) i j = true := hxor
    rw [laneAt_xor, laneAt_or, laneAt_or, laneAt_and] at h1
    have htc := twAt_imp_cutAt tl i j
    cases hub : laneAt u.sa u.sb u.sc i j
    · rw [hub] at h1
      simp only [Bool.false_or, Bool.false_and] at h1
      have hxtl : x ∈ tl := by
        rcases List.mem_cons.mp hx with rfl | hxtl
        · unfold sepAt at hs; rw [hub] at hs; simp at hs
        · exact hxtl
      intro y hy hne
      rcases List.mem_cons.mp hy with rfl | hytl
      · exact hub
      · exact ih hnd.2 hxtl (by rwa [laneAt_xor]) y hytl hne
    · rw [hub] at h1
      have hcb : laneAt (cutA tl) (cutB tl) (cutC tl) i j = false := by
        cases hc : laneAt (cutA tl) (cutB tl) (cutC tl) i j
        · rfl
        · rw [hc] at h1; simp at h1
      have hall : ∀ z ∈ tl, sepAt z i j = false := by
        intro z hz; by_contra hzt
        have hzt' : sepAt z i j = true := Bool.eq_true_of_not_eq_false hzt
        have := (cutAt_iff tl i j).mpr ⟨z, hz, hzt'⟩
        rw [hcb] at this; simp at this
      have hxu : x = u := by
        rcases List.mem_cons.mp hx with rfl | hxtl
        · rfl
        · rw [hall x hxtl] at hs; simp at hs
      subst hxu
      intro y hy hne
      rcases List.mem_cons.mp hy with rfl | hytl
      · exact absurd rfl hne
      · exact hall y hytl

theorem exists_bit_lt {x m : Nat} (hne : Nat.land x (2 ^ m - 1) ≠ 0) : ∃ k < m, x.testBit k = true := by
  by_contra! hall
  apply hne
  apply Nat.eq_of_testBit_eq; intro k
  rw [nl_eq, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.zero_testBit]
  by_cases hk : k < m
  · simp [hk, hall k hk]
  · simp [hk]

theorem mask_hi_bit (k : Nat) : (0x1ffe000 : Nat).testBit k = decide (13 ≤ k ∧ k < 25) := by
  by_cases hk : k < 25
  · interval_cases k <;> decide
  · have hle : 2 ^ 25 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le (by decide : 0x1ffe000 < 2 ^ 25) hle)]
    simp [hk]

theorem hitPair_spec {f1 f2 : Nat} (h : hitPair f1 f2 = true) :
    (∃ i < 13, f1.testBit i = true ∧ f2.testBit i = true) ∧
    (∃ j < 12, f1.testBit (13 + j) = true ∧ f2.testBit (13 + j) = true) := by
  unfold hitPair at h
  rw [brec_eq, brec_eq] at h
  split_ifs at h with hlo hhi
  have nlo : Nat.land (Nat.land f1 f2) (2 ^ 13 - 1) ≠ 0 := fun e => by
    have hb : Nat.beq (Nat.land (Nat.land f1 f2) 0x1fff) 0 = true := by
      rw [show (0x1fff : Nat) = 2 ^ 13 - 1 from rfl, e]; rfl
    exact hlo hb
  obtain ⟨i, hi, hbi⟩ := exists_bit_lt nlo
  rw [nl_eq, Nat.testBit_and, Bool.and_eq_true] at hbi
  refine ⟨⟨i, hi, hbi⟩, ?_⟩
  by_contra! hall
  apply hhi
  suffices hz : Nat.land (Nat.land f1 f2) 0x1ffe000 = 0 by rw [hz]; rfl
  apply Nat.eq_of_testBit_eq; intro k
  rw [nl_eq, nl_eq, Nat.testBit_and, Nat.testBit_and, mask_hi_bit, Nat.zero_testBit]
  by_cases hk : 13 ≤ k ∧ k < 25
  · simp only [hk, and_self, decide_true, Bool.and_true]
    cases b1 : f1.testBit k
    · simp
    · simp only [Bool.true_and]
      have := hall (k - 13) (by omega) (by rwa [show 13 + (k - 13) = k by omega])
      simpa [show 13 + (k - 13) = k by omega] using this
  · simp [hk]

theorem nzB_bit (u sh bit k : Nat) :
    (nzB u sh bit).testBit k = (bit.testBit k && !Nat.beq (Nat.land (Nat.shiftRight u sh) 4095) 0) := by
  unfold nzB
  cases Nat.beq (Nat.land (Nat.shiftRight u sh) 4095) 0
  · change bit.testBit k = (bit.testBit k && true); rw [Bool.and_true]
  · change (0 : Nat).testBit k = (bit.testBit k && false); rw [Nat.zero_testBit, Bool.and_false]

theorem posF_lt (ua ub uc : Nat) : posF ua ub uc < 8192 := by
  apply Nat.lt_of_not_ge; intro hge
  obtain ⟨k, hk1, hk2⟩ : ∃ k ≥ 13, (posF ua ub uc).testBit k = true :=
    ⟨Nat.log2 (posF ua ub uc), (Nat.le_log2 (by omega)).mpr hge, Nat.testBit_log2 (by omega)⟩
  have hle : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
  have zbit : ∀ b : Nat, b < 2 ^ 13 → b.testBit k = false := fun b hb =>
    Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hb hle)
  unfold posF at hk2
  simp only [no_eq, Nat.testBit_or, nzB_bit] at hk2
  rw [zbit 1 (by decide), zbit 2 (by decide), zbit 4 (by decide), zbit 8 (by decide),
      zbit 16 (by decide), zbit 32 (by decide), zbit 64 (by decide), zbit 128 (by decide),
      zbit 256 (by decide), zbit 512 (by decide), zbit 1024 (by decide), zbit 2048 (by decide),
      zbit 4096 (by decide)] at hk2
  simp at hk2

theorem packFN_lo {ua ub uc i : Nat} (hi : i < 13) (h : (packFN ua ub uc).testBit i = true) :
    ∃ j < 12, laneAt ua ub uc i j = true := by
  have hm0 : (Nat.mul (negF ua ub uc) 8192).testBit i = false := by
    rw [nm_eq, show 8192 = 2 ^ 13 from rfl, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
    simp [show ¬(i ≥ 13) by omega]
  unfold packFN at h
  rw [no_eq, Nat.testBit_or, hm0, Bool.or_false] at h
  unfold posF at h
  simp only [no_eq, Nat.testBit_or, nzB_bit] at h
  have step : ∀ (u sh : Nat), (!Nat.beq (Nat.land (Nat.shiftRight u sh) 4095) 0) = true →
      ∃ j < 12, u.testBit (sh + j) = true := by
    intro u sh hnz
    have hne : Nat.land (Nat.shiftRight u sh) (2 ^ 12 - 1) ≠ 0 := fun e => by
      have hb : Nat.beq (Nat.land (Nat.shiftRight u sh) 4095) 0 = true := by
        rw [show (4095 : Nat) = 2 ^ 12 - 1 from rfl, e]; rfl
      rw [hb] at hnz; simp at hnz
    obtain ⟨j, hj, hbj⟩ := exists_bit_lt hne
    rw [sr_eq, Nat.testBit_shiftRight] at hbj
    exact ⟨j, hj, hbj⟩
  have btst : ∀ b ∈ ([1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096] : List Nat), ∀ i : Fin 13,
      b.testBit i.1 = (b == 2 ^ i.1) := by decide +kernel
  have r1 := btst 1 (by simp) ⟨i, hi⟩; have r2 := btst 2 (by simp) ⟨i, hi⟩
  have r4 := btst 4 (by simp) ⟨i, hi⟩; have r8 := btst 8 (by simp) ⟨i, hi⟩
  have r16 := btst 16 (by simp) ⟨i, hi⟩; have r32 := btst 32 (by simp) ⟨i, hi⟩
  have r64 := btst 64 (by simp) ⟨i, hi⟩; have r128 := btst 128 (by simp) ⟨i, hi⟩
  have r256 := btst 256 (by simp) ⟨i, hi⟩; have r512 := btst 512 (by simp) ⟨i, hi⟩
  have r1024 := btst 1024 (by simp) ⟨i, hi⟩; have r2048 := btst 2048 (by simp) ⟨i, hi⟩
  have r4096 := btst 4096 (by simp) ⟨i, hi⟩
  dsimp only at r1 r2 r4 r8 r16 r32 r64 r128 r256 r512 r1024 r2048 r4096
  rw [r1, r2, r4, r8, r16, r32, r64, r128, r256, r512, r1024, r2048, r4096] at h
  interval_cases i <;> dsimp at h <;> simp only [Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_or] at h
  · obtain ⟨j, hj, hb⟩ := step ua 0 h; rw [Nat.zero_add] at hb; exact ⟨j, hj, by unfold laneAt; simp [ hb]⟩
  · obtain ⟨j, hj, hb⟩ := step ua 12 h; exact ⟨j, hj, by unfold laneAt; simp [hb]⟩
  · obtain ⟨j, hj, hb⟩ := step ua 24 h; exact ⟨j, hj, by unfold laneAt; simp [hb]⟩
  · obtain ⟨j, hj, hb⟩ := step ua 36 h; exact ⟨j, hj, by unfold laneAt; simp [hb]⟩
  · obtain ⟨j, hj, hb⟩ := step ub 0 h; rw [Nat.zero_add] at hb; exact ⟨j, hj, by unfold laneAt; simp [hb]⟩
  · obtain ⟨j, hj, hb⟩ := step ub 12 h; exact ⟨j, hj, by unfold laneAt; simp [hb]⟩
  · obtain ⟨j, hj, hb⟩ := step ub 24 h; exact ⟨j, hj, by unfold laneAt; simp [hb]⟩
  · obtain ⟨j, hj, hb⟩ := step ub 36 h; exact ⟨j, hj, by unfold laneAt; simp [hb]⟩
  · obtain ⟨j, hj, hb⟩ := step uc 0 h; rw [Nat.zero_add] at hb; exact ⟨j, hj, by unfold laneAt; simp [hb]⟩
  · obtain ⟨j, hj, hb⟩ := step uc 12 h; exact ⟨j, hj, by unfold laneAt; simp [hb]⟩
  · obtain ⟨j, hj, hb⟩ := step uc 24 h; exact ⟨j, hj, by unfold laneAt; simp [hb]⟩
  · obtain ⟨j, hj, hb⟩ := step uc 36 h; exact ⟨j, hj, by unfold laneAt; simp [hb]⟩
  · obtain ⟨j, hj, hb⟩ := step uc 48 h; exact ⟨j, hj, by unfold laneAt; simp [hb]⟩

theorem packFN_hi {ua ub uc j : Nat} (hj : j < 12) (h : (packFN ua ub uc).testBit (13 + j) = true) :
    ∃ i < 13, laneAt ua ub uc i j = true := by
  have hlo0 : (posF ua ub uc).testBit (13 + j) = false := by
    have hle : 2 ^ 13 ≤ 2 ^ (13 + j) := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le (posF_lt ua ub uc) hle)
  unfold packFN at h
  rw [no_eq, Nat.testBit_or, hlo0, Bool.false_or, nm_eq, show 8192 = 2 ^ 13 from rfl,
      ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft] at h
  simp only [show 13 + j ≥ 13 by omega, decide_true, Bool.true_and, show 13 + j - 13 = j by omega] at h
  unfold negF or4 at h
  simp only [nl_eq, no_eq, sr_eq, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight,
    Bool.and_eq_true, Bool.or_eq_true] at h
  have h2 := h.2
  rcases h2 with (((h2 | h2) | (h2 | h2)) | ((h2 | h2) | (h2 | h2))) | (((h2 | h2) | (h2 | h2)) | h2)
  · exact ⟨0, by omega, by unfold laneAt; simpa using h2⟩
  · exact ⟨1, by omega, by unfold laneAt; simpa using h2⟩
  · exact ⟨2, by omega, by unfold laneAt; simpa using h2⟩
  · exact ⟨3, by omega, by unfold laneAt; simpa using h2⟩
  · exact ⟨4, by omega, by unfold laneAt; simpa using h2⟩
  · exact ⟨5, by omega, by unfold laneAt; simpa using h2⟩
  · exact ⟨6, by omega, by unfold laneAt; simpa using h2⟩
  · exact ⟨7, by omega, by unfold laneAt; simpa using h2⟩
  · exact ⟨8, by omega, by unfold laneAt; simpa using h2⟩
  · exact ⟨9, by omega, by unfold laneAt; simpa using h2⟩
  · exact ⟨10, by omega, by unfold laneAt; simpa using h2⟩
  · exact ⟨11, by omega, by unfold laneAt; simpa using h2⟩
  · exact ⟨12, by omega, by unfold laneAt; simpa using h2⟩

theorem hitAny_true {f : Nat} {seen : List Nat} (h : hitAny f seen = true) : ∃ g ∈ seen, hitPair f g = true := by
  induction seen with
  | nil => simp [hitAny] at h
  | cons g tl ih =>
    change Bool.rec (hitAny f tl) true (hitPair f g) = true at h
    rw [brec_eq] at h
    split_ifs at h with hp
    · exact ⟨g, List.mem_cons_self, hp⟩
    · obtain ⟨g', hg', hp'⟩ := ih h
      exact ⟨g', List.mem_cons_of_mem _ hg', hp'⟩

theorem rectLoop_true {uqa uqb uqc : Nat} :
    ∀ (rem : List W) (pref : List W) (seen : List Nat),
      (∀ g ∈ seen, ∃ y ∈ pref, g = packFN (Nat.land y.sa uqa) (Nat.land y.sb uqb) (Nat.land y.sc uqc)) →
      rectLoop uqa uqb uqc rem seen = true →
      ∃ x y : W, ∃ r1 r2 : List W, rem = r1 ++ x :: r2 ∧ y ∈ pref ++ r1 ∧
        hitPair (packFN (Nat.land x.sa uqa) (Nat.land x.sb uqb) (Nat.land x.sc uqc))
                (packFN (Nat.land y.sa uqa) (Nat.land y.sb uqb) (Nat.land y.sc uqc)) = true := by
  intro rem
  induction rem with
  | nil => intro pref seen _ h; simp [rectLoop] at h
  | cons x tl ih =>
    intro pref seen hseen h
    change st (packFN (Nat.land x.sa uqa) (Nat.land x.sb uqb) (Nat.land x.sc uqc))
      (fun fx => Bool.rec (rectLoop uqa uqb uqc tl (fx :: seen)) true (hitAny fx seen)) = true at h
    rw [st_eq, brec_eq] at h
    split_ifs at h with ha
    · obtain ⟨g, hg, hp⟩ := hitAny_true ha
      obtain ⟨y, hy, rfl⟩ := hseen g hg
      exact ⟨x, y, [], tl, rfl, by simp [hy], hp⟩
    · obtain ⟨x', y', r1, r2, hrem, hy', hp⟩ := ih (pref ++ [x])
        (packFN (Nat.land x.sa uqa) (Nat.land x.sb uqb) (Nat.land x.sc uqc) :: seen)
        (fun g hg => by
          rcases List.mem_cons.mp hg with rfl | hg
          · exact ⟨x, by simp, rfl⟩
          · obtain ⟨y, hy, rfl⟩ := hseen g hg
            exact ⟨y, by simp [hy], rfl⟩) h
      exact ⟨x', y', x :: r1, r2, by simp [hrem], by simpa [List.append_assoc] using hy', hp⟩

def uqIn (ws : List W) (x : W) (i j : Nat) : Prop :=
  sepAt x i j = true ∧ ∀ y ∈ ws, y.w ≠ x.w → sepAt y i j = false

theorem rectMask_sound {ma mb mc : Nat} {ws : List W} (hnd : (ws.map W.w).Nodup)
    (h : rectMask ma mb mc ws = true) :
    ∃ a ∈ ws, ∃ b ∈ ws, a.w ≠ b.w ∧
      ∃ i0 < 13, ∃ j0 < 12, ∃ j1 < 12, ∃ j2 < 12, ∃ i1 < 13, ∃ i2 < 13,
        laneAt ma mb mc i0 j1 = true ∧ laneAt ma mb mc i0 j2 = true ∧
        laneAt ma mb mc i1 j0 = true ∧ laneAt ma mb mc i2 j0 = true ∧
        uqIn ws a i0 j1 ∧ uqIn ws b i0 j2 ∧ uqIn ws a i1 j0 ∧ uqIn ws b i2 j0 := by
  unfold rectMask at h
  rw [st_eq, st_eq, st_eq] at h
  obtain ⟨a, b, r1, r2, hws, hb, hp⟩ := rectLoop_true ws [] [] (by simp) h
  rw [List.nil_append] at hb
  have ha_mem : a ∈ ws := by rw [hws]; simp
  have hb_mem : b ∈ ws := by rw [hws]; exact List.mem_append_left _ hb
  have hab : a.w ≠ b.w := by
    rw [hws, List.map_append, List.map_cons, List.nodup_append] at hnd
    intro eq
    exact hnd.2.2 _ (List.mem_map_of_mem hb) a.w List.mem_cons_self eq.symm
  obtain ⟨⟨i0, hi0, f1i, f2i⟩, ⟨j0, hj0, f1j, f2j⟩⟩ := hitPair_spec hp
  obtain ⟨j1, hj1, l1⟩ := packFN_lo hi0 f1i
  obtain ⟨j2, hj2, l2⟩ := packFN_lo hi0 f2i
  obtain ⟨i1, hi1, l3⟩ := packFN_hi hj0 f1j
  obtain ⟨i2, hi2, l4⟩ := packFN_hi hj0 f2j
  rw [laneAt_and, laneAt_and, Bool.and_eq_true, Bool.and_eq_true] at l1 l2 l3 l4
  exact ⟨a, ha_mem, b, hb_mem, hab, i0, hi0, j0, hj0, j1, hj1, j2, hj2, i1, hi1, i2, hi2,
    l1.2.1, l2.2.1, l3.2.1, l4.2.1,
    ⟨l1.1, uq_lane ws hnd ha_mem i0 j1 l1.1 l1.2.2⟩,
    ⟨l2.1, uq_lane ws hnd hb_mem i0 j2 l2.1 l2.2.2⟩,
    ⟨l3.1, uq_lane ws hnd ha_mem i1 j0 l3.1 l3.2.2⟩,
    ⟨l4.1, uq_lane ws hnd hb_mem i2 j0 l4.1 l4.2.2⟩⟩

def ops2 (a b : Nat) : List Nat := [Nat.land a b, Nat.lor a b]

def run (t : Nat) : Finset Nat → List (Nat × Nat × Nat) → Prop
  | av, [] => t ∈ av
  | av, g :: L => g.1 ∈ av ∧ g.2.1 ∈ av ∧ g.1 ≠ g.2.1 ∧ g.2.2 ∈ ops2 g.1 g.2.1 ∧ run t (insert g.2.2 av) L

def used (t : Nat) : List (Nat × Nat × Nat) → Nat → Prop
  | [], v => v = t
  | g :: L, v => v = g.1 ∨ v = g.2.1 ∨ used t L v

def normal : Finset Nat → List (Nat × Nat × Nat) → Prop
  | _, [] => True
  | av, g :: L => (∀ g2 ∈ L.head?, ¬(g2.1 ∈ av ∧ g2.2.1 ∈ av ∧ g2.2.2 < g.2.2)) ∧ normal (insert g.2.2 av) L

def tight (t : Nat) (av : Finset Nat) (L : List (Nat × Nat × Nat)) : Prop :=
  run t av L ∧ ∀ L', run t av L' → L.length ≤ L'.length

theorem ops2_swap {a b z : Nat} (h : z ∈ ops2 a b) : z ∈ ops2 b a := by
  simp only [ops2, nl_eq, no_eq, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rw [Nat.and_comm, Nat.or_comm]; exact h

theorem ops2_sep (i j a b z : Nat) (hi : i < 13) (hj : j < 12) (hz : z ∈ ops2 a b)
    (h : sepAt (mkW z) i j = true) : sepAt (mkW a) i j = true ∨ sepAt (mkW b) i j = true := by
  rw [sepAt_mkW _ _ _ hi hj] at h
  rw [sepAt_mkW _ _ _ hi hj, sepAt_mkW _ _ _ hi hj]
  simp only [ops2, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl <;> revert h <;>
    simp only [nl_eq, no_eq, Nat.testBit_and, Nat.testBit_or] <;>
    cases a.testBit (pAt i) <;> cases a.testBit (nAt j) <;>
    cases b.testBit (pAt i) <;> cases b.testBit (nAt j) <;> decide

theorem run_drop (t z : Nat) : ∀ (L : List (Nat × Nat × Nat)) (av : Finset Nat),
    run t (insert z av) L → ¬ used t L z → run t av L := by
  intro L; induction L with
  | nil => intro av h hu; exact (Finset.mem_insert.mp h).resolve_left (fun e => hu e.symm)
  | cons g L ih =>
    intro av h hu
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have u1 : z ≠ g.1 := fun e => hu (Or.inl e)
    have u2 : z ≠ g.2.1 := fun e => hu (Or.inr (Or.inl e))
    refine ⟨(Finset.mem_insert.mp h1).resolve_left (Ne.symm u1),
      (Finset.mem_insert.mp h2).resolve_left (Ne.symm u2), h3, h4,
      ih _ (by rwa [Finset.insert_comm]) (fun u => hu (Or.inr (Or.inr u)))⟩

theorem tight_tail {t : Nat} {av : Finset Nat} {g : Nat × Nat × Nat} {L : List (Nat × Nat × Nat)}
    (h : tight t av (g :: L)) : tight t (insert g.2.2 av) L := by
  refine ⟨h.1.2.2.2.2, fun L' h' => ?_⟩
  have := h.2 (g :: L') ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h'⟩
  simpa using this

theorem tight_fresh {t : Nat} {av : Finset Nat} {g : Nat × Nat × Nat} {L : List (Nat × Nat × Nat)}
    (h : tight t av (g :: L)) : g.2.2 ∉ av := by
  intro hm
  have hr : run t av L := by have := h.1.2.2.2.2; rwa [Finset.insert_eq_of_mem hm] at this
  have := h.2 L hr; simp at this

theorem tight_used {t : Nat} {av : Finset Nat} {g : Nat × Nat × Nat} {L : List (Nat × Nat × Nat)}
    (h : tight t av (g :: L)) : used t L g.2.2 := by
  by_contra hu
  have := h.2 L (run_drop t g.2.2 L av h.1.2.2.2.2 hu); simp at this

theorem exists_tight {t : Nat} {av : Finset Nat} {L : List (Nat × Nat × Nat)} (h : run t av L) :
    ∃ L0, tight t av L0 ∧ L0.length ≤ L.length := by
  classical
  have ex : ∃ n, ∃ L' : List (Nat × Nat × Nat), L'.length = n ∧ run t av L' := ⟨_, L, rfl, h⟩
  obtain ⟨L0, hl, hr⟩ := Nat.find_spec ex
  refine ⟨L0, ⟨hr, fun L' h' => ?_⟩, ?_⟩
  · rw [hl]; exact Nat.find_min' ex ⟨L', rfl, h'⟩
  · rw [hl]; exact Nat.find_min' ex ⟨L, rfl, h⟩

theorem ins_normal (t : Nat) : ∀ (L : List (Nat × Nat × Nat)) (av : Finset Nat) (g : Nat × Nat × Nat),
    g.1 ∈ av → g.2.1 ∈ av → g.1 ≠ g.2.1 → g.2.2 ∈ ops2 g.1 g.2.1 →
    run t (insert g.2.2 av) L → normal (insert g.2.2 av) L →
    ∃ L' : List (Nat × Nat × Nat), L'.length = L.length + 1 ∧ run t av L' ∧ normal av L' ∧
      (L'.head? = some g ∨ L'.head? = L.head?) := by
  intro L; induction L with
  | nil =>
    intro av g h1 h2 h3 h4 hr _
    exact ⟨[g], rfl, ⟨h1, h2, h3, h4, hr⟩, ⟨by simp, trivial⟩, Or.inl rfl⟩
  | cons g2 Lt ih =>
    intro av g h1 h2 h3 h4 hr hn
    obtain ⟨r1, r2, r3, r4, r5⟩ := hr
    obtain ⟨n1, n2⟩ := hn
    by_cases c : g2.1 ∈ av ∧ g2.2.1 ∈ av ∧ g2.2.2 < g.2.2
    · obtain ⟨L'', hl, hr'', hn'', hh⟩ := ih (insert g2.2.2 av) g (Finset.mem_insert_of_mem h1)
        (Finset.mem_insert_of_mem h2) h3 h4 (by rwa [Finset.insert_comm]) (by rwa [Finset.insert_comm])
      refine ⟨g2 :: L'', by simp [hl], ⟨c.1, c.2.1, r3, r4, hr''⟩, ⟨?_, hn''⟩, Or.inr rfl⟩
      intro g3 hg3
      rcases hh with hh | hh
      · rw [hh] at hg3; simp only [Option.mem_def, Option.some.injEq] at hg3; subst hg3
        exact fun hx => absurd hx.2.2 (Nat.lt_asymm c.2.2)
      · rw [hh] at hg3; have := n1 g3 hg3
        exact fun hx => this ⟨Finset.mem_insert_of_mem hx.1, Finset.mem_insert_of_mem hx.2.1, hx.2.2⟩
    · refine ⟨g :: g2 :: Lt, rfl, ⟨h1, h2, h3, h4, r1, r2, r3, r4, r5⟩, ⟨?_, n1, n2⟩, Or.inl rfl⟩
      intro g3 hg3; simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hg3; subst hg3; exact c

theorem sort_normal (t : Nat) : ∀ (L : List (Nat × Nat × Nat)) (av : Finset Nat), run t av L →
    ∃ L' : List (Nat × Nat × Nat), L'.length = L.length ∧ run t av L' ∧ normal av L' := by
  intro L; induction L with
  | nil => intro av h; exact ⟨[], rfl, h, trivial⟩
  | cons g L ih =>
    intro av h
    obtain ⟨L1, l1, r1, n1⟩ := ih _ h.2.2.2.2
    obtain ⟨L', l', r', n', _⟩ := ins_normal t L1 av g h.1 h.2.1 h.2.2.1 h.2.2.2.1 r1 n1
    exact ⟨L', by simp [l', l1], r', n'⟩

theorem run_sep (t : Nat) (D : Nat → Prop) (hd : D t) (hops : ∀ a b z, z ∈ ops2 a b → D z → D a ∨ D b) :
    ∀ (L : List (Nat × Nat × Nat)) (av : Finset Nat), run t av L → ∃ w ∈ av, used t L w ∧ D w := by
  intro L; induction L with
  | nil => intro av h; exact ⟨t, h, rfl, hd⟩
  | cons g L ih =>
    intro av h
    obtain ⟨w, hw, hu, hD⟩ := ih _ h.2.2.2.2
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hops _ _ _ h.2.2.2.1 hD with d | d
      · exact ⟨g.1, h.1, Or.inl rfl, d⟩
      · exact ⟨g.2.1, h.2.1, Or.inr (Or.inl rfl), d⟩
    · exact ⟨w, hw, Or.inr (Or.inr hu), hD⟩

theorem single_of {t : Nat} {ws : List Nat} (hn : ws.Nodup) (ht : t ∈ ws) (h : ∀ v ∈ ws, v = t) : ws = [t] := by
  have sub : ws.toFinset ⊆ {t} := fun v hv => Finset.mem_singleton.mpr (h v (List.mem_toFinset.mp hv))
  have c := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup hn, Finset.card_singleton] at c
  match ws, ht, h, c with
  | [w], _, h, _ => rw [h w (by simp)]
  | w :: w2 :: l, _, _, c => simp at c

theorem short_of {a b : Nat} {ws : List Nat} (ka kb : Bool) (hn : ws.Nodup)
    (h : ∀ v ∈ ws, (v = a ∧ ka = false) ∨ (v = b ∧ kb = false)) : ws.length + ka.toNat + kb.toNat ≤ 2 := by
  have sub : ws.toFinset ⊆ (if ka = false then {a} else ∅) ∪ (if kb = false then {b} else ∅) := by
    intro v hv; rcases h v (List.mem_toFinset.mp hv) with ⟨rfl, k⟩ | ⟨rfl, k⟩ <;> simp [k]
  have c := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup hn] at c
  have u := Finset.card_union_le (if ka = false then ({a} : Finset Nat) else ∅) (if kb = false then {b} else ∅)
  cases ka <;> cases kb <;> simp at c u ⊢ <;> omega

theorem frontier_card (t : Nat) : ∀ (L : List (Nat × Nat × Nat)) (av : Finset Nat) (ws : List Nat),
    tight t av L → ws.Nodup → (∀ v ∈ ws, v ∈ av ∧ used t L v) → ws.length ≤ L.length + 1 := by
  intro L; induction L with
  | nil =>
    intro av ws _ hn hm
    cases ws with
    | nil => simp
    | cons w l =>
      have e := single_of hn ((hm w (by simp)).2 ▸ List.mem_cons_self) (fun v hv => (hm v hv).2)
      rw [e]; simp
  | cons g L ih =>
    intro av ws ht hn hm
    classical
    have hz : g.2.2 ∉ ws := fun h => tight_fresh ht (hm _ h).1
    have c1 := ih (insert g.2.2 av) (g.2.2 :: ws.filter (fun v => decide (used t L v))) (tight_tail ht)
      (List.nodup_cons.mpr ⟨fun h => hz (List.mem_filter.mp h).1, hn.filter _⟩)
      (fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨Finset.mem_insert_self _ _, tight_used ht⟩
        · have := List.mem_filter.mp hv
          exact ⟨Finset.mem_insert_of_mem (hm v this.1).1, of_decide_eq_true this.2⟩)
    have c2 := short_of (a := g.1) (b := g.2.1) false false
      (hn.filter (fun v => !decide (used t L v)))
      (fun v hv => by
        have hv' := List.mem_filter.mp hv
        have nu : ¬ used t L v := by simpa using hv'.2
        rcases (hm v hv'.1).2 with e | e | e
        · exact Or.inl ⟨e, rfl⟩
        · exact Or.inr ⟨e, rfl⟩
        · exact absurd e nu)
    have c3 := List.length_eq_length_filter_add (fun v => decide (used t L v)) (l := ws)
    simp only [List.length_cons, Bool.toNat_false] at c1 c2 ⊢; omega

theorem goal_sep_raw : full3 (mkW TGOAL).sa (mkW TGOAL).sb (mkW TGOAL).sc = true := by decide +kernel

theorem goal_sep (i j : Nat) (hi : i < 13) (hj : j < 12) : sepAt (mkW TGOAL) i j = true := by
  have h := goal_sep_raw
  unfold full3 at h
  rw [brec_eq, brec_eq] at h
  split_ifs at h with ha hb
  have ea := Nat.eq_of_beq_eq_true ha
  have eb := Nat.eq_of_beq_eq_true hb
  have ec := Nat.eq_of_beq_eq_true h
  unfold sepAt
  rw [ea, eb, ec]
  exact laneAt_full i j hi hj

theorem step_child (av : Finset Nat) (g : Nat × Nat × Nat) (L' : List (Nat × Nat × Nat))
    (ws : List W) (e k : Nat) (ht : tight TGOAL av (g :: L')) (hl : L'.length ≤ k)
    (hnd : (ws.map W.w).Nodup) (_hwf : ∀ x ∈ ws, x = mkW x.w)
    (hm : ∀ v, v ∈ ws.map W.w ↔ v ∈ av ∧ used TGOAL (g :: L') v) (he : e + ws.length = k + 2) :
    ∃ ka kb : Bool, ka.toNat + kb.toNat ≤ e ∧ g.1 ∈ ws.map W.w ∧ g.2.1 ∈ ws.map W.w ∧ g.2.2 ∉ ws.map W.w ∧
      ∀ kept : List W,
        (∀ x ∈ kept, x = mkW x.w) →
        (∀ v, v ∈ kept.map W.w ↔ (v ∈ ws.map W.w ∧ v ≠ g.1 ∧ v ≠ g.2.1) ∨ (v = g.1 ∧ ka = true) ∨ (v = g.2.1 ∧ kb = true)) →
        (∀ i < 13, ∀ j < 12, ∃ u ∈ mkW g.2.2 :: kept, sepAt u i j = true) ∧
        ((kept.map W.w).Nodup → ((mkW g.2.2 :: kept).map W.w).Nodup) ∧
        (∀ v, v ∈ (mkW g.2.2 :: kept).map W.w ↔ v ∈ insert g.2.2 av ∧ used TGOAL L' v) := by
  classical
  have ha : g.1 ∈ ws.map W.w := (hm _).mpr ⟨ht.1.1, Or.inl rfl⟩
  have hb : g.2.1 ∈ ws.map W.w := (hm _).mpr ⟨ht.1.2.1, Or.inr (Or.inl rfl)⟩
  have hz : g.2.2 ∉ ws.map W.w := fun h => tight_fresh ht ((hm _).mp h).1
  refine ⟨decide (used TGOAL L' g.1), decide (used TGOAL L' g.2.1), ?_, ha, hb, hz, ?_⟩
  · have c1 := frontier_card TGOAL L' (insert g.2.2 av) (g.2.2 :: (ws.map W.w).filter (fun v => decide (used TGOAL L' v)))
      (tight_tail ht) (List.nodup_cons.mpr ⟨fun h => hz (List.mem_filter.mp h).1, hnd.filter _⟩)
      (fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨Finset.mem_insert_self _ _, tight_used ht⟩
        · have := List.mem_filter.mp hv
          exact ⟨Finset.mem_insert_of_mem ((hm v).mp this.1).1, of_decide_eq_true this.2⟩)
    have c2 := short_of (a := g.1) (b := g.2.1) (decide (used TGOAL L' g.1)) (decide (used TGOAL L' g.2.1))
      (hnd.filter (fun v => !decide (used TGOAL L' v)))
      (fun v hv => by
        have hv' := List.mem_filter.mp hv
        have nu : ¬ used TGOAL L' v := by simpa using hv'.2
        rcases ((hm v).mp hv'.1).2 with e | e | e
        · exact Or.inl ⟨e, by rw [← e]; simpa using nu⟩
        · exact Or.inr ⟨e, by rw [← e]; simpa using nu⟩
        · exact absurd e nu)
    have c3 := List.length_eq_length_filter_add (fun v => decide (used TGOAL L' v)) (l := ws.map W.w)
    have clen : (ws.map W.w).length = ws.length := List.length_map _
    simp only [List.length_cons] at c1; omega
  · intro kept hkwf hk
    have key : ∀ v, v ∈ kept.map W.w ↔ v ∈ av ∧ used TGOAL L' v := by
      intro v; rw [hk v]; constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
        · have := (hm v).mp h1
          rcases this.2 with e | e | e
          · exact absurd e h2
          · exact absurd e h3
          · exact ⟨this.1, e⟩
        · exact ⟨ht.1.1, of_decide_eq_true h⟩
        · exact ⟨ht.1.2.1, of_decide_eq_true h⟩
      · rintro ⟨h1, h2⟩
        by_cases e1 : v = g.1
        · exact Or.inr (Or.inl ⟨e1, by rw [← e1]; exact decide_eq_true h2⟩)
        · by_cases e2 : v = g.2.1
          · exact Or.inr (Or.inr ⟨e2, by rw [← e2]; exact decide_eq_true h2⟩)
          · exact Or.inl ⟨(hm v).mpr ⟨h1, Or.inr (Or.inr h2)⟩, e1, e2⟩
    have mem : ∀ v, v ∈ (mkW g.2.2 :: kept).map W.w ↔ v ∈ insert g.2.2 av ∧ used TGOAL L' v := by
      intro v
      simp only [List.map_cons, show (mkW g.2.2).w = g.2.2 from rfl, List.mem_cons, key v, Finset.mem_insert]
      exact ⟨fun h => h.elim (fun e => ⟨Or.inl e, e ▸ tight_used ht⟩) (fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩),
             fun ⟨h1, h2⟩ => h1.elim Or.inl (fun h1 => Or.inr ⟨h1, h2⟩)⟩
    refine ⟨fun i hi j hj => ?_,
            fun hkn => List.nodup_cons.mpr ⟨fun h => tight_fresh ht ((key _).mp h).1, hkn⟩,
            mem⟩
    obtain ⟨w, hw, hu, hb'⟩ := run_sep TGOAL (fun w => sepAt (mkW w) i j = true) (goal_sep i j hi hj)
      (fun a b z hz h => ops2_sep i j a b z hi hj hz h) L' _ ht.1.2.2.2.2
    have hm' := (mem w).mpr ⟨hw, hu⟩
    obtain ⟨u, hu_mem, hu_eq⟩ := List.mem_map.mp hm'
    have hwf_u : u = mkW u.w := by
      rcases List.mem_cons.mp hu_mem with rfl | hu_mem
      · rfl
      · exact hkwf u hu_mem
    rw [← hu_eq, ← hwf_u] at hb'
    exact ⟨u, hu_mem, hb'⟩

theorem rect0_run {i0 j0 j1 j2 i1 i2 : Nat} (hi0 : i0 < 13) (hj0 : j0 < 12)
    (hj1 : j1 < 12) (hj2 : j2 < 12) (hi1 : i1 < 13) (hi2 : i2 < 13) :
    ∀ (L : List (Nat × Nat × Nat)) (av : Finset Nat) (ws : List W) (a b : W),
      tight TGOAL av L → (ws.map W.w).Nodup → (∀ x ∈ ws, x = mkW x.w) →
      (∀ v, v ∈ ws.map W.w ↔ v ∈ av ∧ used TGOAL L v) → ws.length = L.length + 1 →
      a ∈ ws → b ∈ ws → a.w ≠ b.w →
      uqIn ws a i0 j1 → uqIn ws b i0 j2 → uqIn ws a i1 j0 → uqIn ws b i2 j0 → False := by
  intro L; induction L with
  | nil =>
    intro av ws a b hti hnd _ hm _ ha hb hab _ _ _ _
    have es := single_of hnd ((hm TGOAL).mpr ⟨hti.1, rfl⟩) (fun v hv => ((hm v).mp hv).2)
    have ma : a.w ∈ [TGOAL] := es ▸ List.mem_map_of_mem ha
    have mb : b.w ∈ [TGOAL] := es ▸ List.mem_map_of_mem hb
    simp at ma mb; exact hab (ma.trans mb.symm)
  | cons g L' ih =>
    intro av ws a b hti hnd hwf hm hlen ha hb hab u1 u2 u3 u4
    obtain ⟨ka, kb, hsl, _, _, hz_not, hkept⟩ := step_child av g L' ws 0 L'.length hti le_rfl hnd hwf hm
      (by simp only [List.length_cons] at hlen; omega)
    have hka : ka = false := by cases ka <;> simp at hsl ⊢
    have hkb : kb = false := by cases kb <;> simp at hsl ⊢
    subst hka hkb
    let kept := ws.filter (fun x => decide (x.w ≠ g.1 ∧ x.w ≠ g.2.1))
    have hkwf : ∀ x ∈ kept, x = mkW x.w := fun x hx => hwf x (List.mem_filter.mp hx).1
    have hkm : ∀ v, v ∈ kept.map W.w ↔ (v ∈ ws.map W.w ∧ v ≠ g.1 ∧ v ≠ g.2.1) ∨ (v = g.1 ∧ false = true) ∨ (v = g.2.1 ∧ false = true) := by
      intro v; simp only [kept, List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨x, ⟨hx, n1, n2⟩, rfl⟩; exact Or.inl ⟨⟨x, hx, rfl⟩, n1, n2⟩
      · rintro (⟨⟨x, hx, rfl⟩, n1, n2⟩ | ⟨_, h⟩ | ⟨_, h⟩)
        · exact ⟨x, ⟨hx, n1, n2⟩, rfl⟩
        · simp at h
        · simp at h
    have hknd : (kept.map W.w).Nodup := by
      have : kept.map W.w = (ws.map W.w).filter (fun v => decide (v ≠ g.1 ∧ v ≠ g.2.1)) := by
        rw [List.filter_map]; rfl
      rw [this]; exact hnd.filter _
    obtain ⟨hcov', hnd', hmem'⟩ := hkept kept hkwf hkm
    let ws' := mkW g.2.2 :: kept
    have hwf' : ∀ x ∈ ws', x = mkW x.w := by
      intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exacts [rfl, hkwf x hx]
    have hnd_ws' : (ws'.map W.w).Nodup := hnd' hknd
    have hlen' : ws'.length = L'.length + 1 := by
      have hsub : ws'.length ≤ L'.length + 1 := by
        have := frontier_card TGOAL L' (insert g.2.2 av) (ws'.map W.w) (tight_tail hti) hnd_ws'
          (fun v hv => (hmem' v).mp hv)
        rwa [List.length_map] at this
      have hc2 := short_of (a := g.1) (b := g.2.1) false false
        (hnd.filter (fun v => !decide (v ≠ g.1 ∧ v ≠ g.2.1)))
        (fun v hv => by
          have hv' := List.mem_filter.mp hv
          by_cases e1 : v = g.1
          · exact Or.inl ⟨e1, rfl⟩
          · have e2 : v = g.2.1 := by
              by_contra ne2
              have hd : decide (v ≠ g.1 ∧ v ≠ g.2.1) = true := decide_eq_true ⟨e1, ne2⟩
              rw [hd] at hv'; simp at hv'
            exact Or.inr ⟨e2, rfl⟩)
      have hc3 := List.length_eq_length_filter_add (fun v => decide (v ≠ g.1 ∧ v ≠ g.2.1)) (l := ws.map W.w)
      have hkl : kept.length = ((ws.map W.w).filter (fun v => decide (v ≠ g.1 ∧ v ≠ g.2.1))).length := by
        have hmap : kept.map W.w = (ws.map W.w).filter (fun v => decide (v ≠ g.1 ∧ v ≠ g.2.1)) := by
          rw [List.filter_map]; rfl
        have h1 := congrArg List.length hmap
        rw [List.length_map] at h1
        exact h1
      have hwsl : (ws.map W.w).length = ws.length := List.length_map _
      have hw' : ws'.length = kept.length + 1 := rfl
      simp only [List.length_cons, Bool.toNat_false] at hlen hc2 ⊢
      omega
    have tr_uq : ∀ (c : W) (ii jj : Nat), ii < 13 → jj < 12 → c ∈ ws → uqIn ws c ii jj →
        uqIn ws' (if c.w = g.1 ∨ c.w = g.2.1 then mkW g.2.2 else c) ii jj := by
      intro c ii jj hii hjj hc huq
      obtain ⟨u, hu_mem, hu_sep⟩ := hcov' ii hii jj hjj
      by_cases hcg : c.w = g.1 ∨ c.w = g.2.1
      · rw [ite_eq_left hcg]
        have hku : ∀ y ∈ kept, sepAt y ii jj = false := by
          intro y hy
          have hyf := List.mem_filter.mp hy
          obtain ⟨ny1, ny2⟩ := of_decide_eq_true hyf.2
          refine huq.2 y hyf.1 ?_
          intro eq; rcases hcg with eg | eg <;> exact absurd (eq.trans eg) (by tauto)
        rcases List.mem_cons.mp hu_mem with rfl | hu_k
        · refine ⟨hu_sep, fun y hy hne => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy_k
          · exact absurd rfl hne
          · exact hku y hy_k
        · rw [hku u hu_k] at hu_sep; simp at hu_sep
      · rw [ite_eq_right hcg]
        refine ⟨huq.1, fun y hy hne => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy_k
        · by_contra hzy
          have hzt : sepAt (mkW g.2.2) ii jj = true := Bool.eq_true_of_not_eq_false hzy
          have hg1_mem : ∃ x1 ∈ ws, x1.w = g.1 := List.mem_map.mp ((hm g.1).mpr ⟨hti.1.1, Or.inl rfl⟩)
          have hg2_mem : ∃ x2 ∈ ws, x2.w = g.2.1 := List.mem_map.mp ((hm g.2.1).mpr ⟨hti.1.2.1, Or.inr (Or.inl rfl)⟩)
          obtain ⟨x1, hx1, ex1⟩ := hg1_mem
          obtain ⟨x2, hx2, ex2⟩ := hg2_mem
          rcases ops2_sep ii jj g.1 g.2.1 g.2.2 hii hjj hti.1.2.2.2.1 hzt with s1 | s2
          · rw [← ex1, ← hwf x1 hx1] at s1
            have := huq.2 x1 hx1 (fun e => hcg (Or.inl (e.symm.trans ex1)))
            rw [this] at s1; simp at s1
          · rw [← ex2, ← hwf x2 hx2] at s2
            have := huq.2 x2 hx2 (fun e => hcg (Or.inr (e.symm.trans ex2)))
            rw [this] at s2; simp at s2
        · exact huq.2 y (List.mem_filter.mp hy_k).1 hne
    by_cases hab' : (a.w = g.1 ∨ a.w = g.2.1) ∧ (b.w = g.1 ∨ b.w = g.2.1)
    · have v1 := tr_uq a i0 j1 hi0 hj1 ha u1
      have v3 := tr_uq a i1 j0 hi1 hj0 ha u3
      rw [ite_eq_left hab'.1] at v1 v3
      have hop : g.2.2 ∈ ops2 a.w b.w := by
        have hz := hti.1.2.2.2.1
        rcases hab' with ⟨e1 | e1, e2 | e2⟩
        · exact absurd (e1.trans e2.symm) hab
        · rwa [← e1, ← e2] at hz
        · rw [← e2, ← e1] at hz; exact ops2_swap hz
        · exact absurd (e1.trans e2.symm) hab
      have wa := hwf a ha; have wb := hwf b hb
      have sa1 := u1.1; have sb2 := u2.1; have sa3 := u3.1; have sb4 := u4.1
      have nb1 := u1.2 b hb hab.symm; have nb3 := u3.2 b hb hab.symm
      rw [wa, sepAt_mkW _ _ _ hi0 hj1] at sa1
      rw [wb, sepAt_mkW _ _ _ hi0 hj2] at sb2
      rw [wa, sepAt_mkW _ _ _ hi1 hj0] at sa3
      rw [wb, sepAt_mkW _ _ _ hi2 hj0] at sb4
      rw [wb, sepAt_mkW _ _ _ hi0 hj1] at nb1
      rw [wb, sepAt_mkW _ _ _ hi1 hj0] at nb3
      have vz1 := v1.1; have vz3 := v3.1
      rw [sepAt_mkW _ _ _ hi0 hj1] at vz1
      rw [sepAt_mkW _ _ _ hi1 hj0] at vz3
      simp only [ops2, List.mem_cons, List.not_mem_nil, or_false] at hop
      rcases hop with hland | hlor
      · rw [hland, nl_eq, Nat.testBit_and, Nat.testBit_and] at vz3
        revert sa3 sb4 nb3 vz3
        cases a.w.testBit (pAt i1) <;> cases a.w.testBit (nAt j0) <;>
        cases b.w.testBit (pAt i1) <;> cases b.w.testBit (nAt j0) <;>
        cases b.w.testBit (pAt i2) <;> simp
      · rw [hlor, no_eq, Nat.testBit_or, Nat.testBit_or] at vz1
        revert sa1 sb2 nb1 vz1
        cases a.w.testBit (pAt i0) <;> cases a.w.testBit (nAt j1) <;>
        cases b.w.testBit (pAt i0) <;> cases b.w.testBit (nAt j1) <;>
        cases b.w.testBit (nAt j2) <;> simp
    · let a' := if a.w = g.1 ∨ a.w = g.2.1 then mkW g.2.2 else a
      let b' := if b.w = g.1 ∨ b.w = g.2.1 then mkW g.2.2 else b
      have ha' : a' ∈ ws' := by
        dsimp only [a']; split_ifs with h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨ha, decide_eq_true ⟨fun e => h (Or.inl e), fun e => h (Or.inr e)⟩⟩)
      have hb' : b' ∈ ws' := by
        dsimp only [b']; split_ifs with h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hb, decide_eq_true ⟨fun e => h (Or.inl e), fun e => h (Or.inr e)⟩⟩)
      have hab'_ne : a'.w ≠ b'.w := by
        dsimp only [a', b']
        split_ifs with p q q
        · exact absurd ⟨p, q⟩ hab'
        · intro e; change g.2.2 = b.w at e; exact hz_not (e ▸ List.mem_map_of_mem hb)
        · intro e; change a.w = g.2.2 at e; exact hz_not (e.symm ▸ List.mem_map_of_mem ha)
        · exact hab
      exact ih (insert g.2.2 av) ws' a' b' (tight_tail hti) hnd_ws' hwf' hmem' hlen' ha' hb' hab'_ne
        (tr_uq a i0 j1 hi0 hj1 ha u1) (tr_uq b i0 j2 hi0 hj2 hb u2)
        (tr_uq a i1 j0 hi1 hj0 ha u3) (tr_uq b i2 j0 hi2 hj0 hb u4)

def eqW (x y : W) : Bool :=
  (x.w == y.w) && (x.nn == y.nn) && (x.pa == y.pa) && (x.pb == y.pb) &&
  (x.pc == y.pc) && (x.sa == y.sa) && (x.sb == y.sb) && (x.sc == y.sc)

theorem eqW_eq {x y : W} (h : eqW x y = true) : x = y := by
  cases x; cases y; unfold eqW at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩
  subst e1 e2 e3 e4 e5 e6 e7 e8; rfl

def wfWE : List WE → Bool
  | [] => true
  | x :: tl =>
    eqW x.u (mkW x.u.w) &&
    (x.sfa == Nat.lor x.u.sa (cutA (tl.map WE.u))) &&
    (x.sfb == Nat.lor x.u.sb (cutB (tl.map WE.u))) &&
    (x.sfc == Nat.lor x.u.sc (cutC (tl.map WE.u))) &&
    wfWE tl

def R0W : List Nat := (R0E.map WE.u).map W.w
def C0W : List Nat := (C0E.map WE.u).map W.w
def av0L : List Nat := 0 :: ALL25 :: (R0W ++ C0W)
def av0 : Finset Nat := av0L.toFinset

theorem r0e_wf : wfWE R0E = true := by decide +kernel
theorem c0e_wf : wfWE C0E = true := by decide +kernel
theorem rc_nodup : (R0W ++ C0W).Nodup := by decide +kernel
theorem av0_lt25 : ∀ v ∈ av0L, v < 2 ^ 25 := by decide +kernel
theorem tgoal_not_a0 : isA0 TGOAL = false := by decide +kernel
theorem av0_isA0 : ∀ v ∈ av0L, isA0 v = true := by decide +kernel
theorem r0_closed : ∀ a ∈ (0 :: ALL25 :: R0W), ∀ b ∈ (0 :: ALL25 :: R0W),
    isA0 (Nat.land a b) = true ∧ isA0 (Nat.lor a b) = true := by decide +kernel
theorem c0_closed : ∀ a ∈ (0 :: ALL25 :: C0W), ∀ b ∈ (0 :: ALL25 :: C0W),
    isA0 (Nat.land a b) = true ∧ isA0 (Nat.lor a b) = true := by decide +kernel
theorem rq_lt : RQA < 2 ^ 48 ∧ RQB < 2 ^ 48 ∧ RQC < 2 ^ 60 := by decide +kernel
theorem cq_lt : CQA < 2 ^ 48 ∧ CQB < 2 ^ 48 ∧ CQC < 2 ^ 60 := by decide +kernel
theorem c0_disj_rq : Nat.land (cutA (C0E.map WE.u)) RQA = 0 ∧
    Nat.land (cutB (C0E.map WE.u)) RQB = 0 ∧
    Nat.land (cutC (C0E.map WE.u)) RQC = 0 := by decide +kernel
theorem r0_disj_cq : Nat.land (cutA (R0E.map WE.u)) CQA = 0 ∧
    Nat.land (cutB (R0E.map WE.u)) CQB = 0 ∧
    Nat.land (cutC (R0E.map WE.u)) CQC = 0 := by decide +kernel

def expR (b0 b1 b2 b3 b4 : Bool) : Nat :=
  b01 b0 + 32 * (b01 b1 + 32 * (b01 b2 + 32 * (b01 b3 + 32 * b01 b4)))

def expC (b0 b1 b2 b3 b4 : Bool) : Nat :=
  b01 b0 + 2 * (b01 b1 + 2 * (b01 b2 + 2 * (b01 b3 + 2 * b01 b4)))

theorem expR_lt (b0 b1 b2 b3 b4 : Bool) : expR b0 b1 b2 b3 b4 < 2 ^ 21 := by
  revert b0 b1 b2 b3 b4; decide +kernel

theorem expR_bit : ∀ (b0 b1 b2 b3 b4 : Bool) (k : Fin 21),
    (expR b0 b1 b2 b3 b4).testBit k.1 =
      ((k.1 == 0 && b0) || (k.1 == 5 && b1) || (k.1 == 10 && b2) || (k.1 == 15 && b3) || (k.1 == 20 && b4)) := by
  decide +kernel

theorem m108_bit : ∀ k : Fin 21,
    (1082401 : Nat).testBit k.1 = (k.1 == 0 || k.1 == 5 || k.1 == 10 || k.1 == 15 || k.1 == 20) := by
  decide +kernel

theorem expR_in_av0 : ∀ b0 b1 b2 b3 b4 : Bool, Nat.mul (expR b0 b1 b2 b3 b4) 31 ∈ av0L := by
  decide +kernel

theorem expC_in_av0 : ∀ m : Fin 32, Nat.mul m.1 1082401 ∈ av0L := by
  decide +kernel

theorem land_1082401 (z : Nat) :
    Nat.land z 1082401 = expR (z.testBit 0) (z.testBit 5) (z.testBit 10) (z.testBit 15) (z.testBit 20) := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 21
  · have hb1 := expR_bit (z.testBit 0) (z.testBit 5) (z.testBit 10) (z.testBit 15) (z.testBit 20) ⟨k, hk⟩
    have hb2 := m108_bit ⟨k, hk⟩
    dsimp only at hb1 hb2
    rw [nl_eq, Nat.testBit_and, hb1, hb2]
    interval_cases k <;> simp
  · have hle : 2 ^ 21 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have l1 : Nat.land z 1082401 < 2 ^ 21 := Nat.and_lt_two_pow z (by decide)
    have l2 := expR_lt (z.testBit 0) (z.testBit 5) (z.testBit 10) (z.testBit 15) (z.testBit 20)
    rw [Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le l1 hle),
        Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le l2 hle)]

theorem isA0_mem_av0 {z : Nat} (h : isA0 z = true) : z ∈ av0 := by
  rw [av0, List.mem_toFinset]
  unfold isA0 at h; rw [brec_eq] at h
  split_ifs at h with h1
  · have eq := Nat.eq_of_beq_eq_true h1
    rw [← eq, land_1082401]
    exact expR_in_av0 _ _ _ _ _
  · have eq := Nat.eq_of_beq_eq_true h
    have hlt : Nat.land z 31 < 32 := Nat.and_lt_two_pow z (by decide : 31 < 2 ^ 5)
    rw [← eq]
    exact expC_in_av0 ⟨Nat.land z 31, hlt⟩

theorem ble_of_le : ∀ a b : Nat, a ≤ b → Nat.ble a b = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => absurd h (by omega)
  | a + 1, b + 1, h => ble_of_le a b (by omega)

theorem memW_false (zw : Nat) : ∀ ws : List W, zw ∉ ws.map W.w → memW zw ws = false
  | [], _ => rfl
  | x :: tl, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    change Bool.rec (memW zw tl) true (Nat.beq zw x.w) = false
    have hne : Nat.beq zw x.w = false := by
      cases hb : Nat.beq zw x.w
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) h.1
    rw [hne]; exact memW_false zw tl h.2

theorem isGoalW_single {x : W} (h : x.w = TGOAL) : isGoalW [x] = true := by
  change Nat.beq x.w TGOAL = true
  rw [h]; exact Nat.beq_refl TGOAL

theorem wfWE_mem : ∀ {xs : List WE} {u : W}, wfWE xs = true → u ∈ xs.map WE.u → u = mkW u.w
  | [], _, _, h => by simp at h
  | x :: tl, u, hwf, hm => by
    unfold wfWE at hwf
    simp only [Bool.and_eq_true] at hwf
    rcases List.mem_cons.mp hm with rfl | hm
    · exact eqW_eq hwf.1.1.1.1
    · exact wfWE_mem hwf.2 hm

theorem cut_subset_lanes {xs ys : List W} (hsub : ∀ u ∈ xs, u ∈ ys) (i j : Nat) :
    laneAt (cutA xs) (cutB xs) (cutC xs) i j = true → laneAt (cutA ys) (cutB ys) (cutC ys) i j = true := by
  rw [cutAt_iff, cutAt_iff]
  rintro ⟨u, hu, hs⟩; exact ⟨u, hsub u hu, hs⟩

theorem disj_no_sep {xs : List W} {ma mb mc : Nat}
    (hd : Nat.land (cutA xs) ma = 0 ∧ Nat.land (cutB xs) mb = 0 ∧ Nat.land (cutC xs) mc = 0)
    {u : W} (hu : u ∈ xs) {i j : Nat} (hm : laneAt ma mb mc i j = true) :
    sepAt u i j = false := by
  by_contra hne
  have hs : sepAt u i j = true := Bool.eq_true_of_not_eq_false hne
  have hc : laneAt (cutA xs) (cutB xs) (cutC xs) i j = true := (cutAt_iff xs i j).mpr ⟨u, hu, hs⟩
  have hand : laneAt (Nat.land (cutA xs) ma) (Nat.land (cutB xs) mb) (Nat.land (cutC xs) mc) i j = true := by
    rw [laneAt_and, hc, hm]; rfl
  rw [hd.1, hd.2.1, hd.2.2, laneAt_zero] at hand; simp at hand

theorem step_pair (av : Finset Nat) (g : Nat × Nat × Nat) (L' : List (Nat × Nat × Nat))
    (ws : List W) (a b : W) (r : List W) (e k : Nat)
    (ht : tight TGOAL av (g :: L')) (hl : L'.length ≤ k) (he_le : e ≤ 1)
    (hnd : (ws.map W.w).Nodup) (hwf : ∀ x ∈ ws, x = mkW x.w)
    (hm : ∀ v, v ∈ ws.map W.w ↔ v ∈ av ∧ used TGOAL (g :: L') v)
    (he : e + ws.length = k + 2)
    (hpart : ∀ v, v ∈ ws.map W.w ↔ v = a.w ∨ v = b.w ∨ v ∈ r.map W.w)
    (hr_nd : (r.map W.w).Nodup) (ha_wf : a = mkW a.w) (hb_wf : b = mkW b.w)
    (hr_wf : ∀ x ∈ r, x = mkW x.w)
    (ha_not_r : a.w ∉ r.map W.w) (hb_not_r : b.w ∉ r.map W.w)
    (hg_pair : (a.w = g.1 ∧ b.w = g.2.1) ∨ (a.w = g.2.1 ∧ b.w = g.1)) :
    g.2.2 ∉ ws.map W.w ∧
    ((∀ i < 13, ∀ j < 12, ∃ u ∈ mkW g.2.2 :: r, sepAt u i j = true) ∧
      ((mkW g.2.2 :: r).map W.w).Nodup ∧
      (∀ v, v ∈ (mkW g.2.2 :: r).map W.w ↔ v ∈ insert g.2.2 av ∧ used TGOAL L' v) ∨
     e = 1 ∧
       ((∀ i < 13, ∀ j < 12, ∃ u ∈ mkW g.2.2 :: a :: r, sepAt u i j = true) ∧
         ((mkW g.2.2 :: a :: r).map W.w).Nodup ∧
         (∀ v, v ∈ (mkW g.2.2 :: a :: r).map W.w ↔ v ∈ insert g.2.2 av ∧ used TGOAL L' v) ∨
        (∀ i < 13, ∀ j < 12, ∃ u ∈ mkW g.2.2 :: b :: r, sepAt u i j = true) ∧
         ((mkW g.2.2 :: b :: r).map W.w).Nodup ∧
         (∀ v, v ∈ (mkW g.2.2 :: b :: r).map W.w ↔ v ∈ insert g.2.2 av ∧ used TGOAL L' v))) := by
  obtain ⟨ka, kb, hsl, _, _, hz_not, hkept⟩ := step_child av g L' ws e k ht hl hnd hwf hm he
  refine ⟨hz_not, ?_⟩
  have r_iff : ∀ v, v ∈ r.map W.w ↔ v ∈ ws.map W.w ∧ v ≠ g.1 ∧ v ≠ g.2.1 := by
    intro v; rw [hpart v]
    rcases hg_pair with ⟨ea, eb⟩ | ⟨ea, eb⟩
    · rw [ea, eb]
      constructor
      · intro hr; exact ⟨Or.inr (Or.inr hr), fun e => ha_not_r (ea ▸ e ▸ hr), fun e => hb_not_r (eb ▸ e ▸ hr)⟩
      · rintro ⟨h1, n1, n2⟩; rcases h1 with e | e | hr; exacts [absurd e n1, absurd e n2, hr]
    · rw [ea, eb]
      constructor
      · intro hr; exact ⟨Or.inr (Or.inr hr), fun e => hb_not_r (eb ▸ e ▸ hr), fun e => ha_not_r (ea ▸ e ▸ hr)⟩
      · rintro ⟨h1, n1, n2⟩; rcases h1 with e | e | hr; exacts [absurd e n2, absurd e n1, hr]
  cases hka : ka <;> cases hkb : kb
  · subst hka hkb
    obtain ⟨c1, c2, c3⟩ := hkept r hr_wf (fun v => by simp [r_iff v])
    exact Or.inl ⟨c1, c2 hr_nd, c3⟩
  · subst hka hkb
    have he1 : e = 1 := by simp at hsl; omega
    refine Or.inr ⟨he1, ?_⟩
    rcases hg_pair with ⟨ea, eb⟩ | ⟨ea, eb⟩
    · refine Or.inr ?_
      have bw_wf : ∀ x ∈ b :: r, x = mkW x.w := fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hb_wf) (hr_wf x)
      obtain ⟨c1, c2, c3⟩ := hkept (b :: r) bw_wf (fun v => by
        simp only [List.map_cons, List.mem_cons, r_iff v, eb, Bool.false_eq_true, and_false, and_true, false_or]
        exact or_comm)
      exact ⟨c1, c2 (List.nodup_cons.mpr ⟨hb_not_r, hr_nd⟩), c3⟩
    · refine Or.inl ?_
      have aw_wf : ∀ x ∈ a :: r, x = mkW x.w := fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ ha_wf) (hr_wf x)
      obtain ⟨c1, c2, c3⟩ := hkept (a :: r) aw_wf (fun v => by
        simp only [List.map_cons, List.mem_cons, r_iff v, ea, Bool.false_eq_true, and_false, and_true, false_or]
        exact or_comm)
      exact ⟨c1, c2 (List.nodup_cons.mpr ⟨ha_not_r, hr_nd⟩), c3⟩
  · subst hka hkb
    have he1 : e = 1 := by simp at hsl; omega
    refine Or.inr ⟨he1, ?_⟩
    rcases hg_pair with ⟨ea, eb⟩ | ⟨ea, eb⟩
    · refine Or.inl ?_
      have aw_wf : ∀ x ∈ a :: r, x = mkW x.w := fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ ha_wf) (hr_wf x)
      obtain ⟨c1, c2, c3⟩ := hkept (a :: r) aw_wf (fun v => by
        simp only [List.map_cons, List.mem_cons, r_iff v, ea, Bool.false_eq_true, and_true, and_false, or_false]
        exact or_comm)
      exact ⟨c1, c2 (List.nodup_cons.mpr ⟨ha_not_r, hr_nd⟩), c3⟩
    · refine Or.inr ?_
      have bw_wf : ∀ x ∈ b :: r, x = mkW x.w := fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hb_wf) (hr_wf x)
      obtain ⟨c1, c2, c3⟩ := hkept (b :: r) bw_wf (fun v => by
        simp only [List.map_cons, List.mem_cons, r_iff v, eb, Bool.false_eq_true, and_true, and_false, or_false]
        exact or_comm)
      exact ⟨c1, c2 (List.nodup_cons.mpr ⟨hb_not_r, hr_nd⟩), c3⟩
  · subst hka hkb; simp at hsl; omega

theorem full3_of_cov_cons {z : W} {ba bb bc : Nat} {r : List W}
    (hz_wf : z = mkW z.w) (hb_lt : ba < 2 ^ 48 ∧ bb < 2 ^ 48 ∧ bc < 2 ^ 60)
    (hb_iff : ∀ i < 13, ∀ j < 12, laneAt ba bb bc i j = true ↔ ∃ u ∈ r, sepAt u i j = true)
    (hcov : ∀ i < 13, ∀ j < 12, ∃ u ∈ z :: r, sepAt u i j = true) :
    full3 (Nat.lor z.sa ba) (Nat.lor z.sb bb) (Nat.lor z.sc bc) = true := by
  obtain ⟨za, zb, zc⟩ := mkW_lt48 z.w
  rw [← hz_wf] at za zb zc
  refine full3_of_lanes (Nat.or_lt_two_pow za hb_lt.1) (Nat.or_lt_two_pow zb hb_lt.2.1) (Nat.or_lt_two_pow zc hb_lt.2.2) ?_
  intro i hi j hj
  rw [laneAt_or, Bool.or_eq_true]
  obtain ⟨u, hu, hs⟩ := hcov i hi j hj
  rcases List.mem_cons.mp hu with rfl | hu
  · exact Or.inl hs
  · exact Or.inr ((hb_iff i hi j hj).mpr ⟨u, hu, hs⟩)

theorem full3_of_cov_cons2 {z x : W} {ba bb bc : Nat} {r : List W}
    (hz_wf : z = mkW z.w) (hx_wf : x = mkW x.w) (hb_lt : ba < 2 ^ 48 ∧ bb < 2 ^ 48 ∧ bc < 2 ^ 60)
    (hb_iff : ∀ i < 13, ∀ j < 12, laneAt ba bb bc i j = true ↔ ∃ u ∈ r, sepAt u i j = true)
    (hcov : ∀ i < 13, ∀ j < 12, ∃ u ∈ z :: x :: r, sepAt u i j = true) :
    full3 (Nat.lor (Nat.lor z.sa ba) x.sa) (Nat.lor (Nat.lor z.sb bb) x.sb) (Nat.lor (Nat.lor z.sc bc) x.sc) = true := by
  obtain ⟨za, zb, zc⟩ := mkW_lt48 z.w
  obtain ⟨xa, xb, xc⟩ := mkW_lt48 x.w
  rw [← hz_wf] at za zb zc
  rw [← hx_wf] at xa xb xc
  refine full3_of_lanes
    (Nat.or_lt_two_pow (Nat.or_lt_two_pow za hb_lt.1) xa)
    (Nat.or_lt_two_pow (Nat.or_lt_two_pow zb hb_lt.2.1) xb)
    (Nat.or_lt_two_pow (Nat.or_lt_two_pow zc hb_lt.2.2) xc) ?_
  intro i hi j hj
  rw [laneAt_or, laneAt_or, Bool.or_eq_true, Bool.or_eq_true]
  obtain ⟨u, hu, hs⟩ := hcov i hi j hj
  rcases List.mem_cons.mp hu with rfl | hu
  · exact Or.inl (Or.inl hs)
  · rcases List.mem_cons.mp hu with rfl | hu
    · exact Or.inr hs
    · exact Or.inl (Or.inr ((hb_iff i hi j hj).mpr ⟨u, hu, hs⟩))

theorem tryZ_hit {ih : Nat → List W → Bool} {e : Nat} {ws : List W} {thr : Nat}
    {a b : W} {sk rest : List W} {ba bb bc zw znn zpa zpb zpc : Nat}
    (hthr : thr ≤ zw) (hna0 : isA0 zw = false) (hnmem : zw ∉ ws.map W.w)
    (hz_wf : (⟨zw, znn, zpa, zpb, zpc, Nat.mul zpa znn, Nat.mul zpb znn, Nat.mul zpc znn⟩ : W) = mkW zw)
    (ha_wf : a = mkW a.w) (hb_wf : b = mkW b.w)
    (hb_lt : ba < 2 ^ 48 ∧ bb < 2 ^ 48 ∧ bc < 2 ^ 60)
    (hb_iff : ∀ i < 13, ∀ j < 12, laneAt ba bb bc i j = true ↔ ∃ u ∈ revAppW sk rest, sepAt u i j = true)
    (hbranch :
      ((∀ i < 13, ∀ j < 12, ∃ u ∈ mkW zw :: revAppW sk rest, sepAt u i j = true) ∧ ih e (mkW zw :: revAppW sk rest) = true) ∨
      (e = 1 ∧
        (((∀ i < 13, ∀ j < 12, ∃ u ∈ mkW zw :: a :: revAppW sk rest, sepAt u i j = true) ∧ ih 0 (mkW zw :: a :: revAppW sk rest) = true) ∨
         ((∀ i < 13, ∀ j < 12, ∃ u ∈ mkW zw :: b :: revAppW sk rest, sepAt u i j = true) ∧ ih 0 (mkW zw :: b :: revAppW sk rest) = true)))) :
    tryZ ih e ws thr a b sk rest ba bb bc zw znn zpa zpb zpc = true := by
  unfold tryZ
  rw [st_eq, ble_of_le thr zw hthr]
  change Bool.rec (Bool.rec _ false (memW zw ws)) false (isA0 zw) = true
  rw [hna0]
  change Bool.rec _ false (memW zw ws) = true
  rw [memW_false zw ws hnmem]
  dsimp only
  rw [st_eq, st_eq, st_eq, st_eq, st_eq, st_eq, st_eq, st_eq, st_eq, st_eq]
  have hsa : Nat.mul zpa znn = (mkW zw).sa := congrArg W.sa hz_wf
  have hsb : Nat.mul zpb znn = (mkW zw).sb := congrArg W.sb hz_wf
  have hsc : Nat.mul zpc znn = (mkW zw).sc := congrArg W.sc hz_wf
  rw [hz_wf, hsa, hsb, hsc, stLW_eq]
  rcases hbranch with ⟨hcov, hih⟩ | ⟨rfl, ⟨hcov, hih⟩ | ⟨hcov, hih⟩⟩
  · have hf := full3_of_cov_cons (z := mkW zw) rfl hb_lt hb_iff hcov
    rw [hf, hih]
  · rw [brec_or, Bool.or_eq_true]; refine Or.inr ?_
    change Bool.rec _ true _ = true
    rw [brec_or, Bool.or_eq_true]; refine Or.inl ?_
    rw [stLW_eq, full3_of_cov_cons2 (z := mkW zw) rfl ha_wf hb_lt hb_iff hcov, hih]
  · rw [brec_or, Bool.or_eq_true]; refine Or.inr ?_
    change Bool.rec _ true _ = true
    rw [brec_or, Bool.or_eq_true]; refine Or.inr ?_
    rw [stLW_eq, full3_of_cov_cons2 (z := mkW zw) rfl hb_wf hb_lt hb_iff hcov, hih]

theorem inner_hit {ih : Nat → List W → Bool} {e : Nat} {ws : List W} {thr : Nat} {a b : W} :
    ∀ (p2 p3 : List W) (aa ab ac : Nat) (sk : List W),
      a = mkW a.w → b = mkW b.w →
      aa < 2 ^ 48 ∧ ab < 2 ^ 48 ∧ ac < 2 ^ 60 →
      (∀ x ∈ p2 ++ b :: p3, x = mkW x.w) →
      (∀ i < 13, ∀ j < 12, laneAt aa ab ac i j = true ↔ ∃ u ∈ sk, sepAt u i j = true) →
      (∀ ba bb bc : Nat,
        ba < 2 ^ 48 ∧ bb < 2 ^ 48 ∧ bc < 2 ^ 60 →
        (∀ i < 13, ∀ j < 12, laneAt ba bb bc i j = true ↔ ∃ u ∈ revAppW (p2.reverse ++ sk) p3, sepAt u i j = true) →
        (tryZ ih e ws thr a b (p2.reverse ++ sk) p3 ba bb bc
           (Nat.land a.w b.w) (Nat.lor a.nn b.nn) (Nat.land a.pa b.pa) (Nat.land a.pb b.pb) (Nat.land a.pc b.pc) = true ∨
         tryZ ih e ws thr a b (p2.reverse ++ sk) p3 ba bb bc
           (Nat.lor a.w b.w) (Nat.land a.nn b.nn) (Nat.lor a.pa b.pa) (Nat.lor a.pb b.pb) (Nat.lor a.pc b.pc) = true)) →
      inner ih e ws thr a (p2 ++ b :: p3) aa ab ac sk = true := by
  intro p2; induction p2 with
  | nil =>
    intro p3 aa ab ac sk ha_wf hb_wf ha_lt hp_wf ha_iff hboth
    simp only [List.nil_append, List.reverse_nil] at hp_wf hboth ⊢
    dsimp only [inner]
    rw [st_eq]; rw [st_eq]; rw [st_eq]
    obtain ⟨pa, pb, pc⟩ := cut_lt p3 (fun x hx => hp_wf x (List.mem_cons_of_mem _ hx))
    have hb_lt : Nat.lor aa (cutA p3) < 2 ^ 48 ∧ Nat.lor ab (cutB p3) < 2 ^ 48 ∧ Nat.lor ac (cutC p3) < 2 ^ 60 :=
      ⟨Nat.or_lt_two_pow ha_lt.1 pa, Nat.or_lt_two_pow ha_lt.2.1 pb, Nat.or_lt_two_pow ha_lt.2.2 pc⟩
    have hb_iff : ∀ i < 13, ∀ j < 12, laneAt (Nat.lor aa (cutA p3)) (Nat.lor ab (cutB p3)) (Nat.lor ac (cutC p3)) i j = true ↔
        ∃ u ∈ revAppW sk p3, sepAt u i j = true := by
      intro i hi j hj
      rw [laneAt_or, Bool.or_eq_true, ha_iff i hi j hj, cutAt_iff, revAppW_eq]
      constructor
      · rintro (⟨u, h1, h2⟩ | ⟨u, h1, h2⟩)
        · exact ⟨u, List.mem_append_left _ (List.mem_reverse.mpr h1), h2⟩
        · exact ⟨u, List.mem_append_right _ h1, h2⟩
      · rintro ⟨u, hu, h2⟩
        rcases List.mem_append.mp hu with h1 | h1
        · exact Or.inl ⟨u, List.mem_reverse.mp h1, h2⟩
        · exact Or.inr ⟨u, h1, h2⟩
    rw [brec_or, brec_or, Bool.or_eq_true, Bool.or_eq_true]
    rcases hboth _ _ _ hb_lt hb_iff with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  | cons x p2 ihP =>
    intro p3 aa ab ac sk ha_wf hb_wf ha_lt hp_wf ha_iff hboth
    simp only [List.cons_append] at hp_wf ⊢
    dsimp only [inner]
    rw [st_eq]; rw [st_eq]; rw [st_eq]
    rw [brec_or, brec_or, Bool.or_eq_true, Bool.or_eq_true]
    refine Or.inr (Or.inr ?_)
    rw [st_eq]; rw [st_eq]; rw [st_eq]
    have hx_wf := hp_wf x List.mem_cons_self
    obtain ⟨xa, xb, xc⟩ := mkW_lt48 x.w
    rw [← hx_wf] at xa xb xc
    refine ihP p3 (Nat.lor aa x.sa) (Nat.lor ab x.sb) (Nat.lor ac x.sc) (x :: sk) ha_wf hb_wf
      ⟨Nat.or_lt_two_pow ha_lt.1 xa, Nat.or_lt_two_pow ha_lt.2.1 xb, Nat.or_lt_two_pow ha_lt.2.2 xc⟩
      (fun y hy => hp_wf y (List.mem_cons_of_mem _ hy))
      (fun i hi j hj => by rw [laneAt_or, Bool.or_eq_true, ha_iff i hi j hj]; simp [sepAt, or_comm]) ?_
    intro ba bb bc hb_lt hb_iff
    have hsk : p2.reverse ++ (x :: sk) = (x :: p2).reverse ++ sk := by simp [List.reverse_cons, List.append_assoc]
    rw [hsk] at hb_iff ⊢
    exact hboth ba bb bc hb_lt hb_iff

theorem outer_hit {ih : Nat → List W → Bool} {e : Nat} {ws : List W} {thr : Nat} {a : W} :
    ∀ (q restA : List W) (aa ab ac : Nat) (pre : List W),
      aa < 2 ^ 48 ∧ ab < 2 ^ 48 ∧ ac < 2 ^ 60 →
      (∀ x ∈ q, x = mkW x.w) →
      (∀ i < 13, ∀ j < 12, laneAt aa ab ac i j = true ↔ ∃ u ∈ pre, sepAt u i j = true) →
      (∀ naa nab nac : Nat,
        naa < 2 ^ 48 ∧ nab < 2 ^ 48 ∧ nac < 2 ^ 60 →
        (∀ i < 13, ∀ j < 12, laneAt naa nab nac i j = true ↔ ∃ u ∈ q.reverse ++ pre, sepAt u i j = true) →
        inner ih e ws thr a restA naa nab nac (q.reverse ++ pre) = true) →
      outer ih e ws thr (q ++ a :: restA) aa ab ac pre = true := by
  intro q; induction q with
  | nil =>
    intro restA aa ab ac pre ha_lt _ ha_iff hinner
    simp only [List.nil_append, List.reverse_nil] at hinner ⊢
    dsimp only [outer]
    rw [brec_or, Bool.or_eq_true]; exact Or.inl (hinner aa ab ac ha_lt ha_iff)
  | cons x q ihQ =>
    intro restA aa ab ac pre ha_lt hq_wf ha_iff hinner
    simp only [List.cons_append]
    dsimp only [outer]
    rw [brec_or, Bool.or_eq_true]; refine Or.inr ?_
    rw [st_eq]; rw [st_eq]; rw [st_eq]
    have hx_wf := hq_wf x List.mem_cons_self
    obtain ⟨xa, xb, xc⟩ := mkW_lt48 x.w
    rw [← hx_wf] at xa xb xc
    refine ihQ restA (Nat.lor aa x.sa) (Nat.lor ab x.sb) (Nat.lor ac x.sc) (x :: pre)
      ⟨Nat.or_lt_two_pow ha_lt.1 xa, Nat.or_lt_two_pow ha_lt.2.1 xb, Nat.or_lt_two_pow ha_lt.2.2 xc⟩
      (fun y hy => hq_wf y (List.mem_cons_of_mem _ hy))
      (fun i hi j hj => by rw [laneAt_or, Bool.or_eq_true, ha_iff i hi j hj]; simp [sepAt, or_comm]) ?_
    intro naa nab nac hlt hiff
    have hpre : q.reverse ++ (x :: pre) = (x :: q).reverse ++ pre := by simp [List.reverse_cons, List.append_assoc]
    rw [hpre] at hiff ⊢
    exact hinner naa nab nac hlt hiff

theorem split_two_nodup {ws : List W} {u v : Nat} (hnd : (ws.map W.w).Nodup)
    (hu : u ∈ ws.map W.w) (hv : v ∈ ws.map W.w) (hne : u ≠ v) :
    ∃ p1 : List W, ∃ a : W, ∃ p2 : List W, ∃ b : W, ∃ p3 : List W,
      ws = p1 ++ a :: p2 ++ b :: p3 ∧ ((a.w = u ∧ b.w = v) ∨ (a.w = v ∧ b.w = u)) := by
  induction ws with
  | nil => simp at hu
  | cons x tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnd hu hv
    by_cases hxu : x.w = u
    · have hv_tl : v ∈ tl.map W.w := hv.resolve_left (fun e => hne (hxu ▸ e.symm))
      obtain ⟨y, hy, ey⟩ := List.mem_map.mp hv_tl
      obtain ⟨p2, p3, htl⟩ := List.append_of_mem hy
      exact ⟨[], x, p2, y, p3, by simp [htl], Or.inl ⟨hxu, ey⟩⟩
    · by_cases hxv : x.w = v
      · have hu_tl : u ∈ tl.map W.w := hu.resolve_left (fun e => hxu e.symm)
        obtain ⟨y, hy, ey⟩ := List.mem_map.mp hu_tl
        obtain ⟨p2, p3, htl⟩ := List.append_of_mem hy
        exact ⟨[], x, p2, y, p3, by simp [htl], Or.inr ⟨hxv, ey⟩⟩
      · obtain ⟨p1, a, p2, b, p3, htl, hp⟩ := ih hnd.2
          (hu.resolve_left (fun e => hxu e.symm)) (hv.resolve_left (fun e => hxv e.symm))
        exact ⟨x :: p1, a, p2, b, p3, by simp [htl, List.append_assoc], hp⟩

theorem ws_goal_of_nil {av : Finset Nat} {ws : List W} (hti : tight TGOAL av [])
    (hnd : (ws.map W.w).Nodup) (hm : ∀ v, v ∈ ws.map W.w ↔ v ∈ av ∧ used TGOAL [] v) :
    isGoalW ws = true := by
  have es := single_of hnd ((hm TGOAL).mpr ⟨hti.1, rfl⟩) (fun v hv => ((hm v).mp hv).2)
  cases ws with
  | nil => simp at es
  | cons x tl =>
    cases tl with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq] at es
      exact isGoalW_single es.1
    | cons _ _ => simp at es

theorem perm_two {p1 p2 p3 : List W} {a b : W} :
    (p1 ++ a :: p2 ++ b :: p3).Perm (a :: b :: (p1 ++ p2 ++ p3)) := by
  have h1 : (p1 ++ a :: (p2 ++ b :: p3)).Perm (a :: (p1 ++ (p2 ++ b :: p3))) := List.perm_middle
  have h2 : ((p1 ++ p2) ++ b :: p3).Perm (b :: ((p1 ++ p2) ++ p3)) := List.perm_middle
  simp only [List.append_assoc] at h1 h2 ⊢
  exact h1.trans (List.Perm.cons a h2)

theorem decomp_two_props {ws p1 p2 p3 : List W} {a b : W}
    (hws : ws = p1 ++ a :: p2 ++ b :: p3) (hnd : (ws.map W.w).Nodup) (hwf : ∀ x ∈ ws, x = mkW x.w) :
    let r := p1 ++ p2 ++ p3
    (∀ v, v ∈ ws.map W.w ↔ v = a.w ∨ v = b.w ∨ v ∈ r.map W.w) ∧
    (r.map W.w).Nodup ∧ a = mkW a.w ∧ b = mkW b.w ∧ (∀ x ∈ r, x = mkW x.w) ∧
    a.w ∉ r.map W.w ∧ b.w ∉ r.map W.w ∧ ws.length = r.length + 2 := by
  subst hws
  have hpm := (@perm_two p1 p2 p3 a b).map W.w
  have hnd' := hpm.nodup_iff.mp hnd
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd'
  refine ⟨fun v => by rw [hpm.mem_iff]; simp only [List.map_cons, List.mem_cons],
    hnd'.2.2,
    hwf a (by simp),
    hwf b (by simp),
    fun x hx => hwf x (by
      rcases List.mem_append.mp hx with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact List.mem_append_left _ (List.mem_append_left _ h1)
        · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ h2))
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h3)),
    hnd'.1.2,
    hnd'.2.1,
    by simp; omega⟩

theorem next_head_ord {av : Finset Nat} {g : Nat × Nat × Nat} {L' : List (Nat × Nat × Nat)}
    (hti : tight TGOAL av (g :: L')) (hn : normal av (g :: L')) :
    ∀ g2, L'.head? = some g2 → g2.1 ≠ g.2.2 → g2.2.1 ≠ g.2.2 → g.2.2 ≤ g2.2.2 := by
  intro g2 hg2 ne1 ne2
  have hr' := hti.1.2.2.2.2
  cases L' with
  | nil => simp at hg2
  | cons g3 L'' =>
    simp only [List.head?_cons, Option.some.injEq] at hg2; subst g3
    have a1 : g2.1 ∈ av := (Finset.mem_insert.mp hr'.1).resolve_left ne1
    have a2 : g2.2.1 ∈ av := (Finset.mem_insert.mp hr'.2.1).resolve_left ne2
    have hn1 := hn.1 g2 (by simp)
    by_contra hlt; exact hn1 ⟨a1, a2, by omega⟩

theorem node_complete : ∀ (k : Nat) (L : List (Nat × Nat × Nat)) (av : Finset Nat) (ws : List W) (e : Nat),
    av0 ⊆ av → tight TGOAL av L → normal av L → L.length ≤ k → e ≤ 1 →
    (ws.map W.w).Nodup → (∀ x ∈ ws, x = mkW x.w) →
    (∀ v, v ∈ ws.map W.w ↔ v ∈ av ∧ used TGOAL L v) →
    e + ws.length = k + 1 →
    (∀ h tl g, ws = h :: tl → L.head? = some g → g.1 ≠ h.w → g.2.1 ≠ h.w → h.w ≤ g.2.2) →
    node k e ws = true := by
  intro k; induction k with
  | zero =>
    intro L av ws e _ hti _ hl _ hnd _ hm _ _
    cases L with
    | nil => exact ws_goal_of_nil hti hnd hm
    | cons _ _ => simp at hl
  | succ k ih =>
    intro L av ws e hav0 hti hn hl he_le hnd hwf hm he hord
    cases L with
    | nil =>
      have hg := ws_goal_of_nil hti hnd hm
      change Bool.rec _ true (isGoalW ws) = true
      rw [hg]
    | cons g L' =>
      change Bool.rec _ true (isGoalW ws) = true
      rw [brec_or, Bool.or_eq_true]
      suffices hgo : goPairs (node k) e ws = true by
        refine Or.inr ?_
        cases e with
        | zero =>
          change Bool.rec (goPairs (node k) 0 ws) false (rectMask FA FB FC ws) = true
          cases hrm : rectMask FA FB FC ws
          · exact hgo
          · exfalso
            have fc := frontier_card TGOAL (g :: L') av (ws.map W.w) hti hnd (fun v hv => (hm v).mp hv)
            rw [List.length_map] at fc
            have hlen : ws.length = (g :: L').length + 1 := by simp only [List.length_cons] at hl fc ⊢; omega
            obtain ⟨a, ha, b, hb, hab, i0, hi0, j0, hj0, j1, hj1, j2, hj2, i1, hi1, i2, hi2, _, _, _, _, u1, u2, u3, u4⟩ :=
              rectMask_sound hnd hrm
            exact rect0_run hi0 hj0 hj1 hj2 hi1 hi2 (g :: L') av ws a b hti hnd hwf hm hlen ha hb hab u1 u2 u3 u4
        | succ e1 => exact hgo
      have ha_mem : g.1 ∈ ws.map W.w := (hm _).mpr ⟨hti.1.1, Or.inl rfl⟩
      have hb_mem : g.2.1 ∈ ws.map W.w := (hm _).mpr ⟨hti.1.2.1, Or.inr (Or.inl rfl)⟩
      obtain ⟨p1, a, p2, b, p3, hws, hg_pair⟩ := split_two_nodup hnd ha_mem hb_mem hti.1.2.2.1
      obtain ⟨hpart, hr_nd, ha_wf, hb_wf, hr_wf, ha_not_r, hb_not_r, hws_len⟩ := decomp_two_props hws hnd hwf
      have hl' : L'.length ≤ k := by simp at hl; omega
      obtain ⟨hz_not, hstep⟩ := step_pair av g L' ws a b (p1 ++ p2 ++ p3) e k hti hl' he_le hnd hwf hm he
        hpart hr_nd ha_wf hb_wf hr_wf ha_not_r hb_not_r hg_pair
      have hna0 : isA0 g.2.2 = false := by
        cases hb0 : isA0 g.2.2
        · rfl
        · exact absurd (hav0 (isA0_mem_av0 hb0)) (tight_fresh hti)
      have hop : g.2.2 ∈ ops2 a.w b.w := by
        have hz := hti.1.2.2.2.1
        rcases hg_pair with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rwa [e1, e2]
        · rw [e1, e2]; exact ops2_swap hz
      have hav0' : av0 ⊆ insert g.2.2 av := fun x hx => Finset.mem_insert_of_mem (hav0 hx)
      have hti' := tight_tail hti
      have hn' := hn.2
      have nord := next_head_ord hti hn
      have mk_branch : ∀ sk : List W, revAppW sk p3 = p1 ++ p2 ++ p3 →
          ((∀ i < 13, ∀ j < 12, ∃ u ∈ mkW g.2.2 :: revAppW sk p3, sepAt u i j = true) ∧ node k e (mkW g.2.2 :: revAppW sk p3) = true) ∨
          (e = 1 ∧
            (((∀ i < 13, ∀ j < 12, ∃ u ∈ mkW g.2.2 :: a :: revAppW sk p3, sepAt u i j = true) ∧ node k 0 (mkW g.2.2 :: a :: revAppW sk p3) = true) ∨
             ((∀ i < 13, ∀ j < 12, ∃ u ∈ mkW g.2.2 :: b :: revAppW sk p3, sepAt u i j = true) ∧ node k 0 (mkW g.2.2 :: b :: revAppW sk p3) = true))) := by
        intro sk hsk; rw [hsk]
        rcases hstep with ⟨c1, c2, c3⟩ | ⟨rfl, ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩⟩
        · refine Or.inl ⟨c1, ih L' (insert g.2.2 av) (mkW g.2.2 :: (p1 ++ p2 ++ p3)) e hav0' hti' hn' hl' he_le c2 ?_ c3 ?_ ?_⟩
          · intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exacts [rfl, hr_wf x hx]
          · simp only [List.length_cons] at hws_len he ⊢; omega
          · intro h' _ g2 eqs hg2 n1 n2; injection eqs with eh _; subst eh; exact nord g2 hg2 n1 n2
        · refine Or.inr ⟨rfl, Or.inl ⟨c1, ih L' (insert g.2.2 av) (mkW g.2.2 :: a :: (p1 ++ p2 ++ p3)) 0 hav0' hti' hn' hl' (by omega) c2 ?_ c3 ?_ ?_⟩⟩
          · intro x hx; rcases List.mem_cons.mp hx with rfl | hx; · rfl
            rcases List.mem_cons.mp hx with rfl | hx; exacts [ha_wf, hr_wf x hx]
          · simp only [List.length_cons] at hws_len he ⊢; omega
          · intro h' _ g2 eqs hg2 n1 n2; injection eqs with eh _; subst eh; exact nord g2 hg2 n1 n2
        · refine Or.inr ⟨rfl, Or.inr ⟨c1, ih L' (insert g.2.2 av) (mkW g.2.2 :: b :: (p1 ++ p2 ++ p3)) 0 hav0' hti' hn' hl' (by omega) c2 ?_ c3 ?_ ?_⟩⟩
          · intro x hx; rcases List.mem_cons.mp hx with rfl | hx; · rfl
            rcases List.mem_cons.mp hx with rfl | hx; exacts [hb_wf, hr_wf x hx]
          · simp only [List.length_cons] at hws_len he ⊢; omega
          · intro h' _ g2 eqs hg2 n1 n2; injection eqs with eh _; subst eh; exact nord g2 hg2 n1 n2
      cases p1 with
      | nil =>
        simp only [List.nil_append] at hws
        subst hws
        unfold goPairs
        change Bool.rec _ true (inner (node k) e (a :: p2 ++ b :: p3) 0 a (p2 ++ b :: p3) 0 0 0 []) = true
        rw [brec_or, Bool.or_eq_true]; refine Or.inl ?_
        refine inner_hit p2 p3 0 0 0 [] ha_wf hb_wf (by decide)
          (fun x hx => hwf x (List.mem_cons_of_mem _ hx))
          (fun i _ j _ => by simp [laneAt_zero]) ?_
        intro ba bb bc hb_lt hb_iff
        have hsk : revAppW (p2.reverse ++ []) p3 = [] ++ p2 ++ p3 := by simp [revAppW_eq]
        simp only [ops2, List.mem_cons, List.not_mem_nil, or_false] at hop
        rcases hop with hland | hlor
        · refine Or.inl (tryZ_hit (Nat.zero_le _) (hland ▸ hna0) (hland ▸ hz_not)
            (mkW_land a b ha_wf hb_wf) ha_wf hb_wf hb_lt hb_iff ?_)
          rw [← hland]; exact mk_branch _ hsk
        · refine Or.inr (tryZ_hit (Nat.zero_le _) (hlor ▸ hna0) (hlor ▸ hz_not)
            (mkW_lor a b ha_wf hb_wf) ha_wf hb_wf hb_lt hb_iff ?_)
          rw [← hlor]; exact mk_branch _ hsk
      | cons h q =>
        simp only [List.cons_append] at hws
        have hws_eq := hws
        have hh_wf : h = mkW h.w := hwf h (by rw [hws_eq]; simp)
        obtain ⟨hha, hhb, hhc⟩ := mkW_lt48 h.w
        rw [← hh_wf] at hha hhb hhc
        have hthr : h.w ≤ g.2.2 := by
          have hr_h : h.w ∈ ((h :: q) ++ p2 ++ p3).map W.w := by simp
          have na : a.w ≠ h.w := fun e => ha_not_r (e.symm ▸ hr_h)
          have nb : b.w ≠ h.w := fun e => hb_not_r (e.symm ▸ hr_h)
          rcases hg_pair with ⟨ea, eb⟩ | ⟨ea, eb⟩
          · exact hord h _ g hws_eq rfl (ea ▸ na) (eb ▸ nb)
          · exact hord h _ g hws_eq rfl (eb ▸ nb) (ea ▸ na)
        rw [hws_eq]; unfold goPairs
        change Bool.rec (outer (node k) e (h :: (q ++ a :: p2 ++ b :: p3)) h.w (q ++ a :: p2 ++ b :: p3) h.sa h.sb h.sc [h]) true _ = true
        rw [brec_or, Bool.or_eq_true]; refine Or.inr ?_
        rw [← hws_eq]
        have htl_eq : q ++ a :: p2 ++ b :: p3 = q ++ a :: (p2 ++ b :: p3) := by simp [List.append_assoc]
        rw [htl_eq]
        refine outer_hit q (p2 ++ b :: p3) h.sa h.sb h.sc [h] ⟨hha, hhb, hhc⟩
          (fun x hx => hwf x (by rw [hws_eq]; simp [hx]))
          (fun i _ j _ => by simp [sepAt]) ?_
        intro naa nab nac hna_lt hna_iff
        refine inner_hit p2 p3 naa nab nac (q.reverse ++ [h]) ha_wf hb_wf hna_lt
          (fun x hx => hwf x (by rw [hws_eq]; simp at hx ⊢; tauto)) hna_iff ?_
        intro ba bb bc hb_lt hb_iff
        have hsk : revAppW (p2.reverse ++ (q.reverse ++ [h])) p3 = (h :: q) ++ p2 ++ p3 := by
          simp [revAppW_eq, List.append_assoc]
        simp only [ops2, List.mem_cons, List.not_mem_nil, or_false] at hop
        rcases hop with hland | hlor
        · refine Or.inl (tryZ_hit (hland ▸ hthr) (hland ▸ hna0) (hland ▸ hz_not)
            (mkW_land a b ha_wf hb_wf) ha_wf hb_wf hb_lt hb_iff ?_)
          rw [← hland]; exact mk_branch _ hsk
        · refine Or.inr (tryZ_hit (hlor ▸ hthr) (hlor ▸ hna0) (hlor ▸ hz_not)
            (mkW_lor a b ha_wf hb_wf) ha_wf hb_wf hb_lt hb_iff ?_)
          rw [← hlor]; exact mk_branch _ hsk

theorem tryRoot_hit {e : Nat} {a b : W} {rRem cPre cRest : List W}
    {ba bb bc zw znn zpa zpb zpc : Nat}
    (hna0 : isA0 zw = false)
    (hz_wf : (⟨zw, znn, zpa, zpb, zpc, Nat.mul zpa znn, Nat.mul zpb znn, Nat.mul zpc znn⟩ : W) = mkW zw)
    (ha_wf : a = mkW a.w) (hb_wf : b = mkW b.w)
    (hb_lt : ba < 2 ^ 48 ∧ bb < 2 ^ 48 ∧ bc < 2 ^ 60)
    (hb_iff : ∀ i < 13, ∀ j < 12, laneAt ba bb bc i j = true ↔ ∃ u ∈ revAppW rRem (revAppW cPre cRest), sepAt u i j = true)
    (hbranch :
      ((∀ i < 13, ∀ j < 12, ∃ u ∈ mkW zw :: revAppW rRem (revAppW cPre cRest), sepAt u i j = true) ∧
        node 7 e (mkW zw :: revAppW rRem (revAppW cPre cRest)) = true) ∨
      (e = 1 ∧
        (((∀ i < 13, ∀ j < 12, ∃ u ∈ mkW zw :: a :: revAppW rRem (revAppW cPre cRest), sepAt u i j = true) ∧
           node 7 0 (mkW zw :: a :: revAppW rRem (revAppW cPre cRest)) = true) ∨
         ((∀ i < 13, ∀ j < 12, ∃ u ∈ mkW zw :: b :: revAppW rRem (revAppW cPre cRest), sepAt u i j = true) ∧
           node 7 0 (mkW zw :: b :: revAppW rRem (revAppW cPre cRest)) = true)))) :
    tryRoot e a b rRem cPre cRest ba bb bc zw znn zpa zpb zpc = true := by
  unfold tryRoot
  rw [st_eq, hna0]
  dsimp only
  rw [st_eq, st_eq, st_eq, st_eq, st_eq, st_eq, st_eq, st_eq, st_eq, st_eq]
  have hsa : Nat.mul zpa znn = (mkW zw).sa := congrArg W.sa hz_wf
  have hsb : Nat.mul zpb znn = (mkW zw).sb := congrArg W.sb hz_wf
  have hsc : Nat.mul zpc znn = (mkW zw).sc := congrArg W.sc hz_wf
  rw [hz_wf, hsa, hsb, hsc, stLW_eq, stLW_eq]
  rcases hbranch with ⟨hcov, hih⟩ | ⟨rfl, ⟨hcov, hih⟩ | ⟨hcov, hih⟩⟩
  · have hf := full3_of_cov_cons (z := mkW zw) rfl hb_lt hb_iff hcov
    rw [hf, hih]
  · rw [brec_or, Bool.or_eq_true]; refine Or.inr ?_
    change Bool.rec _ true _ = true
    rw [brec_or, Bool.or_eq_true]; refine Or.inl ?_
    rw [stLW_eq, stLW_eq, full3_of_cov_cons2 (z := mkW zw) rfl ha_wf hb_lt hb_iff hcov, hih]
  · rw [brec_or, Bool.or_eq_true]; refine Or.inr ?_
    change Bool.rec _ true _ = true
    rw [brec_or, Bool.or_eq_true]; refine Or.inr ?_
    rw [stLW_eq, stLW_eq, full3_of_cov_cons2 (z := mkW zw) rfl hb_wf hb_lt hb_iff hcov, hih]

theorem loopC_hit {e : Nat} {a b : W} {rRem : List W} {rba rbb rbc : Nat} :
    ∀ (c1 c2 : List W) (ca cb cc : Nat) (cPre : List W),
      a = mkW a.w → b = mkW b.w →
      rba < 2 ^ 48 ∧ rbb < 2 ^ 48 ∧ rbc < 2 ^ 60 →
      ca < 2 ^ 48 ∧ cb < 2 ^ 48 ∧ cc < 2 ^ 60 →
      (∀ x ∈ c1 ++ b :: c2, x = mkW x.w) →
      (∀ i < 13, ∀ j < 12, laneAt rba rbb rbc i j = true ↔ ∃ u ∈ rRem, sepAt u i j = true) →
      (∀ i < 13, ∀ j < 12, laneAt ca cb cc i j = true ↔ ∃ u ∈ cPre, sepAt u i j = true) →
      (∀ ba bb bc : Nat,
        ba < 2 ^ 48 ∧ bb < 2 ^ 48 ∧ bc < 2 ^ 60 →
        (∀ i < 13, ∀ j < 12, laneAt ba bb bc i j = true ↔ ∃ u ∈ revAppW rRem (revAppW (c1.reverse ++ cPre) c2), sepAt u i j = true) →
        (tryRoot e a b rRem (c1.reverse ++ cPre) c2 ba bb bc
           (Nat.land a.w b.w) (Nat.lor a.nn b.nn) (Nat.land a.pa b.pa) (Nat.land a.pb b.pb) (Nat.land a.pc b.pc) = true ∨
         tryRoot e a b rRem (c1.reverse ++ cPre) c2 ba bb bc
           (Nat.lor a.w b.w) (Nat.land a.nn b.nn) (Nat.lor a.pa b.pa) (Nat.lor a.pb b.pb) (Nat.lor a.pc b.pc) = true)) →
      loopC e a rRem rba rbb rbc (c1 ++ b :: c2) ca cb cc cPre = true := by
  intro c1; induction c1 with
  | nil =>
    intro c2 ca cb cc cPre ha_wf hb_wf hr_lt hc_lt hc_wf hr_iff hc_iff hboth
    simp only [List.nil_append, List.reverse_nil] at hc_wf hboth ⊢
    dsimp only [loopC]
    rw [st_eq]; rw [st_eq]; rw [st_eq]
    rw [brec_or, brec_or, Bool.or_eq_true, Bool.or_eq_true]
    obtain ⟨pa, pb, pc⟩ := cut_lt c2 (fun x hx => hc_wf x (List.mem_cons_of_mem _ hx))
    have hb_lt : Nat.lor rba (Nat.lor ca (cutA c2)) < 2 ^ 48 ∧
        Nat.lor rbb (Nat.lor cb (cutB c2)) < 2 ^ 48 ∧
        Nat.lor rbc (Nat.lor cc (cutC c2)) < 2 ^ 60 :=
      ⟨Nat.or_lt_two_pow hr_lt.1 (Nat.or_lt_two_pow hc_lt.1 pa),
       Nat.or_lt_two_pow hr_lt.2.1 (Nat.or_lt_two_pow hc_lt.2.1 pb),
       Nat.or_lt_two_pow hr_lt.2.2 (Nat.or_lt_two_pow hc_lt.2.2 pc)⟩
    have hb_iff : ∀ i < 13, ∀ j < 12,
        laneAt (Nat.lor rba (Nat.lor ca (cutA c2))) (Nat.lor rbb (Nat.lor cb (cutB c2))) (Nat.lor rbc (Nat.lor cc (cutC c2))) i j = true ↔
        ∃ u ∈ revAppW rRem (revAppW cPre c2), sepAt u i j = true := by
      intro i hi j hj
      rw [laneAt_or, laneAt_or, Bool.or_eq_true, Bool.or_eq_true, hr_iff i hi j hj, hc_iff i hi j hj, cutAt_iff, revAppW_eq, revAppW_eq]
      constructor
      · rintro (⟨u, h1, h2⟩ | ⟨u, h1, h2⟩ | ⟨u, h1, h2⟩)
        · exact ⟨u, List.mem_append_left _ (List.mem_reverse.mpr h1), h2⟩
        · exact ⟨u, List.mem_append_right _ (List.mem_append_left _ (List.mem_reverse.mpr h1)), h2⟩
        · exact ⟨u, List.mem_append_right _ (List.mem_append_right _ h1), h2⟩
      · rintro ⟨u, hu, h2⟩
        rcases List.mem_append.mp hu with h1 | hc12
        · exact Or.inl ⟨u, List.mem_reverse.mp h1, h2⟩
        · rcases List.mem_append.mp hc12 with h1 | h1
          · exact Or.inr (Or.inl ⟨u, List.mem_reverse.mp h1, h2⟩)
          · exact Or.inr (Or.inr ⟨u, h1, h2⟩)
    rcases hboth _ _ _ hb_lt hb_iff with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  | cons x c1 ihC =>
    intro c2 ca cb cc cPre ha_wf hb_wf hr_lt hc_lt hc_wf hr_iff hc_iff hboth
    simp only [List.cons_append] at hc_wf ⊢
    dsimp only [loopC]
    rw [st_eq]; rw [st_eq]; rw [st_eq]
    rw [brec_or, brec_or, Bool.or_eq_true, Bool.or_eq_true]
    refine Or.inr (Or.inr ?_)
    rw [st_eq]; rw [st_eq]; rw [st_eq]
    have hx_wf := hc_wf x List.mem_cons_self
    obtain ⟨xa, xb, xc⟩ := mkW_lt48 x.w
    rw [← hx_wf] at xa xb xc
    refine ihC c2 (Nat.lor ca x.sa) (Nat.lor cb x.sb) (Nat.lor cc x.sc) (x :: cPre) ha_wf hb_wf hr_lt
      ⟨Nat.or_lt_two_pow hc_lt.1 xa, Nat.or_lt_two_pow hc_lt.2.1 xb, Nat.or_lt_two_pow hc_lt.2.2 xc⟩
      (fun y hy => hc_wf y (List.mem_cons_of_mem _ hy)) hr_iff
      (fun i hi j hj => by rw [laneAt_or, Bool.or_eq_true, hc_iff i hi j hj]; simp [sepAt, or_comm]) ?_
    intro ba bb bc hb_lt hb_iff
    have hcp : c1.reverse ++ (x :: cPre) = (x :: c1).reverse ++ cPre := by simp [List.reverse_cons, List.append_assoc]
    rw [hcp] at hb_iff ⊢
    exact hboth ba bb bc hb_lt hb_iff

theorem loopR_hit {e : Nat} {cItems : List W} {a : W} :
    ∀ (r1 r2 : List W) (ra rb rc : Nat) (rPre : List W),
      ra < 2 ^ 48 ∧ rb < 2 ^ 48 ∧ rc < 2 ^ 60 →
      (∀ x ∈ r1 ++ a :: r2, x = mkW x.w) →
      (∀ i < 13, ∀ j < 12, laneAt ra rb rc i j = true ↔ ∃ u ∈ rPre, sepAt u i j = true) →
      (∀ rba rbb rbc : Nat,
        rba < 2 ^ 48 ∧ rbb < 2 ^ 48 ∧ rbc < 2 ^ 60 →
        (∀ i < 13, ∀ j < 12, laneAt rba rbb rbc i j = true ↔ ∃ u ∈ revAppW (r1.reverse ++ rPre) r2, sepAt u i j = true) →
        loopC e a (revAppW (r1.reverse ++ rPre) r2) rba rbb rbc cItems 0 0 0 [] = true) →
      loopR e cItems (r1 ++ a :: r2) ra rb rc rPre = true := by
  intro r1; induction r1 with
  | nil =>
    intro r2 ra rb rc rPre hr_lt hr_wf hr_iff hloopC
    simp only [List.nil_append, List.reverse_nil] at hr_wf hloopC ⊢
    dsimp only [loopR]
    rw [st_eq]; rw [st_eq]; rw [st_eq]; rw [stLW_eq, brec_or, Bool.or_eq_true]
    obtain ⟨pa, pb, pc⟩ := cut_lt r2 (fun x hx => hr_wf x (List.mem_cons_of_mem _ hx))
    have hb_lt : Nat.lor ra (cutA r2) < 2 ^ 48 ∧ Nat.lor rb (cutB r2) < 2 ^ 48 ∧ Nat.lor rc (cutC r2) < 2 ^ 60 :=
      ⟨Nat.or_lt_two_pow hr_lt.1 pa, Nat.or_lt_two_pow hr_lt.2.1 pb, Nat.or_lt_two_pow hr_lt.2.2 pc⟩
    have hb_iff : ∀ i < 13, ∀ j < 12, laneAt (Nat.lor ra (cutA r2)) (Nat.lor rb (cutB r2)) (Nat.lor rc (cutC r2)) i j = true ↔
        ∃ u ∈ revAppW rPre r2, sepAt u i j = true := by
      intro i hi j hj
      rw [laneAt_or, Bool.or_eq_true, hr_iff i hi j hj, cutAt_iff, revAppW_eq]
      constructor
      · rintro (⟨u, h1, h2⟩ | ⟨u, h1, h2⟩)
        · exact ⟨u, List.mem_append_left _ (List.mem_reverse.mpr h1), h2⟩
        · exact ⟨u, List.mem_append_right _ h1, h2⟩
      · rintro ⟨u, hu, h2⟩
        rcases List.mem_append.mp hu with h1 | h1
        · exact Or.inl ⟨u, List.mem_reverse.mp h1, h2⟩
        · exact Or.inr ⟨u, h1, h2⟩
    exact Or.inl (hloopC _ _ _ hb_lt hb_iff)
  | cons x r1 ihR =>
    intro r2 ra rb rc rPre hr_lt hr_wf hr_iff hloopC
    simp only [List.cons_append] at hr_wf ⊢
    dsimp only [loopR]
    rw [st_eq]; rw [st_eq]; rw [st_eq]; rw [stLW_eq, brec_or, Bool.or_eq_true]
    refine Or.inr ?_
    rw [st_eq]; rw [st_eq]; rw [st_eq]
    have hx_wf := hr_wf x List.mem_cons_self
    obtain ⟨xa, xb, xc⟩ := mkW_lt48 x.w
    rw [← hx_wf] at xa xb xc
    refine ihR r2 (Nat.lor ra x.sa) (Nat.lor rb x.sb) (Nat.lor rc x.sc) (x :: rPre)
      ⟨Nat.or_lt_two_pow hr_lt.1 xa, Nat.or_lt_two_pow hr_lt.2.1 xb, Nat.or_lt_two_pow hr_lt.2.2 xc⟩
      (fun y hy => hr_wf y (List.mem_cons_of_mem _ hy))
      (fun i hi j hj => by rw [laneAt_or, Bool.or_eq_true, hr_iff i hi j hj]; simp [sepAt, or_comm]) ?_
    intro rba rbb rbc hb_lt hb_iff
    have hrp : r1.reverse ++ (x :: rPre) = (x :: r1).reverse ++ rPre := by simp [List.reverse_cons, List.append_assoc]
    rw [hrp] at hb_iff ⊢
    exact hloopC rba rbb rbc hb_lt hb_iff

theorem decomp_rc_props {r1 r2 c1 c2 : List W} {a b : W}
    (hnd : (((r1 ++ a :: r2).reverse ++ (c1 ++ b :: c2)).map W.w).Nodup)
    (hwf : ∀ x ∈ (r1 ++ a :: r2).reverse ++ (c1 ++ b :: c2), x = mkW x.w) :
    let allW := (r1 ++ a :: r2).reverse ++ (c1 ++ b :: c2)
    let rem := (r1 ++ r2).reverse ++ (c1 ++ c2)
    (∀ v, v ∈ allW.map W.w ↔ v = a.w ∨ v = b.w ∨ v ∈ rem.map W.w) ∧
    (rem.map W.w).Nodup ∧ a = mkW a.w ∧ b = mkW b.w ∧ (∀ x ∈ rem, x = mkW x.w) ∧
    a.w ∉ rem.map W.w ∧ b.w ∉ rem.map W.w ∧ allW.length = rem.length + 2 := by
  have p_in : ((r1 ++ a :: r2).reverse ++ (c1 ++ b :: c2)).Perm (r1 ++ a :: (r2 ++ c1) ++ b :: c2) := by
    have h1 := (List.reverse_perm (r1 ++ a :: r2)).append (List.Perm.refl (c1 ++ b :: c2))
    simpa [List.append_assoc] using h1
  have p_mid : (r1 ++ a :: (r2 ++ c1) ++ b :: c2).Perm (a :: b :: ((r1 ++ r2) ++ (c1 ++ c2))) := by
    simpa [List.append_assoc] using @perm_two r1 (r2 ++ c1) c2 a b
  have p_out : (a :: b :: ((r1 ++ r2) ++ (c1 ++ c2))).Perm (a :: b :: ((r1 ++ r2).reverse ++ (c1 ++ c2))) :=
    List.Perm.cons a (List.Perm.cons b ((List.reverse_perm (r1 ++ r2)).symm.append (List.Perm.refl (c1 ++ c2))))
  have hpm := (p_in.trans (p_mid.trans p_out)).map W.w
  have hnd' := hpm.nodup_iff.mp hnd
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd'
  refine ⟨fun v => by rw [hpm.mem_iff]; simp only [List.map_cons, List.mem_cons],
    hnd'.2.2,
    hwf a (List.mem_append_left _ (List.mem_reverse.mpr (by simp))),
    hwf b (List.mem_append_right _ (by simp)),
    fun x hx => hwf x (by
      rcases List.mem_append.mp hx with hr | hc
      · rcases List.mem_append.mp (List.mem_reverse.mp hr) with h1 | h2
        · exact List.mem_append_left _ (List.mem_reverse.mpr (List.mem_append_left _ h1))
        · exact List.mem_append_left _ (List.mem_reverse.mpr (List.mem_append_right _ (List.mem_cons_of_mem _ h2)))
      · rcases List.mem_append.mp hc with h1 | h2
        · exact List.mem_append_right _ (List.mem_append_left _ h1)
        · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ h2))),
    hnd'.1.2,
    hnd'.2.1,
    by simp; omega⟩

theorem rootRC_complete {e ra rb rc : Nat} {rItems : List W} {ca cb cc : Nat} {cItems : List W}
    {g0 : Nat × Nat × Nat} {L' : List (Nat × Nat × Nat)}
    (hti : tight TGOAL av0 (g0 :: L')) (hn : normal av0 (g0 :: L'))
    (hl' : L'.length ≤ 7) (he_le : e ≤ 1)
    (hr_lt : ra < 2 ^ 48 ∧ rb < 2 ^ 48 ∧ rc < 2 ^ 60)
    (hc_lt : ca < 2 ^ 48 ∧ cb < 2 ^ 48 ∧ cc < 2 ^ 60)
    (hr_iff : ∀ i < 13, ∀ j < 12, laneAt ra rb rc i j = true ↔ ∃ u ∈ rItems, sepAt u i j = true)
    (hc_iff : ∀ i < 13, ∀ j < 12, laneAt ca cb cc i j = true ↔ ∃ u ∈ cItems, sepAt u i j = true)
    (hr_in : ∀ v ∈ rItems.map W.w, v ∈ R0W)
    (hc_in : ∀ v ∈ cItems.map W.w, v ∈ C0W)
    (hnd : ((revAppW rItems cItems).map W.w).Nodup)
    (hwf : ∀ x ∈ revAppW rItems cItems, x = mkW x.w)
    (hm : ∀ v, v ∈ (revAppW rItems cItems).map W.w ↔ v ∈ av0 ∧ used TGOAL (g0 :: L') v)
    (he : e + (revAppW rItems cItems).length = 9) :
    rootRC e ra rb rc rItems ca cb cc cItems = true := by
  have hf3 : full3 (Nat.lor ra ca) (Nat.lor rb cb) (Nat.lor rc cc) = true := by
    refine full3_of_lanes (Nat.or_lt_two_pow hr_lt.1 hc_lt.1) (Nat.or_lt_two_pow hr_lt.2.1 hc_lt.2.1)
      (Nat.or_lt_two_pow hr_lt.2.2 hc_lt.2.2) fun i hi j hj => ?_
    rw [laneAt_or, Bool.or_eq_true, hr_iff i hi j hj, hc_iff i hi j hj]
    obtain ⟨w, hw, hu, hb'⟩ := run_sep TGOAL (fun w => sepAt (mkW w) i j = true) (goal_sep i j hi hj)
      (fun a b z hz h => ops2_sep i j a b z hi hj hz h) (g0 :: L') av0 hti.1
    obtain ⟨u, hu_mem, hu_eq⟩ := List.mem_map.mp ((hm w).mpr ⟨hw, hu⟩)
    rw [← hu_eq, ← hwf u hu_mem] at hb'
    rw [revAppW_eq, List.mem_append, List.mem_reverse] at hu_mem
    rcases hu_mem with hr | hc
    · exact Or.inl ⟨u, hr, hb'⟩
    · exact Or.inr ⟨u, hc, hb'⟩
  unfold rootRC
  rw [hf3]
  suffices hloop : loopR e cItems rItems 0 0 0 [] = true by
    cases e with
    | zero =>
      change stLW (revAppW rItems cItems) (fun allW => Bool.rec (loopR 0 cItems rItems 0 0 0 []) false (rectMask FA FB FC allW)) = true
      rw [stLW_eq]
      cases hrm : rectMask FA FB FC (revAppW rItems cItems)
      · exact hloop
      · exfalso
        have fc := frontier_card TGOAL (g0 :: L') av0 ((revAppW rItems cItems).map W.w) hti hnd (fun v hv => (hm v).mp hv)
        rw [List.length_map] at fc
        have hlen : (revAppW rItems cItems).length = (g0 :: L').length + 1 := by simp only [List.length_cons] at hl' fc he ⊢; omega
        obtain ⟨a, ha, b, hb, hab, i0, hi0, j0, hj0, j1, hj1, j2, hj2, i1, hi1, i2, hi2, _, _, _, _, u1, u2, u3, u4⟩ :=
          rectMask_sound hnd hrm
        exact rect0_run hi0 hj0 hj1 hj2 hi1 hi2 (g0 :: L') av0 (revAppW rItems cItems) a b hti hnd hwf hm hlen ha hb hab u1 u2 u3 u4
    | succ e1 => exact hloop
  have hna0 : isA0 g0.2.2 = false := by
    cases hb0 : isA0 g0.2.2
    · rfl
    · exact absurd (isA0_mem_av0 hb0) (tight_fresh hti)
  have hg1_all : g0.1 ∈ (revAppW rItems cItems).map W.w := (hm _).mpr ⟨hti.1.1, Or.inl rfl⟩
  have hg2_all : g0.2.1 ∈ (revAppW rItems cItems).map W.w := (hm _).mpr ⟨hti.1.2.1, Or.inr (Or.inl rfl)⟩
  rw [revAppW_eq, List.map_append, List.mem_append, List.map_reverse, List.mem_reverse] at hg1_all hg2_all
  have hcross : (g0.1 ∈ rItems.map W.w ∧ g0.2.1 ∈ cItems.map W.w) ∨ (g0.2.1 ∈ rItems.map W.w ∧ g0.1 ∈ cItems.map W.w) := by
    rcases hg1_all with r1 | c1 <;> rcases hg2_all with r2 | c2
    · exfalso
      have hc := r0_closed g0.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hr_in _ r1)))
                           g0.2.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hr_in _ r2)))
      have hz := hti.1.2.2.2.1; simp only [ops2, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with hz | hz <;> rw [hz] at hna0
      · rw [hc.1] at hna0; simp at hna0
      · rw [hc.2] at hna0; simp at hna0
    · exact Or.inl ⟨r1, c2⟩
    · exact Or.inr ⟨r2, c1⟩
    · exfalso
      have hc := c0_closed g0.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hc_in _ c1)))
                           g0.2.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hc_in _ c2)))
      have hz := hti.1.2.2.2.1; simp only [ops2, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with hz | hz <;> rw [hz] at hna0
      · rw [hc.1] at hna0; simp at hna0
      · rw [hc.2] at hna0; simp at hna0
  obtain ⟨a, ha_in, b, hb_in, hg_pair⟩ : ∃ a ∈ rItems, ∃ b ∈ cItems,
      (a.w = g0.1 ∧ b.w = g0.2.1) ∨ (a.w = g0.2.1 ∧ b.w = g0.1) := by
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨a, ha, ea⟩ := List.mem_map.mp h1
      obtain ⟨b, hb, eb⟩ := List.mem_map.mp h2
      exact ⟨a, ha, b, hb, Or.inl ⟨ea, eb⟩⟩
    · obtain ⟨a, ha, ea⟩ := List.mem_map.mp h1
      obtain ⟨b, hb, eb⟩ := List.mem_map.mp h2
      exact ⟨a, ha, b, hb, Or.inr ⟨ea, eb⟩⟩
  obtain ⟨r1, r2, hr_eq⟩ := List.append_of_mem ha_in
  obtain ⟨c1, c2, hc_eq⟩ := List.append_of_mem hb_in
  subst hr_eq hc_eq
  rw [revAppW_eq] at hnd hwf hm he
  obtain ⟨hpart, hrem_nd, ha_wf, hb_wf, hrem_wf, ha_not_rem, hb_not_rem, hall_len⟩ := decomp_rc_props hnd hwf
  obtain ⟨_, hstep⟩ := step_pair av0 g0 L' ((r1 ++ a :: r2).reverse ++ (c1 ++ b :: c2))
    a b ((r1 ++ r2).reverse ++ (c1 ++ c2)) e 7 hti hl' he_le hnd hwf hm he
    hpart hrem_nd ha_wf hb_wf hrem_wf ha_not_rem hb_not_rem hg_pair
  have hop : g0.2.2 ∈ ops2 a.w b.w := by
    have hz := hti.1.2.2.2.1
    rcases hg_pair with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rwa [e1, e2]
    · rw [e1, e2]; exact ops2_swap hz
  have hav0' : av0 ⊆ insert g0.2.2 av0 := fun x hx => Finset.mem_insert_of_mem hx
  have hti' := tight_tail hti
  have hn' := hn.2
  have nord := next_head_ord hti hn
  have hrem_eq : revAppW (revAppW (r1.reverse ++ []) r2) (revAppW (c1.reverse ++ []) c2) =
      (r1 ++ r2).reverse ++ (c1 ++ c2) := by
    simp [revAppW_eq]
  have mk_branch :
      ((∀ i < 13, ∀ j < 12, ∃ u ∈ mkW g0.2.2 :: revAppW (revAppW (r1.reverse ++ []) r2) (revAppW (c1.reverse ++ []) c2), sepAt u i j = true) ∧
        node 7 e (mkW g0.2.2 :: revAppW (revAppW (r1.reverse ++ []) r2) (revAppW (c1.reverse ++ []) c2)) = true) ∨
      (e = 1 ∧
        (((∀ i < 13, ∀ j < 12, ∃ u ∈ mkW g0.2.2 :: a :: revAppW (revAppW (r1.reverse ++ []) r2) (revAppW (c1.reverse ++ []) c2), sepAt u i j = true) ∧
           node 7 0 (mkW g0.2.2 :: a :: revAppW (revAppW (r1.reverse ++ []) r2) (revAppW (c1.reverse ++ []) c2)) = true) ∨
         ((∀ i < 13, ∀ j < 12, ∃ u ∈ mkW g0.2.2 :: b :: revAppW (revAppW (r1.reverse ++ []) r2) (revAppW (c1.reverse ++ []) c2), sepAt u i j = true) ∧
           node 7 0 (mkW g0.2.2 :: b :: revAppW (revAppW (r1.reverse ++ []) r2) (revAppW (c1.reverse ++ []) c2)) = true))) := by
    rw [hrem_eq]
    rcases hstep with ⟨d1, d2, d3⟩ | ⟨rfl, ⟨d1, d2, d3⟩ | ⟨d1, d2, d3⟩⟩
    · refine Or.inl ⟨d1, node_complete 7 L' (insert g0.2.2 av0) _ e hav0' hti' hn' hl' he_le d2 ?_ d3 ?_ ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exacts [rfl, hrem_wf x hx]
      · simp only [List.length_cons] at hall_len he ⊢; omega
      · intro h' _ g2 eqs hg2 n1 n2; injection eqs with eh _; subst eh; exact nord g2 hg2 n1 n2
    · refine Or.inr ⟨rfl, Or.inl ⟨d1, node_complete 7 L' (insert g0.2.2 av0) _ 0 hav0' hti' hn' hl' (by omega) d2 ?_ d3 ?_ ?_⟩⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx; · rfl
        rcases List.mem_cons.mp hx with rfl | hx; exacts [ha_wf, hrem_wf x hx]
      · simp only [List.length_cons] at hall_len he ⊢; omega
      · intro h' _ g2 eqs hg2 n1 n2; injection eqs with eh _; subst eh; exact nord g2 hg2 n1 n2
    · refine Or.inr ⟨rfl, Or.inr ⟨d1, node_complete 7 L' (insert g0.2.2 av0) _ 0 hav0' hti' hn' hl' (by omega) d2 ?_ d3 ?_ ?_⟩⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx; · rfl
        rcases List.mem_cons.mp hx with rfl | hx; exacts [hb_wf, hrem_wf x hx]
      · simp only [List.length_cons] at hall_len he ⊢; omega
      · intro h' _ g2 eqs hg2 n1 n2; injection eqs with eh _; subst eh; exact nord g2 hg2 n1 n2
  refine loopR_hit r1 r2 0 0 0 [] (by decide)
    (fun x hx => hwf x (List.mem_append_left _ (List.mem_reverse.mpr hx)))
    (fun i _ j _ => by simp [laneAt_zero]) ?_
  intro rba rbb rbc hrba_lt hrba_iff
  refine loopC_hit c1 c2 0 0 0 [] ha_wf hb_wf hrba_lt (by decide)
    (fun x hx => hwf x (List.mem_append_right _ hx)) hrba_iff
    (fun i _ j _ => by simp [laneAt_zero]) ?_
  intro ba bb bc hb_lt hb_iff
  simp only [ops2, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with hland | hlor
  · refine Or.inl (tryRoot_hit (hland ▸ hna0) (mkW_land a b ha_wf hb_wf) ha_wf hb_wf hb_lt hb_iff ?_)
    rw [← hland]; exact mk_branch
  · refine Or.inr (tryRoot_hit (hlor ▸ hna0) (mkW_lor a b ha_wf hb_wf) ha_wf hb_wf hb_lt hb_iff ?_)
    rw [← hlor]; exact mk_branch

theorem stepUp_hit {ra rb rc : Nat} (hr_lt : ra < 2 ^ 48 ∧ rb < 2 ^ 48 ∧ rc < 2 ^ 60) (P : W → Bool) :
    ∀ (xs : List WE) (rem ca cb cc : Nat),
      wfWE xs = true →
      ((xs.map WE.u).filter P).length ≤ rem →
      (∀ i < 13, ∀ j < 12, laneAt ra rb rc i j = true →
        laneAt ca cb cc i j = true ∨ ∃ u ∈ (xs.map WE.u).filter P, sepAt u i j = true) →
      stepUp ra rb rc xs rem ca cb cc = true := by
  intro xs; induction xs with
  | nil =>
    intro rem ca cb cc _ _ hcov
    refine cov3_of_lanes hr_lt.1 hr_lt.2.1 hr_lt.2.2 fun i hi j hj hr => ?_
    rcases hcov i hi j hj hr with hc | ⟨_, hu, _⟩
    · exact hc
    · simp at hu
  | cons x tl ih =>
    intro rem ca cb cc hwf hlen hcov
    change Bool.rec _ true (cov3 ca cb cc ra rb rc) = true
    rw [brec_or, Bool.or_eq_true]
    by_cases hsel : (x.u :: tl.map WE.u).filter P = []
    · refine Or.inl (cov3_of_lanes hr_lt.1 hr_lt.2.1 hr_lt.2.2 fun i hi j hj hr => ?_)
      rcases hcov i hi j hj hr with hc | ⟨_, hu, _⟩
      · exact hc
      · simp only [List.map_cons] at hu; rw [hsel] at hu; simp at hu
    · refine Or.inr ?_
      have hpos : 0 < ((x :: tl).map WE.u |>.filter P).length := List.length_pos_iff_ne_nil.mpr (by simpa using hsel)
      cases rem with
      | zero => omega
      | succ rem1 =>
        unfold wfWE at hwf
        simp only [Bool.and_eq_true, beq_iff_eq] at hwf
        have hsf : cov3 (Nat.lor ca x.sfa) (Nat.lor cb x.sfb) (Nat.lor cc x.sfc) ra rb rc = true := by
          refine cov3_of_lanes hr_lt.1 hr_lt.2.1 hr_lt.2.2 fun i hi j hj hr => ?_
          rw [laneAt_or, Bool.or_eq_true]
          rcases hcov i hi j hj hr with hc | ⟨u, hu, hs⟩
          · exact Or.inl hc
          · refine Or.inr ?_
            rw [hwf.1.1.1.2, hwf.1.1.2, hwf.1.2]
            change laneAt (cutA ((x :: tl).map WE.u)) (cutB ((x :: tl).map WE.u)) (cutC ((x :: tl).map WE.u)) i j = true
            exact (cutAt_iff _ i j).mpr ⟨u, (List.mem_filter.mp hu).1, hs⟩
        change Bool.rec false _ (cov3 (Nat.lor ca x.sfa) (Nat.lor cb x.sfb) (Nat.lor cc x.sfc) ra rb rc) = true
        rw [hsf]
        change Bool.rec (stepUp ra rb rc tl (rem1 + 1) ca cb cc) true _ = true
        rw [brec_or, Bool.or_eq_true, st_eq, st_eq, st_eq]
        cases hpx : P x.u
        · have hneg : ¬(P x.u = true) := by simp [hpx]
          refine Or.inr (ih (rem1 + 1) ca cb cc hwf.2 ?_ ?_)
          · rw [List.map_cons, List.filter_cons_of_neg hneg] at hlen; exact hlen
          · intro i hi j hj hr
            have hc := hcov i hi j hj hr
            rwa [List.map_cons, List.filter_cons_of_neg hneg] at hc
        · refine Or.inl (ih rem1 (Nat.lor ca x.u.sa) (Nat.lor cb x.u.sb) (Nat.lor cc x.u.sc) hwf.2 ?_ ?_)
          · rw [List.map_cons, List.filter_cons_of_pos hpx, List.length_cons] at hlen; omega
          · intro i hi j hj hr
            have hc := hcov i hi j hj hr
            rw [List.map_cons, List.filter_cons_of_pos hpx] at hc
            rw [laneAt_or, Bool.or_eq_true]
            rcases hc with h1 | ⟨u, hu, hs⟩
            · exact Or.inl (Or.inl h1)
            · rcases List.mem_cons.mp hu with rfl | hu
              · exact Or.inl (Or.inr hs)
              · exact Or.inr ⟨u, hu, hs⟩

theorem anyUpto_complete {xs : List WE} {ra rb rc maxK : Nat} (P : W → Bool)
    (hr_lt : ra < 2 ^ 48 ∧ rb < 2 ^ 48 ∧ rc < 2 ^ 60) (hwf : wfWE xs = true)
    (hlen : ((xs.map WE.u).filter P).length ≤ maxK)
    (hcov : ∀ i < 13, ∀ j < 12, laneAt ra rb rc i j = true → ∃ u ∈ (xs.map WE.u).filter P, sepAt u i j = true) :
    anyUpto xs ra rb rc maxK = true := by
  unfold anyUpto; rw [st_eq, st_eq, st_eq]
  exact stepUp_hit hr_lt P xs maxK 0 0 0 hwf hlen fun i hi j hj hr => Or.inr (hcov i hi j hj hr)

theorem stepEx_hit {k : Nat → Nat → Nat → List W → Bool} {ra rb rc : Nat}
    (hr_lt : ra < 2 ^ 48 ∧ rb < 2 ^ 48 ∧ rc < 2 ^ 60) (P : W → Bool) :
    ∀ (xs : List WE) (need ca cb cc : Nat) (acc : List W),
      wfWE xs = true →
      ca < 2 ^ 48 ∧ cb < 2 ^ 48 ∧ cc < 2 ^ 60 →
      ((xs.map WE.u).filter P).length = need →
      (∀ i < 13, ∀ j < 12, laneAt ra rb rc i j = true →
        laneAt ca cb cc i j = true ∨ ∃ u ∈ (xs.map WE.u).filter P, sepAt u i j = true) →
      (∀ ca' cb' cc' : Nat,
        ca' < 2 ^ 48 ∧ cb' < 2 ^ 48 ∧ cc' < 2 ^ 60 →
        (∀ i < 13, ∀ j < 12, laneAt ca' cb' cc' i j = true ↔
          (laneAt ca cb cc i j = true ∨ ∃ u ∈ (xs.map WE.u).filter P, sepAt u i j = true)) →
        k ca' cb' cc' (((xs.map WE.u).filter P).reverse ++ acc) = true) →
      stepEx k ra rb rc xs need ca cb cc acc = true := by
  intro xs; induction xs with
  | nil =>
    intro need ca cb cc acc _ hc_lt hlen hcov hk
    simp only [List.map_nil, List.filter_nil, List.length_nil] at hlen
    subst hlen
    have hcv : cov3 ca cb cc ra rb rc = true := cov3_of_lanes hr_lt.1 hr_lt.2.1 hr_lt.2.2 fun i hi j hj hr => by
      rcases hcov i hi j hj hr with hc | ⟨_, hu, _⟩; exacts [hc, by simp at hu]
    change Bool.rec false (k ca cb cc acc) (cov3 ca cb cc ra rb rc) = true
    rw [hcv]
    exact hk ca cb cc hc_lt fun i _ j _ => by simp
  | cons x tl ih =>
    intro need ca cb cc acc hwf hc_lt hlen hcov hk
    cases need with
    | zero =>
      have hsel : ((x :: tl).map WE.u).filter P = [] := List.eq_nil_of_length_eq_zero hlen
      have hcv : cov3 ca cb cc ra rb rc = true := cov3_of_lanes hr_lt.1 hr_lt.2.1 hr_lt.2.2 fun i hi j hj hr => by
        rcases hcov i hi j hj hr with hc | ⟨_, hu, _⟩; exacts [hc, by rw [hsel] at hu; simp at hu]
      change Bool.rec false (k ca cb cc acc) (cov3 ca cb cc ra rb rc) = true
      rw [hcv]
      have hk0 := hk ca cb cc hc_lt fun i hi j hj => by rw [hsel]; simp
      rwa [hsel, List.reverse_nil, List.nil_append] at hk0
    | succ need1 =>
      unfold wfWE at hwf
      simp only [Bool.and_eq_true, beq_iff_eq] at hwf
      have hsf : cov3 (Nat.lor ca x.sfa) (Nat.lor cb x.sfb) (Nat.lor cc x.sfc) ra rb rc = true := by
        refine cov3_of_lanes hr_lt.1 hr_lt.2.1 hr_lt.2.2 fun i hi j hj hr => ?_
        rw [laneAt_or, Bool.or_eq_true]
        rcases hcov i hi j hj hr with hc | ⟨u, hu, hs⟩
        · exact Or.inl hc
        · refine Or.inr ?_
          rw [hwf.1.1.1.2, hwf.1.1.2, hwf.1.2]
          change laneAt (cutA ((x :: tl).map WE.u)) (cutB ((x :: tl).map WE.u)) (cutC ((x :: tl).map WE.u)) i j = true
          exact (cutAt_iff _ i j).mpr ⟨u, (List.mem_filter.mp hu).1, hs⟩
      change Bool.rec false _ (cov3 (Nat.lor ca x.sfa) (Nat.lor cb x.sfb) (Nat.lor cc x.sfc) ra rb rc) = true
      rw [hsf]
      change Bool.rec (stepEx k ra rb rc tl (need1 + 1) ca cb cc acc) true _ = true
      rw [brec_or, Bool.or_eq_true, st_eq, st_eq, st_eq]
      cases hpx : P x.u
      · have hneg : ¬(P x.u = true) := by simp [hpx]
        refine Or.inr (ih (need1 + 1) ca cb cc acc hwf.2 hc_lt ?_ ?_ ?_)
        · rw [List.map_cons, List.filter_cons_of_neg hneg] at hlen; exact hlen
        · intro i hi j hj hr
          have hc := hcov i hi j hj hr
          rwa [List.map_cons, List.filter_cons_of_neg hneg] at hc
        · intro ca' cb' cc' hlt hiff
          have hk' := hk ca' cb' cc' hlt fun i hi j hj => by
            rw [List.map_cons, List.filter_cons_of_neg hneg]
            exact hiff i hi j hj
          rwa [List.map_cons, List.filter_cons_of_neg hneg] at hk'
      · have hxu_wf := eqW_eq hwf.1.1.1.1
        obtain ⟨xa, xb, xc⟩ := mkW_lt48 x.u.w
        rw [← hxu_wf] at xa xb xc
        refine Or.inl (ih need1 (Nat.lor ca x.u.sa) (Nat.lor cb x.u.sb) (Nat.lor cc x.u.sc) (x.u :: acc) hwf.2
          ⟨Nat.or_lt_two_pow hc_lt.1 xa, Nat.or_lt_two_pow hc_lt.2.1 xb, Nat.or_lt_two_pow hc_lt.2.2 xc⟩ ?_ ?_ ?_)
        · rw [List.map_cons, List.filter_cons_of_pos hpx, List.length_cons] at hlen; omega
        · intro i hi j hj hr
          have hc := hcov i hi j hj hr
          rw [List.map_cons, List.filter_cons_of_pos hpx] at hc
          rw [laneAt_or, Bool.or_eq_true]
          rcases hc with h1 | ⟨u, hu, hs⟩
          · exact Or.inl (Or.inl h1)
          · rcases List.mem_cons.mp hu with rfl | hu
            · exact Or.inl (Or.inr hs)
            · exact Or.inr ⟨u, hu, hs⟩
        · intro ca' cb' cc' hlt hiff
          have hacc : ((tl.map WE.u).filter P).reverse ++ (x.u :: acc) =
              (((x :: tl).map WE.u).filter P).reverse ++ acc := by
            rw [List.map_cons, List.filter_cons_of_pos hpx, List.reverse_cons, List.append_assoc, List.singleton_append]
          rw [hacc]
          refine hk ca' cb' cc' hlt fun i hi j hj => ?_
          rw [hiff i hi j hj, laneAt_or, Bool.or_eq_true, List.map_cons, List.filter_cons_of_pos hpx]
          constructor
          · rintro ((h1 | h2) | ⟨u, hu, hs⟩)
            · exact Or.inl h1
            · exact Or.inr ⟨x.u, List.mem_cons_self, h2⟩
            · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, hs⟩
          · rintro (h1 | ⟨u, hu, hs⟩)
            · exact Or.inl (Or.inl h1)
            · rcases List.mem_cons.mp hu with rfl | hu
              · exact Or.inl (Or.inr hs)
              · exact Or.inr ⟨u, hu, hs⟩

theorem anyExact_complete {xs : List WE} {ra rb rc target : Nat}
    {k : Nat → Nat → Nat → List W → Bool} (P : W → Bool)
    (hr_lt : ra < 2 ^ 48 ∧ rb < 2 ^ 48 ∧ rc < 2 ^ 60) (hwf : wfWE xs = true)
    (hlen : ((xs.map WE.u).filter P).length = target)
    (hcov : ∀ i < 13, ∀ j < 12, laneAt ra rb rc i j = true → ∃ u ∈ (xs.map WE.u).filter P, sepAt u i j = true)
    (hk : ∀ ca cb cc : Nat,
      ca < 2 ^ 48 ∧ cb < 2 ^ 48 ∧ cc < 2 ^ 60 →
      (∀ i < 13, ∀ j < 12, laneAt ca cb cc i j = true ↔ ∃ u ∈ (xs.map WE.u).filter P, sepAt u i j = true) →
      k ca cb cc (((xs.map WE.u).filter P).reverse) = true) :
    anyExact xs ra rb rc target k = true := by
  unfold anyExact; rw [st_eq, st_eq, st_eq]
  refine stepEx_hit hr_lt P xs target 0 0 0 [] hwf (by decide) hlen (fun i hi j hj hr => Or.inr (hcov i hi j hj hr)) ?_
  intro ca cb cc hlt hiff
  rw [List.append_nil]
  exact hk ca cb cc hlt fun i hi j hj => by simpa [laneAt_zero] using hiff i hi j hj

theorem land_all25 {x : Nat} (hx : x < 2 ^ 25) : Nat.land ALL25 x = x := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [nl_eq, show ALL25 = 2 ^ 25 - 1 from rfl, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hk : k < 25
  · simp [hk]
  · have hle : 2 ^ 25 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hx hle)]; simp

theorem lor_all25 {x : Nat} (hx : x < 2 ^ 25) : Nat.lor ALL25 x = ALL25 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [no_eq, show ALL25 = 2 ^ 25 - 1 from rfl, Nat.testBit_or, Nat.testBit_two_pow_sub_one]
  by_cases hk : k < 25
  · simp [hk]
  · have hle : 2 ^ 25 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hx hle)]; simp [hk]

theorem not_used_0_all : ∀ (L : List (Nat × Nat × Nat)) (av : Finset Nat),
    0 ∈ av → ALL25 ∈ av → (∀ v ∈ av, v < 2 ^ 25) → tight TGOAL av L →
    ¬ used TGOAL L 0 ∧ ¬ used TGOAL L ALL25 := by
  intro L; induction L with
  | nil =>
    intro av _ _ _ _
    unfold used; exact ⟨by decide, by decide⟩
  | cons g L' ih =>
    intro av h0 hall hlt hti
    have hg1_lt := hlt g.1 hti.1.1
    have hg2_lt := hlt g.2.1 hti.1.2.1
    have hz_lt : g.2.2 < 2 ^ 25 := by
      have hz := hti.1.2.2.2.1
      simp only [ops2, nl_eq, no_eq, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with hz | hz <;> rw [hz]
      · exact Nat.and_lt_two_pow _ hg2_lt
      · exact Nat.or_lt_two_pow hg1_lt hg2_lt
    obtain ⟨nu0, nua⟩ := ih (insert g.2.2 av) (Finset.mem_insert_of_mem h0) (Finset.mem_insert_of_mem hall)
      (fun v hv => (Finset.mem_insert.mp hv).elim (fun e => e ▸ hz_lt) (hlt v)) (tight_tail hti)
    have n0_1 : 0 ≠ g.1 := by
      intro e; have hz := hti.1.2.2.2.1; rw [← e] at hz
      simp only [ops2, nl_eq, no_eq, Nat.zero_and, Nat.zero_or, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with hz | hz
      · exact tight_fresh hti (hz ▸ h0)
      · exact tight_fresh hti (hz ▸ hti.1.2.1)
    have n0_2 : 0 ≠ g.2.1 := by
      intro e; have hz := ops2_swap hti.1.2.2.2.1; rw [← e] at hz
      simp only [ops2, nl_eq, no_eq, Nat.zero_and, Nat.zero_or, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with hz | hz
      · exact tight_fresh hti (hz ▸ h0)
      · exact tight_fresh hti (hz ▸ hti.1.1)
    have na_1 : ALL25 ≠ g.1 := by
      intro e; have hz := hti.1.2.2.2.1; rw [← e] at hz
      simp only [ops2, land_all25 hg2_lt, lor_all25 hg2_lt, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with hz | hz
      · exact tight_fresh hti (hz ▸ hti.1.2.1)
      · exact tight_fresh hti (hz ▸ hall)
    have na_2 : ALL25 ≠ g.2.1 := by
      intro e; have hz := ops2_swap hti.1.2.2.2.1; rw [← e] at hz
      simp only [ops2, land_all25 hg1_lt, lor_all25 hg1_lt, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with hz | hz
      · exact tight_fresh hti (hz ▸ hti.1.1)
      · exact tight_fresh hti (hz ▸ hall)
    exact ⟨fun h => by rcases h with h | h | h; exacts [n0_1 h, n0_2 h, nu0 h],
           fun h => by rcases h with h | h | h; exacts [na_1 h, na_2 h, nua h]⟩

theorem no_run_8
    (hR3 : anyUpto R0E RQA RQB RQC 3 = false)
    (hC3 : anyUpto C0E CQA CQB CQC 3 = false)
    (h45 : anyExact R0E RQA RQB RQC 4 (fun _ _ _ ri => Bool.rec true false (rectMask RQA RQB RQC ri)) = false)
    (h54 : anyExact C0E CQA CQB CQC 4 (fun ca cb cc ci =>
      Bool.rec
        (anyExact R0E (Nat.lor RQA (Nat.xor FA ca)) (Nat.lor RQB (Nat.xor FB cb)) (Nat.lor RQC (Nat.xor FC cc)) 5
          (fun ra rb rc ri => rootRC 0 ra rb rc ri ca cb cc ci))
        false
        (rectMask CQA CQB CQC ci)) = false)
    (h44 : anyExact R0E RQA RQB RQC 4 (fun ra rb rc ri =>
      anyExact C0E CQA CQB CQC 4 (fun ca cb cc ci =>
        rootRC 1 ra rb rc ri ca cb cc ci)) = false)
    {L : List (Nat × Nat × Nat)} (hrun : run TGOAL av0 L) (hlen8 : L.length ≤ 8) : False := by
  classical
  obtain ⟨L0, hti0, hl0⟩ := exists_tight hrun
  obtain ⟨L1, hl1_eq, hr1, hn1⟩ := sort_normal TGOAL L0 av0 hti0.1
  have hti1 : tight TGOAL av0 L1 := ⟨hr1, fun L' h' => hl1_eq ▸ hti0.2 L' h'⟩
  have hl1 : L1.length ≤ 8 := by omega
  obtain ⟨nu0, nua⟩ := not_used_0_all L1 av0
    (List.mem_toFinset.mpr (by simp [av0L]))
    (List.mem_toFinset.mpr (by simp [av0L]))
    (fun v hv => av0_lt25 v (List.mem_toFinset.mp hv)) hti1
  let P : W → Bool := fun u => decide (used TGOAL L1 u.w)
  let rSel := (R0E.map WE.u).filter P
  let cSel := (C0E.map WE.u).filter P
  have hr_wf_all : ∀ u ∈ R0E.map WE.u, u = mkW u.w := fun u hu => wfWE_mem r0e_wf hu
  have hc_wf_all : ∀ u ∈ C0E.map WE.u, u = mkW u.w := fun u hu => wfWE_mem c0e_wf hu
  have rSel_sub : rSel.Sublist (R0E.map WE.u) := List.filter_sublist
  have cSel_sub : cSel.Sublist (C0E.map WE.u) := List.filter_sublist
  have all_cov : ∀ i < 13, ∀ j < 12, ∃ u ∈ rSel ++ cSel, sepAt u i j = true := by
    intro i hi j hj
    obtain ⟨w, hw, hu, hs⟩ := run_sep TGOAL (fun w => sepAt (mkW w) i j = true) (goal_sep i j hi hj)
      (fun a b z hz h => ops2_sep i j a b z hi hj hz h) L1 av0 hti1.1
    have hwL := List.mem_toFinset.mp hw
    simp only [av0L, List.mem_cons, List.mem_append] at hwL
    rcases hwL with rfl | rfl | hwr | hwc
    · exact absurd hu nu0
    · exact absurd hu nua
    · obtain ⟨u, hu_m, rfl⟩ := List.mem_map.mp hwr
      rw [← hr_wf_all u hu_m] at hs
      exact ⟨u, List.mem_append_left _ (List.mem_filter.mpr ⟨hu_m, decide_eq_true hu⟩), hs⟩
    · obtain ⟨u, hu_m, rfl⟩ := List.mem_map.mp hwc
      rw [← hc_wf_all u hu_m] at hs
      exact ⟨u, List.mem_append_right _ (List.mem_filter.mpr ⟨hu_m, decide_eq_true hu⟩), hs⟩
  have rq_cov : ∀ i < 13, ∀ j < 12, laneAt RQA RQB RQC i j = true → ∃ u ∈ rSel, sepAt u i j = true := by
    intro i hi j hj hrq
    obtain ⟨u, hu, hs⟩ := all_cov i hi j hj
    rcases List.mem_append.mp hu with hr | hc
    · exact ⟨u, hr, hs⟩
    · rw [disj_no_sep c0_disj_rq (List.mem_filter.mp hc).1 hrq] at hs; simp at hs
  have cq_cov : ∀ i < 13, ∀ j < 12, laneAt CQA CQB CQC i j = true → ∃ u ∈ cSel, sepAt u i j = true := by
    intro i hi j hj hcq
    obtain ⟨u, hu, hs⟩ := all_cov i hi j hj
    rcases List.mem_append.mp hu with hr | hc
    · rw [disj_no_sep r0_disj_cq (List.mem_filter.mp hr).1 hcq] at hs; simp at hs
    · exact ⟨u, hc, hs⟩
  have hge_r : 4 ≤ rSel.length := by
    by_contra hlt
    have hle3 : ((R0E.map WE.u).filter P).length ≤ 3 := by change rSel.length ≤ 3; omega
    have := anyUpto_complete P rq_lt r0e_wf hle3 rq_cov; rw [hR3] at this; simp at this
  have hge_c : 4 ≤ cSel.length := by
    by_contra hlt
    have hle3 : ((C0E.map WE.u).filter P).length ≤ 3 := by change cSel.length ≤ 3; omega
    have := anyUpto_complete P cq_lt c0e_wf hle3 cq_cov; rw [hC3] at this; simp at this
  let all0 := revAppW rSel.reverse cSel.reverse
  have hall0_eq : all0 = rSel ++ cSel.reverse := by simp [all0, revAppW_eq]
  have hall0_perm : (all0.map W.w).Perm ((rSel ++ cSel).map W.w) := by
    rw [hall0_eq, List.map_append, List.map_append, List.map_reverse]
    exact (List.Perm.refl _).append (List.reverse_perm _)
  have hrc_nd : ((rSel ++ cSel).map W.w).Nodup := by
    rw [List.map_append]
    exact rc_nodup.sublist ((rSel_sub.map W.w).append (cSel_sub.map W.w))
  have hall0_nd : (all0.map W.w).Nodup := hall0_perm.nodup_iff.mpr hrc_nd
  have hall0_wf : ∀ x ∈ all0, x = mkW x.w := by
    intro x hx; rw [hall0_eq, List.mem_append, List.mem_reverse] at hx
    rcases hx with hr | hc
    · exact hr_wf_all x (List.mem_filter.mp hr).1
    · exact hc_wf_all x (List.mem_filter.mp hc).1
  have hall0_mem : ∀ v, v ∈ all0.map W.w ↔ v ∈ av0 ∧ used TGOAL L1 v := by
    intro v; rw [hall0_perm.mem_iff, List.map_append, List.mem_append]
    constructor
    · rintro (hr | hc)
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
        obtain ⟨hu_m, hu_p⟩ := List.mem_filter.mp hu
        have hin : u.w ∈ av0L := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hu_m)))
        exact ⟨List.mem_toFinset.mpr hin, of_decide_eq_true hu_p⟩
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
        obtain ⟨hu_m, hu_p⟩ := List.mem_filter.mp hu
        have hin : u.w ∈ av0L := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem hu_m)))
        exact ⟨List.mem_toFinset.mpr hin, of_decide_eq_true hu_p⟩
    · rintro ⟨hav, hus⟩
      have hwL := List.mem_toFinset.mp hav
      simp only [av0L, List.mem_cons, List.mem_append] at hwL
      rcases hwL with rfl | rfl | hwr | hwc
      · exact absurd hus nu0
      · exact absurd hus nua
      · obtain ⟨u, hu_m, rfl⟩ := List.mem_map.mp hwr
        exact Or.inl (List.mem_map_of_mem (List.mem_filter.mpr ⟨hu_m, decide_eq_true hus⟩))
      · obtain ⟨u, hu_m, rfl⟩ := List.mem_map.mp hwc
        exact Or.inr (List.mem_map_of_mem (List.mem_filter.mpr ⟨hu_m, decide_eq_true hus⟩))
  have hfc0 := frontier_card TGOAL L1 av0 (all0.map W.w) hti1 hall0_nd (fun v hv => (hall0_mem v).mp hv)
  have hall0_len : all0.length = rSel.length + cSel.length := by simp [hall0_eq]
  rw [List.length_map, hall0_len] at hfc0
  cases L1 with
  | nil =>
    have ht_in : TGOAL ∈ av0 := hti1.1
    have ha0 := av0_isA0 TGOAL (List.mem_toFinset.mp ht_in)
    rw [tgoal_not_a0] at ha0; simp at ha0
  | cons g0 L' =>
    have hl' : L'.length ≤ 7 := by simp only [List.length_cons] at hl1; omega
    have hr_in : ∀ v ∈ rSel.reverse.map W.w, v ∈ R0W := by
      intro v hv; rw [List.map_reverse, List.mem_reverse] at hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      exact List.mem_map_of_mem (List.mem_filter.mp hu).1
    have hc_in : ∀ v ∈ cSel.reverse.map W.w, v ∈ C0W := by
      intro v hv; rw [List.map_reverse, List.mem_reverse] at hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      exact List.mem_map_of_mem (List.mem_filter.mp hu).1
    have hcases : (rSel.length = 4 ∧ cSel.length = 5) ∨ (rSel.length = 5 ∧ cSel.length = 4) ∨ (rSel.length = 4 ∧ cSel.length = 4) := by
      simp only [List.length_cons] at hfc0; omega
    rcases hcases with ⟨er, ec⟩ | ⟨er, ec⟩ | ⟨er, ec⟩
    · have hex := anyExact_complete (k := fun _ _ _ ri => Bool.rec true false (rectMask RQA RQB RQC ri))
        P rq_lt r0e_wf er rq_cov fun ra rb rc _ _ => by
          change Bool.rec true false (rectMask RQA RQB RQC rSel.reverse) = true
          cases hrm : rectMask RQA RQB RQC rSel.reverse
          · rfl
          · exfalso
            have hri_nd : (rSel.reverse.map W.w).Nodup := by
              rw [List.map_reverse, List.nodup_reverse]
              exact (rc_nodup.sublist ((rSel_sub.map W.w).append (List.nil_sublist _)) |> fun h => by simpa using h)
            obtain ⟨a, ha, b, hb, hab, i0, hi0, j0, hj0, j1, hj1, j2, hj2, i1, hi1, i2, hi2, m1, m2, m3, m4, u1, u2, u3, u4⟩ :=
              rectMask_sound hri_nd hrm
            have upg : ∀ {x : W} {ii jj : Nat}, laneAt RQA RQB RQC ii jj = true → uqIn rSel.reverse x ii jj → uqIn all0 x ii jj := by
              intro x ii jj hm_rq huq
              refine ⟨huq.1, fun y hy hne => ?_⟩
              rw [hall0_eq, List.mem_append, List.mem_reverse] at hy
              rcases hy with hyr | hyc
              · exact huq.2 y (List.mem_reverse.mpr hyr) hne
              · exact disj_no_sep c0_disj_rq (List.mem_filter.mp hyc).1 hm_rq
            have ha_all : a ∈ all0 := by rw [hall0_eq]; exact List.mem_append_left _ (List.mem_reverse.mp ha)
            have hb_all : b ∈ all0 := by rw [hall0_eq]; exact List.mem_append_left _ (List.mem_reverse.mp hb)
            have hlen_eq : all0.length = (g0 :: L').length + 1 := by simp only [List.length_cons] at hfc0 hl' hall0_len ⊢; omega
            exact rect0_run hi0 hj0 hj1 hj2 hi1 hi2 (g0 :: L') av0 all0 a b hti1 hall0_nd hall0_wf hall0_mem hlen_eq
              ha_all hb_all hab (upg m1 u1) (upg m2 u2) (upg m3 u3) (upg m4 u4)
      rw [h45] at hex; simp at hex
    · have hex := anyExact_complete (k := fun ca cb cc ci =>
        Bool.rec
          (anyExact R0E (Nat.lor RQA (Nat.xor FA ca)) (Nat.lor RQB (Nat.xor FB cb)) (Nat.lor RQC (Nat.xor FC cc)) 5
            (fun ra rb rc ri => rootRC 0 ra rb rc ri ca cb cc ci))
          false
          (rectMask CQA CQB CQC ci))
        P cq_lt c0e_wf ec cq_cov fun ca cb cc hc_lt hc_iff => by
          change Bool.rec _ false (rectMask CQA CQB CQC cSel.reverse) = true
          cases hrm : rectMask CQA CQB CQC cSel.reverse
          · dsimp only
            have hfa : FA < 2 ^ 48 ∧ FB < 2 ^ 48 ∧ FC < 2 ^ 60 := by decide
            have hrq2_lt : Nat.lor RQA (Nat.xor FA ca) < 2 ^ 48 ∧
                Nat.lor RQB (Nat.xor FB cb) < 2 ^ 48 ∧
                Nat.lor RQC (Nat.xor FC cc) < 2 ^ 60 :=
              ⟨Nat.or_lt_two_pow rq_lt.1 (Nat.xor_lt_two_pow hfa.1 hc_lt.1),
               Nat.or_lt_two_pow rq_lt.2.1 (Nat.xor_lt_two_pow hfa.2.1 hc_lt.2.1),
               Nat.or_lt_two_pow rq_lt.2.2 (Nat.xor_lt_two_pow hfa.2.2 hc_lt.2.2)⟩
            refine anyExact_complete (k := fun ra rb rc ri => rootRC 0 ra rb rc ri ca cb cc cSel.reverse)
              P hrq2_lt r0e_wf er ?_ fun ra rb rc hr_lt hr_iff => ?_
            · intro i hi j hj hm2
              rw [laneAt_or, laneAt_xor, laneAt_full i j hi hj, Bool.or_eq_true] at hm2
              rcases hm2 with hrq | hnc
              · exact rq_cov i hi j hj hrq
              · obtain ⟨u, hu, hs⟩ := all_cov i hi j hj
                rcases List.mem_append.mp hu with hr | hc
                · exact ⟨u, hr, hs⟩
                · have hc_true := (hc_iff i hi j hj).mpr ⟨u, hc, hs⟩
                  rw [hc_true] at hnc; simp at hnc
            · exact rootRC_complete hti1 hn1 hl' (by omega) hr_lt hc_lt
                (fun i hi j hj => by rw [hr_iff i hi j hj]; exact ⟨fun ⟨u, hu, hs⟩ => ⟨u, List.mem_reverse.mpr hu, hs⟩, fun ⟨u, hu, hs⟩ => ⟨u, List.mem_reverse.mp hu, hs⟩⟩)
                (fun i hi j hj => by rw [hc_iff i hi j hj]; exact ⟨fun ⟨u, hu, hs⟩ => ⟨u, List.mem_reverse.mpr hu, hs⟩, fun ⟨u, hu, hs⟩ => ⟨u, List.mem_reverse.mp hu, hs⟩⟩)
                hr_in hc_in hall0_nd hall0_wf hall0_mem (by change 0 + all0.length = 9; omega)
          · exfalso
            have hci_nd : (cSel.reverse.map W.w).Nodup := by
              rw [List.map_reverse, List.nodup_reverse]
              exact (rc_nodup.sublist ((List.nil_sublist _).append (cSel_sub.map W.w)) |> fun h => by simpa using h)
            obtain ⟨a, ha, b, hb, hab, i0, hi0, j0, hj0, j1, hj1, j2, hj2, i1, hi1, i2, hi2, m1, m2, m3, m4, u1, u2, u3, u4⟩ :=
              rectMask_sound hci_nd hrm
            have upg : ∀ {x : W} {ii jj : Nat}, laneAt CQA CQB CQC ii jj = true → uqIn cSel.reverse x ii jj → uqIn all0 x ii jj := by
              intro x ii jj hm_cq huq
              refine ⟨huq.1, fun y hy hne => ?_⟩
              rw [hall0_eq, List.mem_append] at hy
              rcases hy with hyr | hyc
              · exact disj_no_sep r0_disj_cq (List.mem_filter.mp hyr).1 hm_cq
              · exact huq.2 y hyc hne
            have ha_all : a ∈ all0 := by rw [hall0_eq]; exact List.mem_append_right _ ha
            have hb_all : b ∈ all0 := by rw [hall0_eq]; exact List.mem_append_right _ hb
            have hlen_eq : all0.length = (g0 :: L').length + 1 := by simp only [List.length_cons] at hfc0 hl' hall0_len ⊢; omega
            exact rect0_run hi0 hj0 hj1 hj2 hi1 hi2 (g0 :: L') av0 all0 a b hti1 hall0_nd hall0_wf hall0_mem hlen_eq
              ha_all hb_all hab (upg m1 u1) (upg m2 u2) (upg m3 u3) (upg m4 u4)
      rw [h54] at hex; simp at hex
    · have hex := anyExact_complete (k := fun ra rb rc ri =>
        anyExact C0E CQA CQB CQC 4 (fun ca cb cc ci => rootRC 1 ra rb rc ri ca cb cc ci))
        P rq_lt r0e_wf er rq_cov fun ra rb rc hr_lt hr_iff =>
          anyExact_complete (k := fun ca cb cc ci => rootRC 1 ra rb rc rSel.reverse ca cb cc ci)
            P cq_lt c0e_wf ec cq_cov fun ca cb cc hc_lt hc_iff =>
              rootRC_complete hti1 hn1 hl' le_rfl hr_lt hc_lt
                (fun i hi j hj => by rw [hr_iff i hi j hj]; exact ⟨fun ⟨u, hu, hs⟩ => ⟨u, List.mem_reverse.mpr hu, hs⟩, fun ⟨u, hu, hs⟩ => ⟨u, List.mem_reverse.mp hu, hs⟩⟩)
                (fun i hi j hj => by rw [hc_iff i hi j hj]; exact ⟨fun ⟨u, hu, hs⟩ => ⟨u, List.mem_reverse.mpr hu, hs⟩, fun ⟨u, hu, hs⟩ => ⟨u, List.mem_reverse.mp hu, hs⟩⟩)
                hr_in hc_in hall0_nd hall0_wf hall0_mem (by change 1 + all0.length = 9; omega)
      rw [h44] at hex; simp at hex

def ptOf (k : Nat) : Fin 5 × Fin 5 :=
  (⟨(k / 5) % 5, Nat.mod_lt _ (by decide)⟩, ⟨k % 5, Nat.mod_lt _ (by decide)⟩)

def pack25 : Nat → Set (Fin 5 × Fin 5) → Nat
  | 0, _ => 0
  | m + 1, s =>
    let _ := Classical.propDecidable
    Nat.lor (pack25 m s) (if ptOf m ∈ s then 2 ^ m else 0)

def enc25 (s : Set (Fin 5 × Fin 5)) : Nat := pack25 25 s

theorem pack25_lt (m : Nat) (s : Set (Fin 5 × Fin 5)) : pack25 m s < 2 ^ m := by
  classical
  induction m with
  | zero => simp [pack25]
  | succ m ih =>
    unfold pack25
    have h1 : pack25 m s < 2 ^ (m + 1) := Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : (if ptOf m ∈ s then 2 ^ m else 0) < 2 ^ (m + 1) := by
      split_ifs
      · exact Nat.pow_lt_pow_right (by decide) (by omega)
      · exact Nat.two_pow_pos _
    exact Nat.or_lt_two_pow h1 h2

theorem pack25_bit (m k : Nat) (s : Set (Fin 5 × Fin 5)) [DecidablePred (· ∈ s)] :
    (pack25 m s).testBit k = (decide (k < m) && decide (ptOf k ∈ s)) := by
  induction m with
  | zero => simp [pack25]
  | succ m ih =>
    unfold pack25
    rw [no_eq, Nat.testBit_or, ih]
    by_cases hkm : k = m
    · subst hkm
      simp only [Nat.lt_irrefl, decide_false, Bool.false_and, Bool.false_or, Nat.lt_succ_self, decide_true, Bool.true_and]
      split_ifs with hm
      · simp [hm]
      · simp [hm]
    · by_cases hlt : k < m
      · have hlt' : k < m + 1 := by omega
        simp only [hlt, hlt', decide_true, Bool.true_and]
        split_ifs
        · simp [Ne.symm hkm]
        · simp
      · have hlt' : ¬(k < m + 1) := by omega
        simp only [hlt, hlt', decide_false, Bool.false_and, Bool.false_or]
        split_ifs
        · simp [Ne.symm hkm]
        · simp

theorem enc25_bit (s : Set (Fin 5 × Fin 5)) [DecidablePred (· ∈ s)] (k : Nat) :
    (enc25 s).testBit k = (decide (k < 25) && decide (ptOf k ∈ s)) :=
  pack25_bit 25 k s

theorem enc25_inter (s t : Set (Fin 5 × Fin 5)) : enc25 (s ∩ t) = Nat.land (enc25 s) (enc25 t) := by
  classical
  apply Nat.eq_of_testBit_eq; intro k
  rw [nl_eq, Nat.testBit_and, enc25_bit, enc25_bit, enc25_bit]
  by_cases hk : k < 25 <;> by_cases hs : ptOf k ∈ s <;> by_cases ht : ptOf k ∈ t <;> simp [hk, hs, ht]

theorem enc25_union (s t : Set (Fin 5 × Fin 5)) : enc25 (s ∪ t) = Nat.lor (enc25 s) (enc25 t) := by
  classical
  apply Nat.eq_of_testBit_eq; intro k
  rw [no_eq, Nat.testBit_or, enc25_bit, enc25_bit, enc25_bit]
  by_cases hk : k < 25 <;> by_cases hs : ptOf k ∈ s <;> by_cases ht : ptOf k ∈ t <;> simp [hk, hs, ht]

theorem enc25_goal :
    enc25 {p : Fin 5 × Fin 5 | Nat.testBit 27998371 (5 * p.1.val + p.2.val) = true} = TGOAL := by
  classical
  apply Nat.eq_of_testBit_eq; intro k
  rw [enc25_bit]
  by_cases hk : k < 25
  · have hpt : 5 * (ptOf k).1.val + (ptOf k).2.val = k := by simp [ptOf]; omega
    simp [hk, hpt, TGOAL]
  · have hle : 2 ^ 25 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le (by decide : TGOAL < 2 ^ 25) hle)]
    simp [hk]

theorem expR_mul31_bit : ∀ (b0 b1 b2 b3 b4 : Bool) (k : Fin 25),
    (Nat.mul (expR b0 b1 b2 b3 b4) 31).testBit k.1 = [b0, b1, b2, b3, b4].getD (k.1 / 5) false := by
  decide +kernel

theorem expC_mul_bit : ∀ (b0 b1 b2 b3 b4 : Bool) (k : Fin 25),
    (Nat.mul (expC b0 b1 b2 b3 b4) 1082401).testBit k.1 = [b0, b1, b2, b3, b4].getD (k.1 % 5) false := by
  decide +kernel

theorem enc25_row (a : Set (Fin 5)) : enc25 {p : Fin 5 × Fin 5 | p.1 ∈ a} ∈ av0 := by
  classical
  let b0 := decide ((⟨0, by decide⟩ : Fin 5) ∈ a)
  let b1 := decide ((⟨1, by decide⟩ : Fin 5) ∈ a)
  let b2 := decide ((⟨2, by decide⟩ : Fin 5) ∈ a)
  let b3 := decide ((⟨3, by decide⟩ : Fin 5) ∈ a)
  let b4 := decide ((⟨4, by decide⟩ : Fin 5) ∈ a)
  suffices eq : enc25 {p : Fin 5 × Fin 5 | p.1 ∈ a} = Nat.mul (expR b0 b1 b2 b3 b4) 31 by
    rw [eq]; exact List.mem_toFinset.mpr (expR_in_av0 b0 b1 b2 b3 b4)
  apply Nat.eq_of_testBit_eq; intro k
  rw [enc25_bit]
  by_cases hk : k < 25
  · have hb := expR_mul31_bit b0 b1 b2 b3 b4 ⟨k, hk⟩
    dsimp only at hb
    rw [hb, decide_eq_true hk, Bool.true_and]
    interval_cases k <;> rfl
  · have hle : 2 ^ 25 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have hlt : Nat.mul (expR b0 b1 b2 b3 b4) 31 < 2 ^ 25 :=
      av0_lt25 _ (expR_in_av0 b0 b1 b2 b3 b4)
    rw [Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hlt hle)]; simp [hk]

theorem enc25_col (a : Set (Fin 5)) : enc25 {p : Fin 5 × Fin 5 | p.2 ∈ a} ∈ av0 := by
  classical
  let b0 := decide ((⟨0, by decide⟩ : Fin 5) ∈ a)
  let b1 := decide ((⟨1, by decide⟩ : Fin 5) ∈ a)
  let b2 := decide ((⟨2, by decide⟩ : Fin 5) ∈ a)
  let b3 := decide ((⟨3, by decide⟩ : Fin 5) ∈ a)
  let b4 := decide ((⟨4, by decide⟩ : Fin 5) ∈ a)
  have hlt32 : expC b0 b1 b2 b3 b4 < 32 := by
    unfold expC
    have := b01_le b0; have := b01_le b1; have := b01_le b2; have := b01_le b3; have := b01_le b4; omega
  suffices eq : enc25 {p : Fin 5 × Fin 5 | p.2 ∈ a} = Nat.mul (expC b0 b1 b2 b3 b4) 1082401 by
    rw [eq]; exact List.mem_toFinset.mpr (expC_in_av0 ⟨expC b0 b1 b2 b3 b4, hlt32⟩)
  apply Nat.eq_of_testBit_eq; intro k
  rw [enc25_bit]
  by_cases hk : k < 25
  · have hb := expC_mul_bit b0 b1 b2 b3 b4 ⟨k, hk⟩
    dsimp only at hb
    rw [hb, decide_eq_true hk, Bool.true_and]
    interval_cases k <;> rfl
  · have hle : 2 ^ 25 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have hlt : Nat.mul (expC b0 b1 b2 b3 b4) 1082401 < 2 ^ 25 :=
      av0_lt25 _ (expC_in_av0 ⟨expC b0 b1 b2 b3 b4, hlt32⟩)
    rw [Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hlt hle)]; simp [hk]

theorem foldl_to_run :
    ∀ (gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool))
      (A : Set (Set (Fin 5 × Fin 5))) (av : Finset Nat),
      (∀ s ∈ A, enc25 s ∈ av) →
      ∀ t ∈ gs.foldl
        (fun (B : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
          B ∪ {z | g.1 ∈ B ∧ g.2.1 ∈ B ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}) A,
      ∃ L : List (Nat × Nat × Nat), L.length ≤ gs.length ∧ run (enc25 t) av L := by
  intro gs; induction gs with
  | nil => intro A av hA t ht; exact ⟨[], le_rfl, hA t ht⟩
  | cons g gs ih =>
    intro A av hA t ht
    rw [List.foldl_cons] at ht
    by_cases hvalid : g.1 ∈ A ∧ g.2.1 ∈ A ∧ enc25 g.1 ≠ enc25 g.2.1
    · let zset := if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1
      have hzw : enc25 zset ∈ ops2 (enc25 g.1) (enc25 g.2.1) := by
        dsimp only [zset]; cases g.2.2
        · simp [ops2, enc25_union]
        · simp [ops2, enc25_inter]
      obtain ⟨L, hlen, hrun⟩ := ih _ (insert (enc25 zset) av)
        (fun s hs => by
          rcases hs with hs | ⟨_, _, rfl⟩
          · exact Finset.mem_insert_of_mem (hA s hs)
          · exact Finset.mem_insert_self _ _) t ht
      exact ⟨(enc25 g.1, enc25 g.2.1, enc25 zset) :: L, by simp; omega,
        hA g.1 hvalid.1, hA g.2.1 hvalid.2.1, hvalid.2.2, hzw, hrun⟩
    · obtain ⟨L, hlen, hrun⟩ := ih _ av
        (fun s hs => by
          rcases hs with hs | ⟨h1, h2, rfl⟩
          · exact hA s hs
          · have heq : enc25 g.1 = enc25 g.2.1 := by by_contra hne; exact hvalid ⟨h1, h2, hne⟩
            cases g.2.2
            · simp only [Bool.false_eq_true, ↓reduceIte, enc25_union, heq, no_eq, Nat.or_self]; exact hA g.2.1 h2
            · simp only [↓reduceIte, enc25_inter, heq, nl_eq, Nat.and_self]; exact hA g.2.1 h2) t ht
      exact ⟨L, by simp; omega, hrun⟩

theorem main_with_certs
    (hR3 : anyUpto R0E RQA RQB RQC 3 = false)
    (hC3 : anyUpto C0E CQA CQB CQC 3 = false)
    (h45 : anyExact R0E RQA RQB RQC 4 (fun _ _ _ ri => Bool.rec true false (rectMask RQA RQB RQC ri)) = false)
    (h54 : anyExact C0E CQA CQB CQC 4 (fun ca cb cc ci =>
      Bool.rec
        (anyExact R0E (Nat.lor RQA (Nat.xor FA ca)) (Nat.lor RQB (Nat.xor FB cb)) (Nat.lor RQC (Nat.xor FC cc)) 5
          (fun ra rb rc ri => rootRC 0 ra rb rc ri ca cb cc ci))
        false
        (rectMask CQA CQB CQC ci)) = false)
    (h44 : anyExact R0E RQA RQB RQC 4 (fun ra rb rc ri =>
      anyExact C0E CQA CQB CQC 4 (fun ca cb cc ci =>
        rootRC 1 ra rb rc ri ca cb cc ci)) = false) :
    ¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
      gs.length ≤ 8 ∧
      {p : Fin 5 × Fin 5 | Nat.testBit 27998371 (5 * p.1.val + p.2.val) = true} ∈
        gs.foldl
          (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
            A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
          {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  rintro ⟨gs, hgs, hmem⟩
  obtain ⟨L, hlen, hrun⟩ := foldl_to_run gs _ av0
    (fun s hs => by
      rcases hs with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact enc25_row a
      · exact enc25_col a) _ hmem
  rw [enc25_goal] at hrun
  exact no_run_8 hR3 hC3 h45 h54 h44 hrun (by omega)

structure CW where
  ca : Nat
  cb : Nat
  cc : Nat
  ci : List W

def stCW (l : List CW) (f : List CW → Bool) : Bool :=
  List.rec (f []) (fun h t _ => f (h :: t)) l

def stepCol (ra rb rc : Nat) : List WE → Nat → Nat → Nat → Nat → List W → List CW → List CW :=
  List.rec
    (fun need ca cb cc acc out =>
      Nat.rec (Bool.rec out (⟨ca, cb, cc, acc⟩ :: out) (cov3 ca cb cc ra rb rc)) (fun _ _ => out) need)
    (fun x _ ihU need ca cb cc acc out =>
      Nat.rec
        (Bool.rec out (⟨ca, cb, cc, acc⟩ :: out) (cov3 ca cb cc ra rb rc))
        (fun need1 _ =>
          Bool.rec out
            (ihU need ca cb cc acc
              (ihU need1 (Nat.lor ca x.u.sa) (Nat.lor cb x.u.sb) (Nat.lor cc x.u.sc) (x.u :: acc) out))
            (cov3 (Nat.lor ca x.sfa) (Nat.lor cb x.sfb) (Nat.lor cc x.sfc) ra rb rc))
        need)

def anyCW (k : Nat → Nat → Nat → List W → Bool) : List CW → Bool :=
  List.rec false (fun x _ ih => Bool.rec ih true (k x.ca x.cb x.cc x.ci))

def run44 (cs : List CW) (ra rb rc : Nat) (ri : List W) : Bool :=
  anyCW (fun ca cb cc ci => rootRC 1 ra rb rc ri ca cb cc ci) cs

def k54 (ca cb cc : Nat) (ci : List W) : Bool :=
  Bool.rec
    (anyExact R0E (Nat.lor RQA (Nat.xor FA ca)) (Nat.lor RQB (Nat.xor FB cb)) (Nat.lor RQC (Nat.xor FC cc)) 5
      (fun ra rb rc ri => rootRC 0 ra rb rc ri ca cb cc ci))
    false
    (rectMask CQA CQB CQC ci)

theorem stCW_eq (l : List CW) (f : List CW → Bool) : stCW l f = f l := by
  cases l <;> rfl

theorem stepEx_peel {k : Nat → Nat → Nat → List W → Bool} {ra rb rc : Nat} {x : WE} {tl : List WE}
    {n1 ca cb cc : Nat} {acc : List W}
    (ht : stepEx k ra rb rc tl n1 (Nat.lor ca x.u.sa) (Nat.lor cb x.u.sb) (Nat.lor cc x.u.sc) (x.u :: acc) = false)
    (hs : stepEx k ra rb rc tl (n1 + 1) ca cb cc acc = false) :
    stepEx k ra rb rc (x :: tl) (n1 + 1) ca cb cc acc = false := by
  change Bool.rec false
    (Bool.rec (stepEx k ra rb rc tl (n1 + 1) ca cb cc acc) true
      (st (Nat.lor ca x.u.sa) fun nca =>
       st (Nat.lor cb x.u.sb) fun ncb =>
       st (Nat.lor cc x.u.sc) fun ncc =>
         stepEx k ra rb rc tl n1 nca ncb ncc (x.u :: acc)))
    (cov3 (Nat.lor ca x.sfa) (Nat.lor cb x.sfb) (Nat.lor cc x.sfc) ra rb rc) = false
  rw [st_eq, st_eq, st_eq, ht, hs]
  cases cov3 (Nat.lor ca x.sfa) (Nat.lor cb x.sfb) (Nat.lor cc x.sfc) ra rb rc <;> rfl

theorem stepCol_spec (k : Nat → Nat → Nat → List W → Bool) (ra rb rc : Nat) :
    ∀ (xs : List WE) (need ca cb cc : Nat) (acc : List W) (out : List CW),
      anyCW k (stepCol ra rb rc xs need ca cb cc acc out) =
        (stepEx k ra rb rc xs need ca cb cc acc || anyCW k out) := by
  intro xs; induction xs with
  | nil =>
    intro need ca cb cc acc out
    cases need with
    | zero =>
      change anyCW k (Bool.rec out (⟨ca, cb, cc, acc⟩ :: out) (cov3 ca cb cc ra rb rc)) =
        (Bool.rec false (k ca cb cc acc) (cov3 ca cb cc ra rb rc) || anyCW k out)
      cases cov3 ca cb cc ra rb rc
      · simp
      · change Bool.rec (anyCW k out) true (k ca cb cc acc) = (k ca cb cc acc || anyCW k out)
        exact brec_or _ _
    | succ _ =>
      change anyCW k out = (false || anyCW k out)
      simp
  | cons x tl ih =>
    intro need ca cb cc acc out
    cases need with
    | zero =>
      change anyCW k (Bool.rec out (⟨ca, cb, cc, acc⟩ :: out) (cov3 ca cb cc ra rb rc)) =
        (Bool.rec false (k ca cb cc acc) (cov3 ca cb cc ra rb rc) || anyCW k out)
      cases cov3 ca cb cc ra rb rc
      · simp
      · change Bool.rec (anyCW k out) true (k ca cb cc acc) = (k ca cb cc acc || anyCW k out)
        exact brec_or _ _
    | succ n1 =>
      change anyCW k (Bool.rec out
          (stepCol ra rb rc tl (n1 + 1) ca cb cc acc
            (stepCol ra rb rc tl n1 (Nat.lor ca x.u.sa) (Nat.lor cb x.u.sb) (Nat.lor cc x.u.sc) (x.u :: acc) out))
          (cov3 (Nat.lor ca x.sfa) (Nat.lor cb x.sfb) (Nat.lor cc x.sfc) ra rb rc)) =
        (Bool.rec false
          (Bool.rec
            (stepEx k ra rb rc tl (n1 + 1) ca cb cc acc)
            true
            (st (Nat.lor ca x.u.sa) fun nca =>
             st (Nat.lor cb x.u.sb) fun ncb =>
             st (Nat.lor cc x.u.sc) fun ncc => stepEx k ra rb rc tl n1 nca ncb ncc (x.u :: acc)))
          (cov3 (Nat.lor ca x.sfa) (Nat.lor cb x.sfb) (Nat.lor cc x.sfc) ra rb rc) || anyCW k out)
      rw [st_eq, st_eq, st_eq]
      cases cov3 (Nat.lor ca x.sfa) (Nat.lor cb x.sfb) (Nat.lor cc x.sfc) ra rb rc
      · simp
      · change anyCW k (stepCol ra rb rc tl (n1 + 1) ca cb cc acc
            (stepCol ra rb rc tl n1 (Nat.lor ca x.u.sa) (Nat.lor cb x.u.sb) (Nat.lor cc x.u.sc) (x.u :: acc) out)) =
          (Bool.rec (stepEx k ra rb rc tl (n1 + 1) ca cb cc acc) true
            (stepEx k ra rb rc tl n1 (Nat.lor ca x.u.sa) (Nat.lor cb x.u.sb) (Nat.lor cc x.u.sc) (x.u :: acc)) || anyCW k out)
        rw [ih, ih, brec_or]
        cases stepEx k ra rb rc tl (n1 + 1) ca cb cc acc <;>
        cases stepEx k ra rb rc tl n1 (Nat.lor ca x.u.sa) (Nat.lor cb x.u.sb) (Nat.lor cc x.u.sc) (x.u :: acc) <;>
        cases anyCW k out <;> rfl

theorem run44_eq :
    run44 (stepCol CQA CQB CQC C0E 4 0 0 0 [] []) =
      (fun ra rb rc ri => anyExact C0E CQA CQB CQC 4 (fun ca cb cc ci => rootRC 1 ra rb rc ri ca cb cc ci)) := by
  funext ra rb rc ri
  unfold run44 anyExact
  rw [st_eq, st_eq, st_eq, stepCol_spec]
  change (_ || false) = _
  exact Bool.or_false _

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t_R3 : anyUpto R0E RQA RQB RQC 3 = false := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t_C3 : anyUpto C0E CQA CQB CQC 3 = false := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t_45 :
  anyExact R0E RQA RQB RQC 4 (fun _ _ _ ri =>
    Bool.rec true false (rectMask RQA RQB RQC ri)) = false := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t_54_7 : stepEx k54 CQA CQB CQC C0E7 4 0 0 0 [] = false := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t_54_6 : stepEx k54 CQA CQB CQC C0E7 3 eC6.u.sa eC6.u.sb eC6.u.sc [eC6.u] = false := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t_54_5 : stepEx k54 CQA CQB CQC C0E6 3 eC5.u.sa eC5.u.sb eC5.u.sc [eC5.u] = false := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t_54_4_5 : stepEx k54 CQA CQB CQC C0E6 2 (Nat.lor eC4.u.sa eC5.u.sa) (Nat.lor eC4.u.sb eC5.u.sb) (Nat.lor eC4.u.sc eC5.u.sc) [eC5.u, eC4.u] = false := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t_54_4_6 : stepEx k54 CQA CQB CQC C0E7 2 (Nat.lor eC4.u.sa eC6.u.sa) (Nat.lor eC4.u.sb eC6.u.sb) (Nat.lor eC4.u.sc eC6.u.sc) [eC6.u, eC4.u] = false := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t_54_4_7 : stepEx k54 CQA CQB CQC C0E8 2 (Nat.lor eC4.u.sa eC7.u.sa) (Nat.lor eC4.u.sb eC7.u.sb) (Nat.lor eC4.u.sc eC7.u.sc) [eC7.u, eC4.u] = false := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t_54_4_8 : stepEx k54 CQA CQB CQC C0E9 2 (Nat.lor eC4.u.sa eC8.u.sa) (Nat.lor eC4.u.sb eC8.u.sb) (Nat.lor eC4.u.sc eC8.u.sc) [eC8.u, eC4.u] = false := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t_54_4_9 : stepEx k54 CQA CQB CQC C0E10 2 (Nat.lor eC4.u.sa eC9.u.sa) (Nat.lor eC4.u.sb eC9.u.sb) (Nat.lor eC4.u.sc eC9.u.sc) [eC9.u, eC4.u] = false := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t_54_4_s : stepEx k54 CQA CQB CQC C0E10 3 eC4.u.sa eC4.u.sb eC4.u.sc [eC4.u] = false := by decide +kernel

theorem t_54_4 : stepEx k54 CQA CQB CQC C0E5 3 eC4.u.sa eC4.u.sb eC4.u.sc [eC4.u] = false :=
  stepEx_peel t_54_4_5 (stepEx_peel t_54_4_6 (stepEx_peel t_54_4_7 (stepEx_peel t_54_4_8 (stepEx_peel t_54_4_9 t_54_4_s))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t_54_3 : stepEx k54 CQA CQB CQC C0E4 3 eC3.u.sa eC3.u.sb eC3.u.sc [eC3.u] = false := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t_54_2 : stepEx k54 CQA CQB CQC C0E3 3 eC2.u.sa eC2.u.sb eC2.u.sc [eC2.u] = false := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t_54_1 : stepEx k54 CQA CQB CQC C0E2 3 eC1.u.sa eC1.u.sb eC1.u.sc [eC1.u] = false := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t_54_0 : stepEx k54 CQA CQB CQC C0E1 3 eC0.u.sa eC0.u.sb eC0.u.sc [eC0.u] = false := by decide +kernel

theorem t_54 :
  anyExact C0E CQA CQB CQC 4 (fun ca cb cc ci =>
    Bool.rec
      (anyExact R0E (Nat.lor RQA (Nat.xor FA ca)) (Nat.lor RQB (Nat.xor FB cb)) (Nat.lor RQC (Nat.xor FC cc)) 5
        (fun ra rb rc ri => rootRC 0 ra rb rc ri ca cb cc ci))
      false
      (rectMask CQA CQB CQC ci)) = false := by
  change anyExact C0E CQA CQB CQC 4 k54 = false
  unfold anyExact
  rw [st_eq, st_eq, st_eq]
  exact stepEx_peel t_54_0 (stepEx_peel t_54_1 (stepEx_peel t_54_2 (stepEx_peel t_54_3
    (stepEx_peel t_54_4 (stepEx_peel t_54_5 (stepEx_peel t_54_6 t_54_7))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t_44_7 : stCW (stepCol CQA CQB CQC C0E 4 0 0 0 [] []) (fun cs => stepEx (run44 cs) RQA RQB RQC R0E7 4 0 0 0 []) = false := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t_44_6 : stCW (stepCol CQA CQB CQC C0E 4 0 0 0 [] []) (fun cs => stepEx (run44 cs) RQA RQB RQC R0E7 3 eR6.u.sa eR6.u.sb eR6.u.sc [eR6.u]) = false := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t_44_5 : stCW (stepCol CQA CQB CQC C0E 4 0 0 0 [] []) (fun cs => stepEx (run44 cs) RQA RQB RQC R0E6 3 eR5.u.sa eR5.u.sb eR5.u.sc [eR5.u]) = false := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t_44_4 : stCW (stepCol CQA CQB CQC C0E 4 0 0 0 [] []) (fun cs => stepEx (run44 cs) RQA RQB RQC R0E5 3 eR4.u.sa eR4.u.sb eR4.u.sc [eR4.u]) = false := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t_44_3 : stCW (stepCol CQA CQB CQC C0E 4 0 0 0 [] []) (fun cs => stepEx (run44 cs) RQA RQB RQC R0E4 3 eR3.u.sa eR3.u.sb eR3.u.sc [eR3.u]) = false := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t_44_2 : stCW (stepCol CQA CQB CQC C0E 4 0 0 0 [] []) (fun cs => stepEx (run44 cs) RQA RQB RQC R0E3 3 eR2.u.sa eR2.u.sb eR2.u.sc [eR2.u]) = false := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t_44_1 : stCW (stepCol CQA CQB CQC C0E 4 0 0 0 [] []) (fun cs => stepEx (run44 cs) RQA RQB RQC R0E2 3 eR1.u.sa eR1.u.sb eR1.u.sc [eR1.u]) = false := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t_44_0 : stCW (stepCol CQA CQB CQC C0E 4 0 0 0 [] []) (fun cs => stepEx (run44 cs) RQA RQB RQC R0E1 3 eR0.u.sa eR0.u.sb eR0.u.sc [eR0.u]) = false := by decide +kernel

theorem t_44 :
  anyExact R0E RQA RQB RQC 4 (fun ra rb rc ri =>
    anyExact C0E CQA CQB CQC 4 (fun ca cb cc ci =>
      rootRC 1 ra rb rc ri ca cb cc ci)) = false := by
  rw [← run44_eq]
  unfold anyExact
  rw [st_eq, st_eq, st_eq]
  have h7 := t_44_7; have h6 := t_44_6; have h5 := t_44_5; have h4 := t_44_4
  have h3 := t_44_3; have h2 := t_44_2; have h1 := t_44_1; have h0 := t_44_0
  rw [stCW_eq] at h7 h6 h5 h4 h3 h2 h1 h0
  exact stepEx_peel h0 (stepEx_peel h1 (stepEx_peel h2 (stepEx_peel h3
    (stepEx_peel h4 (stepEx_peel h5 (stepEx_peel h6 h7))))))

end
end PEqualNP.Outside.L_meta_69749_aux

open PEqualNP.Outside.L_meta_69749_aux in
theorem PEqualNP.Outside.L_meta_69749 : (
  ¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
    gs.length ≤ 8 ∧
    {p : Fin 5 × Fin 5 | Nat.testBit 27998371 (5 * p.1.val + p.2.val) = true} ∈
      gs.foldl
        (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
          A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
        {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})
  ) := by
  exact main_with_certs t_R3 t_C3 t_45 t_54 t_44
