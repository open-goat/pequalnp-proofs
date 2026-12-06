import Mathlib.Data.Finset.Card

namespace PEqualNP.Outside.L_lib_30837_aux

abbrev N_adj : List (List ℕ) :=
  [[1, 5], [2, 8], [3, 11], [4, 12], [0, 15], [1, 6], [2, 7], [1, 2], [2, 9], [3, 10], [2, 3], [3, 4], [4, 13], [0, 14], [0, 4], [0, 16], [1, 17], [0, 18], [1, 19], [0, 20], [0, 1]]

def nV : Nat := 21
def sV : Nat := 6
def tV : Nat := 14
def allMask : Nat := 0x1fffff
def isDefMask : Nat := 0x1fffff

def packRows (rows : List Nat) : Nat :=
  rows.foldr (fun r acc => (acc <<< nV) ||| r) 0

def basePacked : Nat := packRows [0x22, 0x104, 0x808, 0x1010, 0x8001, 0x42, 0x84, 0x6, 0x204, 0x408, 0xc, 0x18, 0x2010, 0x4001, 0x11, 0x10001, 0x20002, 0x40001, 0x80002, 0x100001, 0x3]
def initDom : Nat := packRows [0x1fffdc, 0x1ffef9, 0x1ff7f3, 0x1fefe7, 0x1f7fee, 0x1fff9d, 0x1fff3b, 0x1fff79, 0x1ffcfb, 0x1ff9f7, 0x1ffbf3, 0x1ff7e7, 0x1fcfef, 0x1f9ffe, 0x1fbfee, 0x1e7ffe, 0x1cfffd, 0x19fffe, 0x13fffd, 0x7fffe, 0xffffc]

def getDom (dom v : Nat) : Nat := (dom >>> (v * nV)) &&& allMask
def baseRow (u : Nat) : Nat := (basePacked >>> (u * nV)) &&& allMask

def restrictDom (dom v keep : Nat) : Nat :=
  dom ^^^ (((getDom dom v &&& (allMask ^^^ (keep &&& allMask))) <<< (v * nV)))

def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, f => f k && allBelow k f

def closedU (dom x u : Nat) : Bool :=
  !x.testBit u || ((baseRow u &&& x) != 0) ||
    (isDefMask.testBit u && (let du := getDom dom u; (du &&& x) == du))

def closed (dom x : Nat) : Bool := allBelow nV (closedU dom x)

def closedExcept (dom v x : Nat) : Bool :=
  allBelow nV (fun u => u == v || closedU dom x u)

inductive PTree
  | win (a b : Nat)
  | abs (v : Nat)
  | shr (v a b : Nat) (k : PTree)
  | spl (v m : Nat) (l r : PTree)

def check (dom : Nat) : PTree → Bool
  | .win a b =>
      a.testBit sV && b.testBit tV && ((a &&& b) == 0) && closed dom a && closed dom b
  | .abs v =>
      (v < nV) && isDefMask.testBit v && (getDom dom v == 0)
  | .shr v a b k =>
      (v < nV) && isDefMask.testBit v && a.testBit sV && b.testBit tV && ((a &&& b) == 0) &&
      if a.testBit v then
        closedExcept dom v a && closed dom b &&
          check (restrictDom dom v (allMask ^^^ (a &&& allMask))) k
      else
        b.testBit v && closed dom a && closedExcept dom v b &&
          check (restrictDom dom v (allMask ^^^ (b &&& allMask))) k
  | .spl v m l r =>
      (v < nV) && isDefMask.testBit v &&
      check (restrictDom dom v (m &&& allMask)) l &&
      check (restrictDom dom v (allMask ^^^ (m &&& allMask))) r

def pt0 : PTree := (.spl 6 0x2 (.spl 2 0x10 (.spl 5 0x10 (.shr 3 0x1f8fce 0x4031 (.shr 12 0x1f9fce 0x4031 (.shr 13 0x1fbfce 0x4031 (.shr 15 0x9cd4 0x632b (.shr 16 0x19cd4 0x632b (.shr 17 0x39cd4 0x632b (.shr 18 0x79cd4 0x632b (.shr 19 0xf9cd4 0x632b (.shr 20 0x1f9cd4 0x632b (.shr 0 0x1f23fa 0xcc05 (.spl 13 0x10 (.shr 1 0x1fae54 0x50ab (.shr 4 0x2cd4 0x532b (.shr 8 0x1fae54 0x51ab (.shr 15 0x8adc 0x7523 (.shr 16 0x1acd4 0x532b (.shr 17 0x3acd4 0x532b (.shr 18 0x78adc 0x7523 (.shr 19 0xf8adc 0x7523 (.shr 20 0x1f8adc 0x7523 (.win 0x1fa854 0x532b)))))))))) (.shr 0 0x306c 0x1fc891 (.shr 9 0x306c 0x1fcb93 (.shr 10 0x306c 0x1fcf93 (.shr 3 0x8cd 0x1ef732 (.shr 9 0x304d 0x1fcbb2 (.shr 10 0x304d 0x1fcfb2 (.shr 3 0x9ef 0x1ff610 (.spl 3 0x2000 (.shr 1 0x206c 0x1fd893 (.shr 8 0x206c 0x1fd993 (.shr 9 0x206c 0x1fdb93 (.shr 10 0x206c 0x1fdf93 (.shr 12 0x19ef 0x1fe610 (.shr 15 0xacf4 0x530b (.shr 16 0x1acf4 0x530b (.shr 17 0x3acf4 0x530b (.shr 18 0x7acf4 0x530b (.shr 19 0xfacf4 0x530b (.shr 20 0x1facf4 0x530b (.shr 1 0x34e3 0x1fc218 (.shr 4 0x2cf4 0x530b (.shr 8 0x35e3 0x1fc218 (.shr 9 0x1f8ef4 0x710b (.shr 10 0x1faef4 0x510b (.abs 10))))))))))))))))) (.shr 1 0x1fae74 0x408b (.shr 4 0x3cf4 0x430b (.shr 8 0x1fae74 0x418b (.shr 15 0xbcf4 0x430b (.shr 16 0x1bcf4 0x430b (.shr 17 0x3bcf4 0x430b (.shr 18 0x7bcf4 0x430b (.shr 19 0xfbcf4 0x430b (.shr 20 0x1fbcf4 0x430b (.win 0x35e2 0x1fc218))))))))))))))))))))))))))))) (.shr 4 0x1c1fde 0x3c021 (.spl 5 0x8000 (.shr 3 0x1f0fce 0xc021 (.shr 4 0x1f1fde 0xc021 (.shr 9 0x1f83e3 0x6010 (.shr 10 0x1f87e3 0x6010 (.shr 12 0x1f9fef 0x6010 (.shr 13 0x1f3fde 0xc021 (.shr 15 0xacf4 0x530b (.shr 16 0x1acf4 0x530b (.shr 17 0x3acf4 0x530b (.shr 18 0x7acf4 0x530b (.shr 19 0xfacf4 0x530b (.shr 20 0x1facf4 0x530b (.shr 0 0x1fb26c 0x4891 (.shr 1 0x20e3 0x1fd218 (.shr 3 0x9ef 0x1ff610 (.shr 8 0x21e3 0x1fd218 (.shr 13 0x28f4 0x550b (.shr 3 0x1f8fef 0x6010 (.shr 8 0x1f9e54 0x61ab (.shr 15 0x9cf4 0x630b (.shr 16 0x19cf4 0x630b (.shr 17 0x39cf4 0x630b (.shr 18 0x79cf4 0x630b (.shr 19 0xf9cf4 0x630b (.shr 20 0x1f9cf4 0x630b (.win 0x1f825c 0x7503)))))))))))))))))))))))))) (.shr 15 0x1c9fde 0x34021 (.spl 15 0x2000 (.shr 3 0x1f0fef 0xe010 (.shr 9 0x1f03e3 0xe010 (.shr 10 0x1f07e3 0xe010 (.shr 12 0x1f1fef 0xe010 (.shr 13 0x1cbfde 0x34021 (.shr 17 0x32cf4 0xd30b (.shr 18 0x72cf4 0xd30b (.shr 19 0xf2cf4 0xd30b (.shr 20 0x1f2cf4 0xd30b (.shr 0 0x1f3e74 0xc081 (.shr 1 0x20e3 0x1fd218 (.shr 3 0x89ef 0x1f7610 (.shr 8 0x21e3 0x1fd218 (.shr 16 0x19cf4 0x630b (.shr 17 0x39cf4 0x630b (.shr 18 0x79cf4 0x630b (.shr 19 0xf9cf4 0x630b (.shr 20 0x1f9cf4 0x630b (.shr 0 0x1f326c 0xc891 (.shr 1 0x34e3 0x1fc218 (.shr 8 0x35e3 0x1fc218 (.shr 9 0x1f8ef4 0x710b (.shr 10 0x1f9ef4 0x610b (.shr 11 0x1f8654 0x79ab (.abs 11))))))))))))))))))))))))) (.shr 16 0x683da 0x197c25 (.shr 17 0x1289de 0xd7621 (.shr 16 0x68856 0x1977a9 (.shr 17 0x129fde 0xd4021 (.spl 17 0x2000 (.shr 3 0x1c0fef 0x3e010 (.shr 9 0x1c03e3 0x3e010 (.shr 10 0x1c07e3 0x3e010 (.shr 12 0x1c1fef 0x3e010 (.shr 13 0x12bfde 0xd4021 (.shr 0 0x1f3e74 0xc081 (.shr 3 0x109ef 0x1ef610 (.shr 12 0x1d1fef 0x2e010 (.shr 0 0x1d326c 0x2c891 (.shr 3 0x1c8fef 0x36010 (.shr 12 0x1c9fef 0x36010 (.shr 18 0x59cf4 0x2630b (.shr 19 0xd9cf4 0x2630b (.shr 20 0x1d9cf4 0x2630b (.shr 1 0x1dae74 0x2508b (.shr 3 0x209ef 0x1df610 (.shr 8 0x1dae74 0x2518b (.shr 12 0x3a874 0x1c578b (.shr 18 0x78afc 0x7503 (.shr 19 0xdacf4 0x2530b (.shr 20 0x1dacf4 0x2530b (.win 0x135e2 0x1ec218)))))))))))))))))))))) (.shr 18 0x1a83da 0x57c25 (.shr 19 0xa89de 0x157621 (.shr 18 0x1a8856 0x577a9 (.shr 19 0xa9fde 0x154021 (.shr 3 0x100fef 0xfe010 (.shr 9 0x1003e3 0xfe010 (.shr 10 0x1007e3 0xfe010 (.shr 12 0x101fef 0xfe010 (.shr 13 0xabfde 0x154021 (.shr 0 0x1f3e74 0xc081 (.shr 3 0x109ef 0x1ef610 (.shr 12 0x151fef 0xae010 (.shr 0 0x1d326c 0x2c891 (.shr 3 0x148fef 0xb6010 (.shr 4 0xd2cf4 0x2d30b (.shr 12 0x159fef 0xa6010 (.shr 13 0xdacf4 0x2530b (.abs 13)))))))))))))))))))))))))))) (.spl 2 0x4000 (.spl 5 0x10 (.shr 3 0x1f8fce 0x4031 (.shr 12 0x1f9fce 0x4031 (.shr 13 0x1fbfce 0x4031 (.shr 15 0x9cd4 0x632b (.shr 16 0x19cd4 0x632b (.shr 17 0x39cd4 0x632b (.shr 18 0x79cd4 0x632b (.shr 19 0xf9cd4 0x632b (.shr 20 0x1f9cd4 0x632b (.shr 0 0x1f23fa 0xcc05 (.spl 13 0x10 (.shr 1 0x1fae54 0x50ab (.shr 4 0x2cd4 0x532b (.shr 8 0x1fae54 0x51ab (.shr 15 0x8adc 0x7523 (.shr 16 0x1acd4 0x532b (.shr 17 0x3acd4 0x532b (.shr 18 0x78adc 0x7523 (.shr 19 0xf8adc 0x7523 (.shr 20 0x1f8adc 0x7523 (.win 0x1fa854 0x532b)))))))))) (.shr 0 0x306c 0x1fc891 (.shr 9 0x306c 0x1fcb93 (.shr 10 0x306c 0x1fcf93 (.shr 3 0x8cd 0x1ef732 (.shr 9 0x304d 0x1fcbb2 (.shr 10 0x304d 0x1fcfb2 (.shr 3 0x9ef 0x1ff610 (.spl 3 0x2000 (.shr 1 0x206c 0x1fd893 (.shr 8 0x206c 0x1fd993 (.shr 9 0x206c 0x1fdb93 (.shr 10 0x206c 0x1fdf93 (.shr 12 0x19ef 0x1fe610 (.shr 15 0xacf4 0x530b (.shr 16 0x1acf4 0x530b (.shr 17 0x3acf4 0x530b (.shr 18 0x7acf4 0x530b (.shr 19 0xfacf4 0x530b (.shr 20 0x1facf4 0x530b (.shr 1 0x34e3 0x1fc218 (.shr 4 0x2cf4 0x530b (.shr 8 0x35e3 0x1fc218 (.shr 9 0x1f8ef4 0x710b (.shr 10 0x1faef4 0x510b (.abs 10))))))))))))))))) (.shr 1 0x1fae74 0x408b (.shr 4 0x3cf4 0x430b (.shr 8 0x1fae74 0x418b (.shr 15 0xbcf4 0x430b (.shr 16 0x1bcf4 0x430b (.shr 17 0x3bcf4 0x430b (.shr 18 0x7bcf4 0x430b (.shr 19 0xfbcf4 0x430b (.shr 20 0x1fbcf4 0x430b (.win 0x35e2 0x1fc218))))))))))))))))))))))))))))) (.shr 4 0x1c1fde 0x3c021 (.spl 5 0x8000 (.shr 3 0x1f0fce 0xc021 (.shr 4 0x1f1fde 0xc021 (.shr 9 0x1f83e3 0x6010 (.shr 10 0x1f87e3 0x6010 (.shr 12 0x1f9fef 0x6010 (.shr 13 0x1f3fde 0xc021 (.shr 15 0xacf4 0x530b (.shr 16 0x1acf4 0x530b (.shr 17 0x3acf4 0x530b (.shr 18 0x7acf4 0x530b (.shr 19 0xfacf4 0x530b (.shr 20 0x1facf4 0x530b (.shr 0 0x1fb26c 0x4891 (.shr 1 0x20e3 0x1fd218 (.shr 3 0x9ef 0x1ff610 (.shr 8 0x21e3 0x1fd218 (.shr 13 0x28f4 0x550b (.shr 3 0x1f8fef 0x6010 (.shr 8 0x1f9e54 0x61ab (.shr 15 0x9cf4 0x630b (.shr 16 0x19cf4 0x630b (.shr 17 0x39cf4 0x630b (.shr 18 0x79cf4 0x630b (.shr 19 0xf9cf4 0x630b (.shr 20 0x1f9cf4 0x630b (.win 0x1f825c 0x7503)))))))))))))))))))))))))) (.shr 15 0x1c9fde 0x34021 (.spl 15 0x2000 (.shr 3 0x1f0fef 0xe010 (.shr 9 0x1f03e3 0xe010 (.shr 10 0x1f07e3 0xe010 (.shr 12 0x1f1fef 0xe010 (.shr 13 0x1cbfde 0x34021 (.shr 17 0x32cf4 0xd30b (.shr 18 0x72cf4 0xd30b (.shr 19 0xf2cf4 0xd30b (.shr 20 0x1f2cf4 0xd30b (.shr 0 0x1f3e74 0xc081 (.shr 1 0x20e3 0x1fd218 (.shr 3 0x89ef 0x1f7610 (.shr 8 0x21e3 0x1fd218 (.shr 16 0x19cf4 0x630b (.shr 17 0x39cf4 0x630b (.shr 18 0x79cf4 0x630b (.shr 19 0xf9cf4 0x630b (.shr 20 0x1f9cf4 0x630b (.shr 0 0x1f326c 0xc891 (.shr 1 0x34e3 0x1fc218 (.shr 8 0x35e3 0x1fc218 (.shr 9 0x1f8ef4 0x710b (.shr 10 0x1f9ef4 0x610b (.shr 11 0x31cb 0x1fce34 (.abs 11))))))))))))))))))))))))) (.shr 16 0x683da 0x197c25 (.shr 17 0x1289de 0xd7621 (.shr 16 0x68856 0x1977a9 (.shr 17 0x129fde 0xd4021 (.spl 17 0x2000 (.shr 3 0x1c0fef 0x3e010 (.shr 9 0x1c03e3 0x3e010 (.shr 10 0x1c07e3 0x3e010 (.shr 12 0x1c1fef 0x3e010 (.shr 13 0x12bfde 0xd4021 (.shr 0 0x1f3e74 0xc081 (.shr 3 0x109ef 0x1ef610 (.shr 12 0x1d1fef 0x2e010 (.shr 0 0x1d326c 0x2c891 (.shr 3 0x1c8fef 0x36010 (.shr 12 0x1c9fef 0x36010 (.shr 18 0x59cf4 0x2630b (.shr 19 0xd9cf4 0x2630b (.shr 20 0x1d9cf4 0x2630b (.shr 1 0x1dae74 0x2508b (.shr 3 0x209ef 0x1df610 (.shr 8 0x1dae74 0x2518b (.shr 12 0x3a874 0x1c578b (.shr 18 0x78afc 0x7503 (.shr 19 0xdacf4 0x2530b (.shr 20 0x1dacf4 0x2530b (.win 0x135e2 0x1ec218)))))))))))))))))))))) (.shr 18 0x1a83da 0x57c25 (.shr 19 0xa89de 0x157621 (.shr 18 0x1a8856 0x577a9 (.shr 19 0xa9fde 0x154021 (.shr 3 0x100fef 0xfe010 (.shr 9 0x1003e3 0xfe010 (.shr 10 0x1007e3 0xfe010 (.shr 12 0x101fef 0xfe010 (.shr 13 0xabfde 0x154021 (.shr 0 0x1f3e74 0xc081 (.shr 3 0x109ef 0x1ef610 (.shr 12 0x151fef 0xae010 (.shr 0 0x1d326c 0x2c891 (.shr 3 0x148fef 0xb6010 (.shr 4 0xd2cf4 0x2d30b (.shr 12 0x159fef 0xa6010 (.shr 13 0xdacf4 0x2530b (.abs 13)))))))))))))))))))))))))))) (.shr 0 0x10046 0x1eff99 (.shr 4 0x10046 0x1e7f98 (.shr 5 0x10046 0x1effb9 (.shr 15 0x1c9fde 0x34021 (.shr 16 0x105e7 0x1ef218 (.shr 17 0x10046 0x1eff98 (.shr 18 0x10046 0x1eff98 (.shr 19 0x10046 0x1eff98 (.shr 20 0x10046 0x1eff98 (.abs 20)))))))))))) (.spl 2 0x10 (.spl 5 0x10 (.shr 3 0x1f8fce 0x4031 (.shr 12 0x1f9fce 0x4031 (.shr 13 0x1fbfce 0x4031 (.shr 15 0x9cd4 0x632b (.shr 16 0x19cd4 0x632b (.shr 17 0x39cd4 0x632b (.shr 18 0x79cd4 0x632b (.shr 19 0xf9cd4 0x632b (.shr 20 0x1f9cd4 0x632b (.shr 0 0x1f23fa 0xcc05 (.spl 13 0x10 (.shr 1 0x1fae54 0x50ab (.shr 4 0x2cd4 0x532b (.shr 8 0x1fae54 0x51ab (.shr 15 0x8adc 0x7523 (.shr 16 0x1acd4 0x532b (.shr 17 0x3acd4 0x532b (.shr 18 0x78adc 0x7523 (.shr 19 0xf8adc 0x7523 (.shr 20 0x1f8adc 0x7523 (.win 0x1fa854 0x532b)))))))))) (.shr 0 0x306c 0x1fc891 (.shr 9 0x306c 0x1fcb93 (.shr 10 0x306c 0x1fcf93 (.shr 3 0x1e08cd 0x1f732 (.shr 9 0x304d 0x1fcbb2 (.shr 10 0x304d 0x1fcfb2 (.shr 3 0x9ef 0x1ff610 (.spl 3 0x2000 (.shr 1 0x206c 0x1fd893 (.shr 8 0x206c 0x1fd993 (.shr 9 0x206c 0x1fdb93 (.shr 10 0x206c 0x1fdf93 (.shr 12 0x19ef 0x1fe610 (.shr 15 0xacf4 0x530b (.shr 16 0x1acf4 0x530b (.shr 17 0x3acf4 0x530b (.shr 18 0x7acf4 0x530b (.shr 19 0xfacf4 0x530b (.shr 20 0x1facf4 0x530b (.shr 1 0x34e3 0x1fc218 (.shr 4 0x2cf4 0x530b (.shr 8 0x35e3 0x1fc218 (.shr 9 0x1f8ef4 0x710b (.shr 10 0x1faef4 0x510b (.abs 10))))))))))))))))) (.shr 1 0x1fae74 0x408b (.shr 4 0x3cf4 0x430b (.shr 8 0x1fae74 0x418b (.shr 15 0xbcf4 0x430b (.shr 16 0x1bcf4 0x430b (.shr 17 0x3bcf4 0x430b (.shr 18 0x7bcf4 0x430b (.shr 19 0xfbcf4 0x430b (.shr 20 0x1fbcf4 0x430b (.win 0x35e2 0x1fc218))))))))))))))))))))))))))))) (.shr 4 0x1c1fde 0x3c021 (.spl 5 0x8000 (.shr 3 0x1f0fce 0xc021 (.shr 4 0x1f1fde 0xc021 (.shr 9 0x1f83e3 0x6010 (.shr 10 0x1f87e3 0x6010 (.shr 12 0x1f9fef 0x6010 (.shr 13 0x1f3fde 0xc021 (.shr 15 0xacf4 0x530b (.shr 16 0x1acf4 0x530b (.shr 17 0x3acf4 0x530b (.shr 18 0x7acf4 0x530b (.shr 19 0xfacf4 0x530b (.shr 20 0x1facf4 0x530b (.shr 0 0x1fb26c 0x4891 (.shr 1 0x20e3 0x1fd218 (.shr 3 0x9ef 0x1ff610 (.shr 8 0x21e3 0x1fd218 (.shr 13 0x28f4 0x550b (.shr 3 0x1f8fef 0x6010 (.shr 8 0x1f9e54 0x61ab (.shr 15 0x9cf4 0x630b (.shr 16 0x19cf4 0x630b (.shr 17 0x39cf4 0x630b (.shr 18 0x79cf4 0x630b (.shr 19 0xf9cf4 0x630b (.shr 20 0x1f9cf4 0x630b (.win 0x1f825c 0x7503)))))))))))))))))))))))))) (.shr 15 0x1c9fde 0x34021 (.spl 15 0x2000 (.shr 3 0x1f0fef 0xe010 (.shr 9 0x1f03e3 0xe010 (.shr 10 0x1f07e3 0xe010 (.shr 12 0x1f1fef 0xe010 (.shr 13 0x1cbfde 0x34021 (.shr 17 0x32cf4 0xd30b (.shr 18 0x72cf4 0xd30b (.shr 19 0xf2cf4 0xd30b (.shr 20 0x1f2cf4 0xd30b (.shr 0 0x1f3e74 0xc081 (.shr 1 0x20e3 0x1fd218 (.shr 3 0x89ef 0x1f7610 (.shr 8 0x21e3 0x1fd218 (.shr 16 0x19cf4 0x630b (.shr 17 0x39cf4 0x630b (.shr 18 0x79cf4 0x630b (.shr 19 0xf9cf4 0x630b (.shr 20 0x1f9cf4 0x630b (.shr 0 0x1f326c 0xc891 (.shr 1 0x34e3 0x1fc218 (.shr 8 0x35e3 0x1fc218 (.shr 9 0x1f8ef4 0x710b (.shr 10 0x1f9ef4 0x610b (.shr 11 0x1f8654 0x79ab (.abs 11))))))))))))))))))))))))) (.shr 16 0x683da 0x197c25 (.shr 17 0x1289de 0xd7621 (.shr 16 0x68856 0x1977a9 (.shr 17 0x129fde 0xd4021 (.spl 17 0x2000 (.shr 3 0x1c0fef 0x3e010 (.shr 9 0x1c03e3 0x3e010 (.shr 10 0x1c07e3 0x3e010 (.shr 12 0x1c1fef 0x3e010 (.shr 13 0x12bfde 0xd4021 (.shr 0 0x1f3e74 0xc081 (.shr 3 0x109ef 0x1ef610 (.shr 12 0x1d1fef 0x2e010 (.shr 0 0x1d326c 0x2c891 (.shr 3 0x1c8fef 0x36010 (.shr 12 0x1c9fef 0x36010 (.shr 18 0x59cf4 0x2630b (.shr 19 0xd9cf4 0x2630b (.shr 20 0x1d9cf4 0x2630b (.shr 1 0x1dae74 0x2508b (.shr 3 0x209ef 0x1df610 (.shr 8 0x1dae74 0x2518b (.shr 12 0x3a874 0x1c578b (.shr 18 0x78afc 0x7503 (.shr 19 0xf8afc 0x7503 (.shr 20 0x1f8afc 0x7503 (.win 0x1da874 0x2530b)))))))))))))))))))))) (.shr 18 0x1a83da 0x57c25 (.shr 19 0xa89de 0x157621 (.shr 18 0x1a8856 0x577a9 (.shr 19 0xa9fde 0x154021 (.shr 3 0x100fef 0xfe010 (.shr 9 0x1003e3 0xfe010 (.shr 10 0x1007e3 0xfe010 (.shr 12 0x101fef 0xfe010 (.shr 13 0xabfde 0x154021 (.shr 0 0x1f3e74 0xc081 (.shr 3 0x109ef 0x1ef610 (.shr 12 0x151fef 0xae010 (.shr 0 0x1d326c 0x2c891 (.shr 3 0x148fef 0xb6010 (.shr 4 0xd2cf4 0x2d30b (.shr 12 0x159fef 0xa6010 (.shr 13 0xdacf4 0x2530b (.abs 13)))))))))))))))))))))))))))) (.spl 2 0x4000 (.spl 5 0x10 (.shr 3 0x1f8fce 0x4031 (.shr 12 0x1f9fce 0x4031 (.shr 13 0x1fbfce 0x4031 (.shr 15 0x9cd4 0x632b (.shr 16 0x19cd4 0x632b (.shr 17 0x39cd4 0x632b (.shr 18 0x79cd4 0x632b (.shr 19 0xf9cd4 0x632b (.shr 20 0x1f9cd4 0x632b (.shr 0 0x1f23fa 0xcc05 (.spl 13 0x10 (.shr 1 0x1fae54 0x50ab (.shr 4 0x2cd4 0x532b (.shr 8 0x1fae54 0x51ab (.shr 15 0x8adc 0x7523 (.shr 16 0x1acd4 0x532b (.shr 17 0x3acd4 0x532b (.shr 18 0x78adc 0x7523 (.shr 19 0xf8adc 0x7523 (.shr 20 0x1f8adc 0x7523 (.win 0x1fa854 0x532b)))))))))) (.shr 0 0x306c 0x1fc891 (.shr 9 0x306c 0x1fcb93 (.shr 10 0x306c 0x1fcf93 (.shr 3 0x1e08cd 0x1f732 (.shr 9 0x304d 0x1fcbb2 (.shr 10 0x304d 0x1fcfb2 (.shr 3 0x9ef 0x1ff610 (.spl 3 0x2000 (.shr 1 0x206c 0x1fd893 (.shr 8 0x206c 0x1fd993 (.shr 9 0x206c 0x1fdb93 (.shr 10 0x206c 0x1fdf93 (.shr 12 0x19ef 0x1fe610 (.shr 15 0xacf4 0x530b (.shr 16 0x1acf4 0x530b (.shr 17 0x3acf4 0x530b (.shr 18 0x7acf4 0x530b (.shr 19 0xfacf4 0x530b (.shr 20 0x1facf4 0x530b (.shr 1 0x34e3 0x1fc218 (.shr 4 0x2cf4 0x530b (.shr 8 0x35e3 0x1fc218 (.shr 9 0x1f8ef4 0x710b (.shr 10 0x1faef4 0x510b (.abs 10))))))))))))))))) (.shr 1 0x1fae74 0x408b (.shr 4 0x3cf4 0x430b (.shr 8 0x1fae74 0x418b (.shr 15 0xbcf4 0x430b (.shr 16 0x1bcf4 0x430b (.shr 17 0x3bcf4 0x430b (.shr 18 0x7bcf4 0x430b (.shr 19 0xfbcf4 0x430b (.shr 20 0x1fbcf4 0x430b (.win 0x35e2 0x1fc218))))))))))))))))))))))))))))) (.shr 4 0x1c1fde 0x3c021 (.spl 5 0x8000 (.shr 3 0x1f0fce 0xc021 (.shr 4 0x1f1fde 0xc021 (.shr 9 0x1f83e3 0x6010 (.shr 10 0x1f87e3 0x6010 (.shr 12 0x1f9fef 0x6010 (.shr 13 0x1f3fde 0xc021 (.shr 15 0xacf4 0x530b (.shr 16 0x1acf4 0x530b (.shr 17 0x3acf4 0x530b (.shr 18 0x7acf4 0x530b (.shr 19 0xfacf4 0x530b (.shr 20 0x1facf4 0x530b (.shr 0 0x1fb26c 0x4891 (.shr 1 0x20e3 0x1fd218 (.shr 3 0x9ef 0x1ff610 (.shr 8 0x21e3 0x1fd218 (.shr 13 0x28f4 0x550b (.shr 3 0x1f8fef 0x6010 (.shr 8 0x1f9e54 0x61ab (.shr 15 0x9cf4 0x630b (.shr 16 0x19cf4 0x630b (.shr 17 0x39cf4 0x630b (.shr 18 0x79cf4 0x630b (.shr 19 0xf9cf4 0x630b (.shr 20 0x1f9cf4 0x630b (.win 0x1f825c 0x7503)))))))))))))))))))))))))) (.shr 15 0x1c9fde 0x34021 (.spl 15 0x2000 (.shr 3 0x1f0fef 0xe010 (.shr 9 0x1f03e3 0xe010 (.shr 10 0x1f07e3 0xe010 (.shr 12 0x1f1fef 0xe010 (.shr 13 0x1cbfde 0x34021 (.shr 17 0x32cf4 0xd30b (.shr 18 0x72cf4 0xd30b (.shr 19 0xf2cf4 0xd30b (.shr 20 0x1f2cf4 0xd30b (.shr 0 0x1f3e74 0xc081 (.shr 1 0x20e3 0x1fd218 (.shr 3 0x89ef 0x1f7610 (.shr 8 0x21e3 0x1fd218 (.shr 16 0x19cf4 0x630b (.shr 17 0x39cf4 0x630b (.shr 18 0x79cf4 0x630b (.shr 19 0xf9cf4 0x630b (.shr 20 0x1f9cf4 0x630b (.shr 0 0x1f326c 0xc891 (.shr 1 0x34e3 0x1fc218 (.shr 8 0x35e3 0x1fc218 (.shr 9 0x1f8ef4 0x710b (.shr 10 0x1f9ef4 0x610b (.shr 11 0x31cb 0x1fce34 (.abs 11))))))))))))))))))))))))) (.shr 16 0x683da 0x197c25 (.shr 17 0x1289de 0xd7621 (.shr 16 0x68856 0x1977a9 (.shr 17 0x129fde 0xd4021 (.spl 17 0x2000 (.shr 3 0x1c0fef 0x3e010 (.shr 9 0x1c03e3 0x3e010 (.shr 10 0x1c07e3 0x3e010 (.shr 12 0x1c1fef 0x3e010 (.shr 13 0x12bfde 0xd4021 (.shr 0 0x1f3e74 0xc081 (.shr 3 0x109ef 0x1ef610 (.shr 12 0x1d1fef 0x2e010 (.shr 0 0x1d326c 0x2c891 (.shr 3 0x1c8fef 0x36010 (.shr 12 0x1c9fef 0x36010 (.shr 18 0x59cf4 0x2630b (.shr 19 0xd9cf4 0x2630b (.shr 20 0x1d9cf4 0x2630b (.shr 1 0x1dae74 0x2508b (.shr 3 0x209ef 0x1df610 (.shr 8 0x1dae74 0x2518b (.shr 12 0x3a874 0x1c578b (.shr 18 0x78afc 0x7503 (.shr 19 0xf8afc 0x7503 (.shr 20 0x1f8afc 0x7503 (.win 0x1da874 0x2530b)))))))))))))))))))))) (.shr 18 0x1a83da 0x57c25 (.shr 19 0xa89de 0x157621 (.shr 18 0x1a8856 0x577a9 (.shr 19 0xa9fde 0x154021 (.shr 3 0x100fef 0xfe010 (.shr 9 0x1003e3 0xfe010 (.shr 10 0x1007e3 0xfe010 (.shr 12 0x101fef 0xfe010 (.shr 13 0xabfde 0x154021 (.shr 0 0x1f3e74 0xc081 (.shr 3 0x109ef 0x1ef610 (.shr 12 0x151fef 0xae010 (.shr 0 0x1d326c 0x2c891 (.shr 3 0x148fef 0xb6010 (.shr 4 0xd2cf4 0x2d30b (.shr 12 0x159fef 0xa6010 (.shr 13 0xdacf4 0x2530b (.abs 13)))))))))))))))))))))))))))) (.shr 0 0x10046 0x1eff99 (.shr 4 0x10046 0x1e7f98 (.shr 5 0x10046 0x1effb9 (.shr 15 0x1c9fde 0x34021 (.shr 16 0x105e7 0x1ef218 (.shr 17 0x10046 0x1eff98 (.shr 18 0x10046 0x1eff98 (.shr 19 0x10046 0x1eff98 (.shr 20 0x10046 0x1eff98 (.abs 20)))))))))))))
def pt1 : PTree := (.shr 19 0x306d 0xfc890 (.shr 20 0x306d 0x1fc890 (.shr 2 0x84e5 0x1f731a (.shr 4 0x37e3 0x481c (.shr 6 0x8061 0x1f731a (.shr 7 0x80e1 0x1f731a (.shr 11 0x8ce5 0x1f731a (.shr 14 0x388d5 0x1c772a (.shr 15 0x37e3 0xc81c (.shr 16 0x37e3 0x1c81c (.shr 17 0x37e3 0x3c81c (.shr 18 0x37e3 0x7c81c (.shr 19 0x37e3 0xfc81c (.shr 20 0x37e3 0x1fc81c (.spl 7 0x10 (.shr 4 0x10f8 0x14e07 (.shr 14 0xf1 0x1fff0e (.shr 15 0x90f8 0x14e07 (.spl 11 0x200 (.shr 0 0xe44 0x1ff099 (.shr 1 0xe44 0x1ff0bb (.shr 4 0xe44 0x7098 (.shr 5 0x1f03da 0xf021 (.shr 8 0xe44 0x1ff1bb (.shr 9 0x1e3ae5 0x1c51a (.abs 9))))))) (.shr 4 0x17f8 0x14807 (.shr 15 0x97f8 0x14807 (.spl 11 0x4000 (.shr 0 0x183da 0x1e7c05 (.shr 5 0x183da 0x1e7c25 (.shr 12 0x1c1f4e 0x3c0b1 (.shr 13 0x1fb7f8 0x4807 (.shr 15 0x384e 0x1fc0b1 (.shr 16 0x197f8 0x4807 (.shr 17 0x397f8 0x4807 (.shr 18 0x797f8 0x4807 (.shr 19 0xf97f8 0x4807 (.shr 20 0x1c3f4e 0x3c0b1 (.abs 20))))))))))) (.shr 0 0x10846 0x1ef799 (.shr 4 0x10846 0x1e7798 (.shr 5 0x10846 0x1ef7b9 (.shr 9 0x1c03c2 0x34825 (.shr 10 0x1c07c2 0x34825 (.shr 12 0x1c17ca 0x34825 (.shr 13 0x1c37ca 0x34825 (.shr 15 0x1c97da 0x34825 (.shr 16 0x10de7 0x1ef218 (.shr 17 0x10846 0x1ef798 (.shr 18 0x10846 0x1ef798 (.shr 19 0x10846 0x1ef798 (.shr 20 0x10846 0x1ef798 (.abs 20))))))))))))))))))))) (.spl 7 0x4000 (.shr 0 0x18856 0x1e7789 (.shr 5 0x18856 0x1e77a9 (.shr 9 0x1c03c2 0x3c835 (.shr 10 0x1c07c2 0x3c835 (.shr 12 0x1c17ca 0x3c835 (.shr 13 0x1c37ca 0x3c835 (.shr 3 0x1c07ca 0x3c835 (.shr 3 0x8cc 0x7723 (.shr 4 0x1cd4 0x3e32b (.spl 11 0x200 (.shr 0 0xe44 0x1ff099 (.shr 1 0xe44 0x1ff0bb (.shr 4 0xe44 0x7098 (.shr 5 0x1f03da 0xf421 (.shr 8 0xe44 0x1ff1bb (.shr 9 0x1e3ae5 0x1c51a (.abs 9))))))) (.spl 11 0x4000 (.shr 0 0x183da 0x1e7c05 (.shr 5 0x183da 0x1e7c25 (.shr 12 0x1c1fce 0x3c031 (.shr 13 0x1c3fce 0x3c031 (.shr 14 0x1fb27c 0x4880 (.shr 2 0x1c07c6 0x3c031 (.shr 6 0x1fb778 0x4807 (.shr 14 0x183da 0x7c04 pt0)))))))) (.shr 0 0x10846 0x1ef799 (.shr 4 0x10846 0x1e7798 (.shr 5 0x10846 0x1ef7b9 (.shr 15 0x1c97da 0x34825 (.shr 16 0x10de7 0x1ef218 (.shr 17 0x10846 0x1ef798 (.shr 18 0x10846 0x1ef798 (.shr 19 0x10846 0x1ef798 (.shr 20 0x10846 0x1ef798 (.abs 20))))))))))))))))))))) (.shr 4 0x300e1 0x1c7f1e (.shr 5 0x703da 0x18f021 (.shr 13 0x1fb7e8 0x4817 (.shr 14 0x300e1 0x1c7f0e (.shr 15 0x300e1 0x1cff1e (.shr 16 0x100e1 0x1ef218 (.shr 17 0x1d36e1 0x2c91e (.shr 0 0x703da 0x18f001 (.shr 2 0x105e7 0x1ef218 (.shr 11 0x10de7 0x1ef218 (.shr 16 0x190f8 0x4e07 (.shr 17 0x390f8 0x4e07 (.shr 18 0x790f8 0x4e07 (.shr 19 0xf90f8 0x4e07 (.shr 20 0x1f90f8 0x4e07 (.shr 16 0x1900e1 0x6f51a (.shr 17 0xd36e1 0x12c91e (.shr 16 0x1934e1 0x6c31a (.shr 16 0x1937e9 0x6c816 (.shr 17 0xd00e1 0x12ff1e (.shr 18 0x500e1 0x1ae218 (.shr 19 0x1536e1 0xac91e (.shr 18 0x1500e1 0xae218 (.win 0x536e1 0x1ac816))))))))))))))))))))))))))))))))))))))))
def pt2 : PTree := (.shr 6 0x1e3061 0x1c31a (.shr 7 0x1e30e1 0x1c31a (.shr 8 0x306d 0x1fc992 (.shr 9 0x306d 0x1fcb92 (.shr 10 0x306d 0x1fcf92 (.shr 11 0x1e3ce5 0x1c31a (.shr 14 0x183da 0x7000 (.shr 15 0x8cf4 0x730b (.shr 16 0x18cf4 0x730b (.shr 17 0x38cf4 0x730b (.shr 18 0x78cf4 0x730b (.shr 19 0xf8cf4 0x730b (.shr 20 0x1f8cf4 0x730b (.shr 0 0x18856 0x1e7709 (.shr 1 0xe3 0x1ff318 (.shr 2 0x1e01e5 0x1f61a (.shr 4 0x9f4 0x760b (.shr 5 0x18856 0x1e7729 (.shr 6 0x1e3769 0x1c816 (.shr 7 0x1e37e9 0x1c816 (.shr 11 0x1e09e5 0x1f61a (.shr 14 0x18856 0x1e7708 (.shr 15 0x89f4 0x760b (.shr 16 0x189f4 0x760b (.shr 17 0x389f4 0x760b (.shr 18 0x789f4 0x760b (.shr 19 0xf89f4 0x760b (.shr 20 0x1f89f4 0x760b (.shr 2 0x5e7 0x1ff218 (.shr 4 0x306d 0x4810 (.shr 6 0x1e3869 0x1c616 (.shr 7 0x1e38e9 0x1c616 (.shr 8 0x1e3 0x1ff218 (.shr 11 0xde7 0x1ff218 (.shr 14 0x875 0x1ff78a (.shr 15 0x306d 0xc810 (.shr 16 0x306d 0x1c890 (.shr 17 0x306d 0x3c890 (.shr 18 0x306d 0x7c890 pt1)))))))))))))))))))))))))))))))))))))))
def proofTree : PTree := (.shr 0 0x183da 0x1e7001 (.shr 1 0x306d 0x1fc892 (.shr 2 0x1e34e5 0x1c31a (.shr 4 0xcf4 0x730b (.shr 5 0x183da 0x1e7021 pt2)))))

def checkAll : Bool :=
  decide (sV < nV) && decide (tV < nV) && decide (allMask = 2 ^ nV - 1) &&
  allBelow nV (fun u => allBelow nV (fun w => !(baseRow u).testBit w || (N_adj.getD u []).elem w)) &&
  allBelow nV (fun v => !isDefMask.testBit v || decide ((N_adj.getD v []).length < 3)) &&
  allBelow nV (fun v => !isDefMask.testBit v ||
    allBelow nV (fun w => (w == v) || (N_adj.getD v []).elem w || (getDom initDom v).testBit w)) &&
  check initDom proofTree

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem hCheckAll : checkAll = true := by decide +kernel

theorem allBelow_true : ∀ {k : Nat} {f : Nat → Bool}, allBelow k f = true → ∀ u < k, f u = true
  | 0, _, _, u, hu => absurd hu (Nat.not_lt_zero u)
  | _ + 1, _, h, u, hu =>
    let ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    match Nat.lt_succ_iff_lt_or_eq.mp hu with
    | Or.inl hlt => allBelow_true h2 u hlt
    | Or.inr heq => heq ▸ h1

theorem hCheckParts :
    sV < nV ∧ tV < nV ∧ allMask = 2 ^ nV - 1 ∧
    allBelow nV (fun u => allBelow nV (fun w => !(baseRow u).testBit w || (N_adj.getD u []).elem w)) = true ∧
    allBelow nV (fun v => !isDefMask.testBit v || decide ((N_adj.getD v []).length < 3)) = true ∧
    allBelow nV (fun v => !isDefMask.testBit v ||
      allBelow nV (fun w => (w == v) || (N_adj.getD v []).elem w || (getDom initDom v).testBit w)) = true ∧
    check initDom proofTree = true := by
  have h := hCheckAll
  unfold checkAll at h
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h7⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h6⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h5⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h4⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h3⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h1, h2⟩
  exact ⟨of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3, h4, h5, h6, h7⟩

theorem testBit_allMask (w : Nat) : allMask.testBit w = decide (w < nV) := by
  rw [hCheckParts.2.2.1, Nat.testBit_two_pow_sub_one]

theorem testBit_getDom (dom v w : Nat) (hw : w < nV) :
    (getDom dom v).testBit w = dom.testBit (v * nV + w) := by
  rw [getDom, Nat.testBit_and, Nat.testBit_shiftRight, testBit_allMask, decide_eq_true hw, Bool.and_true]

theorem testBit_getDom_ge (dom v w : Nat) (hw : nV ≤ w) :
    (getDom dom v).testBit w = false := by
  rw [getDom, Nat.testBit_and, testBit_allMask, decide_eq_false (Nat.not_lt.mpr hw), Bool.and_false]

theorem testBit_baseRow_ge (u w : Nat) (hw : nV ≤ w) :
    (baseRow u).testBit w = false := by
  rw [baseRow, Nat.testBit_and, testBit_allMask, decide_eq_false (Nat.not_lt.mpr hw), Bool.and_false]

theorem testBit_restrictDom (dom v keep u w : Nat) (hw : w < nV) :
    (restrictDom dom v keep).testBit (u * nV + w) =
      if u = v then (dom.testBit (u * nV + w) && keep.testBit w) else dom.testBit (u * nV + w) := by
  unfold restrictDom
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases huv : u = v
  · rw [ite_eq_left_iff.mpr (fun h => absurd huv h)]
    subst huv
    rw [decide_eq_true (Nat.le_add_right _ _), Bool.true_and, Nat.add_sub_cancel_left,
      Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and,
      testBit_getDom dom u w hw, testBit_allMask w, decide_eq_true hw, Bool.and_true]
    cases dom.testBit (u * nV + w) <;> cases keep.testBit w <;> rfl
  · rw [ite_eq_right_iff.mpr (fun h => absurd h huv)]
    have hzero : (decide (u * nV + w ≥ v * nV) &&
        (getDom dom v &&& (allMask ^^^ (keep &&& allMask))).testBit (u * nV + w - v * nV)) = false := by
      rcases Nat.lt_or_gt_of_ne huv with hlt | hgt
      · have h1 : ¬ (u * nV + w ≥ v * nV) := by
          have h2 : (u + 1) * nV ≤ v * nV := Nat.mul_le_mul_right nV hlt
          rw [Nat.add_mul, Nat.one_mul] at h2
          exact Nat.not_le.mpr (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hw _) h2)
        rw [decide_eq_false h1, Bool.false_and]
      · have h1 : nV ≤ u * nV + w - v * nV := by
          have h2 : (v + 1) * nV ≤ u * nV := Nat.mul_le_mul_right nV hgt
          rw [Nat.add_mul, Nat.one_mul] at h2
          exact Nat.le_sub_of_add_le (Nat.le_trans (by rw [Nat.add_comm]; exact h2) (Nat.le_add_right _ _))
        rw [Nat.testBit_and, testBit_getDom_ge dom v _ h1, Bool.false_and, Bool.and_false]
    rw [hzero, Bool.xor_false]

theorem exists_bit_base (u x : Nat) (hne : (baseRow u &&& x) ≠ 0) :
    ∃ w < nV, (baseRow u).testBit w = true ∧ x.testBit w = true := by
  by_contra h
  apply hne
  apply Nat.eq_of_testBit_eq
  intro w
  rw [Nat.zero_testBit, Nat.testBit_and]
  by_cases hw : w < nV
  · cases hb : (baseRow u).testBit w
    · rfl
    · cases hx : x.testBit w
      · rfl
      · exact False.elim (h ⟨w, hw, hb, hx⟩)
  · rw [testBit_baseRow_ge u w (Nat.not_lt.mp hw)]; rfl

theorem walk_of_step {M : List (List ℕ)} {x : Nat}
    (hStep : ∀ u < nV, x.testBit u = true → ∃ w, w < nV ∧ w ∈ M.getD u [] ∧ x.testBit w = true)
    (u0 : Nat) (hu0 : u0 < nV) (hx0 : x.testBit u0 = true) :
    ∃ p : Nat → Nat, p 0 = u0 ∧ ∀ i, p i < nV ∧ x.testBit (p i) = true ∧ p (i + 1) ∈ M.getD (p i) [] := by
  let f : {u : Nat // u < nV ∧ x.testBit u = true} → {u : Nat // u < nV ∧ x.testBit u = true} :=
    fun ⟨u, hu, hxu⟩ =>
      let h := hStep u hu hxu
      ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.2⟩
  let g : Nat → {u : Nat // u < nV ∧ x.testBit u = true} :=
    Nat.rec ⟨u0, hu0, hx0⟩ (fun _ cur => f cur)
  refine ⟨fun i => (g i).1, rfl, fun i => ⟨(g i).2.1, (g i).2.2, ?_⟩⟩
  exact (Classical.choose_spec (hStep (g i).1 (g i).2.1 (g i).2.2)).2.1

theorem win_of_steps {M : List (List ℕ)} {a b : Nat}
    (has : a.testBit sV = true) (hbt : b.testBit tV = true) (hdisj : (a &&& b) = 0)
    (hA : ∀ u < nV, a.testBit u = true → ∃ w, w < nV ∧ w ∈ M.getD u [] ∧ a.testBit w = true)
    (hB : ∀ u < nV, b.testBit u = true → ∃ w, w < nV ∧ w ∈ M.getD u [] ∧ b.testBit w = true) :
    ∃ p q : ℕ → ℕ, p 0 = sV ∧ q 0 = tV ∧
      (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨p, hp0, hp⟩ := walk_of_step hA sV hCheckParts.1 has
  obtain ⟨q, hq0, hq⟩ := walk_of_step hB tV hCheckParts.2.1 hbt
  refine ⟨p, q, hp0, hq0, fun i => ⟨(hp i).2.2, (hq i).2.2⟩, fun i j heq => ?_⟩
  have h1 : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (hp i).2.1, heq, (hq j).2.1]; rfl
  rw [hdisj, Nat.zero_testBit] at h1
  exact Bool.false_ne_true h1

theorem step_of_closedU {M : List (List ℕ)} {extra : Nat → Nat} {dom x u : Nat}
    (hBase : ∀ u < nV, ∀ w < nV, (baseRow u).testBit w = true → w ∈ M.getD u [])
    (hExM : ∀ v < nV, isDefMask.testBit v = true → extra v < nV ∧ extra v ∈ M.getD v [])
    (hDom : ∀ v < nV, isDefMask.testBit v = true → dom.testBit (v * nV + extra v) = true)
    (hu : u < nV) (hxu : x.testBit u = true) (hc : closedU dom x u = true) :
    ∃ w, w < nV ∧ w ∈ M.getD u [] ∧ x.testBit w = true := by
  unfold closedU at hc
  rw [hxu] at hc
  rcases Bool.or_eq_true_iff.mp hc with h1 | h2
  · rw [Bool.not_true, Bool.false_or] at h1
    obtain ⟨w, hw, hbw, hxw⟩ := exists_bit_base u x (bne_iff_ne.mp h1)
    exact ⟨w, hw, hBase u hu w hw hbw, hxw⟩
  · rcases Bool.and_eq_true_iff.mp h2 with ⟨hdef, hsub⟩
    obtain ⟨hexlt, hexM⟩ := hExM u hu hdef
    have hbit : (getDom dom u).testBit (extra u) = true := by
      rw [testBit_getDom dom u (extra u) hexlt]
      exact hDom u hu hdef
    have hbit2 : (getDom dom u &&& x).testBit (extra u) = true := by
      rw [beq_iff_eq.mp hsub]; exact hbit
    rw [Nat.testBit_and, hbit, Bool.true_and] at hbit2
    exact ⟨extra u, hexlt, hexM, hbit2⟩

theorem dom_restrict_sub {extra : Nat → Nat} {dom v mask : Nat}
    (hExLt : ∀ u < nV, isDefMask.testBit u = true → extra u < nV)
    (hDom : ∀ u < nV, isDefMask.testBit u = true → dom.testBit (u * nV + extra u) = true)
    (hkv : mask.testBit (extra v) = true) :
    ∀ u < nV, isDefMask.testBit u = true → (restrictDom dom v mask).testBit (u * nV + extra u) = true := by
  intro u hu hdu
  rw [testBit_restrictDom dom v mask u (extra u) (hExLt u hu hdu)]
  by_cases huv : u = v
  · rw [ite_eq_left_iff.mpr (fun h => absurd huv h), hDom u hu hdu, huv, hkv]; rfl
  · rw [ite_eq_right_iff.mpr (fun h => absurd h huv)]; exact hDom u hu hdu

theorem sound {M : List (List ℕ)} {extra : Nat → Nat}
    (hBase : ∀ u < nV, ∀ w < nV, (baseRow u).testBit w = true → w ∈ M.getD u [])
    (hExM : ∀ v < nV, isDefMask.testBit v = true → extra v < nV ∧ extra v ∈ M.getD v [])
    (dom : Nat) (tr : PTree)
    (hDom : ∀ v < nV, isDefMask.testBit v = true → dom.testBit (v * nV + extra v) = true)
    (hc : check dom tr = true) :
    ∃ p q : ℕ → ℕ, p 0 = sV ∧ q 0 = tV ∧
      (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have hExLt : ∀ u < nV, isDefMask.testBit u = true → extra u < nV :=
    fun u hu hd => (hExM u hu hd).1
  induction tr generalizing dom with
  | win a b =>
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hcb⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hca⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hdisj⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨has, hbt⟩
    exact win_of_steps has hbt (beq_iff_eq.mp hdisj)
      (fun u hu hxu => step_of_closedU hBase hExM hDom hu hxu (allBelow_true hca u hu))
      (fun u hu hxu => step_of_closedU hBase hExM hDom hu hxu (allBelow_true hcb u hu))
  | abs v =>
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hzero⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hv, hdef⟩
    have hv' := of_decide_eq_true hv
    have h1 : (getDom dom v).testBit (extra v) = true := by
      rw [testBit_getDom dom v (extra v) (hExLt v hv' hdef)]; exact hDom v hv' hdef
    rw [beq_iff_eq.mp hzero, Nat.zero_testBit] at h1
    exact absurd h1 Bool.false_ne_true
  | shr v a b k ih =>
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hbranch⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hdisj⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hbt⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, has⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hv, hdef⟩
    have hv' := of_decide_eq_true hv
    have hdisj' := beq_iff_eq.mp hdisj
    obtain ⟨hexlt, hexM⟩ := hExM v hv' hdef
    cases hav : a.testBit v
    · rw [hav] at hbranch
      rcases Bool.and_eq_true_iff.mp hbranch with ⟨hbranch, hck⟩
      rcases Bool.and_eq_true_iff.mp hbranch with ⟨hbranch, hceb⟩
      rcases Bool.and_eq_true_iff.mp hbranch with ⟨_, hca⟩
      cases hbx : b.testBit (extra v)
      · apply ih (restrictDom dom v (allMask ^^^ (b &&& allMask))) _ hck
        exact dom_restrict_sub hExLt hDom (by
          rw [Nat.testBit_xor, Nat.testBit_and, testBit_allMask, decide_eq_true hexlt, hbx]; rfl)
      · refine win_of_steps has hbt hdisj'
          (fun u hu hxu => step_of_closedU hBase hExM hDom hu hxu (allBelow_true hca u hu)) ?_
        intro u hu hxu
        by_cases huv : u = v
        · rw [huv]; exact ⟨extra v, hexlt, hexM, hbx⟩
        · rcases Bool.or_eq_true_iff.mp (allBelow_true hceb u hu) with heq | hcu
          · exact absurd (beq_iff_eq.mp heq) huv
          · exact step_of_closedU hBase hExM hDom hu hxu hcu
    · rw [hav] at hbranch
      rcases Bool.and_eq_true_iff.mp hbranch with ⟨hbranch, hck⟩
      rcases Bool.and_eq_true_iff.mp hbranch with ⟨hcea, hcb⟩
      cases hax : a.testBit (extra v)
      · apply ih (restrictDom dom v (allMask ^^^ (a &&& allMask))) _ hck
        exact dom_restrict_sub hExLt hDom (by
          rw [Nat.testBit_xor, Nat.testBit_and, testBit_allMask, decide_eq_true hexlt, hax]; rfl)
      · refine win_of_steps has hbt hdisj' ?_
          (fun u hu hxu => step_of_closedU hBase hExM hDom hu hxu (allBelow_true hcb u hu))
        intro u hu hxu
        by_cases huv : u = v
        · rw [huv]; exact ⟨extra v, hexlt, hexM, hax⟩
        · rcases Bool.or_eq_true_iff.mp (allBelow_true hcea u hu) with heq | hcu
          · exact absurd (beq_iff_eq.mp heq) huv
          · exact step_of_closedU hBase hExM hDom hu hxu hcu
  | spl v m l r ihl ihr =>
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hcr⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hcl⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hv, hdef⟩
    have hv' := of_decide_eq_true hv
    have hexlt := hExLt v hv' hdef
    cases hmx : m.testBit (extra v)
    · apply ihr (restrictDom dom v (allMask ^^^ (m &&& allMask))) _ hcr
      exact dom_restrict_sub hExLt hDom (by
        rw [Nat.testBit_xor, Nat.testBit_and, testBit_allMask, decide_eq_true hexlt, hmx]; rfl)
    · apply ihl (restrictDom dom v (m &&& allMask)) _ hcl
      exact dom_restrict_sub hExLt hDom (by
        rw [Nat.testBit_and, testBit_allMask, decide_eq_true hexlt, hmx]; rfl)

theorem main (M : List (List ℕ)) (_hLen : M.length = nV)
    (hM : ∀ v : ℕ, v < nV →
      (∀ w ∈ N_adj.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < nV ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card) :
    ∃ p q : ℕ → ℕ, p 0 = sV ∧ q 0 = tV ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have hBaseM : ∀ u < nV, ∀ w < nV, (baseRow u).testBit w = true → w ∈ M.getD u [] := by
    intro u hu w hw hbw
    have h1 := allBelow_true (allBelow_true hCheckParts.2.2.2.1 u hu) w hw
    rw [hbw, Bool.not_true, Bool.false_or] at h1
    exact (hM u hu).1 w (List.mem_of_elem_eq_true h1)
  have hEx : ∀ v < nV, isDefMask.testBit v = true →
      ∃ w, w < nV ∧ w ∈ M.getD v [] ∧ initDom.testBit (v * nV + w) = true := by
    intro v hv hdef
    have hlen : (N_adj.getD v []).length < 3 := by
      have h1 := allBelow_true hCheckParts.2.2.2.2.1 v hv
      rw [hdef, Bool.not_true, Bool.false_or] at h1
      exact of_decide_eq_true h1
    have hcard : (N_adj.getD v []).toFinset.card < 3 :=
      Nat.lt_of_le_of_lt (List.toFinset_card_le _) hlen
    have hnot : ¬ ((M.getD v []).toFinset ⊆ (N_adj.getD v []).toFinset) := by
      intro hsub
      exact Nat.not_lt.mpr (Nat.le_trans (hM v hv).2.2 (Finset.card_le_card hsub)) hcard
    have hexw : ∃ w, w ∈ (M.getD v []).toFinset ∧ w ∉ (N_adj.getD v []).toFinset := by
      by_contra hall
      apply hnot
      intro w hw
      by_contra hnw
      exact hall ⟨w, hw, hnw⟩
    obtain ⟨w, hwM, hwN⟩ := hexw
    rw [List.mem_toFinset] at hwM hwN
    obtain ⟨hwlt, hwne⟩ := (hM v hv).2.1 w hwM
    have hi := allBelow_true hCheckParts.2.2.2.2.2.1 v hv
    rw [hdef, Bool.not_true, Bool.false_or] at hi
    have hi2 := allBelow_true hi w hwlt
    have hne_b : (w == v) = false := beq_false_of_ne hwne
    have hel_b : (N_adj.getD v []).elem w = false := by
      cases hel : (N_adj.getD v []).elem w
      · rfl
      · exact absurd (List.mem_of_elem_eq_true hel) hwN
    rw [hne_b, hel_b, Bool.false_or, Bool.false_or, testBit_getDom initDom v w hwlt] at hi2
    exact ⟨w, hwlt, hwM, hi2⟩
  let extra : Nat → Nat := fun v =>
    if h : v < nV ∧ isDefMask.testBit v = true then Classical.choose (hEx v h.1 h.2) else 0
  have hExSpec : ∀ v < nV, isDefMask.testBit v = true →
      extra v < nV ∧ extra v ∈ M.getD v [] ∧ initDom.testBit (v * nV + extra v) = true := by
    intro v hv hdef
    have hsp := Classical.choose_spec (hEx v hv hdef)
    have heq : extra v = Classical.choose (hEx v hv hdef) := by
      dsimp only [extra]; split
      · rfl
      · exact absurd (And.intro hv hdef) ‹_›
    rw [heq]; exact hsp
  exact sound hBaseM (fun v hv hd => ⟨(hExSpec v hv hd).1, (hExSpec v hv hd).2.1⟩)
    initDom proofTree (fun v hv hd => (hExSpec v hv hd).2.2) hCheckParts.2.2.2.2.2.2

end PEqualNP.Outside.L_lib_30837_aux

theorem PEqualNP.Outside.L_lib_30837 : let N : List (List ℕ) := [[1, 5], [2, 8], [3, 11], [4, 12], [0, 15], [1, 6], [2, 7], [1, 2], [2, 9], [3, 10], [2, 3], [3, 4], [4, 13], [0, 14], [0, 4], [0, 16], [1, 17], [0, 18], [1, 19], [0, 20], [0, 1]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro _ M hLen hM
  exact PEqualNP.Outside.L_lib_30837_aux.main M hLen hM
