import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30427

def NN : List (List ℕ) := [[7, 8], [2, 3], [3, 4], [4, 9], [5, 10], [6, 11], [0, 12], [1, 2, 8], [1, 2], [4, 5], [5, 6], [0, 6], [0, 1]]

def needy : List ℕ := [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]

def opts (v : ℕ) : List ℕ := (List.range 13).filter (fun w => decide (w ≠ v) && !((NN.getD v []).contains w))

inductive Nd where
  | leaf : ℕ → Nd
  | node : ℕ → List (List ℕ × ℕ) → Nd

def pairs : List (List ℕ × List ℕ) := [([1, 3, 4, 6, 9, 10, 12], [0, 2, 5, 7, 11]), ([1, 3, 8, 12], [0, 2, 4, 6, 7, 10]), ([1, 3, 5, 8, 9, 12], [0, 2, 4, 6, 7, 10, 11]), ([1, 3, 6, 9, 12], [0, 2, 4, 5, 7, 11]), ([1, 3, 5, 8, 9, 11, 12], [0, 2, 4, 6, 7, 10]), ([3, 4, 6, 9, 10, 11], [0, 1, 2, 7, 12]), ([1, 3, 4, 9, 12], [0, 2, 6, 7]), ([1, 3, 4, 6, 9, 10, 12], [0, 2, 5, 7, 8, 11]), ([1, 3, 4, 6, 10, 12], [0, 2, 5, 7, 9, 11]), ([1, 3, 4, 8, 12], [0, 2, 5, 6, 7, 10]), ([1, 3, 5, 6, 8, 9, 12], [0, 2, 4, 7, 11]), ([3, 5, 6, 9, 11], [0, 1, 7]), ([0, 1, 3, 5, 8, 9, 11], [2, 4, 6, 7, 10]), ([1, 3, 5, 6, 9], [0, 7, 8, 12]), ([2, 3, 4, 6, 8, 10], [0, 1, 7]), ([0, 3, 5, 8, 9, 11], [1, 2, 4, 6, 7, 10, 12]), ([0, 3, 4, 5, 8, 9, 11], [1, 2, 6, 7, 12]), ([1, 3, 4, 6, 9, 12], [0, 2, 5, 7, 10, 11]), ([1, 3, 4, 8], [0, 2, 7, 12]), ([1, 3, 4, 8, 9], [0, 2, 7, 12]), ([1, 3, 4, 6, 8, 9, 10], [0, 2, 7, 12]), ([1, 3, 4, 9, 10, 12], [0, 6, 7, 8]), ([1, 3, 4, 6, 9, 12], [0, 5, 7, 8, 10, 11]), ([1, 3, 5, 6, 9, 12], [0, 2, 4, 7, 8, 11]), ([1, 3, 5, 6, 9, 12], [0, 2, 4, 7, 10]), ([1, 3, 5, 6, 9, 12], [0, 2, 4, 7, 8, 10]), ([1, 3, 5, 6, 9, 12], [0, 2, 4, 7, 10, 11]), ([0, 2, 3, 5, 8, 9, 11], [1, 4, 6, 7, 10, 12]), ([0, 2, 3, 8], [1, 5, 6, 7, 12]), ([0, 1, 3, 5, 8, 9], [2, 4, 6, 7, 10, 11]), ([1, 3, 4, 6, 10, 11], [0, 7, 8, 12]), ([2, 3, 4, 6, 8, 9, 10], [0, 1, 5, 7, 11]), ([2, 3, 5, 9], [1, 4, 6, 7, 8, 10, 12]), ([0, 1, 3, 5, 9, 11, 12], [2, 4, 6, 7, 8, 10]), ([0, 1, 3, 5, 8, 9, 11], [2, 4, 6, 7, 10, 12]), ([0, 2, 3, 4, 6, 9, 10], [1, 7, 8, 12]), ([0, 2, 3, 5, 8, 11], [1, 4, 6, 7, 9, 10, 12]), ([1, 3, 6, 8, 12], [0, 2, 4, 5, 7, 10, 11]), ([2, 3, 4, 6, 8, 10], [0, 1, 5, 7, 9, 11, 12])]

def nodes : List Nd := [
  Nd.node 6 [([1], 1), ([2], 130), ([3], 131), ([4, 10], 187), ([5], 188), ([7], 459), ([8], 460), ([9], 542), ([11], 615)],
  Nd.node 2 [([0], 2), ([1], 3), ([5], 58), ([6], 59), ([7], 120), ([8], 121), ([9], 122), ([10], 123), ([11], 128), ([12], 129)],
  Nd.leaf 0,
  Nd.node 8 [([0], 4), ([3, 9], 5), ([4], 6), ([5, 11], 7), ([6], 8), ([7], 36), ([10], 37), ([12], 57)],
  Nd.leaf 13,
  Nd.leaf 15,
  Nd.leaf 16,
  Nd.leaf 15,
  Nd.node 1 [([0, 11], 9), ([4, 10], 15), ([5], 16), ([6], 22), ([7, 12], 23), ([8], 24), ([9], 30)],
  Nd.node 10 [([0, 2, 7], 10), ([1, 3, 9, 12], 11), ([4], 12), ([8], 13), ([11], 14)],
  Nd.leaf 24,
  Nd.leaf 21,
  Nd.leaf 21,
  Nd.leaf 25,
  Nd.leaf 26,
  Nd.leaf 27,
  Nd.node 10 [([0, 2, 7], 17), ([1, 3, 9, 12], 18), ([4], 19), ([8], 20), ([11], 21)],
  Nd.leaf 24,
  Nd.leaf 21,
  Nd.leaf 21,
  Nd.leaf 25,
  Nd.leaf 26,
  Nd.leaf 27,
  Nd.leaf 27,
  Nd.node 10 [([0, 2, 7], 25), ([1, 3, 9, 12], 26), ([4], 27), ([8], 28), ([11], 29)],
  Nd.leaf 24,
  Nd.leaf 21,
  Nd.leaf 21,
  Nd.leaf 25,
  Nd.leaf 26,
  Nd.node 10 [([0, 2, 7], 31), ([1, 3, 9, 12], 32), ([4], 33), ([8], 34), ([11], 35)],
  Nd.leaf 24,
  Nd.leaf 21,
  Nd.leaf 21,
  Nd.leaf 25,
  Nd.leaf 26,
  Nd.leaf 13,
  Nd.node 1 [([0, 11], 38), ([4, 10], 42), ([5], 43), ([6], 47), ([7, 12], 48), ([8], 49), ([9], 53)],
  Nd.node 4 [([0, 2, 7, 11], 39), ([1, 3, 6, 9, 12], 40), ([8], 41)],
  Nd.leaf 10,
  Nd.leaf 22,
  Nd.leaf 23,
  Nd.leaf 27,
  Nd.node 4 [([0, 2, 7, 11], 44), ([1, 3, 6, 9, 12], 45), ([8], 46)],
  Nd.leaf 10,
  Nd.leaf 22,
  Nd.leaf 23,
  Nd.leaf 27,
  Nd.leaf 27,
  Nd.node 4 [([0, 2, 7, 11], 50), ([1, 3, 6, 9, 12], 51), ([8], 52)],
  Nd.leaf 10,
  Nd.leaf 22,
  Nd.leaf 23,
  Nd.node 4 [([0, 2, 7, 11], 54), ([1, 3, 6, 9, 12], 55), ([8], 56)],
  Nd.leaf 10,
  Nd.leaf 22,
  Nd.leaf 23,
  Nd.leaf 13,
  Nd.leaf 0,
  Nd.node 8 [([0], 60), ([3, 9], 61), ([4], 62), ([5, 11], 63), ([6], 64), ([7], 112), ([10], 113), ([12], 119)],
  Nd.leaf 13,
  Nd.leaf 15,
  Nd.leaf 16,
  Nd.leaf 15,
  Nd.node 1 [([0, 11], 65), ([4, 10], 76), ([5], 77), ([6], 88), ([7, 12], 89), ([8], 90), ([9], 101)],
  Nd.node 4 [([0, 2, 7, 11], 66), ([1, 3, 12], 67), ([6], 68), ([8], 74), ([9], 75)],
  Nd.leaf 10,
  Nd.leaf 6,
  Nd.node 10 [([0, 2, 7], 69), ([1, 3, 9, 12], 70), ([4], 71), ([8], 72), ([11], 73)],
  Nd.leaf 24,
  Nd.leaf 21,
  Nd.leaf 21,
  Nd.leaf 25,
  Nd.leaf 26,
  Nd.leaf 9,
  Nd.leaf 6,
  Nd.leaf 27,
  Nd.node 4 [([0, 2, 7, 11], 78), ([1, 3, 12], 79), ([6], 80), ([8], 86), ([9], 87)],
  Nd.leaf 10,
  Nd.leaf 6,
  Nd.node 10 [([0, 2, 7], 81), ([1, 3, 9, 12], 82), ([4], 83), ([8], 84), ([11], 85)],
  Nd.leaf 24,
  Nd.leaf 21,
  Nd.leaf 21,
  Nd.leaf 25,
  Nd.leaf 26,
  Nd.leaf 9,
  Nd.leaf 6,
  Nd.leaf 27,
  Nd.leaf 27,
  Nd.node 4 [([0, 2, 7, 11], 91), ([1, 3, 12], 92), ([6], 93), ([8], 99), ([9], 100)],
  Nd.leaf 10,
  Nd.leaf 6,
  Nd.node 10 [([0, 2, 7], 94), ([1, 3, 9, 12], 95), ([4], 96), ([8], 97), ([11], 98)],
  Nd.leaf 24,
  Nd.leaf 21,
  Nd.leaf 21,
  Nd.leaf 25,
  Nd.leaf 26,
  Nd.leaf 9,
  Nd.leaf 6,
  Nd.node 4 [([0, 2, 7, 11], 102), ([1, 3, 12], 103), ([6], 104), ([8], 110), ([9], 111)],
  Nd.leaf 10,
  Nd.leaf 6,
  Nd.node 10 [([0, 2, 7], 105), ([1, 3, 9, 12], 106), ([4], 107), ([8], 108), ([11], 109)],
  Nd.leaf 24,
  Nd.leaf 21,
  Nd.leaf 21,
  Nd.leaf 25,
  Nd.leaf 26,
  Nd.leaf 9,
  Nd.leaf 6,
  Nd.leaf 13,
  Nd.node 4 [([0, 2, 7, 11], 114), ([1, 3, 12], 115), ([6], 116), ([8], 117), ([9], 118)],
  Nd.leaf 10,
  Nd.leaf 6,
  Nd.leaf 22,
  Nd.leaf 9,
  Nd.leaf 6,
  Nd.leaf 13,
  Nd.leaf 0,
  Nd.leaf 7,
  Nd.leaf 8,
  Nd.node 4 [([0, 2, 7, 11], 124), ([1, 3, 12], 125), ([6, 9], 126), ([8], 127)],
  Nd.leaf 10,
  Nd.leaf 9,
  Nd.leaf 17,
  Nd.leaf 9,
  Nd.leaf 0,
  Nd.leaf 20,
  Nd.leaf 12,
  Nd.node 2 [([0], 132), ([1], 133), ([5], 134), ([6], 135), ([7], 168), ([8], 169), ([9], 170), ([10], 171), ([11], 185), ([12], 186)],
  Nd.leaf 0,
  Nd.leaf 5,
  Nd.leaf 0,
  Nd.node 1 [([0], 136), ([4, 10], 137), ([5], 138), ([6], 139), ([7], 140), ([8], 141), ([9], 165), ([11], 166), ([12], 167)],
  Nd.leaf 11,
  Nd.leaf 27,
  Nd.leaf 31,
  Nd.leaf 27,
  Nd.leaf 11,
  Nd.node 8 [([0], 142), ([3, 9], 143), ([4], 144), ([5, 11], 145), ([6], 146), ([7], 157), ([10], 158), ([12], 164)],
  Nd.leaf 13,
  Nd.leaf 15,
  Nd.leaf 16,
  Nd.leaf 15,
  Nd.node 4 [([0, 2, 7, 11], 147), ([1, 3, 12], 148), ([6], 149), ([8], 155), ([9], 156)],
  Nd.leaf 10,
  Nd.leaf 6,
  Nd.node 10 [([0, 2, 7], 150), ([1, 3, 9, 12], 151), ([4], 152), ([8], 153), ([11], 154)],
  Nd.leaf 24,
  Nd.leaf 21,
  Nd.leaf 21,
  Nd.leaf 25,
  Nd.leaf 26,
  Nd.leaf 9,
  Nd.leaf 6,
  Nd.leaf 13,
  Nd.node 4 [([0, 2, 7, 11], 159), ([1, 3, 12], 160), ([6], 161), ([8], 162), ([9], 163)],
  Nd.leaf 10,
  Nd.leaf 6,
  Nd.leaf 22,
  Nd.leaf 9,
  Nd.leaf 6,
  Nd.leaf 13,
  Nd.leaf 38,
  Nd.leaf 31,
  Nd.leaf 27,
  Nd.leaf 0,
  Nd.leaf 7,
  Nd.leaf 8,
  Nd.node 1 [([0], 172), ([4, 10], 173), ([5], 174), ([6], 175), ([7], 176), ([8], 177), ([9], 182), ([11], 183), ([12], 184)],
  Nd.leaf 11,
  Nd.leaf 27,
  Nd.leaf 31,
  Nd.leaf 27,
  Nd.leaf 11,
  Nd.node 4 [([0, 2, 7, 11], 178), ([1, 3, 12], 179), ([6, 9], 180), ([8], 181)],
  Nd.leaf 10,
  Nd.leaf 9,
  Nd.leaf 17,
  Nd.leaf 9,
  Nd.leaf 38,
  Nd.leaf 31,
  Nd.leaf 27,
  Nd.leaf 0,
  Nd.leaf 5,
  Nd.leaf 12,
  Nd.node 2 [([0], 189), ([1], 190), ([5], 264), ([6], 265), ([7], 347), ([8], 348), ([9], 349), ([10], 350), ([11], 376), ([12], 377)],
  Nd.leaf 0,
  Nd.node 1 [([0], 191), ([4, 10], 192), ([5], 193), ([6], 210), ([7], 211), ([8], 212), ([9], 229), ([11], 246), ([12], 263)],
  Nd.leaf 11,
  Nd.leaf 27,
  Nd.node 8 [([0], 194), ([3, 9], 195), ([4], 196), ([5, 11], 197), ([6], 198), ([7], 204), ([10], 205), ([12], 209)],
  Nd.leaf 13,
  Nd.leaf 15,
  Nd.leaf 16,
  Nd.leaf 15,
  Nd.node 10 [([0, 2, 7], 199), ([1, 3, 9, 12], 200), ([4], 201), ([8], 202), ([11], 203)],
  Nd.leaf 24,
  Nd.leaf 21,
  Nd.leaf 21,
  Nd.leaf 25,
  Nd.leaf 26,
  Nd.leaf 13,
  Nd.node 4 [([0, 2, 7, 11], 206), ([1, 3, 6, 9, 12], 207), ([8], 208)],
  Nd.leaf 10,
  Nd.leaf 22,
  Nd.leaf 23,
  Nd.leaf 13,
  Nd.leaf 27,
  Nd.leaf 11,
  Nd.node 8 [([0], 213), ([3, 9], 214), ([4], 215), ([5, 11], 216), ([6], 217), ([7], 223), ([10], 224), ([12], 228)],
  Nd.leaf 13,
  Nd.leaf 15,
  Nd.leaf 16,
  Nd.leaf 15,
  Nd.node 10 [([0, 2, 7], 218), ([1, 3, 9, 12], 219), ([4], 220), ([8], 221), ([11], 222)],
  Nd.leaf 24,
  Nd.leaf 21,
  Nd.leaf 21,
  Nd.leaf 25,
  Nd.leaf 26,
  Nd.leaf 13,
  Nd.node 4 [([0, 2, 7, 11], 225), ([1, 3, 6, 9, 12], 226), ([8], 227)],
  Nd.leaf 10,
  Nd.leaf 22,
  Nd.leaf 23,
  Nd.leaf 13,
  Nd.node 8 [([0], 230), ([3, 9], 231), ([4], 232), ([5, 11], 233), ([6], 234), ([7], 240), ([10], 241), ([12], 245)],
  Nd.leaf 13,
  Nd.leaf 15,
  Nd.leaf 16,
  Nd.leaf 15,
  Nd.node 10 [([0, 2, 7], 235), ([1, 3, 9, 12], 236), ([4], 237), ([8], 238), ([11], 239)],
  Nd.leaf 24,
  Nd.leaf 21,
  Nd.leaf 21,
  Nd.leaf 25,
  Nd.leaf 26,
  Nd.leaf 13,
  Nd.node 4 [([0, 2, 7, 11], 242), ([1, 3, 6, 9, 12], 243), ([8], 244)],
  Nd.leaf 10,
  Nd.leaf 22,
  Nd.leaf 23,
  Nd.leaf 13,
  Nd.node 8 [([0], 247), ([3, 9], 248), ([4], 249), ([5, 11], 250), ([6], 251), ([7], 257), ([10], 258), ([12], 262)],
  Nd.leaf 13,
  Nd.leaf 15,
  Nd.leaf 16,
  Nd.leaf 15,
  Nd.node 10 [([0, 2, 7], 252), ([1, 3, 9, 12], 253), ([4], 254), ([8], 255), ([11], 256)],
  Nd.leaf 24,
  Nd.leaf 21,
  Nd.leaf 21,
  Nd.leaf 25,
  Nd.leaf 26,
  Nd.leaf 13,
  Nd.node 4 [([0, 2, 7, 11], 259), ([1, 3, 6, 9, 12], 260), ([8], 261)],
  Nd.leaf 10,
  Nd.leaf 22,
  Nd.leaf 23,
  Nd.leaf 13,
  Nd.leaf 27,
  Nd.leaf 0,
  Nd.node 1 [([0], 266), ([4, 10], 267), ([5], 268), ([6], 287), ([7], 288), ([8], 289), ([9], 308), ([11], 327), ([12], 346)],
  Nd.leaf 11,
  Nd.leaf 27,
  Nd.node 4 [([0, 2, 7, 11], 269), ([1, 3, 12], 270), ([6], 271), ([8], 285), ([9], 286)],
  Nd.leaf 10,
  Nd.leaf 6,
  Nd.node 8 [([0], 272), ([3, 9], 273), ([4], 274), ([5, 11], 275), ([6], 276), ([7], 282), ([10], 283), ([12], 284)],
  Nd.leaf 13,
  Nd.leaf 15,
  Nd.leaf 16,
  Nd.leaf 15,
  Nd.node 10 [([0, 2, 7], 277), ([1, 3, 9, 12], 278), ([4], 279), ([8], 280), ([11], 281)],
  Nd.leaf 24,
  Nd.leaf 21,
  Nd.leaf 21,
  Nd.leaf 25,
  Nd.leaf 26,
  Nd.leaf 13,
  Nd.leaf 22,
  Nd.leaf 13,
  Nd.leaf 9,
  Nd.leaf 6,
  Nd.leaf 27,
  Nd.leaf 11,
  Nd.node 4 [([0, 2, 7, 11], 290), ([1, 3, 12], 291), ([6], 292), ([8], 306), ([9], 307)],
  Nd.leaf 10,
  Nd.leaf 6,
  Nd.node 8 [([0], 293), ([3, 9], 294), ([4], 295), ([5, 11], 296), ([6], 297), ([7], 303), ([10], 304), ([12], 305)],
  Nd.leaf 13,
  Nd.leaf 15,
  Nd.leaf 16,
  Nd.leaf 15,
  Nd.node 10 [([0, 2, 7], 298), ([1, 3, 9, 12], 299), ([4], 300), ([8], 301), ([11], 302)],
  Nd.leaf 24,
  Nd.leaf 21,
  Nd.leaf 21,
  Nd.leaf 25,
  Nd.leaf 26,
  Nd.leaf 13,
  Nd.leaf 22,
  Nd.leaf 13,
  Nd.leaf 9,
  Nd.leaf 6,
  Nd.node 4 [([0, 2, 7, 11], 309), ([1, 3, 12], 310), ([6], 311), ([8], 325), ([9], 326)],
  Nd.leaf 10,
  Nd.leaf 6,
  Nd.node 8 [([0], 312), ([3, 9], 313), ([4], 314), ([5, 11], 315), ([6], 316), ([7], 322), ([10], 323), ([12], 324)],
  Nd.leaf 13,
  Nd.leaf 15,
  Nd.leaf 16,
  Nd.leaf 15,
  Nd.node 10 [([0, 2, 7], 317), ([1, 3, 9, 12], 318), ([4], 319), ([8], 320), ([11], 321)],
  Nd.leaf 24,
  Nd.leaf 21,
  Nd.leaf 21,
  Nd.leaf 25,
  Nd.leaf 26,
  Nd.leaf 13,
  Nd.leaf 22,
  Nd.leaf 13,
  Nd.leaf 9,
  Nd.leaf 6,
  Nd.node 4 [([0, 2, 7, 11], 328), ([1, 3, 12], 329), ([6], 330), ([8], 344), ([9], 345)],
  Nd.leaf 10,
  Nd.leaf 6,
  Nd.node 8 [([0], 331), ([3, 9], 332), ([4], 333), ([5, 11], 334), ([6], 335), ([7], 341), ([10], 342), ([12], 343)],
  Nd.leaf 13,
  Nd.leaf 15,
  Nd.leaf 16,
  Nd.leaf 15,
  Nd.node 10 [([0, 2, 7], 336), ([1, 3, 9, 12], 337), ([4], 338), ([8], 339), ([11], 340)],
  Nd.leaf 24,
  Nd.leaf 21,
  Nd.leaf 21,
  Nd.leaf 25,
  Nd.leaf 26,
  Nd.leaf 13,
  Nd.leaf 22,
  Nd.leaf 13,
  Nd.leaf 9,
  Nd.leaf 6,
  Nd.leaf 27,
  Nd.leaf 0,
  Nd.leaf 7,
  Nd.leaf 8,
  Nd.node 1 [([0], 351), ([4, 10], 352), ([5], 353), ([6], 358), ([7], 359), ([8], 360), ([9], 365), ([11], 370), ([12], 375)],
  Nd.leaf 11,
  Nd.leaf 27,
  Nd.node 4 [([0, 2, 7, 11], 354), ([1, 3, 12], 355), ([6, 9], 356), ([8], 357)],
  Nd.leaf 10,
  Nd.leaf 9,
  Nd.leaf 17,
  Nd.leaf 9,
  Nd.leaf 27,
  Nd.leaf 11,
  Nd.node 4 [([0, 2, 7, 11], 361), ([1, 3, 12], 362), ([6, 9], 363), ([8], 364)],
  Nd.leaf 10,
  Nd.leaf 9,
  Nd.leaf 17,
  Nd.leaf 9,
  Nd.node 4 [([0, 2, 7, 11], 366), ([1, 3, 12], 367), ([6, 9], 368), ([8], 369)],
  Nd.leaf 10,
  Nd.leaf 9,
  Nd.leaf 17,
  Nd.leaf 9,
  Nd.node 4 [([0, 2, 7, 11], 371), ([1, 3, 12], 372), ([6, 9], 373), ([8], 374)],
  Nd.leaf 10,
  Nd.leaf 9,
  Nd.leaf 17,
  Nd.leaf 9,
  Nd.leaf 27,
  Nd.leaf 0,
  Nd.node 1 [([0], 378), ([4, 10], 379), ([5], 380), ([6], 399), ([7], 400), ([8], 401), ([9], 420), ([11], 439), ([12], 458)],
  Nd.leaf 11,
  Nd.leaf 27,
  Nd.node 4 [([0, 2, 7, 11], 381), ([1, 3], 382), ([6, 12], 383), ([8], 397), ([9], 398)],
  Nd.leaf 10,
  Nd.leaf 18,
  Nd.node 8 [([0], 384), ([3, 9], 385), ([4], 386), ([5, 11], 387), ([6], 388), ([7], 394), ([10], 395), ([12], 396)],
  Nd.leaf 13,
  Nd.leaf 15,
  Nd.leaf 16,
  Nd.leaf 15,
  Nd.node 10 [([0, 2, 7], 389), ([1, 3, 9, 12], 390), ([4], 391), ([8], 392), ([11], 393)],
  Nd.leaf 24,
  Nd.leaf 21,
  Nd.leaf 21,
  Nd.leaf 25,
  Nd.leaf 26,
  Nd.leaf 13,
  Nd.leaf 22,
  Nd.leaf 13,
  Nd.leaf 18,
  Nd.leaf 19,
  Nd.leaf 27,
  Nd.leaf 11,
  Nd.node 4 [([0, 2, 7, 11], 402), ([1, 3], 403), ([6, 12], 404), ([8], 418), ([9], 419)],
  Nd.leaf 10,
  Nd.leaf 18,
  Nd.node 8 [([0], 405), ([3, 9], 406), ([4], 407), ([5, 11], 408), ([6], 409), ([7], 415), ([10], 416), ([12], 417)],
  Nd.leaf 13,
  Nd.leaf 15,
  Nd.leaf 16,
  Nd.leaf 15,
  Nd.node 10 [([0, 2, 7], 410), ([1, 3, 9, 12], 411), ([4], 412), ([8], 413), ([11], 414)],
  Nd.leaf 24,
  Nd.leaf 21,
  Nd.leaf 21,
  Nd.leaf 25,
  Nd.leaf 26,
  Nd.leaf 13,
  Nd.leaf 22,
  Nd.leaf 13,
  Nd.leaf 18,
  Nd.leaf 19,
  Nd.node 4 [([0, 2, 7, 11], 421), ([1, 3], 422), ([6, 12], 423), ([8], 437), ([9], 438)],
  Nd.leaf 10,
  Nd.leaf 18,
  Nd.node 8 [([0], 424), ([3, 9], 425), ([4], 426), ([5, 11], 427), ([6], 428), ([7], 434), ([10], 435), ([12], 436)],
  Nd.leaf 13,
  Nd.leaf 15,
  Nd.leaf 16,
  Nd.leaf 15,
  Nd.node 10 [([0, 2, 7], 429), ([1, 3, 9, 12], 430), ([4], 431), ([8], 432), ([11], 433)],
  Nd.leaf 24,
  Nd.leaf 21,
  Nd.leaf 21,
  Nd.leaf 25,
  Nd.leaf 26,
  Nd.leaf 13,
  Nd.leaf 22,
  Nd.leaf 13,
  Nd.leaf 18,
  Nd.leaf 19,
  Nd.node 4 [([0, 2, 7, 11], 440), ([1, 3], 441), ([6, 12], 442), ([8], 456), ([9], 457)],
  Nd.leaf 10,
  Nd.leaf 18,
  Nd.node 8 [([0], 443), ([3, 9], 444), ([4], 445), ([5, 11], 446), ([6], 447), ([7], 453), ([10], 454), ([12], 455)],
  Nd.leaf 13,
  Nd.leaf 15,
  Nd.leaf 16,
  Nd.leaf 15,
  Nd.node 10 [([0, 2, 7], 448), ([1, 3, 9, 12], 449), ([4], 450), ([8], 451), ([11], 452)],
  Nd.leaf 24,
  Nd.leaf 21,
  Nd.leaf 21,
  Nd.leaf 25,
  Nd.leaf 26,
  Nd.leaf 13,
  Nd.leaf 22,
  Nd.leaf 13,
  Nd.leaf 18,
  Nd.leaf 19,
  Nd.leaf 27,
  Nd.leaf 12,
  Nd.node 2 [([0], 461), ([1], 462), ([5], 491), ([6], 492), ([7], 523), ([8], 524), ([9], 525), ([10], 526), ([11], 540), ([12], 541)],
  Nd.leaf 0,
  Nd.node 1 [([0], 463), ([4, 10], 464), ([5], 465), ([6], 466), ([7], 467), ([8], 468), ([9], 488), ([11], 489), ([12], 490)],
  Nd.leaf 14,
  Nd.leaf 27,
  Nd.leaf 31,
  Nd.leaf 27,
  Nd.leaf 14,
  Nd.node 10 [([0, 2, 7], 469), ([1, 3, 9, 12], 470), ([4], 485), ([8], 486), ([11], 487)],
  Nd.leaf 24,
  Nd.node 8 [([0], 471), ([3, 9], 472), ([4], 473), ([5, 11], 474), ([6], 475), ([7], 476), ([10], 477), ([12], 481)],
  Nd.leaf 15,
  Nd.leaf 15,
  Nd.leaf 16,
  Nd.leaf 15,
  Nd.leaf 21,
  Nd.leaf 21,
  Nd.node 4 [([0, 2, 7, 11], 478), ([1, 3, 6, 9, 12], 479), ([8], 480)],
  Nd.leaf 10,
  Nd.leaf 22,
  Nd.leaf 23,
  Nd.node 0 [([1, 5, 11, 12], 482), ([2, 4, 6, 10], 483), ([3, 9], 484)],
  Nd.leaf 33,
  Nd.leaf 35,
  Nd.leaf 33,
  Nd.leaf 24,
  Nd.leaf 25,
  Nd.leaf 26,
  Nd.leaf 38,
  Nd.leaf 31,
  Nd.leaf 27,
  Nd.leaf 0,
  Nd.node 1 [([0], 493), ([4, 10], 494), ([5], 495), ([6], 496), ([7], 497), ([8], 498), ([9], 520), ([11], 521), ([12], 522)],
  Nd.leaf 14,
  Nd.leaf 27,
  Nd.leaf 31,
  Nd.leaf 27,
  Nd.leaf 14,
  Nd.node 4 [([0, 2, 7, 11], 499), ([1, 3, 12], 500), ([6], 501), ([8], 518), ([9], 519)],
  Nd.leaf 10,
  Nd.leaf 6,
  Nd.node 10 [([0, 2, 7], 502), ([1, 3, 9, 12], 503), ([4], 515), ([8], 516), ([11], 517)],
  Nd.leaf 24,
  Nd.node 8 [([0], 504), ([3, 9], 505), ([4], 506), ([5, 11], 507), ([6], 508), ([7], 509), ([10], 510), ([12], 511)],
  Nd.leaf 15,
  Nd.leaf 15,
  Nd.leaf 16,
  Nd.leaf 15,
  Nd.leaf 21,
  Nd.leaf 21,
  Nd.leaf 22,
  Nd.node 0 [([1, 5, 11, 12], 512), ([2, 4, 6, 10], 513), ([3, 9], 514)],
  Nd.leaf 33,
  Nd.leaf 35,
  Nd.leaf 33,
  Nd.leaf 24,
  Nd.leaf 25,
  Nd.leaf 26,
  Nd.leaf 9,
  Nd.leaf 6,
  Nd.leaf 38,
  Nd.leaf 31,
  Nd.leaf 27,
  Nd.leaf 0,
  Nd.leaf 7,
  Nd.leaf 8,
  Nd.node 1 [([0], 527), ([4, 10], 528), ([5], 529), ([6], 530), ([7], 531), ([8], 532), ([9], 537), ([11], 538), ([12], 539)],
  Nd.leaf 14,
  Nd.leaf 27,
  Nd.leaf 31,
  Nd.leaf 27,
  Nd.leaf 14,
  Nd.node 4 [([0, 2, 7, 11], 533), ([1, 3, 12], 534), ([6, 9], 535), ([8], 536)],
  Nd.leaf 10,
  Nd.leaf 9,
  Nd.leaf 17,
  Nd.leaf 9,
  Nd.leaf 38,
  Nd.leaf 31,
  Nd.leaf 27,
  Nd.leaf 0,
  Nd.leaf 20,
  Nd.node 2 [([0], 543), ([1], 544), ([5], 545), ([6], 546), ([7], 592), ([8], 593), ([9], 594), ([10], 595), ([11], 613), ([12], 614)],
  Nd.leaf 0,
  Nd.leaf 5,
  Nd.leaf 0,
  Nd.node 1 [([0], 547), ([4, 10], 548), ([5], 549), ([6], 550), ([7], 551), ([8], 552), ([9], 571), ([11], 590), ([12], 591)],
  Nd.leaf 11,
  Nd.leaf 27,
  Nd.leaf 31,
  Nd.leaf 27,
  Nd.leaf 11,
  Nd.node 4 [([0, 2, 7, 11], 553), ([1, 3, 12], 554), ([6], 555), ([8], 569), ([9], 570)],
  Nd.leaf 10,
  Nd.leaf 6,
  Nd.node 8 [([0], 556), ([3, 9], 557), ([4], 558), ([5, 11], 559), ([6], 560), ([7], 566), ([10], 567), ([12], 568)],
  Nd.leaf 13,
  Nd.leaf 15,
  Nd.leaf 16,
  Nd.leaf 15,
  Nd.node 10 [([0, 2, 7], 561), ([1, 3, 9, 12], 562), ([4], 563), ([8], 564), ([11], 565)],
  Nd.leaf 24,
  Nd.leaf 21,
  Nd.leaf 21,
  Nd.leaf 25,
  Nd.leaf 26,
  Nd.leaf 13,
  Nd.leaf 22,
  Nd.leaf 13,
  Nd.leaf 9,
  Nd.leaf 6,
  Nd.node 4 [([0, 2, 7, 11], 572), ([1, 3, 12], 573), ([6], 574), ([8], 588), ([9], 589)],
  Nd.leaf 10,
  Nd.leaf 6,
  Nd.node 8 [([0], 575), ([3, 9], 576), ([4], 577), ([5, 11], 578), ([6], 579), ([7], 585), ([10], 586), ([12], 587)],
  Nd.leaf 13,
  Nd.leaf 15,
  Nd.leaf 16,
  Nd.leaf 15,
  Nd.node 10 [([0, 2, 7], 580), ([1, 3, 9, 12], 581), ([4], 582), ([8], 583), ([11], 584)],
  Nd.leaf 24,
  Nd.leaf 21,
  Nd.leaf 21,
  Nd.leaf 25,
  Nd.leaf 26,
  Nd.leaf 13,
  Nd.leaf 22,
  Nd.leaf 13,
  Nd.leaf 9,
  Nd.leaf 6,
  Nd.leaf 31,
  Nd.leaf 27,
  Nd.leaf 0,
  Nd.leaf 7,
  Nd.leaf 8,
  Nd.node 1 [([0], 596), ([4, 10], 597), ([5], 598), ([6], 599), ([7], 600), ([8], 601), ([9], 606), ([11], 611), ([12], 612)],
  Nd.leaf 11,
  Nd.leaf 27,
  Nd.leaf 31,
  Nd.leaf 27,
  Nd.leaf 11,
  Nd.node 4 [([0, 2, 7, 11], 602), ([1, 3, 12], 603), ([6, 9], 604), ([8], 605)],
  Nd.leaf 10,
  Nd.leaf 9,
  Nd.leaf 17,
  Nd.leaf 9,
  Nd.node 4 [([0, 2, 7, 11], 607), ([1, 3, 12], 608), ([6, 9], 609), ([8], 610)],
  Nd.leaf 10,
  Nd.leaf 9,
  Nd.leaf 17,
  Nd.leaf 9,
  Nd.leaf 31,
  Nd.leaf 27,
  Nd.leaf 0,
  Nd.leaf 5,
  Nd.node 2 [([0], 616), ([1], 617), ([5], 618), ([6], 619), ([7], 701), ([8], 702), ([9], 703), ([10], 704), ([11], 730), ([12], 731)],
  Nd.leaf 0,
  Nd.leaf 5,
  Nd.leaf 0,
  Nd.node 1 [([0], 620), ([4, 10], 621), ([5], 622), ([6], 641), ([7], 642), ([8], 643), ([9], 662), ([11], 681), ([12], 700)],
  Nd.leaf 11,
  Nd.leaf 27,
  Nd.node 4 [([0, 2, 7, 11], 623), ([1, 3, 12], 624), ([6], 625), ([8], 639), ([9], 640)],
  Nd.leaf 10,
  Nd.leaf 6,
  Nd.node 8 [([0], 626), ([3, 9], 627), ([4], 628), ([5, 11], 629), ([6], 630), ([7], 636), ([10], 637), ([12], 638)],
  Nd.leaf 15,
  Nd.leaf 15,
  Nd.leaf 16,
  Nd.leaf 15,
  Nd.node 10 [([0, 2, 7], 631), ([1, 3, 9, 12], 632), ([4], 633), ([8], 634), ([11], 635)],
  Nd.leaf 24,
  Nd.leaf 21,
  Nd.leaf 21,
  Nd.leaf 25,
  Nd.leaf 26,
  Nd.leaf 22,
  Nd.leaf 22,
  Nd.leaf 30,
  Nd.leaf 9,
  Nd.leaf 6,
  Nd.leaf 27,
  Nd.leaf 11,
  Nd.node 4 [([0, 2, 7, 11], 644), ([1, 3, 12], 645), ([6], 646), ([8], 660), ([9], 661)],
  Nd.leaf 10,
  Nd.leaf 6,
  Nd.node 8 [([0], 647), ([3, 9], 648), ([4], 649), ([5, 11], 650), ([6], 651), ([7], 657), ([10], 658), ([12], 659)],
  Nd.leaf 15,
  Nd.leaf 15,
  Nd.leaf 16,
  Nd.leaf 15,
  Nd.node 10 [([0, 2, 7], 652), ([1, 3, 9, 12], 653), ([4], 654), ([8], 655), ([11], 656)],
  Nd.leaf 24,
  Nd.leaf 21,
  Nd.leaf 21,
  Nd.leaf 25,
  Nd.leaf 26,
  Nd.leaf 22,
  Nd.leaf 22,
  Nd.leaf 30,
  Nd.leaf 9,
  Nd.leaf 6,
  Nd.node 4 [([0, 2, 7, 11], 663), ([1, 3, 12], 664), ([6], 665), ([8], 679), ([9], 680)],
  Nd.leaf 10,
  Nd.leaf 6,
  Nd.node 8 [([0], 666), ([3, 9], 667), ([4], 668), ([5, 11], 669), ([6], 670), ([7], 676), ([10], 677), ([12], 678)],
  Nd.leaf 15,
  Nd.leaf 15,
  Nd.leaf 16,
  Nd.leaf 15,
  Nd.node 10 [([0, 2, 7], 671), ([1, 3, 9, 12], 672), ([4], 673), ([8], 674), ([11], 675)],
  Nd.leaf 24,
  Nd.leaf 21,
  Nd.leaf 21,
  Nd.leaf 25,
  Nd.leaf 26,
  Nd.leaf 22,
  Nd.leaf 22,
  Nd.leaf 30,
  Nd.leaf 9,
  Nd.leaf 6,
  Nd.node 4 [([0, 2, 7, 11], 682), ([1, 3, 12], 683), ([6], 684), ([8], 698), ([9], 699)],
  Nd.leaf 10,
  Nd.leaf 6,
  Nd.node 8 [([0], 685), ([3, 9], 686), ([4], 687), ([5, 11], 688), ([6], 689), ([7], 695), ([10], 696), ([12], 697)],
  Nd.leaf 15,
  Nd.leaf 15,
  Nd.leaf 16,
  Nd.leaf 15,
  Nd.node 10 [([0, 2, 7], 690), ([1, 3, 9, 12], 691), ([4], 692), ([8], 693), ([11], 694)],
  Nd.leaf 24,
  Nd.leaf 21,
  Nd.leaf 21,
  Nd.leaf 25,
  Nd.leaf 26,
  Nd.leaf 22,
  Nd.leaf 22,
  Nd.leaf 30,
  Nd.leaf 9,
  Nd.leaf 6,
  Nd.leaf 27,
  Nd.leaf 0,
  Nd.leaf 7,
  Nd.leaf 8,
  Nd.node 1 [([0], 705), ([4, 10], 706), ([5], 707), ([6], 712), ([7], 713), ([8], 714), ([9], 719), ([11], 724), ([12], 729)],
  Nd.leaf 11,
  Nd.leaf 27,
  Nd.node 4 [([0, 2, 7, 11], 708), ([1, 3, 12], 709), ([6, 9], 710), ([8], 711)],
  Nd.leaf 10,
  Nd.leaf 9,
  Nd.leaf 17,
  Nd.leaf 9,
  Nd.leaf 27,
  Nd.leaf 11,
  Nd.node 4 [([0, 2, 7, 11], 715), ([1, 3, 12], 716), ([6, 9], 717), ([8], 718)],
  Nd.leaf 10,
  Nd.leaf 9,
  Nd.leaf 17,
  Nd.leaf 9,
  Nd.node 4 [([0, 2, 7, 11], 720), ([1, 3, 12], 721), ([6, 9], 722), ([8], 723)],
  Nd.leaf 10,
  Nd.leaf 9,
  Nd.leaf 17,
  Nd.leaf 9,
  Nd.node 4 [([0, 2, 7, 11], 725), ([1, 3, 12], 726), ([6, 9], 727), ([8], 728)],
  Nd.leaf 10,
  Nd.leaf 9,
  Nd.leaf 17,
  Nd.leaf 9,
  Nd.leaf 27,
  Nd.leaf 0,
  Nd.leaf 5]

def closedB (dom : ℕ → List ℕ) (S : List ℕ) : Bool :=
  S.all (fun v => (NN.getD v []).any (fun w => S.contains w) ||
    (needy.contains v && (dom v).all (fun w => S.contains w)))

def pairOK (dom : ℕ → List ℕ) (i : ℕ) : Bool :=
  closedB dom (pairs.getD i ([], [])).1 && closedB dom (pairs.getD i ([], [])).2 &&
    (pairs.getD i ([], [])).1.contains 3 && (pairs.getD i ([], [])).2.contains 7 &&
    (pairs.getD i ([], [])).1.all (fun v => !((pairs.getD i ([], [])).2.contains v))

def upd (dom : ℕ → List ℕ) (v : ℕ) (ws : List ℕ) : ℕ → List ℕ :=
  fun u => if u = v then (dom v).filter (fun w => ws.contains w) else dom u

def chk : ℕ → (ℕ → List ℕ) → ℕ → Bool
  | 0, _, _ => false
  | f + 1, dom, k =>
    match nodes.getD k (Nd.leaf 0) with
    | Nd.leaf i => pairOK dom i
    | Nd.node v ch => needy.contains v &&
        (dom v).all (fun w => ch.any (fun c => c.1.contains w)) &&
        ch.all (fun c => chk f (upd dom v c.1) c.2)

def Works (a : ℕ → ℕ) (S : List ℕ) : Prop :=
  ∀ v ∈ S, (∃ w ∈ NN.getD v [], w ∈ S) ∨ (v ∈ needy ∧ a v ∈ S)

theorem closedB_works (dom : ℕ → List ℕ) (a : ℕ → ℕ) (ha : ∀ v ∈ needy, a v ∈ dom v)
    (S : List ℕ) (h : closedB dom S = true) : Works a S := by
  intro v hv
  have := List.all_eq_true.mp h v hv
  simp only [Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq] at this
  rcases this with ⟨w, hw, hwS⟩ | ⟨hn, hall⟩
  · exact Or.inl ⟨w, hw, hwS⟩
  · exact Or.inr ⟨hn, hall _ (ha v hn)⟩

theorem chk_sound (a : ℕ → ℕ) : ∀ (f : ℕ) (dom : ℕ → List ℕ) (k : ℕ),
    chk f dom k = true → (∀ v ∈ needy, a v ∈ dom v) →
    ∃ i, Works a (pairs.getD i ([], [])).1 ∧ Works a (pairs.getD i ([], [])).2 ∧
      3 ∈ (pairs.getD i ([], [])).1 ∧ 7 ∈ (pairs.getD i ([], [])).2 ∧
      ∀ v ∈ (pairs.getD i ([], [])).1, v ∉ (pairs.getD i ([], [])).2
  | 0, _, _, h, _ => by simp [chk] at h
  | f + 1, dom, k, h, ha => by
    unfold chk at h
    split at h
    · rename_i i _
      simp only [pairOK, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true,
        Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
      refine ⟨i, closedB_works dom a ha _ h1, closedB_works dom a ha _ h2, h3, h4, ?_⟩
      intro v hv hv2
      have e := h5 v hv
      have e2 : (pairs.getD i ([], [])).2.contains v = true := List.contains_iff_mem.mpr hv2
      rw [e2] at e
      exact absurd e (by decide)
    · rename_i v ch _
      simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, List.any_eq_true] at h
      obtain ⟨⟨hn, hcov⟩, hch⟩ := h
      obtain ⟨c, hc, hac⟩ := hcov (a v) (ha v hn)
      apply chk_sound a f (upd dom v c.1) c.2 (hch c hc)
      intro u hu
      unfold upd
      split_ifs with e
      · subst e
        exact List.mem_filter.mpr ⟨ha u hu, by simpa using hac⟩
      · exact ha u hu

def dom0 : ℕ → List ℕ := fun v => opts v

theorem cert : chk 30 dom0 0 = true := by decide +kernel

theorem needy_card : ∀ v ∈ needy, ((NN.getD v []).toFinset).card ≤ 2 := by decide

theorem needy_spec : ∀ v, v < 13 → v ∉ needy → v = 7 := by decide

theorem main (M : List (List ℕ)) (hl : M.length = 13)
    (hM : ∀ v : ℕ, v < 13 → (∀ w ∈ NN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  classical
  have needy_lt : ∀ v ∈ needy, v < 13 := by decide

  have hex : ∀ v ∈ needy, ∃ w ∈ M.getD v [], w ∉ NN.getD v [] := by
    intro v hv
    by_contra hc
    push_neg at hc
    have hsub : (M.getD v []).toFinset ⊆ (NN.getD v []).toFinset := by
      intro w hw
      simp only [List.mem_toFinset] at hw ⊢
      exact hc w hw
    have := Finset.card_le_card hsub
    have h3 := (hM v (needy_lt v hv)).2.2
    have h2 := needy_card v hv
    omega
  let a : ℕ → ℕ := fun v => if h : ∃ w ∈ M.getD v [], w ∉ NN.getD v [] then h.choose else 0
  have ha_mem : ∀ v ∈ needy, a v ∈ M.getD v [] ∧ a v ∉ NN.getD v [] := by
    intro v hv
    have h := hex v hv
    simp only [a, dif_pos h]
    exact h.choose_spec
  have ha : ∀ v ∈ needy, a v ∈ dom0 v := by
    intro v hv
    obtain ⟨h1, h2⟩ := ha_mem v hv
    obtain ⟨hlt, hne⟩ := (hM v (needy_lt v hv)).2.1 _ h1
    simp only [dom0, opts, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true']
    refine ⟨hlt, hne, ?_⟩
    cases hc : (NN.getD v []).contains (a v) with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.mp hc) h2
  obtain ⟨i, hP, hQ, h3, h7, hdisj⟩ := chk_sound a 30 dom0 0 cert ha
  set P := (pairs.getD i ([], [])).1
  set Q := (pairs.getD i ([], [])).2

  have succ : ∀ S : List ℕ, Works a S → (∀ v ∈ S, v < 13) → ∀ v ∈ S, ∃ w ∈ M.getD v [], w ∈ S := by
    intro S hS hlt v hv
    rcases hS v hv with ⟨w, hw, hwS⟩ | ⟨hn, haS⟩
    · exact ⟨w, (hM v (hlt v hv)).1 w hw, hwS⟩
    · exact ⟨a v, (ha_mem v hn).1, haS⟩
  have hPlt : ∀ v ∈ P, v < 13 := by
    have : ∀ j : ℕ, j < 39 → ∀ v ∈ (pairs.getD j ([], [])).1, v < 13 := by decide
    intro v hv
    by_cases hj : i < 39
    · exact this i hj v hv
    · have e : pairs.getD i ([], []) = ([], []) := List.getD_eq_default _ _ (by simp [pairs]; omega)
      have e2 : P = [] := by simp only [P, e]
      rw [e2] at hv
      simp at hv
  have hQlt : ∀ v ∈ Q, v < 13 := by
    have : ∀ j : ℕ, j < 39 → ∀ v ∈ (pairs.getD j ([], [])).2, v < 13 := by decide
    intro v hv
    by_cases hj : i < 39
    · exact this i hj v hv
    · have e : pairs.getD i ([], []) = ([], []) := List.getD_eq_default _ _ (by simp [pairs]; omega)
      have e2 : Q = [] := by simp only [Q, e]
      rw [e2] at hv
      simp at hv
  let sP : ℕ → ℕ := fun v => if h : ∃ w ∈ M.getD v [], w ∈ P then h.choose else 0
  let sQ : ℕ → ℕ := fun v => if h : ∃ w ∈ M.getD v [], w ∈ Q then h.choose else 0
  let p : ℕ → ℕ := fun n => Nat.rec 3 (fun _ x => sP x) n
  let q : ℕ → ℕ := fun n => Nat.rec 7 (fun _ x => sQ x) n
  have hpP : ∀ n, p n ∈ P := by
    intro n
    induction n with
    | zero => exact h3
    | succ n ih =>
      have h := succ P hP hPlt (p n) ih
      show sP (p n) ∈ P
      simp only [sP, dif_pos h]
      exact h.choose_spec.2
  have hqQ : ∀ n, q n ∈ Q := by
    intro n
    induction n with
    | zero => exact h7
    | succ n ih =>
      have h := succ Q hQ hQlt (q n) ih
      show sQ (q n) ∈ Q
      simp only [sQ, dif_pos h]
      exact h.choose_spec.2
  refine ⟨p, q, rfl, rfl, ?_, ?_⟩
  · intro n
    constructor
    · have h := succ P hP hPlt (p n) (hpP n)
      show sP (p n) ∈ M.getD (p n) []
      simp only [sP, dif_pos h]
      exact h.choose_spec.1
    · have h := succ Q hQ hQlt (q n) (hqQ n)
      show sQ (q n) ∈ M.getD (q n) []
      simp only [sQ, dif_pos h]
      exact h.choose_spec.1
  · intro m n e
    exact hdisj (p m) (hpP m) (e ▸ hqQ n)

end PEqualNP.Outside.L_lib_30427

theorem PEqualNP.Outside.L_lib_30427 : (
  let N : List (List ℕ) := [[7, 8], [2, 3], [3, 4], [4, 9], [5, 10], [6, 11], [0, 12], [1, 2, 8], [1, 2], [4, 5], [5, 6], [0, 6], [0, 1]]
  ∀ M : List (List ℕ), M.length = 13 →
    (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hl hM
  exact PEqualNP.Outside.L_lib_30427.main M hl hM
