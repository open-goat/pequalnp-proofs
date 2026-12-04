import PEqualNP.Defs

namespace PEqualNP.Outside

theorem L_lib_14289 :
(let qZ : ℤ → ℤ → ℤ := fun x y => x * x + x * y + y * y - 1;
 ∀ a b c : ℤ,
  (c - a) * qZ a b + (a - b) * qZ b c + (b - c) * qZ c a +
    (a ^ 3 - a) + (b ^ 3 - b) + (c ^ 3 - c) + (a + b + c) = 3 * a * b * c) ∧
(let q3 : ZMod 3 → ZMod 3 → ZMod 3 := fun x y => x * x + x * y + y * y - 1;
 let T3 : ZMod 3 → ZMod 3 → ZMod 3 → ZMod 3 := fun a b c =>
  (c - a) * q3 a b + (a - b) * q3 b c + (b - c) * q3 c a;
 ∀ a b c d : ZMod 3,
  T3 a b c = -(a + b + c) ∧
  T3 a b c - T3 a b d = d - c ∧
  (T3 a b c - T3 a b d) * (T3 a b c - T3 a b d) - q3 c d = 1) := by
  constructor
  · intro qZ a b c
    show (c - a) * (a * a + a * b + b * b - 1) + (a - b) * (b * b + b * c + c * c - 1) + (b - c) * (c * c + c * a + a * a - 1) + (a ^ 3 - a) + (b ^ 3 - b) + (c ^ 3 - c) + (a + b + c) = 3 * a * b * c
    ring
  · decide

end PEqualNP.Outside
