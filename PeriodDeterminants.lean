import Lean

/- Hanyong Wang. Arithmetic identities for the rational determinant
   branches. These identities take the determinant formula as input.
   The transcendence degree and period-orbit bound are outside this file. -/
namespace PeriodDeterminants

def unsignedDoubleFactorial : Nat → Int
  | 0 => 1
  | m+1 => (2*(m : Int)+3) * unsignedDoubleFactorial m

/-- Rational squareclasses of the determinant squares of orders 7 and 9. -/
theorem ordersSevenAndNine :
    unsignedDoubleFactorial 4 = 3^2 * unsignedDoubleFactorial 3 := by decide

/-- The product of the two square-class representatives is a square. -/
theorem jointClassSevenAndNine :
    unsignedDoubleFactorial 3 * unsignedDoubleFactorial 4 = (315 : Int)^2 := by
  decide

/-- A positive square root of that representative is unique. -/
theorem selectedPositiveBranch (t : Nat) (hs : t*t = 315^2) : t = 315 := by
  by_cases hl : 315 ≤ t
  · by_cases hr : t ≤ 315
    · omega
    · have hp : 316 ≤ t := by omega
      have hh := Nat.mul_le_mul hp hp
      omega
  · have hp : t ≤ 314 := by omega
    have hh := Nat.mul_le_mul hp hp
    omega

#print axioms ordersSevenAndNine
#print axioms jointClassSevenAndNine
#print axioms selectedPositiveBranch
end PeriodDeterminants
