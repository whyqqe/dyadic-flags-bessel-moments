import Lean

/- Hanyong Wang
   Arithmetic lemmas for Dyadic flags and algebraic relations between Bessel moments.
   This file does not postulate or formalize the geometric inputs. -/
namespace DyadicFlags
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- The gap used for adjacent odd-order pair characters.
    We state the identity with addition to avoid truncated subtraction. -/
theorem gap (z t : Nat) (hz : 33 ≤ z) : t*t + 64 ≠ z*z := by
  intro h
  by_cases ht : z ≤ t
  · have a := Nat.mul_le_mul ht ht
    omega
  · have a : t+1 ≤ z := by omega
    have b := Nat.mul_le_mul a a
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at b
    have c : t ≤ 31 := by omega
    have e := Nat.mul_le_mul c c
    have f := Nat.mul_le_mul hz hz
    omega

theorem neighbors (u t : Nat) (hu : 8 ≤ u) :
    t*t + 64 ≠ (u*u-17)*(u*u-17) := by
  have a := Nat.mul_le_mul hu hu
  exact gap _ _ (by omega)

theorem firstNeighbors (t : Nat) : t*t ≠ 297 := by
  intro h
  by_cases ht : t ≤ 17
  · have a := Nat.mul_le_mul ht ht
    omega
  · have a : 18 ≤ t := by omega
    have b := Nat.mul_le_mul a a
    omega

theorem sqModThree (x : Nat) : x*x % 3 = 0 ∨ x*x % 3 = 1 := by
  rw [Nat.mul_mod]
  have h : x%3 = 0 ∨ x%3 = 1 ∨ x%3 = 2 := by omega
  rcases h with h|h|h <;> rw [h] <;> decide

/-- The only possible exceptional pivot in the even argument is composite
    as soon as it exceeds three. -/
theorem pellDivisible (x y : Nat) (h : x*x + 1 = 2*(y*y)) :
    (x*x+2)%3 = 0 := by
  have a := sqModThree x
  have b := sqModThree y
  omega

theorem dimensionExclusion (d c q b : Nat) (hc : c ≤ 2)
    (hq : d + 2 < q) (hq' : 5 ≤ q) (hb : b = q ∨ 2*q ≤ b)
    (h : b ≤ d+c ∨ (b ≠ q ∧ b ≤ d+c+1)) : False := by
  omega

theorem threshold (d p : Nat) (hd : 8 ≤ d)
    (hp : 3*(d-1) < 2*p) : d+2 < p := by omega

def rank (k : Nat) := (k-1)/2 - (if k%4 == 0 then 1 else 0)
def groupDim (k : Nat) :=
  let r := rank k
  if k%2 == 0 then r*(r+1)/2 else r*(r-1)/2
def joint (k : Nat) : Nat :=
  (List.range (k+1)).foldl (fun t i => t + groupDim i) 1

example : rank 6 = 2 ∧ rank 8 = 2 := by decide
example : groupDim 6 + 1 = 4 := by decide
example : joint 24 = 471 := by decide
example : joint 28 = 771 := by decide
example : joint 100 = 39801 := by decide
#print axioms gap
#print axioms neighbors
#print axioms pellDivisible
#print axioms dimensionExclusion
end DyadicFlags

