import Mathlib.Tactic.NormNum
import Mathlib.Basic.Real.Basic
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Four color slots, encoded by a base-three index. -/
def colorAt (j slot : Nat) : Nat := (j / (3^slot)) % 3

def pairing (i p : Nat) : Nat :=
  let a := colorAt i 0
  let b := colorAt i 1
  let c := colorAt i 2
  let d := colorAt i 3
  if p = 0 then (if a=b ∧ c=d then 1 else 0)
  else if p=1 then (if a=c ∧ b=d then 1 else 0)
  else if a=d ∧ b=c then 1 else 0

def pairCount (i : Nat) : Nat := pairing i 0 + pairing i 1 + pairing i 2
def commonPair (i j : Nat) : Nat :=
  pairing i 0 * pairing j 0 + pairing i 1 * pairing j 1 + pairing i 2 * pairing j 2

/-- Absolute numerator of Haar tensor projector, denominator 30.
    30 G⁻¹=5I−J. -/
def absNumerator (i j : Nat) : Nat :=
  let a := 5 * commonPair i j
  let b := pairCount i * pairCount j
  (a-b)+(b-a)

def colSum (j : Nat) : Nat :=
  (List.range 81).foldl (fun total i => total + absNumerator i j) 0

theorem allColumns_le_54 : (List.range 81).all (fun j => colSum j ≤ 54) = true := by
  decide

theorem sharpColumn : colSum 0 = 54 := by
  decide

theorem localRadiusFourthPower (n : Nat) (hn : 4 ≤ n) :
    (9/5 : ℝ)^4 ≤ (9/5 : ℝ)^n := by
  exact pow_le_pow_right₀ (by norm_num) hn

#print axioms allColumns_le_54
#print axioms sharpColumn
#print axioms localRadiusFourthPower
