import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Exact scalar identities in the independent PW expansion of the repeated
elementary plaquette. The group harmonic identification and Haar projection
are proved in the review note, not assumed to be formalized here. -/
namespace SquareSpinReview122

def a (n : ℚ) := 4 / ((n+1)*(n+2))
def b (n : ℚ) := -8 / ((n+2)*(n+4))
def c (n : ℚ) := 4 / ((n+4)*(n+5))
def D (n : ℚ) := (n+1)*(n+2)*(n+4)*(n+5)
def h (n : ℚ) := D n / 720

theorem middleConnection (n : ℚ) (hn : 0 ≤ n) :
    -(4/(n+3))*(1/(n+4)+1/(n+2)) = b n := by
  unfold b
  field_simp; ring

theorem interiorCoeff (n : ℚ) (hn : 0 ≤ n) :
    a n+b n+c n = 48/D n := by
  unfold a b c D
  field_simp; ring

theorem penultimateCoeff (n : ℚ) (hn : 0 ≤ n) :
    a n+b n = 4*(2-n)/((n+1)*(n+2)*(n+4)) := by
  unfold a b
  field_simp; ring

theorem radialNormRatio (n : ℚ) (hn : 0 ≤ n) :
    h (n+1)/h n = (n+6)*(n+3)/((n+1)*(n+4)) := by
  unfold h D
  field_simp; ring

theorem interiorOverlap (n : ℚ) (hn : 0 ≤ n) :
    (a n+b n+c n)*h n = 1/15 := by
  rw [interiorCoeff n hn]
  unfold h D
  field_simp; ring

theorem interiorWeight (n : ℚ) (hn : 0 ≤ n) :
    (a n+b n+c n)^2*h n=16/(5*D n) := by
  rw [interiorCoeff n hn]
  unfold h D
  field_simp; ring

theorem topWeight (n : ℚ) (hn : 0 ≤ n) :
    (a n)^2*h n = (n+4)*(n+5)/(45*((n+1)*(n+2))) := by
  unfold a h D
  field_simp; ring

theorem penultimateWeight (n : ℚ) (hn : 0 ≤ n) :
    (a n+b n)^2*h n=(n-2)^2*(n+5)/(45*((n+1)*(n+2)*(n+4))) := by
  rw [penultimateCoeff n hn]
  unfold h D
  field_simp; ring

theorem exceptionalZero : a 2+b 2=0 := by norm_num [a,b]
theorem topLower (n : ℚ) (hn : 0 ≤ n) : 1/45 ≤ (a n)^2*h n := by
  rw [topWeight n hn, le_div_iff₀ (by positivity)]
  nlinarith
theorem edgeFraction : ((1/45+1/45:ℚ)/(2/15))=1/3 := by norm_num

/-- Full 3x3 Frobenius norm squared of the cumulative block j>=k
for 1<=k<d, by telescoping the proved interior weights. -/
def tail (k : ℚ) := 2+2/(k*(2*k-1)*(2*k+1))
theorem tailStart : tail 1=3-1/3 := by norm_num [tail]
theorem tailDifference (k : ℚ) (hk : 1 ≤ k) :
    tail k-tail (k+1) = 24/((2*k-1)*(2*k)*(2*k+2)*(2*k+3)) := by
  have hpos : 0 < 2*k-1 := by linarith
  have hkpos : 0 < k := by linarith
  unfold tail
  rw [show 2*(k+1)-1=2*k+1 by ring, show 2*(k+1)+1=2*k+3 by ring]
  field_simp; ring
theorem tailTwoLower (k : ℚ) (hk : 1 ≤ k) : 2 < tail k := by
  have hp : 0 < 2*k-1 := by linarith
  have hkpos : 0 < k := by linarith
  unfold tail
  linarith [show 0 < 2/(k*(2*k-1)*(2*k+1)) by positivity]
#print axioms tailStart
#print axioms tailDifference
#print axioms tailTwoLower
#print axioms middleConnection
#print axioms interiorCoeff
#print axioms penultimateCoeff
#print axioms radialNormRatio
#print axioms interiorOverlap
#print axioms interiorWeight
#print axioms topWeight
#print axioms penultimateWeight
#print axioms exceptionalZero
#print axioms topLower
#print axioms edgeFraction
end SquareSpinReview122
