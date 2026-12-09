import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
/-! Finite scalar estimates for the actual collar/forest/string comparison.
Signed measure disintegration, local gauge Haar averaging and character analysis are in the note. -/
namespace Collar109

theorem normalizedJet {s b a f e B : ℝ} (hs : 0 < s)
    (h₀ : |1-s| ≤ e) (h₁ : |b-f| ≤ e) (hB : |f| ≤ B) (ha : a*s=b) :
    |a-f| ≤ (1+B)*e/s := by
  apply (le_div_iff₀ hs).mpr
  rw [← abs_of_pos hs, ← abs_mul]
  have h : (a-f)*s = (b-f)+f*(1-s) := by rw [sub_mul, ha]; ring
  rw [h]
  calc
    _ ≤ |b-f| + |f*(1-s)| := abs_add_le _ _
    _ ≤ e+B*e := by rw [abs_mul]; exact add_le_add h₁ (mul_le_mul hB h₀ (abs_nonneg _) (le_trans (abs_nonneg _) hB))
    _ = _ := by ring

theorem forestEntropyBudget {a i j k l c : ℝ} (ha : a=i+j) (hi : i ≤ c)
    (hj : j ≤ k*l) : a ≤ c+k*l := by linarith

theorem traceIncrement {d x y b : ℝ} (hd : x=y+d) (hy : 0≤y) (hx : x≤b) :
    d ≤ b := by linarith

theorem normalizedStringPerturbation {a a' b b' M e : ℝ}
    (hb : 1/2 ≤ b) (hb' : 1/2 ≤ b') (hM : 0 ≤ M) (he : 0 ≤ e)
    (ha : |a| ≤ M) (hd : |a'-a| ≤ M*e) (hv : |b-b'| ≤ e) :
    |a'/b' - a/b| ≤ 6*M*e := by
  have bp : 0 < b := by linarith
  have bp' : 0 < b' := by linarith
  have eq : a'/b' - a/b = (a'-a)/b'+(a/b)*(b-b')/b' := by
    field_simp [ne_of_gt bp,ne_of_gt bp']; ring
  have h1 : |a'-a|/b' ≤ 2*(M*e) := (div_le_iff₀ bp').mpr (by nlinarith [mul_nonneg (mul_nonneg hM he) (show 0 ≤ b'-1/2 by linarith)])
  have h2 : |a|/b ≤ 2*M := (div_le_iff₀ bp).mpr (by nlinarith [mul_nonneg hM (show 0 ≤ b-1/2 by linarith)])
  have h3 : (|a|/b)*|b-b'| ≤ (2*M)*e :=
    mul_le_mul h2 hv (abs_nonneg _) (by linarith)
  have h4 : (|a|/b)*|b-b'|/b' ≤ 4*(M*e) :=
    (div_le_iff₀ bp').mpr (by nlinarith [mul_nonneg (mul_nonneg hM he) (show 0 ≤ b'-1/2 by linarith)])
  rw [eq]
  calc
    _ ≤ |(a'-a)/b'| + |(a/b)*(b-b')/b'| := abs_add_le _ _
    _ = |a'-a|/b' + (|a|/b)*|b-b'|/b' := by simp only [abs_div,abs_mul,abs_of_pos bp,abs_of_pos bp']
    _ ≤ _ := by linarith
/-- Uniform density-ratio normalization after revealing the path statistic. -/
theorem relativeWeight {a b e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/4)
    (ha : |a-1| ≤ e) (hb : |b-1| ≤ e) : |a/b-1| ≤ 3*e := by
  obtain ⟨hlb,hub⟩ := abs_le.mp hb
  have bp : 0<b := by linarith
  have eq : a/b-1=(a-b)/b := by field_simp [ne_of_gt bp]
  have tri : |a-b| ≤ e+e := by
    have h : a-b=(a-1)-(b-1) := by ring
    rw [h]; exact (abs_sub _ _).trans (add_le_add ha hb)
  rw [eq,abs_div,abs_of_pos bp]
  apply (div_le_iff₀ bp).mpr
  nlinarith [mul_nonneg he (show 0≤ b-3/4 by linarith)]

/-- Cost of changing the center in the conditional MGF, with the prior
used at doubled amplitude in the actual probabilistic argument. -/
theorem centeredMGFBudget {l t e z : ℝ} (hz : 0≤z)
    (h : l ≤ 9/2*e^2 + 2*t+z/2+(t+9*e^2+z)) :
    l ≤ 3*t+14*e^2+2*z := by nlinarith [sq_nonneg e]

/-- If the two bounded centered score increments differ by at most 6 H δ,
then their pointwise squared costs differ by at most 24 H² δ. -/
theorem remoteSquare {x y H d : ℝ}
    (hx : |x| ≤ 2*H) (hy : |y| ≤ 2*H) (hxy : |x-y| ≤ 6*H*d) :
    x^2 ≤ y^2 + 24*H^2*d := by
  have h : |x+y| ≤ 4*H := by
    exact (abs_add_le _ _).trans (by linarith)
  have t := mul_le_mul hxy h (abs_nonneg _) ((abs_nonneg _).trans hxy)
  rw [←abs_mul, show (x-y)*(x+y) = x^2-y^2 by ring] at t
  nlinarith [le_abs_self (x^2-y^2)]
#print axioms remoteSquare
#print axioms relativeWeight
#print axioms centeredMGFBudget
#print axioms normalizedJet
#print axioms forestEntropyBudget
#print axioms traceIncrement
#print axioms normalizedStringPerturbation
end Collar109
