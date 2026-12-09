import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! D06 R101: formal finite algebra on possibly distinct row and column
fibers, and scalar bookkeeping. No proof of the Wilson analytic inputs,
Hölder estimates, weak convergence or physical rotation restoration is claimed. -/
namespace D06R101
open Matrix
open scoped Matrix

section MatrixWords
variable {ι α δ R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
/-- Actual residual identity at z, with a left inverse on the gated history.
No relation between the rooted comparison column and the true inverse assumed. -/
theorem sourceResidual (H J : Matrix ι ι R) (F E Y : Matrix ι δ R)
    (hJ : J * H = 1) (hY : Y = H * F - E) :
    J * E - F = -(J * Y) := by
  rw [hY, Matrix.mul_sub, ← Matrix.mul_assoc, hJ, Matrix.one_mul]
  abel

/-- High-band ordered rewrite with genuinely rectangular endpoint columns.
Only H commutes with its spectral P; F, E, residuals and roots need not commute. -/
theorem highOrdered [StarRing R] (H J P : Matrix ι ι R) (F E Y : Matrix ι α R) (Z : Matrix ι δ R)
    (hH : H.conjTranspose = H) (hE : E = H * F - Y)
    (hP : H * P = P * H) (hJ : H * J = 1) :
    E.conjTranspose * (P * (J * Z)) =
    F.conjTranspose * (P * Z) - Y.conjTranspose * (P * (J * Z)) := by
  have h : H * (P * (J * Z)) = P * Z := by
    rw [← Matrix.mul_assoc, hP, Matrix.mul_assoc, ← Matrix.mul_assoc H J,
      hJ, Matrix.one_mul]
  rw [hE, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hH,
    Matrix.sub_mul, Matrix.mul_assoc, h]

/-- Applying arbitrary ordered left/right columns to a complementary splitting. -/
theorem splitColumns (P Q : Matrix ι ι R) (L : Matrix α ι R) (Z : Matrix ι δ R)
    (hPQ : P + Q = 1) :
    L * (P * Z) + L * (Q * Z) = L * Z := by
  rw [← Matrix.mul_add, ← Matrix.add_mul, hPQ, Matrix.one_mul]

/-- Exact signed four-term expansion; high P and low Q, distinct roots. -/
theorem splitEndpoint [StarRing R] (H J P Q : Matrix ι ι R)
    (Fw Ew Yw : Matrix ι α R) (Fz Ez Yz : Matrix ι δ R)
    (hH : H.conjTranspose = H) (hR : H * J = 1) (hL : J * H = 1)
    (hP : H * P = P * H) (hPQ : P + Q = 1)
    (hw : Ew = H * Fw - Yw) (hz : Yz = H * Fz - Ez) :
    Ew.conjTranspose * (J * Ez - Fz) =
    -(Ew.conjTranspose * (Q * (J * Yz))) -
     Fw.conjTranspose * Yz + Fw.conjTranspose * (Q * Yz) +
     Yw.conjTranspose * (P * (J * Yz)) := by
  rw [sourceResidual H J Fz Ez Yz hL hz, Matrix.mul_neg]
  have he := splitColumns P Q Ew.conjTranspose (J * Yz) hPQ
  have hf := splitColumns P Q Fw.conjTranspose Yz hPQ
  rw [highOrdered H J P Fw Ew Yw Yz hH hw hP hR] at he
  rw [← he, ← hf]; abel
end MatrixWords

/-- Decay powers are encoded as rationals, before taking powers of beta. -/
theorem bandExponents :
    (1/3 + 1/6 : ℚ) = 1/2 ∧ (1/4 + 1/4 : ℚ) = 1/2 ∧
    (-1 + 1 + 1/12 : ℚ) = 1/12 ∧ (-1 + 1/8 + 1/8 : ℚ) = -3/4 ∧
    (1/2 + 1/4 : ℚ) = 3/4 := by norm_num

theorem optimalSplit (x : ℚ) :
    1/2 + x/12 = 1-(3/4)*x ↔ x=3/5 := by constructor <;> intro h <;> linarith

theorem cutoffPowers : (1/2+(3/5)*(1/12) : ℚ)=11/20 ∧
    (1-(3/5)*(3/4) : ℚ)=11/20 ∧ (1/2+(3/5)*(3/4) : ℚ)>11/20 ∧
    (3/5:ℚ) < 1 := by norm_num

theorem convolutionPowers :
    (4-3-5/2:ℚ) = -3/2 ∧ (4-3:ℚ)>0 ∧ (4-5/2:ℚ)>0 ∧
    (4-3-5/2:ℚ)<0 := by norm_num

/-- Uniform finite geometric estimate, usable in both dyadic directions. -/
def ladder (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => 1 + q * ladder q n

theorem geomBudget (q : ℝ) (hq : 0 ≤ q) (n : ℕ) :
    (1-q) * ladder q n ≤ 1 := by
  induction n with
  | zero => simp [ladder]
  | succ n ih =>
    rw [ladder]
    have hh := mul_le_mul_of_nonneg_left ih hq
    nlinarith only [hh]

theorem geomSumBound (q : ℝ) (hq : 0 ≤ q) (hlt : q < 1) (n : ℕ) :
    ladder q n ≤ 1/(1-q) := by
  apply (le_div_iff₀ (sub_pos.mpr hlt)).2
  rw [mul_comm]
  exact geomBudget q hq n

/-- The linear term in an HS crossing and its square; absolute-value/HS
inequalities upstream supply the nonnegative scalar inputs for this step. -/
theorem crossingBound (x y t e : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : 0 ≤ t) (he : 0 ≤ e) (h : e ≤ x+y) :
    2*t*e+e^2 ≤ 2*t*(x+y)+2*x^2+2*y^2 := by
  nlinarith only [mul_nonneg ht (sub_nonneg.mpr h),
    mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ x+y+e by linarith),
    sq_nonneg (x-y)]

/-- d^4 shell count × d^4 test cancellation, normalized by g^-2;
at cutoff d~g^-1 these errors cost g^(alpha-6). -/
theorem rotationPowers (α : ℚ) : 2-(4+4-α) = α-6 := by ring

theorem shellTable :
    (8-9/2 : ℚ)>0 ∧ (8-3 : ℚ)>0 ∧ (8-0 : ℚ)>0 ∧
    (9/2-6 : ℚ) = -3/2 ∧ (3-6 : ℚ) = -3 ∧
    (0-6 : ℚ) = -6 := by norm_num

/-- b=beta^(-1/20) and u=g^(-3/2).  The surplus term b^10 u is
dominated in square by the controlling normalized floor b^11 u^2. -/
theorem windowDomination {b : ℝ} (hb : 0 ≤ b) (h1 : b ≤ 1) (u : ℝ) :
    (b^10*u)^2 ≤ b^11*u^2 := by
  have hp : b^20 ≤ b^11 := pow_le_pow_of_le_one hb h1 (by decide)
  calc
    _ = b^20*u^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hp (sq_nonneg _)

theorem jointFloor (b u : ℝ) : b^22*u^4=(b^11*u^2)^2 := by ring

open Filter Topology
/-- Convergence of the entire normalized scalar error budget (for clocks and
four-jet angular tests) follows from just the threshold variable tending to
zero. This is not a convergence theorem for Wilson measures themselves. -/
theorem clockBudget {T : Type*} (l : Filter T) (b u : T → ℝ)
    (hb : ∀ t, 0 ≤ b t) (hb' : ∀ t, b t ≤ 1) (hu : ∀ t, 0 ≤ u t)
    (hy : Tendsto (fun t => (b t)^11*(u t)^2) l (𝓝 0)) :
    Tendsto (fun t => (b t)^10*u t + (b t)^11*(u t)^2 + ((b t)^11*(u t)^2)^2)
      l (𝓝 0) := by
  have hx : Tendsto (fun t => (b t)^10*u t) l (𝓝 0) := by
    apply squeeze_zero (fun t => mul_nonneg (pow_nonneg (hb t) _) (hu t))
      (fun t => Real.le_sqrt_of_sq_le (windowDomination (hb t) (hb' t) (u t)))
    simpa using hy.sqrt
  simpa using (hx.add hy).add (hy.pow 2)

theorem packetCollapse (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x+y+y^2 ≤ (x+y)+(x+y)^2 := by
  nlinarith only [mul_nonneg hx hy,sq_nonneg x]

theorem scaleGap :
    (2*(11/20) : ℚ)=11/10 ∧ (11/20:ℚ)/3=11/60 ∧
    (11/60:ℚ)>1/6 ∧ (1/2-(3/2)*(11/60):ℚ)=9/40 := by norm_num

#print axioms sourceResidual
#print axioms highOrdered
#print axioms splitColumns
#print axioms splitEndpoint
#print axioms bandExponents
#print axioms optimalSplit
#print axioms cutoffPowers
#print axioms convolutionPowers
#print axioms geomBudget
#print axioms geomSumBound
#print axioms crossingBound
#print axioms rotationPowers
#print axioms shellTable
#print axioms windowDomination
#print axioms jointFloor
#print axioms clockBudget
#print axioms packetCollapse
#print axioms scaleGap
end D06R101
