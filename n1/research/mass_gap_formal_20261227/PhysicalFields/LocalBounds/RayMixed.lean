import LocalBounds.TestVariations
import LocalBounds.TransferExtension

/-!
# Mixed supersymmetry on both sides of a transfer operator

The mixed relation is applied to the entire compressed endomorphism.
The normalization includes the factor of 2 in the two cut supercharges
and the factor i in the Fourier derivative.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open UniformGradient Compose Displace.Terms
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

local notation "lo" => 𝓝[>] (0:ℝ)

open Continuum (Sector Motion Ops Generators Charges)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Continuum.Motion s}
    {g : Continuum.Generators m} {φ : Continuum.Grading s} {e : ℝ}

open Continuum (Point)
variable {z : Z}

def Compose.rayMomentum (g : Generators m) (he : 0 ≤ e) (z : Z) : Op H :=
  ∑ i, (direction z i : ℂ) • s.right he (g.π i)

theorem Compose.ray_cut_mixed (q : Charges g φ) (hz : det z (perp z) = 1)
    (he : 0 ≤ e) :
    let S := rayAlgebra q.physical hz
    let Q := S.cutQ q.cut he 0
    let R := S.cutBar q.cut he 0
    Q*R + R*Q = (2:ℂ) • rayMomentum g he z := by
  let S := rayAlgebra q.physical hz
  ext x
  refine (S.cut_mixed q.cut he 0 0 x).trans ?_
  rw [ray_translation q.physical hz,ContinuousLinearMap.smul_apply]
  apply congrArg (fun v : H => (2:ℂ) • v)
  simp only [vectorGenerator,LinearMap.sum_apply,LinearMap.smul_apply,
    Submodule.coe_sum,Submodule.coe_smul,rayMomentum,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply]
  rfl

theorem Compose.ray_partial (g : Generators m) (he : 0 ≤ e) (z : Z) (A : Op H) :
    partialSum g he (rayWeights z) A =
      Complex.I • (rayMomentum g he z * A - A * rayMomentum g he z) := by
  simp only [rayMomentum,Finset.sum_mul,Finset.mul_sum,mul_smul_comm,smul_mul_assoc,
    ← Finset.sum_sub_distrib,← smul_sub,Finset.smul_sum,partialSum,rayWeights]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_smul,mul_comm]

theorem Compose.ray_double_bracket (q : Charges g φ) (hz : det z (perp z) = 1)
    (he : 0 ≤ e) (A : Op H) :
    let S := rayAlgebra q.physical hz
    let Q := S.cutQ q.cut he 0
    let R := S.cutBar q.cut he 0
    let B := Q*A-A*Q
    let C := R*A-A*R
    (2:ℂ) • partialSum g he (rayWeights z) A =
      Complex.I • ((R*B+B*R)+(Q*C+C*Q)) := by
  intro S Q R B C
  have h : (R*B+B*R)+(Q*C+C*Q) = (Q*R+R*Q)*A - A*(Q*R+R*Q) := by
    unfold B C
    noncomm_ring
  have hr : Q*R+R*Q = (2:ℂ) • rayMomentum g he z := ray_cut_mixed q hz he
  rw [ray_partial,smul_comm (2:ℂ) Complex.I,h,hr,smul_mul_assoc,mul_smul_comm,smul_sub]

theorem Compose.ray_double_bound (q : Charges g φ) (hz : det z (perp z) = 1)
    (he : 0 ≤ e) (A : Op H) :
    let S := rayAlgebra q.physical hz
    let Q := S.cutQ q.cut he 0
    let R := S.cutBar q.cut he 0
    ‖partialSum g he (rayWeights z) A‖ ≤
      2 * Real.sqrt e * (‖Q*A-A*Q‖ + ‖R*A-A*R‖) := by
  intro S Q R
  let B := Q*A-A*Q
  let C := R*A-A*R
  have norm_bracket {U : Op H} (V : Op H) (h : ‖U‖ ≤ 2*Real.sqrt e) :
      ‖U*V+V*U‖ ≤ 2 * (Real.sqrt e + Real.sqrt e) * ‖V‖ := by
    simpa only [neg_one_smul,sub_neg_eq_add] using
      variation_bound U U V (z:=(-1:ℂ)) (by simp) h h
  have a := norm_bracket B (S.op_norm q.cut he 0).2
  have b := norm_bracket C (S.op_norm q.cut he 0).1
  have k : ‖(2:ℂ) • partialSum g he (rayWeights z) A‖ =
      ‖Complex.I • ((R*B+B*R)+(Q*C+C*Q))‖ :=
    congrArg norm (ray_double_bracket q hz he A)
  rw [norm_smul,norm_smul,Complex.norm_I,one_mul,Complex.norm_ofNat] at k
  change _ ≤ 2 * Real.sqrt e * (‖B‖+‖C‖)
  have h := (norm_add_le (R*B+B*R) (Q*C+C*Q)).trans (add_le_add a b)
  linarith

#print axioms XuGap.Compose.ray_cut_mixed
#print axioms XuGap.Compose.ray_partial
#print axioms XuGap.Compose.ray_double_bracket
#print axioms XuGap.Compose.ray_double_bound
end XuGap
