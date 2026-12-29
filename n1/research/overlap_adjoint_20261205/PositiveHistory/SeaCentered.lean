import SeaEnergy

/-! The centered leg and the raw unit, in the physical normalization.
The row identity converts a centered quadratic reading to the exact cost
of the change of the original inverse. -/

noncomputable section
open scoped Matrix
open Finset XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.ActualD01SpectralCharge XuGap.ActualU2GWAlgebra
namespace XuGap.PositiveHistory
set_option maxHeartbeats 1300000

variable {n : ℕ} [NeZero n]

def centered (U : Config n) (m : ℝ) : Op n := (1-overlap U) * (massive U m)⁻¹

def unitBin (U : Config n) (c : ℝ) (v u : Slot n → ℂ) : ℂ :=
  ((v ᵥ* heightProjection U c) ᵥ* (-charge)) ⬝ᵥ u

def centeredBin (U : Config n) (m c : ℝ) (v u : Slot n → ℂ) : ℂ :=
  ((v ᵥ* heightProjection U c) ᵥ* (centered U m * (-charge))) ⬝ᵥ u

variable (β m : ℝ) (U : Config n) (ha : gaugeDensity β U ≠ 0) (hm : 0 < m)
include ha

theorem unit_price (v u : Slot n → ℂ) :
    (∑ c ∈ heights U, ‖unitBin U c v u‖) ≤ rowSize v * rowSize u := by
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (projected_cauchy U v u)
  intro c _
  have he : heightProjection U c * heightProjection U c = heightProjection U c :=
    energyMask_idempotent U _
  rw [← Matrix.mulVec_transpose (heightProjection U c) u,Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul,projection_charge β U ha,Matrix.vecMul_vecMul,← mul_assoc,he]
  simp [unitBin,Matrix.vecMul_vecMul]

include hm

theorem raw_centered (c : ℝ) (v u : Slot n → ℂ) :
    binPair U m c v u =
      unitBin U c v u + ((1-m:ℝ):ℂ) * centeredBin U m c v u := by
  rw [binPair,rawPair,inverse_split β m U ha hm,add_mul,one_mul,smul_mul_assoc,
    Matrix.vecMul_add,row_scalar,add_dotProduct,smul_dotProduct,smul_eq_mul]
  rfl

theorem center_left : centered U m * massive U m = 1-overlap U := by
  rw [centered,mul_assoc,(inverse_two_sided _ (massive_unit β U m ha hm)).1,mul_one]

theorem center_right : massive U m * centered U m = 1-overlap U := by
  have h : massive U m * (1-overlap U) = (1-overlap U) * massive U m := by
    rw [mul_sub,sub_mul,mul_one,one_mul]
    unfold massive
    simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  rw [centered,← mul_assoc,h,mul_assoc,(inverse_two_sided _ (massive_unit β U m ha hm)).2,mul_one]

theorem center_exchange : (massive U m)⁻¹ * (1-overlap U) = centered U m := by
  conv_lhs => rw [← center_right β m U ha hm,← mul_assoc,
    (inverse_two_sided _ (massive_unit β U m ha hm)).1,one_mul]

theorem row_conversion (v : Slot n → ℂ) :
    rowSize (v ᵥ* (massive U m)⁻¹)^2 =
      rowSize v^2 + (1-m^2) * rowSize (v ᵥ* centered U m)^2 := by
  have h := disjoint_energy β U ha (v ᵥ* (massive U m)⁻¹)
  rw [Matrix.vecMul_vecMul,center_exchange β m U ha hm] at h
  rw [inverse_row_energy β m U ha hm v]
  linear_combination (m^2 - 1) * h

theorem center_positive :
    centered U m + star (centered U m) =
      ((2*m:ℝ):ℂ) • (centered U m * star (centered U m)) := by
  let A := massive U m
  let K := centered U m
  let S := 1-overlap U
  have h1 : A * K = S := center_right β m U ha hm
  have h2 : star K * star A = star S := by rw [← star_mul,h1]
  have h3 : S * star A + A * star S = ((2*m:ℝ):ℂ) • (S * star S) := by
    have e : A = overlap U + (m:ℂ) • S := by
      unfold A S massive
      push_cast
      module
    have t : S * star (overlap U) + overlap U * star S = 0 := by
      rw [show S = 1-overlap U from rfl,star_sub,star_one,sub_mul,mul_sub,one_mul,mul_one]
      simp only [← actual_overlap_normal β U ha,actual_overlap_circle β U ha]
      module
    rw [e,star_add,star_smul,show star (m:ℂ)=(m:ℂ) by simp,mul_add,
      mul_smul_comm,add_mul,smul_mul_assoc,add_add_add_comm,t,zero_add]
    push_cast
    module
  have h4 : A * (K + star K) * star A = A * (((2*m:ℝ):ℂ) • (K * star K)) * star A := by
    rw [mul_add,h1,add_mul,mul_assoc A (star K),h2,h3,mul_smul_comm,
      smul_mul_assoc,← mul_assoc A K,h1,mul_assoc,h2]
  have hi : A⁻¹ * A = 1 := (inverse_two_sided _ (massive_unit β U m ha hm)).1
  have ht : star A * star A⁻¹ = 1 := by rw [← star_mul,hi,star_one]
  have g := congrArg (fun X => A⁻¹ * X * star A⁻¹) h4
  simp only [← mul_assoc,hi,one_mul] at g
  simpa only [mul_assoc,ht,mul_one] using g

theorem center_reading (v : Slot n → ℂ) :
    (((v ᵥ* centered U m) ⬝ᵥ star v)).re = m * rowSize (v ᵥ* centered U m)^2 := by
  let K := centered U m
  have h : star ((v ᵥ* K) ⬝ᵥ star v) = (v ᵥ* star K) ⬝ᵥ star v := by
    rw [← Matrix.star_dotProduct_star,star_star,Matrix.star_vecMul,Matrix.dotProduct_mulVec]
    rfl
  have e := congrArg (fun A => (v ᵥ* A) ⬝ᵥ star v) (center_positive β m U ha hm)
  dsimp only at e
  rw [Matrix.vecMul_add,add_dotProduct,← h,row_scalar,smul_dotProduct,smul_eq_mul,
    ← size_matrix] at e
  have g := congrArg Complex.re e
  simp only [Complex.add_re,Complex.star_def,Complex.conj_re,Complex.re_ofReal_mul,
    Complex.ofReal_re] at g
  unfold K at g
  linarith

#print axioms XuGap.PositiveHistory.unit_price
#print axioms XuGap.PositiveHistory.raw_centered
#print axioms XuGap.PositiveHistory.center_left
#print axioms XuGap.PositiveHistory.center_right
#print axioms XuGap.PositiveHistory.center_exchange
#print axioms XuGap.PositiveHistory.row_conversion
#print axioms XuGap.PositiveHistory.center_positive
#print axioms XuGap.PositiveHistory.center_reading

end XuGap.PositiveHistory
