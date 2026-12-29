import SeaEndpoints

/-! Counting norms on actual site, spin and color rows. The sums are
over distinct singular heights, without multiplicity loss. -/

noncomputable section
open scoped Matrix ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.ActualU2GWAlgebra XuGap.ActualU1WilsonFrameU01
namespace XuGap.PositiveHistory
set_option maxHeartbeats 1000000

variable {n : ℕ}

def rowSize (x : Slot n → ℂ) : ℝ := Real.sqrt (∑ i, ‖x i‖^2)

theorem size_nonneg (x : Slot n → ℂ) : 0 ≤ rowSize x := Real.sqrt_nonneg _

theorem size_square (x : Slot n → ℂ) :
    ((rowSize x ^ 2 : ℝ) : ℂ) = x ⬝ᵥ star x := by
  rw [rowSize,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),Complex.ofReal_sum]
  unfold dotProduct
  exact sum_congr rfl fun i _ => by rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; rfl

theorem size_matrix (x : Slot n → ℂ) (A : Op n) :
    ((rowSize (x ᵥ* A) ^ 2 : ℝ) : ℂ) = (x ᵥ* (A * star A)) ⬝ᵥ star x := by
  rw [size_square,Matrix.star_vecMul,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul]
  rfl

theorem size_dot (x y : Slot n → ℂ) : ‖x ⬝ᵥ y‖ ≤ rowSize x * rowSize y := by
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt univ _ _

theorem charge_star : star (charge (n := n)) = -charge := by
  have h : star chargeSpin = -chargeSpin := by
    rw [charge_entries]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.star_eq_conjTranspose]
  rw [charge,liftSpin_star,h,liftSpin_neg]

theorem size_charge (x : Slot n → ℂ) : rowSize (x ᵥ* (-charge)) = rowSize x := by
  have h := size_matrix x (-charge)
  rw [star_neg,charge_star,neg_neg,charge_inverse,Matrix.vecMul_one,← size_square,
    Complex.ofReal_inj] at h
  nlinarith [size_nonneg x,size_nonneg (x ᵥ* (-charge))]

variable [NeZero n]

theorem size_parseval (U : Config n) (x : Slot n → ℂ) :
    (∑ c ∈ heights U, rowSize (x ᵥ* heightProjection U c)^2) = rowSize x^2 := by
  have h (S : Finset ℝ) :
      (∑ c ∈ S, (x ᵥ* heightProjection U c) ⬝ᵥ star x) =
        (x ᵥ* (∑ c ∈ S, heightProjection U c)) ⬝ᵥ star x := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert c S hc ih => rw [sum_insert hc,sum_insert hc,ih,Matrix.vecMul_add,add_dotProduct]
  have he (c : ℝ) : star (heightProjection U c) = heightProjection U c :=
    energyMask_selfadjoint U _
  have hi (c : ℝ) : heightProjection U c * heightProjection U c = heightProjection U c :=
    energyMask_idempotent U _
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [size_matrix,he,hi]
  rw [h,all_projectors,Matrix.vecMul_one,size_square]

/-- Charge is included after projection. -/
theorem projected_cauchy (U : Config n) (x y : Slot n → ℂ) :
    (∑ c ∈ heights U,
      ‖((x ᵥ* heightProjection U c) ᵥ* (-charge)) ⬝ᵥ (y ᵥ* heightProjection U c)‖) ≤
    rowSize x * rowSize y := by
  refine le_trans (sum_le_sum fun c _ => size_dot _ _) ?_
  simp_rw [size_charge]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_
  rw [size_parseval,size_parseval,Real.sqrt_sq (size_nonneg _),Real.sqrt_sq (size_nonneg _)]

variable (β m : ℝ) (U : Config n) (ha : gaugeDensity β U ≠ 0) (hm : 0 < m)
include ha hm

theorem raw_price (v u : Slot n → ℂ) :
    (∑ c ∈ heights U, ‖binPair U m c v u‖) ≤
      rowSize (v ᵥ* (massive U m)⁻¹) * rowSize u := by
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (projected_cauchy U _ _)
  intro c hc
  have h := heights_nonneg U hc
  have he := two_endpoints β m U ha hm h h v u
  rw [if_pos rfl] at he
  rw [← he,rawPair]
  simp only [Matrix.vecMul_vecMul,← mul_assoc,projection_inverse β m U ha hm]

#print axioms XuGap.PositiveHistory.size_nonneg
#print axioms XuGap.PositiveHistory.size_square
#print axioms XuGap.PositiveHistory.size_matrix
#print axioms XuGap.PositiveHistory.size_dot
#print axioms XuGap.PositiveHistory.charge_star
#print axioms XuGap.PositiveHistory.size_charge
#print axioms XuGap.PositiveHistory.size_parseval
#print axioms XuGap.PositiveHistory.projected_cauchy
#print axioms XuGap.PositiveHistory.raw_price

end XuGap.PositiveHistory
