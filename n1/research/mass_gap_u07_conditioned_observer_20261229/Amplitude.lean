import PairObserver.Compared

/-! Measure an observation after its high spectral covariance. No full observation norm enters. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset
open scoped Matrix.L2OpNorm InnerProductSpace
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
open VacuumRank
variable (E : Resolution ι σ)
  {α : Type} [Fintype α] [DecidableEq α]
  {K : Matrix ι ι ℂ} {U : Matrix α ι ℂ} {J : Matrix α α ℂ}
  (x y : vec ι) {m : ℝ}
variable {γ : Type} [Fintype γ] [DecidableEq γ]
variable {H B : Matrix ι ι ℂ} {W : Matrix γ ι ℂ} {Z : Matrix ι γ ℂ}
  {u V : ℝ}
variable {L₀ M₀ : ℝ}


omit [DecidableEq γ] [DecidableEq ι] in
def flat (A : Matrix γ ι ℂ) : EuclideanSpace ℂ (γ × ι) :=
  (WithLp.equiv 2 _).symm (fun i => A i.1 i.2)

omit [DecidableEq γ] [DecidableEq ι] in
theorem flat_norm (A : Matrix γ ι ℂ) : ‖flat A‖ = hs A := by
  rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type,
    hs,size_entries]
  rfl

omit [DecidableEq γ] [DecidableEq ι] in
theorem hs_triangle (A D : Matrix γ ι ℂ) : hs (A+D) ≤ hs A + hs D := by
  rw [← flat_norm,← flat_norm,← flat_norm]
  exact norm_add_le (flat A) (flat D)

omit [DecidableEq γ] [DecidableEq ι] in
theorem hs_diff (A D : Matrix γ ι ℂ) : hs (A-D) ≤ hs A + hs D := by
  rw [← flat_norm,← flat_norm,← flat_norm]
  exact norm_sub_le (flat A) (flat D)

structure Amplitude (K H : Matrix ι ι ℂ) (W : Matrix γ ι ℂ)
    (U : Matrix α ι ℂ) (L₀ M₀ : ℝ) : Prop where
  direct : hs (W*(H*K)) ≤ L₀
  mixed : ‖W*(H*K*Uᴴ)‖ ≤ M₀

omit [DecidableEq γ] in
theorem Amplitude.split (a : Amplitude K H W U L₀ M₀) :
    hs (W * (H * conditioned K U J)) ≤ L₀ + M₀ * hs (response K U J) := by
  rw [high_split,Matrix.mul_sub,← Matrix.mul_assoc W (H*K*Uᴴ)]
  refine (hs_diff _ _).trans (add_le_add a.direct ?_)
  exact (hs_left _ _).trans (mul_le_mul_of_nonneg_right a.mixed (hs_nonneg _))

theorem original_amplitude (c : H*K = K*H) (h : ‖H‖ ≤ 1)
    (a : ‖H*K‖ ≤ u) (b : ‖H*K*Uᴴ‖ ≤ V)
    (T : Matrix γ ι ℂ) :
    Amplitude K H W U (hs T*u + hs ((W-T)*K))
      (‖T‖*V + hs ((W-T)*K)*‖U‖) := by
  have d : W*(H*K) = T*(H*K) + ((W-T)*K)*H := by
    rw [Matrix.mul_assoc (W-T),← c,Matrix.sub_mul,add_sub_cancel]
  have e := (hs_right H ((W-T)*K)).trans
    (mul_le_of_le_one_right (hs_nonneg _) h)
  constructor
  · rw [d]
    refine (hs_triangle _ _).trans (add_le_add ?_ e)
    exact (hs_right _ _).trans (mul_le_mul_of_nonneg_left a (hs_nonneg _))
  rw [← Matrix.mul_assoc,d,Matrix.add_mul,Matrix.mul_assoc T]
  refine (norm_add_le _ _).trans (add_le_add
    ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))) ?_)
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  rw [l2_opNorm_conjTranspose]
  exact mul_le_mul_of_nonneg_right ((hs_bound _).trans e) (norm_nonneg _)

#print axioms PairObserver.flat
#print axioms PairObserver.flat_norm
#print axioms PairObserver.hs_triangle
#print axioms PairObserver.hs_diff
#print axioms PairObserver.Amplitude
#print axioms PairObserver.Amplitude.split
#print axioms PairObserver.original_amplitude

end PairObserver
end
