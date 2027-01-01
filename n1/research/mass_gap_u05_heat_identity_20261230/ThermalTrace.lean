import ThermalWords.TopCurrent

/-! Trace of the heat logarithmic derivative, before evaluating the spectral product. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01
open TwistedVacuum PairedWords
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable (F : Fermions (Slot n) A)
open XuGap.ActualU2SpinReality
variable {H : Op n}
variable [NeZero n] [CompleteSpace A]
variable {V K : A} {u : ℝ} {R : Op n}

omit [NeZero n] [CompleteSpace A] in
theorem current_trace (h : Filled F occupation)
    (e : rows R (fullColumn F K) = fun i => Complex.I • (F.removal i * K))
    (H : Op n) :
    top (col F true) * (quantize F H * K) =
      (H * R).trace • (top (col F true) * K) := by
  simp only [quantize,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    mul_assoc _ _ K,← mul_assoc (top (col F true)) (F.creation _),current F h e,
    Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Finset.sum_smul,smul_smul]

def leading (V : A) (H : Op n) (u : ℝ) :=
  F.vacuum (top (col F true) * seed F V H u)

omit [NeZero n] in
theorem seed_derive (V : A) (H : Op n) (u : ℝ) :
    HasDerivAt (seed F V H) (quantize F H * seed F V H u) u := by
  simpa only [seed,mul_assoc] using
    (flow_derive' (quantize F H) u).mul_const (exponential (initial F) * V)

theorem leading_derive (h : Filled F occupation) (e : Hᵀ * J = J * H) (v : BaseState F V)
    (p : Logistic H u R) :
    HasDerivAt (leading F V H) ((H*R).trace * leading F V H u) u := by
  have q := (F.vacuum.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u
    ((seed_derive F V H u).const_mul (top (col F true)))
  rw [current_trace F h (returned F h e v p)] at q
  simpa only [Function.comp_def,ContinuousLinearMap.coe_restrictScalars',map_smul,smul_eq_mul,
    leading] using q

#print axioms ThermalWords.current_trace
#print axioms ThermalWords.leading
#print axioms ThermalWords.seed_derive
#print axioms ThermalWords.leading_derive

end ThermalWords
end
