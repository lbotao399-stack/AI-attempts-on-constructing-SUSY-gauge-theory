import ModeRadius

/-!
# The free inverse with the zero mode removed
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset
open XuGap.NativeFourier947 XuGap.NativeFourierParseval947 XuGap.NativeFourierGradient947
open XuGap.NativeSmoothBandGradient947
open XuGap.MagneticSpin947 (Spin)
open XuGap.NativeActualSmoothBand947 (smoothBandOperator smoothBandGradient_uniform)
open XuGap.ActualNativeInverseSum XuGap.ActualNativeSobolev
variable {n : ℕ} [NeZero n]

abbrev SpinOp := Spin →L[ℂ] Spin

def flatSymbol (m : ℕ) (k : FlatSite n) : SpinOp := smoothBandOperator m (centeredMomentum k)

def rootGradient := Real.sqrt gradientConstant

theorem rootGradient_pos : 0 < rootGradient := by
  unfold rootGradient gradientConstant
  positivity

theorem inverse_identity (M : SpinOp) (a : ℝ) (p : 0 ≤ a)
    (h : ∀ v, ‖v‖ ≤ a*‖M v‖) : ∃ G : SpinOp, G*M = 1 ∧ M*G = 1 ∧ ‖G‖ ≤ a := by
  have i : Function.Injective M.toLinearMap := by
    intro x y e
    have t := h (x-y)
    change M x = M y at e
    rw [map_sub,e,sub_self,norm_zero,mul_zero] at t
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm t (norm_nonneg _)))
  let F := LinearEquiv.ofBijective M.toLinearMap
    ⟨i,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp i⟩
  let G := F.symm.toLinearMap.toContinuousLinearMap
  have b (x : Spin) : M (G x) = x := F.apply_symm_apply x
  refine ⟨G,?_,?_,ContinuousLinearMap.opNorm_le_bound _ p ?_⟩
  · exact ContinuousLinearMap.ext (fun x => F.symm_apply_apply x)
  · exact ContinuousLinearMap.ext b
  · intro v
    simpa only [b] using h (G v)

theorem free_inverse (m : ℕ) (k : FlatSite n) (p : k ≠ 0) :
    ∃ G : SpinOp, G*flatSymbol m k = 1 ∧ flatSymbol m k*G = 1 ∧
      ‖G‖ ≤ rootGradient*modeSize k := by
  have a : 0 < freqEnergy k := freq_positive k p
  have b : 0 ≤ gradientConstant := by unfold gradientConstant; positivity
  refine inverse_identity _ _ (mul_nonneg rootGradient_pos.le (modeSize_nonneg _)) ?_
  intro v
  have e : freqEnergy k*‖v‖^2 ≤ gradientConstant*‖flatSymbol m k v‖^2 :=
    smoothBandGradient_uniform m _ (centeredMomentum_bound k) v
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg rootGradient_pos.le (modeSize_nonneg _))
    (norm_nonneg _))
  rw [mul_pow,mul_pow,modeSize_sq k p,rootGradient,Real.sq_sqrt b]
  rw [mul_comm gradientConstant,mul_assoc,le_inv_mul_iff₀ a]
  exact e

def green (m : ℕ) (k : FlatSite n) : SpinOp :=
  if h : k = 0 then 0 else (free_inverse m k h).choose

theorem green_spec (m : ℕ) (k : FlatSite n) (p : k ≠ 0) :
    green m k*flatSymbol m k = 1 ∧ flatSymbol m k*green m k = 1 ∧
      ‖green m k‖ ≤ rootGradient*modeSize k := by
  rw [green,dif_neg p]
  exact (free_inverse m k p).choose_spec

theorem green_bound (m : ℕ) (k : FlatSite n) : ‖green m k‖ ≤ rootGradient*modeSize k := by
  by_cases p : k = 0
  · rw [green,dif_pos p,norm_zero]
    exact mul_nonneg rootGradient_pos.le (modeSize_nonneg k)
  · exact (green_spec _ _ p).2.2

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.rootGradient_pos
#print axioms XuGap.MagneticGrid.inverse_identity
#print axioms XuGap.MagneticGrid.free_inverse
#print axioms XuGap.MagneticGrid.green_spec
#print axioms XuGap.MagneticGrid.green_bound
