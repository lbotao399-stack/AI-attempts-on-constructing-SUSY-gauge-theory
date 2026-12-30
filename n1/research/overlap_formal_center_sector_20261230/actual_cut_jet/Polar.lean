import LiftTest

/-! The positive polar factor of the unscaled Wilson matrix, under the actual
gap hypothesis. Rectangular columns need no orthogonality or independence. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral Filter Topology
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux
variable {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I]

def polarU (W : WilsonFrame I) : Op I := W.chir * polarity W.H
def polarR (W : WilsonFrame I) : Op I := star (polarU W) * W.H0

theorem polarU_unitary (W : WilsonFrame I) (h : Safe W.H) :
    polarU W ∈ unitary (Op I) := by
  unfold polarU
  constructor <;> rw [star_mul, h.polar_star.star_eq, W.chirSA.star_eq]
  · rw [mul_assoc, ← mul_assoc W.chir, W.chirSq, one_mul, h.polar_square]
  rw [mul_assoc, ← mul_assoc (polarity W.H), h.polar_square, one_mul, W.chirSq]

theorem polarU_R (W : WilsonFrame I) (h : Safe W.H) :
    polarU W * polarR W = W.H0 := by
  rw [polarR, ← mul_assoc, (polarU_unitary W h).2, one_mul]

theorem polarR_sign (W : WilsonFrame I) (h : Safe W.H) :
    polarR W = polarity W.H * W.H := by
  rw [polarR, polarU, star_mul, h.polar_star.star_eq, W.chirSA.star_eq, mul_assoc]
  rfl

theorem polarR_spectral (W : WilsonFrame I) (h : Safe W.H) :
    ∃ (V : UNI I) (d : I → ℝ), W.H = spectral V d ∧
      polarR W = spectral V (fun i => |d i|) := by
  obtain ⟨V,d,e⟩ := spectral_exists W.H h.self
  have hs : Safe (spectral V d) := by rwa [← e]
  refine ⟨V,d,e,?_⟩
  rw [polarR_sign W h, e, polarity_spectral V d hs, spectral_mul]
  congr 1
  funext i
  rw [Pi.mul_apply, signRoles]
  split
  · rename_i hp
    rw [one_mul, abs_of_pos hp]
  rename_i hp
  rw [neg_one_mul, abs_of_nonpos (le_of_not_gt hp)]

theorem polarR_star (W : WilsonFrame I) (h : Safe W.H) :
    star (polarR W) = polarR W := by
  obtain ⟨V,d,_,e⟩ := polarR_spectral W h
  rw [e]
  exact (spectral_adjoint _ _).star_eq

theorem polarR_nonneg (W : WilsonFrame I) (h : Safe W.H) : 0 ≤ polarR W := by
  obtain ⟨V,d,_,e⟩ := polarR_spectral W h
  rw [e, ← spectral_zero V, spectral_le]
  exact fun i => abs_nonneg _

theorem polarR_sqH (W : WilsonFrame I) (h : Safe W.H) :
    polarR W ^ 2 = W.H ^ 2 := by
  obtain ⟨V,d,e,f⟩ := polarR_spectral W h
  rw [e, f, spectral_pow, spectral_pow]
  congr 1
  funext i
  rw [Pi.pow_apply, Pi.pow_apply, sq_abs]

theorem polarR_sq (W : WilsonFrame I) (h : Safe W.H) :
    polarR W ^ 2 = star W.H0 * W.H0 := by
  calc
    _ = star W.H * W.H := by rw [h.self.star_eq, polarR_sqH W h, sq]
    _ = _ := by
      rw [WilsonFrame.H, star_mul, W.chirSA.star_eq, mul_assoc,
        ← mul_assoc W.chir, W.chirSq, one_mul]

omit [Nonempty I] in
theorem polar_spectral_det (V : UNI I) (d : I → ℝ) (hd : ∀ i, 0 < d i) :
    (spectral V d).det ≠ 0 := by
  have e : spectral V d * spectral V (fun i => (d i)⁻¹) = 1 := by
    rw [spectral_mul, ← spectral_one V]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hd i).ne'
  have he := congrArg Matrix.det e
  rw [Matrix.det_mul, Matrix.det_one] at he
  exact left_ne_zero_of_mul (he.trans_ne one_ne_zero)

theorem polarR_det (W : WilsonFrame I) (h : Safe W.H) :
    (polarR W).det ≠ 0 := by
  obtain ⟨V,d,e,f⟩ := polarR_spectral W h
  have hm := h.margin
  rw [e, spectral_pow, ← spectral_one V, spectral_smul, spectral_le] at hm
  rw [f]
  apply polar_spectral_det
  intro i
  apply abs_pos.mpr
  have hp : 1/2 ≤ (d i)^2 := by simpa using hm i
  intro hz
  norm_num [hz] at hp

theorem polarR_add_det (W : WilsonFrame I) (h : Safe W.H) (r : ℝ) (hr : 0 < r) :
    (polarR W + r • (1 : Op I)).det ≠ 0 := by
  obtain ⟨V,d,_,f⟩ := polarR_spectral W h
  rw [f, ← spectral_one V, spectral_smul, spectral_add]
  apply polar_spectral_det
  intro i
  simpa using add_pos_of_nonneg_of_pos (abs_nonneg (d i)) hr

theorem polarR_add_one_det (W : WilsonFrame I) (h : Safe W.H) :
    (polarR W + 1).det ≠ 0 := by
  simpa using polarR_add_det W h 1 zero_lt_one

omit [Nonempty I] in
theorem polar_cancel (M : Op I) (hm : M.det ≠ 0) (X : Matrix I J ℂ) (hx : M * X = 0) : X = 0 := by
  have e := congrArg (fun T : Matrix I J ℂ => M⁻¹ * T) hx
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hm),
    Matrix.one_mul, Matrix.mul_zero] at e
  exact e

theorem polarR_action (W : WilsonFrame I) (h : Safe W.H) (X : Matrix I J ℂ) (r : ℝ)
    (hr : 0 < r) (hx : W.H ^ 2 * X = (r^2 : ℝ) • X) :
    polarR W * X = r • X := by
  apply sub_eq_zero.mp
  apply polar_cancel _ (polarR_add_det W h r hr)
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.one_mul, Matrix.mul_smul, ← Matrix.mul_assoc, ← sq,
    polarR_sqH W h, hx, smul_smul, sq]
  abel

theorem polar_star_det (W : WilsonFrame I) (h : Safe W.H) :
    (star W.H0).det ≠ 0 := by
  have hn : (polarR W ^ 2).det ≠ 0 := by
    rw [sq, Matrix.det_mul]
    exact mul_ne_zero (polarR_det W h) (polarR_det W h)
  rw [polarR_sq W h, Matrix.det_mul] at hn
  exact left_ne_zero_of_mul hn

theorem polar_overlap (W : WilsonFrame I) (h : Safe W.H) :
    star W.H0 * W.overlap = (1/2 : ℝ) • (star W.H0 + polarR W) := by
  have e : star W.H0 * polarU W = polarR W := by
    rw [← polarR_star W h, polarR, star_mul, star_star]
  change star W.H0 * ((1/2 : ℝ) • (1 + polarU W)) = _
  rw [Matrix.mul_smul, mul_add, mul_one, e]

theorem polar_kernel (W : WilsonFrame I) (h : Safe W.H) (X : Matrix I J ℂ) :
    W.overlap * X = 0 ↔ (star W.H0 + polarR W) * X = 0 := by
  constructor
  · intro hx
    have e := congrArg (fun Y : Matrix I J ℂ => star W.H0 * Y) hx
    rw [← Matrix.mul_assoc, polar_overlap W h, Matrix.smul_mul, Matrix.mul_zero] at e
    exact (smul_eq_zero.mp e).resolve_left (by norm_num)
  intro hx
  apply polar_cancel _ (polar_star_det W h)
  rw [← Matrix.mul_assoc, polar_overlap W h, Matrix.smul_mul, hx, smul_zero]

theorem polar_kernel_vec (W : WilsonFrame I) (h : Safe W.H) (v : I → ℂ) :
    W.overlap *ᵥ v = 0 ↔ (star W.H0 + polarR W) *ᵥ v = 0 := by
  constructor
  · intro hv
    have e := congrArg (fun w : I → ℂ => star W.H0 *ᵥ w) hv
    rw [Matrix.mulVec_mulVec, polar_overlap W h, Matrix.smul_mulVec, Matrix.mulVec_zero] at e
    exact (smul_eq_zero.mp e).resolve_left (by norm_num)
  intro hv
  by_contra ne
  apply polar_star_det W h
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨_,ne,?_⟩
  rw [Matrix.mulVec_mulVec, polar_overlap W h, Matrix.smul_mulVec, hv, smul_zero]

theorem polarR_on {N : Side} (β : ℝ) (b : Faces N) (sym : SymmetricFaces b) :
    ContinuousOn (fun U : Bkg N => polarR (rotated axes U)) (tsupport (gaugeDensity β b)) := by
  let s := tsupport (gaugeDensity β b)
  let P := twist (star (fieldU N axes))
  have pc : Continuous P := P.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have hc : ContinuousOn (fun U : Bkg N => (rotated axes U).H) s := by
    apply (pc.comp (kernel_continuous N)).continuousOn.congr
    intro U _
    exact (rotate_H axes U).symm
  have hr := (continuousOn_rsEval (n := Model N) rho_lt rho_pos.le).comp hc
    (show Set.MapsTo _ s _ from fun U hu => (support_safe β b sym U hu).2.2.good)
  have pol := ((continuousOn_const (c := (1/16 : ℝ))).smul hc).mul hr
  apply (pol.mul hc).congr
  intro U hu
  exact polarR_sign _ (support_safe β b sym U hu).2.2

theorem polarR_curve_safe (N : Side) (l : Label) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Safe (rotated axes (curve N l t)).H := by
  apply (cutPath_support 0 N (sideR l) (sideL l) (axisA l) (axisB l)).mono
  intro t ht
  exact (support_safe 0 _ (faces_sym N _ _) _ ht).2.2

theorem polarR_curve (N : Side) (l : Label) :
    ContinuousAt (fun t => polarR (rotated axes (curve N l t))) 0 := by
  have pos : 0 < gaugeDensity 0 (faces (sideR l) (sideL l)) (curve N l 0) := by
    rw [curve, cutPath_zero]
    exact links_positive 0 N _ _
  have hc : ContinuousAt (curve N l) 0 := (cutPath_cont N _ _ _ _).continuousAt
  exact ((polarR_on 0 _ (faces_sym N _ _)).continuousAt (density_interior 0 _ _ pos)).comp hc

#print axioms polarU_unitary
#print axioms polarU_R
#print axioms polarR_sign
#print axioms polarR_spectral
#print axioms polarR_star
#print axioms polarR_nonneg
#print axioms polarR_sqH
#print axioms polarR_sq
#print axioms polar_spectral_det
#print axioms polarR_det
#print axioms polarR_add_det
#print axioms polarR_add_one_det
#print axioms polar_cancel
#print axioms polarR_action
#print axioms polar_star_det
#print axioms polar_overlap
#print axioms polar_kernel
#print axioms polar_kernel_vec
#print axioms polarR_on
#print axioms polarR_curve_safe
#print axioms polarR_curve
end Actual1655.EvenFlux
