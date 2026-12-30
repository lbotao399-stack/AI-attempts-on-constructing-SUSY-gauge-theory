import Resonance

/-! Rank-four regularization of the actual massless Dirac matrix at a cut. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

open Filter Topology
variable {N : Side}

def pauliD (U : Bkg N) : Op (Model N) := (rotated axes U).overlap
abbrev Plane (N : Side) := Matrix (Model N) SpinIdx ℂ

def shifted (X : Plane N) (U : Bkg N) : Op (Model N) := pauliD U + X * Xᴴ

/-- Exactly zero at the resonant field. No square root of a determinant occurs. -/
def small (X : Plane N) (U : Bkg N) : Op SpinIdx :=
  1 - Xᴴ * (shifted X U)⁻¹ * X

theorem regularized (X : Plane N) (U : Bkg N)
    (unit : Xᴴ * X = 1) (dx : pauliD U * X = 0) (xd : Xᴴ * pauliD U = 0)
    (total : ∀ v, pauliD U *ᵥ v = 0 → Xᴴ *ᵥ v = 0 → v = 0) :
    (shifted X U).det ≠ 0 ∧ small X U = 0 := by
  have one : Xᴴ * shifted X U = Xᴴ := by
    rw [shifted,Matrix.mul_add,xd,zero_add,← Matrix.mul_assoc,unit,Matrix.one_mul]
  have good : (shifted X U).det ≠ 0 := by
    intro z
    obtain ⟨v,ne,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr z
    have r : Xᴴ *ᵥ v = 0 := by
      rw [← one,← Matrix.mulVec_mulVec,h,Matrix.mulVec_zero]
    rw [shifted,Matrix.add_mulVec,← Matrix.mulVec_mulVec,r,Matrix.mulVec_zero,add_zero] at h
    exact ne (total v h r)
  have two : shifted X U * X = X := by
    rw [shifted,Matrix.add_mul,dx,zero_add,Matrix.mul_assoc,unit,Matrix.mul_one]
  have inv : (shifted X U)⁻¹ * X = X := calc
    _ = (shifted X U)⁻¹ * (shifted X U * X) := by rw [two]
    _ = X := by rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr good),
      Matrix.one_mul]
  exact ⟨good,by rw [small,Matrix.mul_assoc,inv,unit,sub_self]⟩

theorem det_reduce (X : Plane N) (U : Bkg N) (h : (shifted X U).det ≠ 0) :
    (pauliD U).det = (shifted X U).det * (small X U).det := by
  let A := shifted X U
  have f : pauliD U = A * (1 - A⁻¹ * X * Xᴴ) := by
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc A,← Matrix.mul_assoc A,
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr h),Matrix.one_mul]
    exact (add_sub_cancel_right _ _).symm
  rw [f,Matrix.det_mul,Matrix.det_one_sub_mul_comm,← Matrix.mul_assoc Xᴴ]
  rfl

theorem small_injective (X : Plane N) (U : Bkg N) (h : (shifted X U).det ≠ 0)
    (hs : (small X U).det ≠ 0) : kernelDim U 0 = 0 := by
  have det : (pauliD U).det ≠ 0 := by rw [det_reduce X U h]; exact mul_ne_zero h hs
  have ker : LinearMap.ker (Matrix.mulVecLin (pauliD U)) = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra ne
    exact det (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,ne,hv⟩)
  rw [kernelDim,zero_smul,sub_zero,← pauliD,ker]
  simp

theorem shifted_near (β : ℝ) (b : Faces N) (sym : SymmetricFaces b) (X : Plane N)
    (U : Bkg N) (hp : 0 < gaugeDensity β b U) (hd : (shifted X U).det ≠ 0) :
    ∀ᶠ V in 𝓝 U, V ∈ tsupport (gaugeDensity β b) ∧ (shifted X V).det ≠ 0 := by
  let s := tsupport (gaugeDensity β b)
  have mem : s ∈ 𝓝 U := by
    have g := (gaugeDensity_cont β b).isOpen_support.mem_nhds (Function.mem_support.mpr hp.ne')
    exact mem_of_superset g subset_closure
  have D : ContinuousOn pauliD s := by
    have w := overlap_on s (fun V hv => (support_safe β b sym V hv).2.1)
    let P := twist (star (fieldU N axes))
    have pc : Continuous P := P.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
    apply (pc.comp_continuousOn w).congr
    intro V hv
    exact (rotate_D axes V (support_cap β b sym V hv)).symm
  have a : ContinuousAt (shifted X) U :=
    (D.continuousAt mem).add continuousAt_const
  have c : Continuous (fun M : Op (Model N) => M.det) := continuous_id.matrix_det
  exact (eventually_mem_set.mpr mem).and ((c.continuousAt.comp a).eventually_ne hd)

theorem lift_from_limit (β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (X : Plane N) (path : ℝ → Bkg N) (hc : ContinuousAt path 0)
    (hp : 0 < gaugeDensity β b (path 0)) (hd : (shifted X (path 0)).det ≠ 0)
    (K : Op SpinIdx) (hk : K.det ≠ 0)
    (limit : Tendsto (fun t : ℝ => ((t:ℂ)^2)⁻¹ • small X (path t)) (𝓝[≠] 0) (𝓝 K)) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), path t ∈ tsupport (gaugeDensity β b) ∧ kernelDim (path t) 0 = 0 := by
  have d : Continuous (fun M : Op SpinIdx => M.det) := continuous_id.matrix_det
  have ne := limit.eventually (d.continuousAt.eventually_ne hk)
  have cl : Tendsto path (𝓝[≠] (0:ℝ)) (𝓝 (path 0)) := hc.continuousWithinAt
  have reg := cl.eventually (shifted_near β b sym X (path 0) hp hd)
  filter_upwards [ne,reg] with t ht ht'
  refine ⟨ht'.1,small_injective X (path t) ht'.2 ?_⟩
  intro zero
  apply ht
  rw [Matrix.det_smul,zero,mul_zero]

#print axioms regularized
#print axioms det_reduce
#print axioms small_injective
#print axioms shifted_near
#print axioms lift_from_limit
end Actual1655.EvenFlux
