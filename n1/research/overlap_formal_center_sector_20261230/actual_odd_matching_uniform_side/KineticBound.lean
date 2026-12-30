import KineticPair

/-! A trial estimate using only an exact scalar ground vector and
a negative spin eigenspace. No approximate polar factor is needed. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem tested_acts (A : Op I) (v : I → ℂ) (μ : ℝ)
    (hv : A *ᵥ v = μ • v) : tested A v = μ * (star v ⬝ᵥ v).re := by
  unfold tested
  rw [hv,dotProduct_smul,Complex.smul_re,smul_eq_mul]

omit [DecidableEq I] in
theorem tested_sq (A : Op I) (v : I → ℂ) (μ : ℝ)
    (hv : A *ᵥ v = μ • v) : tested (A*A) v = μ^2 * (star v ⬝ᵥ v).re := by
  apply tested_acts
  rw [← Matrix.mulVec_mulVec,hv,Matrix.mulVec_smul,hv,smul_smul,sq]

variable (W : WilsonFrame I)

theorem diagonal_jensen (i j : Axis) :
    lapPair W i j * lapPair W i j ≤ (2:ℝ) • diagSq W i j := by
  rw [← sub_nonneg]
  apply le_trans (star_mul_self_nonneg (W.lap i - W.lap j))
  rw [star_sub,(W.lap_sa i).star_eq,(W.lap_sa j).star_eq,lapPair,diagSq]
  simp only [add_mul,mul_add,sub_mul,mul_sub]
  exact le_of_eq (by module)

theorem kinetic_trial (θ μ : ℝ) (hp : 0 < θ) (hu : θ ≤ 16/1000)
    (ground : μ ≤ θ/2 - θ^2/64)
    (i j : Axis) (ne : i ≠ j) (hw : W.T i * W.T j = thetaQ θ • (W.T j * W.T i))
    (v : I → ℂ) (low : planeJ W i j *ᵥ v = -v)
    (hv : lapPair W i j *ᵥ v = μ • v) :
    tested (-(kineticPair W i j * kineticPair W i j)) v ≤
      11/32 * θ^2 * (star v ⬝ᵥ v).re := by
  let L := lapPair W i j
  let C := fun k => 1-W.lap k
  have e : C i * C j + C j * C i =
      (2:ℝ) • (1:Op I) - (2:ℝ) • L + L*L - diagSq W i j := by
    unfold C L lapPair diagSq
    simp only [add_mul,mul_add,sub_mul,mul_sub,one_mul,mul_one]
    module
  have a : tested ((C i * C j + C j * C i) * planeJ W i j) v =
      -tested (C i * C j + C j * C i) v := by
    unfold tested
    rw [← Matrix.mulVec_mulVec,low,Matrix.mulVec_neg,dotProduct_neg,Complex.neg_re]
  obtain ⟨l,r⟩ := thetaA_bounds θ hp hu
  have k : thetaA θ ≤ 2 := by linarith
  have t := mul_le_mul_of_nonneg_right
    (trial_skew_bound θ (thetaA θ) μ (μ^2/2) hp.le l k ground le_rfl) (tested_nonneg v)
  have jj := tested_mono (diagonal_jensen W i j) v
  rw [tested_sq _ _ μ hv,tested_smul] at jj
  have y := mul_le_mul_of_nonneg_left jj (show 0 ≤ 1-thetaTan θ by unfold thetaA at k; linarith)
  have id := kinetic_identity W θ hp hu i j ne hw
  dsimp only at id
  rw [id,tested_add,tested_smul,a,e]
  simp only [tested_sub,tested_add,tested_smul,tested_one,tested_acts _ _ _ hv,
    tested_sq _ _ _ hv,L]
  unfold thetaA at t
  linarith only [t,y]

#print axioms tested_acts
#print axioms tested_sq
#print axioms diagonal_jensen
#print axioms kinetic_trial
end Actual1655.EvenFlux
