import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.Module

namespace Step17Source.Occupied.Marked
open Filter Topology
noncomputable section
set_option maxHeartbeats 500000
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Uniform diagonal bounds for a symmetric bilinear map control the
genuine nested operator norm. Polarization uses only half-sum and
half-difference of two unit vectors, hence the same unit-ball budget. -/
theorem actualNativeSymmetricDiagonalOperatorPrice432
    (H : X →L[ℝ] X →L[ℝ] Y) (M : ℝ) (hM : 0 ≤ M)
    (hs : ∀ u w, H u w = H w u)
    (hD : ∀ u, ‖u‖ ≤ 1 → ‖H u u‖ ≤ M) :
    ‖H‖ ≤ 2*M := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro u hu
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro w hw
  let p : X := (1/2:ℝ) • (u+w)
  let q : X := (1/2:ℝ) • (u-w)
  have hp : ‖p‖ ≤ 1 := by
    dsimp [p]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    have h := norm_add_le u w
    rw [hu,hw] at h
    linarith
  have hq : ‖q‖ ≤ 1 := by
    dsimp [q]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    have h := norm_sub_le u w
    rw [hu,hw] at h
    linarith
  have hpol : H u w = H p p-H q q := by
    dsimp [p,q]
    simp only [map_smul, map_add, map_sub, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, hs w u]
    module
  rw [hpol]
  calc
    _ ≤ ‖H p p‖+‖H q q‖ := norm_sub_le _ _
    _ ≤ M+M := add_le_add (hD p hp) (hD q hq)
    _ = 2*M := by ring

/-- Genuine local C² implies the directional line derivative and second
directional derivative are the actual first and nested Fréchet actions. -/
theorem actualNativeLocalRealLineFDeriv432 (f : X → Y) (v u : X)
    (hf : ContDiffAt ℝ 2 f v) :
    deriv (fun t:ℝ=>f (v+t • u)) 0=fderiv ℝ f v u ∧
    iteratedDeriv 2 (fun t:ℝ=>f (v+t • u)) 0=fderiv ℝ (fderiv ℝ f) v u u := by
  let l := fun t:ℝ=>v+t • u
  have hl(t:ℝ):HasDerivAt l u t:=by
    simpa [l,one_smul] using ((hasDerivAt_id t).smul_const u).const_add v
  have hl0 : l 0 = v := by simp [l]
  have ht : Tendsto l (𝓝 0) (𝓝 v) := by
    rw [← hl0]
    exact (hl 0).continuousAt
  have he : deriv (fun t:ℝ=>f (l t)) =ᶠ[𝓝 0] (fun t=>fderiv ℝ f (l t) u) := by
    filter_upwards [ht.eventually (hf.eventually (by simp))] with t ht'
    exact (HasFDerivAt.comp_hasDerivAt t (ht'.differentiableAt (by norm_num)).hasFDerivAt (hl t)).deriv
  constructor
  · simpa only [l,zero_smul,add_zero] using he.eq_of_nhds
  · change iteratedDeriv (1+1) (fun t:ℝ=>f (v+t • u)) 0=_
    rw [iteratedDeriv_succ,iteratedDeriv_one]
    change deriv (deriv (fun t:ℝ=>f (l t))) 0=_
    rw [he.deriv_eq]
    have hfd:ContDiffAt ℝ 1 (fderiv ℝ f) v:=hf.fderiv_right (by norm_num)
    have hfd0 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) v) (l 0) := by
      rw [hl0]
      exact (hfd.differentiableAt (by norm_num)).hasFDerivAt
    have h := HasFDerivAt.comp_hasDerivAt (0:ℝ) hfd0 (hl 0)
    have hh := h.clm_apply (hasDerivAt_const 0 u)
    simpa only [l,Function.comp_def,zero_smul,add_zero,map_zero] using hh.deriv

/-- A genuine local C² physical term, with uniform unit-ball line prices,
has the actual operator-norm derivative prices used by the C² series. -/
theorem actualNativeLocalLineToFDerivPrice432 (f : X → Y) (v : X)
    (hf : ContDiffAt ℝ 2 f v) (B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h1 : ∀ u, ‖u‖ ≤ 1 → ‖deriv (fun t:ℝ=>f (v+t•u)) 0‖ ≤ B)
    (h2 : ∀ u, ‖u‖ ≤ 1 → ‖iteratedDeriv 2 (fun t:ℝ=>f (v+t•u)) 0‖ ≤ C) :
    ‖fderiv ℝ f v‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ f) v‖ ≤ 2*C := by
  constructor
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm hB
    intro u hu
    rw [← (actualNativeLocalRealLineFDeriv432 f v u hf).1]
    exact h1 u hu.le
  · apply actualNativeSymmetricDiagonalOperatorPrice432 _ C hC
    · exact (hf.isSymmSndFDerivAt (by simp)).eq
    · intro u hu
      rw [← (actualNativeLocalRealLineFDeriv432 f v u hf).2]
      exact h2 u hu
#print axioms actualNativeSymmetricDiagonalOperatorPrice432
#print axioms actualNativeLocalRealLineFDeriv432
#print axioms actualNativeLocalLineToFDerivPrice432
end
end Step17Source.Occupied.Marked
