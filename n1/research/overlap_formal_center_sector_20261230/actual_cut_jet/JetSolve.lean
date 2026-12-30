import Polar
import Persistence

/-! Difference quotients of regularized solves along the physical cut path.
The polar factor is only required to be continuous. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral Filter Topology
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

theorem pauliD_curve (N : Side) (l : Label) :
    ContinuousAt (fun t => pauliD (curve N l t)) 0 := by
  let b := faces (N:=N) (sideR l) (sideL l)
  let s := tsupport (gaugeDensity 0 b)
  have pos : 0 < gaugeDensity 0 b (curve N l 0) := by
    rw [curve,cutPath_zero]
    exact links_positive 0 N _ _
  have h : ContinuousOn pauliD s := by
    let P := twist (star (fieldU N axes))
    have pc : Continuous P := P.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
    have w := overlap_on s (fun U hu => (support_safe 0 b (faces_sym N _ _) U hu).2.1)
    apply (pc.comp_continuousOn w).congr
    intro U hu
    exact (rotate_D axes U (support_cap 0 b (faces_sym N _ _) U hu)).symm
  have c : ContinuousAt (curve N l) 0 := (cutPath_cont N _ _ _ _).continuousAt
  exact (h.continuousAt (density_interior 0 b _ pos)).comp c

variable {I J : Type} [Fintype I] [DecidableEq I]

def jetMultiplier (A R : Op I) : Op I := (2:ℝ) • ((R + 1) * star A)

theorem jetMultiplier_factor [Nonempty I] (W : WilsonFrame I) (h : Safe W.H) :
    jetMultiplier W.H0 (polarR W) * W.overlap = tangential W.H0 (polarR W) := by
  rw [jetMultiplier,Matrix.smul_mul,Matrix.mul_assoc,polar_overlap W h,Matrix.mul_smul,
    smul_smul,show (2:ℝ) * (1/2) = 1 by norm_num,one_smul,tangent_factor _ _ (polarR_sq W h)]

theorem jetMultiplier_det [Nonempty I] (W : WilsonFrame I) (h : Safe W.H) :
    (jetMultiplier W.H0 (polarR W)).det ≠ 0 := by
  rw [jetMultiplier,Matrix.det_smul_of_tower,Matrix.det_mul]
  exact smul_ne_zero (pow_ne_zero _ (by norm_num : (2:ℝ) ≠ 0))
    (mul_ne_zero (polarR_add_one_det W h) (polar_star_det W h))

theorem jetMultiplier_cont (A R : ℝ → Op I) (ha : ContinuousAt A 0) (hr : ContinuousAt R 0) :
    ContinuousAt (fun t => jetMultiplier (A t) (R t)) 0 :=
  (continuousAt_const (y := (2:ℝ))).smul ((hr.add (continuousAt_const (y := (1:Op I)))).mul ha.star)

variable [Fintype J] [DecidableEq J]

theorem solve_scaled (A R D M : Op I) (X : Matrix I J ℂ) (t : ℝ)
    (unit : Xᴴ * X = 1) (fact : M * D = tangential A R)
    (det : (D + X * Xᴴ).det ≠ 0) :
    (M * (D + X * Xᴴ)) * ((t:ℂ)⁻¹ • ((D + X * Xᴴ)⁻¹ * X - X)) =
      -(R * diffCol (star A) X t + star A * diffCol A X t) := by
  have e : (D + X * Xᴴ) * ((D + X * Xᴴ)⁻¹ * X - X) = -(D * X) := by
    rw [Matrix.mul_sub,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr det),
      Matrix.one_mul,Matrix.add_mul,Matrix.mul_assoc X Xᴴ,unit,Matrix.mul_one]
    abel
  rw [Matrix.mul_smul,Matrix.mul_assoc,e,Matrix.mul_neg,← Matrix.mul_assoc,fact,
    tangential,add_comm 1,add_comm 1,Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,
    smul_neg,smul_add,diffCol,diffCol,Matrix.mul_smul,Matrix.mul_smul]

omit [Fintype J] [DecidableEq J] in
theorem rect_tendsto_solve (L : ℝ → Op I) (f : ℝ → Matrix I J ℂ) (V : Matrix I J ℂ)
    (hl : ContinuousAt L 0) (hd : (L 0).det ≠ 0)
    (hf : Tendsto (fun t => L t * f t) (𝓝[≠] 0) (𝓝 (L 0 * V))) :
    Tendsto f (𝓝[≠] 0) (𝓝 V) := by
  have ci : ContinuousAt Ring.inverse (L 0).det := by
    simpa only [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv] using
      continuousAt_inv₀ hd
  have li : ContinuousAt (fun t => (L t)⁻¹) 0 :=
    (continuousAt_matrix_inv (L 0) ci).comp hl
  have hi : Tendsto (fun t => (L t)⁻¹) (𝓝[≠] 0) (𝓝 (L 0)⁻¹) := li.continuousWithinAt
  have eq := rect_mul hi hf
  rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),Matrix.one_mul] at eq
  refine eq.congr' ?_
  have c : Continuous (fun A : Op I => A.det) := continuous_id.matrix_det
  filter_upwards [((c.continuousAt.comp hl).eventually_ne hd).filter_mono
    nhdsWithin_le_nhds] with t ht
  change (L t)⁻¹ * (L t * f t) = f t
  rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht),Matrix.one_mul]

theorem shifted_column_limit (A R D M : ℝ → Op I) (X Y V : Matrix I J ℂ)
    (ha : ContinuousAt A 0) (hr : ContinuousAt R 0) (hd : ContinuousAt D 0)
    (hm : ContinuousAt M 0) (md : (M 0).det ≠ 0) (dd : (D 0 + X * Xᴴ).det ≠ 0)
    (fact : ∀ᶠ t in 𝓝 (0 : ℝ), M t * D t = tangential (A t) (R t))
    (unit : Xᴴ * X = 1)
    (hf : Tendsto (fun t => diffCol (A t) X t) (𝓝[≠] 0) (𝓝 Y))
    (hb : Tendsto (fun t => diffCol (star (A t)) X t) (𝓝[≠] 0) (𝓝 (-Y)))
    (orth : Xᴴ * V = 0)
    (hv : tangential (A 0) (R 0) * V = -(R 0 * (-Y) + star (A 0) * Y)) :
    Tendsto (fun t : ℝ => (t:ℂ)⁻¹ • ((D t + X * Xᴴ)⁻¹ * X - X)) (𝓝[≠] 0) (𝓝 V) := by
  let S := fun t => D t + X * Xᴴ
  let L := fun t => M t * S t
  have hs : ContinuousAt S 0 := hd.add continuousAt_const
  have hl : ContinuousAt L 0 := hm.mul hs
  have ld : (L 0).det ≠ 0 := by
    rw [show L 0 = M 0 * S 0 from rfl,Matrix.det_mul]
    exact mul_ne_zero md dd
  have lv : L 0 * V = -(R 0 * (-Y) + star (A 0) * Y) := by
    rw [show L 0 = M 0 * (D 0 + X * Xᴴ) from rfl,Matrix.mul_add,fact.self_of_nhds,
      Matrix.add_mul,hv,Matrix.mul_assoc,Matrix.mul_assoc,orth,Matrix.mul_zero,
      Matrix.mul_zero,add_zero]
  apply rect_tendsto_solve L _ V hl ld
  rw [lv]
  have ar : Tendsto R (𝓝[≠] 0) (𝓝 (R 0)) := hr.continuousWithinAt
  have aa : Tendsto A (𝓝[≠] 0) (𝓝 (A 0)) := ha.continuousWithinAt
  refine ((rect_mul ar hb).add (rect_mul aa.star hf)).neg.congr' ?_
  have c : Continuous (fun Q : Op I => Q.det) := continuous_id.matrix_det
  filter_upwards [fact.filter_mono nhdsWithin_le_nhds,
    ((c.continuousAt.comp hs).eventually_ne dd).filter_mono nhdsWithin_le_nhds] with t fac dt
  exact (solve_scaled (A t) (R t) (D t) (M t) X t unit fac dt).symm

theorem solve_first (N : Side) (l : Label) (exc : exceptional l = true) (V : Plane N)
    (ha : ContinuousAt (jetA N l) 0)
    (hf : Tendsto (fun t => diffCol (jetA N l t) (cutBasis N l) t) (𝓝[≠] 0) (𝓝 (jetY N l)))
    (hb : Tendsto (fun t => diffCol (star (jetA N l t)) (cutBasis N l) t)
      (𝓝[≠] 0) (𝓝 (-jetY N l)))
    (orth : (cutBasis N l)ᴴ * V = 0)
    (hv : tangential (jetA N l 0) (polarR (rotated axes (curve N l 0))) * V =
      -(polarR (rotated axes (curve N l 0)) * (-jetY N l) + star (jetA N l 0) * jetY N l)) :
    Tendsto (fun t : ℝ => (t:ℂ)⁻¹ •
      ((shifted (cutBasis N l) (curve N l t))⁻¹ * cutBasis N l - cutBasis N l))
      (𝓝[≠] 0) (𝓝 V) := by
  let R := fun t => polarR (rotated axes (curve N l t))
  let M := fun t => jetMultiplier (jetA N l t) (R t)
  have mr : ContinuousAt M 0 := jetMultiplier_cont _ R ha (polarR_curve N l)
  have md : (M 0).det ≠ 0 := jetMultiplier_det _ (polarR_curve_safe N l).self_of_nhds
  have fact : ∀ᶠ t in 𝓝 (0:ℝ), M t * pauliD (curve N l t) = tangential (jetA N l t) (R t) :=
    (polarR_curve_safe N l).mono fun _ h => jetMultiplier_factor _ h
  obtain ⟨hp,hq⟩ := cut_effective _ (cut_spec l exc).1
  have unit : (cutBasis N l)ᴴ * cutBasis N l = 1 :=
    (resonance_frame N (sideR l) (sideL l) 2 hp hq).1
  exact shifted_column_limit (jetA N l) R (fun t => pauliD (curve N l t)) M
    (cutBasis N l) (jetY N l) V ha (polarR_curve N l) (pauliD_curve N l) mr md
    (cut_regularized N l exc).2.1 fact unit hf hb orth hv

#print axioms pauliD_curve
#print axioms jetMultiplier_factor
#print axioms jetMultiplier_det
#print axioms jetMultiplier_cont
#print axioms solve_scaled
#print axioms rect_tendsto_solve
#print axioms shifted_column_limit
#print axioms solve_first
end Actual1655.EvenFlux
