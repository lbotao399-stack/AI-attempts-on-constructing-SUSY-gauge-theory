import LocalBounds.NearPaths
import LocalBounds.BoostSites

/-!
# All positive separations and the uncentered single terms

A single field centered at a fixed point of the boost also has the
required covariance. It will account for the two extra scalar vacuum
terms in the uncentered radial product.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral Asymptotics
open Continuum

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {Λ W : Type*} [AddCommGroup W] [Module ℝ W] {t : Continuum.Tests W}
    {F : Continuum.PointFamily m Λ} {b : ContDiffBump (0:ℝ)} {a c : Λ}
    (g : Generators m) (pos : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re)

local notation "lo" => 𝓝[>] (0:ℝ)

variable (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {n : Spatial} {j : ℝ} {L : Finset UniformGradient.Chart} {v : ℂ}

variable {r e j' : ℝ} {x y : Spacetime} {U : D ≃ₗᵢ[ℂ] D}

include unit mul strong motion in
theorem Compose.inward_boost (loc : F.Local g pos t) (p : UniformGradient.Probe L)
    (hr : 0 < r) (a b : Λ)
    (ha : spinWeight T (rayAxis p.spinor) j (F.point a))
    (hb : spinWeight T (rayAxis p.spinor) j' (F.point b)) :
    wordBoost T (rayAxis p.spinor) (j+j') (orderedWord g pos F a b p.w r) := by
  intro e he u v u' v' hu hv
  obtain ⟨h,U,hU⟩ := boost_core g pos T unit mul strong motion (probe_axis p) he.1
  have eu : u' = U u := Subtype.ext (hu.symm.trans (hU _))
  have ev : v' = U v := Subtype.ext (hv.symm.trans (hU _))
  rw [eu,ev]
  obtain ⟨k,hk⟩ := rayFloor_small hr
  have sep := inward_separation k p.spatial p.unit hk (show false ≠ true by decide)
  have hs := near_pair_limit g pos loc a b sep
    (site_curve g pos (F.point a) _)
    (tilted_site g pos T motion (F.point a) ha he (axis_centres p he.1 r false) h hU)
    (site_curve g pos (F.point b) _)
    (tilted_site g pos T motion (F.point b) hb he (axis_centres p he.1 r true) h hU) u v
  refine hs.congr fun i => ?_
  rw [pull_product]
  rfl


theorem Compose.site_whole (P : Point s) (x : Spacetime) :
    wholeBounds s (fun i => siteRead g pos P i x) P.cost P.order := by
  refine ⟨P.nonneg,fun d hd => ⟨(site_cut_limit g pos P hd x).cauchySeq,fun i => ?_⟩⟩
  exact (curve_growth (site_curve g pos P x i) (line_cont _ _)).2 _ hd

include unit mul strong motion in
theorem Compose.single_boost (p : UniformGradient.Probe L) (P : Point s)
    (wt : spinWeight T (rayAxis p.spinor) j P) (i : Bool) (r : ℝ) :
    wordBoost T (rayAxis p.spinor) j (fun k => siteRead g pos P k (sitePosition p.w r i)) := by
  intro e he u v u' v' hu hv
  obtain ⟨h,U,hU⟩ := boost_core g pos T unit mul strong motion (probe_axis p) he.1
  have eu : u' = U u := Subtype.ext (hu.symm.trans (hU _))
  have ev : v' = U v := Subtype.ext (hv.symm.trans (hU _))
  rw [eu,ev]
  let X := fun k => siteRead g pos P k (sitePosition p.w r i)
  let Y := fun k => packetWeight j e • pullOp U (X k)
  have hz := vanish_form m (P:=fun k => lineError k (X k) (Y k))
    (Eventually.of_forall fun k => line_error_cost (g:=g) (site_curve g pos P _ k)
      (tilted_site g pos T motion P wt he (axis_centres p he.1 r i) h hU k)) width_zero u v
  refine hz.congr fun k => ?_
  change ((2:ℂ)^k)⁻¹ * ⟪u,(2:ℂ)^k • ((X k).act v - packetWeight j e •
    (pullOp U (X k)).act v)⟫_ℂ = _
  rw [inner_smul_right,inv_mul_cancel_left₀ (pow_ne_zero k (by norm_num : (2:ℂ) ≠ 0)),
    inner_sub_right,inner_smul_right,pull_form]

#print axioms XuGap.Compose.inward_boost
#print axioms XuGap.Compose.site_whole
#print axioms XuGap.Compose.single_boost
end XuGap
