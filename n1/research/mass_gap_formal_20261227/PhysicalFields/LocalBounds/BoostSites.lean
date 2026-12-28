import LocalBounds.BoostCore
import LocalBounds.SkewProduct
import LocalBounds.WordBoost

/-!
# Boost covariance of the separated ordered words from two point laws

The original boost fixes the two centers but tilts the common direction.
Keep the same energy cut, the same time kernels and both exterior
vectors throughout. The change of direction is eliminated by C2.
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

theorem Compose.site_curve (P : Point s) (x : Spacetime) (i : ℕ) :
    curveRead m P (siteTest i) (linePath x (Continuum.basis 0)) (siteRead g pos P i x) := by
  intro u v
  change ⟪u,(Continuum.Chart.line x).smear g pos P (siteTest i) v⟫_ℂ = _
  rw [Continuum.Chart.weak]
  rfl

include motion in
theorem Compose.tilted_site (P : Point s) (wt : spinWeight T n j P)
    (he : e ∈ Ioc (0:ℝ) 1) (fix : spinTest (spinBoost n e) x = x)
    (h : mapsBands s (T (spinBoost n e)) (e+1/e))
    (realize : ∀ u : D, T (spinBoost n e) u = (U u:H)) (i : ℕ) :
    curveRead m P (siteTest i) (linePath x (spinTest (spinBoost n e) (Continuum.basis 0)))
      (packetWeight j e • pullOp U (siteRead g pos P i x)) := by
  have hw (u v : D) : P.form u v = packetWeight j e * P.form (U u) (U v) :=
    wt e he u v _ _ (realize u) (realize v)
  have he₀ := he.1
  have out := image_curve h (by positivity) realize (spinTest (spinBoost n e))
    (motion _) _ hw (site_curve g pos P x i)
  simpa only [linePath,map_add,map_smul,fix] using out

include unit mul strong motion in
theorem Compose.ordered_boost (loc : F.Local g pos t) (p : UniformGradient.Probe L)
    (hr : 1 ≤ r) (a b : Λ)
    (ha : spinWeight T (rayAxis p.spinor) j (F.point a))
    (hb : spinWeight T (rayAxis p.spinor) j' (F.point b)) :
    wordBoost T (rayAxis p.spinor) (j+j') (orderedWord g pos F a b p.w r) := by
  intro e he u v u' v' hu hv
  obtain ⟨h,U,hU⟩ := boost_core g pos T unit mul strong motion (probe_axis p) he.1
  have eu : u' = U u := Subtype.ext (hu.symm.trans (hU _))
  have ev : v' = U v := Subtype.ext (hv.symm.trans (hU _))
  rw [eu,ev]
  have sep := site_separation p.spatial p.unit hr (show false ≠ true by decide)
  have hs := skew_pair_limit g pos loc a b sep
    (site_curve g pos (F.point a) _)
    (tilted_site g pos T motion (F.point a) ha he (axis_centres p he.1 r false) h hU)
    (site_curve g pos (F.point b) _)
    (tilted_site g pos T motion (F.point b) hb he (axis_centres p he.1 r true) h hU) u v
  refine hs.congr fun i => ?_
  rw [pull_product]
  rfl

#print axioms XuGap.Compose.site_curve
#print axioms XuGap.Compose.tilted_site
#print axioms XuGap.Compose.ordered_boost
end XuGap
