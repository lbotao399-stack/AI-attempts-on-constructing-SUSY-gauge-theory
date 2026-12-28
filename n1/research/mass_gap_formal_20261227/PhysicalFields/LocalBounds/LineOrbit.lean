import LocalBounds.TableRead
import LocalBounds.LineMotion
import LocalBounds.TimeSites

/-!
# Physical TestOrbit and weakSite from the original point fields

Every time smear uses the same Banach space of bounded operators.
The test parameter is the weighted matrix of the translated point
form. Differentiation is identified on every positive energy window.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
    (A : Point s) (f : TimeTest) (n : ℕ)
local notation "OpH" => H →L[ℂ] H

theorem Compose.weighted_speed (w : Spacetime) (t : ℝ) :
    weightedMap g pos f (A.order+3) (∑' p, tableVelocity g A w p t) =
      translationAction (generatorField g w) (lineOperator g pos A f (t • w)) := by
  apply s.ext
  intro e he
  let L : (OpH) →L[ℝ] (OpH) :=
    ⟨(s.compress he.le).comp ((weightedMap g pos f (A.order+3)).restrictScalars ℝ),
      weighted_cont g pos f (A.order+3) he⟩
  have h := L.hasFDerivAt.comp_hasDerivAt t (table_smooth g A w t)
  change HasDerivAt
    (fun u : ℝ => s.compress he.le (weightedMap g pos f (A.order+3) (tableValue m A (u • w))))
    (s.compress he.le (weightedMap g pos f (A.order+3) (∑' p, tableVelocity g A w p t))) t at h
  simp_rw [table_read] at h
  exact h.unique (line_derivative g pos A f he w t)

def Compose.lineOrbit (w : Spacetime) : TestOrbit (generatorField g w)
    (fun t : ℝ => lineOperator g pos A f (t • w)) (OpH) where
  test t := tableValue m A (t • w)
  speed t := ∑' p, tableVelocity g A w p t
  field := (weightedMap g pos f (A.order+3)).restrictScalars ℝ
  smooth := table_smooth g A w
  value t := table_read g pos A f (t • w)
  covariance t := weighted_speed g pos A f w t

theorem Compose.site_orbit (w : Momentum) (j : ℕ) :
    weakOrbit (OpH) (generatorField g (coordinates w))
      (fun t : ℝ => siteRead g pos A j (coordinates (t • w))) := by
  simp_rw [map_smul]
  exact ⟨lineOrbit g pos A (siteTest j) (coordinates w),weighted_weak g pos (siteTest j) _⟩

variable {S Λ : Type*} {F : PointFamily m Λ} {q : Charges g F.grade}
    {ℓ : Fin 4 → Λ} {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {x : ℕ → ℝ → physicalSite q z w}

theorem Compose.component_weak (h : siteComponents F ℓ v x) (j : ℕ) :
    weakSite (OpH) v (x j) := by
  unfold weakSite
  simp_rw [fun t => (h j t).1,fun t => (h j t).2.1,
    fun t => (h j t).2.2.1,fun t => (h j t).2.2.2]
  exact ⟨site_orbit g q.positive _ w j,site_orbit g q.positive _ w j,
    orbit_curve (site_orbit g q.positive _ w j),orbit_curve (site_orbit g q.positive _ w j)⟩

#print axioms XuGap.Compose.weighted_speed
#print axioms XuGap.Compose.site_orbit
#print axioms XuGap.Compose.component_weak
end XuGap
