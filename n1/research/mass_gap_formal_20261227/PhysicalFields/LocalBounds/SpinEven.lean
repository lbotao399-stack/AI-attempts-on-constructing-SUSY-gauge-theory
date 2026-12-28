import LocalBounds.EvenColumns
import LocalBounds.TestVariations
import LocalBounds.SpinOdd
import LocalBounds.PhysicalProjection

/-!
Strict two-column estimates on the same physical timelike spectrum.
The odd descendants are prescribed on the original point forms,
with the two variations in opposite orders. No projection, shell,
compressed superalgebra or reciprocal-patch estimate is requested.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral Asymptotics
open Continuum

set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {Λ W : Type*} [AddCommGroup W] [Module ℝ W] {t : Continuum.Tests W}
    {F : Continuum.PointFamily m Λ} {b : ContDiffBump (0:ℝ)} {a c d : Λ}
    {g : Generators m} {φ : Grading s} (q : Charges g φ)

local notation "lo" => 𝓝[>] (0:ℝ)

variable (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {n : Spatial} {ρ : ℝ} {j : ℝ} {L : Finset UniformGradient.Chart} {v : ℂ}


include unit mul strong motion in
theorem Compose.timelike_charge (e : ℝ) (he : 0 < e) (i : Fin 2) :
    Commute (physicalProj m Spectral.timelike) (q.physical.cutQ q.cut he.le i) ∧
    Commute (physicalProj m Spectral.timelike) (q.physical.cutBar q.cut he.le i) := by
  obtain ⟨Ω,ms,μ,S,action⟩ := translation_model g q.positive
  exact physical_proj_charge q (spinBoosts action T unit mul strong motion) action
    meas_timelike he.le i

include unit mul strong motion in
theorem Compose.probe_even_read (loc : F.Local g q.positive t) (hn : ‖n‖ = 1)
    (hv : v ≠ 0) (p : UniformGradient.Probe L) (hρ : 0 < ρ) (A : Point s)
    (hc : formVariation A (F.point c) (undottedCharge q.physical p.spinor)
      (spinCharge q.physical p.spinor))
    (hd : formVariation A (F.point d) (spinCharge q.physical p.spinor)
      (undottedCharge q.physical p.spinor))
    (rc : spinOdd T F c) (rd : spinOdd T F d)
    (wc : spinWeight T n (j+1/2) (F.point c)) (wd : spinWeight T n (j+1/2) (F.point d)) :
    both (physicalProj m Spectral.timelike) s.Ω (Timelike.EvenRead SU2 j)
      (fun e => operatorTest m e (inverseAt hv p ρ e) (A.block e)) := by
  have hx := spin_odd_read g q.positive T unit mul strong motion loc hn rc wc (innerTest hv p ρ)
    (Eventually.of_forall fun e => inner_cost hv p ρ e)
  have hy := spin_odd_read g q.positive T unit mul strong motion loc hn rd wd (innerTest hv p ρ)
    (Eventually.of_forall fun e => inner_cost hv p ρ e)
  exact even_columns q (timelike_charge q T unit mul strong motion) hv p hρ A.block
    (Eventually.of_forall fun e he =>
      test_point_variations q (companion p) he (innerTest hv p ρ e) hc hd) hx hy

include unit mul strong motion in
theorem Compose.probe_even_strict (loc : F.Local g q.positive t) (hn : ‖n‖ = 1)
    (hv : v ≠ 0) (p : UniformGradient.Probe L) (hρ : 0 < ρ) (A : Point s)
    (hc : formVariation A (F.point c) (undottedCharge q.physical p.spinor)
      (spinCharge q.physical p.spinor))
    (hd : formVariation A (F.point d) (spinCharge q.physical p.spinor)
      (undottedCharge q.physical p.spinor))
    (rc : spinOdd T F c) (rd : spinOdd T F d)
    (wc : spinWeight T n (5/2) (F.point c)) (wd : spinWeight T n (5/2) (F.point d)) :
    let R := physicalProj m Spectral.timelike
    let X := fun e => operatorTest m e (inverseAt hv p ρ e) (A.block e)
    both R s.Ω (Timelike.EvenRead SU2 2) X ∧
      (fun e => pair R s.Ω (X e)) =o[lo] (fun e => e^3) := by
  intro R X
  rw [show (5:ℝ)/2 = 2+1/2 by norm_num] at wc wd
  have h := probe_even_read q T unit mul strong motion loc hn hv p hρ A hc hd rc rd wc wd
  exact ⟨h,even_pair h⟩

#print axioms XuGap.Compose.timelike_charge
#print axioms XuGap.Compose.probe_even_read
#print axioms XuGap.Compose.probe_even_strict
end XuGap
