import LocalBounds.WeylLaw
import LocalBounds.WordBoost

/-!
Identify the even collision source by actual approximating local
words. The physical source need only equal their cut limit in the
punctured neighborhood used by the strict estimate.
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
    {g : Generators m} (q : Charges g F.grade)

local notation "lo" => 𝓝[>] (0:ℝ)

variable (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {n : Spatial} {ρ : ℝ} {j : ℝ} {L : Finset UniformGradient.Chart} {v : ℂ}


variable {P : ℕ → Ops D} {M R : ℝ} {N : ℕ}

open UniformGradient Displace.Terms
variable {r : ℝ}


include unit mul strong motion in
theorem Compose.even_source (loc : F.Local g q.positive t)
    (turn : ∀ k : SU2, turnsFamily F (T k.val)) (var : rawVariations F q)
    (law : dottedLaw q T) (hv : v ≠ 0) (p : Probe L) (hρ : 0 < ρ)
    (h : wholeBounds s P M N) (hp : ∀ i, LinePoly F g q.positive (diamond 0 R) false (P i))
    (wt : wordBoost T (rayAxis p.spinor) j P) {X : ℝ → H →L[ℂ] H}
    (hx : X =ᶠ[lo] wordValue s P) :
    both (physicalProj m Spectral.timelike) s.Ω (Timelike.EvenRead SU2 j)
      (fun e => operatorTest m e (inverseAt hv p ρ e) (X e)) := by
  have a := parent_word_read q T unit mul strong motion loc (probe_axis p) turn var hv p hρ h hp
    (weyl_weights q T unit mul strong motion law p) (word_weight T m h wt)
  constructor
  · refine even_congr a.1 ?_
    filter_upwards [hx] with e he
    rw [he]
  · refine even_congr a.2 ?_
    filter_upwards [hx] with e he
    rw [he]

#print axioms XuGap.Compose.even_source
end XuGap
