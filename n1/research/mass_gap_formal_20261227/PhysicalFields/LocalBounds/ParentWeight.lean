import LocalBounds.WholeVariation
import LocalBounds.EvenWord
import LocalBounds.VariationWeight

/-!
Only the boost law of the parent is needed, in addition to the
given transformation of the two physical supercharges. The inner
odd forms, boost weights and tested packets are all constructed.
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


def Compose.rayWeightLaw (n : Spatial) (z : UniformGradient.Z) :=
  let U := fun n e => T (spinBoost n e)
  actionWeight U n (1/2) (rayOp q z).act ∧
  actionWeight U n (1/2) (rayOp q z).dagger.act

include unit mul strong motion in
theorem Compose.parent_word_read (loc : F.Local g q.positive t) (hn : ‖n‖ = 1)
    (turn : ∀ k : SU2, turnsFamily F (T k.val)) (var : rawVariations F q)
    (hv : v ≠ 0) (p : UniformGradient.Probe L) (hρ : 0 < ρ)
    (hw : wholeBounds s P M N) (hp : ∀ i, LinePoly F g q.positive (diamond 0 R) false (P i))
    (law : rayWeightLaw q T n p.spinor) (wt : spinWeight T n j (limitPoint m hw)) :
    both (physicalProj m Spectral.timelike) s.Ω (Timelike.EvenRead SU2 j)
      (fun e => operatorTest m e (inverseAt hv p ρ e) (wordValue s P e)) := by
  have h := ray_variations q (companion p) hw
  exact even_word_read q T unit mul strong motion loc hn turn var hv p hρ hw hp
    (variation_weight h.1 wt law.1 law.2) (variation_weight h.2 wt law.2 law.1)

#print axioms XuGap.Compose.parent_word_read
end XuGap
