import LocalBounds.RadiusEven
import LocalBounds.WholeDomain
import LocalBounds.SpinEven

/-!
An operational expression for a boost weight at separated points,
and the exact radius reindexing needed in testSix. The simultaneous
limit in the matrix element concerns an ordered product on D.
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


def Compose.wordBoost (n : Spatial) (j : ℝ) (P : ℕ → Ops D) : Prop :=
  ∀ e ∈ Ioc (0:ℝ) 1, ∀ u v x y : D, T (spinBoost n e) u = (x:H) →
    T (spinBoost n e) v = (y:H) →
      Tendsto (fun i => ⟪u,(P i).act v⟫_ℂ - packetWeight j e * ⟪x,(P i).act y⟫_ℂ)
        atTop (𝓝 0)

theorem Compose.word_weight (m : Motion s) (h : wholeBounds s P M N)
    (hw : wordBoost T n j P) : spinWeight T n j (limitPoint m h) := by
  intro e he u v x y hx hy
  apply sub_eq_zero.mp
  exact tendsto_nhds_unique ((word_form_limit m h u v).sub
    ((word_form_limit m h x y).const_mul (packetWeight j e))) (hw e he u v x y hx hy)

theorem Compose.both_even_radius {R : UniformGradient.Op H} {Ω : H} {X : ℝ → UniformGradient.Op H} (hr : 1 ≤ r)
    (h : both R Ω (Timelike.EvenRead SU2 j) X) :
    both R Ω (Timelike.EvenRead SU2 j) (fun u => X (u/r)) := by
  constructor
  · simpa only [one_smul] using even_radius hr (1:ℂ) h.1
  · simpa only [one_smul] using even_radius hr (1:ℂ) h.2

#print axioms XuGap.Compose.word_weight
#print axioms XuGap.Compose.both_even_radius
end XuGap
