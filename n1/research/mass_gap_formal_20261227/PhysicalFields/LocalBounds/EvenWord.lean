import LocalBounds.OddWord
import LocalBounds.SpinEven
import LocalBounds.BracketBounds
import LocalBounds.ChiralPoly

/-!
Construct the two inner odd variations of an arbitrary even word,
including the reflected adjoint column, from the same raw real
variations. The boost laws are left explicit at this stage.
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


include unit mul strong motion in
theorem Compose.even_word_read (loc : F.Local g q.positive t) (hn : ‖n‖ = 1)
    (turn : ∀ k : SU2, turnsFamily F (T k.val)) (var : rawVariations F q)
    (hv : v ≠ 0) (p : UniformGradient.Probe L) (hρ : 0 < ρ)
    (hw : wholeBounds s P M N) (hp : ∀ i, LinePoly F g q.positive (diamond 0 R) false (P i))
    (wh : spinWeight T n (j+1/2) (limitPoint m (ray_bounds q (companion p) hw).1))
    (wb : spinWeight T n (j+1/2) (limitPoint m (ray_bounds q (companion p) hw).2)) :
    both (physicalProj m Spectral.timelike) s.Ω (Timelike.EvenRead SU2 j)
      (fun e => operatorTest m e (inverseAt hv p ρ e) (wordValue s P e)) := by
  have h := chiral_sequence g q.positive var p.spinor hp
  have hs := ray_bounds q (companion p) hw
  have hx := spin_word_read g q.positive T unit mul strong motion loc hn turn hs.1 h.1 wh
    (innerTest hv p ρ) (Eventually.of_forall fun e => inner_cost hv p ρ e)
  have hy := spin_word_read g q.positive T unit mul strong motion loc hn turn hs.2 h.2 wb
    (innerTest hv p ρ) (Eventually.of_forall fun e => inner_cost hv p ρ e)
  exact even_columns q (timelike_charge q T unit mul strong motion) hv p hρ (wordValue s P)
    (Eventually.of_forall fun e he => test_variations q (companion p) he (innerTest hv p ρ e)
      (ray_limits q (companion p) hw he)) hx hy

#print axioms XuGap.Compose.even_word_read
end XuGap
