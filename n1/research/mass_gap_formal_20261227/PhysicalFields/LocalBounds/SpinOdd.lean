import LocalBounds.DirectionalTest
import LocalBounds.RootKernel
import LocalBounds.SpinVacuum
import LocalBounds.SpinBoost
import LocalBounds.PositiveChart

/-!
A strict estimate for the original two columns of a physical
odd point multiplet. Neither the spectral realization nor the fixed
energy or shell data of any timelike patch are inputs.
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
    {F : Continuum.PointFamily m Λ} {b : ContDiffBump (0:ℝ)} {a c : Λ}
    (g : Generators m) (pos : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re)

local notation "lo" => 𝓝[>] (0:ℝ)

variable (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {n : Spatial} {j : ℝ} {L : Finset UniformGradient.Chart} {v : ℂ}


def Compose.spinOdd (F : PointFamily m Λ) (a : Λ) : Prop :=
  ∀ k : SU2, ∃ (r : ℕ) (l : Fin r → Λ) (z : Fin r → ℂ),
    (∀ i, F.parity (l i) = true) ∧ turnsPoint F (T k.val) a l z

def Compose.spinWeight (n : Spatial) (j : ℝ) (P : Point s) :=
  pointWeight (fun n e => T (spinBoost n e)) n j P

include unit mul strong motion in
theorem Compose.spin_odd_read (loc : F.Local g pos t) (hn : ‖n‖ = 1)
    (rot : spinOdd T F a) (wt : spinWeight T n j (F.point a)) (f : ℝ → CompactTransfer)
    {K : ℝ} (cost : ∀ᶠ e in lo, (∫ x, ‖inverseKernel (f e).test x‖) ≤ K) :
    both (physicalProj m Spectral.timelike) s.Ω (Timelike.OddRead SU2 j)
      (fun e => operatorTest m e (f e) ((F.point a).block e)) := by
  obtain ⟨X,ms,η,S,action⟩ := translation_model g pos
  let B := spinBoosts action T unit mul strong motion
  let A := spinRotations action T unit mul strong motion
  exact directional_test g pos loc B A action hn
    (fun e _ => spin_vacuum g T mul motion (spinBoost n e))
    (fun k => spin_vacuum g T mul motion k.val) rot wt f cost

include unit mul strong motion in
theorem Compose.probe_odd_read (loc : F.Local g pos t) (hn : ‖n‖ = 1)
    (rot : spinOdd T F a) (wt : spinWeight T n j (F.point a))
    (hv : v ≠ 0) (p : UniformGradient.Probe L) (ρ : ℝ) :
    both (physicalProj m Spectral.timelike) s.Ω (Timelike.OddRead SU2 j)
      (fun e => operatorTest m e (inverseAt hv p ρ e) ((F.point a).block e)) :=
  spin_odd_read g pos T unit mul strong motion loc hn rot wt (inverseAt hv p ρ)
    (Eventually.of_forall fun e => inverse_cost hv p e ρ)

omit [CompleteSpace H] in
theorem Compose.odd_high {f : ℝ → H} (h : Timelike.OddRead SU2 (3/2) f) :
    Timelike.HighRead SU2 f := by
  refine ⟨1,fun _ => f,?_,fun _ => Or.inl h⟩
  simp only [Fin.sum_univ_one,EventuallyEq.rfl]

include unit mul strong motion in
theorem Compose.probe_odd_strict (loc : F.Local g pos t) (hn : ‖n‖ = 1)
    (rot : spinOdd T F a) (wt : spinWeight T n (3/2) (F.point a))
    (hv : v ≠ 0) (p : UniformGradient.Probe L) (ρ : ℝ) :
    let R := physicalProj m Spectral.timelike
    let Y := fun e => operatorTest m e (inverseAt hv p ρ e) ((F.point a).block e)
    both R s.Ω (Timelike.HighRead SU2) Y ∧
      (fun e => pair R s.Ω (Y e)) =o[lo] (fun e => e^2 * √e) := by
  intro R Y
  have h := probe_odd_read g pos T unit mul strong motion loc hn rot wt hv p ρ
  have k : both R s.Ω (Timelike.HighRead SU2) Y := ⟨odd_high h.1,odd_high h.2⟩
  exact ⟨k,high_pair k⟩

#print axioms XuGap.Compose.spin_odd_read
#print axioms XuGap.Compose.probe_odd_read
#print axioms XuGap.Compose.odd_high
#print axioms XuGap.Compose.probe_odd_strict
end XuGap
