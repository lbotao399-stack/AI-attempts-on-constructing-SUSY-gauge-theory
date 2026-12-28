import LocalBounds.ScalarWave
import LocalBounds.OddProfile
import LocalBounds.OddOrders
import LocalBounds.RayAnnulus

/-!
# The quadratic scalar order on every annulus

All six profiles are fixed at unit scale. The extra square root of
energy comes from the actual dotted charge, and the factor Eρ is
removed only after the six derivatives have been recombined.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
open Displace.Terms
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {Λ : Type*} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {M : PointMultiplet q.physical V τ} {R : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {read : ℝ → V →ₗ[ℂ] Op H}
local notation "OpH" => H →L[ℂ] H
local notation "lo" => 𝓝[>] (0:ℝ)
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul




variable {L : Finset UniformGradient.Chart} {i j : Λ}

theorem Compose.scalar_direction_bound (loc : F.Local g q.positive hookTests) (a : Packet)
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (hs : ∀ f, (F.read g q.positive hookTests i f).act = scalarTest M encode v f)
    (p : Probe L) (ha : nullSample T M encode p j) (d : CompactTransfer) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ e, ∀ he : e ∈ Ioc (0:ℝ) 1, ∀ ρ : ℝ, 0 < ρ →
      ‖partialSum g he.1.le (rayWeights p.spinor)
        (operatorTest m e (atScale d e ρ) ((F.point i).block e))‖ ≤
        (e*ρ) * (K * e^2 * Real.sqrt ρ) := by
  obtain ⟨hh,hp,hw⟩ := ha
  rw [show (3:ℝ)/2 = ((1:ℕ):ℝ)+1/2 by norm_num] at hw
  obtain ⟨C,hC,bound⟩ := odd_profile g q.positive T unit mul strong motion loc hp
    (probe_axis p) hw d
  have h₀ : 0 ≤ sumCost p.spinor := by unfold sumCost; positivity
  refine ⟨sumCost p.spinor*C,by positivity,?_⟩
  intro e he ρ hρ
  refine (scalar_test_bound loc a he.1 (companion p) hs hh _).trans ?_
  refine (mul_le_mul_of_nonneg_left (bound e he ρ hρ) (by positivity)).trans_eq ?_
  calc
    _ = (Real.sqrt e)^2 * ρ * (sumCost p.spinor*C*e^2*Real.sqrt ρ) := by ring
    _ = _ := by rw [Real.sq_sqrt he.1.le]

theorem Compose.scalar_profile (loc : F.Local g q.positive hookTests) (a : Packet)
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (hs : ∀ f, (F.read g q.positive hookTests i f).act = scalarTest M encode v f)
    (p : Probe L) {labels : Fin 6 → Λ}
    (h : ∀ k, nullSample T M encode (sixAt p k) (labels k)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e ∈ Ioc (0:ℝ) 1, ∀ ρ : ℝ, 0 < ρ →
      ‖operatorTest m e (atScale UniformGradient.shell e ρ) ((F.point i).block e)‖ ≤
        C * e^(2:ℝ) * Real.sqrt ρ := by
  have h₁ (k : Fin 6) := scalar_direction_bound loc a T unit mul strong motion hs
    (sixAt p k) (h k) (rayPartition p k)
  choose K hK htest using h₁
  refine ⟨∑ k, K k,Finset.sum_nonneg (fun i _ => hK i),?_⟩
  intro e he ρ hρ
  apply le_of_mul_le_mul_left _ (mul_pos he.1 hρ)
  refine (sum_direction_bound g p he.1 hρ _).trans ?_
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,Finset.sum_mul,
    Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => htest k e he ρ hρ

#print axioms XuGap.Compose.scalar_direction_bound
#print axioms XuGap.Compose.scalar_profile
end XuGap
