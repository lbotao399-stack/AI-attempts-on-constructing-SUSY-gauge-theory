import LocalBounds.OddDivided
import LocalBounds.HighSum

/-!
# The entire odd remainder on the physical cut

The eventual equality of the tensor sum is used once, before selecting
the radius. There is a single constant for all positive radii.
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


include unit mul strong motion in
theorem Compose.high_operator_bound (loc : F.Local g pos t)
    {Y : ℝ → H →L[ℂ] H} (h : highComponents T F Y) (hv : v ≠ 0)
    (p : UniformGradient.Probe L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ e : ℝ in lo, ∀ ρ : ℝ, 0 < ρ →
      ‖operatorTest m e (inverseAt hv p ρ e) (Y e)‖ ≤
        K * (e^2 * Real.sqrt e) * (ρ * Real.sqrt ρ) := by
  obtain ⟨k,l,c,hl,hy⟩ := h
  have a (i : Fin k) : ∃ K : ℝ, 0 ≤ K ∧ ∀ e ∈ Ioc (0:ℝ) 1, ∀ ρ : ℝ, 0 < ρ →
      ‖operatorTest m e (inverseAt hv p ρ e) ((F.point (l i)).block e)‖ ≤
        K * (e^2 * Real.sqrt e) * (ρ * Real.sqrt ρ) := by
    obtain ⟨ha,n,d,hn,hd,wt⟩ := hl i
    exact high_divided g pos T unit mul strong motion loc ha hn hd wt hv p
  choose K hK b using a
  refine ⟨∑ i, ‖c i‖ * K i,Finset.sum_nonneg fun i _ =>
    mul_nonneg (norm_nonneg _) (hK i),?_⟩
  filter_upwards [hy,Ioc_mem_nhdsGT zero_lt_one] with e he he'
  intro ρ hρ
  rw [he,map_sum,Finset.sum_mul,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul,norm_smul]
  exact (mul_le_mul_of_nonneg_left (b i e he' ρ hρ) (norm_nonneg _)).trans_eq (by ring)

#print axioms XuGap.Compose.high_operator_bound
end XuGap
