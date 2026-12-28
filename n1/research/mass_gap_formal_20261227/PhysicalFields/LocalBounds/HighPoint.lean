import LocalBounds.FiniteReads
import LocalBounds.SpinOdd
import LocalBounds.PolyImage

/-!
One physical odd field of any half-integer weight at least 3/2.
At 3/2 retain the strict patch itself. Above it, the same strict
estimate already implies the stronger O(e^3 √e) alternative.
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


theorem Compose.high_of_weight {k : ℕ} (hk : 1 ≤ k) {x : ℝ → H}
    (h : Timelike.OddRead SU2 ((k:ℝ)+1/2) x) : Timelike.HighRead SU2 x := by
  by_cases hx : k = 1
  · subst k
    apply odd_high
    norm_num at h
    exact h
  obtain ⟨ν,hν,h₁,h₂⟩ := rotation_haar
  refine ⟨1,fun _ => x,?_,fun _ => Or.inr ((h.spin ν k).isBigO.trans ?_)⟩
  · simp only [Fin.sum_univ_one,EventuallyEq.rfl]
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with e he
    have ep := he.1
    rw [one_mul,Real.norm_of_nonneg (by positivity : 0 ≤ e^(k+1)*Real.sqrt e),
      Real.norm_of_nonneg (by positivity : 0 ≤ e^3*Real.sqrt e)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one he.1.le he.2 (by omega)) (Real.sqrt_nonneg _)

theorem Compose.turns_odd (turn : ∀ k : SU2, turnsFamily F (T k.val))
    (ha : F.parity a = true) : spinOdd T F a := by
  intro k
  obtain ⟨n,l,c,hp,h⟩ := turn k a
  exact ⟨n,l,c,fun i => (hp i).trans ha,h⟩

include unit mul strong motion in
theorem Compose.high_label (loc : F.Local g pos t) (turn : ∀ k : SU2, turnsFamily F (T k.val))
    (ha : F.parity a = true) (hn : ‖n‖ = 1) {k : ℕ} (hk : 1 ≤ k)
    (wt : spinWeight T n ((k:ℝ)+1/2) (F.point a)) (hv : v ≠ 0)
    (p : UniformGradient.Probe L) (ρ : ℝ) :
    both (physicalProj m Spectral.timelike) s.Ω (Timelike.HighRead SU2)
      (fun e => operatorTest m e (inverseAt hv p ρ e) ((F.point a).block e)) := by
  have h := probe_odd_read g pos T unit mul strong motion loc hn (turns_odd T turn ha) wt hv p ρ
  exact ⟨high_of_weight hk h.1,high_of_weight hk h.2⟩

#print axioms XuGap.Compose.high_of_weight
#print axioms XuGap.Compose.turns_odd
#print axioms XuGap.Compose.high_label
end XuGap
