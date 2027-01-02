import ExactContacts.MagneticFloor
import ExactContacts.ProbeVacuum

/-!
# Uniform exponential cost of the actual magnetic divisor
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open MeasureTheory XuGap.MagneticGrid Marked
variable {R β : ℝ} {u : SU2}
open LatticeMove (plaq)
open XuGap.ActualU1WilsonFrameU01 (advancePerm)
attribute [local instance] linkProb
variable {n : ℕ} [NeZero n] {l j : Link n} {s : Finset (Link n)}
open LatticeGap
variable {K : ℝ}
variable {U V : Config n} {r ρ a c L : ℝ}

omit [NeZero n] in
theorem patch_center (U : Config n) (p : 0 < r) : U ∈ patch U r :=
  (patch_mem _ _ _).mpr fun _ => by rwa [sub_self,norm_zero]

theorem flat_p_anchor :
    ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ, ∀ (b : Geometry), N ≤ b.n →
    a^(b.n^4) ≤ magnitude (Magnetic.overlap (1:Config b.n)) := by
  obtain ⟨p⟩ := patch_choice
  obtain ⟨M,m,h⟩ := narrow_exists p.s
  obtain ⟨N,t⟩ := flat_after h
  have := pointCost_pos vacuumD_pos.le
  refine ⟨((2*(2*pointCost vacuumD))⁻¹)^6,by positivity,N,fun b y => ?_⟩
  have e : 0 < twistedGauge 0 (1:Config b.n) :=
    chart_positive_weight (by norm_num) le_rfl (flat_chart b.n)
  have a := mul_left_cancel₀ e.ne' (vacuum_spectral b 1 0)
  rw [←a,←pow_mul]
  have hn : 0 < (b.n:ℝ) := by exact_mod_cast NeZero.pos _
  exact flat_ball h.1.le e.ne' (patch_center _ (div_pos h.1 hn)) (t _ y)

theorem p_floor :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (b : Geometry), N ≤ b.n →
    ∀ β : ℝ, 0 ≤ β → β ≤ (b.n:ℝ)^2 →
      Real.exp β^(6*b.n^4)*c^(b.n^4)*(Real.sqrt (β+1))⁻¹^(9*b.n^4+3) ≤
        (Magnetic.vacuum b.n β 0).re := by
  obtain ⟨a,h,M,v⟩ := flat_p_anchor
  obtain ⟨c,t,N,r⟩ := magnetic_floor h (le_refl (0:ℝ))
  refine ⟨c,t,max M N,fun b y β q k => ?_⟩
  rw [probe_value b β le_rfl zero_le_one]
  have d := r (n:=b.n) (by omega) 1 β ∅ (flat_chart _) q k
    (by rw [switched_empty]; exact v b (by omega))
    _ 1 zero_lt_one (probe_continuous b β le_rfl zero_le_one) (probe_nonneg β 0)
    (by intro g A; rw [probe_zero,probe_zero,vacuum_invariant])
    (by intro A _; rw [one_mul,probe,deformed_zero,switched_empty])
  rwa [one_mul] at d

theorem p_ratio :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ (b : Geometry), N ≤ b.n →
    ∀ β : ℝ, 0 ≤ β → β ≤ (b.n:ℝ)^2 →
    max (∫ A, gaugeDensity β A ∂linkMeasure b.n)
        (∫ A, Magnetic.gaugeDensity β A ∂linkMeasure b.n) ≤
      C^(b.n^4)*(Magnetic.vacuum b.n β 0).re := by
  obtain ⟨c,p,N,r⟩ := p_floor
  have t := gaugeCost_pos (by norm_num : (1:ℝ) ≤ 2)
  refine ⟨max 1 (gaugeCost 2/c),le_max_left _ _,N,fun b y β q k => ?_⟩
  have w := gauge_ceiling q (by norm_num) (fitted_scale _ k)
  have z := r b y β q k
  rw [mul_right_comm] at w z
  exact (compare_price p t.le w z).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) (le_trans (by positivity) z))

end ExactContacts.Radial
