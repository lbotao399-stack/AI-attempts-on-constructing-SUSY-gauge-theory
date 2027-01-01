import ExactContacts.ChartPrice

/-!
# Analytic transfer for an arbitrary complementary row determinant on P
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

attribute [local instance] linkProb

theorem magnetic_actual (V : Config n) (p : Usable r) (a : U ∈ patch 1 r)
    {t : ℝ} (i : t ∈ Icc (1/4:ℝ) 1) :
    dirac (LatticeDag.Periodic.frame V) U t = Magnetic.overlap (transport V t U) := by
  rw [dirac,magnetic_h V (p.real a i)]
  rfl

theorem switch_unit (s : Finset (Slot n)) (h : twistedGauge β U ≠ 0) :
    ‖(switched (Magnetic.overlap U) s).det‖ ≤ magnitude (switched (Magnetic.overlap U) s) ∧
    magnitude (switched (Magnetic.overlap U) s) ≤ 1 := by
  have p := (magnetic_reachable ((gauge_eq β U) ▸ h)).cross
  have w := row_det (switched_cap p s)
  exact ⟨(Real.le_sqrt (norm_nonneg _) (norm_nonneg _)).mpr
    (by rw [sq]; exact mul_le_of_le_one_right (norm_nonneg _) w), Real.sqrt_le_one.mpr w⟩

theorem magnetic_transfer (p : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} [NeZero n] (V : Config n) (β r L : ℝ) (s : Finset (Slot n)),
    Usable r → twistedGauge β V ≠ 0 → 0 < L →
    a^(n^4) ≤ magnitude (switched (Magnetic.overlap V) s) →
    (∀ t ∈ Icc (1/4:ℝ) 1, ∀ U ∈ patch (1:Config n) r,
       L ≤ twistedGauge β (transport V t U)) →
    ∀ (f : Config n → ℝ) (z : ℝ), 0 < z → Continuous f → (∀ A, 0 ≤ f A) →
    (∀ g A, f (gaugeMove g A) = f A) →
    (∀ A, twistedGauge β A ≠ 0 →
      z*(twistedGauge β A * magnitude (switched (Magnetic.overlap A) s)) ≤ f A) →
    z*L*c^(n^4)*r^(9*n^4+3) ≤ ∫ A, f A ∂linkMeasure n := by
  obtain ⟨c,k,t⟩ := transfer_price (a:=a^2) (B:=(898:ℝ)^12) (by positivity) (by positivity)
  refine ⟨c*cubeCost,mul_pos k cubeCost_positive,?_⟩
  intro n _ V β r L s q h b m j f z u d y e g
  have i : ‖slack (LatticeDag.Periodic.frame V).H‖ ≤ 1023/1024 :=
    LatticeDag.Periodic.slack_bound ((gauge_eq β V) ▸ h)
  have v : (a^2)^(n^4) ≤ ‖(switched (Magnetic.overlap V) s).det‖ := by
    rw [←pow_mul,mul_comm 2,pow_mul]
    exact (Real.le_sqrt (by positivity) (norm_nonneg _)).mp m
  have w := t (LatticeDag.Periodic.frame V) q i _ (switch_diff s) (switch_bound s) v
    V f d y (z*L) (by positivity) (by
      intro t l U a
      rw [magnetic_actual V q a l,mul_assoc]
      have k := j t l U a
      have n := (b.trans_le k).ne'
      exact (mul_le_mul_of_nonneg_left (mul_le_mul k (switch_unit s n).1
        (norm_nonneg _) (b.trans_le k).le) u.le).trans (g _ n))
  have r₀ := d.integrable_of_hasCompactSupport (μ:=linkMeasure n) (HasCompactSupport.of_compactSpace _)
  exact cancel_tree (pow_pos (NeZero.pos _) _) q.1 (q.2.1.trans (by norm_num)) k.le
    (by positivity) (w.trans (tree_ceiling V f r₀ y e _))

end ExactContacts.Radial
