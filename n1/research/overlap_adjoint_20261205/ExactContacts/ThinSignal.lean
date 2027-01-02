import ExactContacts.FluxLoss

/-!
# A common deletion preserving the magnetic signal and all the separated upper tests
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open Curvature LatticeGap.Xi Marked MagneticVacuum
open XuGap.MagneticGrid
variable {P : Programme} {m : ℕ} {L : ℝ}

theorem local_signal (v : vacuum_product d m (1/2) 2 L)
    (h : pair_product d m (1/2) 2 L) (X : Auxiliary P)
    (S : ∀ _i N : ℕ, Set (Config (X.size N)))
    (a : ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∃ y : ℝ, 0 < y ∧
      ∃ (x : Site (X.size N)) (F : Site (X.size N) → Config (X.size N) → ℂ),
        localFamily d m (P.tr.β i N) y x F ∧ S i N = thin true F y L) :
    Preserved X S := by
  obtain ⟨r,p,t⟩ := thin_comparison v h X
  have z : ∀ᶠ i in atTop, ∀ᶠ N in atTop, Marked.Comparison X S r i N := by
    filter_upwards [a,t] with i j f
    filter_upwards [j,f] with N u e
    obtain ⟨y,c,x,F,w,k⟩ := u
    obtain ⟨b,d⟩ := e y c x F w
    rw [←k] at b d
    have l₀ : weight (n:=X.size N) true (P.tr.β i N) = fun U =>
        twistedGauge (P.tr.β i N) U * emptyRead U :=
      funext (probe_zero (X.lattice N) _)
    rw [l₀] at b
    change _ ≤ 1/2 * (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re at b
    have l : MeasurableSet (S i N) := k.symm ▸ thin_meas true (fun z => (w z).1) y L
    have j := integral_add_compl l (vacuum_integrable (P.tr.β_nonneg i N))
    rw [←vacuum_on_links (X.lattice N).even] at j
    have o : 0 ≤ ∫ U in S i N, twistedGauge (P.tr.β i N) U * emptyRead U ∂linkMeasure (X.size N) :=
      integral_nonneg fun U => mul_nonneg (gauge_positive _ _) (empty_bound _).1
    refine ⟨(le_add_of_nonneg_left o).trans_eq j,?_,fun R => ⟨?_,?_⟩⟩
    · unfold remaining
      linarith! only [j,b]
    · exact setIntegral_le_integral (spread_integrable (X.lattice N) _ _)
        (.of_forall (spread_nonneg (X.lattice N) _ _))
    refine (spread_mono (X.lattice N) _ (min_le_right r R)).trans ?_
    have g := (d (min r R)).trans (mul_le_mul_of_nonneg_left
      (spread_mono (X.lattice N) _ (min_le_left r R)) (by norm_num))
    have m₀ := integral_add_compl l (spread_integrable (X.lattice N) (P.tr.β i N) (min r R))
    unfold Marked.retained
    unfold Marked.spread at g ⊢
    linarith! only [g,m₀]
  refine ⟨?_,signal_retained X S p z,pairs_retained X S p z⟩
  filter_upwards [z] with i j
  filter_upwards [j] with N u
  linarith only [u.2.1,original_pos X i N]

end ExactContacts.Fluctuation
