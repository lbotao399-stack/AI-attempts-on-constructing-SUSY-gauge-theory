import ExactContacts.InsertionSlope

/-!
# Mass variation in units of the actual pure gauge integral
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
open XuGap.OriginalMeasure XuGap.WardGram
variable {m : ℝ} {x y : Point n}

attribute [local instance] linkProb

theorem magnetic_finite (n : ℕ) [NeZero n] (β : ℝ) :
    Integrable (Magnetic.gaugeDensity β) (linkMeasure n) :=
  (LatticeDag.Periodic.gaugeDensity_continuous β).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem law_difference {f g : Config n → ℝ} (a : Integrable f (linkMeasure n))
    (b : Integrable g (linkMeasure n)) (w : ∀ U, |f U - g U| ≤ Magnetic.gaugeDensity β U * K) :
    |(∫ U, f U ∂linkMeasure n) - (∫ U, g U ∂linkMeasure n)| ≤
      (∫ U, Magnetic.gaugeDensity β U ∂linkMeasure n) * K := by
  rw [←Real.norm_eq_abs,←integral_sub a b,←integral_mul_const]
  exact norm_integral_le_of_norm_le ((magnetic_finite _ _).mul_const _)
    (.of_forall fun U => (Real.norm_eq_abs _).le.trans (w U))

theorem law_vacuum (b : Geometry) (β : ℝ) (p : 0 ≤ m) (q : m ≤ 1) :
    |(Magnetic.vacuum b.n β m).re - (Magnetic.vacuum b.n β 0).re| ≤
      (∫ U, Magnetic.gaugeDensity β U ∂linkMeasure b.n) *
        (Real.exp 1 * ↑(slotCount b.n) * m) := by
  rw [probe_value b β p q,probe_value b β le_rfl zero_le_one]
  exact law_difference (probe_integrable b β p q) (probe_integrable b β le_rfl zero_le_one)
    (fun U => probe_slope b β U p q)

theorem law_column (b : Geometry) (β : ℝ) (p : 0 ≤ m) (q : m ≤ 1)
    {w : Point b.n → Point b.n → ℝ} (h : ∀ x y, |w x y| ≤ 2^(b.n^4)) :
    |massiveIntegral β m w - massiveIntegral β 0 w| ≤
      (∫ U, Magnetic.gaugeDensity β U ∂linkMeasure b.n) *
        (72^(b.n^4) * (4*(Real.exp 1 * ↑(slotCount b.n) * m))) := by
  refine law_difference (massive_integrable b _ _ _) (massive_integrable b _ _ _) ?_
  intro U
  have y := Recon.Flux.density_nonneg β U
  let T := 4*(Real.exp 1 * ↑(slotCount b.n) * m)
  have v : 0 ≤ T := by unfold T; positivity
  apply le_trans (b:=∑ _x : Point b.n, ∑ _y : Point b.n,
    2^(b.n^4)*(Magnetic.gaugeDensity β U*T))
  · simp only [massiveColumn,←Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_))
    rw [←mul_sub,abs_mul]
    exact mul_le_mul (h x y) (entry_slope b β U x y p q) (abs_nonneg _) (by positivity)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [←mul_assoc,←Nat.cast_mul,←Fintype.card_prod]
  refine (mul_le_mul_of_nonneg_right (pair_count _) (by positivity)).trans_eq ?_
  rw [show (72:ℝ) = 36*2 by norm_num,mul_pow]
  unfold T
  ring

end ExactContacts.Radial
