import ExactContacts.LargestEntry

/-!
# Pricing any nonnegative gauge-invariant two-mark column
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

theorem column_floor (p : 0 < a) (k : 0 ≤ K) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (b : Geometry), N ≤ b.n →
    ∀ (V : Config b.n) (β : ℝ) (w : Point b.n → Point b.n → ℝ),
    chartSide V K → 0 ≤ β → β ≤ (b.n:ℝ)^2 →
    (∀ x y, 0 ≤ w x y) → (∀ x y, w x y ≤ 2^(b.n^4)) →
    (∀ g A, massiveColumn β 0 w (gaugeMove g A) = massiveColumn β 0 w A) →
    twistedGauge β V * a^(b.n^4) ≤ massiveColumn β 0 w V →
    Real.exp β^(6*b.n^4)*c^(b.n^4)*(Real.sqrt (β+1))⁻¹^(9*b.n^4+3) ≤
      massiveIntegral β 0 w := by
  obtain ⟨d,h,N,t⟩ := magnetic_floor (by positivity : 0 < a/36/2) k
  obtain ⟨M,v⟩ := large_chart K
  refine ⟨a/36*d,by positivity,max N M,?_⟩
  intro b y V β w r q l m u g z
  have e := chart_positive_weight (v b.n (by omega)) q r
  obtain ⟨x,j,δ,f⟩ := largest_mixed b e m p z
  let s := rowSet (doubleRows x j)
  have w₀ : (a/36)^(b.n^4) ≤ w x j :=
    f.trans (mul_le_of_le_one_right (m _ _) (switch_unit s e.ne').2)
  have w₁ : (a/36/2)^(b.n^4) ≤ magnitude (switched (Magnetic.overlap V) s) := by
    rw [div_pow,div_le_iff₀' (by positivity)]
    exact f.trans (mul_le_mul_of_nonneg_right (u _ _) (Real.sqrt_nonneg _))
  have cont : Continuous (massiveColumn β 0 w) := continuous_finset_sum _ fun i _ =>
    continuous_finset_sum _ fun j _ => continuous_const.mul (massiveEntry_cont b β 0 i j)
  have nn (A) : 0 ≤ massiveColumn β 0 w A :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (m _ _) (massiveEntry_nonneg b β 0 _ _ A)
  have c₀ := t (n:=b.n) (by omega) V β s r q l w₁ _ (w x j)
    ((by positivity : 0 < (a/36)^(b.n^4)).trans_le w₀) cont nn g (by
      intro A _
      have j₀ := single_entry b β m x j A
      rw [massiveEntry,if_neg δ,deformed_zero] at j₀
      exact j₀)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right w₀ (by positivity)).trans c₀)
  rw [mul_pow (a/36) d]
  exact le_of_eq (by ring)

end ExactContacts.Radial
