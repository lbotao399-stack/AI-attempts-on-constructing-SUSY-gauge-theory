import ExactContacts.SurfaceCost
import ExactContacts.APRadius

/-!
# A common upper envelope for the two genuine gauge integrals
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

def gaugeCost (K : ℝ) := Real.exp 2 ^ 6 * ((65536:ℝ)^3 * K^12)

theorem gaugeCost_pos (q : 1 ≤ K) : 0 < gaugeCost K := by
  have := zero_lt_one.trans_le q
  unfold gaugeCost
  positivity

theorem gauge_cost (q : 1 ≤ K) (h : 0 < R) (e : R ≤ K^n) (β : ℝ) :
    (Real.exp β * Real.exp 2)^(6*n^4) * faceAverage R ^ (3*(n-1)*n^3) ≤
      Real.exp β^(6*n^4) * gaugeCost K ^ (n^4) * R⁻¹^(9*n^4+3) := by
  refine (mul_le_mul_of_nonneg_left (balanced_faces q h e)
    (pow_nonneg (mul_nonneg (Real.exp_pos β).le (Real.exp_pos 2).le) (6*n^4))).trans_eq ?_
  simp only [gaugeCost,mul_pow,←pow_mul]
  ring

theorem gauge_ceiling (d : 0 ≤ β) (q : 1 ≤ K) (e : Real.sqrt (β+1) ≤ K^n) :
    max (∫ A, gaugeDensity β A ∂linkMeasure n)
        (∫ A, Magnetic.gaugeDensity β A ∂linkMeasure n) ≤
    Real.exp β^(6*n^4) * gaugeCost K ^ (n^4) * (Real.sqrt (β+1))⁻¹^(9*n^4+3) := by
  have w := Real.sq_sqrt (show 0 ≤ β+1 by linarith)
  exact (max_le (ap_integral_upper n d w) (magnetic_integral_upper n d w)).trans
    (gauge_cost q (by positivity) e β)

theorem compare_price {x z L c D : ℝ} {v : ℕ} (p : 0 < c) (t : 0 ≤ D)
    (a : x ≤ L * D^v) (b : L * c^v ≤ z) :
    x ≤ (D/c)^v * z := by
  rw [div_pow]
  refine a.trans (le_trans ?_ (mul_le_mul_of_nonneg_left b (by positivity)))
  exact le_of_eq (by field_simp; ring)

theorem ap_ratio :
    ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (g : Geometry) (β : ℝ), 0 ≤ β → Real.sqrt (β+1) ≤ K^g.n →
    max (∫ A, gaugeDensity β A ∂linkMeasure g.n)
        (∫ A, Magnetic.gaugeDensity β A ∂linkMeasure g.n) ≤
      C^(g.n^4) * ‖denominator (n:=g.n) β 0‖ := by
  intro K q
  obtain ⟨d,p,h⟩ := ap_floor
  have t := gaugeCost_pos q
  refine ⟨max 1 (gaugeCost K/d),le_max_left _ _,fun g β a u => ?_⟩
  have w := gauge_ceiling a q u
  have b := h g β (Real.sqrt (β+1)) a (Real.one_le_sqrt.mpr (by linarith))
    (by rw [Real.sq_sqrt (by positivity)]; linarith)
  rw [mul_right_comm] at b w
  exact (compare_price p t.le w b).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) (norm_nonneg _))

theorem ap_uniform :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (g : Geometry) (β : ℝ), 0 ≤ β → β ≤ (g.n:ℝ)^2 →
    (∫ A, gaugeDensity β A ∂linkMeasure g.n) ≤
      C^(g.n^4) * ‖denominator (n:=g.n) β 0‖ := by
  obtain ⟨C,p,t⟩ := ap_ratio 2 (by norm_num)
  exact ⟨C,p,fun g β a b => (le_max_left _ _).trans (t g β a (fitted_scale _ b))⟩

end ExactContacts.Radial
