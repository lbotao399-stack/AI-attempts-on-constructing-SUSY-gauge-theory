import ExactContacts.MagneticTransfer

/-!
# A lower envelope for invariant magnetic observables from one admitted reference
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

theorem size_window (e : β ≤ (n:ℝ)^2) : Real.sqrt (β+1) ≤ 2*(n:ℝ)^2 := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have t : 1 ≤ (n:ℝ)^2 := one_le_pow₀ h
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [one_le_pow₀ t (n:=2)]⟩

theorem magnetic_floor (p : 0 < a) (k : 0 ≤ K) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ {n : ℕ} [NeZero n], N ≤ n →
    ∀ (V : Config n) (β : ℝ) (s : Finset (Slot n)),
    chartSide V K → 0 ≤ β → β ≤ (n:ℝ)^2 →
    a^(n^4) ≤ magnitude (switched (Magnetic.overlap V) s) →
    ∀ (f : Config n → ℝ) (z : ℝ), 0 < z → Continuous f → (∀ A, 0 ≤ f A) →
    (∀ g A, f (gaugeMove g A) = f A) →
    (∀ A, twistedGauge β A ≠ 0 →
      z*(twistedGauge β A * magnitude (switched (Magnetic.overlap A) s)) ≤ f A) →
    z*(Real.exp β^(6*n^4)*c^(n^4)*(Real.sqrt (β+1))⁻¹^(9*n^4+3)) ≤
      ∫ A, f A ∂linkMeasure n := by
  obtain ⟨B,h,t⟩ := usable_radius
  let ρ := min B (1/30720)
  have u : 0 < ρ := lt_min h (by norm_num)
  have l : ρ ≤ 1/30720 := min_le_right _ _
  obtain ⟨d,j,m⟩ := magnetic_transfer p
  obtain ⟨N,v⟩ := large_chart K
  have i := sliceCost_pos K ρ
  refine ⟨sliceCost K ρ*d*ρ^12,by positivity,N,?_⟩
  intro n _ y V β s r q b a f z w g e x o
  let R := Real.sqrt (β+1)
  have h₁ : 1 ≤ R := Real.one_le_sqrt.mpr (by linarith)
  have h₂ := zero_lt_one.trans_le h₁
  have h₃ := t (ρ/R) (by positivity) ((radius_le h₁ u).trans (min_le_left _ _))
  have h₄ : β ≤ R^2 := by unfold R; rw [Real.sq_sqrt (by positivity)]; linarith
  have s₀ := chart_positive_weight (v _ y) q r
  have price := m V β (ρ/R) (Real.exp β^(6*n^4)*sliceCost K ρ^(n^4)) s h₃ s₀.ne'
    (by positivity) a (fun _ i _ h => slice_price k u (by linarith) (v _ y) q h₄
      h₁ (size_window b) r (transport_patch V h₃ h i)) f z w g e x o
  refine le_trans ?_ price
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (tree_scale (pow_pos (NeZero.pos n) 4) u (l.trans (by norm_num)) h₂) (by positivity))
  unfold R
  simp only [mul_pow]
  exact le_of_eq (by ring)

end ExactContacts.Radial
