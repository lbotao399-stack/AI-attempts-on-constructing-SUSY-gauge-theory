import Su2Exchange.Enlarged

/-! Choice of all shell cutoffs before picking the volume. The squared thermal threshold is affine in the range. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]

open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {d : Window} {V : Config n} {z : Remaining n → SU2}
variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}
variable {p : I → Site (n*3)} {J N : ℕ} {D : ℝ}
variable {Y : Type} {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ} {R δ : ℝ}

variable {t L : ℝ}

def shortLimit (N J : ℕ) := N + 2*J

def clusterRange (N J : ℕ) := 2*(shortLimit N J + J)

def thermalCut (s t M : ℝ) (N J : ℕ) :=
  Real.sqrt ((M + s*clusterRange N J) / t)

def chartWidth (s δ : ℝ) (J : ℕ) := δ * Real.exp (-s * J)

theorem scaled_pf (s δ D : ℝ) (J N : ℕ) :
    4 * smallCoeff s (chartWidth s δ J) (shortLimit N J) * rowCost s D J =
    4 * smallCoeff s δ N * rowCost s D 0 := by
  unfold smallCoeff shortLimit rowCost chartWidth
  push_cast
  rw [show -(s/2) * ((N:ℝ) + 2*J) = -(s/2)*N + -s*J by ring,
    Real.exp_add,neg_mul s,Real.exp_neg]
  simp only [mul_zero,Real.exp_zero,one_mul]
  generalize (1 - Real.exp (-(s/2)))⁻¹ = x
  field_simp
  ring

theorem scaled_tail (hs : 0 < s) (ht : 0 < t) {M : ℝ} (hM : 0 ≤ M)
    (D L : ℝ) (N J : ℕ) :
    badCost s D (clusterRange N J) * (L^2 * Real.exp (-t*(thermalCut s t M N J)^2)) =
      D^2 * L^2 * Real.exp (-M) := by
  unfold badCost thermalCut
  rw [Real.sq_sqrt (by positivity),mul_pow,← Real.exp_nat_mul]
  push_cast
  let A := clusterRange N J
  have he : Real.exp (2 * (s/4 * A)) * Real.exp (s/4 * (2*A)) *
      Real.exp (-t * ((M + s*A)/t)) = Real.exp (-M) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [← he]
  unfold A
  ring

theorem shared_parameters (hs : 0 < s) (ht : 0 < t) (hD : 0 < D) (L : ℝ) :
    ∃ (N : ℕ) (δ M : ℝ), 0 < δ ∧ 0 ≤ M ∧ ∀ J : ℕ,
      4 * smallCoeff s (chartWidth s δ J) (shortLimit N J) * rowCost s D J ≤ 1/4 ∧
      badCost s D (clusterRange N J) *
        (L^2 * Real.exp (-t*(thermalCut s t M N J)^2)) ≤ 1/4 := by
  obtain ⟨N,δ,hδ,hp⟩ := small_rows hs hD 0 (show (0:ℝ) < 1/4 by norm_num)
  have hn : Tendsto (fun x : ℝ => D^2 * L^2 * Real.exp (-x)) atTop (nhds 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (D^2 * L^2)
  obtain ⟨M,hM,hq⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (hn.eventually_lt_const (show (0:ℝ) < 1/4 by norm_num))).exists
  refine ⟨N,δ,M,hδ,hM,fun J => ?_⟩
  rw [scaled_pf,scaled_tail hs ht hM]
  exact ⟨hp,hq.le⟩

end XuGap.Su2Construction.Exchange
end
