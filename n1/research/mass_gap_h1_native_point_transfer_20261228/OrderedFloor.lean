import D4Bridge.TransferredRing
import XuGap.NativePairMarginalIntegral947

/-! The same compensated numerator sum and vacuum denominator survive first the cutoff limit and then the period limit. No mark must work at every period. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

theorem ordered_floor
    {J₀ Period Cut : Type*} [Fintype J₀]
    (outer : Filter Period) [NeBot outer] (inner : Period → Filter Cut)
    (live : ∀ p, NeBot (inner p))
    (vac shift : Period → Cut → ℝ) (pair : J₀ → Period → Cut → ℝ)
    (B C : ℝ) (hB : 0 < B) (hC : 0 < C)
    (raw : ∀ᶠ p in outer, ∀ᶠ k in inner p,
      0 < Real.exp (-(shift p k)) * vac p k ∧
      Real.exp (-(shift p k)) * vac p k ≤ C ∧
      B ≤ ∑ i, Real.exp (-(shift p k)) * pair i p k)
    (r : J₀ → Period → ℝ)
    (hin : ∀ᶠ p in outer, ∀ i, Tendsto (fun k => pair i p k / vac p k) (inner p) (𝓝 (r i p)))
    (mass : J₀ → ℝ) (nonneg : ∀ i, 0 ≤ mass i) {ξ : ℂ}
    (hout : ∀ i, Tendsto (fun p => (r i p : ℂ)) outer (𝓝 (ξ * (mass i : ℂ)))) :
    0 < ∑ i, mass i ∧ B / (C * ∑ i, mass i) ≤ ξ.re ∧ 0 < ξ.re ∧ ξ.im = 0 := by
  have h : ∀ᶠ p in outer, B / C ≤ ∑ i, r i p := by
    filter_upwards [raw,hin] with p hp he
    letI := live p
    exact (NativePairMarginalIntegral947.fixed_roster_positive_limit (inner p) (vac p)
      (shift p) (fun i => pair i p) C B hC hB hp (fun i => r i p) he).1
  apply NativeWardScalar947.actual_roster_complex_lower (pFilter := outer)
    (fun p => ∑ i, r i p) _ B C (Finset.sum_nonneg fun i _ => nonneg i) hB hC ξ ξ rfl h
  simpa only [Complex.ofReal_sum,Finset.mul_sum] using tendsto_finset_sum Finset.univ (fun i _ => hout i)

#print axioms XuGap.NativeSchwartz.ordered_floor
end XuGap.NativeSchwartz
