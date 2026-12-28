import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Ring
namespace XuGap.NativePairMarginalIntegral947
noncomputable section
open MeasureTheory Filter Topology
open scoped BigOperators
variable {X I:Type*} [MeasurableSpace X] [Fintype I]

/-- Pair (7)--(10): integrate the aggregate lower bound on the
actual fixed terminal patch. The nonnegative OUTSIDE-PATCH
hypothesis is on the full compensated numerator marginals
(after integrating the original tags), not on site kernels. -/
theorem compensated_roster_patch (μ:Measure X) [IsFiniteMeasure μ]
    (A:Set X) (hA:MeasurableSet A) (K:I→X→ℝ) (b:ℝ) (_hb:0<b)
    (hInt:∀ i,Integrable (K i) μ)
    (hNon:∀ᵐ x ∂μ,∀ i,0≤K i x)
    (hPatch:∀ x∈A,b≤∑ i,K i x):
    b*μ.real A≤∑ i,∫ x,K i x ∂μ:=by
  classical
  have hI:Integrable (fun x=>∑ i,K i x) μ:=
    integrable_finset_sum Finset.univ (fun i _=>hInt i)
  have hIA:Integrable (A.indicator (fun _=>b)) μ:=(integrable_const b).indicator hA
  have hle:A.indicator (fun _=>b)≤ᵐ[μ](fun x=>∑ i,K i x):=by
    filter_upwards [hNon] with x hx
    by_cases h:x∈A
    · simpa only [Set.indicator_of_mem h] using hPatch x h
    · rw [Set.indicator_of_not_mem h]
      exact Finset.sum_nonneg fun i _=>hx i
  have h:=integral_mono_ae hIA hI hle
  rw [integral_indicator_const b hA,integral_finset_sum Finset.univ (fun i _=>hInt i)] at h
  simpa only [smul_eq_mul,mul_comm] using h

/-- A finite fixed roster avoids selecting a new profile at each
depth. A uniform positive sum of the compensated original
numerator ratios gives a positive member of the selected limit
roster. The Z and scalar u here are the literal same partition
function and compensator for every member. -/
theorem fixed_roster_positive_limit {D:Type*} (l:Filter D) [NeBot l]
    (Z u:D→ℝ) (N:I→D→ℝ) (C b:ℝ) (hC:0<C) (hb:0<b)
    (hbound:∀ᶠ j in l,0<Real.exp (-(u j))*Z j ∧
      Real.exp (-(u j))*Z j≤C ∧ b≤∑ i,Real.exp (-(u j))*N i j)
    (ξ:I→ℝ)
    (hlim:∀ i,Tendsto (fun j=>N i j/Z j) l (𝓝 (ξ i))):
    b/C≤∑ i,ξ i ∧ ∃ i,0<ξ i:=by
  have he:∀ᶠ j in l,b/C≤∑ i,N i j/Z j:=by
    filter_upwards [hbound] with j hj
    have hZ:0<Z j:=by
      exact pos_of_mul_pos_right hj.1 (Real.exp_pos _).le
    have hN:b≤Real.exp (-(u j))*(∑ i,N i j):=by
      simpa only [Finset.mul_sum] using hj.2.2
    rw [←Finset.sum_div]
    apply (le_div_iff₀ hZ).2
    have h1:b* (Real.exp (-(u j))*Z j)≤b*C:=
      mul_le_mul_of_nonneg_left hj.2.1 hb.le
    have h2:b*(Real.exp (-(u j))*Z j)≤(Real.exp (-(u j))*(∑ i,N i j))*C:=
      h1.trans (mul_le_mul_of_nonneg_right hN hC.le)
    apply (mul_le_mul_right (Real.exp_pos (-(u j)))).mp
    calc
      _=b*(Real.exp (-(u j))*Z j)/C:=by ring
      _≤_:=by
        apply (div_le_iff₀ hC).2
        simpa only [mul_comm (Real.exp (-(u j))) (∑ i,N i j)] using h2
  have ht:Tendsto (fun j=>∑ i,N i j/Z j) l (𝓝 (∑ i,ξ i)):=
    tendsto_finset_sum Finset.univ (fun i _=>hlim i)
  have hsum:b/C≤∑ i,ξ i:=ge_of_tendsto ht he
  refine ⟨hsum,?_⟩
  classical
  by_cases h:∃ i,0<ξ i
  · exact h
  · have hh:∑ i,ξ i≤0:=Finset.sum_nonpos fun i _=>le_of_not_gt (fun hp=>h ⟨i,hp⟩)
    exact False.elim ((not_le_of_gt (div_pos hb hC)) (hsum.trans hh))

end
end XuGap.NativePairMarginalIntegral947
#print axioms XuGap.NativePairMarginalIntegral947.compensated_roster_patch
#print axioms XuGap.NativePairMarginalIntegral947.fixed_roster_positive_limit
