import ActualOldNativeRatioInverseRowCap432
import Mathlib.Analysis.SpecificLimits.Normed
/-! Full actual ratio precision Neumann sum: exact original E=A C-I
with true small row cap, C positive, same inverse (not another fit).
Finite remainder decays before period with price B/(1-δ). -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualRowColQuadratic851 Filter
open scoped Matrix BigOperators Topology
noncomputable section
variable {G:Type}[Fintype G][DecidableEq G][Nonempty G]
theorem actualOldNativeRatioNeumannPointwise432(A C:Matrix G G ℝ)(hC:C.PosDef)
    (δ B:ℝ)(hδ:0≤δ)(hδ1:δ<1)(hB:0≤B)
    (hE:rowCap (A*C-1) δ)(hA:rowCap A B)(i j:G):
    Tendsto (fun n:ℕ=>(∑k∈Finset.range n,(-(A*C-1))^(k+1)*A) i j) atTop
      (𝓝 ((C⁻¹-A) i j)):=by
  let B0:=B/(1-δ)
  have hB0:0≤B0:=div_nonneg hB (sub_nonneg.mpr hδ1.le)
  have hI:=actualOldNativeRatioInverseRowCap432 A C hC δ B hδ hδ1 hB hE hA
  have hrem(n:ℕ):
      |(C⁻¹-A) i j-(∑k∈Finset.range n,(-(A*C-1))^(k+1)*A) i j|≤δ^(n+1)*B0:=by
    have hcap:=actualOldNativeRatioNeumannRemainder432 A C hC δ B0 hδ hB0 hE hI n i
    have he:=Finset.single_le_sum
      (f:=fun q:G=>|(C⁻¹-A-(∑k∈Finset.range n,(-(A*C-1))^(k+1)*A)) i q|)
      (fun q _=>abs_nonneg _) (Finset.mem_univ j)
    simpa only [Matrix.sub_apply] using he.trans hcap
  have hgeo:Tendsto (fun n:ℕ=>δ^n) atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one hδ hδ1
  have hlim:Tendsto (fun n:ℕ=>δ^(n+1)*B0) atTop (𝓝 0):=by
    simpa [pow_succ,mul_assoc] using hgeo.mul_const (δ*B0)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨N,fun n hn=>?_⟩
  have he:=hN n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity:0≤δ^(n+1)*B0)] at he
  rw [Real.dist_eq,abs_sub_comm]
  exact (hrem n).trans_lt he
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioNeumannPointwise432
