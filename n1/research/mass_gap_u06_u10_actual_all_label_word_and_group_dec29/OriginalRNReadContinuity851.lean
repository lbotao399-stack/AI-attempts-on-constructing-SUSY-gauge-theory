import XuGap.OriginalRNClosureReadOps851
namespace XuGap
noncomputable section
open Set Filter Topology
variable {H K:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K]
 (B:ℕ→H→L[ℂ]H) (R:closure (range B)→K→L[ℂ]K)
 (hD:∀ x y,dist (R x) (R y)≤dist x y)
 (a:ℕ→H→L[ℂ]H) (b:ℕ→K→L[ℂ]K)
 (A:H→L[ℂ]H) (C:K→L[ℂ]K)
 (ha:∀ n,OriginalRNReadEq851 B R (a n) (b n))
 (hA:OriginalRNReadEq851 B R A C)
include hD ha hA in
theorem originalRNReadContinuity851 (h:Tendsto a atTop (𝓝 A)):
    Tendsto b atTop (𝓝 C):=by
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε hε
  obtain ⟨N,hN⟩:=h ε hε
  refine ⟨N,fun n hn=>?_⟩
  obtain ⟨hm,hr⟩:=ha n
  obtain ⟨hm',hr'⟩:=hA
  have h0:=hD ⟨a n,hm⟩ ⟨A,hm'⟩
  rw [hr,hr'] at h0
  exact lt_of_le_of_lt h0 (hN n hn)
#print axioms originalRNReadContinuity851
end
end XuGap
