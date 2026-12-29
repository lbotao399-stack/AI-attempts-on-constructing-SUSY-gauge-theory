import XuGap.NativePairActualSelectedScalarLimit947
namespace XuGap.NativePairActualOrderedScalarLimit947
noncomputable section
open Filter Topology
open scoped BigOperators
variable {I Period Cutoff:Type*} [Fintype I]

/-- The original Common/Functional ordered limit: cutoff along its
actual filter separately at each retained larger A period, then the
selected A period limit with the one fixed magnetic P side d. Raw
numerators and partition function are precisely those of the same
bare history and same compensation at each pair of regulators.
The lower b is uniform on eventual retained regulators, not a
hypothesis inserted on either limiting scalar or on a diagonal. -/
theorem actual_ordered_selected_scalar_lower
    (lPeriod:Filter Period) [NeBot lPeriod] (lCutoff:Period→Filter Cutoff)
    (hCutoff:∀ D,NeBot (lCutoff D))
    (Z u:Period→Cutoff→ℝ) (N:I→Period→Cutoff→ℝ)
    (C b d:ℝ) (hC:0<C) (hb:0<b) (hd:0<d)
    (hbound:∀ᶠ D in lPeriod,∀ᶠ n in lCutoff D,
      0<Real.exp (-(u D n))*Z D n ∧
      Real.exp (-(u D n))*Z D n≤C ∧
      b≤∑ i,Real.exp (-(u D n))*N i D n)
    (inner:I→Period→ℝ)
    (hInner:∀ᶠ D in lPeriod,∀ i,
      Tendsto (fun n=>N i D n/Z D n) (lCutoff D) (𝓝 (inner i D)))
    (fMass gMass:I→ℝ) (hf:∀ i,0≤fMass i) (hg:∀ i,0≤gMass i)
    (ξP ξA:ℝ) (hSame:ξP=ξA)
    (hOuter:∀ i,Tendsto (inner i) lPeriod
      (𝓝 (ξP*(d^8*fMass i*gMass i)))):
    (0<∑ i,d^8*fMass i*gMass i) ∧
    (b/(C*(∑ i,d^8*fMass i*gMass i))≤ξA) ∧ 0<ξA:=by
  have hPeriod:∀ᶠ D in lPeriod,b/C≤∑ i,inner i D:=by
    filter_upwards [hbound,hInner] with D hD hLim
    letI : NeBot (lCutoff D):=hCutoff D
    exact (XuGap.NativePairMarginalIntegral947.fixed_roster_positive_limit
      (lCutoff D) (Z D) (u D) (fun i=>N i D) C b hC hb hD
      (fun i=>inner i D) hLim).1
  have hsum:Tendsto (fun D=>∑ i,inner i D) lPeriod
      (𝓝 (∑ i,ξP*(d^8*fMass i*gMass i))):=
    tendsto_finset_sum Finset.univ (fun i _=>hOuter i)
  have hp:b/C≤ξP*(∑ i,d^8*fMass i*gMass i):=by
    simpa only [Finset.mul_sum] using (ge_of_tendsto hsum hPeriod)
  let W:ℝ:=∑ i,d^8*fMass i*gMass i
  have hW0:0≤W:=Finset.sum_nonneg fun i _=>mul_nonneg (mul_nonneg (pow_nonneg hd.le _) (hf i)) (hg i)
  have hWp:0<W:=by
    by_contra! h
    have hz:W=0:=le_antisymm h hW0
    change b/C≤ξP*W at hp
    rw [hz,mul_zero] at hp
    exact (not_le_of_gt (div_pos hb hC)) hp
  have hLower:b/(C*W)≤ξA:=by
    apply (div_le_iff₀ (mul_pos hC hWp)).2
    rw [←hSame]
    calc
      b≤(ξP*W)*C:=(div_le_iff₀ hC).1 hp
      _=ξP*(C*W):=by ring
  exact ⟨hWp,hLower,(div_pos hb (mul_pos hC hWp)).trans_le hLower⟩
end
end XuGap.NativePairActualOrderedScalarLimit947
#print axioms XuGap.NativePairActualOrderedScalarLimit947.actual_ordered_selected_scalar_lower
