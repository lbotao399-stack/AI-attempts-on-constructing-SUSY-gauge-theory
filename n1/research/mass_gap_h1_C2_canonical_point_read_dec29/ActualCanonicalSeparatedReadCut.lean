import XuGap.ActualCanonicalSeparatedPointForm
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H J:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} {m:ℕ} {C:ℝ} {b:ContDiffBump (0:ℝ)}
 {T:SeparatedFields J S.resolution.pieces m C b} {l:List J}
 (W:ActualCanonicalSeparatedFamily S T l)
omit [CompleteSpace H] in
theorem actualCanonicalBand_cut_fixed (j n:ℕ) (h:j≤n) (v:H):
    S.cut (n+1:ℕ) (S.resolution.band j v)=S.resolution.band j v:=by
  have hfix:=congrArg (fun A:H→L[ℂ]H=>A v) (actualBand_cut_succ S j)
  have hh:S.cut (j+1:ℕ) (S.resolution.band j v)=S.resolution.band j v:=by
    simpa only [Nat.cast_add,Nat.cast_one,ContinuousLinearMap.mul_apply] using hfix
  calc
    _=S.cut (n+1:ℕ) (S.cut (j+1:ℕ) (S.resolution.band j v)):=congrArg (S.cut (n+1:ℕ)) hh.symm
    _=S.cut (j+1:ℕ) (S.resolution.band j v):=by
      rw [←ContinuousLinearMap.mul_apply,S.nested_reverse_actual]
      exact_mod_cast Nat.succ_le_succ h
    _=_:=hh
theorem actualCanonicalTerm_big (j k n:ℕ) (hj:j≤n) (hk:k≤n) (u v:S.resolution.smooth):
    actualCanonicalTerm W j k u v=
      ⟪S.resolution.band j u,W.U n (S.resolution.band k v)⟫_ℂ:=by
  unfold actualCanonicalTerm
  change ⟪S.resolution.band j u,W.U (max j k) (S.resolution.band k v)⟫_ℂ=_
  rw [←W.nested S T l (max j k) n (max_le hj hk)]
  simp only [ContinuousLinearMap.mul_apply]
  rw [actualCanonicalBand_cut_fixed (S:=S) k (max j k) (le_max_right _ _),
    ←(S.cut_band (max j k+1:ℕ)).hermitian,
    actualCanonicalBand_cut_fixed (S:=S) j (max j k) (le_max_left _ _)]
theorem actualCanonicalTerms_partial (n:ℕ) (u v:S.resolution.smooth):
    (∑ j∈Finset.range (n+1),∑ k∈Finset.range (n+1),actualCanonicalTerm W j k u v)=
      ⟪(u:H),W.U n v⟫_ℂ:=by
  have h (j:ℕ) (hj:j∈Finset.range (n+1)) (k:ℕ) (hk:k∈Finset.range (n+1)):
      actualCanonicalTerm W j k u v=⟪S.resolution.band j u,W.U n (S.resolution.band k v)⟫_ℂ:=
    actualCanonicalTerm_big W j k n (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) u v
  rw [Finset.sum_congr rfl (fun j hj=>Finset.sum_congr rfl (fun k hk=>h j hj k hk))]
  simp_rw [←inner_sum,←map_sum]
  rw [←sum_inner,←ContinuousLinearMap.sum_apply,←ContinuousLinearMap.sum_apply]
  change ⟪(∑ j∈Finset.range (n+1),S.read (sliceSymbol j)) u,
      W.U n ((∑ j∈Finset.range (n+1),S.read (sliceSymbol j)) v)⟫_ℂ=_
  rw [S.slice_sum _ (Nat.succ_pos _),(S.cut_band (n+1:ℕ)).hermitian,
    ←ContinuousLinearMap.mul_apply,←ContinuousLinearMap.mul_apply,W.compressed S T l]
theorem actualCanonicalReadZero_limit (u v:S.resolution.smooth):
    Tendsto (fun n=>⟪(u:H),W.U n v⟫_ℂ) atTop (𝓝 (actualCanonicalReadZero W u v)):=by
  let Q (n:ℕ):Finset (ℕ×ℕ):=(Finset.range (n+1)).product (Finset.range (n+1))
  have ht:Tendsto Q atTop atTop:=by
    apply tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop (a.sup fun z=>max z.1 z.2)] with n hn
    intro z hz
    have h:= (Finset.le_sup (f:=fun z:ℕ×ℕ=>max z.1 z.2) hz).trans hn
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_left _ _).trans h)),
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_right _ _).trans h))⟩
  have h:=(actualCanonicalTerm_summable W u v).hasSum.comp ht
  change Tendsto (fun n=>∑ z∈Q n,actualCanonicalTerm W z.1 z.2 u v) atTop
    (𝓝 (actualCanonicalReadZero W u v)) at h
  have he (n:ℕ):(∑ z∈Q n,actualCanonicalTerm W z.1 z.2 u v)=⟪(u:H),W.U n v⟫_ℂ:=by
    unfold Q
    exact (Finset.sum_product' (Finset.range (n+1)) (Finset.range (n+1))
      (fun j k=>actualCanonicalTerm W j k u v)).trans (actualCanonicalTerms_partial W n u v)
  exact h.congr' (Eventually.of_forall he)
theorem actualCanonicalReadZero_cut (n:ℕ) (u v:H):
    actualCanonicalReadZero W ((S.resolution.input (n+1)).includeBand u)
      ((S.resolution.input (n+1)).includeBand v)=⟪u,W.U n v⟫_ℂ:=by
  have h:=actualCanonicalReadZero_limit W ((S.resolution.input (n+1)).includeBand u)
    ((S.resolution.input (n+1)).includeBand v)
  have h' : Tendsto (fun k:ℕ=>⟪((S.resolution.input (n+1)).includeBand u:H),
      W.U k ((S.resolution.input (n+1)).includeBand v)⟫_ℂ) atTop (𝓝 ⟪u,W.U n v⟫_ℂ):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with k hk
    rw [actualCanonicalCut_input S,actualCanonicalCut_input S,(S.cut_band (n+1:ℕ)).hermitian,
      ←ContinuousLinearMap.mul_apply,←ContinuousLinearMap.mul_apply,W.nested S T l n k hk]
  exact tendsto_nhds_unique h h'
#print axioms XuGap.actualCanonicalBand_cut_fixed
#print axioms XuGap.actualCanonicalTerm_big
#print axioms XuGap.actualCanonicalTerms_partial
#print axioms XuGap.actualCanonicalReadZero_limit
#print axioms XuGap.actualCanonicalReadZero_cut
end XuGap
