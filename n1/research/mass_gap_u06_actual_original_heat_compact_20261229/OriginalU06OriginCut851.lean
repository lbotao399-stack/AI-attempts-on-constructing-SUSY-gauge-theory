import XuGap.OriginalU06PointForm851
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap.NativeSchwartz
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 {S:JointSpectrum H} (M:OriginalU06HeatFamily851 S)
theorem originalU06Nested_nat851 (n k:ℕ) (h:n≤k):
    S.cut (n+1:ℕ)*originalU06SharpCut851 S M k*S.cut (n+1:ℕ)=originalU06SharpCut851 S M n:=by
  simpa [Nat.cast_add,Nat.cast_one,add_comm] using originalU06SharpCut_nested851 S M h
theorem originalU06Band_cut_fixed851 (j n:ℕ) (h:j≤n) (v:H):
    S.cut (n+1:ℕ) (S.resolution.band j v)=S.resolution.band j v:=by
  have hN:(j:ℝ)≤n:=by exact_mod_cast h
  change (S.read (energySymbol (n+1:ℕ))) (S.read (sliceSymbol j) v)=_
  rw [←ContinuousLinearMap.mul_apply,←S.mul (energySymbol_bounded _) (slice_bounded j)]
  have hsym:(fun p=>energySymbol (n+1:ℕ) p*sliceSymbol j p)=sliceSymbol j:=by
    funext p
    unfold sliceSymbol
    split_ifs with hp
    · have hE:p.1≤(n:ℝ)+1:=by linarith [hp.2]
      simp [energySymbol,hE]
    · simp
  rw [hsym]
  rfl
theorem originalU06Term_big851 (j k n:ℕ) (hj:j≤n) (hk:k≤n) (u v:S.resolution.smooth):
    originalU06HeatTerm851 M j k u v=
      ⟪S.resolution.band j u,originalU06SharpCut851 S M n (S.resolution.band k v)⟫_ℂ:=by
  unfold originalU06HeatTerm851
  change ⟪S.resolution.band j u,originalU06SharpCut851 S M (max j k) (S.resolution.band k v)⟫_ℂ=_
  rw [←originalU06Nested_nat851 M (max j k) n (max_le hj hk)]
  simp only [ContinuousLinearMap.mul_apply]
  rw [originalU06Band_cut_fixed851 (S:=S) k (max j k) (le_max_right _ _),
    ←(S.cut_band (max j k+1:ℕ)).hermitian,
    originalU06Band_cut_fixed851 (S:=S) j (max j k) (le_max_left _ _)]
theorem originalU06Terms_partial851 (n:ℕ) (u v:S.resolution.smooth):
    (∑ j∈Finset.range (n+1),∑ k∈Finset.range (n+1),originalU06HeatTerm851 M j k u v)=
      ⟪(u:H),originalU06SharpCut851 S M n v⟫_ℂ:=by
  have h (j:ℕ) (hj:j∈Finset.range (n+1)) (k:ℕ) (hk:k∈Finset.range (n+1)):
      originalU06HeatTerm851 M j k u v=⟪S.resolution.band j u,originalU06SharpCut851 S M n (S.resolution.band k v)⟫_ℂ:=
    originalU06Term_big851 M j k n (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) u v
  rw [Finset.sum_congr rfl (fun j hj=>Finset.sum_congr rfl (fun k hk=>h j hj k hk))]
  simp_rw [←inner_sum,←map_sum]
  rw [←sum_inner,←ContinuousLinearMap.sum_apply,←ContinuousLinearMap.sum_apply]
  change ⟪(∑ j∈Finset.range (n+1),S.read (sliceSymbol j)) u,
      originalU06SharpCut851 S M n ((∑ j∈Finset.range (n+1),S.read (sliceSymbol j)) v)⟫_ℂ=_
  rw [S.slice_sum _ (Nat.succ_pos _),(S.cut_band (n+1:ℕ)).hermitian,
    ←ContinuousLinearMap.mul_apply,←ContinuousLinearMap.mul_apply,originalU06Nested_nat851 M n n le_rfl]
theorem originalU06Origin_limit851 (u v:S.resolution.smooth):
    Tendsto (fun n=>⟪(u:H),originalU06SharpCut851 S M n v⟫_ℂ) atTop (𝓝 (originalU06Origin851 M u v)):=by
  let Q (n:ℕ):Finset (ℕ×ℕ):=(Finset.range (n+1)).product (Finset.range (n+1))
  have ht:Tendsto Q atTop atTop:=by
    apply tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop (a.sup fun z=>max z.1 z.2)] with n hn
    intro z hz
    have h:= (Finset.le_sup (f:=fun z:ℕ×ℕ=>max z.1 z.2) hz).trans hn
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_left _ _).trans h)),
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_right _ _).trans h))⟩
  have h:=(originalU06HeatTerm851_summable M u v).hasSum.comp ht
  change Tendsto (fun n=>∑ z∈Q n,originalU06HeatTerm851 M z.1 z.2 u v) atTop
    (𝓝 (originalU06Origin851 M u v)) at h
  have he (n:ℕ):(∑ z∈Q n,originalU06HeatTerm851 M z.1 z.2 u v)=⟪(u:H),originalU06SharpCut851 S M n v⟫_ℂ:=by
    unfold Q
    exact (Finset.sum_product' (Finset.range (n+1)) (Finset.range (n+1))
      (fun j k=>originalU06HeatTerm851 M j k u v)).trans (originalU06Terms_partial851 M n u v)
  exact h.congr' (Eventually.of_forall he)
theorem originalU06Input_cut851 (n:ℕ) (u:H):
    ((S.resolution.input (n+1)).includeBand u:H)=S.cut (n+1:ℕ) u:=by
  change (∑ j∈Finset.range (n+1),S.read (sliceSymbol j)) u=S.cut (n+1:ℕ) u
  rw [S.slice_sum _ (Nat.succ_pos _)]
theorem originalU06Origin_cut851 (n:ℕ) (u v:H):
    originalU06Origin851 M ((S.resolution.input (n+1)).includeBand u)
      ((S.resolution.input (n+1)).includeBand v)=⟪u,originalU06SharpCut851 S M n v⟫_ℂ:=by
  have h:=originalU06Origin_limit851 M ((S.resolution.input (n+1)).includeBand u)
    ((S.resolution.input (n+1)).includeBand v)
  have h' : Tendsto (fun k:ℕ=>⟪((S.resolution.input (n+1)).includeBand u:H),
      originalU06SharpCut851 S M k ((S.resolution.input (n+1)).includeBand v)⟫_ℂ) atTop (𝓝 ⟪u,originalU06SharpCut851 S M n v⟫_ℂ):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with k hk
    rw [originalU06Input_cut851,originalU06Input_cut851,(S.cut_band (n+1:ℕ)).hermitian,
      ←ContinuousLinearMap.mul_apply,←ContinuousLinearMap.mul_apply,originalU06Nested_nat851 M n k hk]
  exact tendsto_nhds_unique h h'
#print axioms XuGap.NativeSchwartz.originalU06Term_big851
#print axioms XuGap.NativeSchwartz.originalU06Terms_partial851
#print axioms XuGap.NativeSchwartz.originalU06Origin_limit851
#print axioms XuGap.NativeSchwartz.originalU06Origin_cut851
end XuGap.NativeSchwartz
