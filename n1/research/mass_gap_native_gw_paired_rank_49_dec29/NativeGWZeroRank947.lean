import XuGap.NativeGWBlockBinding947
namespace XuGap.NativeGWZeroRank947
noncomputable section
open scoped InnerProductSpace
open XuGap.NativeGWActualProjection947 XuGap.NativeGWBlockBinding947 XuGap.NativeGWIndex947
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

abbrev preferredKer (P F:Submodule ℂ E):Submodule ℂ P:=LinearMap.ker (blockA (splitOccupied P F))

theorem preferredKer_iff (P F:Submodule ℂ E) (u:P):
    u∈preferredKer P F↔nativeHalf P F (u:E)=0:=by
  constructor
  · intro h
    have hz:=LinearMap.mem_ker.mp h
    have he:=blockA_energy P F u
    rw [hz,inner_zero_right,Complex.zero_re] at he
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (nativeHalf P F (u:E))])
  · intro h
    have h1:=nativeHalf_plus_norm P F u
    rw [h,norm_zero] at h1
    have hz:(F.orthogonalProjection (u:E):E)=0:=norm_eq_zero.mp h1.symm
    apply LinearMap.mem_ker.mpr
    rw [blockA_occupied,hz,map_zero]

theorem fullKernel_is_preferred (P F:Submodule ℂ E) (c:ℝ) (hc:0<c)
    (hOpp:∀ u:Pᗮ,c*‖u‖≤‖nativeHalf P F (u:E)‖)
    (v:E) (hv:v∈LinearMap.ker (nativeHalf P F)):v∈P:=by
  rw [full_kernel_split] at hv
  obtain ⟨p,hp,q,hq,hpq⟩:=Submodule.mem_sup.mp hv
  have hqK:q∈LinearMap.ker (nativeHalf P F) ⊓ Pᗮ:=by rw [minus_kernel];exact hq
  have hq0:nativeHalf P F q=0:=LinearMap.mem_ker.mp hqK.1
  have h:=hOpp ⟨q,hq.2⟩
  change c*‖q‖≤‖nativeHalf P F q‖ at h
  rw [hq0,norm_zero] at h
  have hzero:q=0:=norm_eq_zero.mp (le_antisymm ((nonpos_of_mul_nonpos_right h hc)) (norm_nonneg _))
  rw [hzero,add_zero] at hpq
  exact hpq ▸ hp.1

/-- Actual full zero space equals the preferred block zero space
once the literal opposite gap is positive. -/
def fullKernelEquiv (P F:Submodule ℂ E) (c:ℝ) (hc:0<c)
    (hOpp:∀ u:Pᗮ,c*‖u‖≤‖nativeHalf P F (u:E)‖):
    preferredKer P F ≃ₗ[ℂ] LinearMap.ker (nativeHalf P F):=by
  let j:preferredKer P F→ₗ[ℂ]LinearMap.ker (nativeHalf P F):=
    {toFun:=fun u=>⟨u.1.1,LinearMap.mem_ker.mpr ((preferredKer_iff P F _).mp u.2)⟩
     map_add':=fun a b=>Subtype.ext rfl
     map_smul':=fun a b=>Subtype.ext rfl}
  apply LinearEquiv.ofBijective j
  constructor
  · intro u v h
    have hh:u.1.1=v.1.1:=congrArg (fun w:LinearMap.ker (nativeHalf P F)=>w.1) h
    exact Subtype.ext (Subtype.ext hh)
  · intro v
    let u:P:=⟨v.1,fullKernel_is_preferred P F c hc hOpp v.1 v.2⟩
    exact ⟨⟨u,(preferredKer_iff P F _).mpr (LinearMap.mem_ker.mp v.2)⟩,Subtype.ext rfl⟩

theorem preferred_rank_lower (P F:Submodule ℂ E) (c a:ℝ) (hc:0<c) (hc1:c≤1) (ha:a<c)
    (hOpp:∀ u:Pᗮ,c*‖u‖≤‖nativeHalf P F (u:E)‖)
    (L:Submodule ℂ P)
    (hL:∀ u∈L,‖nativeHalf P F (u:E)‖≤a*‖u‖):
    Module.finrank ℂ L≤Module.finrank ℂ (preferredKer P F):=by
  let K:=preferredKer P F
  let J:L→ₗ[ℂ]K:=K.orthogonalProjection.toLinearMap.comp L.subtype
  have hj:Function.Injective J:=by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    have hu':(u:P)∈Kᗮ:=(K.orthogonalProjection_eq_zero_iff).mp (by exact hu)
    have h:=nativeHalf_preferred_gap P F c hc.le hc1 hOpp u.1 hu'
    have hh:=h.trans (hL u.1 u.2)
    have hn:‖(u:P)‖=0:=by
      by_contra! hne
      have hp:0<‖(u:P)‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      exact (not_le_of_gt (mul_lt_mul_of_pos_right ha hp)) hh
    apply Subtype.ext
    exact norm_eq_zero.mp hn
  exact LinearMap.finrank_le_finrank_of_injective hj

theorem preferred_rank_upper (P F:Submodule ℂ E) (c e:ℝ) (_hc:0<c) (he:e<c)
    (R:Submodule ℂ P) (T:P→E)
    (hHigh:∀ u∈Rᗮ,c*‖u‖≤‖T u‖)
    (hDiff:∀ u:P,‖T u-nativeHalf P F (u:E)‖≤e*‖u‖):
    Module.finrank ℂ (preferredKer P F)≤Module.finrank ℂ R:=by
  let K:=preferredKer P F
  let J:K→ₗ[ℂ]R:=R.orthogonalProjection.toLinearMap.comp K.subtype
  have hj:Function.Injective J:=by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    have hu':(u:P)∈Rᗮ:=(R.orthogonalProjection_eq_zero_iff).mp (by exact hu)
    have hz:=hDiff u.1
    rw [(preferredKer_iff P F _).mp u.2,sub_zero] at hz
    have hh:=(hHigh u.1 hu').trans hz
    have hn:‖(u:P)‖=0:=by
      by_contra! hne
      have hp:0<‖(u:P)‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      exact (not_le_of_gt (mul_lt_mul_of_pos_right he hp)) hh
    apply Subtype.ext
    exact norm_eq_zero.mp hn
  exact LinearMap.finrank_le_finrank_of_injective hj

theorem nativeHalf_exact_rank (P F:Submodule ℂ E) (c a e:ℝ) (hc:0<c) (hc1:c≤1)
    (ha:a<c) (he:e<c) (hOpp:∀ u:Pᗮ,c*‖u‖≤‖nativeHalf P F (u:E)‖)
    (L R:Submodule ℂ P) (T:P→E) (k:ℕ)
    (hL:∀ u∈L,‖nativeHalf P F (u:E)‖≤a*‖u‖)
    (hHigh:∀ u∈Rᗮ,c*‖u‖≤‖T u‖)
    (hDiff:∀ u:P,‖T u-nativeHalf P F (u:E)‖≤e*‖u‖)
    (hLk:k≤Module.finrank ℂ L) (hRk:Module.finrank ℂ R≤k):
    Module.finrank ℂ (LinearMap.ker (nativeHalf P F))=k:=by
  have hD:Module.finrank ℂ (preferredKer P F)=Module.finrank ℂ (LinearMap.ker (nativeHalf P F)):=
    LinearEquiv.finrank_eq (fullKernelEquiv P F c hc hOpp)
  rw [←hD]
  exact le_antisymm ((preferred_rank_upper P F c e hc he R T hHigh hDiff).trans hRk)
    (hLk.trans (preferred_rank_lower P F c a hc hc1 ha hOpp L hL))

end
end XuGap.NativeGWZeroRank947
#print axioms XuGap.NativeGWZeroRank947.preferredKer_iff
#print axioms XuGap.NativeGWZeroRank947.fullKernel_is_preferred
#print axioms XuGap.NativeGWZeroRank947.fullKernelEquiv
#print axioms XuGap.NativeGWZeroRank947.preferred_rank_lower
#print axioms XuGap.NativeGWZeroRank947.preferred_rank_upper
#print axioms XuGap.NativeGWZeroRank947.nativeHalf_exact_rank