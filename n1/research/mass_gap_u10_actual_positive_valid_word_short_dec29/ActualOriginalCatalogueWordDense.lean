import XuGap.ActualOriginalBasisCatalogueWords
noncomputable section
open Set Filter Topology
namespace XuGap.NativeSchwartz
variable {H ι J:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:ContinuumFields S.resolution ι) (b:J→ι)
 (M:ι→OriginalU06HeatFamily851 S)
 (hM:∀ i f,(F.smear i f).act=originalU06ActualSmear851 (M i) f)
 (hLin:∀ i,∃ A:Finset J,∃ c:J→ℂ,∀ u v:S.resolution.smooth,
    (F.form i).read 0 u v=∑ j∈A,c j*(F.form (b j)).read 0 u v)
 (f:ℕ→SpaceTest) (hf:∀ n,HasCompactSupport (⇑(f n):Momentum→ℂ))
 (hF:∀ g:SpaceTest,HasCompactSupport (⇑g:Momentum→ℂ)→
      ∃ e:ℕ→ℕ,Tendsto (fun n=>f (e n)) atTop (𝓝 g))
 (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
include hM hLin hF hDense in
theorem actualOriginalCatalogueWord_dense:
    Dense (↑(Submodule.span ℂ (range (fun l:List (J×ℕ)=>(actualOriginalCatalogueWord F b f hf l:H)))):Set H):=by
  let W:=Submodule.span ℂ (range (fun l:List (J×ℕ)=>(actualOriginalCatalogueWord F b f hf l:H)))
  let C:=W.topologicalClosure
  have hB(l:List (J×ActualPhysicalCompactTest)):(actualOriginalBasisWord F b l:H)∈C:=by
    obtain ⟨e,he⟩:=actualOriginalBasisWord_catalogue F b M hM f hf hF l
    have ht:Tendsto (fun n=>(actualOriginalCatalogueWord F b f hf (e n):H)) atTop
        (𝓝 (actualOriginalBasisWord F b l:H)):=by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (g:=fun n=>2*S.resolution.pieces.p 2
        (actualOriginalCatalogueWord F b f hf (e n)-actualOriginalBasisWord F b l))
        (fun _=>norm_nonneg _) (fun n=>?_ ) ?_
      · simpa only [Submodule.coe_sub] using S.resolution.norm_bound (actualOriginalCatalogueWord F b f hf (e n)-actualOriginalBasisWord F b l)
      · simpa only [mul_zero] using (he 2).const_mul (2:ℝ)
    exact mem_closure_of_tendsto ht (Eventually.of_forall fun n=>Submodule.subset_span ⟨e n,rfl⟩)
  have hAll:↑(F.generated.map S.resolution.smooth.subtype)⊆(C:Set H):=by
    rintro x ⟨v,hv,rfl⟩
    have hV:=actualOriginalGenerated_basisSpan F b M hM hLin hv
    clear hv
    induction hV using Submodule.span_induction with
    | mem u hu=>obtain ⟨l,rfl⟩:=hu;exact hB l
    | zero=>exact C.zero_mem
    | add u v hu hv h1 h2=>exact C.add_mem h1 h2
    | smul c u hu h1=>exact C.smul_mem c h1
  apply Dense.of_closure
  exact hDense.mono hAll

variable [Encodable J]
def actualOriginalCatalogueWordEnum (n:ℕ):List (J×ℕ):=
  (Encodable.decode n).getD []
def actualOriginalCatalogueWordRoster (n:ℕ):H:=
  actualOriginalCatalogueWord F b f hf (actualOriginalCatalogueWordEnum (J:=J) n)
theorem actualOriginalCatalogueWordRoster_encode (l:List (J×ℕ)):
    actualOriginalCatalogueWordRoster F b f hf (Encodable.encode l)=(actualOriginalCatalogueWord F b f hf l:H):=by
  simp [actualOriginalCatalogueWordRoster,actualOriginalCatalogueWordEnum,Encodable.encodek]
include hM hLin hF hDense in
theorem actualOriginalCatalogueWordRoster_dense:
    Dense (↑(Submodule.span ℂ (range (actualOriginalCatalogueWordRoster F b f hf))):Set H):=by
  apply (actualOriginalCatalogueWord_dense F b M hM hLin f hf hF hDense).mono
  apply Submodule.span_mono
  rintro x ⟨l,rfl⟩
  exact ⟨Encodable.encode l,actualOriginalCatalogueWordRoster_encode F b f hf l⟩
#print axioms actualOriginalCatalogueWord_dense
#print axioms actualOriginalCatalogueWordRoster_encode
#print axioms actualOriginalCatalogueWordRoster_dense
end XuGap.NativeSchwartz
