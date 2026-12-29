import XuGap.OriginalU10ValidWordRead851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped InnerProductSpace
variable {W H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 (G:OriginalU10ValidWordChart851 W) (read:OriginalU10ValidIndex851 G→H)
/-- Any exact actual operator identity on the valid raw OS word vectors
extends linearly to raw finite combinations, no domain or new
completion postulate. -/
theorem originalU10ValidLinearRead851 (K:OriginalU10ValidIndex851 G→OriginalU10ValidIndex851 G)
    (O:H→L[ℂ]H) (h:∀ L,O (read L)=read (K L)) (v:OriginalU10ValidRaw851 G):
    O (originalU10ValidRawRead851 G read v)=
      originalU10ValidRawRead851 G read (Finsupp.lmapDomain ℂ ℂ K v):=by
  let f:OriginalU10ValidRaw851 G→ₗ[ℂ]H:=O.toLinearMap.comp (originalU10ValidRawRead851 G read)
  let g:OriginalU10ValidRaw851 G→ₗ[ℂ]H:=(originalU10ValidRawRead851 G read).comp (Finsupp.lmapDomain ℂ ℂ K)
  have he:f=g:=by
    apply Finsupp.lhom_ext
    intro L c
    simp [f,g,originalU10ValidRawRead851,Finsupp.mapDomain_single,h]
  exact LinearMap.congr_fun he v
variable (S:JointSpectrum H)
 (hHeat:∀ t:ℝ,0≤t→∀ L,S.read (actualPhysicalHeatSymbol t) (read L)=read (originalU10ValidShift851 G t L))
include hHeat in
theorem originalU10ValidRawHeatRead851 (t:ℝ)(ht:0≤t)(v:OriginalU10ValidRaw851 G):
    S.read (actualPhysicalHeatSymbol t) (originalU10ValidRawRead851 G read v)=
      originalU10ValidRawRead851 G read (originalU10ValidHeat851 G t v):=
  originalU10ValidLinearRead851 G read _ _ (hHeat t ht) v

variable [CompleteSpace H] (O B:ℕ→H→L[ℂ]H)
 (hO:∀ q L,O q (read L)=read (originalU10ValidFirst851 G q L))
 (hB:∀ q L,B q (read L)=read (originalU10ValidBack851 G q L))
 (hAdj:∀ q,ContinuousLinearMap.adjoint (O q)=B q)
include hO in
omit [CompleteSpace H] in
theorem originalU10ValidRawPrependRead851 (q:ℕ)(u v:OriginalU10ValidRaw851 G):
    ⟪originalU10ValidRawRead851 G read u,O q (originalU10ValidRawRead851 G read v)⟫_ℂ=
      ⟪originalU10ValidRawRead851 G read u,originalU10ValidRawRead851 G read (originalU10ValidA851 G q v)⟫_ℂ:=by
  unfold originalU10ValidA851
  rw [originalU10ValidLinearRead851 G read _ _ (hO q)]
include hO hB hAdj in
theorem originalU10ValidRawAdjointRead851 (q:ℕ)(u v:OriginalU10ValidRaw851 G):
    ⟪originalU10ValidRawRead851 G read (originalU10ValidA851 G q u),
       originalU10ValidRawRead851 G read v⟫_ℂ=
      ⟪originalU10ValidRawRead851 G read u,
        originalU10ValidRawRead851 G read (originalU10ValidB851 G q v)⟫_ℂ:=by
  unfold originalU10ValidA851 originalU10ValidB851
  rw [←originalU10ValidLinearRead851 G read _ _ (hO q),←ContinuousLinearMap.adjoint_inner_right,
    hAdj,originalU10ValidLinearRead851 G read _ _ (hB q)]
#print axioms originalU10ValidLinearRead851
#print axioms originalU10ValidRawHeatRead851
#print axioms originalU10ValidRawPrependRead851
#print axioms originalU10ValidRawAdjointRead851
end
end XuGap.NativeSchwartz
