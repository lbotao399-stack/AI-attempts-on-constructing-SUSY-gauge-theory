import XuGap.OriginalU10ValidWeakRead851
import XuGap.OriginalU10ShortValidRead851
namespace XuGap.NativeSchwartz
noncomputable section
open Set
open scoped InnerProductSpace
variable {W H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (G:OriginalU10ValidWordChart851 W) (read:OriginalU10ValidIndex851 G→H)
 (hDense:Dense (↑(Submodule.span ℂ (Set.range read)):Set H))
 (S:JointSpectrum H) (vac:H) (hVac:read (originalU10ValidEmpty851 G)=vac)
 (ω:List W→ℂ)
 (hGram:∀ L K:OriginalU10ValidIndex851 G,⟪read L,read K⟫_ℂ=ω (L.val.reverse.map G.reflection++K.val))
 (O B:ℕ→H→L[ℂ]H)
 (hAdj:∀ q,ContinuousLinearMap.adjoint (O q)=B q)
 (hO:∀ q (L K:OriginalU10ValidIndex851 G),⟪read L,O q (read K)⟫_ℂ=⟪read L,read (originalU10ValidFirst851 G q K)⟫_ℂ)
 (hB:∀ q (L K:OriginalU10ValidIndex851 G),⟪read L,B q (read K)⟫_ℂ=⟪read L,read (originalU10ValidBack851 G q K)⟫_ℂ)
 (hHeat:∀ t:ℝ,0≤t→∀ L,S.read (actualPhysicalHeatSymbol t) (read L)=read (originalU10ValidShift851 G t L))
include hDense hVac hGram hAdj hO hB hHeat in
/-- One actual OS source and actual slab O with its actual reflected
adjoint suffice for both normalized two/four scalar reads. The only
Gram premise is the literal positive valid words of the original OS
carrier. No independent hTwo/hFour or raw prepend operator. -/
theorem originalU10ValidSlabBothReads851:
    (∀ q,‖O q vac‖^2=(ω (originalU10ShortTwoWord851.map (G.normAtom q))).re) ∧
    (∀ q T:ℕ,‖S.read (actualPhysicalHeatSymbol ((T:ℝ)*G.scale q))
      (ContinuousLinearMap.adjoint (O q) (O q vac))‖^2=
       (ω ((originalU10ShortFourWord851 G.epsilon (T:ℝ)).map (G.normAtom q))).re):=by
  let R:=originalU10ValidRawRead851 G read
  have hV:R (originalU10ValidUnit851 G)=vac:=by
    simpa only [R,originalU10ValidUnit851,originalU10ValidRawRead_basis851] using hVac
  have hOv:∀ q K,O q (read K)=read (originalU10ValidFirst851 G q K):=fun q=>
    originalU10ValidPrependVector851 G read hDense (originalU10ValidFirst851 G q) (O q) (hO q)
  have hBv:∀ q K,B q (read K)=read (originalU10ValidBack851 G q K):=fun q=>
    originalU10ValidPrependVector851 G read hDense (originalU10ValidBack851 G q) (B q) (hB q)
  have hr:=originalU10ValidRawPrependRead851 G read O hOv
  have ha:=originalU10ValidRawAdjointRead851 G read O B hOv hBv hAdj
  have ht:=originalU10ValidRawHeatRead851 G read S hHeat
  refine ⟨?_,?_⟩
  · intro q
    exact originalU10ShortValidTwoRead851 R (originalU10ValidRawRead_dense851 G read hDense)
      vac (originalU10ValidUnit851 G) hV O (originalU10ValidA851 G) hr
      (G.normAtom) ω (originalU10ValidRawTwoGram851 G read ω hGram) q
  · intro q T
    exact originalU10ShortValidFourRead851 S R (originalU10ValidRawRead_dense851 G read hDense)
      vac (originalU10ValidUnit851 G) hV O (originalU10ValidA851 G) (originalU10ValidB851 G)
      hr ha (originalU10ValidHeat851 G) ht G.scale G.scale_nonneg G.epsilon (G.normAtom) ω
      (originalU10ValidRawFourGram851 G read ω hGram) q T
#print axioms originalU10ValidSlabBothReads851
end
end XuGap.NativeSchwartz
