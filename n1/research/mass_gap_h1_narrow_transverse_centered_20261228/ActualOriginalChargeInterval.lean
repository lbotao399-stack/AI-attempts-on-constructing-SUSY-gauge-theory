import XuGap.ActualNativeChargeRaw
import XuGap.ActualScalarIntervalCommute
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace XuGap
open ActualUltraPreHilbert
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
def actualBoundedOriginalCharge (E:ℝ) (hE:0≤E) (b:Bool) (i:Fin 2):H→L[ℂ] H :=
  if b then X.fields.susy.cutBar X.energy hE i else X.fields.susy.cutQ X.energy hE i

theorem actualOriginalMomentum_read (E:ℝ) (hE:0≤E) (j:Fin 4) (v:H):
    (X.fields.susy.P j (originalSmoothCut S E v):H)=S.read (momentumSymbol j E) v:=by
  let x:=originalSmoothCut S E v
  have hfix:S.cut E x=(x:H):=by
    change S.cut E (S.cut E v)=S.cut E v
    rw [←ContinuousLinearMap.mul_apply,S.nested le_rfl]
  have h:=X.generator_map j (S.cut E) x x hfix.symm (fun t=>(S.U_cut _ _).symm)
  rw [h,X.generators j E hE x]
  change S.read (momentumSymbol j E) (S.cut E v)=_
  rw [←ContinuousLinearMap.mul_apply]
  change (S.read (momentumSymbol j E)*S.read (energySymbol E)) v=_
  rw [←S.mul (momentum_bounded _ _) (energySymbol_bounded _)]
  congr 2
  funext p
  unfold momentumSymbol
  split
  next hp=>simp [energySymbol,hp.2]
  next hp=>simp

theorem actualBoundedOriginalCharge_commMomentum (E:ℝ) (hE:0≤E) (b:Bool) (i:Fin 2) (j:Fin 4):
    Commute (actualBoundedOriginalCharge X E hE b i) (S.read (momentumSymbol j E)):=by
  let F:Module.End ℂ S.resolution.smooth:=if b then X.fields.susy.bar i else X.fields.susy.Q i
  have hF (x:S.resolution.smooth)(hx:S.cut E x=(x:H)):S.cut E (F x)=(F x:H):=by
    cases b
    · exact (X.fields.susy.preserve X.energy hE hx i).1
    · exact (X.fields.susy.preserve X.energy hE hx i).2
  have hc:Commute (X.fields.susy.P j) F:=by
    cases b
    · exact X.fields.susy.commQ j i
    · exact X.fields.susy.commBar j i
  have hA (v:H):actualBoundedOriginalCharge X E hE b i v=(F (originalSmoothCut S E v):H):=by
    cases b <;> rfl
  apply ContinuousLinearMap.ext
  intro v
  let x:=originalSmoothCut S E v
  have hx:S.cut E x=(x:H):=by
    change S.cut E (S.cut E v)=S.cut E v
    rw [←ContinuousLinearMap.mul_apply,S.nested le_rfl]
  have hP:S.cut E (X.fields.susy.P j x)=(X.fields.susy.P j x:H):=
    (X.generator_map j (S.cut E) x x hx.symm (fun t=>(S.U_cut _ _).symm)).symm
  have h1:originalSmoothCut S E (X.fields.susy.P j x)=X.fields.susy.P j x:=Subtype.ext hP
  have h2:originalSmoothCut S E (F x)=F x:=Subtype.ext (hF x hx)
  change actualBoundedOriginalCharge X E hE b i (S.read (momentumSymbol j E) v)=
    S.read (momentumSymbol j E) (actualBoundedOriginalCharge X E hE b i v)
  rw [hA,←actualOriginalMomentum_read X E hE j v,h1,hA,←actualOriginalMomentum_read X E hE j _,h2]
  exact congrArg Subtype.val (DFunLike.congr_fun hc.eq x).symm

def actualCutCoord (E:ℝ) (hE:0≤E) (j:Fin 4) (p:FourMomentum):Set.Icc (-E) E :=
  ⟨(momentumSymbol j E p).re,by
    unfold momentumSymbol
    split
    next hp =>
      simp only [Complex.ofReal_re]
      exact abs_le.mp ((component_future j p hp.1).trans hp.2)
    next hp=>simp [hE]⟩

theorem actualCutCoord_measurable (E:ℝ) (hE:0≤E) (j:Fin 4):
    Measurable (actualCutCoord E hE j):=
  (Complex.continuous_re.measurable.comp (momentum_bounded j E).1).subtype_mk

omit [CompleteSpace H] in
theorem actualCutCoord_read (E:ℝ) (hE:0≤E) (j:Fin 4):
    S.read (fun p=>(↑((actualCutCoord E hE j p:ℝ)):ℂ))=S.read (momentumSymbol j E):=by
  congr 1
  funext p
  unfold actualCutCoord momentumSymbol
  split <;> simp

theorem actualBoundedOriginalCharge_commInterval (E:ℝ) (hE:0≤E) (b:Bool) (i:Fin 2) (j:Fin 4) (a c:ℝ):
    Commute (actualBoundedOriginalCharge X E hE b i)
      (S.read (actualScalarIntervalSymbol (actualCutCoord E hE j) a c)):=by
  letI : CompactSpace (Set.Icc (-E) E):=isCompact_iff_compactSpace.mp isCompact_Icc
  apply actualScalarInterval_commute S (actualCutCoord E hE j) (actualCutCoord_measurable E hE j)
  rw [actualCutCoord_read (S:=S) E hE j]
  exact actualBoundedOriginalCharge_commMomentum X E hE b i j

#print axioms XuGap.actualOriginalMomentum_read
#print axioms XuGap.actualBoundedOriginalCharge_commMomentum
#print axioms XuGap.actualCutCoord_measurable
#print axioms XuGap.actualCutCoord_read
#print axioms XuGap.actualBoundedOriginalCharge_commInterval
end XuGap
