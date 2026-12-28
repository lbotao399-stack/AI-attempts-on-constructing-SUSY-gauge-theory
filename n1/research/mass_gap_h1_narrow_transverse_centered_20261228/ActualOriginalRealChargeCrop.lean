import XuGap.ActualTransverseCrop
import XuGap.SpinOnBand
import XuGap.Transport
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open ActualUltraPreHilbert
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
theorem actualBoundedOriginalCharge_commCut (E:ℝ) (hE:0≤E) (b:Bool) (i:Fin 2):
    Commute (actualBoundedOriginalCharge X E hE b i) (S.cut E):=by
  let F:Module.End ℂ S.resolution.smooth:=if b then X.fields.susy.bar i else X.fields.susy.Q i
  have hA (v:H):actualBoundedOriginalCharge X E hE b i v=(F (originalSmoothCut S E v):H):=by cases b <;> rfl
  apply ContinuousLinearMap.ext
  intro v
  let x:=originalSmoothCut S E v
  have hx:S.cut E x=(x:H):=by
    change S.cut E (S.cut E v)=S.cut E v
    rw [←ContinuousLinearMap.mul_apply,S.nested le_rfl]
  have hf:originalSmoothCut S E (S.cut E v)=x:=Subtype.ext hx
  change actualBoundedOriginalCharge X E hE b i (S.cut E v)=S.cut E (actualBoundedOriginalCharge X E hE b i v)
  rw [hA,hf,hA]
  cases b
  · exact (X.fields.susy.preserve X.energy hE hx i).1.symm
  · exact (X.fields.susy.preserve X.energy hE hx i).2.symm

theorem actualBoundedOriginalCharge_commCrop (E:ℝ) (hE:0≤E) (b:Bool) (i:Fin 2) (a c d f:ℝ):
    Commute (actualBoundedOriginalCharge X E hE b i) (S.read (actualTransverseCropSymbol E hE a c d f)):=by
  unfold actualTransverseCropSymbol
  rw [S.mul ((energySymbol_bounded E).product (actualScalarInterval_bounded _ (actualCutCoord_measurable E hE 1) a c))
    (actualScalarInterval_bounded _ (actualCutCoord_measurable E hE 2) d f),
    S.mul (energySymbol_bounded E) (actualScalarInterval_bounded _ (actualCutCoord_measurable E hE 1) a c)]
  exact ((actualBoundedOriginalCharge_commCut X E hE b i).mul_right
    (actualBoundedOriginalCharge_commInterval X E hE b i 1 a c)).mul_right
    (actualBoundedOriginalCharge_commInterval X E hE b i 2 d f)

theorem actualBoundedOriginalCharge_commMove (E:ℝ) (hE:0≤E) (b:Bool) (i:Fin 2) (y:Momentum):
    Commute (actualBoundedOriginalCharge X E hE b i) (S.move y):=by
  let F:Module.End ℂ S.resolution.smooth:=if b then X.fields.susy.bar i else X.fields.susy.Q i
  have hA (v:H):actualBoundedOriginalCharge X E hE b i v=(F (originalSmoothCut S E v):H):=by cases b <;> rfl
  apply ContinuousLinearMap.ext
  intro v
  have hcut:originalSmoothCut S E (S.move y v)=S.translate y (originalSmoothCut S E v):=by
    apply Subtype.ext
    change S.cut E (S.U (splitPosition y) v)=S.U (splitPosition y) (S.cut E v)
    exact DFunLike.congr_fun (S.U_cut (splitPosition y) E).eq.symm v
  change actualBoundedOriginalCharge X E hE b i (S.move y v)=S.move y (actualBoundedOriginalCharge X E hE b i v)
  rw [hA,hcut,hA]
  cases b
  · exact congrArg Subtype.val (X.charge i y (originalSmoothCut S E v))
  · exact congrArg Subtype.val (X.chargeAdj i y (originalSmoothCut S E v))

theorem actualRealCut_linear (E:ℝ) (he:0<E) (r:ℝ) (hr:0<r) (z:ℂ):
    X.fields.susy.scaledRealCut z X.energy he hr=
      (↑(Real.sqrt r):ℂ) • ((actualBoundedOriginalCharge X E he.le false 0+
        z • actualBoundedOriginalCharge X E he.le false 1)+
        (actualBoundedOriginalCharge X E he.le true 0+
          conj z • actualBoundedOriginalCharge X E he.le true 1)):=by
  apply ContinuousLinearMap.ext
  intro v
  rfl

theorem actualRealCut_commCrop (E:ℝ) (he:0<E) (r:ℝ) (hr:0<r) (z:ℂ) (a b c d:ℝ):
    Commute (X.fields.susy.scaledRealCut z X.energy he hr) (S.read (actualTransverseCropSymbol E he.le a b c d)):=by
  rw [actualRealCut_linear X E he r hr z]
  exact (((actualBoundedOriginalCharge_commCrop X E he.le false 0 a b c d).add_left
    ((actualBoundedOriginalCharge_commCrop X E he.le false 1 a b c d).smul_left z)).add_left
    ((actualBoundedOriginalCharge_commCrop X E he.le true 0 a b c d).add_left
      ((actualBoundedOriginalCharge_commCrop X E he.le true 1 a b c d).smul_left (conj z)))).smul_left _

theorem actualRealCut_commMove (E:ℝ) (he:0<E) (r:ℝ) (hr:0<r) (z:ℂ) (y:Momentum):
    Commute (X.fields.susy.scaledRealCut z X.energy he hr) (S.move y):=by
  rw [actualRealCut_linear X E he r hr z]
  exact (((actualBoundedOriginalCharge_commMove X E he.le false 0 y).add_left
    ((actualBoundedOriginalCharge_commMove X E he.le false 1 y).smul_left z)).add_left
    ((actualBoundedOriginalCharge_commMove X E he.le true 0 y).add_left
      ((actualBoundedOriginalCharge_commMove X E he.le true 1 y).smul_left (conj z)))).smul_left _

#print axioms XuGap.actualBoundedOriginalCharge_commCut
#print axioms XuGap.actualBoundedOriginalCharge_commCrop
#print axioms XuGap.actualBoundedOriginalCharge_commMove
#print axioms XuGap.actualRealCut_linear
#print axioms XuGap.actualRealCut_commCrop
#print axioms XuGap.actualRealCut_commMove
end XuGap
