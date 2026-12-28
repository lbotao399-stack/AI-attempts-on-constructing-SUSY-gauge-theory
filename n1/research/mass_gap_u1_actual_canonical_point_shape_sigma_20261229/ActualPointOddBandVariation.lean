import XuGap.ActualPointOddVariationMatrix
import XuGap.BandActions
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (K:ActualOperators8Labels X.fields) (i:ι) (hi:X.fields.parity i=true)
 {E:ℝ} (he:0≤E)
include K hi in
theorem actualPointOddBand_Q (a:Fin 2) (x:Momentum):
    bandAct (X.fields.susy.cutQ X.energy he a) true (physicalPoint (X.fields.form i) E x)=
      descentPhase • physicalPoint (X.fields.form (K.qLabel a i)) E x:=by
  let G:=X.fields.susy
  let U:=physicalPoint (X.fields.form i) E x
  let Q:=G.cutQ X.energy he a
  let B:=G.cutBar X.energy he a
  have ha:ContinuousLinearMap.adjoint Q=B:=G.cut_adjoint X.energy he a
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  change ⟪u,(descentPhase • (Q*U+U*Q)) v⟫_ℂ=_
  rw [ContinuousLinearMap.smul_apply,inner_smul_right,ContinuousLinearMap.smul_apply,inner_smul_right]
  congr 1
  rw [ContinuousLinearMap.add_apply,inner_add_right,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ←ContinuousLinearMap.adjoint_inner_left,ha]
  unfold U
  rw [physicalPoint_element,physicalPoint_element,physicalPoint_element]
  have hq (w:H):(S.input E).includeBand (Q w)=G.Q a ((S.input E).includeBand w):=
    Subtype.ext (G.preserve X.energy he (X.energy.core_fixed he w) a).1
  have hb (w:H):(S.input E).includeBand (B w)=G.bar a ((S.input E).includeBand w):=
    Subtype.ext (G.preserve X.energy he (X.energy.core_fixed he w) a).2
  rw [hq,hb]
  exact (actualPoint_oddVariation_matrix X i _ hi (G.Q a) (G.bar a) (G.adj a) (K.qIdentity a i)
    x ((S.input E).includeBand u) ((S.input E).includeBand v)).symm
include K hi in
theorem actualPointOddBand_bar (a:Fin 2) (x:Momentum):
    bandAct (X.fields.susy.cutBar X.energy he a) true (physicalPoint (X.fields.form i) E x)=
      descentPhase • physicalPoint (X.fields.form (K.barLabel a i)) E x:=by
  let G:=X.fields.susy
  let U:=physicalPoint (X.fields.form i) E x
  let Q:=G.cutBar X.energy he a
  let B:=G.cutQ X.energy he a
  have ha:ContinuousLinearMap.adjoint Q=B:=by
    unfold Q B
    rw [←G.cut_adjoint X.energy he a,ContinuousLinearMap.adjoint_adjoint]
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  change ⟪u,(descentPhase • (Q*U+U*Q)) v⟫_ℂ=_
  rw [ContinuousLinearMap.smul_apply,inner_smul_right,ContinuousLinearMap.smul_apply,inner_smul_right]
  congr 1
  rw [ContinuousLinearMap.add_apply,inner_add_right,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ←ContinuousLinearMap.adjoint_inner_left,ha]
  unfold U
  rw [physicalPoint_element,physicalPoint_element,physicalPoint_element]
  have hq (w:H):(S.input E).includeBand (Q w)=G.bar a ((S.input E).includeBand w):=
    Subtype.ext (G.preserve X.energy he (X.energy.core_fixed he w) a).2
  have hb (w:H):(S.input E).includeBand (B w)=G.Q a ((S.input E).includeBand w):=
    Subtype.ext (G.preserve X.energy he (X.energy.core_fixed he w) a).1
  rw [hq,hb]
  exact (actualPoint_oddVariation_matrix X i _ hi (G.bar a) (G.Q a) (G.adj_bar a) (K.barIdentity a i)
    x ((S.input E).includeBand u) ((S.input E).includeBand v)).symm
#print axioms XuGap.actualPointOddBand_Q
#print axioms XuGap.actualPointOddBand_bar
end XuGap
