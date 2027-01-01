import ActualOldReverseRawTaggedPredictor432
import OriginalActualNativeQuaternionChord851

/-! Direct actual original raw TAGGED bond covariance under
signed stored direction reversal and endpoint gauge transport.
Use the true original objective minimum and unique normalized
mean, not an independently selected Q or global log. Exact
connector and J-box tag transport supplied from actual geometry.
Source-only. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
  ActualNativeCurvatureChord851 ActualNativeQuaternionChord851 ActualPredictorTrueMean851
open scoped BigOperators Matrix
noncomputable section

theorem actualOldRawChordConjugate432(g u:SU2):chord (g*u*g⁻¹)=chord u:=by
  unfold chord traceReal
  rw [fund_mul,fund_mul,Matrix.trace_mul_comm]
  have he:fundamental g⁻¹*(fundamental g*fundamental u)=fundamental u:=by
    rw [←Matrix.mul_assoc,←fund_mul,inv_mul_cancel,fund_one,Matrix.one_mul]
  rw [he]

/-- True positive stored endpoint transform. Reversed
axis swaps the two endpoint root gauges and inverts the
actual connector; its relative chord objective is unchanged. -/
def actualOldRawConnectorMove432(a b:SU2)(reverse:Bool):SU2≃SU2 where
  toFun q:=if reverse then b*q⁻¹*a⁻¹ else a*q*b⁻¹
  invFun q:=if reverse then a⁻¹*q⁻¹*b else a⁻¹*q*b
  left_inv q:=by cases reverse <;> simp <;> group
  right_inv q:=by cases reverse <;> simp <;> group

theorem actualOldRawConnectorRelativeChordMove432(a b:SU2)(reverse:Bool)(q x:SU2):
    chord ((actualOldRawConnectorMove432 a b reverse q)*
      (actualOldRawConnectorMove432 a b reverse x)⁻¹)=chord (q*x⁻¹):=by
  cases reverse
  · change chord ((a*q*b⁻¹)*(a*x*b⁻¹)⁻¹)=_
    have he:(a*q*b⁻¹)*(a*x*b⁻¹)⁻¹=a*(q*x⁻¹)*a⁻¹:=by group
    rw [he,actualOldRawChordConjugate432]
  · change chord ((b*q⁻¹*a⁻¹)*(b*x⁻¹*a⁻¹)⁻¹)=_
    have he:(b*q⁻¹*a⁻¹)*(b*x⁻¹*a⁻¹)⁻¹=b*(q⁻¹*x)*b⁻¹:=by group
    rw [he,actualOldRawChordConjugate432]
    have he':q⁻¹*x=q⁻¹*(q*x⁻¹)⁻¹*q:=by group
    rw [he',←inv_inv q,actualOldRawChordConjugate432,chordInv]

variable {I J:Type}[Fintype I][Fintype J]
variable (E:I≃J)(X:I→SU2)(Y:J→SU2)(w:I→ℝ)(v:J→ℝ)
variable (a b:SU2)(reverse:Bool)
variable (hX:∀i,Y(E i)=actualOldRawConnectorMove432 a b reverse (X i))
variable (hw:∀i,v(E i)=w i)

theorem actualOldRawConnectorObjectiveMove432(q:SU2):
    actualObjective Y v (actualOldRawConnectorMove432 a b reverse q)=actualObjective X w q:=by
  unfold actualObjective
  rw [←E.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [hX,hw,actualOldRawConnectorRelativeChordMove432]

/-- Successful original normalized means transform exactly
by the same stored bond map, using the native uniqueness
of the genuine original quaternion minimum. -/
theorem actualOldRawNormalizedConnectorMove432
    (hs:∑i,w i=1)(ht:∑j,v j=1)(hn:actualAvg X w≠0)(hm:actualAvg Y v≠0):
    normalizedGroup (actualAvg Y v) hm=
      actualOldRawConnectorMove432 a b reverse (normalizedGroup (actualAvg X w) hn):=by
  let q:=normalizedGroup (actualAvg X w) hn
  let r:=normalizedGroup (actualAvg Y v) hm
  let F:=actualOldRawConnectorMove432 a b reverse
  have h0:actualObjective Y v (F q)≤actualObjective Y v r:=by
    rw [actualOldRawConnectorObjectiveMove432 E X Y w v a b reverse hX hw q,
      ←show F (F.symm r)=r by simp]
    rw [actualOldRawConnectorObjectiveMove432 E X Y w v a b reverse hX hw]
    exact (actualUniqueMean X w hs hn (F.symm r)).1
  have h1:=actualUniqueMean Y v ht hm (F q)
  exact (h1.2 (le_antisymm h0 h1.1)).symm

end
end XuGap.ActualOldReverseRawTaggedPredictor432
