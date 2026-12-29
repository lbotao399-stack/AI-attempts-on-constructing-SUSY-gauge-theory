import XuGap.NativeStationaryHessianInverseDecay947
import XuGap.ActualNativeHaarWeights
namespace XuGap.NativeStationaryInverseRow947
noncomputable section
open scoped BigOperators
open XuGap.NativeStationaryHessianInverseDecay947
open XuGap.ActualNativeHaarWeights XuGap.ActualMagneticStripMoments
variable {I:Type*} [Fintype I] [DecidableEq I]

def inverseEnvelope (c:ℝ) (r:Index):ℝ:=Real.exp (-(c*indexLength r))

theorem inverseEnvelope_summable (c:ℝ) (hc:0<c):Summable (inverseEnvelope c):=by
  have h:=strip_majorant_summable c hc 0
  have h':Summable (fun z:Displacement=>Real.exp (-c*length z)):=by simpa using h
  change Summable (fun r:Index => Real.exp (-(c*indexLength r)))
  simpa [Function.comp_def,indexLength_equiv,neg_mul] using displacementEquiv.summable_iff.mpr h'

omit [DecidableEq I] in
/-- A genuine finite slice basis embedded in shortest lifted
displacement × fixed local coordinate type. No volume factor.
Every endpoint lift may be chosen separately for this positive
row estimate, without changing the original coefficient labels. -/
theorem inverse_row_decay (d:I→I→ℝ) (c r γ:ℝ) (hc:r<c) (hγ:0<γ)
    (B:Matrix I I ℂ) (hB:∀ i j,‖B i j‖≤(2/γ)*Real.exp (-c*d i j))
    (m:ℕ) (o:I) (f:I→Fin m×Index) (hf:Function.Injective f)
    (hmetric:∀ i,indexLength (f i).2≤4*d o i):
    (∑ i,Real.exp (r*d o i)*‖B o i‖)≤
      (2/γ)*(m:ℝ)*(∑' z:Index,inverseEnvelope ((c-r)/4) z):=by
  let g:Fin m×Index→ℝ:=fun p=>inverseEnvelope ((c-r)/4) p.2
  have hpos:∀ p,0≤g p:=fun _=>Real.exp_nonneg _
  have hEnv:=inverseEnvelope_summable ((c-r)/4) (by linarith)
  have hsum:Summable g:=(summable_prod_of_nonneg hpos).mpr
    ⟨fun _=>hEnv,hasSum_fintype _ |>.summable⟩
  have hsumEq:(∑' p:Fin m×Index,g p)=(m:ℝ)*(∑' z:Index,inverseEnvelope ((c-r)/4) z):=by
    rw [hsum.tsum_prod,tsum_fintype]
    simp [g,nsmul_eq_mul]
  have hpt(i:I):Real.exp (r*d o i)*‖B o i‖≤(2/γ)*g (f i):=by
    have he:=mul_le_mul_of_nonneg_left (hB o i) (Real.exp_nonneg (r*d o i))
    have hz:Real.exp (r*d o i)*((2/γ)*Real.exp (-c*d o i))=
      (2/γ)*Real.exp (-(c-r)*d o i):=by
      rw [←mul_assoc,mul_comm (Real.exp (r*d o i)) (2/γ),mul_assoc,←Real.exp_add]
      congr 2
      ring
    rw [hz] at he
    apply he.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold g inverseEnvelope
    apply Real.exp_le_exp.mpr
    have h:=mul_le_mul_of_nonneg_left (hmetric i) (sub_nonneg.mpr hc.le)
    nlinarith only [h]
  calc
    _≤∑ i,(2/γ)*g (f i):=Finset.sum_le_sum fun i _=>hpt i
    _=(2/γ)*(∑ p∈Finset.univ.image f,g p):=by
      rw [←Finset.mul_sum,Finset.sum_image (fun i hi j hj h=>hf h)]
    _≤(2/γ)*(∑' p:Fin m×Index,g p):=
      mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun p _=>hpos p)) (by positivity)
    _=_:=by rw [hsumEq];ring

omit [DecidableEq I] in
theorem inverse_col_decay (d:I→I→ℝ) (c r γ:ℝ) (hc:r<c) (hγ:0<γ)
    (B:Matrix I I ℂ) (hB:∀ i j,‖B i j‖≤(2/γ)*Real.exp (-c*d i j))
    (hSym:∀ i j,d i j=d j i)
    (m:ℕ) (o:I) (f:I→Fin m×Index) (hf:Function.Injective f)
    (hmetric:∀ i,indexLength (f i).2≤4*d o i):
    (∑ i,Real.exp (r*d i o)*‖B i o‖)≤
      (2/γ)*(m:ℝ)*(∑' z:Index,inverseEnvelope ((c-r)/4) z):=by
  have hBt(i j:I):‖B.transpose i j‖≤(2/γ)*Real.exp (-c*d i j):=by
    rw [Matrix.transpose_apply,hSym i j]
    exact hB j i
  simpa [Matrix.transpose_apply,hSym] using inverse_row_decay d c r γ hc hγ
    B.transpose hBt m o f hf hmetric

end
end XuGap.NativeStationaryInverseRow947
#print axioms XuGap.NativeStationaryInverseRow947.inverseEnvelope_summable
#print axioms XuGap.NativeStationaryInverseRow947.inverse_row_decay
#print axioms XuGap.NativeStationaryInverseRow947.inverse_col_decay
