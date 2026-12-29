import XuGap.OriginalNativeBondNoise944

namespace XuGap
noncomputable section
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (SU2 fundamental traceReal)
open scoped BigOperators
set_option maxHeartbeats 1500000

def originalNativeChordSquare944 (v q:SU2):ℝ:=
  ∑ i:Fin 2,∑ j:Fin 2,(((v.val.val i j).re-(q.val.val i j).re)^2+
    ((v.val.val i j).im-(q.val.val i j).im)^2)

theorem originalNativeChordSquarePrice944 (v q:SU2):
    originalNativeChordSquare944 v q=4*originalNativeBondPrice944 (v*q⁻¹):=by
  have hv0:=congrArg (fun A:Matrix (Fin 2) (Fin 2) ℂ=>(A 0 0).re) v.val.property.1
  have hv1:=congrArg (fun A:Matrix (Fin 2) (Fin 2) ℂ=>(A 1 1).re) v.val.property.1
  have hq0:=congrArg (fun A:Matrix (Fin 2) (Fin 2) ℂ=>(A 0 0).re) q.val.property.1
  have hq1:=congrArg (fun A:Matrix (Fin 2) (Fin 2) ℂ=>(A 1 1).re) q.val.property.1
  change (((v.val.val)ᴴ*v.val.val) 0 0).re=((1:Matrix (Fin 2) (Fin 2) ℂ) 0 0).re at hv0
  change (((v.val.val)ᴴ*v.val.val) 1 1).re=((1:Matrix (Fin 2) (Fin 2) ℂ) 1 1).re at hv1
  change (((q.val.val)ᴴ*q.val.val) 0 0).re=((1:Matrix (Fin 2) (Fin 2) ℂ) 0 0).re at hq0
  change (((q.val.val)ᴴ*q.val.val) 1 1).re=((1:Matrix (Fin 2) (Fin 2) ℂ) 1 1).re at hq1
  simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im] at hv0 hv1 hq0 hq1
  unfold originalNativeChordSquare944 originalNativeBondPrice944 traceReal fundamental XuGap.ActualSU2HaarU01.mat
  change (∑ i:Fin 2,∑ j:Fin 2,(((v.val.val i j).re-(q.val.val i j).re)^2+
    ((v.val.val i j).im-(q.val.val i j).im)^2))=4*(1-(Matrix.trace (v.val.val*q.val.valᴴ)).re/2)
  simp [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  nlinarith only [hv0,hv1,hq0,hq1]

theorem originalNativeChordTriangle944 (v q r:SU2):
    originalNativeBondPrice944 (v*q⁻¹)≤
      2*originalNativeBondPrice944 (v*r⁻¹)+2*originalNativeBondPrice944 (r*q⁻¹):=by
  have ha:originalNativeChordSquare944 v q≤
    2*originalNativeChordSquare944 v r+2*originalNativeChordSquare944 r q:=by
    unfold originalNativeChordSquare944
    simp only [Fin.sum_univ_two]
    nlinarith [sq_nonneg ((v.val.val 0 0).re-2*(r.val.val 0 0).re+(q.val.val 0 0).re),
      sq_nonneg ((v.val.val 0 0).im-2*(r.val.val 0 0).im+(q.val.val 0 0).im),
      sq_nonneg ((v.val.val 0 1).re-2*(r.val.val 0 1).re+(q.val.val 0 1).re),
      sq_nonneg ((v.val.val 0 1).im-2*(r.val.val 0 1).im+(q.val.val 0 1).im),
      sq_nonneg ((v.val.val 1 0).re-2*(r.val.val 1 0).re+(q.val.val 1 0).re),
      sq_nonneg ((v.val.val 1 0).im-2*(r.val.val 1 0).im+(q.val.val 1 0).im),
      sq_nonneg ((v.val.val 1 1).re-2*(r.val.val 1 1).re+(q.val.val 1 1).re),
      sq_nonneg ((v.val.val 1 1).im-2*(r.val.val 1 1).im+(q.val.val 1 1).im)]
  rw [originalNativeChordSquarePrice944,originalNativeChordSquarePrice944,originalNativeChordSquarePrice944] at ha
  linarith

#print axioms originalNativeChordSquarePrice944
#print axioms originalNativeChordTriangle944
end
end XuGap
