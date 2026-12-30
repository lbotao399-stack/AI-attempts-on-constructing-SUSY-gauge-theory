import XuGap.ActualMagneticStripMoments
import Mathlib.Analysis.Fourier.AddCircleMulti
namespace XuGap.ActualNativeHaarWeights
noncomputable section
open scoped BigOperators
open XuGap.ActualMagneticStripMoments UnitAddTorus
abbrev Index:=Fin 4→ℤ

def displacementEquiv : Index≃Displacement where
  toFun n:=(n 0,n 1,n 2,n 3)
  invFun z:=![z.1,z.2.1,z.2.2.1,z.2.2.2]
  left_inv n:=by funext i;fin_cases i <;> rfl
  right_inv z:=by rcases z with ⟨a,b,c,d⟩;rfl

def indexLength (n:Index):ℝ:=∑ i:Fin 4,|(n i:ℝ)|

theorem indexLength_equiv (n:Index):
    length (displacementEquiv n)=indexLength n:=by
  unfold length indexLength displacementEquiv
  rw [Fin.sum_univ_four]
  simp only [Int.cast_natAbs,Int.cast_abs]
  rfl

theorem actual_weighted_Haar_summable (f:C(UnitAddTorus (Fin 4),ℂ))
    (a c A:ℝ) (hc:a<c)
    (h:∀ n:Index,‖mFourierCoeff f n‖≤A*Real.exp (-c*indexLength n)) (m:ℕ):
    Summable (fun n:Index=>(1+indexLength n)^m*Real.exp (a*indexLength n)*‖mFourierCoeff f n‖):=by
  let K:Displacement→ℂ:=fun z=>mFourierCoeff f (displacementEquiv.symm z)
  have hK(z:Displacement):‖K z‖≤A*Real.exp (-c*length z):=by
    unfold K
    have hh:=h (displacementEquiv.symm z)
    rw [←indexLength_equiv,displacementEquiv.apply_symm_apply] at hh
    exact hh
  have hs:=strip_weighted_kernel_summable K a c A hc hK m
  have hh:=displacementEquiv.summable_iff.mpr hs
  simpa [Function.comp_def,K,indexLength_equiv,displacementEquiv.symm_apply_apply] using hh

theorem actual_weighted_Haar_bound (f:C(UnitAddTorus (Fin 4),ℂ))
    (a c A:ℝ) (hc:a<c)
    (h:∀ n:Index,‖mFourierCoeff f n‖≤A*Real.exp (-c*indexLength n)) (m:ℕ):
    (∑' n:Index,(1+indexLength n)^m*Real.exp (a*indexLength n)*‖mFourierCoeff f n‖)≤
      A*(∑' z:Displacement,(1+length z)^m*Real.exp (-(c-a)*length z)):=by
  let K:Displacement→ℂ:=fun z=>mFourierCoeff f (displacementEquiv.symm z)
  have hK(z:Displacement):‖K z‖≤A*Real.exp (-c*length z):=by
    unfold K
    have hh:=h (displacementEquiv.symm z)
    rw [←indexLength_equiv,displacementEquiv.apply_symm_apply] at hh
    exact hh
  have hs:=strip_weighted_kernel_bound K a c A hc hK m
  have he: (fun n:Index=>(1+indexLength n)^m*Real.exp (a*indexLength n)*‖mFourierCoeff f n‖)=
      (fun z:Displacement=>(1+length z)^m*Real.exp (a*length z)*‖K z‖) ∘ displacementEquiv:=by
    funext n
    simp [Function.comp_def,K,indexLength_equiv]
  rw [he]
  change (∑' n:Index,(1+length (displacementEquiv n))^m*Real.exp (a*length (displacementEquiv n))*‖K (displacementEquiv n)‖)≤_
  exact (displacementEquiv.tsum_eq (fun z:Displacement=>(1+length z)^m*Real.exp (a*length z)*‖K z‖)).trans_le hs

#print axioms XuGap.ActualNativeHaarWeights.displacementEquiv
#print axioms XuGap.ActualNativeHaarWeights.indexLength_equiv
#print axioms XuGap.ActualNativeHaarWeights.actual_weighted_Haar_summable
#print axioms XuGap.ActualNativeHaarWeights.actual_weighted_Haar_bound
end
end XuGap.ActualNativeHaarWeights
