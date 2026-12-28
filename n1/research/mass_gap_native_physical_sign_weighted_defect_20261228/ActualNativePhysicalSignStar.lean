import XuGap.ActualNativePhysicalSignDefect
import XuGap.ActualNativeQColorAdjoint
namespace XuGap.ActualNativePhysicalSignStar
noncomputable section
open scoped BigOperators InnerProductSpace ComplexConjugate
open XuGap.ActualNativePhysicalSignDefect XuGap.ActualNativePhysicalSignPath XuGap.ActualNativeQColor XuGap.ActualNativeQColorAdjoint
open XuGap.ActualNativeSpinColorLift XuGap.ActualNativeTorusWeight XuGap.ActualMagneticSignedPaths
open XuGap.ActualNativeBandSignHaar XuGap.ActualMagneticTransportedConvolution

theorem opStar_norm (A:COp):‖star A‖=‖A‖:=by
  rw [ContinuousLinearMap.star_eq_adjoint,LinearIsometryEquiv.norm_map]

theorem opStar_tsum {ι:Type*} (f:ι → COp) (hf:Summable f):
    star (∑' i,f i)=∑' i,star (f i):=by
  let adj:COp ≃ₗᵢ⋆[ℂ] COp:=ContinuousLinearMap.adjoint
  have hh:HasSum (fun i:ι=>adj (f i)) (adj (∑' i,f i)):=by
    have h:Filter.Tendsto (fun s:Finset ι=>adj (∑ i∈s,f i)) Filter.atTop (nhds (adj (∑' i,f i))):=
      adj.continuous.continuousAt.tendsto.comp hf.hasSum
    have he:(fun s:Finset ι=>adj (∑ i∈s,f i))=(fun s:Finset ι=>∑ i∈s,adj (f i)):=by
      funext s
      let A : COp →+ COp := adj.toLinearEquiv.toLinearMap.toAddMonoidHom
      change A (∑ i∈s,f i) = ∑ i∈s,A (f i)
      exact map_sum A f s
    rw [he] at h
    exact h
  exact hh.tsum_eq.symm

/-- True Hermitian periodized transported sign, with reversal of the
actual integer displacement and actual endpoint star transport. -/
theorem physicalSignKernel_star (n:ℕ) [NeZero n] (k:ℕ)
    (U:ActualNativeTorusWeight.Site n → Step → ColorMat)
    (hU:∀ x a,‖(colorLift (U x a):COp)‖≤1)
    (hstar:∀ x a,star (colorLift (U x a):COp)=colorLift (U (torusShift n x (stepVector a)) (opposite a)))
    (x y:ActualNativeTorusWeight.Site n):
    star (physicalSignKernel n k U x y)=physicalSignKernel n k U y x:=by
  let T:=physicalOrderTransport n U
  let K:=QColor k
  unfold physicalSignKernel transportedKernel
  have hs:Summable (fun r:HIndex=>if torusShift n x r=y then K r*T x r else 0):=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _=>norm_nonneg _)
      (transportedKernel_term_norm _ _ _ (physicalOrderTransport_norm n U hU) x y) (QColor_summable k))
  rw [opStar_tsum _ hs]
  let e:HIndex≃HIndex:={toFun:=fun r=>-r,invFun:=fun r=>-r,left_inv:=neg_neg,right_inv:=neg_neg}
  let f (r:HIndex):COp:=if torusShift n y r=x then K r*T y r else 0
  have he: (fun r:HIndex=>star (if torusShift n x r=y then K r*T x r else 0))=f ∘ e:=by
    funext r
    have hi:=shift_inverse_iff (torusShift n) (torusShift_zero n) (torusShift_add n) x y r
    by_cases h:torusShift n x r=y
    · have hr:torusShift n y (-r)=x:=hi.mp h
      change star (if torusShift n x r=y then K r*T x r else 0)=
        if torusShift n y (-r)=x then K (-r)*T y (-r) else 0
      rw [if_pos h,if_pos hr,star_mul]
      have hT:star (T x r)=T y (-r):=by
        unfold T
        rw [physicalOrderTransport_star n U hstar,h]
      rw [hT,show star (K r)=K (-r) from QColor_star k r]
      exact (physicalOrderTransport_commute n U k y (-r) (-r)).eq
    · have hr:¬torusShift n y (-r)=x:=fun hh=>h (hi.mpr hh)
      change star (if torusShift n x r=y then K r*T x r else 0)=
        if torusShift n y (-r)=x then K (-r)*T y (-r) else 0
      rw [if_neg h,if_neg hr]
      change ContinuousLinearMap.adjoint (0:COp)=0
      exact map_zero _
  change (∑' r:HIndex,star (if torusShift n x r=y then K r*T x r else 0))=∑' r:HIndex,f r
  rw [he]
  exact e.tsum_eq f

end
end XuGap.ActualNativePhysicalSignStar
#print axioms XuGap.ActualNativePhysicalSignStar.opStar_norm
#print axioms XuGap.ActualNativePhysicalSignStar.opStar_tsum
#print axioms XuGap.ActualNativePhysicalSignStar.physicalSignKernel_star
