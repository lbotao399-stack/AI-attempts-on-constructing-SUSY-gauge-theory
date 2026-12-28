import XuGap.ActualNativeFinitePath
import XuGap.ActualNativeOrderAverage
namespace XuGap.ActualNativeOrderedTransport
noncomputable section
open scoped BigOperators
open XuGap.ActualNativeAxisOrder XuGap.ActualNativeFinitePath XuGap.ActualNativeOrderAverage
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualMagneticSignedPaths XuGap.ActualMagneticPathTransport

variable {A:Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℂ A]

def orderTransport (n:ℕ) (U:ActualNativeTorusWeight.Site n→Step→A)
    (x:ActualNativeTorusWeight.Site n) (r:Index):A:=
  avgOrders (fun σ=>gridPath n U x (orderWord r σ))

omit [NormOneClass A] in
theorem orderTransport_zero (n:ℕ) (U:ActualNativeTorusWeight.Site n→Step→A) (x:ActualNativeTorusWeight.Site n):
    orderTransport n U x 0=1:=by
  unfold orderTransport
  simp only [orderWord_zero,gridPath,avgOrders_const]

theorem orderTransport_norm (n:ℕ) (U:ActualNativeTorusWeight.Site n→Step→A)
    (hU:∀ x a,‖U x a‖≤1) (x:ActualNativeTorusWeight.Site n) (r:Index):
    ‖orderTransport n U x r‖≤1:=
  avgOrders_norm _ 1 (by norm_num) (fun σ=>gridPath_norm n U hU x (orderWord r σ))

theorem orderTransport_concat (n:ℕ) (U:ActualNativeTorusWeight.Site n→Step→A)
    (hU:∀ x a,‖U x a‖≤1) (δ:ℝ) (hδ:0≤δ)
    (hcancel:∀ x a,U x a*U (torusShift n x (stepVector a)) (opposite a)=1)
    (hloop:∀ x a b,‖gridPath n U x [a,b,opposite a,opposite b]-1‖≤δ)
    (x:ActualNativeTorusWeight.Site n) (r s:Index):
    ‖orderTransport n U x r*orderTransport n U (torusShift n x r) s-orderTransport n U x (r+s)‖≤
      (2*δ)*(indexLength r+indexLength s)^2:=by
  let p (σ:AxisOrder):=gridPath n U x (orderWord r σ)
  let q (τ:AxisOrder):=gridPath n U (torusShift n x r) (orderWord s τ)
  let v (ν:AxisOrder):=gridPath n U x (orderWord (r+s) ν)
  let C:=2*δ*(indexLength r+indexLength s)^2
  have hC:0≤C:=by unfold C;positivity
  have hpq (σ τ ν:AxisOrder):‖p σ*q τ-v ν‖≤C:=by
    unfold p q v
    have he:gridPath n U x (orderWord r σ++orderWord s τ)=
      gridPath n U x (orderWord r σ)*gridPath n U (torusShift n x r) (orderWord s τ):=by
      rw [gridPath_append,orderWord_displacement]
    rw [←he]
    have hd:displacement stepVector (orderWord r σ++orderWord s τ)=
        displacement stepVector (orderWord (r+s) ν):=by
      rw [displacement_append,orderWord_displacement,orderWord_displacement,orderWord_displacement]
    have h:=gridPath_same_displacement n U hU δ hδ hcancel hloop x
       (orderWord r σ++orderWord s τ) (orderWord (r+s) ν) hd
    rw [List.length_append,Nat.cast_add,orderWord_length,orderWord_length,orderWord_length] at h
    refine h.trans ?_
    have h0:0 ≤ indexLength (r+s):=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
    have hs:(indexLength (r+s))^2≤(indexLength r+indexLength s)^2:=
      pow_le_pow_left₀ h0 (indexLength_add_le r s) 2
    unfold C
    nlinarith [mul_le_mul_of_nonneg_right hs hδ]
  have h1 (σ τ:AxisOrder):‖p σ*q τ-avgOrders v‖≤C:=by
    rw [show p σ*q τ-avgOrders v=avgOrders (fun ν=>p σ*q τ-v ν) by
      rw [avgOrders_sub,avgOrders_const]]
    exact avgOrders_norm _ C hC (hpq σ τ)
  have h2 (σ:AxisOrder):‖p σ*avgOrders q-avgOrders v‖≤C:=by
    rw [show p σ*avgOrders q-avgOrders v=avgOrders (fun τ=>p σ*q τ-avgOrders v) by
      rw [avgOrders_sub,avgOrders_mul_left,avgOrders_const]]
    exact avgOrders_norm _ C hC (h1 σ)
  change ‖avgOrders p*avgOrders q-avgOrders v‖≤C
  rw [show avgOrders p*avgOrders q-avgOrders v=avgOrders (fun σ=>p σ*avgOrders q-avgOrders v) by
    rw [avgOrders_sub,avgOrders_mul_right,avgOrders_const]]
  exact avgOrders_norm _ C hC h2

variable [StarRing A] [StarModule ℂ A]
omit [NormOneClass A] in
theorem orderTransport_star (n:ℕ) (U:ActualNativeTorusWeight.Site n→Step→A)
    (hstar:∀ x a,star (U x a)=U (torusShift n x (stepVector a)) (opposite a))
    (x:ActualNativeTorusWeight.Site n) (r:Index):
    star (orderTransport n U x r)=orderTransport n U (torusShift n x r) (-r):=by
  unfold orderTransport
  rw [avgOrders_star]
  simp_rw [gridPath_star_reverse n U hstar,orderWord_displacement,orderWord_reverse]
  change avgOrders (fun σ=>gridPath n U (torusShift n x r) (orderWord (-r) (reverseOrderEquiv σ)))=
    avgOrders (fun σ=>gridPath n U (torusShift n x r) (orderWord (-r) σ))
  exact avgOrders_reindex (fun σ=>gridPath n U (torusShift n x r) (orderWord (-r) σ)) reverseOrderEquiv

end
end XuGap.ActualNativeOrderedTransport
#print axioms XuGap.ActualNativeOrderedTransport.orderTransport_zero
#print axioms XuGap.ActualNativeOrderedTransport.orderTransport_norm
#print axioms XuGap.ActualNativeOrderedTransport.orderTransport_concat
#print axioms XuGap.ActualNativeOrderedTransport.orderTransport_star
