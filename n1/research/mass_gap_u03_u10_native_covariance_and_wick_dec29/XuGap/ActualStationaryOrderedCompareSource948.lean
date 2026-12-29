import XuGap.ActualNativeOrderedTransport

/-! Original Curvature(3) comparison before order averaging: each
literal (sigma,tau,nu) path has its own full support. The original
orderTransport product difference is exactly the triple normalized
average of these marked terms, each with the true displacement-sorting
bound on the same actual link transport. -/
noncomputable section
namespace XuGap.ActualStationaryOrderedCompareSource948
open scoped BigOperators
open XuGap.ActualNativeAxisOrder XuGap.ActualNativeFinitePath XuGap.ActualNativeOrderAverage
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualMagneticSignedPaths XuGap.ActualMagneticPathTransport
open XuGap.ActualNativeOrderedTransport
variable {A:Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℂ A]

def orderedCompare (n:ℕ) (U:ActualNativeTorusWeight.Site n→Step→A)
    (x:ActualNativeTorusWeight.Site n) (r s:Index) (σ τ ν:AxisOrder):A:=
  gridPath n U x (orderWord r σ)*gridPath n U (torusShift n x r) (orderWord s τ)-
    gridPath n U x (orderWord (r+s) ν)

omit [NormedAlgebra ℂ A] in
theorem orderCompare_term_bound (n:ℕ) (U:ActualNativeTorusWeight.Site n→Step→A)
    (hU:∀ x a,‖U x a‖≤1) (δ:ℝ) (hδ:0≤δ)
    (hcancel:∀ x a,U x a*U (torusShift n x (stepVector a)) (opposite a)=1)
    (hloop:∀ x a b,‖gridPath n U x [a,b,opposite a,opposite b]-1‖≤δ)
    (x:ActualNativeTorusWeight.Site n) (r s:Index) (σ τ ν:AxisOrder):
    ‖orderedCompare n U x r s σ τ ν‖≤(2*δ)*(indexLength r+indexLength s)^2:=by
  unfold orderedCompare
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
  nlinarith [mul_le_mul_of_nonneg_right hs hδ]

omit [NormOneClass A] in
theorem orderCompare_average (n:ℕ) (U:ActualNativeTorusWeight.Site n→Step→A)
    (x:ActualNativeTorusWeight.Site n) (r s:Index):
    avgOrders (fun σ=>avgOrders (fun τ=>avgOrders (fun ν=>orderedCompare n U x r s σ τ ν)))=
      orderTransport n U x r*orderTransport n U (torusShift n x r) s-orderTransport n U x (r+s):=by
  unfold orderedCompare orderTransport
  simp_rw [avgOrders_sub,avgOrders_const,avgOrders_mul_left,avgOrders_mul_right]

end XuGap.ActualStationaryOrderedCompareSource948
end
#print axioms XuGap.ActualStationaryOrderedCompareSource948.orderCompare_term_bound
#print axioms XuGap.ActualStationaryOrderedCompareSource948.orderCompare_average

