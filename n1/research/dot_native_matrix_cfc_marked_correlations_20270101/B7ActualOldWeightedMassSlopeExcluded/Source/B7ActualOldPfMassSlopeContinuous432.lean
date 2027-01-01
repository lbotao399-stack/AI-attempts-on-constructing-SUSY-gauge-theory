import B7ActualOldMassVacSlope432

/-! Exact original affine Pf derivative depends continuously on the
finite ordered matrix pair, including singular base matrices. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 Equiv Equiv.Perm
open scoped Matrix BigOperators

def pfMassSlope (N:ℕ)(A B:OMat N):ℂ:=
  deriv (fun t:ℂ=>pfaffianOrdered N (A+t • B)) 0

theorem pfMassSlope_continuous {X:Type*}[TopologicalSpace X](N:ℕ)(h:∃r:ℕ,N=r*2)
    (A B:X→OMat N)(ha:Continuous A)(hb:Continuous B):
    Continuous (fun x=>pfMassSlope N (A x) (B x)):=by
  obtain ⟨r,rfl⟩:=h
  have hx:(fun x=>pfMassSlope (r*2) (A x) (B x))=
      fun x=>((2:ℂ)^r*(Nat.factorial r:ℂ))⁻¹*
        ∑π:Equiv.Perm (Fin (r*2)),∑ j:Fin r,pairDerivativeTerm r (A x) (B x) π j:=by
    funext x
    exact (actual_pf_derivative_pairs r (A x) (B x)).deriv
  rw [hx]
  apply continuous_const.mul
  apply continuous_finsetSum _;intro π _
  apply continuous_finsetSum _;intro j _
  unfold pairDerivativeTerm
  apply Continuous.mul
  · apply continuous_const.mul
    unfold pairAt
    exact (continuous_apply _).comp ((continuous_apply _).comp hb)
  · apply continuous_finsetProd _;intro k _
    unfold pairAt
    exact (continuous_apply _).comp ((continuous_apply _).comp ha)

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.pfMassSlope_continuous
