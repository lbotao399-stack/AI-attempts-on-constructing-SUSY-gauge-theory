import XuGap.ActualU2NativeOccupiedWedge
import XuGap.ActualU2NativeTopOrientation
import XuGap.ActualU2PairWardTransfer
namespace XuGap.ActualU2NativeOccupiedWard
noncomputable section
open scoped Matrix BigOperators
open ActualFiniteSU2OverlapU01 ActualU2SpinReality ActualU2JDet ActualU2ChargeOrientation
open ActualU2LinearParticleHole ActualU2FieldExteriorRepresentation ActualU2PairParticleHole ActualU2PhysicalTopFunctional ActualU2NativeParticleHole ActualU2OccupiedWardOperators
open ActualU2NativeOccupiedTransport ActualU2NativeQuaternionicBasis ActualU2QuaternionicBasis ActualU2NativeOccupiedWedge
open ActualU2SectorProjection ActualU2OccupiedWardMatrix ActualU2GWAlgebra
open ActualU2ExteriorCAR ActualU2OccupiedWedgeAnnihilation ActualU2PairedTopRecursion ActualU2NativeTopOrientation
open ActualU2PairWardTransfer ActualU2TopReferenceVacuum ActualU2GaussianExpWard
variable {n:ℕ} [NeZero n]
theorem pair_native_complement (P:Op n) (v:PVec (pairCount n)):
    pairNative P v+pairNative (1-P) v=v := by
  rw [pairNative_sub,pairNative_one,LinearMap.sub_apply,LinearMap.id_apply]
  abel
theorem native_pair_y_field (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0)
    (L:List (Euc n×Euc n)) (hL:GoodPairs nativeAntiunitary (occupiedRange U) L):
    ∀ v,yDual (nativePlus n) (dualOf v) (pairWedge (pairedColumns L))=
      fieldLinear (nativePlus n) (pairNative (charge*overlap U) v) (pairWedge (pairedColumns L)) := by
  let P:=occupied U
  let Q:Op n:=1-P
  let A:Op n:=charge*overlap U
  have hm1:P.map star*A=P.map star*((-J)*chirPlus) := by
    calc
      _ = -J*P*chirPlus := (actual_A_projection_identities β U h).1
      _ = P.map star*((-J)*chirPlus) := by
        simp only [neg_mul,mul_neg,←mul_assoc]
        rw [occupied_bar_intertwine β U h]
  have hm2:Q*((-J)*A)=Q*chirMinus := by
    rw [←mul_assoc,mul_neg,←neg_mul]
    exact (actual_A_projection_identities β U h).2
  have h1:∀ v,pairNative (P.map star) (pairNative A v)=
      pairNative (P.map star) (-(pairJ (plusProjection (nativePlus n) v))) := by
    intro v
    have hh:=congrArg (fun M:Op n=>pairNative M v) hm1
    simpa only [pairNative_mul,LinearMap.comp_apply,pairNative_neg,LinearMap.neg_apply,pairNative_J,pairNative_plus] using hh
  have h2:∀v,pairNative Q (-(pairJ (pairNative A v)))=pairNative Q (minusProjection (nativePlus n) v) := by
    intro v
    have hh:=congrArg (fun M:Op n=>pairNative M v) hm2
    simpa only [pairNative_mul,LinearMap.comp_apply,pairNative_neg,LinearMap.neg_apply,pairNative_J,pairNative_minus] using hh
  have hc: (Q.map star)=1-P.map star := by
    unfold Q
    ext i j
    simp [Matrix.map_apply,Matrix.sub_apply,Matrix.one_apply]
  apply occupied_y_field (nativePlus n) (pairNative P) (pairNative (P.map star)) (pairNative Q) (pairNative (Q.map star))
  · exact pair_native_creation U L hL
  · exact pair_native_annihilation β U h L hL
  · exact pair_native_complement P
  · intro v
    rw [hc]
    exact pair_native_complement _ v
  · exact h1
  · exact h2
#print axioms pair_native_complement
#print axioms native_pair_y_field
end
end XuGap.ActualU2NativeOccupiedWard
