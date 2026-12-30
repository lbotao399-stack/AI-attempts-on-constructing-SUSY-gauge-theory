import OriginalActualNativeGroupedPathPrice851
import OriginalActualNativeQuaternionChord851
import Mathlib.Tactic

/-! Primary actual Repair(2): all-array auxiliary link clipping is
compared to literal centered replica, using exact native compact
relative chord and signed stored-link route. No raw physical action
or Haar law is replaced. -/
namespace XuGap.ActualRepairPathCompatibility851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualNativeCurvatureChord851
 ActualNativeQuaternionChord851 ActualNativeSignedRootedPredictor851 ActualNativeSignedPathStokes948
open scoped Matrix BigOperators
noncomputable section

theorem chordConj (u a:SU2):chord (a*u*a⁻¹)=chord u:=by
  unfold chord traceReal
  rw [fund_mul,fund_mul,fund_inv,Matrix.trace_mul_comm,←Matrix.mul_assoc,fund_unitaryL,Matrix.one_mul]

theorem chordInv (u:SU2):chord u⁻¹=chord u:=by
  unfold chord traceReal
  rw [fund_inv,Matrix.star_eq_conjTranspose,Matrix.trace_conjTranspose]
  simp

theorem relativeChordMul (u v a b:SU2):chord ((u*v)*(a*b)⁻¹)≤chord (u*a⁻¹)+chord (v*b⁻¹):=by
  have he:(u*v)*(a*b)⁻¹=(u*a⁻¹)*(a*(v*b⁻¹)*a⁻¹):=by group
  rw [he]
  exact (nativeChordMul _ _).trans_eq (by rw [chordConj])

theorem relativeChordInv (u v:SU2):chord (u⁻¹*(v⁻¹)⁻¹)=chord (u*v⁻¹):=by
  have he:u⁻¹*(v⁻¹)⁻¹=u⁻¹*((u*v⁻¹)⁻¹)*u:=by group
  rw [he]
  calc
    _=chord ((u*v⁻¹)⁻¹):=by simpa only [inv_inv] using chordConj ((u*v⁻¹)⁻¹) u⁻¹
    _=_:=chordInv _

variable {n:ℕ}[NeZero n]

theorem actualStepRelativeChord (U V:Config n)(x:Site n)(s:Step)(d:ℝ)
    (h:∀l,chord (U l*(V l)⁻¹)≤d):chord (stepUnit U x s*(stepUnit V x s)⁻¹)≤d:=by
  cases s with
  | inl j=>exact h (x,j)
  | inr j=>simp only [stepUnit,relativeChordInv]; exact h (retreat x j,j)

theorem actualRouteRelativeChord (U V:Config n)(x:Site n)(p:List Step)(d:ℝ)
    (h:∀l,chord (U l*(V l)⁻¹)≤d):chord (signedTransport U x p*(signedTransport V x p)⁻¹)≤(p.length:ℝ)*d:=by
  induction p generalizing x with
  | nil=>
    simp only [signedTransport,inv_one,mul_one,List.length_nil,Nat.cast_zero,zero_mul]
    unfold chord traceReal
    rw [show fundamental (1:SU2)=(1:Mat2) from rfl]
    norm_num [Matrix.trace,Fin.sum_univ_two]
  | cons s p ih=>
    simp only [signedTransport,List.length_cons,Nat.cast_add,Nat.cast_one]
    refine (relativeChordMul _ _ _ _).trans ?_
    have hs:=actualStepRelativeChord U V x s d h
    have hp:=ih (stepEnd x s)
    linarith

def physicalPlaquetteRoute (j i:Fin 4):List Step:=[.inl j,.inl i,.inr j,.inr i]

theorem actualPlaquetteTransport (U:Config n)(x:Site n)(j i:Fin 4):
    signedTransport U x (physicalPlaquetteRoute j i)=ActualU1GaugeAdmissionU01.plaquetteGroup U x j i:=by
  unfold physicalPlaquetteRoute
  simp only [signedTransport,stepUnit,stepEnd,mul_one]
  rw [ActualNativeAdditiveAxialCurl851.advance_comm x j i,retreat_advance,retreat_advance]
  unfold ActualU1GaugeAdmissionU01.plaquetteGroup
  group

theorem actualRepairedPlaquetteCap (Vf R:Config n)(x:Site n)(j i:Fin 4)(d0 η:ℝ)
    (hclip:∀l,chord (Vf l*(R l)⁻¹)≤2*d0)
    (hrep:chord (ActualU1GaugeAdmissionU01.plaquetteGroup R x j i)≤η):
    chord (ActualU1GaugeAdmissionU01.plaquetteGroup Vf x j i)≤η+8*d0:=by
  have hr:=actualRouteRelativeChord Vf R x (physicalPlaquetteRoute j i) (2*d0) hclip
  rw [actualPlaquetteTransport,actualPlaquetteTransport] at hr
  norm_num [physicalPlaquetteRoute] at hr
  let a:=ActualU1GaugeAdmissionU01.plaquetteGroup Vf x j i
  let b:=ActualU1GaugeAdmissionU01.plaquetteGroup R x j i
  have hc:=nativeChordMul (a*b⁻¹) b
  rw [mul_assoc,inv_mul_cancel,mul_one] at hc
  change chord a≤_ 
  linarith

theorem actualRepairedStraightCap (Vf R:Config n)(x:Site n)(j:Fin 4)(L:ℕ)(d0:ℝ)(coarse:SU2)
    (hclip:∀l,chord (Vf l*(R l)⁻¹)≤2*d0)
    (hrep:signedTransport R x (List.replicate L (.inl j))=coarse):
    chord (signedTransport Vf x (List.replicate L (.inl j))*coarse⁻¹)≤2*(L:ℝ)*d0:=by
  have h:=actualRouteRelativeChord Vf R x (List.replicate L (.inl j)) (2*d0) hclip
  rw [hrep,List.length_replicate] at h
  linarith

end
end XuGap.ActualRepairPathCompatibility851
#print axioms XuGap.ActualRepairPathCompatibility851.actualRouteRelativeChord
#print axioms XuGap.ActualRepairPathCompatibility851.actualPlaquetteTransport
#print axioms XuGap.ActualRepairPathCompatibility851.actualRepairedPlaquetteCap
#print axioms XuGap.ActualRepairPathCompatibility851.actualRepairedStraightCap
