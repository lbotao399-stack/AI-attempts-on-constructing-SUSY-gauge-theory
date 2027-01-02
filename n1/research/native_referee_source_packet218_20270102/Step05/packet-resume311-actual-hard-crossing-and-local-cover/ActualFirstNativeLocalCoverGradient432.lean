import ActualFirstLocalCanonicalGradient432
import Step05ActualNativeLiftedBasisNoAlias432
import ActualProtectedRecordGeometryCore432

/-! Explicit true local axial potential on a finite COVER rectangle
of the physical native raw hard grid. Outside it arbitrary zero
extension is used only to apply exact gauge gradient covariance.
Strict physical noalias 2R<n makes the local potential unambiguous;
this is not a global torus gradient projection. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativePathEdit948
open scoped BigOperators
noncomputable section
local instance : BEq Step := instBEqOfDecidableEq
variable {n:ℕ}[NeZero n]

def ActualFirstNativeCoverAt432(P:ℕ)(root x:Site n)(d:LiftVector):Prop:=
    (∀i,|d i|≤(P:ℤ)) ∧ endSigned root (canonicalRoute d)=x

theorem actualFirstNativeCoverUnique432(P:ℕ)(hP:2*P<n)(root x:Site n)(d e:LiftVector)
    (hd:ActualFirstNativeCoverAt432 P root x d)(he:ActualFirstNativeCoverAt432 P root x e):d=e:=by
  have hh:endSigned root (canonicalRoute d)=endSigned root (canonicalRoute e):=
    hd.2.trans he.2.symm
  have hc(i:Fin 4):(d i:ZMod n)=(e i:ZMod n):=by
    have hz:=congrArg (fun y=>actualA0OriginalNativeSiteCoord432 y i) hh
    rw [actualA0OriginalNativeSignedEndCoord432,actualA0OriginalNativeSignedEndCoord432,
      canonicalRoute_net,canonicalRoute_net] at hz
    exact add_left_cancel hz
  apply rawTopNativeLiftSiteNoAlias432 P hP d e hd.1 he.1
  unfold rawTopNativePeriodizeLiftSite432
  congr 1
  funext i
  exact hc i

def actualFirstNativeCoverPotential432(P:ℕ)(A:Cochain n)(root:Site n)(x:Site n):ℝ:=by
  classical
  exact if h:∃d,ActualFirstNativeCoverAt432 P root x d then
    actualLocalAxialPotential432 A root (Classical.choose h) else 0

theorem actualFirstNativeCoverPotentialRead432(P:ℕ)(hP:2*P<n)(A:Cochain n)
    (root x:Site n)(d:LiftVector)(hd:ActualFirstNativeCoverAt432 P root x d):
    actualFirstNativeCoverPotential432 P A root x=actualLocalAxialPotential432 A root d:=by
  classical
  unfold actualFirstNativeCoverPotential432
  rw [dif_pos ⟨d,hd⟩]
  congr 1
  exact actualFirstNativeCoverUnique432 P hP root x _ d (Classical.choose_spec ⟨d,hd⟩) hd

theorem actualFirstNativeCanonicalLengthBound432(P:ℕ)(d:LiftVector)(h:∀i,|d i|≤(P:ℤ)):
    (canonicalRoute d).length≤4*P:=by
  rw [canonicalRoute_length]
  calc
    _≤∑i:Fin 4,P:=by
      apply Finset.sum_le_sum
      intro i _
      have hi:=h i
      rw [←Int.natCast_natAbs] at hi
      exact_mod_cast hi
    _=_:=by simp

theorem actualFirstNativeCoverGradientReadBound432(P:ℕ)(hP:2*P<n)(A:Cochain n)
    (root x:Site n)(i:Fin 4)(d:LiftVector)
    (hd:ActualFirstNativeCoverAt432 P root x d)
    (he:∀j,|d j+actualSignedStepLift432 (.inl i) j|≤(P:ℤ))
    (C:ℝ)(hC:0≤C)
    (hCap:ActualLocalPrefixSquareCap432 A root (12*P+1) C):
    |(A-gradient (actualFirstNativeCoverPotential432 P A root)) (x,i)|≤
      ((12*P+1:ℕ):ℝ)^2*C:=by
  let e:LiftVector:=fun j=>d j+actualSignedStepLift432 (.inl i) j
  have he':ActualFirstNativeCoverAt432 P root (advance x i) e:=by
    refine ⟨he,?_⟩
    have hLift:=actualCanonicalAppendStepSameLift432 d (.inl i)
    have hEnd:=Step17Source.Occupied.HardTwo.actualSameLiftEnd root _ _ hLift
    rw [endSigned_append,hd.2] at hEnd
    exact hEnd.symm
  have hl1:=actualFirstNativeCanonicalLengthBound432 P d hd.1
  have hl2:=actualFirstNativeCanonicalLengthBound432 P e he
  have hl:((canonicalRoute d++[Sum.inl i]).length+2*(canonicalRoute e).length)≤12*P+1:=by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have hc:ActualLocalPrefixSquareCap432 A root
      ((canonicalRoute d++[Sum.inl i]).length+2*(canonicalRoute e).length) C:=by
    intro p hp s t
    exact hCap p (hp.trans hl) s t
  have h:=actualLocalAxialGradientDefect432 A root d (.inl i) C hC hc
  rw [hd.2] at h
  change |A (x,i)-(actualLocalAxialPotential432 A root e-actualLocalAxialPotential432 A root d)|≤_ at h
  change |A (x,i)-(actualFirstNativeCoverPotential432 P A root (advance x i)-
    actualFirstNativeCoverPotential432 P A root x)|≤_
  rw [actualFirstNativeCoverPotentialRead432 P hP A root _ _ he',
    actualFirstNativeCoverPotentialRead432 P hP A root _ _ hd]
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.pow_le_pow_left hl 2) hC)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeCoverGradientReadBound432
