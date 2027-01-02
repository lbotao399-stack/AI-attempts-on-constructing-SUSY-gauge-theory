import ActualFirstNativeHardQ1Ultra432
import Step05ActualNativeFirstLiftedAffineMean432

/-! Literal original affine local field on a genuine native cover box.
No global periodic affine potential: outside the injective box the field
is zero; all stated reads are actual stored physical links inside. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativePathEdit948 XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators
noncomputable section
local instance : BEq Step := instBEqOfDecidableEq
variable {n:ℕ}[NeZero n]

def actualFirstNativeLocalAffine432(P:ℕ)(root:Site n)(b:Fin 4→Fin 4→ℝ)(c:ℝ):Cochain n:=by
  classical
  exact fun e=>if h:∃d,ActualFirstNativeCoverAt432 P root e.1 d then
    firstLiftedAffine432 b c (Classical.choose h) e.2 else 0

theorem actualFirstNativeLocalAffineRead432(P:ℕ)(hP:2*P<n)(root:Site n)
    (b:Fin 4→Fin 4→ℝ)(c:ℝ)(d:LiftVector)(hd:∀j,|d j|≤(P:ℤ))(i:Fin 4):
    actualFirstNativeLocalAffine432 P root b c (endSigned root (canonicalRoute d),i)=firstLiftedAffine432 b c d i:=by
  classical
  let x:=endSigned root (canonicalRoute d)
  have hh:ActualFirstNativeCoverAt432 P root x d:=⟨hd,rfl⟩
  change actualFirstNativeLocalAffine432 P root b c (x,i)=_
  unfold actualFirstNativeLocalAffine432
  rw [dif_pos ⟨d,hh⟩]
  congr 1
  exact actualFirstNativeCoverUnique432 P hP root x _ d (Classical.choose_spec ⟨d,hh⟩) hh

theorem actualFirstNativeAffineStep432(root:Site n)(d:LiftVector)(i:Fin 4):
    advance (endSigned root (canonicalRoute d)) i=
    endSigned root (canonicalRoute (fun j=>d j+firstLiftedAxis432 i j)):=by
  have h:=actualSameLiftEnd root _ _ (actualCanonicalAppendStepSameLift432 d (.inl i))
  simpa only [endSigned_append,endSigned,stepEnd,actualSignedStepLift432,firstLiftedAxis432] using h

theorem actualFirstNativeAffineTranslate432(b:Fin 4→Fin 4→ℝ)(c:ℝ)(d:LiftVector)(i j:Fin 4):
    firstLiftedAffine432 b c (fun k=>d k+firstLiftedAxis432 i k) j=
      firstLiftedAffine432 b c d j+(c/2)*b i j:=by
  have h:(∑k:Fin 4,(firstLiftedAxis432 i k:ℝ)*b k j)=b i j:=by
    rw [Finset.sum_eq_single i]
    · simp [firstLiftedAxis432]
    · intro k _ hk;simp [firstLiftedAxis432,Pi.single_eq_of_ne hk]
    · simp
  unfold firstLiftedAffine432
  push_cast
  simp_rw [add_mul,Finset.sum_add_distrib,h]
  ring

theorem actualFirstNativeLocalAffineCurl432(P:ℕ)(hP:2*P<n)(root:Site n)
    (b:Fin 4→Fin 4→ℝ)(hskew:∀i j,b i j= -b j i)(c:ℝ)(d:LiftVector)(i j:Fin 4)
    (hd:∀k,|d k|≤(P:ℤ))
    (hi:∀k,|d k+firstLiftedAxis432 i k|≤(P:ℤ))
    (hj:∀k,|d k+firstLiftedAxis432 j k|≤(P:ℤ)):
    curl (actualFirstNativeLocalAffine432 P root b c) (endSigned root (canonicalRoute d)) i j=c*b i j:=by
  unfold curl
  rw [actualFirstNativeAffineStep432 root d i,actualFirstNativeAffineStep432 root d j,
    actualFirstNativeLocalAffineRead432 P hP root b c d hd i,
    actualFirstNativeLocalAffineRead432 P hP root b c d hd j,
    actualFirstNativeLocalAffineRead432 P hP root b c _ hi j,
    actualFirstNativeLocalAffineRead432 P hP root b c _ hj i,
    actualFirstNativeAffineTranslate432,actualFirstNativeAffineTranslate432,hskew j i]
  ring

theorem actualFirstHardExpandNet432(p:List Step)(j:Fin 4):
    signedNet (actualFirstHardExpandPath432 p) j=2*signedNet p j:=by
  induction p with
  | nil=>simp [actualFirstHardExpandPath432,signedNet]
  | cons s p ih=>
    change signedNet ([s,s]++actualFirstHardExpandPath432 p) j=2*signedNet ([s]++p) j
    rw [signedNet_append,signedNet_append,ih]
    have h:signedNet [s,s] j=signedNet [s] j+signedNet [s] j:=signedNet_append [s] [s] j
    rw [h]
    ring

variable (N:ℕ+)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

theorem actualFirstNativeHardAffineRoot432(x:Site N.val)(y:LiftVector):
    actualFirstNativeHardRoot432 N cutF cutN (endSigned x (canonicalRoute y))=
      endSigned (actualFirstNativeHardRoot432 N cutF cutN x) (canonicalRoute (fun j=>2*y j)):=by
  rw [←actualFirstHardExpandSignedEnd432]
  apply actualSameLiftEnd
  intro j
  have h:signedNet (actualFirstHardExpandPath432 (canonicalRoute y)) j=
      signedNet (canonicalRoute (fun k=>2*y k)) j:=by
    rw [actualFirstHardExpandNet432,canonicalRoute_net,canonicalRoute_net]
  unfold signedNet at h
  omega

theorem actualFirstNativeLocalHardAffineRead432(L P:ℕ)(hL:0<L)(hP:2*P<(N*2).val)
    (x:Site N.val)(b:Fin 4→Fin 4→ℝ)(hdiag:∀i,b i i=0)(y:LiftVector)(i:Fin 4)
    (hy:∀j,|2*y j|≤(P:ℤ))(hy1:∀j,|2*y j+firstLiftedAxis432 i j|≤(P:ℤ)):
    actualFirstNativeHardMidScalar432 N cutF cutN
      (actualFirstNativeLocalAffine432 P (actualFirstNativeHardRoot432 N cutF cutN x) b (1/(2*(L:ℝ))^2))
      (endSigned x (canonicalRoute y),i)=firstLiftedAffine432 b (1/(L:ℝ)^2) y i:=by
  unfold actualFirstNativeHardMidScalar432
  rw [actualFirstNativeHardAffineRoot432,actualFirstNativeAffineStep432,
    actualFirstNativeLocalAffineRead432 P hP _ b _ _ hy i,
    actualFirstNativeLocalAffineRead432 P hP _ b _ _ hy1 i]
  exact actualFirstHardTwoAffineLift432 b hdiag L hL y i

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeLocalAffineCurl432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeLocalHardAffineRead432
