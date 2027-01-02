import ActualFirstNativeLocalSignedAffineUltra432

/-! All original signed physical hard-two MID linear reads from one
literal constructed raw affine cover field, arbitrary actual color.
The only radius condition is genuine raw physical local coverage. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeAdditiveAxialCurl851
noncomputable section
variable (N:ℕ+)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

def actualFirstNativeRawAffineField432(L P:ℕ)(b:Fin 3→Fin 4→Fin 4→ℝ):ActualFirstNativePotential432 (N*2).val:=
  fun e=>actualFirstNativeLocalAffine432 P
    (actualFirstNativeHardRoot432 N cutF cutN (rawTopNativePeriodizeLiftSite432 (n:=N.val) 0)) (b e.2) (1/(2*(L:ℝ))^2) e.1

theorem actualFirstNativeSignedHardAffineRead432(L Pmid Praw:ℕ)(hL:0<L)
    (hP:2*Praw<(N*2).val)(hBox:2*Pmid+3≤Praw)
    (b:Fin 3→Fin 4→Fin 4→ℝ)(hdiag:∀c i,b c i i=0)
    (h:ActualFirstSignedChannel432)(y:LiftVector)(hy:∀j,|y j|≤(Pmid:ℤ))(i:Fin 4)(col:Fin 3):
    actualFirstNativeHardMidPotential432 N cutF cutN
      (actualFirstNativeSignedHardPotential432 N cutF (cutN+1) h (actualFirstNativeRawAffineField432 N cutF cutN L Praw b))
      ((rawTopNativePeriodizeLiftSite432 (n:=N.val) y,i),col)=
        firstLiftedAffine432 (actualFirstAffineSignedTensor432 h (b col)) (1/(L:ℝ)^2) y i:=by
  rw [actualFirstNativeHardMidSignedRebind432,actualFirstAffineSignedNativeStored432]
  let z:=actualFirstAffineSignedStoredLift432 h y i
  have hz:∀j,|z j|≤((Pmid+1:ℕ):ℤ):=actualFirstAffineSignedBounds432 h y i Pmid hy
  have hz0(j:Fin 4):|2*z j|≤(Praw:ℤ):=by
    have q:=abs_le.mp (hz j)
    rw [abs_le]
    omega
  have hz1(j:Fin 4):|2*z j+firstLiftedAxis432 (h.1 i) j|≤(Praw:ℤ):=by
    have q:=abs_le.mp (hz j)
    rw [abs_le]
    by_cases hj:j=h.1 i
    · subst j
      simp [firstLiftedAxis432]
      omega
    · simp [firstLiftedAxis432,Pi.single_eq_of_ne hj]
      omega
  have hh:actualFirstNativeHardMidPotential432 N cutF cutN (actualFirstNativeRawAffineField432 N cutF cutN L Praw b)
      ((rawTopNativePeriodizeLiftSite432 z,h.1 i),col)=firstLiftedAffine432 (b col) (1/(L:ℝ)^2) z (h.1 i):=by
    change actualFirstNativeHardMidScalar432 N cutF cutN (actualFirstNativeLocalAffine432 Praw
      (actualFirstNativeHardRoot432 N cutF cutN (rawTopNativePeriodizeLiftSite432 (n:=N.val) 0)) (b col) (1/(2*(L:ℝ))^2))
      (rawTopNativePeriodizeLiftSite432 z,h.1 i)=_
    rw [←actualFirstAffinePeriodizeEnd432 z]
    exact actualFirstNativeLocalHardAffineRead432 N cutF cutN L Praw hL hP _ (b col) (hdiag col) z (h.1 i) hz0 hz1
  change (if h.2 i then actualFirstNativeHardMidPotential432 N cutF cutN (actualFirstNativeRawAffineField432 N cutF cutN L Praw b)
     ((rawTopNativePeriodizeLiftSite432 z,h.1 i),col) else -actualFirstNativeHardMidPotential432 N cutF cutN (actualFirstNativeRawAffineField432 N cutF cutN L Praw b)
     ((rawTopNativePeriodizeLiftSite432 z,h.1 i),col))=_
  rw [hh]
  exact actualFirstAffineSignedStoredValue432 h (b col) (hdiag col) (1/(L:ℝ)^2) y i

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeSignedHardAffineRead432
