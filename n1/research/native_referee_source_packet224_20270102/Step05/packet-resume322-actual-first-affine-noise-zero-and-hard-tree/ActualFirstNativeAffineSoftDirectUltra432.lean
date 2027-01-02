import ActualFirstNativeProtectedAffineSoftUltra432
import ActualFirstNativeSignedHardAffineDirectUltra432

/-! Actual numbered protected soft Q1 on the SAME constructed local
hard raw affine field, every actual signed channel. Every needed
stored lifted descriptor is paid by its literal prefix length.
No independent physical affine read premise remains. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1300000
local instance : BEq Step := instBEqOfDecidableEq

theorem actualFirstNativeLiftedDescriptorReach432(x:LiftVector)(p:List Step)(R:ℕ)
    (hx:∀j,|x j|≤(R:ℤ))(d:RawTopNativeLiftedDescriptor432)(hd:d∈rawTopNativeLiftedPathDescriptors432 x p):
    ∀j,|d.1.1 j|≤((R+p.length:ℕ):ℤ):=by
  induction p generalizing x R with
  | nil=>simp [rawTopNativeLiftedPathDescriptors432] at hd
  | cons s p ih=>
    have hstep(j:Fin 4):|rawTopNativeLiftedStepEnd432 x s j|≤((R+1:ℕ):ℤ):=by
      change |x j+signedNet [s] j|≤_
      have hS:=actualFirstSignedNetLength432 [s] j
      exact (abs_add_le _ _).trans (by simp at hS; exact_mod_cast add_le_add (hx j) hS)
    simp only [rawTopNativeLiftedPathDescriptors432,List.mem_cons] at hd
    rcases hd with hd|hd
    · subst d
      intro j
      cases s with
      | inl i=>exact (hx j).trans (by simp;omega)
      | inr i=>exact (hstep j).trans (by simp)
    · intro j
      have h:=ih (rawTopNativeLiftedStepEnd432 x s) (R+1) hstep hd j
      exact h.trans (by simp;omega)

variable (N:ℕ+)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}

theorem actualFirstNativeSignedAffineDescriptorRead432(Pmid Praw:ℕ)(hL:0<L)
    (hP:2*Praw<(N*2).val)(hBox:2*Pmid+3≤Praw)
    (b:Fin 3→Fin 4→Fin 4→ℝ)(hdiag:∀c i,b c i i=0)
    (h:ActualFirstSignedChannel432)(col:Fin 3)(d:RawTopNativeLiftedDescriptor432)
    (hd:∀j,|d.1.1 j|≤(Pmid:ℤ)):
    (fun e=>actualFirstNativeHardMidPotential432 N cutF cutN
      (actualFirstNativeSignedHardPotential432 N cutF (cutN+1) h (actualFirstNativeRawAffineField432 N cutF cutN L Praw b)) (e,col))
      (rawTopNativePeriodizeLiftDescriptor432 (n:=N.val) d).1=
      firstLiftedAffine432 (actualFirstAffineSignedTensor432 h (b col)) (1/(L:ℝ)^2) d.1.1 d.1.2:=
  actualFirstNativeSignedHardAffineRead432 N cutF cutN L Pmid Praw hL hP hBox b hdiag h d.1.1 hd d.1.2 col

theorem actualFirstNativeAffineSoftPhysicalQ1Read432(hL:0<L)(hodd:L%2=1)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (Pmid Praw Ppatch T:ℕ)(hP:2*Praw<(N*2).val)(hBox:2*Pmid+3≤Praw)
    (hLocal:T+L+9*Ppatch≤Pmid)
    (hPatch:∀x j,|D.lift x j|≤(Ppatch:ℤ))(t:LiftVector)(ht:∀j,|t j|≤(T:ℤ))
    (hRoot:D.rootL=rawTopNativePeriodizeLiftSite432 (n:=N.val) t)
    (hMean:∀j,∑x:I,(D.lift x j:ℝ)=0)
    (b:Fin 3→Fin 4→Fin 4→ℝ)(hdiag:∀c i,b c i i=0)(hskew:∀c i j,b c i j= -b c j i)
    (h:ActualFirstSignedChannel432)(col:Fin 3):
    actualFirstRecordRootedBondLinear432 D (fun e=>actualFirstNativeHardMidPotential432 N cutF cutN
      (actualFirstNativeSignedHardPotential432 N cutF (cutN+1) h (actualFirstNativeRawAffineField432 N cutF cutN L Praw b)) (e,col))=
      (L:ℝ)*firstLiftedAffine432 (actualFirstAffineSignedTensor432 h (b col)) (1/(L:ℝ)^2) t D.axis:=by
  let a:Cochain N.val:=fun e=>actualFirstNativeHardMidPotential432 N cutF cutN
    (actualFirstNativeSignedHardPotential432 N cutF (cutN+1) h (actualFirstNativeRawAffineField432 N cutF cutN L Praw b)) (e,col)
  let B:=actualFirstAffineSignedTensor432 h (b col)
  have hD:=actualFirstNativeProtectedLiftLength432 N D Ppatch hPatch
  have hLeft(x:I)(j:Fin 4):|(t+D.lift x) j|≤((T+Ppatch:ℕ):ℤ):=by
    change |t j+D.lift x j|≤_
    exact (abs_add_le _ _).trans (by exact_mod_cast add_le_add (ht j) (hPatch x j))
  let tR:LiftVector:=t+(fun j=>if D.axis=j then (L:ℤ) else 0)
  have hRight(x:I)(j:Fin 4):|(tR+D.lift x) j|≤((T+L+Ppatch:ℕ):ℤ):=by
    have hi:|(if D.axis=j then (L:ℤ) else 0)|≤(L:ℤ):=by split_ifs <;> simp
    change |(t j+(if D.axis=j then (L:ℤ) else 0))+D.lift x j|≤_
    calc
      _≤|t j+(if D.axis=j then (L:ℤ) else 0)|+|D.lift x j|:=abs_add_le _ _
      _≤|t j|+|(if D.axis=j then (L:ℤ) else 0)|+|D.lift x j|:=add_le_add_left (abs_add_le _ _) _
      _≤_:=by exact_mod_cast add_le_add (add_le_add (ht j) hi) (hPatch x j)
  apply actualAffineProtectedRecordLinear432 hL hodd D a B
    (actualFirstAffineSignedTensorDiag432 h (b col) (hdiag col))
    (actualFirstAffineSignedTensorSkew432 h (b col) (hskew col)) (1/(L:ℝ)^2) t hMean hRoot
  · intro x u o d hd
    apply actualFirstNativeSignedAffineDescriptorRead432 N cutF cutN Pmid Praw hL hP hBox b hdiag h col d
    intro j
    have hb:=actualFirstNativeLiftedDescriptorReach432 (t+D.lift x) (actualOrderedLiftRoute o (D.lift u-D.lift x)) (T+Ppatch) (hLeft x) d hd j
    exact hb.trans (by exact_mod_cast (show T+Ppatch+(actualOrderedLiftRoute o (D.lift u-D.lift x)).length≤Pmid by have hh:=hD.2 x u o;omega))
  · intro x u o d hd
    apply actualFirstNativeSignedAffineDescriptorRead432 N cutF cutN Pmid Praw hL hP hBox b hdiag h col d
    intro j
    have hb:=actualFirstNativeLiftedDescriptorReach432 (tR+D.lift x) (actualOrderedLiftRoute o (D.lift u-D.lift x)) (T+L+Ppatch) (hRight x) d hd j
    exact hb.trans (by exact_mod_cast (show T+L+Ppatch+(actualOrderedLiftRoute o (D.lift u-D.lift x)).length≤Pmid by have hh:=hD.2 x u o;omega))
  · intro q d hd
    apply actualFirstNativeSignedAffineDescriptorRead432 N cutF cutN Pmid Praw hL hP hBox b hdiag h col d
    intro j
    have hb:=actualFirstNativeLiftedDescriptorReach432 (t+D.lift (D.member q)) (List.replicate L (.inl D.axis)) (T+Ppatch) (hLeft (D.member q)) d hd j
    exact hb.trans (by simp;omega)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeLiftedDescriptorReach432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeAffineSoftPhysicalQ1Read432
