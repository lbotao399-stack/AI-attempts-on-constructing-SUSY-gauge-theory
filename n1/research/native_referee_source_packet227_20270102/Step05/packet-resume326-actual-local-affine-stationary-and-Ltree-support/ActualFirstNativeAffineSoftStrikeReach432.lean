import ActualFirstNativeSignedRawReach432
import ActualFirstNativeSignedCoarseLift432
import ActualFirstNativeSignedCenterRootsUltra432

/-! Actual signed full hard+soft noise strike support in the literal
coarse lift: nonzero noise Q1 forces a real raw nonzero read, connected
by its actual signed ordered route to its signed hard root. Reverse
that route and invert the exact 2L root grid to a bounded coarse lift.
No free Q1 support/selector callback. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeGroupedPathPrice851
open XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativePathEdit948
noncomputable section
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualFirstNativeAffineSoftStrikeReach432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (Ppatch R:ℕ)(hPatch:∀h x i,|(S h).lift x i|≤(Ppatch:ℤ))
    (κ:ℝ)(H:ActualFirstNativePotential432 (N*2).val)
    (hStrike:∀q:Link (N*2).val,∀c:Fin 3,H (q,c)≠0→∃d:LiftVector,(∀j,|d j|≤(R:ℤ)) ∧
      q.1=endSigned (actualFirstNativeHardRoot432 N cutF cutN (rawTopNativePeriodizeLiftSite432 (n:=N.val) 0)) (canonicalRoute d))
    (h:ActualFirstSignedChannel432)(e:Link M.val)(c:Fin 3)
    (hE:actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ H 0 (.inr (h,e,c))≠0):
    ∃y:LiftVector,(∀j,|y j|≤((4*R+2*(4*Ppatch+8*Ppatch+2*L)+1:ℕ):ℤ)) ∧
       e.1=rawTopNativePeriodizeLiftSite432 (n:=M.val) y:=by
  classical
  let D:=actualFirstSharedSiteBondRecord432 N M L J (S h) hL hNM e
  obtain ⟨hRL,hPL⟩:=actualFirstNativeProtectedLiftLength432 N D Ppatch (hPatch h)
  have hQ:actualFirstNativeSharedLinearQ1432 N M L J hL hNM cutF cutN S h H e c≠0:=by
    intro hz
    apply hE
    change _*(actualFirstNativeSignedCoarsePotential432 M h 0 (e,c)-actualFirstNativeSharedLinearQ1432 N M L J hL hNM cutF cutN S h H e c)=_
    rw [hz]
    unfold actualFirstNativeSignedCoarsePotential432
    split_ifs <;> simp
  obtain ⟨q,hq,hqn⟩:=actualFirstNativeSignedQ1NonzeroRead432 N M L J hL hNM cutF cutN S h e c H (8*Ppatch) hPL hQ
  obtain ⟨d,hd,hde⟩:=hStrike q c hqn
  unfold actualFirstNativeSignedNoiseRawReads432 at hq
  obtain ⟨l,hl,rfl⟩:=Finset.mem_image.mp hq
  obtain ⟨p,hp,hpRead⟩:=actualFirstNativeHardQ1ReadReach432 N cutF cutN D (4*Ppatch) (8*Ppatch) hRL hPL l hl
  obtain ⟨a,ha,haE⟩:=actualFirstNativeSignedRawStoredReach432 N cutF cutN h D.rootL p l hpRead
  let root:=actualFirstNativeHardRoot432 N cutF cutN (rawTopNativePeriodizeLiftSite432 (n:=N.val) 0)
  let w:=canonicalRoute d++reverseGaugeRoute a
  have hw:w.length≤4*R+2*(4*Ppatch+8*Ppatch+2*L)+1:=by
    dsimp [w]
    rw [List.length_append,actualFirstNativeReverseLength432]
    have hdL:=actualFirstNativeCanonicalLengthBound432 R d hd
    omega
  have he:endSigned root w=actualFirstNativeHardRoot432 N cutF cutN (actualOldNativeSignedPhysicalSite432 h D.rootL):=by
    dsimp only [w]
    rw [endSigned_append,←hde,←haE,actualGaugeReverseEnd]
  have hLift:∀j,|signedNet w j|≤((4*R+2*(4*Ppatch+8*Ppatch+2*L)+1:ℕ):ℤ):=
    fun j=>(actualFirstSignedNetLength432 w j).trans (by exact_mod_cast hw)
  have he':actualFirstNativeHardRoot432 N cutF cutN (fineCenter L hL hNM (actualOldNativeSignedPhysicalSite432 h e.1))=
      endSigned root (canonicalRoute (signedNet w)):=by
    rw [actualFirstNativeReachSignedLift432,he,←actualFirstNativeSignedFineCenter432 N M L hL hNM]
    rfl
  obtain ⟨y,hy,hye⟩:=actualFirstNativeCoarseRootLocalLift432 N M L hL hNM cutF cutN
    (actualOldNativeSignedPhysicalSite432 h e.1) (signedNet w) (4*R+2*(4*Ppatch+8*Ppatch+2*L)+1) hLift he'
  exact actualFirstNativeSignedCoarseLift432 h e.1 y _ hy hye
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeAffineSoftStrikeReach432
