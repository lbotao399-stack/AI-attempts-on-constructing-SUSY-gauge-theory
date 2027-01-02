import ActualFirstNativeSignedMIDGradientUltra432
import ActualFirstNativeHtreePositiveUltra432
import ActualFirstNativeTreeGaugePotential432

/-! True original Q1 gauge invariance at all signed D bonds, when
scalar gauge potential vanishes on the actual signed hard center roots.
No derivative of a chosen gauge or physical selector. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeAdditiveAxialCurl851
noncomputable section
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualFirstNativeColorGradient432(φ:Fin 3→Site (N*2).val→ℝ):ActualFirstNativePotential432 (N*2).val:=
  fun e=>gradient (φ e.2) e.1

theorem actualFirstNativeSignedQ1Gradient432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (φ:Fin 3→Site (N*2).val→ℝ)(h:ActualFirstSignedChannel432)(e:Link M.val)(c:Fin 3):
    let D:=actualFirstSharedSiteBondRecord432 N M L J (S h) hL hNM e
    actualFirstNativeSharedLinearQ1432 N M L J hL hNM cutF cutN S h (actualFirstNativeColorGradient432 N φ) e c=
      φ c (actualFirstNativeHardRoot432 N cutF cutN (actualOldNativeSignedPhysicalSite432 h D.rootR))-
      φ c (actualFirstNativeHardRoot432 N cutF cutN (actualOldNativeSignedPhysicalSite432 h D.rootL)):=by
  let D:=actualFirstSharedSiteBondRecord432 N M L J (S h) hL hNM e
  change actualFirstRecordRootedBondLinear432 D
    (fun l=>actualFirstNativeHardMidPotential432 N cutF cutN
      (actualFirstNativeSignedHardPotential432 N cutF (cutN+1) h (actualFirstNativeColorGradient432 N φ)) (l,c))=_
  have hfield:(fun l=>actualFirstNativeHardMidPotential432 N cutF cutN
      (actualFirstNativeSignedHardPotential432 N cutF (cutN+1) h (actualFirstNativeColorGradient432 N φ)) (l,c))=
      gradient (fun x=>φ c (actualFirstNativeHardRoot432 N cutF cutN (actualOldNativeSignedPhysicalSite432 h x))) :=by
    funext l
    rw [actualFirstNativeHardMidSignedRebind432]
    have hmid(q:Link N.val):actualFirstNativeHardMidPotential432 N cutF cutN (actualFirstNativeColorGradient432 N φ) (q,c)=
      gradient (fun x=>φ c (actualFirstNativeHardRoot432 N cutF cutN x)) q:=by
      change actualFirstNativeHardMidScalar432 N cutF cutN (gradient (φ c)) q=_
      rw [actualFirstNativeHardMidScalarGradient432]
    simp only [hmid]
    exact actualFirstNativeSignedGradient432 h (fun x=>φ c (actualFirstNativeHardRoot432 N cutF cutN x)) l
  rw [hfield,actualFirstRecordRootedBondGradient432 hL]

theorem actualFirstNativeSignedQ1GaugeSubtract432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (φ:Fin 3→Site (N*2).val→ℝ)(A:ActualFirstNativePotential432 (N*2).val)
    (h:ActualFirstSignedChannel432)(e:Link M.val)(c:Fin 3)
    (hφ:∀y:Site M.val,φ c (actualFirstNativeHardRoot432 N cutF cutN (actualOldNativeSignedPhysicalSite432 h (fineCenter L hL hNM y)))=0):
    actualFirstNativeSharedLinearQ1432 N M L J hL hNM cutF cutN S h (A-actualFirstNativeColorGradient432 N φ) e c=
      actualFirstNativeSharedLinearQ1432 N M L J hL hNM cutF cutN S h A e c:=by
  change actualFirstNativeSharedQ1LinearMap432 N M L J hL hNM cutF cutN S h e c (A-actualFirstNativeColorGradient432 N φ)=_
  rw [map_sub]
  change actualFirstNativeSharedLinearQ1432 N M L J hL hNM cutF cutN S h A e c -
    actualFirstNativeSharedLinearQ1432 N M L J hL hNM cutF cutN S h (actualFirstNativeColorGradient432 N φ) e c=_
  rw [actualFirstNativeSignedQ1Gradient432]
  change _-(φ c (actualFirstNativeHardRoot432 N cutF cutN (actualOldNativeSignedPhysicalSite432 h (fineCenter L hL hNM (advance e.1 e.2))))-
    φ c (actualFirstNativeHardRoot432 N cutF cutN (actualOldNativeSignedPhysicalSite432 h (fineCenter L hL hNM e.1))))=_
  rw [hφ,hφ,sub_self,sub_zero]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeSignedQ1Gradient432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeSignedQ1GaugeSubtract432
