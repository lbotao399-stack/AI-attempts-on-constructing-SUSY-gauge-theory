import Step05ActualFirstSharedProtectedSitePsi432
import ActualFirstNativeMidReadRoster432
import ActualFirstHardMidLinearGradient432
import Mathlib.Tactic

/-! Actual raw fine gradient annihilation of the first compound
crossing path minus same rooted soft predictor. Both actual hard
cuts, literal raw hard-half read map, true record roots. No AP
phase in physical gauge cochain. Exact route endpoints supplied
from actual raw tree. Fixed-L quantitative Stokes row separate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

def actualFirstNativeHardRoot432 (cutFine:Paper.Lattice (N*2))(cutMid:Paper.Lattice N)
    (x:Site N.val):Site (N*2).val:=
  (siteEquiv (N*2) cutFine).symm (Paper.fineSite (siteEquiv N cutMid x))

def actualFirstNativeHardLinear432 (cutFine:Paper.Lattice (N*2))(cutMid:Paper.Lattice N)
    (a:Cochain (N*2).val):Cochain N.val:=
  fun e=>let q:=actualNativeMidHalfRead432 N cutFine cutMid e
    a q.1+a q.2

theorem actualFirstNativeHardHalfEndpoints432
    (cutFine:Paper.Lattice (N*2))(cutMid:Paper.Lattice N)(e:Link N.val):
    let p:=actualNativeMidHalfRead432 N cutFine cutMid e
    p.1.1=actualFirstNativeHardRoot432 N cutFine cutMid e.1 ∧
    advance p.1.1 e.2=p.2.1 ∧
    advance p.2.1 e.2=actualFirstNativeHardRoot432 N cutFine cutMid (advance e.1 e.2):=by
  dsimp [actualNativeMidHalfRead432,actualFirstNativeHardRoot432]
  refine ⟨rfl,?_,?_⟩
  · apply (siteEquiv (N*2) cutFine).injective
    rw [advance_equal]
    simp
  · apply (siteEquiv (N*2) cutFine).injective
    rw [advance_equal,advance_equal]
    simp only [Equiv.apply_symm_apply,Paper.site_twice]

theorem actualFirstNativeHardLinearGradient432
    (cutFine:Paper.Lattice (N*2))(cutMid:Paper.Lattice N)
    (u:Site (N*2).val→ℝ):
    actualFirstNativeHardLinear432 N cutFine cutMid (gradient u)=
      gradient (u∘actualFirstNativeHardRoot432 N cutFine cutMid):=by
  funext e
  have h:=actualFirstNativeHardHalfEndpoints432 N cutFine cutMid e
  let p:=actualNativeMidHalfRead432 N cutFine cutMid e
  have hdir1:p.1.2=e.2:=rfl
  have hdir2:p.2.2=e.2:=rfl
  change gradient u p.1+gradient u p.2=_
  unfold gradient
  dsimp [Function.comp_def]
  rw [hdir1,hdir2,h.2.1,h.2.2,h.1]
  ring

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I] {L J:ℕ}
variable (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)

def actualFirstCompoundRootedLinear432
    (cutFine:Paper.Lattice (N*2))(cutMid:Paper.Lattice N)
    (a:Cochain (N*2).val):ℝ:=
  actualFirstRecordRootedBondLinear432 D
    (actualFirstNativeHardLinear432 N cutFine cutMid a)

theorem actualFirstCompoundRootedGradient432 (hL:0<L)
    (cutFine:Paper.Lattice (N*2))(cutMid:Paper.Lattice N)
    (u:Site (N*2).val→ℝ):
    actualFirstCompoundRootedLinear432 N D cutFine cutMid (gradient u)=
      u (actualFirstNativeHardRoot432 N cutFine cutMid D.rootR)-
      u (actualFirstNativeHardRoot432 N cutFine cutMid D.rootL):=by
  unfold actualFirstCompoundRootedLinear432
  rw [actualFirstNativeHardLinearGradient432,
    actualFirstRecordRootedBondGradient432 hL]
  rfl

/-- Actual raw tree-root route minus actual compound rooted
predictor annihilates every raw physical gradient. This is the
exact local Stokes receiver for relative deterministic crossing
bounds, not an unrooted Q1 identity. -/
theorem actualFirstCompoundCrossGradientZero432 (hL:0<L)
    (cutFine:Paper.Lattice (N*2))(cutMid:Paper.Lattice N)
    (route:List Step)
    (hEnd:endSigned (actualFirstNativeHardRoot432 N cutFine cutMid D.rootL) route=
      actualFirstNativeHardRoot432 N cutFine cutMid D.rootR)
    (u:Site (N*2).val→ℝ):
    sumSigned (gradient u) (actualFirstNativeHardRoot432 N cutFine cutMid D.rootL) route-
      actualFirstCompoundRootedLinear432 N D cutFine cutMid (gradient u)=0:=by
  rw [signed_gradient,hEnd,actualFirstCompoundRootedGradient432 N D hL]
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstCompoundCrossGradientZero432
