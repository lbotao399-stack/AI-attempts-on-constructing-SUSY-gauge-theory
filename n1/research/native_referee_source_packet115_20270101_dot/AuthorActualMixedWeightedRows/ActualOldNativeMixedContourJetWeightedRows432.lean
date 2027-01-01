import ActualOldNativeMixedContourWeightedPointOnly432
/-! Actual mixed Mf contour row and column jet weighted by the
true output coarse parent distance. Exact finite endpoint fibers
36 and 36 L^4, not a fictitious volume factor. Fixed-L constants
from genuine actual path jet envelope; before-L crossing count is
a distinct strengthening. -/
noncomputable section
set_option maxHeartbeats 1200000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix ContDiff
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E]
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance (p:Prop):Decidable p:=Classical.propDecidable p
local notation "Fibre"=>HistDoubledTwo×Fin 3
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
local notation "mp(" x "," z ")"=>canonicalRoute (registeredMixedDisplacement step.L
  (actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)) z)
variable (U:E→Config N.val)(s:E)(R k:ℕ)(ρ:ℝ)

theorem actualOldNativeMixedContourJetWeightedRows432(hNM:N.val=step.L*M.val)(hρ:0≤ρ)
    (H J:LiftVector→ℝ)(hH:Summable (fun z=>H z*J z))(h0:∀z,0≤H z)(hJ:∀z,0≤J z)
    (hS:Summable (fun z=>H z*J z*Real.exp (ρ*(actualOrdinaryEllCoverLength432 z:ℝ))))
    (hc:∀(x:XuGap.ActualFiniteSU2OverlapU01.Site N.val) z a b,actualOldMixedCoeffWeight432 S step row (registeredResidue step.L step.hL x) z a b≤H z)
    (hpath:∀ x z ca cb,ContDiffAt ℝ k (fun v=>gaugeTransportEntry (U v) x (mp(x,z)) ca cb) s)
    (hjet:∀ x z ca cb,‖iteratedFDeriv ℝ k (fun v=>gaugeTransportEntry (U v) x (mp(x,z)) ca cb) s‖≤J z):
    (∀x:XuGap.ActualFiniteSU2OverlapU01.Site N.val,∀a:Fibre,
      ∑y:XuGap.ActualFiniteSU2OverlapU01.Site M.val×Fibre,
        ‖iteratedFDeriv ℝ k (fun v:E=>registeredOrdinaryMf S step row (U v) R x y.1 a.1 y.2.1 a.2 y.2.2) s‖*
          Real.exp (ρ*(nativeSupDist (nativeCenteredParent (m:=M.val) step.L x) (toNativeSite y.1):ℝ))≤
        36*∑'z:LiftVector,H z*J z*Real.exp (ρ*(actualOrdinaryEllCoverLength432 z:ℝ)))∧
    (∀y:XuGap.ActualFiniteSU2OverlapU01.Site M.val,∀b:Fibre,
      ∑x:XuGap.ActualFiniteSU2OverlapU01.Site N.val×Fibre,
        ‖iteratedFDeriv ℝ k (fun v:E=>registeredOrdinaryMf S step row (U v) R x.1 y x.2.1 b.1 x.2.2 b.2) s‖*
          Real.exp (ρ*(nativeSupDist (nativeCenteredParent (m:=M.val) step.L x.1) (toNativeSite y):ℝ))≤
        (36*(step.L:ℝ)^4)*∑'z:LiftVector,H z*J z*Real.exp (ρ*(actualOrdinaryEllCoverLength432 z:ℝ))):=by
  let Q:=fun z:LiftVector=>H z*J z*Real.exp (ρ*(actualOrdinaryEllCoverLength432 z:ℝ))
  have hQ0:∀z,0≤Q z:=fun z=>mul_nonneg (mul_nonneg (h0 z) (hJ z)) (Real.exp_nonneg _)
  let W:=fun (x:XuGap.ActualFiniteSU2OverlapU01.Site N.val)
      (y:XuGap.ActualFiniteSU2OverlapU01.Site M.val)(a b:Fibre)=>
    ‖iteratedFDeriv ℝ k (fun v:E=>registeredOrdinaryMf S step row (U v) R x y a.1 b.1 a.2 b.2) s‖*
      Real.exp (ρ*(nativeSupDist (nativeCenteredParent (m:=M.val) step.L x) (toNativeSite y):ℝ))
  let C:=fun (x:XuGap.ActualFiniteSU2OverlapU01.Site N.val)
      (y:XuGap.ActualFiniteSU2OverlapU01.Site M.val)=>
    ∑'z:LiftVector,if registeredCellHit (nativeCenteredParent (m:=M.val) step.L x) z y then Q z else 0
  have hpoint(x:XuGap.ActualFiniteSU2OverlapU01.Site N.val)
      (y:XuGap.ActualFiniteSU2OverlapU01.Site M.val)(a b:Fibre):W x y a b≤C x y:=by
    exact actualOldNativeMixedContourJetWeightedPoint432 S step row U s R k ρ hρ
      x y a b H J hH h0 hJ hS
      (fun z=>hc x z a.1 b.1) (fun z=>hpath x z a.2 b.2) (fun z=>hjet x z a.2 b.2)
  constructor
  · intro x a
    change (∑y:XuGap.ActualFiniteSU2OverlapU01.Site M.val×Fibre,W x y.1 a y.2)≤36*∑'z:LiftVector,Q z
    calc
      _≤∑y:XuGap.ActualFiniteSU2OverlapU01.Site M.val×Fibre,C x y.1:=
        Finset.sum_le_sum (fun y _=>hpoint x y.1 a y.2)
      _≤_:=actualOldNativeMixedRowIndicatorMass432 (N:=N) (M:=M) step x Q hS hQ0
  · intro y b
    change (∑x:XuGap.ActualFiniteSU2OverlapU01.Site N.val×Fibre,W x.1 y x.2 b)≤
      (36*(step.L:ℝ)^4)*∑'z:LiftVector,Q z
    calc
      _≤∑x:XuGap.ActualFiniteSU2OverlapU01.Site N.val×Fibre,C x.1 y:=
        Finset.sum_le_sum (fun x _=>hpoint x.1 y x.2 b)
      _≤_:=actualOldNativeMixedColumnIndicatorMass432 (N:=N) (M:=M) step hNM y Q hS hQ0

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeMixedContourJetWeightedRows432
