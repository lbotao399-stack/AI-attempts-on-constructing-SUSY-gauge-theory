import ActualOldNativeMixedContourJetWeightedRows432
/-! Actual mixed Mf weighted row + column jets normalized by a SINGLE
positive source-root factor B(x). True lift endpoint fiber summation
is retained. This is the receiver for literal physical ordered root
normalization tau(anchor)^k, not a global directional norm and not
a replacement numerical matrix. -/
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
local notation "FineSite"=>XuGap.ActualFiniteSU2OverlapU01.Site N.val
local notation "CoarseSite"=>XuGap.ActualFiniteSU2OverlapU01.Site M.val
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
local notation "mp(" x "," z ")"=>canonicalRoute (registeredMixedDisplacement step.L
  (actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)) z)
variable (U:E→Config N.val)(s:E)(R k:ℕ)(ρ:ℝ)

theorem actualOldNativeMixedContourNormalizedWeightedPoint432(hρ:0≤ρ)
    (x:FineSite)(y:CoarseSite)(a b:Fibre)(B:ℝ)(hB:0<B)(H J:LiftVector→ℝ)
    (hH:Summable (fun z=>H z*J z))(h0:∀z,0≤H z)(hJ:∀z,0≤J z)
    (hS:Summable (fun z=>H z*J z*Real.exp (ρ*(actualOrdinaryEllCoverLength432 z:ℝ))))
    (hc:∀z,actualOldMixedCoeffWeight432 S step row (registeredResidue step.L step.hL x) z a.1 b.1≤H z)
    (hpath:∀z,ContDiffAt ℝ k (fun v=>gaugeTransportEntry (U v) x (mp(x,z)) a.2 b.2) s)
    (hjet:∀z,‖iteratedFDeriv ℝ k (fun v=>gaugeTransportEntry (U v) x (mp(x,z)) a.2 b.2) s‖≤B*J z):
    (‖iteratedFDeriv ℝ k (fun v:E=>registeredOrdinaryMf S step row (U v) R x y a.1 b.1 a.2 b.2) s‖/B)*
      Real.exp (ρ*(nativeSupDist (nativeCenteredParent (m:=M.val) step.L x) (toNativeSite y):ℝ))≤
      ∑'z:LiftVector,if registeredCellHit (nativeCenteredParent (m:=M.val) step.L x) z y then
        H z*J z*Real.exp (ρ*(actualOrdinaryEllCoverLength432 z:ℝ)) else 0:=by
  let J0:=fun z:LiftVector=>B*J z
  have hH0:Summable (fun z=>H z*J0 z):=by
    have hEq:(fun z:LiftVector=>H z*J0 z)=(fun z=>B*(H z*J z)):=by
      funext z;unfold J0;ring
    rw [hEq]
    exact hH.mul_left B
  have hS0:Summable (fun z=>H z*J0 z*Real.exp (ρ*(actualOrdinaryEllCoverLength432 z:ℝ))):=by
    have hEq:(fun z:LiftVector=>H z*J0 z*Real.exp (ρ*(actualOrdinaryEllCoverLength432 z:ℝ)))=
        (fun z=>B*(H z*J z*Real.exp (ρ*(actualOrdinaryEllCoverLength432 z:ℝ)))):=by
      funext z;unfold J0;ring
    rw [hEq]
    exact hS.mul_left B
  have hh:=actualOldNativeMixedContourJetWeightedPoint432 S step row U s R k ρ hρ x y a b H J0 hH0 h0
    (fun z=>mul_nonneg hB.le (hJ z)) hS0 hc hpath hjet
  have he:(∑'z:LiftVector,if registeredCellHit (nativeCenteredParent (m:=M.val) step.L x) z y then
        H z*J0 z*Real.exp (ρ*(actualOrdinaryEllCoverLength432 z:ℝ)) else 0)=
      B*(∑'z:LiftVector,if registeredCellHit (nativeCenteredParent (m:=M.val) step.L x) z y then
        H z*J z*Real.exp (ρ*(actualOrdinaryEllCoverLength432 z:ℝ)) else 0):=by
    rw [←tsum_mul_left]
    apply tsum_congr
    intro z
    by_cases hz:registeredCellHit (nativeCenteredParent (m:=M.val) step.L x) z y <;> simp [hz,J0] <;> ring
  rw [he] at hh
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hB).2 (hh.trans_eq (by ring))

theorem actualOldNativeMixedContourNormalizedWeightedRows432(hNM:N.val=step.L*M.val)(hρ:0≤ρ)
    (B:FineSite→ℝ)(hB:∀x,0<B x)(H J:LiftVector→ℝ)
    (hH:Summable (fun z=>H z*J z))(h0:∀z,0≤H z)(hJ:∀z,0≤J z)
    (hS:Summable (fun z=>H z*J z*Real.exp (ρ*(actualOrdinaryEllCoverLength432 z:ℝ))))
    (hc:∀(x:FineSite) z a b,actualOldMixedCoeffWeight432 S step row (registeredResidue step.L step.hL x) z a b≤H z)
    (hpath:∀x z ca cb,ContDiffAt ℝ k (fun v=>gaugeTransportEntry (U v) x (mp(x,z)) ca cb) s)
    (hjet:∀x z ca cb,‖iteratedFDeriv ℝ k (fun v=>gaugeTransportEntry (U v) x (mp(x,z)) ca cb) s‖≤B x*J z):
    (∀x:FineSite,∀a:Fibre,
      ∑y:CoarseSite×Fibre,
        (‖iteratedFDeriv ℝ k (fun v:E=>registeredOrdinaryMf S step row (U v) R x y.1 a.1 y.2.1 a.2 y.2.2) s‖/B x)*
          Real.exp (ρ*(nativeSupDist (nativeCenteredParent (m:=M.val) step.L x) (toNativeSite y.1):ℝ))≤
        36*∑'z:LiftVector,H z*J z*Real.exp (ρ*(actualOrdinaryEllCoverLength432 z:ℝ)))∧
    (∀y:CoarseSite,∀b:Fibre,
      ∑x:FineSite×Fibre,
        (‖iteratedFDeriv ℝ k (fun v:E=>registeredOrdinaryMf S step row (U v) R x.1 y x.2.1 b.1 x.2.2 b.2) s‖/B x.1)*
          Real.exp (ρ*(nativeSupDist (nativeCenteredParent (m:=M.val) step.L x.1) (toNativeSite y):ℝ))≤
        (36*(step.L:ℝ)^4)*∑'z:LiftVector,H z*J z*Real.exp (ρ*(actualOrdinaryEllCoverLength432 z:ℝ))):=by
  let Q:=fun z:LiftVector=>H z*J z*Real.exp (ρ*(actualOrdinaryEllCoverLength432 z:ℝ))
  have hQ0:∀z,0≤Q z:=fun z=>mul_nonneg (mul_nonneg (h0 z) (hJ z)) (Real.exp_nonneg _)
  let W:=fun (x:FineSite)(y:CoarseSite)(a b:Fibre)=>
    (‖iteratedFDeriv ℝ k (fun v:E=>registeredOrdinaryMf S step row (U v) R x y a.1 b.1 a.2 b.2) s‖/B x)*
      Real.exp (ρ*(nativeSupDist (nativeCenteredParent (m:=M.val) step.L x) (toNativeSite y):ℝ))
  let C:=fun (x:FineSite)(y:CoarseSite)=>
    ∑'z:LiftVector,if registeredCellHit (nativeCenteredParent (m:=M.val) step.L x) z y then Q z else 0
  have hpoint(x:FineSite)(y:CoarseSite)(a b:Fibre):W x y a b≤C x y:=by
    exact actualOldNativeMixedContourNormalizedWeightedPoint432 S step row U s R k ρ hρ
      x y a b (B x) (hB x) H J hH h0 hJ hS
      (fun z=>hc x z a.1 b.1) (fun z=>hpath x z a.2 b.2) (fun z=>hjet x z a.2 b.2)
  constructor
  · intro x a
    change (∑y:CoarseSite×Fibre,W x y.1 a y.2)≤36*∑'z:LiftVector,Q z
    calc
      _≤∑y:CoarseSite×Fibre,C x y.1:=Finset.sum_le_sum (fun y _=>hpoint x y.1 a y.2)
      _≤_:=actualOldNativeMixedRowIndicatorMass432 (N:=N) (M:=M) step x Q hS hQ0
  · intro y b
    change (∑x:FineSite×Fibre,W x.1 y x.2 b)≤(36*(step.L:ℝ)^4)*∑'z:LiftVector,Q z
    calc
      _≤∑x:FineSite×Fibre,C x.1 y:=Finset.sum_le_sum (fun x _=>hpoint x.1 y x.2 b)
      _≤_:=actualOldNativeMixedColumnIndicatorMass432 (N:=N) (M:=M) step hNM y Q hS hQ0

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeMixedContourNormalizedWeightedPoint432
#print axioms Step17Source.Occupied.Marked.actualOldNativeMixedContourNormalizedWeightedRows432
