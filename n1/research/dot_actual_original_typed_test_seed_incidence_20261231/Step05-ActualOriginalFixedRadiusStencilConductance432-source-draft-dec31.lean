import Step05ActualAssignedMIDOwnerConductance432
import Step05ActualOriginalFixedStencilConductanceCard432

/-! Fixed actual original reverse possible-influence stencil radius.
The source record gives the actual membership/incident-site pair; this
does not create a numerical reassignment or a new selected guard. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.Reindex
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

def actualOriginalFixedStencilProjectedHalo432 {Seed:Type*}
    (sites:Seed→Finset (NativeSite M.val))(R:ℕ)(s:Seed):Finset (NativeSite M.val):=
  (sites s).biUnion (actualSiteBall R)

theorem actualOriginalFixedStencilProjectedHaloCard432 {Seed:Type*}
    (sites:Seed→Finset (NativeSite M.val))(R:ℕ)(s:Seed)
    (hSites:(sites s).card≤4):
    (actualOriginalFixedStencilProjectedHalo432 sites R s).card≤4*(2*R+1)^4:=by
  classical
  unfold actualOriginalFixedStencilProjectedHalo432
  calc
    _≤∑x∈sites s,(actualSiteBall R x).card:=Finset.card_biUnion_le
    _≤∑_x∈sites s,(2*R+1)^4:=Finset.sum_le_sum (fun x _=>ballCard R x)
    _≤_:=by rw [Finset.sum_const,nsmul_eq_mul];exact Nat.mul_le_mul_right _ hSites

theorem actualOriginalFixedStencilMembershipCard432 {Test Seed:Type*}
    (L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(cutN:Paper.Lattice N)
    (sites:Seed→Finset (NativeSite M.val))(R:ℕ)(owner:Test→Seed)
    (stencil:Test→Finset (ActualMidStoredLink432 N))(t:Test)
    (hSites:(sites (owner t)).card≤4)
    (hParsed:∀e∈stencil t,∃x∈sites (owner t),
      nativeSupDist x (actualOwnerMIDRootProjection432 (M:=M) L cutN e)≤R):
    (stencil t).card≤16*L^4*(2*R+1)^4:=by
  classical
  have hCover:∀e∈stencil t,
      actualOwnerMIDRootProjection432 (M:=M) L cutN e∈
      actualOriginalFixedStencilProjectedHalo432 sites R (owner t):=by
    intro e he
    obtain ⟨x,hx,hd⟩:=hParsed e he
    exact Finset.mem_biUnion.mpr ⟨x,hx,distInBall R x _ hd⟩
  have hc:=actualOwnerMIDRootSupportCard432 L hL hNM cutN (stencil t) _ hCover
  exact hc.trans ((Nat.mul_le_mul_left _
    (actualOriginalFixedStencilProjectedHaloCard432 sites R (owner t) hSites)).trans_eq (by ring))

/-- Same actual original C, same order, with fixed K supplied by
actual per-test root radius and physical seed-site cardinal. -/
theorem actualOriginalFixedRadiusStencilConductance432
    {Test Seed:Type*}[DecidableEq Seed]
    (L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(cutN:Paper.Lattice N)
    (sites:Seed→Finset (NativeSite M.val))(R:ℕ)(owner:Test→Seed)
    (T:Finset Test)(S:Finset Seed)(stencil:Test→Finset (ActualMidStoredLink432 N))
    (J:ℕ)(hOwner:∀t∈T,owner t∈S)
    (hCount:∀s∈S,(T.filter fun t=>owner t=s).card≤J)
    (hSites:∀s∈S,(sites s).card≤4)
    (hParsed:∀t∈T,∀e∈stencil t,∃x∈sites (owner t),
      nativeSupDist x (actualOwnerMIDRootProjection432 (M:=M) L cutN e)≤R)
    (X:Paper.GaugeField N)(UfineStar:Paper.GaugeField (N*2)){k:ℕ}
    (order:(actualMidChangedRegionGraph432
      (actualOriginalMIDDeclaredStencilUnion432 T stencil)).ConnectedComponent≃Fin k):
    ∑r:Fin k,actualSelectedRegionConductance432 X UfineStar
        (actualOriginalMIDDeclaredStencilUnion432 T stencil) order r≤
      32*(L:ℝ)^4*((2*R+1:ℕ):ℝ)^4*(J:ℝ)*(S.card:ℝ):=by
  have hc:=actualOriginalFixedStencilConductanceCard432 T S owner stencil
    (16*L^4*(2*R+1)^4) J
    (fun t ht=>actualOriginalFixedStencilMembershipCard432 L hL hNM cutN sites R owner stencil t
      (hSites (owner t) (hOwner t ht)) (hParsed t ht))
    hOwner hCount X UfineStar order
  convert hc using 1 <;> push_cast <;> ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOriginalFixedRadiusStencilConductance432
