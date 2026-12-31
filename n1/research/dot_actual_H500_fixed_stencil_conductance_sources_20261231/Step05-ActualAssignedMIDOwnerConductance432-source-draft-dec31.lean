import Step05ActualSelectedRegionConductancePartition432
import ActualOwnerOrdinaryChildFiber432
import OriginalActualNativeFaceSelectorBall851
import Mathlib.Tactic

/-! Literal selected original H500 owner support cardinal on the true
MID stored-link root projection. The actual stencil-to-owner inclusion
is supplied by original selected changed-region builder, not derived
from a generic numerical zero or a changed component definition. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.Reindex
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualColumnCountertermReentry851
open XuGap.NativeSchwartz XuGap.ActualNativeFaceSelectorBall851
open XuGap.ActualNativeOwnerFineCount851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

def actualOwnerMIDRootProjection432 (L:ℕ)(cutN:Paper.Lattice N)
    (e:ActualMidStoredLink432 N):NativeSite M.val:=
  nativeCenteredParent (m:=M.val) L ((siteEquiv N cutN).symm e.1)

/-- True physical MID root fiber L^4 times four stored directions.
The two hard fine halves are reads of this link, not additional roots. -/
theorem actualOwnerMIDRootSupportCard432 (L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
    (cutN:Paper.Lattice N)(C:Finset (ActualMidStoredLink432 N))
    (Halo:Finset (NativeSite M.val))
    (hCover:∀e∈C,actualOwnerMIDRootProjection432 (M:=M) L cutN e∈Halo):
    C.card≤4*L^4*Halo.card:=by
  classical
  let F:=Σ y:Halo,actualChildFiber (n:=N.val) L y.1×Fin 4
  let enc: C→F:=fun e=>
    ⟨⟨actualOwnerMIDRootProjection432 (M:=M) L cutN e.1,hCover e.1 e.2⟩,
      ⟨(siteEquiv N cutN).symm e.1.1,rfl⟩,e.1.2⟩
  have hinj:Function.Injective enc:=by
    intro a b h
    apply Subtype.ext
    have hh:=congrArg (fun v:F=>(siteEquiv N cutN v.2.1.1,v.2.2)) h
    simpa [enc] using hh
  have hcard:=Fintype.card_le_of_injective enc hinj
  have hF:Fintype.card F=4*L^4*Halo.card:=by
    unfold F
    rw [Fintype.card_sigma]
    simp only [Fintype.card_prod,actualChildFiberCard L hL hNM,Fintype.card_fin,Finset.sum_const,
      Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
    ring
  rw [hF,Fintype.card_coe] at hcard
  exact hcard

theorem actualOriginalH500SeedHaloCard432 {Seed:Type*}
    (sites:Seed→Finset (NativeSite M.val))(b:ℕ)(s:Seed)
    (hSites:(sites s).card≤4):
    (originalFullSeedHalo851 sites (b:ℝ) s).card≤4*(1000*b+1)^4:=by
  classical
  let U:Finset (NativeSite M.val):=(sites s).biUnion (actualSiteBall (500*b))
  have hinc:originalFullSeedHalo851 sites (b:ℝ) s⊆U:=by
    intro x hx
    unfold originalFullSeedHalo851 at hx
    obtain ⟨y,hy,hxy⟩:=(Finset.mem_filter.mp hx).2
    have hdist:nativeSupDist y x≤500*b:=by
      change (nativeSupDist x y:ℝ)≤500*(b:ℝ) at hxy
      rw [nativeSupSymm x y] at hxy
      exact_mod_cast hxy
    exact Finset.mem_biUnion.mpr ⟨y,hy,distInBall _ _ _ hdist⟩
  calc
    _≤U.card:=Finset.card_le_card hinc
    _≤∑y∈sites s,(actualSiteBall (500*b) y).card:=Finset.card_biUnion_le
    _≤∑y∈sites s,(1000*b+1)^4:=Finset.sum_le_sum
      (fun y _=>(ballCard (500*b) y).trans_eq (by congr 1;omega))
    _≤_:=by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ hSites

theorem actualOriginalH500SeedUnionCard432 {Seed:Type*}
    (sites:Seed→Finset (NativeSite M.val))(b:ℕ)(S:Finset Seed)
    (hSites:∀s∈S,(sites s).card≤4):
    (S.biUnion (originalFullSeedHalo851 sites (b:ℝ))).card≤4*(1000*b+1)^4*S.card:=by
  classical
  calc
    _≤∑s∈S,(originalFullSeedHalo851 sites (b:ℝ) s).card:=Finset.card_biUnion_le
    _≤∑s∈S,4*(1000*b+1)^4:=Finset.sum_le_sum
      (fun s hs=>actualOriginalH500SeedHaloCard432 sites b s (hSites s hs))
    _=_:=by rw [Finset.sum_const,nsmul_eq_mul];ring

theorem actualAssignedMIDOwnerCard432 {Seed:Type*}
    (L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(cutN:Paper.Lattice N)
    (C:Finset (ActualMidStoredLink432 N))(sites:Seed→Finset (NativeSite M.val))
    (b:ℕ)(S:Finset Seed)(hSites:∀s∈S,(sites s).card≤4)
    (hAssigned:∀e∈C,
      actualOwnerMIDRootProjection432 (M:=M) L cutN e ∈
      S.biUnion (originalFullSeedHalo851 sites (b:ℝ))):
    C.card≤16*L^4*(1000*b+1)^4*S.card:=by
  have h:=actualOwnerMIDRootSupportCard432 L hL hNM cutN C _ hAssigned
  exact h.trans ((Nat.mul_le_mul_left _ (actualOriginalH500SeedUnionCard432 sites b S hSites)).trans_eq (by ring))

theorem actualAssignedMIDOwnerConductance432 {Seed:Type*}{k:ℕ}
    (L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(cutN:Paper.Lattice N)
    (X:Paper.GaugeField N)(UfineStar:Paper.GaugeField (N*2))
    (C:Finset (ActualMidStoredLink432 N))
    (order:(actualMidChangedRegionGraph432 C).ConnectedComponent≃Fin k)
    (sites:Seed→Finset (NativeSite M.val))(b:ℕ)(S:Finset Seed)
    (hSites:∀s∈S,(sites s).card≤4)
    (hAssigned:∀e∈C,actualOwnerMIDRootProjection432 (M:=M) L cutN e∈
      S.biUnion (originalFullSeedHalo851 sites (b:ℝ))):
    ∑j:Fin k,actualSelectedRegionConductance432 X UfineStar C order j≤
      32*(L:ℝ)^4*((1000*b+1:ℕ):ℝ)^4*(S.card:ℝ):=by
  apply (actualSelectedRegionConductanceTotalLe432 X UfineStar C order).trans
  have hc:=actualAssignedMIDOwnerCard432 L hL hNM cutN C sites b S hSites hAssigned
  have hc' : (C.card:ℝ)≤(16:ℝ)*(L:ℝ)^4*((1000*b+1:ℕ):ℝ)^4*(S.card:ℝ):=by exact_mod_cast hc
  exact (mul_le_mul_of_nonneg_left hc' (by norm_num)).trans_eq (by ring)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualAssignedMIDOwnerConductance432
