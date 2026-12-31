import OriginalActualChosenOwnerRootMass851
import Mathlib.Tactic

/-! Original positive rare-seed root reserve after e^lambda scaling
of actual chosen flagged owners. The complete typed seed geometry
has already been counted; one true seed in each owner pays its
owner-level rescaling. -/
namespace XuGap.ActualTypedSeedBall851
open ActualFiniteSU2OverlapU01 ActualGeneratedSeedGeometry851
 ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
 ActualSeedOwnerCardinality851 NativeSchwartz
open scoped BigOperators
noncomputable section

theorem actualSeedGeometricRareReserve (A D a:ℝ)(hA0:0≤A)(ha:0≤a)
    (hD:2*D^2≤Real.exp (a/2))(hA:2*A≤Real.exp (a/2)):
    D^2*Real.exp (-a)<1 ∧
      A*Real.exp (-a)/(1-D^2*Real.exp (-a))≤Real.exp (-(a/2)):=by
  have he:Real.exp (a/2)*Real.exp (-a)=Real.exp (-(a/2)):=by
    rw [←Real.exp_add]
    congr 1
    ring
  have hd:=mul_le_mul_of_nonneg_right hD (Real.exp_nonneg (-a))
  rw [mul_assoc,he] at hd
  have hhalf:Real.exp (-(a/2))≤1:=Real.exp_le_one_iff.mpr (by linarith)
  have hsmall:D^2*Real.exp (-a)≤1/2:=by linarith
  have hpos:0<1-D^2*Real.exp (-a):=by linarith
  have hnum:=mul_le_mul_of_nonneg_right hA (Real.exp_nonneg (-a))
  rw [mul_assoc,he] at hnum
  refine ⟨by linarith,?_⟩
  calc
    _≤2*A*Real.exp (-a):=by
      apply (div_le_iff₀ hpos).mpr
      have hn:0≤2*A*Real.exp (-a):=by positivity
      nlinarith only [hsmall,hn]
    _≤_:=by simpa [mul_assoc] using hnum

variable {n m:ℕ}[NeZero n][NeZero m]
local instance :PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable {L:ℕ}{Sf:Finset (StoredFace (n:=n))}{Sn:Finset (ActualFiniteSU2OverlapU01.Link m)}
    {Bad:Finset (ActualFiniteSU2OverlapU01.Site m)}{r:ℝ}

theorem actualChosenRescaledRootMass (hL:0<L)(hn:n=L*m)(hr:0≤r)
    (O:Finset (ChosenOwner L Sf Sn Bad r))(x:NativeSite m)
    (hx:∀owner∈O,∃z:owner,x∈originalFullSeedHalo851 (chosenIncidence L Sf Sn Bad) r z.val)
    (a lam:ℝ)(hlam:0≤lam)(ha:0≤a-lam)
    (hD:2*(seedBoundNat L (1000*r+4):ℝ)^2≤Real.exp ((a-lam)/2))
    (hA:2*(seedBoundNat L (500*r+2):ℝ)≤Real.exp ((a-lam)/2)):
    (∑owner∈O,Real.exp lam*Real.exp (-a*(nativeOwnerCount (chosenIncidence L Sf Sn Bad) r owner:ℝ)))
      ≤Real.exp (-(a-lam)/2):=by
  classical
  let q:=Real.exp (-(a-lam))
  have hq:0≤q:=Real.exp_nonneg _
  have hreserve:=actualSeedGeometricRareReserve (seedBoundNat L (500*r+2)) (seedBoundNat L (1000*r+4))
      (a-lam) (Nat.cast_nonneg _) ha hD hA
  have hprice(owner:ChosenOwner L Sf Sn Bad r):
      Real.exp lam*Real.exp (-a*(nativeOwnerCount (chosenIncidence L Sf Sn Bad) r owner:ℝ))
        ≤q^(nativeOwnerCount (chosenIncidence L Sf Sn Bad) r owner):=by
    letI:Fintype owner:=Fintype.ofFinite owner
    letI:Nonempty owner:=owner.connected_toSimpleGraph.nonempty
    have hp:0<nativeOwnerCount (chosenIncidence L Sf Sn Bad) r owner:=by
      rw [actualChosenOwnerNativeCount owner,actualChosenOwnerImageCard owner]
      exact Fintype.card_pos
    unfold q
    rw [←Real.exp_add,←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hle:1≤(nativeOwnerCount (chosenIncidence L Sf Sn Bad) r owner:ℝ):=by exact_mod_cast hp
    nlinarith only [mul_nonneg hlam (sub_nonneg.mpr hle)]
  calc
    _≤∑owner∈O,q^(nativeOwnerCount (chosenIncidence L Sf Sn Bad) r owner):=
      Finset.sum_le_sum (fun owner _=>hprice owner)
    _≤(seedBoundNat L (500*r+2):ℝ)*q/(1-(seedBoundNat L (1000*r+4):ℝ)^2*q):=
      actualChosenOwnerRootMass hL hn hr O x hx q hq hreserve.1
    _≤_:=by simpa only [neg_div] using hreserve.2

end
end XuGap.ActualTypedSeedBall851
#print axioms XuGap.ActualTypedSeedBall851.actualSeedGeometricRareReserve
#print axioms XuGap.ActualTypedSeedBall851.actualChosenRescaledRootMass
