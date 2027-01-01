import OriginalActualChosenSeedSector851
import OriginalActualInnerOwnerRefinement851
import OriginalActualNativeH2OwnerJoin851
import OriginalActualNativeOwnerFineCount851
import Mathlib.Tactic

/-! Literal original generated typed seeds with projected incident
vertices/edge endpoints and native periodic sup metric. Fine parent is
the TRUE centered cell quotient, not floor(x/L) without center shift.
The generated seed count belongs to the original chosen profiles. -/
namespace XuGap.ActualGeneratedSeedGeometry851
open ActualPhysicalRowPriceBinding851 ActualChosenSeedSector851
 ActualInnerOwnerRefinement851 ActualNativeH2OwnerJoin851 ActualNativeOwnerFineCount851
open ActualFiniteSU2OverlapU01
open scoped BigOperators
noncomputable section

abbrev NativeSite (n:ℕ):=ActualNativeFaceSelectorBall851.Site n
variable {n m:ℕ}[NeZero n][NeZero m]

theorem nativeSupSelf (x:NativeSite m):ActualNativeFaceSelectorBall851.nativeSupDist x x=0:=by
  classical
  have h:ActualNativeFaceSelectorBall851.nativeSupDist x x≤0:=by
    apply Nat.find_min' (ActualNativeFaceSelectorBall851.existsRadius x x)
    refine ⟨fun _=>0,?_,?_⟩
    · funext i; simp [ActualNativeFaceSelectorBall851.torusShift]
    · intro i; simp
  exact Nat.eq_zero_of_le_zero h

@[reducible] def nativeCoarseMetric (m:ℕ)[NeZero m]:PseudoMetricSpace (NativeSite m) where
  dist x y:=ActualNativeFaceSelectorBall851.nativeSupDist x y
  dist_self x:=by rw [nativeSupSelf]; norm_num
  dist_comm x y:=by exact_mod_cast nativeSupSymm x y
  dist_triangle x y z:=by exact_mod_cast nativeSupTriangle x y z

local instance (m:ℕ)[NeZero m]:PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m

def toNativeSite (x:ActualFiniteSU2OverlapU01.Site m):NativeSite m:=
  fun μ=>((coord x μ).val:ZMod m)

/-- Literal centered cell parent (odd L, n=L*m in the physical fit).
ZMod handles a wrap after adding the half-cell shift. -/
def nativeCenteredParent (L:ℕ)(x:ActualFiniteSU2OverlapU01.Site n):NativeSite m:=
  fun μ=>(((coord x μ).val+(L-1)/2)/L:ℕ)

omit [NeZero n] [NeZero m] in
theorem nativeCenteredParentVal (L:ℕ)(x:ActualFiniteSU2OverlapU01.Site n)(μ:Fin 4):
    (nativeCenteredParent (m:=m) L x μ).val=(((coord x μ).val+(L-1)/2)/L)%m:=by
  simp [nativeCenteredParent,ZMod.val_natCast]

variable {F B C K Flag:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
 [DecidableEq F][DecidableEq B][DecidableEq C][DecidableEq Flag]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

def physicalFineIncident (L:ℕ)(p:F):Finset (NativeSite m):=
  {nativeCenteredParent L (X.fx p),nativeCenteredParent L (advance (X.fx p) (X.fμ p)),
   nativeCenteredParent L (advance (X.fx p) (X.fν p)),
   nativeCenteredParent L (advance (advance (X.fx p) (X.fμ p)) (X.fν p))}

def physicalNoiseIncident (b:B):Finset (NativeSite m):=
  {toNativeSite (X.bond b).1,toNativeSite (advance (X.bond b).1 (X.bond b).2)}

def generatedSeedSites (L:ℕ)(flag:Flag→NativeSite m)(Sf:Finset F)(Sn:Finset B)(Bad:Finset Flag)
    (s:actualChosenSeeds Sf Sn Bad):Finset (NativeSite m):=
  Sum.elim (physicalFineIncident X L) (Sum.elim (physicalNoiseIncident X) (fun f=>{flag f})) s.val

def generatedSeedAnchor (L:ℕ)(flag:Flag→NativeSite m)(Sf:Finset F)(Sn:Finset B)(Bad:Finset Flag)
    (s:actualChosenSeeds Sf Sn Bad):NativeSite m:=
  Sum.elim (fun p=>nativeCenteredParent L (X.fx p))
     (Sum.elim (fun b=>toNativeSite (X.bond b).1) flag) s.val

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq F] [DecidableEq B] [DecidableEq C] [DecidableEq Flag] in
theorem actualGeneratedSeedAnchorMem (L:ℕ)(flag:Flag→NativeSite m)(Sf:Finset F)(Sn:Finset B)(Bad:Finset Flag)
    (s:actualChosenSeeds Sf Sn Bad):
    generatedSeedAnchor X L flag Sf Sn Bad s∈generatedSeedSites X L flag Sf Sn Bad s:=by
  unfold generatedSeedAnchor generatedSeedSites
  cases s.val with
  | inl p=> simp [physicalFineIncident]
  | inr q=>
    cases q with
    | inl b=> simp [physicalNoiseIncident]
    | inr f=> simp

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq F] [DecidableEq B] [DecidableEq C] [DecidableEq Flag] in
theorem actualGeneratedSeedInnerMask (L:ℕ)(flag:Flag→NativeSite m)(Sf:Finset F)(Sn:Finset B)(Bad:Finset Flag)
    (r:ℝ)(hr:0≤r)(s:actualChosenSeeds Sf Sn Bad):
    actualInnerMask (generatedSeedSites X L flag Sf Sn Bad) r
      (actualInnerOwner (generatedSeedSites X L flag Sf Sn Bad) r s)
      (generatedSeedAnchor X L flag Sf Sn Bad s)=true:=by
  apply (actualInnerMaskMem _ _ _ _).mpr
  exact ⟨s,rfl,generatedSeedAnchor X L flag Sf Sn Bad s,actualGeneratedSeedAnchorMem X L flag Sf Sn Bad s,
    by rw [dist_self]; positivity⟩

end
end XuGap.ActualGeneratedSeedGeometry851
#print axioms XuGap.ActualGeneratedSeedGeometry851.nativeSupSelf
#print axioms XuGap.ActualGeneratedSeedGeometry851.nativeCenteredParentVal
#print axioms XuGap.ActualGeneratedSeedGeometry851.actualGeneratedSeedAnchorMem
#print axioms XuGap.ActualGeneratedSeedGeometry851.actualGeneratedSeedInnerMask
