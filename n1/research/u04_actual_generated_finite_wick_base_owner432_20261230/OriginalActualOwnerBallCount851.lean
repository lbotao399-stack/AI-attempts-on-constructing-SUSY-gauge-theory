import OriginalActualGeneratedSeedGeometry851
import OriginalActualSeedOwnerCardinality851
import Mathlib.Tactic

/-! Literal per-owner ancillary physical roster count. Every chosen
seed has ≤4 incident coarse vertices, one owner fiber. All physical
coarse sites are in its genuine union of native balls. Fine links
and determinant color slots count through the exact centered digit,
and shared predictor likelihood tag is one frame/one oriented bond. -/
namespace XuGap.ActualOwnerAncillaryCount851
open ActualGeneratedSeedGeometry851 ActualNativeFaceSelectorBall851
 ActualSeedOwnerCardinality851 ActualPhysicalRowPriceBinding851
 ActualChosenSeedSector851 NativeSchwartz
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance (m:ℕ)[NeZero m]:PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m

variable {F B C K Flag:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
 [DecidableEq F][DecidableEq B][DecidableEq C][DecidableEq Flag]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

variable {Seed:Type}[Fintype Seed]

def actualOwnerBallUnion (sites:Seed→Finset (NativeSite m))(r:ℝ)
    (C0:originalFullSeedComponent851 sites r)(b:ℕ):Finset (NativeSite m):=
  (nativeOwnerSeeds sites r C0).biUnion (fun s=>(sites s).biUnion (actualSiteBall b))

theorem actualOwnerBallUnionCount (sites:Seed→Finset (NativeSite m))(r:ℝ)
    (C0:originalFullSeedComponent851 sites r)(b Ninc:ℕ)
    (hi:∀ s,(sites s).card≤Ninc):
    (actualOwnerBallUnion sites r C0 b).card≤Ninc*(2*b+1)^4*nativeOwnerCount sites r C0:=by
  classical
  unfold actualOwnerBallUnion nativeOwnerCount
  refine Finset.card_biUnion_le.trans ?_
  calc
    _≤∑ s∈nativeOwnerSeeds sites r C0,Ninc*(2*b+1)^4:=by
      apply Finset.sum_le_sum
      intro s _
      refine Finset.card_biUnion_le.trans ?_
      calc
        _≤∑ _y∈sites s,(2*b+1)^4:=Finset.sum_le_sum (fun y _=>ballCard b y)
        _≤_:=by simp only [Finset.sum_const,nsmul_eq_mul]; exact Nat.mul_le_mul_right _ (hi s)
    _=_:=by simp [Finset.sum_const,mul_comm]

/- One site frame plus four actual bond-tag positions, not paths through
those tags. -/
omit [NeZero m] in
theorem actualPhysicalLikelihoodRosterCount (S:Finset (NativeSite m))
    (A:Finset (NativeSite m×Option (Fin 4)))(hA:∀ q∈A,q.1∈S):
    A.card≤5*S.card:=by
  classical
  have hsub:A⊆S.product (Finset.univ:Finset (Option (Fin 4))) := fun q hq=>
    Finset.mem_product.mpr ⟨hA q hq,Finset.mem_univ _⟩
  calc
    _≤(S.product (Finset.univ:Finset (Option (Fin 4)))).card:=Finset.card_le_card hsub
    _=_:=by simp [Finset.card_product,mul_comm]

end
end XuGap.ActualOwnerAncillaryCount851
#print axioms XuGap.ActualOwnerAncillaryCount851.actualOwnerBallUnionCount
#print axioms XuGap.ActualOwnerAncillaryCount851.actualPhysicalLikelihoodRosterCount
