import ActualHistoricalPreparedShortLiftMassJan02

/-! Numerical mass of the literal previous grouped E
prepared short opposite-charge pairs. One canonical basis per
actual particle/hole pair; actual tie lifts pay only their
unit total weight. The signed kernel is then averaged once
over the actual first site. No additional q triangles. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualExteriorCoefficientRead851
open XuGap.ActualNativeCanonicalLiftPath851
open OriginalActualThreeListArgumentMatrices948
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{Q E K Mark PriorRead:Type}
  [DecidableEq E][DecidableEq K][Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Basis" => Finset (SignedSlot (Slot N.val))
local notation "Key" => E⊕K
local notation "Pair" => Slot N.val×Slot N.val
variable (P:Config N.val→ActualOldEmittedPhysicalRoleSource432
  (N:=N)(Q:=Q)(E:=E)(K:=K)(Mark:=Mark)(Read:=PriorRead))
local notation "flat" => (fun (_:Link N.val)=>(1:SU2))
local notation "opp" p=>actualHistoricalOppositePhysicalBasisJan02 p.1 p.2

/-- Opposite particle/hole slot pairs map injectively to original
canonical bases. The full preceding coefficientwise sum can
therefore dominate the pair sum without a factorial or volume. -/
theorem actualHistoricalOppositePhysicalBasisSumLeJan02
    (v:Basis→ℝ)(hv:∀A,0≤v A):
    (∑p:Pair,v (opp p))≤∑A:Basis,v A:=by
  classical
  calc
    _=∑A∈(Finset.univ:Finset Pair).image
      (fun p=>opp p),v A:=by
      symm
      apply Finset.sum_image
      intro p _ q _ he
      exact actualHistoricalOppositePhysicalBasisInjectiveJan02 he
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun A _ _=>hv A)

variable (cover:E→ℕ)(anchor:E→Site N.val)
variable (far:Site N.val→Basis→ℝ)(cap:Key→Finset Mark→Basis→ℝ)
variable (rho b h:ℝ)(L:ℕ)
local notation "labels" => actualHistoricalPreparedELabelsJan02 P
local notation "R" => actualHistoricalPreparedRegularIdentityJan02 P cover
local notation "c" e p=>actualOldPreparedParticleHoleCoefficient432 (R.value e) p.1 p.2

/-- The exact original SHORT cohort cut uses the final
complete previous cover. No claim that numerical coefficient
zero chooses any structural pair or tie. -/
def actualHistoricalPreparedShortPairMassJan02(e:E)(p:Pair):ℝ:=
  if (cover e)^3<L then
    actualHistoricalShortPairLiftMassJan02 rho p.1.1 p.2.1 (c e p)
  else 0

/-- True geometry receipts for a numerical nonzero actual
old pair of a genuinely short label. Such a pair must have its
two literal physical sites in that old complete support. The
original shortest signed centered lift then obeys both bounds;
ties retain their actual separate labels. -/
theorem actualHistoricalPreparedShortEWeightedAtBoundJan02(e:E)
    (hrho:0≤rho)(hb:0≤b)(hh:0≤h)
    (hRate:rho≤1/(8*(2*b+1)))
    (hfar:∀A,0≤far (anchor e) A)
    (hc:∀A,0≤cap (.inl e) ∅ A)
    (hCap:∀A,actualHistoricalPointGroupedPriceJan02 P flat (.inl e) ∅ A≤cap (.inl e) ∅ A)
    (hGeom:∀p:Pair,(cover e)^3<L→c e p≠0→
      ∀t:ActualOldShortTieChoice432 p.1.1 p.2.1,
       actualHistoricalLiftL1Jan02 (actualOldShortCenteredLift432 p.1.1 p.2.1 t)
          ≤8*far (anchor e) (opp p)∧
       actualHistoricalLiftL1Jan02 (actualOldShortCenteredLift432 p.1.1 p.2.1 t)
          ≤4*(cover e:ℝ)*(2*b+1)):
    (∑p:Pair,h^2*actualHistoricalPreparedShortPairMassJan02 P cover rho L e p)≤
      64*actualHistoricalEWeightedPriorAtJan02 cap anchor (fun e=>(cover e:ℝ)) far h ∅ e:=by
  classical
  let v:Basis→ℝ:=fun A=>h^A.card*(1+far (anchor e) A)^2*cap (.inl e) ∅ A
  have hv:∀A,0≤v A:=fun A=>
    mul_nonneg (mul_nonneg (pow_nonneg hh _) (sq_nonneg _)) (hc A)
  have hpair:∀p:Pair,h^2*actualHistoricalPreparedShortPairMassJan02 P cover rho L e p≤
      (64*Real.exp (cover e:ℝ))*v (opp p):=by
    intro p
    unfold actualHistoricalPreparedShortPairMassJan02
    split
    · next hs=>
      by_cases hz:c e p=0
      · rw [hz]
        have hm:actualHistoricalShortPairLiftMassJan02 rho p.1.1 p.2.1 0=0:=by
          simp [actualHistoricalShortPairLiftMassJan02]
        rw [hm,mul_zero]
        exact mul_nonneg (by positivity) (hv _)
      · have hW:∀t:ActualOldShortTieChoice432 p.1.1 p.2.1,
           actualHistoricalLiftWeightJan02 rho
             (actualOldShortCenteredLift432 p.1.1 p.2.1 t)≤
             64*(1+far (anchor e) (opp p))^2*Real.exp (cover e:ℝ):=by
          intro t
          have hG:=hGeom p hs hz t
          exact actualHistoricalLiftWeightFromCoverJan02 rho _ _ b _ hrho
            (hfar _) (by positivity) hb hRate hG.1 hG.2
        have hMass:=actualHistoricalShortPairLiftMassLeJan02 rho _
          p.1.1 p.2.1 (c e p) (by positivity) hW
        have hCoeff:‖c e p‖≤cap (.inl e) ∅ (opp p):=
          (actualHistoricalPreparedPairNormJan02 P cover e p.1 p.2).le.trans (hCap _)
        calc
          _≤h^2*(64*(1+far (anchor e) (opp p))^2*
                Real.exp (cover e:ℝ)*‖c e p‖):=
            mul_le_mul_of_nonneg_left hMass (sq_nonneg _)
          _≤h^2*(64*(1+far (anchor e) (opp p))^2*
                Real.exp (cover e:ℝ)*cap (.inl e) ∅ (opp p)):=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hCoeff (by positivity)) (sq_nonneg _)
          _=_:=by
            unfold v
            rw [actualHistoricalOppositePhysicalBasisCardJan02]
            ring
    · simp only [mul_zero]
      exact mul_nonneg (by positivity) (hv _)
  calc
    _≤∑p:Pair,(64*Real.exp (cover e:ℝ))*v (opp p):=
      Finset.sum_le_sum (fun p _=>hpair p)
    _=(64*Real.exp (cover e:ℝ))*∑p:Pair,v (opp p):=by rw [Finset.mul_sum]
    _≤(64*Real.exp (cover e:ℝ))*∑A:Basis,v A:=
      mul_le_mul_of_nonneg_left (actualHistoricalOppositePhysicalBasisSumLeJan02 v hv) (by positivity)
    _=_:=by
      unfold v actualHistoricalEWeightedPriorAtJan02
      ring

/-- The absolute expansion of the actual prepared signed
flat kernel's one-site average, summing each old physical
opposite-charge pair and each genuine tie exactly once.
It is an upper bound for the weighted entry sum of the
actual unprojected kernel by its literal finite triangle;
projection and two canceled moments are the next step. -/
def actualHistoricalPreparedShortAverageMassJan02:ℝ:=
  (Fintype.card (Site N.val):ℝ)⁻¹*
    ∑e∈labels,∑p:Pair,h^2*actualHistoricalPreparedShortPairMassJan02 P cover rho L e p

theorem actualHistoricalPreparedShortAverageMassBoundJan02(eta:ℝ)
    (hrho:0≤rho)(hb:0≤b)(hh:0≤h)
    (hRate:rho≤1/(8*(2*b+1)))
    (hfar:∀e A,0≤far (anchor e) A)
    (hc:∀e A,0≤cap (.inl e) ∅ A)
    (hCap:∀e A,actualHistoricalPointGroupedPriceJan02 P flat (.inl e) ∅ A≤cap (.inl e) ∅ A)
    (hGeom:∀e (p:Pair),(cover e)^3<L→c e p≠0→
      ∀t:ActualOldShortTieChoice432 p.1.1 p.2.1,
       actualHistoricalLiftL1Jan02 (actualOldShortCenteredLift432 p.1.1 p.2.1 t)
          ≤8*far (anchor e) (opp p)∧
       actualHistoricalLiftL1Jan02 (actualOldShortCenteredLift432 p.1.1 p.2.1 t)
          ≤4*(cover e:ℝ)*(2*b+1))
    (hEta:∀r:Site N.val,
      actualHistoricalEAnchorNormJan02 cap anchor labels r (fun e=>(cover e:ℝ)) far h ∅≤eta):
    actualHistoricalPreparedShortAverageMassJan02 P cover rho h L≤64*eta:=by
  classical
  let w:=actualHistoricalEWeightedPriorAtJan02 cap anchor (fun e=>(cover e:ℝ)) far h ∅
  have hTotal:(∑e∈labels,w e)≤(Fintype.card (Site N.val):ℝ)*eta:=
    actualHistoricalEAnchorTotalBoundJan02 cap anchor labels (fun e=>(cover e:ℝ)) far h ∅ eta hEta
  have hN:(Fintype.card (Site N.val):ℝ)≠0:=by
    exact_mod_cast (Fintype.card_pos (α:=Site N.val)).ne'
  unfold actualHistoricalPreparedShortAverageMassJan02
  calc
    _≤(Fintype.card (Site N.val):ℝ)⁻¹*∑e∈labels,64*w e:=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro e _
      exact actualHistoricalPreparedShortEWeightedAtBoundJan02 P cover anchor far cap rho b h L e
        hrho hb hh hRate (hfar e) (hc e) (hCap e) (hGeom e)
    _=(Fintype.card (Site N.val):ℝ)⁻¹*64*(∑e∈labels,w e):=by rw [←Finset.mul_sum];ring
    _≤(Fintype.card (Site N.val):ℝ)⁻¹*64*((Fintype.card (Site N.val):ℝ)*eta):=
      mul_le_mul_of_nonneg_left hTotal (by positivity)
    _=_:=by field_simp <;> ring

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualHistoricalOppositePhysicalBasisSumLeJan02
#print axioms Step17Source.Occupied.Marked.actualHistoricalPreparedShortEWeightedAtBoundJan02
