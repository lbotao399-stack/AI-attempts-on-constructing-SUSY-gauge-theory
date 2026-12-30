import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import XuGap.ActualU03TypedSeedRoster948
import OriginalShortFullIncidentMandatoryFrozenOwner851
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Tactic
import XuGap.Sprint19FiniteColumns
import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import XuGap.OriginalMarkedSelectedCovariance944
import XuGap.OriginalSelectedCovarianceBudget944
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import XuGap.ActualNativeRepairBadFacePrice948
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Group.Arithmetic


/-! Literal shortest signed sup-distance on native physical torus.
No identification with the older taxicab torusNatDist. This binds the
full incident metric owner generator to original native padded halos. -/
noncomputable section
namespace XuGap.NativeSchwartz
open scoped BigOperators
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualU03NativeConnectedCoverCard948 XuGap.ActualNativeRepairProjectedPadding948
open XuGap.ActualU03TypedSeedRoster948
variable {n : ℕ} [NeZero n]

theorem nativeSupRadiusExists851 (x y : Site n) :
    ∃ b : ℕ, ∃ r:Index,torusShift n x r=y ∧ ∀ i, |r i|≤(b:ℤ) := by
  obtain ⟨r,hr⟩:=torusShift_onto n x y
  refine ⟨indexNatLength r,r,hr,?_⟩
  intro i
  have h : (r i).natAbs ≤ indexNatLength r := by
    unfold indexNatLength
    exact Finset.single_le_sum (fun j _=>Nat.zero_le ((r j).natAbs)) (Finset.mem_univ i)
  rw [← Int.natCast_natAbs]
  exact_mod_cast h

def nativeSupDist851 (x y:Site n):ℕ := by
  classical
  exact Nat.find (nativeSupRadiusExists851 x y)

theorem nativeSupDistSpec851 (x y:Site n) :
    ∃ r:Index,torusShift n x r=y ∧ ∀ i, |r i|≤(nativeSupDist851 x y:ℤ) := by
  classical
  unfold nativeSupDist851
  exact Nat.find_spec (nativeSupRadiusExists851 x y)

theorem nativeSupDistLe851 (x y:Site n) (b:ℕ) (r:Index)
    (hr:torusShift n x r=y) (hb:∀ i,|r i|≤(b:ℤ)) : nativeSupDist851 x y≤b := by
  classical
  unfold nativeSupDist851
  exact Nat.find_min' (nativeSupRadiusExists851 x y) ⟨r,hr,hb⟩

theorem nativeSupDistSelf851 (x:Site n):nativeSupDist851 x x=0 :=
  Nat.eq_zero_of_le_zero (nativeSupDistLe851 x x 0 0 (torusShift_zero n x) (fun i=>by simp))

theorem nativeSupDistReverseLe851 (x y:Site n):nativeSupDist851 y x≤nativeSupDist851 x y := by
  obtain ⟨r,hr,hb⟩:=nativeSupDistSpec851 x y
  apply nativeSupDistLe851 y x _ (-r)
  · rw [←hr,torusShift_add,add_neg_cancel,torusShift_zero]
  · intro i; simpa using hb i

theorem nativeSupDistSymm851 (x y:Site n):nativeSupDist851 x y=nativeSupDist851 y x :=
  Nat.le_antisymm (nativeSupDistReverseLe851 y x) (nativeSupDistReverseLe851 x y)

theorem nativeSupDistTriangle851 (x y z:Site n):nativeSupDist851 x z≤nativeSupDist851 x y+nativeSupDist851 y z:=by
  obtain ⟨r,hr,hbr⟩:=nativeSupDistSpec851 x y
  obtain ⟨s,hs,hbs⟩:=nativeSupDistSpec851 y z
  apply nativeSupDistLe851 x z _ (r+s)
  · rw [←torusShift_add,hr,hs]
  · intro i
    change |r i+s i|≤((nativeSupDist851 x y+nativeSupDist851 y z:ℕ):ℤ)
    rw [Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (hbr i) (hbs i))

theorem nativeSupDistZero851 (x y:Site n)(hz:nativeSupDist851 x y=0):x=y:=by
  obtain ⟨r,hr,hb⟩:=nativeSupDistSpec851 x y
  have hzero:r=0:=by
    funext i
    have hh:=hb i
    rw [hz,Nat.cast_zero] at hh
    exact abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
  rw [hzero,torusShift_zero] at hr
  exact hr

/-- A concrete metric on the original native Site n, not an assumed metric
whose balls might differ from the actual signed native read lists. -/
def actualNativeSupMetric851 : MetricSpace (Site n) where
  dist x y := nativeSupDist851 x y
  dist_self x := by exact_mod_cast nativeSupDistSelf851 x
  dist_comm x y := by exact_mod_cast nativeSupDistSymm851 x y
  dist_triangle x y z := by exact_mod_cast nativeSupDistTriangle851 x y z
  eq_of_dist_eq_zero := by intro x y h; exact nativeSupDistZero851 x y (by exact_mod_cast h)

theorem nativeSupDistBall851 (x y:Site n)(b:ℕ):nativeSupDist851 x y≤b ↔ y∈actualSiteBall b x := by
  constructor
  · intro h
    obtain ⟨r,hr,hb⟩:=nativeSupDistSpec851 x y
    rw [←hr]
    exact actual_ball_of_lift b x r (fun i=>(hb i).trans (by exact_mod_cast h))
  · intro h
    obtain ⟨r,hr,hb⟩:=actual_lift_of_ball b x y h
    exact nativeSupDistLe851 x y b r hr hb

/-- Full native physical seed endpoint halo equals the generalized
metric halo, on the actual original b-ratio and all true sites. -/
theorem actualNativeFullIncidentHalo851 {L : ℕ} [NeZero (L*n)]
    (b : ℕ) (s:TypedSeed L n) :
    letI : MetricSpace (Site n) := actualNativeSupMetric851
    originalFullSeedHalo851 (seedSites (L:=L) (n:=n)) (b:ℝ) s=seedHalo b s := by
  classical
  letI : MetricSpace (Site n) := actualNativeSupMetric851
  ext x
  simp only [originalFullSeedHalo851,Finset.mem_filter,Finset.mem_univ,true_and,
    seedHalo,padded,Finset.mem_biUnion]
  apply exists_congr
  intro y
  apply and_congr_right
  intro hy
  change ((nativeSupDist851 x y:ℕ):ℝ)≤500*(b:ℝ) ↔ x∈actualSiteBall (500*b) y
  have h : ((nativeSupDist851 x y:ℕ):ℝ)≤500*(b:ℝ) ↔ nativeSupDist851 x y≤500*b := by exact_mod_cast Iff.rfl
  rw [h,nativeSupDistSymm851 x y,nativeSupDistBall851]

#print axioms nativeSupDistSpec851
#print axioms nativeSupDistTriangle851
#print axioms nativeSupDistZero851
#print axioms nativeSupDistBall851
#print axioms actualNativeFullIncidentHalo851
end XuGap.NativeSchwartz
end


/-! Literal November (10.3) and (10.18) geometry on original positive
fine links, real three-component Lie coordinates. Windows use doubled
physical midpoints, not projected-cell or ordinary site distance. The
entire selected affine row set is supplied before window compression. -/
noncomputable section
namespace XuGap.NativeSchwartz
open scoped BigOperators
open Finset XuGap.Sprint19
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualU03NativeConnectedCoverCard948 XuGap.ActualNativeRepairProjectedPadding948
open XuGap.ActualStationaryAPOriginalSite948 XuGap.ActualU03TypedSeedRoster948
open XuGap.ActualFiniteSU2OverlapU01 (Link advance)
variable {L n : ℕ} [NeZero n] [NeZero (L*n)]

abbrev NativeSelectedFineLink851 := Link (L*n)
abbrev NativeSelectedFineCoord851 := Link (L*n) × Fin 3

def nativeSelectedSeedSites851 (S : Finset (TypedSeed L n)) : Finset (Site n) :=
  S.biUnion seedSites

def nativeSelectedFineEndpointParents851 (e : Link (L*n)) : Site n × Site n :=
  (physicalCell (L:=L) (n:=n) (originalSite e.1),
   physicalCell (L:=L) (n:=n) (originalSite (advance e.1 e.2)))

def nativeSelectedActiveLinks851 (r:ℕ) (S:Finset (TypedSeed L n))
    (tree:Finset (Link (L*n))) : Finset (Link (L*n)) := by
  classical
  let bad := padded (10*r) (nativeSelectedSeedSites851 S)
  exact univ.filter fun e => e ∉ tree ∧
    (nativeSelectedFineEndpointParents851 e).1 ∉ bad ∧
    (nativeSelectedFineEndpointParents851 e).2 ∉ bad

def nativeSelectedFrozenLinks851 (r:ℕ) (S:Finset (TypedSeed L n))
    (tree:Finset (Link (L*n))) : Finset (Link (L*n)) := by
  classical
  let bad := padded (10*r) (nativeSelectedSeedSites851 S)
  exact univ.filter fun e => e ∉ tree ∧
    ((nativeSelectedFineEndpointParents851 e).1 ∈ bad ∨
     (nativeSelectedFineEndpointParents851 e).2 ∈ bad)

theorem nativeSelectedFineLinkPartition851 (r:ℕ) (S:Finset (TypedSeed L n))
    (tree:Finset (Link (L*n))) :
    (nativeSelectedActiveLinks851 r S tree ∪ nativeSelectedFrozenLinks851 r S tree =
      univ \ tree) ∧
    Disjoint (nativeSelectedActiveLinks851 r S tree) (nativeSelectedFrozenLinks851 r S tree) := by
  classical
  constructor
  · ext e
    simp only [nativeSelectedActiveLinks851,nativeSelectedFrozenLinks851,mem_union,mem_filter,
      mem_univ,true_and,mem_sdiff]
    tauto
  · apply Finset.disjoint_left.mpr
    intro e ha hf
    simp only [nativeSelectedActiveLinks851,nativeSelectedFrozenLinks851,mem_filter,
      mem_univ,true_and] at ha hf
    exact hf.2.elim ha.2.1 ha.2.2

/-- Physical midpoint in integer coordinates on the doubled fine
torus: 2*x plus the genuine positive coordinate direction. -/
def nativeSelectedMidpoint851 (e:Link (L*n)) : Site (2*(L*n)) :=
  fun i => ((2*(originalSite e.1 i).val + (if i=e.2 then 1 else 0):ℕ):ZMod (2*(L*n)))

def nativeSelectedMidpointWindowLinks851 (r:ℕ) (e:Link (L*n)) :
    Finset (Link (L*n)) := by
  classical
  exact univ.filter fun f => nativeSelectedMidpoint851 f ∈
    actualSiteBall ((L*r)/10) (nativeSelectedMidpoint851 e)

/- Exact signed-lift version of the primary midpoint window:
distance in coarse units is doubled-fine sup distance divided by 2L,
so r/20 is equivalent to each 10|u_i|≤Lr. -/
omit [NeZero n] in
theorem nativeSelectedMidpointWindowCriterion851 (r:ℕ) (e f:Link (L*n)) :
    f ∈ nativeSelectedMidpointWindowLinks851 r e ↔
    ∃ u:Index, torusShift (2*(L*n)) (nativeSelectedMidpoint851 e) u =
      nativeSelectedMidpoint851 f ∧ ∀ i,10*|u i|≤((L*r:ℕ):ℤ) := by
  classical
  simp only [nativeSelectedMidpointWindowLinks851,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    obtain ⟨u,hu,hb⟩:=actual_lift_of_ball ((L*r)/10) _ _ h
    refine ⟨u,hu,?_⟩
    intro i
    have hh:=hb i
    omega
  · rintro ⟨u,hu,hb⟩
    rw [←hu]
    apply actual_ball_of_lift
    intro i
    have hh:=hb i
    omega

def nativeSelectedActiveCoords851 (r:ℕ) (S:Finset (TypedSeed L n))
    (tree:Finset (Link (L*n))) : Finset (Link (L*n) × Fin 3) := by
  classical
  exact univ.filter fun i => i.1 ∈ nativeSelectedActiveLinks851 r S tree

def nativeSelectedMidpointWindowCoords851 (r:ℕ) (i:Link (L*n)×Fin 3) :
    Finset (Link (L*n) × Fin 3) := by
  classical
  exact univ.filter fun j => j.1 ∈ nativeSelectedMidpointWindowLinks851 r i.1

/-- Concrete original physical active-coordinate centered window family.
The patch contains EVERY native link/color in the actual midpoint ball,
including inactive coordinates with identity completion. -/
def nativeActualSelectedWindows851 (r:ℕ) (S:Finset (TypedSeed L n))
    (tree:Finset (Link (L*n))) :
    Windows {i // i∈nativeSelectedActiveCoords851 r S tree} (Link (L*n)×Fin 3) := by
  classical
  refine ⟨⟨Subtype.val,Subtype.val_injective⟩,nativeSelectedActiveCoords851 r S tree,
    fun i=>nativeSelectedMidpointWindowCoords851 r i.val,?_,?_⟩
  · intro i
    simp only [nativeSelectedMidpointWindowCoords851,nativeSelectedMidpointWindowLinks851,
      mem_filter,mem_univ,true_and]
    exact actual_ball_self _ _
  · intro i
    exact i.property

variable {Row : Type*} [Fintype Row]
def nativeSelectedAffineRowIndices851 (r:ℕ) (S:Finset (TypedSeed L n))
    (tree:Finset (Link (L*n))) (potential:Row→Finset (Link (L*n))) : Finset Row := by
  classical
  let active:=nativeSelectedActiveLinks851 r S tree
  exact univ.filter fun q => ¬Disjoint (potential q) active

/-- Actual row selected by its complete POTENTIAL set before evaluating
the numerical coefficients; currently zero coefficients do not erase
an otherwise selected row. -/
theorem nativeSelectedAffineRowCriterion851 (r:ℕ) (S:Finset (TypedSeed L n))
    (tree:Finset (Link (L*n))) (potential:Row→Finset (Link (L*n))) (q:Row) :
    q∈nativeSelectedAffineRowIndices851 r S tree potential ↔
    ∃ e∈potential q,e∈nativeSelectedActiveLinks851 r S tree := by
  classical
  simp only [nativeSelectedAffineRowIndices851,mem_filter,mem_univ,true_and]
  rw [Finset.disjoint_left]
  push_neg
  rfl

def nativeSelectedAffineRows851 (r:ℕ) (S:Finset (TypedSeed L n))
    (tree:Finset (Link (L*n))) (potential:Row→Finset (Link (L*n)))
    (coeff : Row→(Link (L*n)×Fin 3)→ℝ) (offset : Row→ℝ) :
    Rows (Link (L*n)×Fin 3) {q // q∈nativeSelectedAffineRowIndices851 r S tree potential} :=
  ⟨fun q=>coeff q.val,fun q=>offset q.val⟩

#print axioms nativeSelectedFineLinkPartition851
#print axioms nativeSelectedMidpointWindowCriterion851
#print axioms nativeActualSelectedWindows851
#print axioms nativeSelectedAffineRowCriterion851
end XuGap.NativeSchwartz
end


/-! Use literal original positive links and three real SU(2) Lie
coordinates. The selected Gaussian covariance restriction and
deduplicated physical tail blocks now have their native embeddings,
rather than arbitrary unrelated index maps. -/
noncomputable section
namespace XuGap.NativeSchwartz
open XuGap.ActualFiniteSU2OverlapU01

abbrev OriginalPhysicalGaugeCoordinate851 (n : ℕ) := Link n × Fin 3

/-- The actual used local positive-link blocks, all three color
coordinates retained by the prescribed marginal. -/
abbrev OriginalUsedGaugeCoordinate851 {n : ℕ} (I : Finset (Link n)) :=
  {b : Link n // b ∈ I} × Fin 3

def originalUsedGaugeCoordinateInclusion851 {n : ℕ} (I : Finset (Link n)) :
    OriginalUsedGaugeCoordinate851 I ↪ OriginalPhysicalGaugeCoordinate851 n where
  toFun z := (z.1.val,z.2)
  inj' := by
    intro a b h
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst h
    · exact congrArg (fun z : OriginalPhysicalGaugeCoordinate851 n => z.2) h

/-- The actual distinct physical representative keys R are already
included among the full genuine selected used-link blocks I. -/
def originalUsedGaugeTailInclusion851 {n : ℕ} (I R : Finset (Link n))
    (hRI : R ⊆ I) :
    ({b : Link n // b ∈ R} × Fin 3) ↪ OriginalUsedGaugeCoordinate851 I where
  toFun z := (⟨z.1.val,hRI z.1.property⟩,z.2)
  inj' := by
    intro a b h
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg (fun z => z.1.val) h
    · exact congrArg (fun z : OriginalUsedGaugeCoordinate851 I => z.2) h

theorem originalUsedGaugeTailCoordinatePhysical851 {n : ℕ}
    (I R : Finset (Link n)) (hRI : R ⊆ I)
    (b : {b : Link n // b ∈ R}) (c : Fin 3) :
    originalUsedGaugeCoordinateInclusion851 I
        (originalUsedGaugeTailInclusion851 I R hRI (b,c)) = (b.val,c) := rfl

theorem originalUsedGaugeCoordinateCard851 {n : ℕ} (I : Finset (Link n)) :
    Fintype.card (OriginalUsedGaugeCoordinate851 I) = I.card * 3 := by
  simp [OriginalUsedGaugeCoordinate851]

theorem originalUsedGaugeTailBlocksCard851 {n : ℕ} (R : Finset (Link n)) :
    Fintype.card {b : Link n // b ∈ R} = R.card := by
  simp

#print axioms originalUsedGaugeCoordinateInclusion851
#print axioms originalUsedGaugeTailInclusion851
#print axioms originalUsedGaugeTailCoordinatePhysical851
#print axioms originalUsedGaugeCoordinateCard851
#print axioms originalUsedGaugeTailBlocksCard851

end XuGap.NativeSchwartz
end


/-! The literal two-component fine row and one noise row of (10.15).
The physical derivative/transport/vector data remain the original
supplied current fields; numerical scalar rows are now constructed
rather than an arbitrary L and f. -/
noncomputable section
namespace XuGap.NativeSchwartz
open scoped BigOperators
open Finset XuGap.Sprint19
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualNativeRepairBadFacePrice948
open XuGap.ActualU03TypedSeedRoster948
open XuGap.ActualFiniteSU2OverlapU01 (Link)
variable {L n : ℕ} [NeZero n] [NeZero (L*n)]
variable {Channel : Type} [Fintype Channel]

abbrev nativeAffineParent851 (Channel : Type) (L n:ℕ) :=
  Channel × (FlagFace (L*n) ⊕ NoiseBond n)

abbrev nativeAffineScalarRow851 (Channel : Type) (L n:ℕ) :=
  Channel × ((FlagFace (L*n) × Fin 2 × Fin 3) ⊕ (NoiseBond n × Fin 3))

def nativeAffineScalarParent851 (row:nativeAffineScalarRow851 Channel L n) :
    nativeAffineParent851 Channel L n :=
  (row.1, match row.2 with
    | .inl fine => .inl fine.1
    | .inr noise => .inr noise.1)

/-- Exact physical derivative / transport / copied-row inputs of
(10.15), in one common positive-link color frame. -/
structure NativeActualAffinePrimitives851 (Channel : Type) (L n : ℕ) where
  channelAmplitude : Channel→ℝ
  fineAmplitude : Channel→ℝ
  noiseAmplitude : Channel→ℝ
  curv : Channel→FlagFace (L*n)→Fin 3→ℝ
  dCurv : Channel→FlagFace (L*n)→Fin 3→(Link (L*n)×Fin 3)→ℝ
  ell : Channel→FlagFace (L*n)→Fin 3→FlagFace (L*n)→Fin 3→ℝ
  v0 : Channel→FlagFace (L*n)→Fin 3→ℝ
  v1 : Channel→FlagFace (L*n)→Fin 3→ℝ
  noiseCurv : Channel→NoiseBond n→Fin 3→ℝ
  dPredictor : Channel→NoiseBond n→Fin 3→(Link (L*n)×Fin 3)→ℝ
  z : Channel→NoiseBond n→Fin 3→ℝ

def nativeActualAffineCoeff851 (P:NativeActualAffinePrimitives851 Channel L n)
    (row:nativeAffineScalarRow851 Channel L n) (i:Link (L*n)×Fin 3) : ℝ :=
  P.channelAmplitude row.1 * match row.2 with
  | .inl fine =>
    if fine.2.1=0 then P.fineAmplitude row.1 * P.dCurv row.1 fine.1 fine.2.2 i
    else ∑ qp:FlagFace (L*n),∑ c:Fin 3,
      P.ell row.1 fine.1 fine.2.2 qp c * P.dCurv row.1 qp c i
  | .inr noise => -(P.noiseAmplitude row.1 * P.dPredictor row.1 noise.1 noise.2 i)

def nativeActualAffineRawOffset851 (P:NativeActualAffinePrimitives851 Channel L n)
    (row:nativeAffineScalarRow851 Channel L n) : ℝ :=
  P.channelAmplitude row.1 * match row.2 with
  | .inl fine =>
    if fine.2.1=0 then P.fineAmplitude row.1 * P.curv row.1 fine.1 fine.2.2
      - P.v0 row.1 fine.1 fine.2.2
    else (∑ qp:FlagFace (L*n),∑ c:Fin 3,
      P.ell row.1 fine.1 fine.2.2 qp c * P.curv row.1 qp c) -
      P.v1 row.1 fine.1 fine.2.2
  | .inr noise => P.noiseAmplitude row.1 * P.noiseCurv row.1 noise.1 noise.2 -
    P.z row.1 noise.1 noise.2

def nativeActualAffineFrozenOffset851 (P:NativeActualAffinePrimitives851 Channel L n)
    (r:ℕ) (S:Finset (TypedSeed L n)) (tree:Finset (Link (L*n)))
    (aF:(Link (L*n)×Fin 3)→ℝ) (row:nativeAffineScalarRow851 Channel L n) : ℝ := by
  classical
  exact nativeActualAffineRawOffset851 P row +
    ∑ i:Link (L*n)×Fin 3, if i.1∈nativeSelectedFrozenLinks851 r S tree
      then nativeActualAffineCoeff851 P row i * aF i else 0

def nativeActualAffineSelectedRows851
    (P:NativeActualAffinePrimitives851 Channel L n)
    (r:ℕ) (S:Finset (TypedSeed L n)) (tree:Finset (Link (L*n)))
    (potential:nativeAffineParent851 Channel L n→Finset (Link (L*n)))
    (aF:(Link (L*n)×Fin 3)→ℝ) :=
  nativeSelectedAffineRows851 r S tree (fun row=>potential (nativeAffineScalarParent851 row))
    (nativeActualAffineCoeff851 P) (nativeActualAffineFrozenOffset851 P r S tree aF)

/- At this selected native geometry the frozen-offset rule is exactly
the raw row applied to active values, actual held a_F, and zero tree
increments. The whole fine vector pair shares one parent potential. -/
omit [Fintype Channel] in
theorem nativeActualAffineActiveFrozenRead851
    (P:NativeActualAffinePrimitives851 Channel L n)
    (r:ℕ) (S:Finset (TypedSeed L n)) (tree:Finset (Link (L*n)))
    (a aF:(Link (L*n)×Fin 3)→ℝ) (row:nativeAffineScalarRow851 Channel L n) :
    (∑ i:Link (L*n)×Fin 3, if i.1∈nativeSelectedActiveLinks851 r S tree
      then nativeActualAffineCoeff851 P row i * a i else 0) +
      nativeActualAffineFrozenOffset851 P r S tree aF row =
      nativeActualAffineRawOffset851 P row +
        ∑ i:Link (L*n)×Fin 3, nativeActualAffineCoeff851 P row i *
          (if i.1∈nativeSelectedActiveLinks851 r S tree then a i
           else if i.1∈nativeSelectedFrozenLinks851 r S tree then aF i else 0) := by
  classical
  unfold nativeActualAffineFrozenOffset851
  rw [←add_assoc,add_comm _ (nativeActualAffineRawOffset851 P row),add_assoc,
    ←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h:i.1∈nativeSelectedActiveLinks851 r S tree
  · have hf : i.1∉nativeSelectedFrozenLinks851 r S tree := by
      intro hF
      exact (Finset.disjoint_left.mp
        (nativeSelectedFineLinkPartition851 r S tree).2) h hF
    simp [h,hf]
  · by_cases hf:i.1∈nativeSelectedFrozenLinks851 r S tree <;> simp [h,hf]

#print axioms nativeActualAffineActiveFrozenRead851
end XuGap.NativeSchwartz
end


/-! Actual physical selected-coordinate subtype. Distinct physical
vector keys, each with all Lie-coordinate slots, embed into the used
Gaussian list. Ordered ratio endpoints count repeats by position. -/
noncomputable section
namespace XuGap.NativeSchwartz
open scoped BigOperators
open Finset
variable {Link Color γ : Type*} [DecidableEq Link] [DecidableEq Color]
    [Fintype Link] [Fintype Color] [Fintype γ]

def originalActualVectorRepresentativeEmbedding851
    (used : Finset (Link×Color)) (tailKeys : Finset Link)
    (hused : ∀ l∈tailKeys,∀ c:Color,(l,c)∈used) :
    ({l // l∈tailKeys} × Color) ↪ {i // i∈used} where
  toFun lc := ⟨(lc.1.val,lc.2),hused lc.1.val lc.1.property lc.2⟩
  inj' := by
    intro x y h
    have h' : (x.1.val,x.2)=(y.1.val,y.2) := congrArg Subtype.val h
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst h')
    · exact congrArg (fun z : Link × Color => z.2) h'

/-- Ordered endpoint occurrences are not deduplicated, even if two
of them refer to the same physical link. -/
def originalActualOrderedRatioDiagonal851
    (used : Finset (Link×Color)) (n : γ→ℕ)
    (endpoint : ∀ g:γ,Fin (n g)→Link)
    (g:γ) (i : {i // i∈used}) : ℝ :=
    ∑ j:Fin (n g),if i.val.1=endpoint g j then 1 else 0

omit [DecidableEq Color] [Fintype Link] [Fintype Color] [Fintype γ] in
theorem originalActualOrderedRatioDiagonalNonneg851
    (used : Finset (Link×Color)) (n : γ→ℕ)
    (endpoint : ∀ g:γ,Fin (n g)→Link)
    (g:γ) (i : {i // i∈used}) :
    0≤originalActualOrderedRatioDiagonal851 used n endpoint g i := by
  unfold originalActualOrderedRatioDiagonal851
  exact Finset.sum_nonneg fun j _=>by split <;> simp

/- The actual total endpoint-coordinate count pays only the number of
ordered endpoints times the physical vector dimension. No full marginal
dimension enters this bound. -/
omit [DecidableEq Color] [Fintype γ] in
theorem originalActualOrderedRatioDiagonalTotal851
    (used : Finset (Link×Color)) (n : γ→ℕ)
    (endpoint : ∀ g:γ,Fin (n g)→Link) (g:γ) :
    (∑ i:{i // i∈used},originalActualOrderedRatioDiagonal851 used n endpoint g i) ≤
      (n g:ℝ)*(Fintype.card Color:ℝ) := by
  classical
  change (∑ i∈used.attach,∑ j:Fin (n g),if i.val.1=endpoint g j then (1:ℝ) else 0) ≤ _
  rw [Finset.sum_attach used (fun i : Link × Color => ∑ j:Fin (n g), if i.1=endpoint g j then (1:ℝ) else 0)]
  calc
    _ ≤ ∑ i:Link×Color,∑ j:Fin (n g),if i.1=endpoint g j then (1:ℝ) else 0 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro i _ _
      exact Finset.sum_nonneg fun j _=>by split <;> simp
    _ = ∑ j:Fin (n g), (Fintype.card Color:ℝ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Fintype.sum_prod_type]
      calc
        _ = ∑ l:Link, if l=endpoint g j then (Fintype.card Color:ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro l _
          by_cases hl:l=endpoint g j <;> simp [hl]
        _ = _ := by simp
    _ = _ := by simp

/- The diagonal tilt hypothesis reduces to the actual endpoint hit
sum at a particular physical link, counting original occurrence
positions. Same quantity for every fixed real color component. -/
omit [DecidableEq Color] [Fintype Link] [Fintype Color] in
theorem originalActualOrderedRatioDiagonalHit851
    (used : Finset (Link×Color)) (n : γ→ℕ)
    (endpoint : ∀ g:γ,Fin (n g)→Link) (weight:γ→ℝ)
    (i : {i // i∈used}) :
    (∑ g,originalActualOrderedRatioDiagonal851 used n endpoint g i * weight g) =
       ∑ g,∑ j:Fin (n g),if i.val.1=endpoint g j then weight g else 0 := by
  apply Finset.sum_congr rfl
  intro g _
  unfold originalActualOrderedRatioDiagonal851
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp_all

omit [DecidableEq Color] [Fintype Link] [Fintype Color] in
theorem originalActualOrderedRatioDiagonalSmall851
    (used : Finset (Link×Color)) (n : γ→ℕ)
    (endpoint : ∀ g:γ,Fin (n g)→Link) (weight:γ→ℝ)
    (bound:ℝ)
    (h : ∀ l:Link,16*(∑ g,∑ j:Fin (n g),if l=endpoint g j then weight g else 0)≤bound)
    (i:{i // i∈used}) :
    16*(∑ g,originalActualOrderedRatioDiagonal851 used n endpoint g i*weight g)≤bound := by
  rw [originalActualOrderedRatioDiagonalHit851]
  exact h i.val.1

#print axioms originalActualVectorRepresentativeEmbedding851
#print axioms originalActualOrderedRatioDiagonalNonneg851
#print axioms originalActualOrderedRatioDiagonalTotal851
#print axioms originalActualOrderedRatioDiagonalHit851
#print axioms originalActualOrderedRatioDiagonalSmall851
end XuGap.NativeSchwartz
end


/-! Literal original real comparison and complex scalar precision on
the SAME actual selected covariance. No separate hQ/hC assumption. -/
noncomputable section
namespace XuGap.NativeSchwartz
open Matrix XuGap
open scoped Matrix BigOperators
variable {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]

def originalComplexSelectedPrecision851 (C : Matrix ι ι ℝ) (y : ℝ)
    (e : κ↪ι) : Matrix κ κ ℝ :=
  (y • C.submatrix e e)⁻¹

def originalRealSelectedCovariance851 (C:Matrix ι ι ℝ) (y a0:ℝ)
    (e:κ↪ι) : Matrix κ κ ℝ :=
  (y/a0) • C.submatrix e e

/-- The actual normalized complex marginal with precision βQ has the
actual real comparison Csel=(y/Reβ) C[I,I], not a fresh inverse. -/
theorem originalActualSelectedPrecisionBinding851
    (C : Matrix ι ι ℝ) {K y a0 : ℝ}
    (hC:C.PosDef)(hcap:(K • (1:Matrix ι ι ℝ)-C).PosSemidef)
    (hy:0<y)(ha:0<a0)(e:κ↪ι) :
    let Q:=originalComplexSelectedPrecision851 C y e
    let D:=originalRealSelectedCovariance851 C y a0 e
    Q.PosDef ∧ ((a0 • Q)*D=1) ∧ (((y/a0)*K) • (1:Matrix κ κ ℝ)-D).PosSemidef := by
  intro Q D
  have hSel : (C.submatrix (e : κ→ι) (e : κ→ι)).PosDef := XuGap.originalSelectedCovariancePD944 (ι:=ι) (κ:=κ) C hC e
  have hScaled : (y • C.submatrix e e).PosDef :=
    originalPositiveCovarianceScale944 hSel hy
  have hQ : Q.PosDef := hScaled.inv
  have hQmul : Q*(y • C.submatrix e e)=1 :=
    Matrix.nonsing_inv_mul _ (hScaled.det_pos.ne'.isUnit)
  have hD : (((y/a0)*K) • (1:Matrix κ κ ℝ)-D).PosSemidef :=
    (originalSelectedRealCovariance944 C hC hcap hy ha e).2.1
  refine ⟨hQ,?_,hD⟩
  have hscalar : a0*(y/a0)=y := by
    field_simp [ha.ne']
  change (a0 • Q)*((y/a0) • C.submatrix e e)=1
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, hscalar]
  rw [←mul_smul_comm,hQmul]

/-- The SAME symmetrized literal window columns supply the full original
covariance floor/cap through their true A*R-I defect before selecting the
used physical coordinates. There is no assumed C positivity or cap. -/
theorem originalActualWindowSelectedPrecisionBinding851
    (A R : Matrix ι ι ℝ) (hA:A.PosDef)
    {k K B η y a0 : ℝ} (hk:0<k) (hB:0≤B) (he:0≤η) (hs:B*η≤k/2)
    (hlo:(A⁻¹-k • (1:Matrix ι ι ℝ)).PosSemidef)
    (hhi:(K • (1:Matrix ι ι ℝ)-A⁻¹).PosSemidef)
    (hBr:∀ i,∑ j,|A⁻¹ i j|≤B) (hBc:∀ j,∑ i,|A⁻¹ i j|≤B)
    (hEr:∀ i,∑ j,|(A*R-1) i j|≤η) (hEc:∀ j,∑ i,|(A*R-1) i j|≤η)
    (hy:0<y)(ha:0<a0)(e:κ↪ι) :
    let C:=(1/2:ℝ) • (R+Rᴴ)
    let Q:=originalComplexSelectedPrecision851 C y e
    let D:=originalRealSelectedCovariance851 C y a0 e
    Q.PosDef ∧ ((a0 • Q)*D=1) ∧
    (((y/a0)*(K+k/2)) • (1:Matrix κ κ ℝ)-D).PosSemidef := by
  intro C Q D
  have hc := originalActualSelectedCovarianceBudget944 A R hA hk hB he hs hlo hhi
    hBr hBc hEr hEc
  exact originalActualSelectedPrecisionBinding851 C hc.1 hc.2.2 hy ha e

#print axioms originalActualWindowSelectedPrecisionBinding851
#print axioms originalActualSelectedPrecisionBinding851
end XuGap.NativeSchwartz
end


/-! Existing original full-incident payload, restricted ONLY after an
ordered derivative placement to its genuine protecting chart. The
restriction is equality of the signed product, not a new physical test.
The actual failing occurrence must be in the original finite lists. -/
noncomputable section
namespace XuGap.NativeSchwartz
open scoped BigOperators
open Finset
variable {X Seed Label L γ ι κ χ : Type}
    [PseudoMetricSpace X] [Fintype X] [Fintype Seed]
    [Fintype Label] [DecidableEq Label] [DecidableEq L] [Fintype γ]

def originalFullSelectedOrdinaryPayload851
    (sites : Seed→Finset X) (r : ℝ) (kind : Label→OriginalShortMandatoryKind851)
    (anchors : Label→Finset X) (mandatory : Label→(ι→ℝ)→ℂ)
    (frozen : Finset L) (frozenFactor : L→(ι→ℝ)→ℂ)
    (ratio : γ→(ι→ℝ)→ℂ) (base score : (ι→ℝ)→ℂ) (z : ι→ℝ) : ℂ :=
    ((∏ l ∈ originalFullMandatoryAll851 sites r kind anchors, mandatory l z) *
      (∏ l∈frozen, frozenFactor l z)) * (∏ g, ratio g z) * base z * score z

def originalProtectedBase851 (chartOK : (ι→ℝ)→Prop)
    (base : (ι→ℝ)→ℂ) (z : ι→ℝ) : ℂ := by
  classical exact if chartOK z then base z else 0

/- On a genuinely failed selected chart, one of the actual original
mandatory/frozen/ratio/base/score factors of this derivative allocation
is zero. No value or analytic estimate is needed on that rejected chart. -/
omit [Fintype X] [DecidableEq Label] [DecidableEq L] in
theorem originalSelectedProtectedPayloadExact851
    (sites : Seed→Finset X) (r : ℝ) (kind : Label→OriginalShortMandatoryKind851)
    (anchors : Label→Finset X) (mandatory : Label→(ι→ℝ)→ℂ)
    (frozen : Finset L) (frozenFactor : L→(ι→ℝ)→ℂ)
    (ratio : γ→(ι→ℝ)→ℂ) (base score : (ι→ℝ)→ℂ)
    (chartOK : (ι→ℝ)→Prop)
    (hfail : ∀ z, ¬chartOK z →
      (∃ l∈originalFullMandatoryAll851 sites r kind anchors, mandatory l z=0) ∨
      (∃ l∈frozen,frozenFactor l z=0) ∨
      (∃ g,ratio g z=0) ∨ base z=0 ∨ score z=0)
    (z : ι→ℝ) :
    originalFullSelectedOrdinaryPayload851 sites r kind anchors mandatory frozen
      frozenFactor ratio (originalProtectedBase851 chartOK base) score z =
    originalFullSelectedOrdinaryPayload851 sites r kind anchors mandatory frozen
      frozenFactor ratio base score z := by
  classical
  by_cases h : chartOK z
  · simp [originalFullSelectedOrdinaryPayload851,originalProtectedBase851,h]
  · have hz := hfail z h
    simp only [originalFullSelectedOrdinaryPayload851,originalProtectedBase851,
      if_neg h,mul_zero,zero_mul]
    symm
    rcases hz with ⟨l,hl,hz⟩|⟨l,hl,hz⟩|⟨g,hz⟩|hz|hz
    · rw [Finset.prod_eq_zero hl hz, zero_mul,zero_mul,zero_mul,zero_mul]
    · rw [Finset.prod_eq_zero hl hz, mul_zero,zero_mul,zero_mul,zero_mul]
    · rw [Finset.prod_eq_zero (Finset.mem_univ g) hz,mul_zero,zero_mul,zero_mul]
    · rw [hz,mul_zero,zero_mul]
    · rw [hz,mul_zero]

theorem originalSelectedProtectedBaseEnvelope851
    (chartOK : (ι→ℝ)→Prop) (base : (ι→ℝ)→ℂ) {B : ℝ}
    (hB : 0≤B) (hbase : ∀ z,chartOK z→‖base z‖≤B)
    (z : ι→ℝ) : ‖originalProtectedBase851 chartOK base z‖≤B := by
  classical
  by_cases h:chartOK z
  · simpa [originalProtectedBase851,h] using hbase z h
  · simpa [originalProtectedBase851,h] using hB

/-- Genuine distinct physical representative rare support persists.
This uses the actual chartOK chart implication, not a product of
single-coordinate conditional tail estimates. -/
theorem originalSelectedProtectedRareSupport851 [Fintype κ] [Fintype χ]
    (chartOK : (ι→ℝ)→Prop) (base : (ι→ℝ)→ℂ)
    (e : κ×χ↪ι) (R : ℝ)
    (hrare : ∀ z,chartOK z → (∀ j:κ,R^2≤∑ c:χ,(z (e (j,c)))^2) ∨ base z=0)
    (z : ι→ℝ) (h : ¬ (∀ j:κ,R^2≤∑ c:χ,(z (e (j,c)))^2)) :
    originalProtectedBase851 chartOK base z=0 := by
  classical
  by_cases hp : chartOK z
  · have hz := (hrare z hp).resolve_left h
    simp [originalProtectedBase851,hp,hz]
  · simp [originalProtectedBase851,hp]

#print axioms originalSelectedProtectedPayloadExact851
#print axioms originalSelectedProtectedBaseEnvelope851
#print axioms originalSelectedProtectedRareSupport851
end XuGap.NativeSchwartz
end


/-! Literal actual selected component derivative allocation.
The ordinary base product divided by a positive polynomial is
the same signed product with that polynomial moved into its ONE
selected Gaussian score. Fixed total ordered derivative budget,
rather than the number of unstruck full occurrence labels. -/
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators
variable {L I : Type} [Fintype I]

def originalUsedGaussianPolynomial851 (z : I → ℝ) : ℝ :=
  1 + ∑ i, (z i)^2

theorem originalUsedGaussianPolynomialOneLe851 (z : I → ℝ) :
    1 ≤ originalUsedGaussianPolynomial851 z := by
  unfold originalUsedGaussianPolynomial851
  have h : 0 ≤ ∑ i, (z i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

def originalSelectedBaseScoreFactor851 (s : Finset L) (k : L → ℕ)
    (f : L → (I → ℝ) → ℂ) (z : I → ℝ) : ℂ :=
  (∏ l ∈ s, f l z) /
    (originalUsedGaussianPolynomial851 z : ℂ)^(∑ l ∈ s, k l)

def originalSelectedMovedScore851 (s : Finset L) (k : L → ℕ)
    (score : (I → ℝ) → ℂ) (z : I → ℝ) : ℂ :=
  (originalUsedGaussianPolynomial851 z : ℂ)^(∑ l ∈ s,k l) * score z

theorem originalSelectedBaseScoreMoveExact851 (s : Finset L) (k : L → ℕ)
    (f : L → (I → ℝ) → ℂ) (score : (I → ℝ) → ℂ) (z : I → ℝ) :
    originalSelectedBaseScoreFactor851 s k f z *
      originalSelectedMovedScore851 s k score z =
      (∏ l ∈ s, f l z)*score z := by
  have hp : 0 < originalUsedGaussianPolynomial851 z :=
    lt_of_lt_of_le (by norm_num) (originalUsedGaussianPolynomialOneLe851 z)
  have h : (originalUsedGaussianPolynomial851 z : ℂ)^(∑ l ∈ s,k l) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast hp.ne')
  unfold originalSelectedBaseScoreFactor851 originalSelectedMovedScore851
  field_simp [h]; ring

/-- Base pointwise envelope from the already genuine protected
factor estimates, with all their true occurrence labels. -/
theorem originalSelectedBaseScoreUniform851 (s : Finset L) (k : L → ℕ)
    (f : L → (I → ℝ) → ℂ) (B : L → ℝ) (z : I → ℝ)
    (hF : ∀ l ∈ s, ‖f l z‖ ≤ B l * (originalUsedGaussianPolynomial851 z)^(k l)) :
    ‖originalSelectedBaseScoreFactor851 s k f z‖ ≤ ∏ l ∈ s,B l := by
  let Y := originalUsedGaussianPolynomial851 z
  have hY : 0 < Y :=
    lt_of_lt_of_le (by norm_num) (originalUsedGaussianPolynomialOneLe851 z)
  have hprod : ‖∏ l ∈ s,f l z‖ ≤
      (∏ l ∈ s,B l)*Y^(∑ l ∈ s,k l) := by
    rw [norm_prod, ←Finset.prod_pow_eq_pow_sum, ←Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun _ _=>norm_nonneg _) hF
  unfold originalSelectedBaseScoreFactor851
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY]
  exact (div_le_iff₀ (pow_pos hY _)).2 hprod

/-- One TOTAL ordered external derivative allocation. An unstruck
label has zero degree automatically from k<=C*r. -/
theorem originalSelectedBaseScoreFixedDegree851 (s : Finset L) (k r : L → ℕ)
    (C R : ℕ) (hk : ∀ l ∈ s,k l ≤ C*r l)
    (hr : ∑ l ∈ s,r l ≤ R) : ∑ l ∈ s,k l ≤ C*R := by
  calc
    _ ≤ ∑ l ∈ s,C*r l := Finset.sum_le_sum hk
    _ = C*(∑ l ∈ s,r l) := by rw [Finset.mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left C hr

theorem originalSelectedMovedScoreBound851 (s : Finset L) (k : L → ℕ)
    (score : (I → ℝ) → ℂ) (z : I → ℝ) (S : ℝ) (K K0 : ℕ)
    (hS : 0 ≤ S) (hdegree : ∑ l ∈ s,k l ≤ K)
    (hscore : ‖score z‖ ≤ S*(originalUsedGaussianPolynomial851 z)^K0) :
    ‖originalSelectedMovedScore851 s k score z‖ ≤
      S*(originalUsedGaussianPolynomial851 z)^(K+K0) := by
  let Y := originalUsedGaussianPolynomial851 z
  have hY1 : 1 ≤ Y := originalUsedGaussianPolynomialOneLe851 z
  have hY : 0 < Y := lt_of_lt_of_le (by norm_num) hY1
  unfold originalSelectedMovedScore851
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hY]
  calc
    _ ≤ Y^(∑ l ∈ s,k l)*(S*Y^K0) :=
      mul_le_mul_of_nonneg_left hscore (pow_nonneg hY.le _)
    _ = S*Y^((∑ l ∈ s,k l)+K0) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hY1 (Nat.add_le_add_right hdegree _)) hS

theorem originalSelectedBaseScorePreservesZero851 (s : Finset L) (k : L → ℕ)
    (f : L → (I → ℝ) → ℂ) (z : I → ℝ)
    (hzero : (∏ l ∈ s,f l z)=0) :
    originalSelectedBaseScoreFactor851 s k f z=0 := by
  simp [originalSelectedBaseScoreFactor851,hzero]

#print axioms originalSelectedBaseScoreMoveExact851
#print axioms originalSelectedBaseScoreUniform851
#print axioms originalSelectedBaseScoreFixedDegree851
#print axioms originalSelectedMovedScoreBound851
#print axioms originalSelectedBaseScorePreservesZero851

end
end XuGap.NativeSchwartz


/-! Actual literal U01 plaquette first jets in the common i-Pauli
Lie coordinates. Every ordered path occurrence is differentiated,
including an inverse occurrence and any repeated physical link. -/
noncomputable section
namespace XuGap.NativeSchwartz
open scoped Matrix BigOperators
open Matrix XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualNativeRepairBadFacePrice948
variable {n : ℕ} [NeZero n]

structure NativePlaquetteFirstJet851 where
  val : Mat2
  deriv : Mat2

def NativePlaquetteFirstJet851.mul (a b:NativePlaquetteFirstJet851) :
    NativePlaquetteFirstJet851 :=
  ⟨a.val*b.val,a.deriv*b.val+a.val*b.deriv⟩

def nativeActualForwardLinkJet851 (V:Config n) (i:Link n×Fin 3)
    (e:Link n) : NativePlaquetteFirstJet851 :=
  ⟨fundamental (V e),if e=i.1 then colorBasis i.2*fundamental (V e) else 0⟩

def nativeActualReverseLinkJet851 (V:Config n) (i:Link n×Fin 3)
    (e:Link n) : NativePlaquetteFirstJet851 :=
  ⟨star (fundamental (V e)),
   if e=i.1 then -(star (fundamental (V e))*colorBasis i.2) else 0⟩

def nativeActualPlaquetteFirstJet851 (V:Config n) (i:Link n×Fin 3)
    (x:Site n) (μ ν:Fin 4) : NativePlaquetteFirstJet851 :=
  (((nativeActualForwardLinkJet851 V i (x,μ)).mul
    (nativeActualForwardLinkJet851 V i (advance x μ,ν))).mul
    (nativeActualReverseLinkJet851 V i (advance x ν,μ))).mul
    (nativeActualReverseLinkJet851 V i (x,ν))

theorem nativeActualPlaquetteJetValue851 (V:Config n) (i:Link n×Fin 3)
    (x:Site n) (μ ν:Fin 4) :
    (nativeActualPlaquetteFirstJet851 V i x μ ν).val=plaquette V x μ ν := rfl

/-- Exact ordered product derivative, no deduplication of positions even
at a coincident physical link. -/
theorem nativeActualPlaquetteJetOrdered851 (V:Config n) (i:Link n×Fin 3)
    (x:Site n) (μ ν:Fin 4) :
    let A:=nativeActualForwardLinkJet851 V i (x,μ)
    let B:=nativeActualForwardLinkJet851 V i (advance x μ,ν)
    let C:=nativeActualReverseLinkJet851 V i (advance x ν,μ)
    let D:=nativeActualReverseLinkJet851 V i (x,ν)
    (nativeActualPlaquetteFirstJet851 V i x μ ν).deriv =
      A.deriv*B.val*C.val*D.val +
      A.val*B.deriv*C.val*D.val +
      A.val*B.val*C.deriv*D.val +
      A.val*B.val*C.val*D.deriv := by
  dsimp [nativeActualPlaquetteFirstJet851,NativePlaquetteFirstJet851.mul]
  simp only [add_mul]

def nativeActualCurvatureSkew851 (M:Mat2) : Mat2 :=
  (1/2:ℂ) • (M-star M)

def nativeActualLieRead851 (c:Fin 3) (M:Mat2) : ℝ :=
  -(1/2:ℝ) * traceReal (colorBasis c * M)

def nativeActualCurvatureRead851 (V:Config n) (p:FlagFace n) (c:Fin 3) : ℝ :=
  nativeActualLieRead851 c (nativeActualCurvatureSkew851
    (plaquette V p.1 p.2.val.1 p.2.val.2))

def nativeActualCurvatureDerivativeRead851 (V:Config n) (p:FlagFace n)
    (c:Fin 3) (i:Link n×Fin 3) : ℝ :=
  nativeActualLieRead851 c (nativeActualCurvatureSkew851
    (nativeActualPlaquetteFirstJet851 V i p.1 p.2.val.1 p.2.val.2).deriv)

/-- The value read in the exact first-jet construction is the original
actual curvature read; genuine Lie direction coefficient is the skew
projection of its ordered derivative. -/
theorem nativeActualCurvatureJetReadValue851 (V:Config n) (p:FlagFace n)
    (c:Fin 3) (i:Link n×Fin 3) :
    nativeActualLieRead851 c (nativeActualCurvatureSkew851
      (nativeActualPlaquetteFirstJet851 V i p.1 p.2.val.1 p.2.val.2).val) =
    nativeActualCurvatureRead851 V p c := rfl

#print axioms nativeActualPlaquetteJetValue851
#print axioms nativeActualPlaquetteJetOrdered851
#print axioms nativeActualCurvatureJetReadValue851
end XuGap.NativeSchwartz
end


/-! Original full padded window columns on actual native fine
coordinates and their exact symmetrized selected covariance. -/
noncomputable section
namespace XuGap.NativeSchwartz
open scoped Matrix BigOperators
open Matrix Finset XuGap.Sprint19
open XuGap.ActualU03TypedSeedRoster948
open XuGap.ActualFiniteSU2OverlapU01 (Link)
variable {L n : ℕ} [NeZero n] [NeZero (L*n)]
variable {Row : Type*} [Fintype Row]

def actualNativePaddedWindowInverse851 (r:ℕ) (S:Finset (TypedSeed L n))
    (tree:Finset (Link (L*n))) (rows:Rows (Link (L*n)×Fin 3) Row) :
    Matrix (Link (L*n)×Fin 3) (Link (L*n)×Fin 3) ℝ := by
  classical
  let w:=nativeActualSelectedWindows851 r S tree
  exact Matrix.of fun j i =>
    if hi:i∈nativeSelectedActiveCoords851 r S tree then w.entry rows ⟨i,hi⟩ j
    else if j=i then 1 else 0

def actualNativeFullWindowCovariance851 (r:ℕ) (S:Finset (TypedSeed L n))
    (tree:Finset (Link (L*n))) (rows:Rows (Link (L*n)×Fin 3) Row) :=
  let R:=actualNativePaddedWindowInverse851 r S tree rows
  (1/2:ℝ) • (R+Rᴴ)

theorem actualNativePaddedWindowActive851 (r:ℕ) (S:Finset (TypedSeed L n))
    (tree:Finset (Link (L*n))) (rows:Rows (Link (L*n)×Fin 3) Row)
    (i:{i // i∈nativeSelectedActiveCoords851 r S tree}) (j:Link (L*n)×Fin 3) :
    actualNativePaddedWindowInverse851 r S tree rows j i.val =
      (nativeActualSelectedWindows851 r S tree).entry rows i j := by
  classical
  simp [actualNativePaddedWindowInverse851,i.property]

theorem actualNativePaddedWindowInactive851 (r:ℕ) (S:Finset (TypedSeed L n))
    (tree:Finset (Link (L*n))) (rows:Rows (Link (L*n)×Fin 3) Row)
    (i j:Link (L*n)×Fin 3) (hi:i∉nativeSelectedActiveCoords851 r S tree) :
    actualNativePaddedWindowInverse851 r S tree rows j i=(if j=i then 1 else 0) := by
  classical
  simp [actualNativePaddedWindowInverse851,hi]

theorem actualNativeWindowCovarianceRestriction851 (r:ℕ) (S:Finset (TypedSeed L n))
    (tree:Finset (Link (L*n))) (rows:Rows (Link (L*n)×Fin 3) Row) :
    (actualNativeFullWindowCovariance851 r S tree rows).submatrix
      (fun i:{i // i∈nativeSelectedActiveCoords851 r S tree}=>i.val)
      (fun i:{i // i∈nativeSelectedActiveCoords851 r S tree}=>i.val) =
      (nativeActualSelectedWindows851 r S tree).cov rows := by
  ext i j
  simp only [actualNativeFullWindowCovariance851,Matrix.submatrix_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.add_apply,Matrix.conjTranspose_apply,star_trivial,
    Windows.cov,Matrix.of_apply]
  rw [actualNativePaddedWindowActive851,actualNativePaddedWindowActive851]
  change _ = ((nativeActualSelectedWindows851 r S tree).entry rows i j.val +
    (nativeActualSelectedWindows851 r S tree).entry rows j i.val)/2
  ring

#print axioms actualNativePaddedWindowActive851
#print axioms actualNativePaddedWindowInactive851
#print axioms actualNativeWindowCovarianceRestriction851
end XuGap.NativeSchwartz
end


/-! Actual finite selected product Borel from its literal component
factors. Protected analytic charts give measurable zero extensions.
The physical branch/primitive constructions remain actual inputs. -/
noncomputable section
namespace XuGap.NativeSchwartz
open scoped BigOperators
open Finset MeasureTheory Set
variable {ι : Type} [Fintype ι]

theorem originalSelectedProtectedBaseMeasurable851
    (s:Set (ι→ℝ)) (base:(ι→ℝ)→ℂ)
    (hs:MeasurableSet s) (hbase:ContinuousOn base s) :
    Measurable (originalProtectedBase851 (fun z : ι→ℝ => z∈s) base) := by
  classical
  have h : Measurable (s.piecewise base (fun _ : ι→ℝ => (0:ℂ))) :=
    hbase.measurable_piecewise continuous_const.continuousOn hs
  simpa [originalProtectedBase851,Set.piecewise] using h

variable {X Seed Label L γ : Type}
    [PseudoMetricSpace X] [Fintype X] [Fintype Seed]
    [Fintype Label] [DecidableEq Label] [DecidableEq L] [Fintype γ]

omit [Fintype ι] [Fintype X] [DecidableEq Label] [DecidableEq L] in
theorem originalFullSelectedOrdinaryPayloadMeasurable851
    (sites : Seed→Finset X) (r : ℝ) (kind : Label→OriginalShortMandatoryKind851)
    (anchors : Label→Finset X) (mandatory : Label→(ι→ℝ)→ℂ)
    (frozen : Finset L) (frozenFactor : L→(ι→ℝ)→ℂ)
    (ratio : γ→(ι→ℝ)→ℂ) (base score : (ι→ℝ)→ℂ)
    (hmand : ∀ l∈originalFullMandatoryAll851 sites r kind anchors,Measurable (mandatory l))
    (hfrozen : ∀ l∈frozen,Measurable (frozenFactor l))
    (hratio : ∀ g,Measurable (ratio g)) (hb:Measurable base) (hs:Measurable score) :
    Measurable (originalFullSelectedOrdinaryPayload851 sites r kind anchors
      mandatory frozen frozenFactor ratio base score) := by
  classical
  have h₁ : Measurable (fun z : ι→ℝ => ∏ l ∈ originalFullMandatoryAll851 sites r kind anchors, mandatory l z) :=
    Finset.measurable_prod _ hmand
  have h₂ : Measurable (fun z : ι→ℝ => ∏ l∈frozen, frozenFactor l z) :=
    Finset.measurable_prod _ hfrozen
  have h₃ : Measurable (fun z : ι→ℝ => ∏ g:γ, ratio g z) :=
    Finset.measurable_prod _ (fun g _=>hratio g)
  simpa only [originalFullSelectedOrdinaryPayload851] using (((h₁.mul h₂).mul h₃).mul hb).mul hs

#print axioms originalSelectedProtectedBaseMeasurable851
#print axioms originalFullSelectedOrdinaryPayloadMeasurable851
end XuGap.NativeSchwartz
end


/- Source OriginalActualNativeSignedPathJet851.lean in exact earlier reviewed body -/

/-! Literal ordered positive/reverse native path derivative. The
actual physical links are not deduplicated in the product: only the
support used by the potential selector is deduplicated. -/
noncomputable section
namespace XuGap.NativeSchwartz
open scoped Matrix BigOperators
open Matrix XuGap.ActualFiniteSU2OverlapU01
variable {n : ℕ} [NeZero n]

abbrev NativeActualSignedLink851 (n : ℕ) := Link n × Bool

def nativeActualSignedLinkJet851 (V : Config n)
    (i : Link n × Fin 3) (e : NativeActualSignedLink851 n) :
    NativePlaquetteFirstJet851 :=
  if e.2 then nativeActualForwardLinkJet851 V i e.1
  else nativeActualReverseLinkJet851 V i e.1

def nativeActualOrderedPathJet851 (V : Config n) (i : Link n × Fin 3) :
    List (NativeActualSignedLink851 n) → NativePlaquetteFirstJet851
  | [] => ⟨1,0⟩
  | e :: p => (nativeActualSignedLinkJet851 V i e).mul
      (nativeActualOrderedPathJet851 V i p)

def nativeActualOrderedPathValue851 (V : Config n) :
    List (NativeActualSignedLink851 n) → Mat2
  | [] => 1
  | e::p => (if e.2 then fundamental (V e.1) else star (fundamental (V e.1))) *
      nativeActualOrderedPathValue851 V p

omit [NeZero n] in
theorem nativeActualOrderedPathJetValue851 (V : Config n)
    (i : Link n × Fin 3) (p : List (NativeActualSignedLink851 n)) :
    (nativeActualOrderedPathJet851 V i p).val = nativeActualOrderedPathValue851 V p := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    simp only [nativeActualOrderedPathJet851,nativeActualOrderedPathValue851,
      NativePlaquetteFirstJet851.mul,ih,nativeActualSignedLinkJet851]
    split <;> rfl

def nativeActualOrderedPathPotential851 (p : List (NativeActualSignedLink851 n)) :
    Finset (Link n) := (p.map Prod.fst).toFinset

omit [NeZero n] in
theorem nativeActualSignedLinkJetOutside851 (V : Config n)
    (i : Link n × Fin 3) (e : NativeActualSignedLink851 n)
    (h : e.1 ≠ i.1) :
    (nativeActualSignedLinkJet851 V i e).deriv = 0 := by
  unfold nativeActualSignedLinkJet851
  split <;> simp [nativeActualForwardLinkJet851,nativeActualReverseLinkJet851,h]

omit [NeZero n] in
theorem nativeActualOrderedPathJetOutside851 (V : Config n)
    (i : Link n × Fin 3) (p : List (NativeActualSignedLink851 n))
    (h : i.1 ∉ nativeActualOrderedPathPotential851 p) :
    (nativeActualOrderedPathJet851 V i p).deriv=0 := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    have hh : i.1 ∉ insert e.1 (nativeActualOrderedPathPotential851 p) := by
      simpa [nativeActualOrderedPathPotential851] using h
    have he : e.1 ≠ i.1 := by
      intro eq
      apply hh
      rw [←eq]
      exact Finset.mem_insert_self e.1 (nativeActualOrderedPathPotential851 p)
    have hp : i.1 ∉ nativeActualOrderedPathPotential851 p :=
      fun hp => hh (Finset.mem_insert_of_mem hp)
    simp [nativeActualOrderedPathJet851, NativePlaquetteFirstJet851.mul,
      nativeActualSignedLinkJetOutside851 V i e he,ih hp]

#print axioms nativeActualOrderedPathJetValue851
#print axioms nativeActualSignedLinkJetOutside851
#print axioms nativeActualOrderedPathJetOutside851
end XuGap.NativeSchwartz
end

/- Source OriginalActualNativePlaquettePotential851.lean in exact earlier reviewed body -/

/-! Pre-evaluation true four-edge support of the U01 plaquette,
and zero literal derivative outside those actual occurrences.
The transported row's allowed targets come from the genuine l_R
path roster, not from a numerical nonzero test. -/
noncomputable section
namespace XuGap.NativeSchwartz
open scoped BigOperators
open Finset Matrix XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualNativeRepairBadFacePrice948
variable {n : ℕ} [NeZero n]

def nativeActualPlaquettePotential851 (p:FlagFace n) : Finset (Link n) := by
  classical
  exact {(p.1,p.2.val.1),(advance p.1 p.2.val.1,p.2.val.2),
    (advance p.1 p.2.val.2,p.2.val.1),(p.1,p.2.val.2)}

theorem nativeActualCurvatureDerivativeOutside851 (V:Config n) (p:FlagFace n)
    (c:Fin 3) (i:Link n×Fin 3) (h:i.1∉nativeActualPlaquettePotential851 p) :
    nativeActualCurvatureDerivativeRead851 V p c i=0 := by
  classical
  have h1:(p.1,p.2.val.1)≠i.1:=by
    intro he; apply h; rw [←he]; simp [nativeActualPlaquettePotential851]
  have h2:(advance p.1 p.2.val.1,p.2.val.2)≠i.1:=by
    intro he; apply h; rw [←he]; simp [nativeActualPlaquettePotential851]
  have h3:(advance p.1 p.2.val.2,p.2.val.1)≠i.1:=by
    intro he; apply h; rw [←he]; simp [nativeActualPlaquettePotential851]
  have h4:(p.1,p.2.val.2)≠i.1:=by
    intro he; apply h; rw [←he]; simp [nativeActualPlaquettePotential851]
  simp [nativeActualCurvatureDerivativeRead851,nativeActualPlaquetteFirstJet851,
    NativePlaquetteFirstJet851.mul,nativeActualForwardLinkJet851,
    nativeActualReverseLinkJet851,h1,h2,h3,h4,nativeActualCurvatureSkew851,
    nativeActualLieRead851,traceReal]

def nativeActualFineParentPotential851 (p:FlagFace n)
    (possibleTargets:Finset (FlagFace n)) : Finset (Link n) :=
  nativeActualPlaquettePotential851 p ∪ possibleTargets.biUnion nativeActualPlaquettePotential851

theorem nativeActualFineParentDerivativeOutside851 (V:Config n) (p:FlagFace n)
    (possibleTargets:Finset (FlagFace n))
    (ell:FlagFace n→Fin 3→ℝ) (i:Link n×Fin 3)
    (hL:∀ p'∉possibleTargets,∀ c,ell p' c=0)
    (h:i.1∉nativeActualFineParentPotential851 p possibleTargets) :
    (∑ p':FlagFace n,∑ c:Fin 3,ell p' c * nativeActualCurvatureDerivativeRead851 V p' c i)=0 := by
  classical
  apply Finset.sum_eq_zero
  intro p' _
  apply Finset.sum_eq_zero
  intro c _
  by_cases hp:p'∈possibleTargets
  · have ho:i.1∉nativeActualPlaquettePotential851 p':=by
      intro hi
      exact h (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p',hp,hi⟩))
    rw [nativeActualCurvatureDerivativeOutside851 V p' c i ho,mul_zero]
  · rw [hL p' hp c,zero_mul]

#print axioms nativeActualCurvatureDerivativeOutside851
#print axioms nativeActualFineParentDerivativeOutside851
end XuGap.NativeSchwartz
end

/- Source OriginalActualNativePredictorExplicitTangent851.lean in exact earlier reviewed body -/

/-! Finite actual protecting-chart predictor tangent. Inputs are the
literal original pair/straight/preliminary path rosters, chosen
minimizing frame values, and first/second actual mean-zero basis
exponential derivatives. Mixed force and Hessian are now explicit finite
trace derivative sums of the original objective. Their analytic
construction and the true protecting-chart gap remain (116e source).
This module computes the same noise tangent, not a global smooth
fallback rule or arbitrary fitted Q matrix. -/
noncomputable section
namespace XuGap.NativeSchwartz
open scoped Matrix BigOperators
open Finset Matrix XuGap.ActualFiniteSU2OverlapU01
variable {n : ℕ} [NeZero n]

def NativePlaquetteFirstJet851.starD (a : NativePlaquetteFirstJet851) :
    NativePlaquetteFirstJet851 := ⟨Matrix.conjTranspose a.val,Matrix.conjTranspose a.deriv⟩

/-- For one whole genuine bond, both shared frame rosters are included
in `SiteSlot`; root is the actual common-site choice for each slot. -/
structure NativeProtectedPredictorData851D
    (SiteSlot PairSlot SampleSlot MeanCoord : Type) where
  prelim : SiteSlot → List (NativeActualSignedLink851 n)
  pairLeft : PairSlot → SiteSlot
  pairRight : PairSlot → SiteSlot
  pairPath : PairSlot → List (NativeActualSignedLink851 n)
  root : SiteSlot → SiteSlot
  u : SiteSlot → Mat2
  pairWeight : PairSlot → ℝ
  uFirst : SiteSlot → MeanCoord → Mat2
  uSecond : SiteSlot → MeanCoord → MeanCoord → Mat2
  sampleLeft : SampleSlot → SiteSlot
  sampleRight : SampleSlot → SiteSlot
  samplePath : SampleSlot → List (NativeActualSignedLink851 n)
  weight : SampleSlot → ℝ
  Q : Mat2
  radius : ℝ

variable {SiteSlot PairSlot SampleSlot MeanCoord : Type}
variable [DecidableEq MeanCoord]
variable [Fintype SiteSlot] [Fintype PairSlot] [Fintype SampleSlot] [Fintype MeanCoord]
abbrev NativePredictor851D :=
  NativeProtectedPredictorData851D (n:=n) SiteSlot PairSlot SampleSlot MeanCoord

def nativeActualPredictorPairJet851D (P:NativePredictor851D (n:=n) (SiteSlot:=SiteSlot) (PairSlot:=PairSlot) (SampleSlot:=SampleSlot) (MeanCoord:=MeanCoord))
    (V : Config n) (i : Link n×Fin 3) (p:PairSlot) :=
  ((nativeActualOrderedPathJet851 V i (P.prelim (P.pairLeft p))).mul
    (nativeActualOrderedPathJet851 V i (P.pairPath p))).mul
    ((nativeActualOrderedPathJet851 V i (P.prelim (P.pairRight p))).starD)

/-- Exact mixed source: differentiate the actual real trace objective
in one selected mean-zero basis direction and one physical link. -/
def nativeActualPredictorMixedForce851D (P:NativePredictor851D (n:=n) (SiteSlot:=SiteSlot) (PairSlot:=PairSlot) (SampleSlot:=SampleSlot) (MeanCoord:=MeanCoord))
    (p:PairSlot) (Wdot:Mat2) (a:MeanCoord) : ℝ :=
  -(P.pairWeight p/2) * traceReal
    (P.uFirst (P.pairLeft p) a * Wdot * Matrix.conjTranspose (P.u (P.pairRight p)) +
     P.u (P.pairLeft p) * Wdot * Matrix.conjTranspose (P.uFirst (P.pairRight p) a))

/-- Exact actual finite mean-zero Hessian read of the original pair
objective (uFirst/uSecond are the real exponential basis derivatives
at the already chosen protecting-chart minimizing solution). -/
def nativeActualPredictorHessian851D (P:NativePredictor851D (n:=n) (SiteSlot:=SiteSlot) (PairSlot:=PairSlot) (SampleSlot:=SampleSlot) (MeanCoord:=MeanCoord))
    (V : Config n) (i : Link n×Fin 3) : Matrix MeanCoord MeanCoord ℝ :=
  fun a b => ∑ p:PairSlot, (let W := (nativeActualPredictorPairJet851D P V i p).val;
     -(P.pairWeight p/2) * traceReal
      (P.uSecond (P.pairLeft p) a b * W * Matrix.conjTranspose (P.u (P.pairRight p)) +
       P.uFirst (P.pairLeft p) a * W * Matrix.conjTranspose (P.uFirst (P.pairRight p) b) +
       P.uFirst (P.pairLeft p) b * W * Matrix.conjTranspose (P.uFirst (P.pairRight p) a) +
       P.u (P.pairLeft p) * W * Matrix.conjTranspose (P.uSecond (P.pairRight p) a b)))

def nativeActualPredictorFrameVelocity851D (P:NativePredictor851D (n:=n) (SiteSlot:=SiteSlot) (PairSlot:=PairSlot) (SampleSlot:=SampleSlot) (MeanCoord:=MeanCoord))
    (V : Config n) (i : Link n×Fin 3) : MeanCoord→ℝ :=
  -( (nativeActualPredictorHessian851D P V i)⁻¹ *ᵥ
    (fun a => ∑ p:PairSlot, nativeActualPredictorMixedForce851D P p
      (nativeActualPredictorPairJet851D P V i p).deriv a))

def nativeActualPredictorUJet851D (P:NativePredictor851D (n:=n) (SiteSlot:=SiteSlot) (PairSlot:=PairSlot) (SampleSlot:=SampleSlot) (MeanCoord:=MeanCoord))
    (V : Config n) (i : Link n×Fin 3) (s:SiteSlot) : NativePlaquetteFirstJet851 :=
  ⟨P.u s,∑ a:MeanCoord,
    ((nativeActualPredictorFrameVelocity851D P V i a):ℂ) • P.uFirst s a⟩

def nativeActualPredictorRootedJet851D (P:NativePredictor851D (n:=n) (SiteSlot:=SiteSlot) (PairSlot:=PairSlot) (SampleSlot:=SampleSlot) (MeanCoord:=MeanCoord))
    (V : Config n) (i : Link n×Fin 3) (s:SiteSlot) :=
  (((nativeActualPredictorUJet851D P V i (P.root s)).starD).mul
    (nativeActualPredictorUJet851D P V i s)).mul
    (nativeActualOrderedPathJet851 V i (P.prelim s))

def nativeActualPredictorSampleJet851D (P:NativePredictor851D (n:=n) (SiteSlot:=SiteSlot) (PairSlot:=PairSlot) (SampleSlot:=SampleSlot) (MeanCoord:=MeanCoord))
    (V : Config n) (i : Link n×Fin 3) (q:SampleSlot) :=
  ((nativeActualPredictorRootedJet851D P V i (P.sampleLeft q)).mul
    (nativeActualOrderedPathJet851 V i (P.samplePath q))).mul
    ((nativeActualPredictorRootedJet851D P V i (P.sampleRight q)).starD)

def nativeActualPredictorMeanDerivative851D (P:NativePredictor851D (n:=n) (SiteSlot:=SiteSlot) (PairSlot:=PairSlot) (SampleSlot:=SampleSlot) (MeanCoord:=MeanCoord))
    (V : Config n) (i : Link n×Fin 3) : Mat2 :=
  ∑ q:SampleSlot, (P.weight q : ℂ) • (nativeActualPredictorSampleJet851D P V i q).deriv

/-- Literal (10.15) right-trivialized Q derivative read; Q and positive
radius are the actual normalized quaternion mean on its branch. -/
def nativeActualPredictorDerivativeRead851D (P:NativePredictor851D (n:=n) (SiteSlot:=SiteSlot) (PairSlot:=PairSlot) (SampleSlot:=SampleSlot) (MeanCoord:=MeanCoord))
    (V : Config n) (i : Link n×Fin 3) (c:Fin 3) : ℝ :=
  nativeActualLieRead851 c ((1/(P.radius:ℂ)) • nativeActualCurvatureSkew851
    (nativeActualPredictorMeanDerivative851D P V i * Matrix.conjTranspose P.Q))

def nativeActualPredictorPotential851D (P:NativePredictor851D (n:=n) (SiteSlot:=SiteSlot) (PairSlot:=PairSlot) (SampleSlot:=SampleSlot) (MeanCoord:=MeanCoord)) :
    Finset (Link n) := by
  classical
  exact (univ.biUnion fun s => nativeActualOrderedPathPotential851 (P.prelim s)) ∪
    ((univ.biUnion fun p => nativeActualOrderedPathPotential851 (P.pairPath p)) ∪
      (univ.biUnion fun q => nativeActualOrderedPathPotential851 (P.samplePath q)))

/- Exact dependency zero: if a coordinate is outside every genuine
preliminary, pair and straight path, the actual mixed-force right
side is zero, hence its shared frame tangent and final mean derivative
are zero. No omission from an evaluated zero coefficient. -/
omit [NeZero n] in
theorem nativeActualPredictorDerivativeOutside851D
    (P:NativePredictor851D (n:=n) (SiteSlot:=SiteSlot) (PairSlot:=PairSlot) (SampleSlot:=SampleSlot) (MeanCoord:=MeanCoord)) (V:Config n) (i:Link n×Fin 3) (c:Fin 3)
    (h:i.1∉nativeActualPredictorPotential851D P) :
    nativeActualPredictorDerivativeRead851D P V i c=0 := by
  classical
  have hp : ∀ s:SiteSlot,
      (nativeActualOrderedPathJet851 V i (P.prelim s)).deriv=0 := by
    intro s
    apply nativeActualOrderedPathJetOutside851
    intro hs
    exact h (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,hs⟩))
  have hf : ∀ p:PairSlot, (nativeActualOrderedPathJet851 V i (P.pairPath p)).deriv=0 := by
    intro p
    apply nativeActualOrderedPathJetOutside851
    intro hs
    exact h (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨p,Finset.mem_univ _,hs⟩)))
  have hq : ∀ q:SampleSlot, (nativeActualOrderedPathJet851 V i (P.samplePath q)).deriv=0 := by
    intro q
    apply nativeActualOrderedPathJetOutside851
    intro hs
    exact h (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨q,Finset.mem_univ _,hs⟩)))
  have hm_rhs : (fun a => ∑ p:PairSlot, nativeActualPredictorMixedForce851D P p
      (nativeActualPredictorPairJet851D P V i p).deriv a)=
      (0:MeanCoord→ℝ) := by
    funext a
    simp [nativeActualPredictorMixedForce851D,nativeActualPredictorPairJet851D,
      NativePlaquetteFirstJet851.mul,NativePlaquetteFirstJet851.starD,hp,hf,traceReal]
  have hm : nativeActualPredictorFrameVelocity851D P V i=0 := by
    unfold nativeActualPredictorFrameVelocity851D
    rw [hm_rhs]
    simp
  have hr : ∀ s:SiteSlot,(nativeActualPredictorRootedJet851D P V i s).deriv=0 := by
    intro s
    simp [nativeActualPredictorRootedJet851D,nativeActualPredictorUJet851D,
      NativePlaquetteFirstJet851.mul,NativePlaquetteFirstJet851.starD,hm,hp]
  have hmean : nativeActualPredictorMeanDerivative851D P V i=0 := by
    simp [nativeActualPredictorMeanDerivative851D,nativeActualPredictorSampleJet851D,
      NativePlaquetteFirstJet851.mul,NativePlaquetteFirstJet851.starD,hr,hq]
  simp [nativeActualPredictorDerivativeRead851D,nativeActualLieRead851,
    nativeActualCurvatureSkew851,hmean,traceReal]

#print axioms nativeActualPredictorDerivativeOutside851D
end XuGap.NativeSchwartz
end

/- Source OriginalActualNativeQuaternionChartTangent851.lean in exact earlier reviewed body -/

/-! Actual finite SU2 exponential coefficient reads in native
i-Pauli directions. Exact calculus source 38c8, original actual
protecting-chart mean-zero selected minimizing solution still required.
No global fallback or automatic inverse-floor claim. -/
noncomputable section
namespace XuGap.NativeSchwartz
open scoped BigOperators Matrix
open Matrix Finset XuGap.ActualFiniteSU2OverlapU01

def nativeLieVectorMatrix851 (v : Fin 3 → ℝ) : Mat2 :=
  ∑ a:Fin 3, (v a:ℂ) • colorBasis a

def nativeLieVectorDot851 (v w : Fin 3 → ℝ) : ℝ :=
  ∑ a:Fin 3, v a*w a

def nativeQuaternionF0851 (s:ℝ) : ℝ := Real.cos (Real.sqrt s)
def nativeQuaternionF1851 (s:ℝ) : ℝ :=
  if s=0 then 1 else Real.sin (Real.sqrt s)/Real.sqrt s
def nativeQuaternionF0Prime851 (s:ℝ) : ℝ :=
  if s=0 then -(1/2) else -Real.sin (Real.sqrt s)/(2*Real.sqrt s)
def nativeQuaternionF0Second851 (s:ℝ) : ℝ :=
  if s=0 then 1/12 else
    (Real.sin (Real.sqrt s)-Real.sqrt s*Real.cos (Real.sqrt s))/(4*(Real.sqrt s)^3)
def nativeQuaternionF1Prime851 (s:ℝ) : ℝ :=
  if s=0 then -(1/6) else
    (Real.sqrt s*Real.cos (Real.sqrt s)-Real.sin (Real.sqrt s))/(2*(Real.sqrt s)^3)
def nativeQuaternionF1Second851 (s:ℝ) : ℝ :=
  if s=0 then 1/60 else
    ((3-s)*Real.sin (Real.sqrt s)-3*Real.sqrt s*Real.cos (Real.sqrt s))/(4*(Real.sqrt s)^5)

/-- The exact original SU2 quaternion exponential at the actual real
mean-zero chart coordinate.  Formula is mathematical source 38c8. -/
def nativeQuaternionValue851 (z:Fin 3→ℝ) : Mat2 :=
  let s:=nativeLieVectorDot851 z z
  (nativeQuaternionF0851 s:ℂ) • (1:Mat2) +
    (nativeQuaternionF1851 s:ℂ) • nativeLieVectorMatrix851 z

def nativeQuaternionFirst851 (z h : Fin 3→ℝ) : Mat2 :=
  let s:=nativeLieVectorDot851 z z
  ((2*nativeQuaternionF0Prime851 s*nativeLieVectorDot851 z h : ℝ):ℂ) • (1:Mat2) +
  (nativeQuaternionF1851 s:ℂ) • nativeLieVectorMatrix851 h +
  ((2*nativeQuaternionF1Prime851 s*nativeLieVectorDot851 z h : ℝ):ℂ) • nativeLieVectorMatrix851 z

def nativeQuaternionSecond851 (z h k : Fin 3→ℝ) : Mat2 :=
  let s:=nativeLieVectorDot851 z z
  let zh:=nativeLieVectorDot851 z h
  let zk:=nativeLieVectorDot851 z k
  let hk:=nativeLieVectorDot851 h k
  ((4*nativeQuaternionF0Second851 s*zh*zk+2*nativeQuaternionF0Prime851 s*hk : ℝ):ℂ) • (1:Mat2) +
  ((2*nativeQuaternionF1Prime851 s:ℝ):ℂ) •
    ((zk:ℂ) • nativeLieVectorMatrix851 h + (zh:ℂ) • nativeLieVectorMatrix851 k +
      (hk:ℂ) • nativeLieVectorMatrix851 z) +
  ((4*nativeQuaternionF1Second851 s*zh*zk:ℝ):ℂ) • nativeLieVectorMatrix851 z

/-- Native mean-zero scalar Helmert coefficient for a fixed actual
ordered patch of p sites. The analytic orthonormal proof is 38c8. -/
def nativeMeanZeroHelmert851 (p:ℕ) (k:Fin (p-1)) (j:Fin p) : ℝ :=
  let a : ℝ := k.val+1
  let b : ℝ := k.val+2
  (if j.val≤k.val then 1 else if j.val=k.val+1 then -a else 0)/Real.sqrt (a*b)

/-- Finite data before evaluating the actual frame exponential/mixed
force/Hessian/mean. z is the actual protected minimizing solution,
basis the actual shared mean-zero coordinate list; paths and weights
are original occurrence labels, not selected by numerical values. -/
structure NativeProtectedPredictorChart851
    (n : ℕ) (SiteSlot PairSlot SampleSlot MeanCoord : Type) where
  prelim : SiteSlot → List (NativeActualSignedLink851 n)
  pairLeft : PairSlot → SiteSlot
  pairRight : PairSlot → SiteSlot
  pairPath : PairSlot → List (NativeActualSignedLink851 n)
  root : SiteSlot → SiteSlot
  z : SiteSlot → Fin 3 → ℝ
  basis : SiteSlot → MeanCoord → Fin 3 → ℝ
  pairWeight : PairSlot → ℝ
  sampleLeft : SampleSlot → SiteSlot
  sampleRight : SampleSlot → SiteSlot
  samplePath : SampleSlot → List (NativeActualSignedLink851 n)
  weight : SampleSlot → ℝ

variable {n:ℕ} [NeZero n]
variable {SiteSlot PairSlot SampleSlot MeanCoord : Type}
variable [DecidableEq MeanCoord]
variable [Fintype SiteSlot] [Fintype PairSlot] [Fintype SampleSlot] [Fintype MeanCoord]
abbrev NativeActualChart851 :=
  NativeProtectedPredictorChart851 n SiteSlot PairSlot SampleSlot MeanCoord

def nativeActualChartFrameData851 (C:NativeActualChart851 (n:=n) (SiteSlot:=SiteSlot) (PairSlot:=PairSlot) (SampleSlot:=SampleSlot) (MeanCoord:=MeanCoord))
    (Q:Mat2) (radius:ℝ) : NativePredictor851D (n:=n) (SiteSlot:=SiteSlot) (PairSlot:=PairSlot) (SampleSlot:=SampleSlot) (MeanCoord:=MeanCoord) where
  prelim := C.prelim
  pairLeft := C.pairLeft
  pairRight := C.pairRight
  pairPath := C.pairPath
  root := C.root
  u := fun s=>nativeQuaternionValue851 (C.z s)
  pairWeight := C.pairWeight
  uFirst := fun s a=>nativeQuaternionFirst851 (C.z s) (C.basis s a)
  uSecond := fun s a b=>nativeQuaternionSecond851 (C.z s) (C.basis s a) (C.basis s b)
  sampleLeft := C.sampleLeft
  sampleRight := C.sampleRight
  samplePath := C.samplePath
  weight := C.weight
  Q := Q
  radius := radius

/-- The actual sample mean VALUE, which needs no Hessian inverse or
noise derivative.  Use the literal chosen shared rooted frame paths. -/
def nativeActualChartRootValue851 (C:NativeActualChart851 (n:=n) (SiteSlot:=SiteSlot) (PairSlot:=PairSlot) (SampleSlot:=SampleSlot) (MeanCoord:=MeanCoord))
    (V:Config n) (s:SiteSlot) : Mat2 :=
  star (nativeQuaternionValue851 (C.z (C.root s))) *
    nativeQuaternionValue851 (C.z s) *
    nativeActualOrderedPathValue851 V (C.prelim s)

def nativeActualChartSampleValue851 (C:NativeActualChart851 (n:=n) (SiteSlot:=SiteSlot) (PairSlot:=PairSlot) (SampleSlot:=SampleSlot) (MeanCoord:=MeanCoord))
    (V:Config n) (q:SampleSlot) : Mat2 :=
  nativeActualChartRootValue851 C V (C.sampleLeft q) *
    nativeActualOrderedPathValue851 V (C.samplePath q) *
    star (nativeActualChartRootValue851 C V (C.sampleRight q))

def nativeActualChartMeanValue851 (C:NativeActualChart851 (n:=n) (SiteSlot:=SiteSlot) (PairSlot:=PairSlot) (SampleSlot:=SampleSlot) (MeanCoord:=MeanCoord))
    (V:Config n) : Mat2 :=
  ∑ q:SampleSlot, (C.weight q:ℂ) • nativeActualChartSampleValue851 C V q

def nativeActualChartRadius851 (C:NativeActualChart851 (n:=n) (SiteSlot:=SiteSlot) (PairSlot:=PairSlot) (SampleSlot:=SampleSlot) (MeanCoord:=MeanCoord)) (V:Config n) : ℝ :=
  Real.sqrt (traceReal (nativeActualChartMeanValue851 C V * star (nativeActualChartMeanValue851 C V))/2)

def nativeActualChartData851 (C:NativeActualChart851 (n:=n) (SiteSlot:=SiteSlot) (PairSlot:=PairSlot) (SampleSlot:=SampleSlot) (MeanCoord:=MeanCoord)) (V:Config n) :
    NativePredictor851D (n:=n) (SiteSlot:=SiteSlot) (PairSlot:=PairSlot) (SampleSlot:=SampleSlot) (MeanCoord:=MeanCoord) :=
  nativeActualChartFrameData851 C
    ((1/(nativeActualChartRadius851 C V:ℂ)) • nativeActualChartMeanValue851 C V)
    (nativeActualChartRadius851 C V)

/-- The actual protecting-chart predictor coefficient before affine
noise weighting. Positive radius/mean-zero Hessian invertibility are
the original protected physical primitive, not derived from totalized
Lean inverse. -/
def nativeActualChartPredictorDerivative851 (C:NativeActualChart851 (n:=n) (SiteSlot:=SiteSlot) (PairSlot:=PairSlot) (SampleSlot:=SampleSlot) (MeanCoord:=MeanCoord))
    (V:Config n) (i:Link n×Fin 3) (c:Fin 3) : ℝ :=
  nativeActualPredictorDerivativeRead851D (nativeActualChartData851 C V) V i c

omit [NeZero n] in
theorem nativeActualChartPredictorDerivativeOutside851
    (C:NativeActualChart851 (n:=n) (SiteSlot:=SiteSlot) (PairSlot:=PairSlot) (SampleSlot:=SampleSlot) (MeanCoord:=MeanCoord)) (V:Config n) (i:Link n×Fin 3) (c:Fin 3)
    (h:i.1∉nativeActualPredictorPotential851D (nativeActualChartData851 C V)) :
    nativeActualChartPredictorDerivative851 C V i c=0 :=
  nativeActualPredictorDerivativeOutside851D (nativeActualChartData851 C V) V i c h

#print axioms nativeActualChartPredictorDerivativeOutside851
end XuGap.NativeSchwartz
end

/- Source OriginalActualNativeAffinePotential851.lean in exact earlier reviewed body -/

/-! Actual physical affine parent potential: the two fine components
share the genuine p/transport target union.  The noise component uses
the true complete predictor path roster, before evaluating the row. -/
noncomputable section
namespace XuGap.NativeSchwartz
open scoped BigOperators
open Finset Matrix
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualNativeRepairBadFacePrice948 XuGap.ActualU03TypedSeedRoster948
variable {L n : ℕ} [NeZero n] [NeZero (L*n)]
variable {Channel : Type}

def nativeActualAffineParentPotential851
    (targets : Channel → FlagFace (L*n) → Finset (FlagFace (L*n)))
    (noisePaths : Channel → NoiseBond n → Finset (Link (L*n)))
    (parent : nativeAffineParent851 Channel L n) : Finset (Link (L*n)) :=
  match parent.2 with
  | .inl p => nativeActualFineParentPotential851 p (targets parent.1 p)
  | .inr b => noisePaths parent.1 b

/- No unselected parent contributes an active scalar coefficient.
Fine part follows exact U01 curvature derivative and genuine transport
target roster. The actual minimizing-frame/mean path support proof
must supply the stated zero of the noise tangent. -/
omit [NeZero n] in
theorem nativeActualAffineCoeffOutside851
    (P : NativeActualAffinePrimitives851 Channel L n)
    (V : Channel → Config (L*n))
    (targets : Channel → FlagFace (L*n) → Finset (FlagFace (L*n)))
    (noisePaths : Channel → NoiseBond n → Finset (Link (L*n)))
    (hd : ∀ ch p c i, P.dCurv ch p c i =
      nativeActualCurvatureDerivativeRead851 (V ch) p c i)
    (hL : ∀ ch p c q, q ∉ targets ch p → ∀ d, P.ell ch p c q d = 0)
    (hQ : ∀ ch b c i, i.1 ∉ noisePaths ch b →
      P.dPredictor ch b c i = 0)
    (row : nativeAffineScalarRow851 Channel L n) (i : Link (L*n) × Fin 3)
    (h : i.1 ∉ nativeActualAffineParentPotential851 targets noisePaths
       (nativeAffineScalarParent851 row)) :
    nativeActualAffineCoeff851 P row i = 0 := by
  classical
  rcases row with ⟨ch, fine | noise⟩
  · rcases fine with ⟨p,k,c⟩
    have ho : i.1 ∉ nativeActualFineParentPotential851 p (targets ch p) := by
      simpa [nativeActualAffineParentPotential851,nativeAffineScalarParent851] using h
    have hp : i.1 ∉ nativeActualPlaquettePotential851 p :=
      fun hp => ho (Finset.mem_union_left _ hp)
    unfold nativeActualAffineCoeff851
    simp only
    split
    · rw [hd,nativeActualCurvatureDerivativeOutside851 (V ch) p c i hp,mul_zero,mul_zero]
    · simp_rw [hd]
      rw [nativeActualFineParentDerivativeOutside851 (V ch) p (targets ch p)
        (P.ell ch p c) i (fun q hq d => hL ch p c q hq d) ho,mul_zero]
  · rcases noise with ⟨b,c⟩
    have ho : i.1 ∉ noisePaths ch b := by
      simpa [nativeActualAffineParentPotential851,nativeAffineScalarParent851] using h
    simp [nativeActualAffineCoeff851,hQ ch b c i ho]

#print axioms nativeActualAffineCoeffOutside851
end XuGap.NativeSchwartz
end

/- Source OriginalActualNativeSelectedGramSupport851.lean in exact earlier reviewed body -/

/-! Genuine native selected affine Gram support. The candidate row
selector is based on the full two-component parent potential; rows
excluded by it have zero active coefficient, not zero offset.  Their
constant energy is separate and never enters the active precision or
linear force. -/
noncomputable section
namespace XuGap.NativeSchwartz
open scoped BigOperators
open Finset Matrix XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualNativeRepairBadFacePrice948 XuGap.ActualU03TypedSeedRoster948
variable {L n : ℕ} [NeZero n] [NeZero (L*n)]
variable {Channel : Type} [Fintype Channel]

def NativeActualAffinePrimitives851.selectedParentRows
    (_P : NativeActualAffinePrimitives851 Channel L n)
    (r:ℕ) (S:Finset (TypedSeed L n)) (tree:Finset (Link (L*n)))
    (targets : Channel → FlagFace (L*n) → Finset (FlagFace (L*n)))
    (noisePaths : Channel → NoiseBond n → Finset (Link (L*n))) := by
  classical
  exact nativeSelectedAffineRowIndices851 r S tree
    (fun row:nativeAffineScalarRow851 Channel L n =>
      nativeActualAffineParentPotential851 targets noisePaths (nativeAffineScalarParent851 row))

/-- Every omitted physical scalar row (both fine children share their
parent) is independent of every actual active coordinate. -/
theorem nativeActualOmittedAffineCoeff851
    (P : NativeActualAffinePrimitives851 Channel L n)
    (r:ℕ) (S:Finset (TypedSeed L n)) (tree:Finset (Link (L*n)))
    (V : Channel → Config (L*n))
    (targets : Channel → FlagFace (L*n) → Finset (FlagFace (L*n)))
    (noisePaths : Channel → NoiseBond n → Finset (Link (L*n)))
    (hd : ∀ ch p c i, P.dCurv ch p c i =
      nativeActualCurvatureDerivativeRead851 (V ch) p c i)
    (hL : ∀ ch p c q, q ∉ targets ch p → ∀ d, P.ell ch p c q d = 0)
    (hQ : ∀ ch b c i, i.1 ∉ noisePaths ch b → P.dPredictor ch b c i = 0)
    (row:nativeAffineScalarRow851 Channel L n) (i:Link (L*n)×Fin 3)
    (hi:i.1∈nativeSelectedActiveLinks851 r S tree)
    (hr:row∉P.selectedParentRows r S tree targets noisePaths) :
    nativeActualAffineCoeff851 P row i = 0 := by
  classical
  apply nativeActualAffineCoeffOutside851 P V targets noisePaths hd hL hQ
  intro hp
  apply hr
  unfold NativeActualAffinePrimitives851.selectedParentRows
  exact (nativeSelectedAffineRowCriterion851 r S tree _ row).2 ⟨i.1,hp,hi⟩

/-- On the true active support, selection gives exactly the full
physical affine Gram and linear-force sums. No independent diagonal
approximation or deletion by numerical coefficient values. -/
theorem nativeActualSelectedGramForce851
    (P : NativeActualAffinePrimitives851 Channel L n)
    (r:ℕ) (S:Finset (TypedSeed L n)) (tree:Finset (Link (L*n)))
    (V : Channel → Config (L*n))
    (targets : Channel → FlagFace (L*n) → Finset (FlagFace (L*n)))
    (noisePaths : Channel → NoiseBond n → Finset (Link (L*n)))
    (hd : ∀ ch p c i, P.dCurv ch p c i =
      nativeActualCurvatureDerivativeRead851 (V ch) p c i)
    (hL : ∀ ch p c q, q ∉ targets ch p → ∀ d, P.ell ch p c q d = 0)
    (hQ : ∀ ch b c i, i.1 ∉ noisePaths ch b → P.dPredictor ch b c i = 0)
    (aF:(Link (L*n)×Fin 3)→ℝ) (i k:Link (L*n)×Fin 3)
    (hi:i.1∈nativeSelectedActiveLinks851 r S tree) :
    (∑ row ∈ P.selectedParentRows r S tree targets noisePaths,
      nativeActualAffineCoeff851 P row i * nativeActualAffineCoeff851 P row k) =
      (∑ row:nativeAffineScalarRow851 Channel L n,
        nativeActualAffineCoeff851 P row i * nativeActualAffineCoeff851 P row k) ∧
    (∑ row ∈ P.selectedParentRows r S tree targets noisePaths,
      nativeActualAffineCoeff851 P row i * nativeActualAffineFrozenOffset851 P r S tree aF row) =
      (∑ row:nativeAffineScalarRow851 Channel L n,
        nativeActualAffineCoeff851 P row i * nativeActualAffineFrozenOffset851 P r S tree aF row) := by
  classical
  constructor <;> apply Finset.sum_subset (Finset.subset_univ _)
  · intro row _ hr
    rw [nativeActualOmittedAffineCoeff851 P r S tree V targets noisePaths hd hL hQ row i hi hr,zero_mul]
  · intro row _ hr
    rw [nativeActualOmittedAffineCoeff851 P r S tree V targets noisePaths hd hL hQ row i hi hr,zero_mul]

#print axioms nativeActualOmittedAffineCoeff851
#print axioms nativeActualSelectedGramForce851
end XuGap.NativeSchwartz
end
