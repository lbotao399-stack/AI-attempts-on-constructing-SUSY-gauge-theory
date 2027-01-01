import ActualFirstRawToCenteredPaired432
import ActualFirstMarkedWickPathRecord432

/-! The true full normal-ordered paired polynomial is decomposed into
its exact canonical finite basis coefficients for the W producer.
Input coordinates are returned to the author site/spin/color bank
only as a coordinate label change. No second phase or contact. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open CliffordAlgebra
open XuGap.ActualU2PairParticleHole
open Step17Source.Occupied.NativePair Step17Source.Occupied.HardTwo
open Paper.ActualAuthorGeneratedExteriorRead432
open XuGap.ActualWickOrderedRecords851 XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
variable (N : ℕ+)

def fromPairedRows (N : ℕ+) : PVec (pairCount N.val) →ₗ[ℂ] (Paper.Component N→ℂ) where
  toFun v p := v (targetPairIndex N p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def fromPairedPolynomial : PFock (pairCount N.val) →ₐ[ℂ] Paper.Grassmann N :=
  ExteriorAlgebra.map (fromPairedRows N)

theorem fromPairedRows_inverse :
    (pairRowMap N).comp (fromPairedRows N) = LinearMap.id := by
  ext v i
  change v (targetPairIndex N ((Step17Source.Occupied.Reindex.slotEquiv N
    (Step17Source.Occupied.Reindex.targetCut N)) (pairToSlot N.val i)))=v i
  simp [targetPairIndex]

theorem pairedPolynomial_inverse (a : PFock (pairCount N.val)) :
    pairAlgebraMap N (fromPairedPolynomial N a)=a := by
  have h:(pairAlgebraMap N).comp (fromPairedPolynomial N) = AlgHom.id ℂ _ := by
    unfold pairAlgebraMap fromPairedPolynomial
    rw [ExteriorAlgebra.map_comp_map,fromPairedRows_inverse,ExteriorAlgebra.map_id]
  exact DFunLike.congr_fun h a

def actualCenteredAuthor (A : Paper.Grassmann N) : Paper.Grassmann N :=
  fromPairedPolynomial N (originalCenteredFirstList N A)

/-- Exact generated raw-term schema of the complete centered first list.
Here "RawMarkedTerm" is just the existing finite scalar/slot-list
carrier. It does not repeat the earlier raw phase or normal ordering. -/
def centeredBranch (F : Paper.GaugeField (N*2)→Paper.Grassmann N)
    (S : Finset (Slot N)) : RawMarkedTerm N :=
  ⟨fun U=>actualOutputCoefficient S (authorMap N (actualCenteredAuthor N (F U))),
    (S.sort (·≤·)).map (slotEquiv N).symm⟩

theorem actualCenteredBranch_coeff
    (F : Paper.GaugeField (N*2)→Paper.Grassmann N)
    (S : Finset (Slot N)) (U : Paper.GaugeField (N*2)) :
    authorMap N ((centeredBranch N F S).eval U) =
      (actualOutputCoefficient S (authorMap N (actualCenteredAuthor N (F U)))) •
        actualOutputBasis S := by
  classical
  rw [RawMarkedTerm.eval,map_smul,authorMap_word]
  unfold centeredBranch
  rw [List.map_map]
  simp only [Equiv.apply_symm_apply,List.map_id_fun]
  congr 1
  rw [←actualSortedOpenBasis (S.sort (·≤·))]
  · simp
  · have hle : (S.sort (·≤·)).Pairwise (·≤·) := Finset.sort_sorted _ _
    have hne : (S.sort (·≤·)).Pairwise (·≠·) := Finset.sort_nodup _ _
    apply List.pairwise_iff_get.mpr
    intro i j hij
    exact lt_of_le_of_ne (hle.rel_get_of_lt hij) (hne.rel_get_of_lt hij)

/-- The complete finite canonical branch bank recovers the entire
centered source polynomial before any generated open/pair assignment. -/
theorem actualCenteredBranch_sum
    (F : Paper.GaugeField (N*2)→Paper.Grassmann N)
    (U : Paper.GaugeField (N*2)) :
    (∑ S : Finset (Slot N),(centeredBranch N F S).eval U) =
      actualCenteredAuthor N (F U) := by
  classical
  apply authorMap_injective N
  simp only [map_sum,actualCenteredBranch_coeff]
  exact (actualOutputBasis (O:=Slot N)).sum_repr _

#print axioms pairedPolynomial_inverse
#print axioms actualCenteredBranch_coeff
#print axioms actualCenteredBranch_sum
end Step17Source.Occupied.Marked
