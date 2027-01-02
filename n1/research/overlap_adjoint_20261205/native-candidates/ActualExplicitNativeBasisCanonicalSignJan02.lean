import OriginalActualCanonicalOpenWord851
import ActualOldCanonicalExteriorParitySwap432
import ActualOldInheritedChosenBasisProvenance432
import ActualExplicitCanonicalInversionJan02

/-! Native exact canonical coefficient sign receiver for one
noncolliding OLD basis chain. The strict insertion recurrence
is the literal original canonical sort, independently verified.
Native bridge source-only pending actual original imports. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualCanonicalOpenWord851 XuGap.ActualWickOrderedRecords851
open XuGap.ActualExteriorCoefficientRead851
open OriginalActualThreeListArgumentMatrices948
open scoped BigOperators
variable {O:Type}[LinearOrder O][Fintype O]
local notation "Ext"=>ExteriorAlgebra ℂ (O→₀ℂ)
theorem actualExplicitOriginalInsertSameJan02(i:O)(w:List O):
    insertOpen i w=ActualExplicitCanonicalInversionJan02.insertOpen i w:=by
  induction w with
  | nil=>rfl
  | cons j w ih=>
    simp [insertOpen,ActualExplicitCanonicalInversionJan02.insertOpen,ih]

theorem actualExplicitOriginalCanonicalSameJan02(w:List O):
    actualCanonicalOpen w=ActualExplicitCanonicalInversionJan02.actualCanonicalOpen w:=by
  induction w with
  | nil=>rfl
  | cons i w ih=>
    simp [actualCanonicalOpen,ActualExplicitCanonicalInversionJan02.actualCanonicalOpen,
      ih,actualExplicitOriginalInsertSameJan02]

/-- Actual canonical coefficient on the full disjoint sorted
coordinate set is its exact inversion sign. No ad hoc parity
assignment. -/
theorem actualExplicitCanonicalBasisCoefficientSignJan02(w:List O)(h:w.Nodup):
    actualOutputCoefficient w.toFinset (openProduct (signedBasis O) w)=
      (-1:ℂ)^ActualExplicitCanonicalInversionJan02.invCount w:=by
  obtain ⟨s,v,he⟩:=ActualExplicitCanonicalInversionJan02.canonicalExists w h
  have heOld:actualCanonicalOpen w=some (s,v):=
    (actualExplicitOriginalCanonicalSameJan02 w).trans he
  have hs:=(ActualExplicitCanonicalInversionJan02.canonicalData w s v he).1
  have hperm:=(actualCanonicalOpenData w s v heOld).2.1
  have hset:v.toFinset=w.toFinset:=by
    ext i
    simpa using hperm.mem_iff (a:=i)
  rw [actualCanonicalCoefficient,heOld]
  simpa [hset] using hs

/-- Literal exterior product of the canonical per-role basis
monomials is the actual ordered concatenation of their sorted
coordinate words. No collapsed coefficient or new role order. -/
def actualExplicitBasisProductJan02(bs:List (Finset O)):Ext:=
  (bs.map (actualOutputBasis (O:=O))).prod

theorem actualExplicitBasisProductWordJan02(bs:List (Finset O)):
    actualExplicitBasisProductJan02 bs=
      openProduct (signedBasis O) (bs.flatMap Finset.sort):=by
  induction bs with
  | nil=>rfl
  | cons B bs ih=>
    have hB:actualOutputBasis (O:=O) B=openProduct (signedBasis O) B.sort:=by
      simpa using actualSortedOpenBasis B.sort (Finset.sortedLT_sort B)
    simp [actualExplicitBasisProductJan02,hB,ih,actualOpenProductList,List.map_append,List.prod_append]

/-- Whole even per-role basis blocks commute by the original
canonical exterior sign law (not arbitrary exterior
commutativity). This is the actual unmarked OLD source
condition needed to regroup original roles by component. -/
theorem actualExplicitEvenBasisCrossJan02(A B:Finset O)(h:Even A.card):
    actualOutputBasis (O:=O) A*actualOutputBasis B=
      actualOutputBasis B*actualOutputBasis A:=by
  rw [actualOldCanonicalBasisCross432]
  obtain ⟨k,hk⟩:=h
  rw [hk,Nat.add_mul,←two_mul,pow_mul]
  norm_num

theorem actualExplicitEvenBasisProductPermJan02(a b:List (Finset O))
    (hp:a.Perm b)(he:∀A∈a,Even A.card):
    actualExplicitBasisProductJan02 a=actualExplicitBasisProductJan02 b:=by
  induction hp with
  | nil=>rfl
  | cons x h ih=>
    simp [actualExplicitBasisProductJan02,ih (fun A hA=>he A (by simp [hA]))]
  | swap x y l=>
    simp only [actualExplicitBasisProductJan02,List.map_cons,List.prod_cons,←mul_assoc]
    rw [actualExplicitEvenBasisCrossJan02 y x (he y (by simp))]
  | trans h₁ h₂ ih₁ ih₂=>
    exact (ih₁ he).trans (ih₂ (fun A hA=>he A (h₁.mem_iff.mpr hA)))

/-- The actual component-basis shuffle is itself precisely
the canonical wedge coefficient on the original sorted local
basis blocks. With no collisions its sign is the inversion
sign of these original coordinate letters (not just evenness
of the total degree). -/
theorem actualExplicitComponentBasisShuffleJan02(bs:List (Finset O))
    (h:(bs.flatMap Finset.sort).Nodup):
    actualOutputCoefficient (bs.flatMap Finset.sort).toFinset
      (actualExplicitBasisProductJan02 bs)=
      (-1:ℂ)^ActualExplicitCanonicalInversionJan02.invCount (bs.flatMap Finset.sort):=by
  rw [actualExplicitBasisProductWordJan02]
  exact actualExplicitCanonicalBasisCoefficientSignJan02 _ h

end Step17Source.Occupied.Marked
