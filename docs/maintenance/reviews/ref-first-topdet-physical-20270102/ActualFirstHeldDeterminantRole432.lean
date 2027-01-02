import ActualFirstHeldDeterminantPhysicalBank432
import ActualFirstGroupedEnergyRead432

/-! Missing exact optional determinant role. Actual physical
full-color localPair and complete ordered window/covariance
tails from SAME held selected A and flat reference.
No beta/no frozen scalar multiplied here. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalWindowResidual851
open scoped BigOperators
variable (N M:ℕ+)(L:ℕ)
variable {Seed H Z:Type}[Fintype Seed][Fintype H]
variable (D:ActualFirstHeldDeterminantInputs432 N M (Seed:=Seed)(H:=H)(Z:=Z))

def actualFirstHeldDeterminantOptional432(z:Z)
    (k:ActualFirstPhysicalDeterminantLabel432 (FineLink N)):ℂ:=
  Complex.exp (-((actualFirstHeldDeterminantValue432 N M L D z k:ℝ):ℂ))-1

/-- Complete original finite structural cutoff of determinant
word depth; localPairs always enumerated. All scalar color,
reference/raw branches and repeated coordinates remain. -/
def actualFirstDeterminantFiniteKeep432(depth:ℕ):
    Finset(ActualFirstPhysicalDeterminantLabel432 (FineLink N)):=by
  classical
  let G:=FineCol N
  exact (Finset.univ.image (fun e:FineLink N=>ActualFirstPhysicalDeterminantLabel432.localPair e))∪
    ((Finset.range depth).biUnion (fun k=>
      (Finset.univ : Finset (Bool×G×G×(Fin k→G))).image
      (fun p=>ActualFirstPhysicalDeterminantLabel432.windowTail p.1 p.2.1 p.2.2.1 k p.2.2.2)))∪
    ((Finset.range depth).biUnion (fun k=>
      (Finset.univ : Finset (G×(Fin k→G))).image
      (fun p=>ActualFirstPhysicalDeterminantLabel432.covarianceTail p.1 k p.2)))

/-- The word's whole original principal windows, including all
inactive coordinates. Reads of actual selected numerical rows
on the raw/actual branch and same-tag flat reference on its
own branch are separate; this gives only fixed support metadata. -/
def actualFirstDeterminantWindowSites432
    (k:ActualFirstPhysicalDeterminantLabel432 (FineLink N)):Finset (FineCol N):=
  (actualFirstPhysicalDeterminantReads432 k).toFinset.biUnion
    (compoundFullWindowRoster N D.radius).patch

end Step17Source.Occupied.Marked
