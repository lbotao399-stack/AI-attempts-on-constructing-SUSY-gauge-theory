import ActualOriginalMeasuredVariableGraphJan02

/-! Actual finite retained countable-path labels are grouped by
the original lifted displacement, not by the already-periodized
matrix entry. Source-only; complete actual analytic derivative
source/convergence supplied separately. -/
noncomputable section
namespace Step17Source.Occupied.ActualStationaryCoverLiftEmitterJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators

variable {I J Read:Type}
variable (A:ActualCountableColorPath I J Read)(i:I)(j:J)
variable (keep:Finset (A.Path i j))

/-- Each actual selected path enters ONE lifted displacement
fiber. In particular paths returning to the same periodic site
but with nonzero full-period lift are different fibers. -/
def actualLiftKeys : Finset LiftVector :=
  keep.image (A.lift i j)

def actualLiftFiber (d:LiftVector):Finset (A.Path i j):=
  keep.filter (fun p=>A.lift i j p=d)

def actualLiftFiniteCoeff (d:LiftVector):ActualColorBlock :=
  ∑ p∈actualLiftFiber A i j keep d,A.coeff i j p

theorem actualLiftFiniteCoeff_eq (d:LiftVector):
    actualLiftFiniteCoeff A i j keep d=
      ∑ p∈keep,if A.lift i j p=d then A.coeff i j p else 0 := by
  simp [actualLiftFiniteCoeff,actualLiftFiber,Finset.sum_filter]

theorem actualLiftFiniteFold :
    (∑d∈actualLiftKeys A i j keep,actualLiftFiniteCoeff A i j keep d)=
      ∑p∈keep,A.coeff i j p := by
  classical
  simp_rw [actualLiftFiniteCoeff_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_eq_single (A.lift i j p)]
  · simp
  · intro b hb hne
    simp [Ne.symm hne]
  · exact fun h=>False.elim (h (Finset.mem_image.mpr ⟨p,hp,rfl⟩))

/-- True derivative occurrences from each retained source path.
The marks input is its actual marked roster, not a new arbitrary
sample list; mark maps an actual lifted occurrence to its physical
periodic marked argument, while endpoint lift remains fixed.
The original source coefficient map is kept until folding. -/
section ActualMarkedFiber
variable {D K:Type}[DecidableEq K]
variable (marks:∀p:A.Path i j,Finset D)
variable (mark:D→K)(c:∀p:A.Path i j,D→ℂ)

def actualMarkedKeys : Finset (LiftVector×K):=
  (keep.biUnion (fun p=>(marks p).image (fun d=>(A.lift i j p,mark d))))

def actualMarkedFold (k:LiftVector×K):ℂ:=
  ∑ p∈keep,∑ d∈marks p,
    if (A.lift i j p,mark d)=k then c p d else 0

/-- The coefficient at any exact endpoint/mark key is the
original signed finite source sum, once for matching keys.
Its absolute bound is the original same positive summand price.
No duplicate of an already-periodized coefficient. -/
theorem actualMarkedFoldBound (k:LiftVector×K):
    ‖actualMarkedFold A i j keep marks mark c k‖≤
      ∑p∈keep,∑d∈marks p,
        if (A.lift i j p,mark d)=k then ‖c p d‖ else 0 := by
  unfold actualMarkedFold
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro p hp
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro d hd
  split <;> simp_all

end ActualMarkedFiber
end Step17Source.Occupied.ActualStationaryCoverLiftEmitterJan02
end
#print axioms Step17Source.Occupied.ActualStationaryCoverLiftEmitterJan02.actualLiftFiniteFold
#print axioms Step17Source.Occupied.ActualStationaryCoverLiftEmitterJan02.actualMarkedFoldBound
