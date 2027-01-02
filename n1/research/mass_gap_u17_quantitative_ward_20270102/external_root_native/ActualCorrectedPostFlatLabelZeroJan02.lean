import ActualCorrectedProtectedPostAnalyticJan02
import ActualOldStationaryPhysicalCurvatureValuePrice432
import ActualCorrectedSymContourReadJan02

/-! Flat zero is truly labelwise, not the complete signed flat
graph cancellation. Isolate the actual imported graph-channel
linear zero-preservation (its source must be replayed), then
use the exact corrected raw/flat iso square for D and Log.
Source-only candidate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ActualExplicitCanonicalStationaryBankJan02
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
noncomputable section
variable {I J Read:Type}

/-- Actual original geometric label bank, not its signed sum. -/
def actualCorrectedEveryLabelZeroJan02(A:ActualCountableColorPath I J Read):Prop:=
  ∀i j p,A.coeff i j p=0

def actualCorrectedLabelZeroReadAgreementJan02
    (A:ActualCountableColorPath I J Read)
    (h:actualCorrectedEveryLabelZeroJan02 A):
    ActualCountablePathReadAgreement432 A (A.scale 0) (fun _=>True) where
  shape:=fun _ _=>Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl
  coefficient i j p _:=by
    rw [h i j p]
    simp [ActualCountableColorPath.scale]

theorem actualCorrectedLabelZero_addJan02
    (A B:ActualCountableColorPath I J Read)
    (hA:actualCorrectedEveryLabelZeroJan02 A)(hB:actualCorrectedEveryLabelZeroJan02 B):
    actualCorrectedEveryLabelZeroJan02 (A.add B):=by
  intro i j p
  cases p with
  | inl p=>exact hA i j p
  | inr p=>exact hB i j p

variable {N:ℕ+}

theorem actualCorrectedPaperCurvatureIdentityJan02(c:Fin 3):
    actualStationaryPaperCurvature (1:Paper.SU2) c=0:=by
  unfold actualStationaryPaperCurvature
  fin_cases c <;>
    norm_num [Paper.pauli,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_two]

/-- Native original route product at identity. This is a
finite original signed-link recursion, including predecessor
on negative link; no AP phase in a gauge holonomy. -/
theorem actualCorrectedPaperTransportIdentityJan02
    (u:Paper.Lattice N)(p:List Step):
    actualOccupiedPaperTransport (fun _=>1) u p=1:=by
  induction p generalizing u with
  | nil=>simp [actualOccupiedPaperTransport]
  | cons p ps ih=>cases p <;> simp [actualOccupiedPaperTransport,ih]

theorem actualCorrectedCanonicalDegreeFlatZeroJan02
    (k:ℕ)(hk:0<k)(B:PhysicalRawDegreeRow N k)
    (r:ActualStationaryLink N→List Read)(cut0 cut:Paper.Lattice N)
    (stride:ℕ)(a:ℝ):
    actualCorrectedEveryLabelZeroJan02
      (actualExplicitCanonicalDegreeBank k B (fun _=>1) r cut0 cut stride a):=by
  intro i j p
  have hprod:∀cs:Fin k→Fin 3,
      (∏q:Fin k,(actualStationaryPaperCurvature
        (actualOccupiedPaperTransport (fun _=>1) i.1 (actualMarkedLoop p q)) (cs q):ℂ))=0:=by
    intro cs
    let q:Fin k:=⟨0,hk⟩
    apply Finset.prod_eq_zero (Finset.mem_univ q)
    rw [actualCorrectedPaperTransportIdentityJan02,
      actualCorrectedPaperCurvatureIdentityJan02]
    simp
  simp [actualExplicitCanonicalDegreeBank,hprod]

/-- The exact missing imported channel-push source receipt.
Actual channel push is a finite combination of spin-site
linear transformation, conjugation, negative adjoint for
improper and finite real averaging. Thus zero-preserving;
its actual declaration is not in tracked main, so replay
must derive this from imported concrete definition. -/
def actualCorrectedGraphChannelZeroRuleJan02:Prop:=
  ∀(h:ActualStationaryHChannel)(t:Paper.Lattice N)
    (A:ActualCountableColorPath (SpinSite N) (SpinSite N) Read),
    actualCorrectedEveryLabelZeroJan02 A→
    actualCorrectedEveryLabelZeroJan02 (actualStationaryGraphChannelPush h t A)

theorem actualCorrectedPulledIdentityJan02
    (h:ActualStationaryHChannel)(t:Paper.Lattice N):
    actualStationaryHPullField h t (fun _=>1)=fun _=>1:=by
  funext e
  unfold actualStationaryHPullField
  split <;> simp

theorem actualCorrectedAveragedGraphFlatZeroJan02
    (k:ℕ)(hk:0<k)(B:PhysicalRawDegreeRow N k)
    (r:ActualStationaryLink N→List Read)(cut0 cut:Paper.Lattice N)
    (stride:ℕ)(a:ℝ)(push:actualCorrectedGraphChannelZeroRuleJan02 (N:=N) (Read:=Read)):
    actualCorrectedEveryLabelZeroJan02
      (actualExplicitPhysicalGraphAverage k (fun _=>1) r cut0 cut stride a B):=by
  intro i j p
  let A:=actualExplicitCanonicalDegreeBank k B
    (actualStationaryHPullField p.2.1 p.1 (fun _=>1))
    (r∘actualStationaryHPositiveRead p.2.1 p.1) cut0
    (actualOldSignedPhysicalPulledCut432 p.2.1 p.1 cut) stride a
  have ha:actualCorrectedEveryLabelZeroJan02 A:=by
    unfold A
    rw [actualCorrectedPulledIdentityJan02]
    exact actualCorrectedCanonicalDegreeFlatZeroJan02 k hk B _ _ _ _ _
  have hz:=push p.2.1 p.1 A ha i j p.2.2
  change _ • (actualStationaryGraphChannelPush p.2.1 p.1 A).coeff i j p.2.2=0
  rw [hz,smul_zero]

theorem actualCorrectedExplicitGraphFlatZeroJan02
    (G:ExplicitGraphState N)(cut:Paper.Lattice N)
    (r:ActualStationaryLink N→List Read)(stride:ℕ)(a:ℝ)
    (push:actualCorrectedGraphChannelZeroRuleJan02 (N:=N) (Read:=Read)):
    actualCorrectedEveryLabelZeroJan02 (explicitGraphBank G (fun _=>1) cut r stride a):=by
  cases G with
  | none=>intro i j p; exact Empty.elim p
  | some g=>
    exact actualCorrectedLabelZero_addJan02 _ _
      (actualCorrectedAveragedGraphFlatZeroJan02 1 (by decide) g.first r g.cut cut stride a push)
      (actualCorrectedAveragedGraphFlatZeroJan02 2 (by decide) g.second r g.cut cut stride a push)

end
end Step17Source.Occupied.Marked
